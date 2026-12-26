import Bounds.DensityMean

/-! Binary words with D = 0 and U = 1, most significant operation first.
The key (a,b,c) denotes the affine map x ↦ (3^a x+c)/2^b. We use only
the implication from legal runs to affine maps. -/

namespace Bounds.SpeedCanonical
open RelaxedCollatz Density Finset

structure Key where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

def Key.thenDo (p q : Key) : Key :=
  ⟨p.a+q.a,p.b+q.b,3^q.a*p.c+2^p.b*q.c⟩

def Key.step (p : Key) (u : ℕ) : Key :=
  if u = 1 then ⟨p.a+1,p.b,3*p.c+2^p.b⟩ else ⟨p.a,p.b+1,p.c⟩

def code : ℕ → ℕ → Key
  | 0,_ => ⟨0,0,0⟩
  | n+1,w => (code n (w/2)).step (w%2)

variable {x y a b n m w v e : ℕ}

theorem extend (n w : ℕ) (h : e < 2) :
    code (n+1) (2*w+e) = (code n w).step e := by
  rw [code,show (2*w+e)/2 = w by omega,show (2*w+e)%2 = e by omega]

theorem Key.then_step (p q : Key) (e : ℕ) :
    (p.thenDo q).step e = p.thenDo (q.step e) := by
  unfold Key.step Key.thenDo
  split <;> simp [pow_succ,pow_add] <;> ring_nf
  simp

theorem cat (n x : ℕ) (h : w < 2^m) :
    code (n+m) (2^m*x+w) = (code n x).thenDo (code m w) := by
  induction m generalizing w with
  | zero =>
    have hw : w = 0 := by simpa using h
    simp [hw,code,Key.thenDo]
  | succ m ih =>
    rw [pow_succ'] at h
    rw [pow_succ',mul_assoc,Nat.add_succ,code,code,
        show (2*(2^m*x)+w)/2 = 2^m*x+w/2 by omega,
        show (2*(2^m*x)+w)%2 = w%2 by omega,ih (by omega),Key.then_step]

theorem words (p : Runs x a b y) :
    ∃ w c : ℕ, w < 2^(a+b) ∧ code (a+b) w = ⟨a,b,c⟩ ∧ 3^a*x+c=2^b*y := by
  induction p with
  | nil => exact ⟨0,0,by decide,rfl,by simp⟩
  | @up x y a b p ih =>
    obtain ⟨w,c,hw,hc,he⟩ := ih
    refine ⟨2^(a+b)*1+w,3^a+c,?_,?_,?_⟩
    · rw [Nat.succ_add,pow_succ']
      omega
    · rw [show a+1+b = 1+(a+b) by omega,cat 1 1 hw,hc]
      simp [code,Key.step,Key.thenDo,add_comm]
    · rw [←he,pow_succ]
      ring
  | @down x y a b p ih =>
    obtain ⟨w,c,hw,hc,he⟩ := ih
    refine ⟨2^(a+b)*0+w,2*c,?_,?_,?_⟩
    · rw [Nat.add_succ,pow_succ']
      omega
    · rw [show a+(b+1) = 1+(a+b) by omega,cat 1 0 hw,hc]
      simp [code,Key.step,Key.thenDo,add_comm]
    · rw [pow_succ',mul_assoc,←he]
      ring

/-- Lexicographically last member of its affine class. -/
def Good (n w : ℕ) : Prop :=
  w < 2^n ∧ ∀ v, v < 2^n → code n v = code n w → v ≤ w

theorem maximize (h : w < 2^n) : ∃ v, Good n v ∧ code n v = code n w := by
  let S := (range (2^n)).filter fun v => code n v = code n w
  have hs : S.Nonempty := ⟨w,mem_filter.mpr ⟨mem_range.mpr h,rfl⟩⟩
  obtain ⟨hv,he⟩ := mem_filter.mp (S.max'_mem hs)
  exact ⟨_,⟨mem_range.mp hv,fun z hz h' =>
    le_max' S z (mem_filter.mpr ⟨mem_range.mpr hz,h'.trans he⟩)⟩,he⟩

theorem Good.init (h : Good (n+1) (2*w+e)) (he : e < 2) : Good n w := by
  obtain ⟨h₁,h₂⟩ := h
  rw [pow_succ'] at h₁ h₂
  refine ⟨by omega,?_⟩
  intro v hv h'
  have := h₂ (2*v+e) (by omega) (by rw [extend _ _ he,extend _ _ he,h'])
  omega

/-- A state labelled (m,v) can be used whenever the last m bits are v. -/
def Ends (n w m v : ℕ) : Prop :=
  m ≤ n ∧ v < 2^m ∧ ∃ u : ℕ, w = 2^m*u+v

theorem Ends.trans {l z : ℕ} (h : Ends n w m v) (g : Ends m v l z) : Ends n w l z := by
  obtain ⟨h₁,_,u,rfl⟩ := h
  obtain ⟨h₂,h₃,t,rfl⟩ := g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h₂
  refine ⟨by omega,h₃,2^k*u+t,?_⟩
  rw [pow_add]
  ring

theorem Ends.extend (h : Ends n w m v) (he : e < 2) :
    Ends (n+1) (2*w+e) (m+1) (2*v+e) := by
  obtain ⟨h₁,h₂,u,rfl⟩ := h
  exact ⟨by omega,by rw [pow_succ']; omega,u,by rw [pow_succ']; ring⟩

theorem Good.tail (h : Good n w) (g : Ends n w m v) : Good m v := by
  obtain ⟨h₁,h₂,u,rfl⟩ := g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h₁
  refine ⟨h₂,?_⟩
  intro z hz he
  have h₃ := h.1
  have h₄ : 2^m*u+z < 2^(k+m) := by
    rw [pow_add,mul_comm (2^k)] at h₃ ⊢
    have hu : u < 2^k := lt_of_mul_lt_mul_left' (by omega : 2^m*u < 2^m*2^k)
    have := Nat.mul_le_mul_left (2^m) hu
    rw [Nat.mul_succ] at this
    omega
  have := h.2 _ h₄ (by rw [cat k u hz,cat k u h₂,he])
  omega

end Bounds.SpeedCanonical
