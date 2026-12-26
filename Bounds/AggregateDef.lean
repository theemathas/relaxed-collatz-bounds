import Bounds.PriceExponential

/-! Costs on a family of possible starting states. The integer x
supplies the unread bits. An initial exponent a is allowed without
upper bound and is charged as a previous up count. -/

noncomputable section
namespace Bounds.Aggregate
open Density Real Finset
open scoped Classical

/-- The only probabilistic input in the aggregation argument. -/
def Family (C : ℝ) : Prop :=
  ∀ (b : ℕ) (w t : ℝ), 0 ≤ w → w < 1 → 0 < t → ∀ F : ℕ → ℝ,
    (∀ x : ℕ, ∃ a y : ℕ, (3:ℝ)^a*((x:ℝ)+w) ≤ y ∧
      (y:ℝ) ≤ 3^a*((x:ℝ)+w)+200 ∧ F x ≤ exp (t*((b:ℝ)/2-a-ups b y))) →
    avg b F ≤ exp (C*(1+t^2*b))

def Start (w : ℝ) (x a y : ℕ) : Prop :=
  (3:ℝ)^a*((x:ℝ)+w) ≤ y ∧ (y:ℝ) ≤ 3^a*((x:ℝ)+w)+200

def Path (w : ℝ) (x b n e : ℕ) : Prop :=
  ∃ a y u z : ℕ, Start w x a y ∧ Trace y u b z e ∧ n = a+u

variable {w t l : ℝ} {x a y b n e : ℕ}

theorem base (hw : 0 ≤ w) (x : ℕ) : Start w x 0 ⌈(x:ℝ)+w⌉₊ := by
  simp only [Start,pow_zero,one_mul]
  exact ⟨Nat.le_ceil _,by linarith only [Nat.ceil_lt_add_one (show 0 ≤ (x:ℝ)+w by positivity)]⟩

theorem free (hw : 0 ≤ w) (x b : ℕ) : ∃ n ≤ b, Path w x b n 0 := by
  obtain ⟨z,q⟩ := ups_trace b ⌈(x:ℝ)+w⌉₊
  exact ⟨_,ups_le b ⌈(x:ℝ)+w⌉₊,0,_,_,z,base hw _,q,by simp⟩

theorem Path.exception (h : Path w x b n e) : e ≤ n := by
  obtain ⟨_,_,_,_,_,p,rfl⟩ := h
  exact p.exceptions.trans (Nat.le_add_left _ _)

def options (w : ℝ) (x b : ℕ) :=
  ((range (b+1)) ×ˢ (range (b+1))).filter fun j => Path w x b j.1 j.2

theorem options_ne (hw : 0 ≤ w) (x b : ℕ) : (options w x b).Nonempty := by
  obtain ⟨n,hn,p⟩ := free hw x b
  exact ⟨(n,0),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by simpa using hn),
    mem_range.mpr (Nat.zero_lt_succ _)⟩,p⟩⟩

def cost (t w : ℝ) (x b : ℕ) : ℝ :=
  if h : 0 ≤ w then
    ((options w x b).image (fun p => (p.1:ℝ)+t*p.2)).min' ((options_ne h x b).image _)
  else 0

theorem attained (t : ℝ) (hw : 0 ≤ w) (x b : ℕ) :
    ∃ n e, Path w x b n e ∧ cost t w x b = n + t*e := by
  have h : cost t w x b ∈ (options w x b).image (fun p => (p.1:ℝ)+t*p.2) := by
    rw [cost,dif_pos hw]
    exact min'_mem _ _
  obtain ⟨⟨n,e⟩,hs,he⟩ := mem_image.mp h
  exact ⟨n,e,(mem_filter.mp hs).2,he.symm⟩

theorem cost_small (t : ℝ) (hw : 0 ≤ w) (h : Path w x b n e) (hn : n ≤ b) :
    cost t w x b ≤ n+t*e := by
  rw [cost,dif_pos hw]
  apply min'_le
  have hp : (n,e) ∈ options w x b :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn),
      mem_range.mpr (Nat.lt_succ_of_le (h.exception.trans hn))⟩,h⟩
  exact mem_image.mpr ⟨_,hp,rfl⟩

theorem cost_cap (t : ℝ) (hw : 0 ≤ w) (x b : ℕ) : cost t w x b ≤ b := by
  obtain ⟨n,hn,h⟩ := free hw x b
  exact (cost_small t hw h hn).trans (by simpa using (Nat.cast_le (α:=ℝ) |>.mpr hn))

theorem cost_le (ht : 0 ≤ t) (hw : 0 ≤ w) (h : Path w x b n e) :
    cost t w x b ≤ n+t*e := by
  by_cases hn : n ≤ b
  · exact cost_small t hw h hn
  apply (cost_cap t hw x b).trans
  exact le_add_of_le_of_nonneg (by exact_mod_cast (by omega : b ≤ n)) (by positivity)

theorem cost_nonneg (ht : 0 ≤ t) (hw : 0 ≤ w) (x b : ℕ) : 0 ≤ cost t w x b := by
  obtain ⟨n,e,_,h⟩ := attained t hw x b
  rw [h]
  positivity

theorem cost_mono {r : ℝ} (ht : 0 ≤ t) (hr : t ≤ r) (hw : 0 ≤ w) (x b : ℕ) :
    cost t w x b ≤ cost r w x b := by
  obtain ⟨n,e,h,he⟩ := attained r hw x b
  rw [he]
  exact (cost_le ht hw h).trans (by gcongr)

theorem Path.transfer {v : ℕ} (h : Path w x b n e) (hw : 0 ≤ w)
    (hv : x ≡ v [MOD 2^b]) :
    ∃ i f, Path w v b i f ∧ i ≤ n ∧ f ≤ e := by
  obtain ⟨a,y,u,z,hs,p,rfl⟩ := h
  have h₁ : 3^a*x ≤ y := by
    exact_mod_cast (show (3:ℝ)^a*x ≤ y from
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hw) (by positivity)).trans hs.1)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨i,q,f,g,hi,hf,_⟩ := Price.trim p
  obtain ⟨z',p',_⟩ := g.transfer _ ((hv.mul_left _).add_right d)
  have hs' : Start w v a (3^a*v+d) := by
    unfold Start at hs ⊢
    push_cast at hs ⊢
    constructor <;> linarith only [hs.1,hs.2]
  exact ⟨a+i,f,⟨a,_,i,z',hs',p',rfl⟩,by omega,hf⟩

theorem cost_modEq {v : ℕ} (ht : 0 ≤ t) (hw : 0 ≤ w) (h : x ≡ v [MOD 2^b]) :
    cost t w x b = cost t w v b := by
  suffices ∀ x v, x ≡ v [MOD 2^b] → cost t w v b ≤ cost t w x b from
    le_antisymm (this _ _ h.symm) (this _ _ h)
  intro x v h
  obtain ⟨n,e,p,he⟩ := attained t hw x b
  obtain ⟨i,f,q,hi,hf⟩ := p.transfer hw h
  rw [he]
  exact (cost_le ht hw q).trans (by gcongr)

def payoff (t l w : ℝ) (b x : ℕ) : ℝ := exp (l*((b:ℝ)/2 - cost t w x b))

theorem payoff_pos (t l w : ℝ) (b x : ℕ) : 0 < payoff t l w b x := exp_pos _

theorem payoff_mod (ht : 0 ≤ t) (hw : 0 ≤ w) (l : ℝ) (b x : ℕ) :
    payoff t l w b (x%2^b) = payoff t l w b x := by
  rw [payoff,payoff,cost_modEq ht hw (show x%2^b ≡ x [MOD 2^b] from Nat.mod_mod _ _)]

def Estimate (b : ℕ) (t l M : ℝ) : Prop :=
  ∀ w : ℝ, 0 ≤ w → w < 1 → avg b (payoff t l w b) ≤ exp M

theorem Estimate.weaken {r M N : ℝ} (h : Estimate b t l M) (ht : 0 ≤ t)
    (hl : 0 ≤ l) (hr : t ≤ r) (hn : M ≤ N) : Estimate b r l N := by
  intro w hw hw'
  apply le_trans _ ((h w hw hw').trans (exp_le_exp.mpr hn))
  apply avg_mono
  intro x
  rw [payoff,payoff,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (cost_mono ht hr hw x b) _) hl

end Bounds.Aggregate
