import Bounds.SpeedTest
import Bounds.SpeedCountSites

/-! An active site can restart at a coarse up count. For a fixed coarse
count the resulting halving indices increase strictly, so a single
successful test cannot account for many such sites. -/
noncomputable section
namespace Bounds.Speed
open Density Finset
open scoped Classical

def bucket (n a : ℕ) := (a-14)/n
def span (C : ℕ) := 2*C+4
def width (C A : ℕ) := span C+C*(A+2)+10
def low (c : ℝ) (n i u : ℕ) := mark c (i*n) (u*n) - 7
def start (c : ℝ) (n z a : ℕ) :=
  mark c z a - waitUp (a-bucket n a*n)

variable {c : ℝ} {C A z n a b i j u m x : ℕ} {f : ℕ → ℕ}

theorem bucket_mono (n : ℕ) : Monotone (bucket n) :=
  fun _ _ h => Nat.div_le_div_right (Nat.sub_le_sub_right h 14)

theorem bucket_le (n a : ℕ) : bucket n a * n ≤ a :=
  (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)

theorem bucket_gap (h : 14 ≤ a) : bucket n a * n + 14 ≤ a := by
  unfold bucket
  have := Nat.div_mul_le_self (a-14) n
  omega

theorem bucket_cap (hn : 14 ≤ n) (a : ℕ) : a ≤ bucket n a*n+2*n := by
  have h := Nat.lt_mul_div_succ (a-14) (by omega : 0<n)
  rw [Nat.mul_succ,Nat.mul_comm n] at h
  unfold bucket
  omega

theorem wait_lip (a b : ℕ) : waitUp (a+b) ≤ waitUp a + 2*b := by
  let q := 72*3^a
  have hq := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  have h : 72*3^(a+b) < 2^((Nat.log 2 q + 1)+2*b) := by
    rw [pow_add 3,← mul_assoc,pow_add 2, pow_mul]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hq (by positivity : 0 < 3^b))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) b))
  have := Nat.log_lt_of_lt_pow (by positivity) h
  unfold waitUp
  unfold q at *
  omega

theorem wait_bound (a : ℕ) : waitUp a ≤ 7 + 2*a := by
  simpa [show waitUp 0 = 7 by decide] using wait_lip 0 a

theorem rise (hc : 2 ≤ c) (h : a ≤ b) :
    ⌈c*a⌉₊ + 2*(b-a) ≤ ⌈c*b⌉₊ := by
  have hs : c*a + ((2*(b-a):ℕ):ℝ) ≤ c*b := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h]
    nlinarith [show (a:ℝ) ≤ b by exact_mod_cast h]
  have hh := Nat.ceil_mono hs
  rwa [Nat.ceil_add_natCast (mul_nonneg (by linarith : 0 ≤ c) (Nat.cast_nonneg _))] at hh

theorem frame_lower (hc : 2 ≤ c) (h : i*n ≤ z) (hu : u ≤ bucket n a) :
    low c n i u ≤ start c n z a := by
  have h' := Nat.mul_le_mul_right n hu
  have h₁ := rise hc (h'.trans (bucket_le n a))
  have h₂ := wait_bound (a-bucket n a*n)
  unfold start low mark
  omega

theorem frame_strict (hc : 2 ≤ c) (hz : 20 ≤ z) (hj : z < j)
    (hab : a ≤ b) (he : bucket n a = bucket n b) :
    start c n z a < start c n j b := by
  have h₁ := wait_lip (a-bucket n a*n) (b-a)
  have h₂ := bucket_le n a
  have h₃ := rise hc hab
  have h₄ := rise hc (Nat.zero_le a)
  have h₅ := wait_bound (a-bucket n a*n)
  rw [show a-bucket n a*n + (b-a) = b-bucket n a*n by omega] at h₁
  unfold start mark
  rw [← he]
  omega

theorem extra (hC : c ≤ C) (b : ℕ) (h : b ≤ a+j) :
    ⌈c*b⌉₊ ≤ ⌈c*a⌉₊ + C*j := by
  apply Nat.ceil_le.mpr
  push_cast
  have h₁ := Nat.le_ceil (c*a)
  have h₂ : (b:ℝ) ≤ a+j := by exact_mod_cast h
  by_cases h₃ : 0 ≤ c
  · nlinarith [mul_le_mul_of_nonneg_left h₂ h₃, mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg j)]
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h₃) (Nat.cast_nonneg b))
    (by positivity)

theorem frame_upper (hC : c ≤ C) (hn : 14 ≤ n)
    (hb : b ≤ a+A*n) :
    mark c ((i+span C)*n) b ≤ low c n i (bucket n a) + width C A*n := by
  have he := extra (a:=bucket n a*n) (j:=(A+2)*n) hC b (by
    rw [add_mul]
    have := bucket_cap hn a
    omega)
  unfold mark low width
  simp only [mark,add_mul,mul_assoc] at *
  omega

theorem frame_cost (hc : 2 ≤ c) (hC : c ≤ C) (hn : 14 ≤ n)
    (hz : z < (i+1)*n) (hab : a ≤ b) :
    let d := mark c ((i+span C)*n) b - start c n z a
    n ≤ d ∧ ((b - bucket n a*n:ℕ):ℝ) ≤ (1/c)*d := by
  have h₁ : c*b ≤ ⌈c*b⌉₊ := Nat.le_ceil _
  have h₂ := Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0 ≤ c) (Nat.cast_nonneg a))
  have h₃ : a ≤ bucket n a*n + 2*n := bucket_cap hn _
  have h₄ := rise hc hab
  have h₅ : 2*C*n + n + mark c z a ≤ mark c ((i+span C)*n) b := by
    unfold span mark
    rw [add_mul,add_mul]
    rw [add_mul,one_mul] at hz
    omega
  have h₆ : 2*C*n + n + start c n z a ≤ mark c ((i+span C)*n) b :=
    (Nat.add_le_add_left (Nat.sub_le ..) _).trans h₅
  refine ⟨by omega,?_⟩
  rw [one_div,← div_eq_inv_mul, le_div_iff₀ (by linarith)]
  have hstart : start c n z a ≤ mark c z a := Nat.sub_le ..
  rw [Nat.cast_sub ((bucket_le _ _).trans hab),
    Nat.cast_sub (show start c n z a ≤ _ from hstart.trans (by omega : mark c z a ≤
      mark c ((i+span C)*n) b))]
  have he : (⌈c*b⌉₊:ℝ) + (2:ℝ)*C*n + n + z ≤ (↑((i+span C)*n):ℝ)+⌈c*b⌉₊ := by
    exact_mod_cast (show ⌈c*b⌉₊ + 2*C*n+n+z ≤ (i+span C)*n+⌈c*b⌉₊ by
      rw [add_mul,one_mul] at hz
      unfold span
      rw [add_mul,add_mul]
      omega)
  have h' : (start c n z a:ℝ) ≤ z + (⌈c*a⌉₊:ℝ) := by exact_mod_cast hstart
  have h'' : (a:ℝ) ≤ bucket n a*(n:ℝ) + 2*n := by exact_mod_cast h₃
  have hn' : (14:ℝ) ≤ n := by exact_mod_cast hn
  simp only [mark, Nat.cast_add, Nat.cast_mul] at he ⊢
  nlinarith only [h₁,h₂,h',he,hn', mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left h'' (by linarith : 0 ≤ c)]

theorem frame_probe (hc : 2 ≤ c) (hC : c ≤ C) (hn : 14 ≤ n)
    (hm : (i+span C)*n ≤ m) (h : Marks c x a m f)
    (hs : z ∈ sites f n i) (hg : f ((i+span C)*n) ≤ f (i*n) + A*n) :
    bucket n (f (i*n)) ≤ bucket n (f z) ∧
    bucket n (f z) < bucket n (f (i*n))+(A+2) ∧
    low c n i (bucket n (f (i*n))) ≤ start c n z (f z) ∧
    start c n z (f z) < low c n i (bucket n (f (i*n))) + width C A*n ∧
    Probe (1/c) n (width C A*n) (bucket n (f z)*n) (start c n z (f z)) x := by
  obtain ⟨hz,h20,h14,ha⟩ := mem_filter.mp hs
  obtain ⟨hl,hu⟩ := mem_Ico.mp hz
  have hj : z < (i+span C)*n := lt_of_lt_of_le hu
    (Nat.mul_le_mul_right n (by unfold span; omega))
  have h₁ := h.mono hl
  have h₂ := h.mono hj.le
  have hlo := frame_lower hc hl (bucket_mono n h₁)
  have hup := frame_upper (i:=i) hC hn hg
  obtain ⟨hcost,hp⟩ := frame_cost hc hC hn hu h₂
  refine ⟨bucket_mono n h₁,?_,hlo,by omega,?_⟩
  · unfold bucket
    apply Nat.lt_of_mul_lt_mul_right (a:=n)
    rw [Nat.add_mul,Nat.add_mul]
    have := Nat.div_mul_le_self (f z-14) n
    have := Nat.lt_mul_div_succ (f (i*n)-14) (by omega : 0<n)
    rw [Nat.mul_succ,Nat.mul_comm n] at this
    omega
  · obtain ⟨y,l,j,hl,hj',he,hbest⟩ := h.join z _ _ hj hm h20 ha (bucket_gap h14)
    apply probe_of_join hl hj' he
    exact ⟨_,hcost,by omega,(Nat.cast_le (α:=ℝ) |>.mpr hbest).trans hp⟩

end Bounds.Speed
