import Bounds.DensityCheap

/-! Minimum up counts at a prescribed halving horizon, dyadic
averages and submultiplicativity of their exponential moments. -/

noncomputable section
namespace Bounds.Density
open RelaxedCollatz Real Finset Filter
open scoped Classical

theorem runs_plus {x a b y : ℕ} (p : Runs x a b y) (j : ℕ) :
    Runs (x+2^b*j) a b (y+3^a*j) := by
  obtain ⟨c,hc,he⟩ := runs_iff_offset.mp p
  refine runs_iff_offset.mpr ⟨c,hc,?_⟩
  rw [Nat.mul_add,Nat.mul_add,← he]
  ring

theorem runs_cancel {x a b y j : ℕ} (p : Runs (x+2^b*j) a b y) :
    ∃ z, Runs x a b z ∧ y = z+3^a*j := by
  obtain ⟨c,hc,he⟩ := runs_iff_offset.mp p
  have ht : 3^a*x+c + 2^b*(3^a*j) = 2^b*y := by rw [← he]; ring
  have hle : 3^a*j ≤ y :=
    le_of_mul_le_mul_left (by omega : 2^b*(3^a*j) ≤ 2^b*y) (by positivity)
  refine ⟨y-3^a*j,runs_iff_offset.mpr ⟨c,hc,?_⟩,by omega⟩
  rw [Nat.mul_sub]
  omega

theorem has_attempt (b x : ℕ) : ∃ a y, Runs x a b y := by
  obtain ⟨_,p⟩ := ups_trace b x
  exact ⟨_,_,p.runs⟩

/-- The smallest number of ups through b halvings, allowing arbitrary
endpoints. Varying the input over [0,2^b) includes every legal word. -/
def best (b x : ℕ) := Nat.find (has_attempt b x)

theorem best_run (b x : ℕ) : ∃ y, Runs x (best b x) b y :=
  Nat.find_spec (has_attempt b x)

theorem best_le {x a b y : ℕ} (p : Runs x a b y) : best b x ≤ a :=
  Nat.find_min' (has_attempt b x) ⟨y,p⟩

theorem best_bound (b x : ℕ) : best b x ≤ b := by
  obtain ⟨_,p⟩ := ups_trace b x
  exact (best_le p.runs).trans (ups_le b x)

@[simp] theorem best_zero (x : ℕ) : best 0 x = 0 := Nat.eq_zero_of_le_zero (best_bound _ _)

theorem best_mono {i b : ℕ} (hi : i ≤ b) (x : ℕ) : best i x ≤ best b x := by
  suffices ∀ a y b : ℕ, Runs x a b y → i ≤ b → best i x ≤ a by
    obtain ⟨y,h⟩ := best_run b x
    exact this _ _ _ h hi
  intro a y j p
  clear hi
  induction p generalizing i with
  | nil => intro h; simp [show i=0 by omega]
  | @up x y a b p ih =>
    intro h
    obtain ⟨_,q⟩ := best_run i (3*x+1)
    exact (best_le (.up q)).trans (Nat.succ_le_succ (ih h))
  | @down x y a b p ih =>
    intro h
    cases i with
    | zero => simp
    | succ i =>
      obtain ⟨_,q⟩ := best_run i x
      exact (best_le (.down q)).trans (ih (by omega))

theorem best_shift (x b j : ℕ) : best b (x+2^b*j) = best b x := by
  apply le_antisymm
  · obtain ⟨_,h⟩ := best_run b x
    exact best_le (runs_plus h j)
  obtain ⟨_,h⟩ := best_run b (x+2^b*j)
  obtain ⟨_,p,_⟩ := runs_cancel h
  exact best_le p

theorem best_mod (x b : ℕ) : best b (x%2^b) = best b x := by
  simpa only [Nat.mod_add_div] using (best_shift (x%2^b) b (x/2^b)).symm

theorem best_modEq {x y b : ℕ} (h : x ≡ y [MOD 2^b]) : best b x = best b y := by
  change x%2^b=y%2^b at h
  rw [← best_mod x,← best_mod y,h]

theorem sum_chunk (m n : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ range (m*n), f x =
      ∑ i ∈ range m, ∑ j ∈ range n, f (i+m*j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ (n:=n),sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [Nat.add_comm]

theorem sum_odd {b : ℕ} (f : ℕ → ℝ)
    (hf : ∀ x, f (x%2^b) = f x) (g m : ℕ) (hm : m%2 ≠ 0) :
    (∑ i ∈ range (2^b), f (g+m*i)) = ∑ i ∈ range (2^b), f i := by
  let F := fun i => (g+m*i)%2^b
  let S := range (2^b)
  have hc : Nat.Coprime (2^b) m :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega : m%2 = 1))).symm.pow_left b
  have hi : Set.InjOn F (↑S) := by
    intro i hi j hj h
    have h' : g+m*i ≡ g+m*j [MOD 2^b] := h
    have he := Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl g) h')
    exact he.eq_of_lt_of_lt (mem_range.mp (mem_coe.mp hi)) (mem_range.mp (mem_coe.mp hj))
  have he : S.image F = S := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn hi).ge
    intro i h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  calc
    _ = ∑ i ∈ S, f (F i) :=
      sum_congr rfl (fun i _ => (hf _).symm)
    _ = _ := by rw [← sum_image hi,he]

def avg (b : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range (2^b), f i)/(2:ℝ)^b

theorem avg_const (b : ℕ) (c : ℝ) : avg b (fun _ => c) = c := by
  simp only [avg,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem avg_mono {f g : ℕ → ℝ} (b : ℕ) (h : ∀ x, f x ≤ g x) : avg b f ≤ avg b g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem avg_split (a b : ℕ) (f : ℕ → ℝ) :
    avg (a+b) f = avg a (fun i => avg b (fun j => f (i+2^a*j))) := by
  unfold avg
  rw [pow_add,pow_add,sum_chunk]
  simp_rw [div_eq_mul_inv,← sum_mul]
  ring

theorem avg_large {a : ℕ} (b : ℕ) (f : ℕ → ℝ)
    (hf : ∀ x, f (x%2^a) = f x) : avg (a+b) f = avg a f := by
  rw [avg_split]
  have he (i j : ℕ) : f (i+2^a*j) = f i := by
    rw [← hf (i+2^a*j),Nat.add_mul_mod_self_left,hf]
  simp_rw [he,avg_const]

def mean (b : ℕ) : ℝ := avg b (fun x => best b x)

/-- Exact variational definition of the typical up count per halving. -/
def μ : ℝ := ⨅ n : ℕ, mean (n+1)/(n+1:ℝ)

theorem mean_nonneg (b : ℕ) : 0 ≤ mean b := by
  unfold mean avg
  positivity

theorem μ_nonneg : 0 ≤ μ :=
  iInf_nonneg (fun n => div_nonneg (mean_nonneg _) (by positivity))

theorem mean_bdd : BddBelow (Set.range (fun n : ℕ => mean (n+1)/(n+1:ℝ))) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (mean_nonneg _) (by positivity)

theorem μ_mean (b : ℕ) : μ*b ≤ mean b := by
  cases b with
  | zero => simpa using mean_nonneg 0
  | succ b =>
    rw [Nat.cast_add,Nat.cast_one]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < b+1)).mp (ciInf_le mean_bdd b)

theorem μ_test {p : ℝ} (h : μ < p) :
    ∃ b : ℕ, 0 < b ∧ mean b < p*b := by
  obtain ⟨n,hn⟩ := (ciInf_lt_iff mean_bdd).mp h
  refine ⟨n+1,by omega,?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  exact (div_lt_iff₀ (by positivity)).mp hn

theorem μ_half : μ ≤ 1/2 := by
  have h := μ_mean 1
  have h0 : best 1 0 = 0 :=
    Nat.eq_zero_of_le_zero (best_le (.down (.nil 0)))
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr (best_bound 1 1)
  norm_num [mean,avg,sum_range_succ,h0] at h
  rw [Nat.cast_one] at h1
  linarith

end Bounds.Density
