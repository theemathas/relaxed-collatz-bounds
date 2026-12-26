import Bounds.TradeWindow

/-! Counting visits with three injective labellings. -/

noncomputable section
namespace Bounds.Trade
open Density Finset Real
open scoped Classical

variable {x a b y e i j h K : ℕ} {d : Record}

def visits (d : Record) (n h : ℕ) : Finset ℕ := (range n).filter fun i => Oct h (d.val i)

theorem mem_visits {n : ℕ} : i ∈ visits d n h ↔ i < n ∧ Oct h (d.val i) := by
  simp [visits]

theorem Route.count_high (r : Route d x a b y e) (hx : 0 < x)
    (opt : Efficient x a b y e) (h : ℕ) :
    (↑((visits d (a+b) h).filter (fun i => High h (1/5) (d.val i))).card : ℝ)
      ≤ 3 * 2^h * exp (-(1/50)*h) := by
  have hc : ((visits d (a+b) h).filter (fun i => High h (1/5) (d.val i))).card ≤
      ((range (2^(h+1))).filter (High h (1/5))).card := by
    apply card_le_card_of_injOn d.val
    · intro i hi
      obtain ⟨hi,hg⟩ := mem_filter.mp (mem_coe.mp hi)
      exact mem_filter.mpr ⟨mem_range.mpr (mem_visits.mp hi).2.2,hg⟩
    intro i hi j hj he
    exact r.inj hx opt (mem_visits.mp (mem_filter.mp (mem_coe.mp hi)).1).1.le
      (mem_visits.mp (mem_filter.mp (mem_coe.mp hj)).1).1.le he
  have hh := mass_high h (2^(h+1)) (δ:=1/5) (by norm_num)
  apply (Nat.cast_le.mpr hc).trans
  apply hh.trans
  push_cast
  rw [pow_succ]
  exact le_of_eq (by ring_nf)

def Reaches (d : Record) (n h i : ℕ) : Prop :=
  ∃ t ≤ h, i+t+h ≤ n ∧ d.val (i+t+h) < small h

theorem Route.count_reaches (r : Route d x a b y e) (hx : 0 < x)
    (opt : Efficient x a b y e) (h : ℕ) :
    ((visits d (a+b) h).filter (Reaches d (a+b) h)).card ≤ (h+1)*small h := by
  have aux : ∀ i, ∃ t, Reaches d (a+b) h i →
      t ≤ h ∧ i+t+h ≤ a+b ∧ d.val (i+t+h) < small h := by
    intro i
    by_cases hp : Reaches d (a+b) h i
    · obtain ⟨t,ht⟩ := hp
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun hh => (hp hh).elim⟩
  choose t ht using aux
  rw [← card_range (h+1),← card_range (small h),← card_product]
  apply card_le_card_of_injOn (fun i => (t i,d.val (i+t i+h)))
  · intro i hi
    obtain ⟨hl,_,hv⟩ := ht i (mem_filter.mp (mem_coe.mp hi)).2
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),mem_range.mpr hv⟩
  intro i hi j hj hij
  obtain ⟨he,hv⟩ := Prod.mk.inj hij
  have := r.inj hx opt (ht i (mem_filter.mp (mem_coe.mp hi)).2).2.1 (ht j (mem_filter.mp (mem_coe.mp hj)).2).2.1 hv
  omega

def Last (d : Record) (n h i : ℕ) : Prop :=
  ∀ j ∈ visits d n h, d.exc j = d.exc i → j < i+2*h

private theorem separated {i j m : ℕ} (he : i%m = j%m) (hlt : i < j) : i+m ≤ j := by
  have hi := Nat.mod_add_div i m
  have hj := Nat.mod_add_div j m
  have h : i/m+1 ≤ j/m := by
    by_contra! h
    have := Nat.mul_le_mul_left m (show j/m ≤ i/m by omega)
    omega
  have := Nat.mul_le_mul_left m h
  rw [Nat.mul_succ] at this
  omega

theorem Route.count_last (r : Route d x a b y e)
    (opt : Efficient x a b y e) (hk : LocalBudget K) (h : ℕ) :
    ((visits d (a+b) h).filter (Last d (a+b) h)).card ≤ (K*(h+1)^2+1)*(2*h+1) := by
  let s := visits d (a+b) h
  by_cases hs : s.Nonempty
  · let l := s.min' hs
    have hl := mem_visits.mp (min'_mem s hs)
    have span : ∀ i ∈ s, d.exc l ≤ d.exc i ∧ d.exc i - d.exc l ≤ K*(h+1)^2 := by
      intro i hi
      have hi' := mem_visits.mp hi
      have hlo : l ≤ i := min'_le _ _ hi
      obtain ⟨u,v,f,t⟩ := r.slice _ _ hlo hi'.1.le
      have ho := r.efficient opt hlo hi'.1.le t
      obtain ⟨p,_,_,_,he⟩ := t
      have := hk hl.2 hi'.2 p ho
      omega
    rw [← card_range (K*(h+1)^2+1),← card_range (2*h+1),← card_product]
    apply card_le_card_of_injOn (fun i => (d.exc i - d.exc l,i%(2*h+1)))
    · intro i hi
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (span i (mem_filter.mp (mem_coe.mp hi)).1).2),
        mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))⟩
    intro i hi j hj he
    obtain ⟨hi,li⟩ := mem_filter.mp (mem_coe.mp hi)
    obtain ⟨hj,lj⟩ := mem_filter.mp (mem_coe.mp hj)
    obtain ⟨he,hm⟩ := Prod.mk.inj he
    have eq : d.exc i = d.exc j := by have := span i hi; have := span j hj; omega
    have := li j hj eq.symm
    have := lj i hi eq
    rcases lt_trichotomy i j with ht|ht|ht
    · have := separated hm ht; omega
    · exact ht
    · have := separated hm.symm ht; omega
  · change (s.filter _).card ≤ _
    simp [not_nonempty_iff_eq_empty.mp hs]


def major (K h : ℕ) : ℝ :=
  3 * 2^h * exp (-(1/50)*h) + (h+1:ℝ)*small h + (K*(h+1:ℝ)^2+1)*(2*h+1)

theorem Route.count (r : Route d x a b y e) (hx : 0 < x)
    (opt : Efficient x a b y e) (hk : LocalBudget K) (h : ℕ) :
    ((visits d (a+b) h).card : ℝ) ≤ major K h := by
  let s := visits d (a+b) h
  let t := s.filter (fun i => High h (1/5) (d.val i))
  let u := s.filter (Reaches d (a+b) h)
  let v := s.filter (Last d (a+b) h)
  have hc : s ⊆ t ∪ u ∪ v := by
    intro i hi
    by_cases hp : High h (1/5) (d.val i)
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hi,hp⟩))))
    by_cases he : Last d (a+b) h i
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,he⟩))
    unfold Last at he
    push Not at he
    obtain ⟨j,hj,hj',hij⟩ := he
    have w := r.window (mem_visits.mp hj).1.le hj'.symm hij (mem_visits.mp hi).2 hp
    exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hi,w⟩))))
  have ct := (card_le_card hc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le t u) v.card))
  have hu : (u.card:ℝ) ≤ (h+1:ℝ)*small h := by exact_mod_cast r.count_reaches hx opt h
  have hv : (v.card:ℝ) ≤ (K*(h+1:ℝ)^2+1)*(2*h+1) := by exact_mod_cast r.count_last opt hk h
  have hs : (s.card:ℝ) ≤ t.card + (u.card:ℝ) + v.card := by exact_mod_cast ct
  exact hs.trans (add_le_add (add_le_add (r.count_high hx opt h) hu) hv)

end Bounds.Trade
