import Bounds.ReduceRows

/-! A uniform count over the logarithmic scales of the inputs.
Every bound has an explicit threshold. -/
namespace Bounds.Compression
open Finset

variable {J K L w A D n : ℕ} {T : Table J} {s : Finset (Fin J)}
    {rows : Finset ℕ}

def resolution (J A : ℕ) := 4*A*gap J

def stepCost (J K A : ℕ) := 2*A*cells J K (resolution J A)

def threshold (J K : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,A => max (resolution J A * (K+J+1))
      (threshold J K n (stepCost J K A))

theorem cells_pos (J K D : ℕ) : 0 < cells J K D := by
  unfold cells
  positivity

theorem gap_pos (J : ℕ) : 0 < gap J := by unfold gap; omega

theorem scales (ha : 0 < A) (hl : resolution J A * (K+J+1) ≤ L) :
    ∃ w : ℕ, 0 < w ∧ K ≤ w ∧ J ≤ w ∧ L ≤ w * resolution J A ∧
      2*A*(gap J*w) ≤ L := by
  let d := resolution J A
  have hd : 0 < d := Nat.mul_pos (by omega : 0 < 4*A) (gap_pos J)
  have h1 : K+J+1 ≤ L/d :=
    (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hl)
  let w := L/d + 1
  have h2 : L < w*d := by rw [mul_comm]; exact Nat.lt_mul_div_succ L hd
  refine ⟨w,by omega,by omega,by omega,h2.le,?_⟩
  have he : w*d = 2*(2*A*(gap J*w)) := by unfold d resolution; ring
  have hd' : d ≤ L := (Nat.le_mul_of_pos_right d (by omega : 0 < K+J+1)).trans hl
  have hu : w*d ≤ L+d := by
    rw [show w=L/d+1 from rfl, Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self L d) _
  omega

theorem upper_rows (rows : Finset ℕ) (anchor g : ℕ)
    (h : ∀ r ∈ rows, r ≤ anchor) :
    rows.card ≤ (rows.filter (fun r => r+g ≤ anchor)).card + g := by
  have hcard := card_filter_add_card_filter_not (s:=rows) (fun r => r+g ≤ anchor)
  have sub : (rows.filter (fun r => ¬r+g ≤ anchor)).card ≤ g := by
    apply le_trans _ (card_range g).le
    apply card_le_card_of_injOn (fun r => anchor-r)
    · intro r hr
      obtain ⟨hr,hr'⟩ := mem_filter.mp hr
      have := h r hr
      exact mem_range.mpr (show anchor-r < g by omega)
    · intro r hr t ht eq
      have := h r (mem_filter.mp hr).1
      have := h t (mem_filter.mp ht).1
      change anchor-r = anchor-t at eq
      omega
  omega

theorem exact_count (n : ℕ) (hs : s.card ≤ n)
    (ha : 0 < A) (hl : threshold J K n A ≤ L)
    (good : ∀ r ∈ rows, T.Good K L r) (span : T.Spans s rows) :
    A*rows.card ≤ L := by
  induction n generalizing rows s A with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (by omega)
    by_cases hn : rows.Nonempty
    · obtain ⟨r,hr⟩ := hn
      obtain ⟨c,hc⟩ := span
      have hh := (good r hr).2.1
      rw [hc r hr,he,sum_empty,abs_zero] at hh
      exact (not_le_of_gt (by positivity) hh).elim
    · simp [not_nonempty_iff_eq_empty.mp hn]
  | succ n ih =>
    rw [threshold,max_le_iff] at hl
    obtain ⟨w,hw,hk,hj,hL,hg⟩ := scales ha hl.1
    by_cases ne : rows.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp ne]
    let r₀ := rows.max' ne
    have h₀ : r₀ ∈ rows := max'_mem ..
    let small := rows.filter (fun r => r + gap J*w ≤ r₀)
    have rem : rows.card ≤ small.card + gap J*w :=
      upper_rows rows r₀ _ (fun r hr => le_max' _ _ hr)
    have sub : small ⊆ rows := filter_subset ..
    have claim : 2*A*small.card ≤ L := by
      apply by_cells hw hL (T:=T) (K:=K) (fun r hr => good r (sub hr))
      intro q hq hthin
      by_cases nq : q.Nonempty
      swap
      · simp [not_nonempty_iff_eq_empty.mp nq]
      obtain ⟨c,hc⟩ := span
      obtain ⟨i,hi,sp⟩ := drop_column hw hk hj
        (fun r hr => good r (sub (hq hr))) (good r₀ h₀) hthin
        (fun r hr => (mem_filter.mp (hq hr)).2) c
        (fun r hr => hc r (sub (hq hr))) (hc r₀ h₀) nq
      apply ih (s:=s.erase i) _ _ hl.2 (fun r hr => good r (sub (hq hr))) sp
      · have := card_erase_lt_of_mem hi
        omega
      · exact Nat.mul_pos (by omega : 0 < 2*A) (cells_pos ..)
    have hi := Nat.mul_le_mul_left (2*A) rem
    rw [Nat.mul_add] at hi
    rw [Nat.mul_assoc] at hi
    omega

/-- Finite, effective threshold for the obstruction bound. -/
def cutoff (J K A : ℕ) := max (resolution J 1 * (K+J+1))
    (threshold J K J (A*cells J K (resolution J 1)))

/-- Modulo a large power of two, at density 1/A in the bit-length
index, the declared complexity cannot stay bounded. -/
theorem modular_count (ha : 0 < A) (hl : cutoff J K A ≤ L)
    (good : ∀ r ∈ rows, T.Good K L r)
    (cong : T.ModSpan univ rows (K*L) (4*L)) :
    A*rows.card ≤ L := by
  rw [cutoff,max_le_iff] at hl
  obtain ⟨w,hw,hk,hj,hL,hg⟩ := scales (by decide : 0 < 1) hl.1
  apply by_cells hw hL good
  intro q hq hthin
  apply exact_count (T:=T) (s:=univ) J (by simp)
    (Nat.mul_pos ha (cells_pos ..)) hl.2 (fun r hr => good r (hq hr))
  have hz : ∀ r ∈ q, |(T.z r:ℚ)| ≤ 2^(L+K) := by
    intro r hr
    obtain ⟨h,_,h',_⟩ := good r (hq hr)
    exact h'.trans (two_mono (by omega))
  have hp : L+K+overhead J*w < 4*L := by
    unfold gap at hg
    rw [Nat.add_mul] at hg
    omega
  obtain ⟨c,hc⟩ := cong
  obtain ⟨b,hb,_⟩ := shorten hw hk hj (fun r hr => good r (hq hr)) hz hthin hp
    (s:=univ) (A:=K*L) ⟨c,fun r hr => hc r (hq hr)⟩
  exact ⟨b,hb⟩

end Bounds.Compression
