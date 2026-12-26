import Bounds.Inv
import Bounds.Local

/-! Exact coverage of the u,v strips. A tile supplies the counts lost
from the two exponents, a row of Proposition 1.2, and a short terminal
word. All intervals are closed. -/

namespace Bounds.Inverse
open RelaxedCollatz

structure Tile where
  j : ℕ
  l : ℕ
  m : ℕ
  t : ℕ
  w : ℕ
  I : Band

def Tile.p (g : Tile) := decode 20 g.w
def Tile.f (g : Tile) := (3:ℚ)^g.j / 2^g.l
def Tile.lo (g : Tile) := (g.m + g.I.lo / 200 : ℚ)/g.f
def Tile.hi (g : Tile) := (g.m + g.I.hi / 200 : ℚ)/g.f

def Tile.valid (g : Tile) (direct : Bool) (a b : ℚ) : Bool :=
  1 ≤ g.j && g.j ≤ 5 && g.l ≤ 9 && g.m%3 != 0 && g.m < 128 &&
  g.p.a ≤ g.j && g.p.b ≤ 10 &&
  3^g.p.a*g.t + g.p.c == 2^g.p.b*g.m &&
  ((row Certificate.windows g.m).any fun I => I.lo == g.I.lo && I.hi == g.I.hi) &&
  133/200 ≤ g.f*a &&
  (if direct then
    g.p.a < g.j && g.t%3 != 0 && g.f*b*ratio g.p.a g.p.b ≤ 999/1000
  else
    g.p.a == g.j && g.t == 0 && g.f*g.hi*ratio g.p.a g.p.b ≤ 2)

def Tile.Fits (g : Tile) (direct : Bool) (u v : ℚ) : Prop :=
  1 ≤ g.j ∧ g.j ≤ 5 ∧ g.l ≤ 9 ∧ g.m%3 ≠ 0 ∧ g.m < 128 ∧
  g.p.a ≤ g.j ∧ g.p.b ≤ 10 ∧ 3^g.p.a*g.t + g.p.c = 2^g.p.b*g.m ∧
  133/200 ≤ g.f*u ∧
  (∃ I ∈ row Certificate.windows g.m, (I.lo:ℚ) ≤ 200*(g.f*v-g.m) ∧
    200*(g.f*v-g.m) ≤ I.hi) ∧
  (if direct then g.p.a < g.j ∧ g.t%3 ≠ 0 ∧ g.f*u*ratio g.p.a g.p.b ≤ 999/1000
   else g.p.a = g.j ∧ g.t = 0 ∧ g.f*v*ratio g.p.a g.p.b ≤ 2)

theorem Tile.valid_sound {g : Tile} {direct : Bool} {a b u v : ℚ}
    (h : g.valid direct a b = true) (hl : a ≤ u) (hu : u ≤ b)
    (hs : g.lo ≤ v) (he : v ≤ g.hi) : g.Fits direct u v := by
  have hf : 0 < g.f := by unfold f; positivity
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,
    List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hj,hj'⟩,hl'⟩,hm⟩,hm'⟩,ha⟩,hb⟩,hw⟩,I,hI,hlo,hhi⟩,hr⟩,hd⟩ := h
  refine ⟨hj,hj',hl',hm,hm',ha,hb,hw,hr.trans (mul_le_mul_of_nonneg_left hl hf.le),
    ⟨I,hI,?_⟩,?_⟩
  · have h₁ := (div_le_iff₀ hf).mp hs
    have h₂ := (le_div_iff₀ hf).mp he
    rw [hlo,hhi]
    constructor <;> linarith
  · have hr' := ratio_pos g.p.a g.p.b
    split at hd <;> rename_i heq
    · simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hd
      rw [if_pos heq]
      exact ⟨hd.1.1,hd.1.2,le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu hf.le) hr'.le) hd.2⟩
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hd
      rw [if_neg heq]
      exact ⟨hd.1.1,hd.1.2,le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he hf.le) hr'.le) hd.2⟩

def moves (direct : Bool) (j : ℕ) : List (ℕ × ℕ × ℕ) :=
  if direct then [(1,1,1),(2,2,1),(4,4,1),(5,5,1),(2,1,5),(4,1,3),(5,1,71)]
  else [(1,0,[0,3,19,147,1171,4239][j]?.getD 0)]

def tiles (direct : Bool) (a b : ℚ) : List Tile :=
  let all := (List.range 6).flatMap fun j =>
    (List.range 10).flatMap fun l =>
      (moves direct j).flatMap fun (m,t,w) =>
        (row Certificate.windows m).map fun I => (⟨j,l,m,t,w,I⟩ : Tile)
  (all.filter fun g => g.valid direct a b).mergeSort (fun g h => g.lo ≤ h.lo)

def line (H : ℚ) : ℚ → List Tile → Bool
  | L, [] => H ≤ L
  | L, g::gs =>
    if g.lo ≤ L then line H (max L g.hi) gs else line H L gs

theorem line_sound {H L v : ℚ} {gs : List Tile} (h : line H L gs = true)
    (hl : L < v) (hu : v ≤ H) : ∃ g ∈ gs, g.lo ≤ v ∧ v ≤ g.hi := by
  induction gs generalizing L with
  | nil => simp [line] at h; linarith
  | cons g gs ih =>
    rw [line] at h
    split at h
    next hg =>
      by_cases ht : v ≤ g.hi
      · exact ⟨g,List.mem_cons_self,hg.trans hl.le,ht⟩
      obtain ⟨t,ht',p⟩ := ih h (max_lt hl (lt_of_not_ge ht))
      exact ⟨t,List.mem_cons_of_mem _ ht',p⟩
    · obtain ⟨t,ht,p⟩ := ih h hl
      exact ⟨t,List.mem_cons_of_mem _ ht,p⟩

def slice (direct : Bool) (a b : ℚ) : Bool :=
  let L := (if direct then 5/2 else (1/2:ℚ))*a
  let H := (if direct then 481/100 else (5/2:ℚ))*b
  let gs := tiles direct a b
  line H L gs && gs.any (fun g => g.lo ≤ L && L ≤ g.hi)

def cover (direct : Bool) : ℕ → ℚ → ℚ → Bool
  | 0, a, b => slice direct a b
  | n+1, a, b =>
    slice direct a b || (cover direct n a ((a+b)/2) && cover direct n ((a+b)/2) b)

theorem slice_sound {direct : Bool} {a b u d : ℚ}
    (h : slice direct a b = true) (hl : a ≤ u) (hu : u ≤ b)
    (ha : 0 ≤ a) (hd : (if direct then 5/2 else (1/2:ℚ)) ≤ d)
    (he : d ≤ (if direct then 481/100 else (5/2:ℚ))) :
    ∃ g : Tile, g.Fits direct u (u*d) := by
  unfold slice at h
  dsimp only at h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  let L := (if direct then 5/2 else (1/2:ℚ))*a
  have hp : 0 ≤ (if direct then 5/2 else (1/2:ℚ)) := by split <;> norm_num
  have hl' : L ≤ u*d := by
    unfold L
    rw [mul_comm]
    exact mul_le_mul hl hd hp (by linarith)
  have hu' : u*d ≤ (if direct then 481/100 else (5/2:ℚ))*b := by
    rw [mul_comm]
    exact mul_le_mul he hu (by linarith) (by split <;> norm_num)
  obtain ⟨g,hg,hg'⟩ : ∃ g ∈ tiles direct a b, g.lo ≤ u*d ∧ u*d ≤ g.hi := by
    rcases hl'.eq_or_lt with hL|hL
    · rw [← hL]
      simpa only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] using h₂
    exact line_sound h₁ hL hu'
  unfold tiles at hg
  exact ⟨g,Tile.valid_sound (List.mem_filter.mp (List.mem_mergeSort.mp hg)).2 hl hu
    hg'.1 hg'.2⟩
theorem cover_sound {direct : Bool} {n : ℕ} {a b u d : ℚ}
    (h : cover direct n a b = true) (hl : a ≤ u) (hu : u ≤ b)
    (ha : 0 ≤ a) (hd : (if direct then 5/2 else (1/2:ℚ)) ≤ d)
    (he : d ≤ (if direct then 481/100 else (5/2:ℚ))) :
    ∃ g : Tile, g.Fits direct u (u*d) := by
  induction n generalizing a b with
  | succ n ih =>
    rw [cover,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨h₁,h₂⟩
    · exact slice_sound h hl hu ha hd he
    rcases le_total u ((a+b)/2) with h'|h'
    · exact ih h₁ hl h' ha
    · exact ih h₂ h' hu (by linarith)
  | zero =>
    rw [cover] at h
    exact slice_sound h hl hu ha hd he

theorem tiles_checked : cover true 12 1 2 = true ∧ cover false 12 1 2 = true := by
  native_decide

end Bounds.Inverse
