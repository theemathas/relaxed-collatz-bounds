import Bounds.Front

/-!
A bounded search for starts just below a prescribed multiple of the endpoint.
All intervals are closed, represented by integers in units of 1/grid.
-/

namespace Bounds.Backward
open RelaxedCollatz

def grid : ℕ := 200 * 3^12

structure Segment where
  lo : ℕ
  hi : ℕ
  deriving Repr

def Allowed (l : List Segment) (t : ℚ) : Prop :=
  ∃ I ∈ l, (I.lo:ℚ) ≤ t ∧ t ≤ I.hi

def push (l : List Segment) (i : Segment) : List Segment :=
  match l with
  | [] => [i]
  | j::js =>
    if j.lo ≤ i.lo ∧ i.lo ≤ j.hi then
      ⟨j.lo,max i.hi j.hi⟩ :: js
    else i :: j :: js

def squash (l : List Segment) : List Segment :=
  (l.mergeSort fun i j => i.lo ≤ j.lo).foldl push []

theorem push_sound {l : List Segment} {i : Segment} {t : ℚ}
    (h : Allowed (push l i) t) : Allowed l t ∨ (i.lo:ℚ) ≤ t ∧ t ≤ i.hi := by
  rcases l with _|⟨j,js⟩
  · simpa [Allowed,push] using h
  simp only [push] at h
  split at h
  · rename_i hle
    obtain ⟨a,ha,hl,hu⟩ := h
    rcases List.mem_cons.mp ha with rfl|ha
    · simp only [Nat.cast_max] at hu
      by_cases hj : t ≤ j.hi
      · exact .inl ⟨j,List.mem_cons_self,hl,hj⟩
      · have hji : (i.lo:ℚ) ≤ j.hi := by exact_mod_cast hle.2
        exact .inr ⟨by linarith,(le_max_iff.mp hu).resolve_right hj⟩
    · exact .inl ⟨a,List.mem_cons_of_mem _ ha,hl,hu⟩
  · obtain ⟨a,ha,hl,hu⟩ := h
    rcases List.mem_cons.mp ha with rfl|ha
    · exact .inr ⟨hl,hu⟩
    · exact .inl ⟨a,ha,hl,hu⟩

theorem fold_sound {l z : List Segment} {t : ℚ}
    (h : Allowed (l.foldl push z) t) : Allowed z t ∨ Allowed l t := by
  induction l generalizing z with
  | nil => exact .inl h
  | cons i l ih =>
    obtain h|⟨a,ha,ht⟩ := ih h
    · obtain h|hi := push_sound h
      · exact .inl h
      · exact .inr ⟨i,List.mem_cons_self,hi⟩
    · exact .inr ⟨a,List.mem_cons_of_mem _ ha,ht⟩

theorem squash_sound {l : List Segment} {t : ℚ} (h : Allowed (squash l) t) :
    Allowed l t := by
  obtain h'|⟨a,ha,ht⟩ := fold_sound h
  · simp [Allowed] at h'
  · exact ⟨a,List.mem_mergeSort.mp ha,ht⟩

def seed (u : ℕ) : List Segment :=
  ((row Certificate.windows (u%128)).filter fun i => 100 ≤ i.lo).map fun i =>
    ⟨i.lo*3^12,i.hi*3^12⟩

def liftU (i : Segment) : Segment :=
  ⟨(grid+i.lo+2)/3,(grid+i.hi)/3⟩

def liftD (i j : Segment) : Segment :=
  ⟨2*max i.lo j.lo,2*min i.hi j.hi⟩

abbrev Menu := Array (List Segment)

def downRows (A : Menu) (u : ℕ) : List Segment :=
  (A[u/2]?.getD []).flatMap fun i =>
    (A[u/2+512]?.getD []).map (liftD i)

def grow (A : Menu) (u : ℕ) : List Segment :=
  let raw := A[u]?.getD [] ++ ((A[(3*u+1)%1024]?.getD []).map liftU) ++
    (if u%2 = 0 then downRows A u else [])
  (squash (raw.filter fun i => i.lo ≤ i.hi && i.lo ≤ 16*grid)).filter
    fun i => grid ≤ 1000*(i.hi-i.lo)

def menus : ℕ → Menu
  | 0 => Array.ofFn fun i : Fin 1024 => seed i.val
  | k+1 => let A := menus k; Array.ofFn fun i : Fin 1024 => grow A i.val

def move (k : ℕ) (i : Segment) : Segment :=
  ⟨i.lo+(14-k)*grid,i.hi+(14-k)*grid⟩

def starts (A : Menu) (u : ℕ) : List Segment :=
  (List.range 15).flatMap fun k =>
    (A[(u+1024-k)%1024]?.getD []).map (move k)

def Bad (u : ℕ) := u = 0 ∨ u = 227 ∨ u = 512
instance (u : ℕ) : Decidable (Bad u) := by unfold Bad; infer_instance

def test (k : ℕ) : Bool :=
  let A := menus k
  (List.range 1024).all fun u =>
    Bad u || (squash (starts A u)).any (fun i => i.lo ≤ 14*grid && 15*grid ≤ i.hi)

/-- The invariant R ≥ 1.33 C is preserved after either choice of first
step. At the base it suffices since the checked offsets are at least 1/2. -/
def Valid (k u : ℕ) (l : List Segment) : Prop :=
  ∀ {x y a b : ℕ} {C : ℚ},
    0 < x → x%1024 = u → y%3 ≠ 0 → k+2 ≤ a → k ≤ b →
    C = ratio a b * y - x → 133*C ≤ 100*ratio a b →
    Allowed l (grid*C) → Runs x a b y

def Table (k : ℕ) (A : Menu) : Prop :=
  ∀ u < 1024, Valid k u (A[u]?.getD [])

theorem seed_valid (u : ℕ) : Valid 0 u (seed u) := by
  intro x y a b C hx hr hy ha _ he hR h
  obtain ⟨i,hi,hl,hh⟩ := h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  simp only [grid,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hl hh
  have h₁ : (j.lo:ℚ) ≤ 200*C := by linarith
  have h₂ : 200*C ≤ (j.hi:ℚ) := by linarith
  have hjl := (List.mem_filter.mp hj).2
  simp only [decide_eq_true_eq] at hjl
  have hjl' : (100:ℚ) ≤ j.lo := by exact_mod_cast hjl
  apply prescribed_counts hx hy ha
  · rw [← Paper.rescale]
    linarith
  · have hm : x%128 = u%128 := by omega
    refine ⟨j,by rw [hm]; exact (List.mem_filter.mp hj).1,?_⟩
    rw [← Paper.rescale]
    unfold coord Band.has
    constructor <;> linarith

theorem liftU_sound {i : Segment} {C : ℚ}
    (hl : ((liftU i).lo:ℚ) ≤ grid*C) (hh : (grid:ℚ)*C ≤ (liftU i).hi) :
    (i.lo:ℚ) ≤ grid*(3*C-1) ∧ (grid:ℚ)*(3*C-1) ≤ i.hi := by
  have lo : grid + i.lo ≤ 3*(liftU i).lo := by simp only [liftU]; omega
  have hi : 3*(liftU i).hi ≤ grid+i.hi := by simp only [liftU]; omega
  have lo' : (grid:ℚ)+i.lo ≤ 3*(liftU i).lo := by exact_mod_cast lo
  have hi' : (3:ℚ)*(liftU i).hi ≤ grid+i.hi := by exact_mod_cast hi
  constructor <;> linarith

theorem liftD_sound {i j : Segment} {C : ℚ}
    (hl : ((liftD i j).lo:ℚ) ≤ grid*C) (hh : (grid:ℚ)*C ≤ (liftD i j).hi) :
    ((i.lo:ℚ) ≤ grid*(C/2) ∧ (grid:ℚ)*(C/2) ≤ i.hi) ∧
    ((j.lo:ℚ) ≤ grid*(C/2) ∧ (grid:ℚ)*(C/2) ≤ j.hi) := by
  simp only [liftD,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_max,Nat.cast_min] at hl hh
  have l := le_max_left (i.lo:ℚ) j.lo
  have l' := le_max_right (i.lo:ℚ) j.lo
  have r := min_le_left (i.hi:ℚ) j.hi
  have r' := min_le_right (i.hi:ℚ) j.hi
  constructor <;> constructor <;> linarith

theorem grow_valid {k u : ℕ} {A : Menu} (ht : Table k A) (hu : u<1024) :
    Valid (k+1) u (grow A u) := by
  intro x y a b C hx hr hy ha hb he hR h
  obtain ⟨i,hi,hl,hh⟩ := h
  obtain ⟨j,hj,jl,jh⟩ := squash_sound ⟨i,(List.mem_filter.mp hi).1,hl,hh⟩
  have hj' := (List.mem_filter.mp hj).1
  rcases List.mem_append.mp hj' with h|h
  · rcases List.mem_append.mp h with h|h
    · exact ht u hu hx hr hy (by omega) (by omega) he hR ⟨j,h,jl,jh⟩
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      rcases a with _|a
      · omega
      have hm : (3*x+1)%1024 = (3*u+1)%1024 := by omega
      have hq : ratio a b = 3*ratio (a+1) b := by
        unfold ratio
        rw [pow_succ]
        field_simp
      apply Runs.up
      apply ht _ (Nat.mod_lt _ (by decide)) (by omega) hm hy (by omega) (by omega)
        (C:=3*C-1)
      · rw [hq,he]
        push_cast
        ring
      · linarith
      · exact ⟨w,hw,liftU_sound jl jh⟩
  · split at h
    · rename_i hEven
      obtain ⟨w,hw,hw'⟩ := List.mem_flatMap.mp h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw'
      rcases b with _|b
      · omega
      have hq : ratio (a) (b+1) = 2*ratio a b := by
        unfold ratio
        rw [pow_succ]
        ring
      have ex : x = 2*(x/2) := by omega
      have ex' : (x:ℚ) = 2*((x/2:ℕ):ℚ) := by exact_mod_cast ex
      have hwv := liftD_sound jl jh
      rw [ex]
      apply Runs.down
      apply ht _ (Nat.mod_lt _ (by decide)) (by omega) rfl hy (by omega) (by omega) (C:=C/2)
      · rw [he,hq,ex']
        ring
      · linarith
      · rcases (by omega : (x/2)%1024 = u/2 ∨ (x/2)%1024 = u/2+512) with e|e
        · rw [e]; exact ⟨w,hw,hwv.1⟩
        · rw [e]; exact ⟨v,hv,hwv.2⟩
    · contradiction

theorem menus_sound (k : ℕ) : Table k (menus k) := by
  induction k with
  | zero =>
    intro u hu
    simp only [menus,Array.getElem?_ofFn,dif_pos hu,Option.getD_some]
    exact seed_valid u
  | succ k ih =>
    intro u hu
    simp only [menus,Array.getElem?_ofFn,dif_pos hu,Option.getD_some]
    exact grow_valid ih hu

theorem starts_sound {k u n a b y : ℕ} {f : ℚ} (hc : test k = true)
    (hu : u < 1024) (good : ¬ Bad u) (hn : 20 ≤ n) (hm : n%1024 = u)
    (ha : k+2 ≤ a) (hb : k ≤ b) (hy : y%3 ≠ 0) (hR : 20 ≤ ratio a b)
    (h₁ : 0 ≤ f) (h₂ : f < 1) (he : ratio a b * y = n+f) :
    ∃ j : ℕ, j ≤ 14 ∧ Runs (n-j) a b y := by
  have ht := List.all_eq_true.mp hc u (List.mem_range.mpr hu)
  simp only [Bool.or_eq_true,decide_eq_true_eq,good,false_or,
    List.any_eq_true,Bool.and_eq_true] at ht
  obtain ⟨i,hi,hl,hh⟩ := ht
  have hl' : (i.lo:ℚ) ≤ 14*grid := by exact_mod_cast hl
  have hh' : (15:ℚ)*grid ≤ i.hi := by exact_mod_cast hh
  have hgp : (0:ℚ) < grid := by norm_num [grid]
  have h : Allowed (starts (menus k) u) ((grid:ℚ)*(14+f)) := by
    apply squash_sound
    refine ⟨i,hi,?_,?_⟩
    · linarith [mul_nonneg hgp.le h₁]
    · linarith [mul_lt_mul_of_pos_left h₂ hgp]
  obtain ⟨w,hw,wl,wh⟩ := h
  obtain ⟨j,hj,hj'⟩ := List.mem_flatMap.mp hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj'
  have hj' : j < 15 := List.mem_range.mp hj
  have hnm : (n-j)%1024 = (u+1024-j)%1024 := by omega
  refine ⟨j,by omega,?_⟩
  apply menus_sound k _ (Nat.mod_lt _ (by decide)) (by omega) hnm hy ha hb
    (C:=f+j)
  · rw [he,Nat.cast_sub (by omega : j ≤ n)]
    ring
  · have hj'' : (j:ℚ) ≤ 14 := by exact_mod_cast (by omega : j ≤ 14)
    linarith
  · simp only [move,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : j ≤ 14),
      Nat.cast_ofNat] at wl wh
    exact ⟨v,hv,by linarith,by linarith⟩

theorem one_target {k a b y : ℕ} (hc : test k = true)
    (ha : k+2 ≤ a) (hb : k ≤ b) (hy : y%3 ≠ 0) (hR : 20 ≤ ratio a b)
    (h : ¬ Bad (⌊ratio a b*y⌋₊ % 1024)) :
    ∃ j : ℕ, j ≤ 14 ∧ Runs (⌊ratio a b*y⌋₊-j) a b y := by
  let t := ratio a b*y
  have hy' : (1:ℚ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
  have h₁ : 20 ≤ t := by
    unfold t
    nlinarith
  have hn : 20 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; exact h₁)
  have h₂ := Nat.floor_le (by linarith : 0 ≤ t)
  have h₃ := Nat.lt_floor_add_one t
  apply starts_sound hc (Nat.mod_lt _ (by decide)) h hn rfl ha hb hy hR
    (f:=t-⌊t⌋₊)
  · linarith
  · linarith
  · change t = _
    ring

theorem targets {t u : ℚ} (ht : 0 ≤ t) (hu : t+24 ≤ u) (hu' : u ≤ t+48) :
    ¬ Bad (⌊t⌋₊%1024) ∨ ¬ Bad (⌊u⌋₊%1024) := by
  have ht₁ := Nat.floor_le ht
  have ht₂ := Nat.lt_floor_add_one t
  have hu₁ := Nat.floor_le (by linarith : 0 ≤ u)
  have hu₂ := Nat.lt_floor_add_one u
  have hl : (⌊t⌋₊:ℚ) + 24 < (⌊u⌋₊:ℚ)+1 := by linarith
  have hh : (⌊u⌋₊:ℚ) < (⌊t⌋₊:ℚ) + 49 := by linarith
  have h₁ : ⌊t⌋₊ + 24 < ⌊u⌋₊+1 := by exact_mod_cast hl
  have h₂ : ⌊u⌋₊ < ⌊t⌋₊ + 49 := by exact_mod_cast hh
  unfold Bad
  omega

/-- Only the input of the finite calculation is a hypothesis here. -/
theorem restart_of_test (hc : test 12 = true)
    {a b y : ℕ} (ha : 14 ≤ a) (hb : 12 ≤ b) (hy : y%3 ≠ 0)
    (hl : 72 ≤ ratio a b) (hh : ratio a b ≤ 144) :
    (∃ k : ℕ, k ≤ 14 ∧ Runs (⌊ratio a b*y⌋₊-k) a b y) ∨
    (∃ k : ℕ, k ≤ 14 ∧ Runs (⌊ratio a b*(3*y+1)/3⌋₊-k) (a+1) b (3*y+1)) := by
  have hq : ratio (a+1) b = ratio a b/3 := by
    unfold ratio
    rw [pow_succ]
    field_simp
  have he : ratio (a+1) b * ((3*y+1:ℕ):ℚ) = ratio a b*y+ratio a b/3 := by
    rw [hq]
    push_cast
    ring
  have ht : 0 ≤ ratio a b*y := mul_nonneg (ratio_pos _ _).le (by positivity)
  obtain h|h := targets (u:=ratio (a+1) b*((3*y+1:ℕ):ℚ))
    ht (by linarith) (by linarith)
  · exact .inl (one_target hc ha hb hy (by linarith) h)
  · have ht' := one_target hc (by omega : 12+2 ≤ a+1) hb (by omega : (3*y+1)%3 ≠ 0)
      (by linarith : 20 ≤ ratio (a+1) b) h
    rw [he] at ht'
    have he' : ratio a b*(3*y+1)/3 = ratio a b*y+ratio a b/3 := by ring
    rw [he']
    exact .inr ht'

end Bounds.Backward

open RelaxedCollatz

/-- Two possible targets for bounded shifts of a prescribed start.
The counts include every step. This does not assert any density limit. -/
theorem Bounds.restart {a b y : ℕ} (ha : 14 ≤ a) (hb : 12 ≤ b) (hy : y%3 ≠ 0)
    (hl : 72 ≤ ratio a b) (hh : ratio a b ≤ 144) :
    (∃ k : ℕ, k ≤ 14 ∧ Runs
      (⌊ratio a b*y⌋₊-k) a b y) ∨
    (∃ k : ℕ, k ≤ 14 ∧ Runs
      (⌊ratio a b*(3*y+1)/3⌋₊-k) (a+1) b (3*y+1)) :=
  Backward.restart_of_test (by native_decide) ha hb hy hl hh
