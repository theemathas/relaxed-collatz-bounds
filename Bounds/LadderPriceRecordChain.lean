import Bounds.LadderPriceRecordPassage

/-!
# A sequence of weighted first-passage states

The first two coordinates count all ups and even-input ups.
Monotonicity and the one-sided Lipschitz condition continue
beyond the last level by keeping those coordinates constant.
-/

noncomputable section
namespace Bounds.Price
open Density

variable {t c : ℝ} {x y a b e i j m : ℕ} {f g w : ℕ → ℕ}

def clock (t c : ℝ) (f g : ℕ → ℕ) (i : ℕ) :=
  i+ticks t c (f i) (g i)

structure Chain (t c : ℝ) (x a m : ℕ) (f g w : ℕ → ℕ) : Prop where
  mono : Monotone f
  le : ∀ i, f i ≤ a
  gm : Monotone g
  gl : ∀ i, g i ≤ f i
  lip : ∀ {i j}, i ≤ j → g j-g i ≤ f j-f i
  initial : ∀ i ≤ m, Speed.Tight x (f i) (clock t c f g i) (w i)
  edge : ∀ i < m, Trace (w i) (f (i+1)-f i)
    (clock t c f g (i+1)-clock t c f g i) (w (i+1)) (g (i+1)-g i)
  rise : ∀ i < m, f i < f (i+1) → ∃ E ≤ g (i+1)-g i,
    Trace (3*w i+1) (f (i+1)-f i-1) (clock t c f g (i+1)-clock t c f g i)
      (w (i+1)) E

private structure State where
  up : ℕ
  ex : ℕ
  atPoint : ℕ

private def State.time (s : State) (t c : ℝ) (i : ℕ) :=
  i+ticks t c s.up s.ex

private structure Admissible (t c : ℝ) (x y a b e m i : ℕ) (s : State) : Prop where
  up : s.up ≤ a
  ex : s.ex ≤ e
  cost : s.ex ≤ s.up
  time : i ≤ m → s.time t c i ≤ b
  initial : i ≤ m → Speed.Tight x s.up (s.time t c i) s.atPoint
  tail : i ≤ m → Trace s.atPoint (a-s.up) (b-s.time t c i) y (e-s.ex)

private structure Next (t c : ℝ) (m i : ℕ) (s r : State) : Prop where
  up : s.up ≤ r.up
  ex : s.ex ≤ r.ex
  lip : r.ex-s.ex ≤ r.up-s.up
  edge : i < m → Trace s.atPoint (r.up-s.up)
    (r.time t c (i+1)-s.time t c i) r.atPoint (r.ex-s.ex)
  rise : i < m → s.up < r.up → ∃ E ≤ r.ex-s.ex,
    Trace (3*s.atPoint+1) (r.up-s.up-1) (r.time t c (i+1)-s.time t c i) r.atPoint E

private theorem advance (ht : 0 ≤ t) (hc : 2 ≤ c)
    (hm : m+ticks t c a e ≤ b) {s : State}
    (hs : Admissible t c x y a b e m i s) :
    ∃ r, Admissible t c x y a b e m (i+1) r ∧ Next t c m i s r := by
  by_cases hi : i < m
  swap
  · exact ⟨s,⟨hs.up,hs.ex,hs.cost,by omega,by omega,by omega⟩,
      ⟨le_rfl,le_rfl,by have := hs.cost; omega,by omega,by omega⟩⟩
  have hpre := hs.initial hi.le
  have h₀ : s.time t c i < i+1+ticks t c s.up s.ex := by unfold State.time; omega
  have hclock := hs.time hi.le
  have h₁ : i+1+ticks t c (s.up+(a-s.up)) (s.ex+(e-s.ex)) ≤
      s.time t c i + (b-s.time t c i) := by
    rw [Nat.add_sub_of_le hs.up,Nat.add_sub_of_le hs.ex,Nat.add_sub_of_le hclock]
    exact (Nat.add_le_add_right hi _).trans hm
  obtain ⟨A,B,E,z,hA,hB,hE,hz,h₁',h₂,h₃,h₄⟩ :=
    passage ht hc (hs.tail hi.le) h₀ h₁
  let r : State := ⟨s.up+A,s.ex+E,z⟩
  have hu : r.up-s.up=A := Nat.add_sub_cancel_left ..
  have he : r.ex-s.ex=E := Nat.add_sub_cancel_left ..
  have htime : r.time t c (i+1) = s.time t c i+B := hz
  have hd : r.time t c (i+1)-s.time t c i=B := by rw [htime,Nat.add_sub_cancel_left]
  have hEA := h₂.exceptions
  refine ⟨r,⟨?_,?_,?_,fun _ => ?_,fun _ => ?_,fun _ => ?_⟩,
    ⟨Nat.le_add_right ..,Nat.le_add_right ..,?_,fun _ => ?_,fun _ hg => ?_⟩⟩
  · exact (Nat.add_le_add_left hA _).trans (Nat.add_sub_of_le hs.up).le
  · exact (Nat.add_le_add_left hE _).trans (Nat.add_sub_of_le hs.ex).le
  · exact Nat.add_le_add hs.cost hEA
  · rw [htime]
    exact (Nat.add_le_add_left hB _).trans (Nat.add_sub_of_le hclock).le
  · rw [htime]
    exact hpre.append h₁'
  · rw [htime]
    change Trace z (a-(s.up+A)) (b-(s.time t c i+B)) y (e-(s.ex+E))
    simp only [← Nat.sub_sub]
    exact h₃
  · rwa [he,hu]
  · rw [hu,hd,he]
    exact h₂
  · rw [hu,hd,he]
    exact h₄ (by unfold State.time; exact Nat.add_right_comm ..) (hu ▸ Nat.sub_pos_of_lt hg)

theorem chain (ht : 0 ≤ t) (hc : 2 ≤ c) (p : Trace x a b y e)
    (hm : m+ticks t c a e ≤ b) :
    ∃ f g w, Chain t c x a m f g w := by
  let Valid i := {s : State // Admissible t c x y a b e m i s}
  let start : Valid 0 :=
    ⟨⟨0,0,x⟩,Nat.zero_le _,Nat.zero_le _,le_rfl,
      by simp [State.time,ticks],fun _ => by simpa [State.time,ticks] using Speed.Tight.nil x,
      fun _ => by simpa [State.time,ticks] using p⟩
  let step (i : ℕ) (s : Valid i) : Valid (i+1) :=
    ⟨Classical.choose (advance ht hc hm s.property),
      (Classical.choose_spec (advance ht hc hm s.property)).1⟩
  let seq (i : ℕ) : Valid i := Nat.rec (motive:=Valid) start step i
  have hs (i : ℕ) : Next t c m i (seq i).val (seq (i+1)).val :=
    (Classical.choose_spec (advance ht hc hm (seq i).property)).2
  let f := fun i => (seq i).val.up
  let g := fun i => (seq i).val.ex
  let w := fun i => (seq i).val.atPoint
  have hmono : Monotone f := monotone_nat_of_le_succ (fun i => (hs i).up)
  have gmono : Monotone g := monotone_nat_of_le_succ (fun i => (hs i).ex)
  refine ⟨f,g,w,hmono,fun i => (seq i).property.up,gmono,fun i => (seq i).property.cost,
    ?_,fun i => (seq i).property.initial,fun i => (hs i).edge,fun i => (hs i).rise⟩
  intro i j hij
  induction j,hij using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have h₁ := hmono h
    have h₂ := gmono h
    have h₃ : g (j+1)-g j ≤ f (j+1)-f j := (hs j).lip
    have h₄ := hmono (show j ≤ j+1 by omega)
    have h₅ := gmono (show j ≤ j+1 by omega)
    omega

theorem Chain.time (s : Chain t c x a m f g w) (ht : 0 ≤ t) (hc : 2 ≤ c) (hi : i ≤ j) :
    clock t c f g i ≤ clock t c f g j :=
  Nat.add_le_add hi (ticks_mono ht hc (s.mono hi) (s.gm hi))

theorem Chain.segment (s : Chain t c x a m f g w) (ht : 0 ≤ t) (hc : 2 ≤ c)
    (hi : i ≤ j) (hj : j ≤ m) :
    Trace (w i) (f j-f i) (clock t c f g j-clock t c f g i) (w j) (g j-g i) := by
  induction j,hi using Nat.le_induction with
  | base => simp [Trace.nil]
  | succ j h ih =>
    have p := (ih (by omega)).append (s.edge j hj)
    have h₁ := s.mono h
    have h₂ := s.mono (show j ≤ j+1 by omega)
    have h₃ := s.time ht hc h
    have h₄ := s.time ht hc (show j ≤ j+1 by omega)
    have h₅ := s.gm h
    have h₆ := s.gm (show j ≤ j+1 by omega)
    rwa [show f j-f i+(f (j+1)-f j) = f (j+1)-f i by omega,
      show clock t c f g j-clock t c f g i+(clock t c f g (j+1)-clock t c f g j) =
        clock t c f g (j+1)-clock t c f g i by omega,
      show g j-g i+(g (j+1)-g j) = g (j+1)-g i by omega] at p

theorem Chain.skip (s : Chain t c x a m f g w) (ht : 0 ≤ t) (hc : 2 ≤ c)
    (hi : i < j) (hj : j ≤ m) (hu : f i < f (i+1)) :
    ∃ E ≤ g j-g i,
      Trace (3*w i+1) (f j-f i-1) (clock t c f g j-clock t c f g i) (w j) E := by
  obtain ⟨E,hE,q⟩ := s.rise i (by omega) hu
  have p := q.append (s.segment ht hc hi hj)
  have h₁ := s.mono (show i+1 ≤ j from hi)
  have h₂ := s.time ht hc (show i+1 ≤ j from hi)
  have h₃ := s.time ht hc (show i ≤ i+1 by omega)
  have h₄ := s.gm (show i+1 ≤ j from hi)
  have h₅ := s.gm (show i ≤ i+1 by omega)
  refine ⟨E+(g j-g (i+1)),by omega,?_⟩
  rwa [show f (i+1)-f i-1+(f j-f (i+1)) = f j-f i-1 by omega,
    show clock t c f g (i+1)-clock t c f g i+(clock t c f g j-clock t c f g (i+1)) =
      clock t c f g j-clock t c f g i by omega] at p

end Bounds.Price
