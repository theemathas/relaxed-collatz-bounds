import Bounds.SpeedRecordTight

/-! Split a word at the first crossing of each tilted level. Tracking
the first operation of a nonempty up section is essential for the
second alternative in the restart lemma. -/

noncomputable section
namespace Bounds.Speed
open RelaxedCollatz

variable {c : ℝ} {x y a b i j m u v : ℕ}

theorem passage (hc : 2 ≤ c) (p : Runs x a b y)
    (h₁ : v < mark c i u) (h₂ : mark c i (u+a) ≤ v+b) :
    ∃ A B z, A ≤ a ∧ B ≤ b ∧ mark c i (u+A) = v+B ∧ Tight x A B z ∧
      Runs z (a-A) (b-B) y ∧ (v+1 = mark c i u → 0 < A → Runs (3*x+1) (A-1) B z) := by
  induction p generalizing u v with
  | nil => simp only [Nat.add_zero] at h₂; omega
  | @up x y a b p ih =>
    have h := mark_add hc i u 1
    rw [show u+(a+1) = u+1+a by omega] at h₂
    obtain ⟨A,B,z,hA,hB,hz,t,r,_⟩ := ih (u:=u+1) (v:=v) (by omega) h₂
    rw [show u+1+A = u+(A+1) by omega] at hz
    have h' := mark_add hc i u (A+1)
    refine ⟨A+1,B,z,by omega,hB,hz,.up t (by omega),?_,fun _ _ => t.runs⟩
    rwa [Nat.succ_sub_succ_eq_sub]
  | @down x y a b p ih =>
    by_cases h : v+1 = mark c i u
    · refine ⟨0,1,x,by omega,by omega,h.symm,.down (.nil x),?_,by omega⟩
      simpa using p
    obtain ⟨A,B,z,hA,hB,hz,t,r,_⟩ := ih (u:=u) (v:=v+1) (by omega) (by omega)
    refine ⟨A,B+1,z,hA,by omega,by omega,.down t,?_,by omega⟩
    rwa [Nat.succ_sub_succ_eq_sub]

private theorem series {α : Type} {P : ℕ → α → Prop} {Q : ℕ → α → α → Prop}
    (start : ∃ x, P 0 x)
    (step : ∀ i x, P i x → ∃ y, P (i+1) y ∧ Q i x y) :
    ∃ f : ℕ → α, ∀ i, P i (f i) ∧ Q i (f i) (f (i+1)) := by
  classical
  obtain ⟨x,hx⟩ := start
  let next (i : ℕ) (x : {z // P i z}) : {z // P (i+1) z} :=
    ⟨_,(Classical.choose_spec (step i x.val x.property)).1⟩
  let f (i : ℕ) : {z // P i z} := Nat.rec (motive:=fun j => {z // P j z}) ⟨x,hx⟩ next i
  exact ⟨fun i => (f i).val,fun i =>
    ⟨(f i).property,(Classical.choose_spec (step i (f i).val (f i).property)).2⟩⟩

structure Chain (c : ℝ) (x a m : ℕ) (f w : ℕ → ℕ) : Prop where
  mono : Monotone f
  le : ∀ i, f i ≤ a
  initial : ∀ i ≤ m, Tight x (f i) (mark c i (f i)) (w i)
  edge : ∀ i < m, Runs (w i) (f (i+1)-f i)
    (mark c (i+1) (f (i+1))-mark c i (f i)) (w (i+1))
  rise : ∀ i < m, f i < f (i+1) → Runs (3*w i+1) (f (i+1)-f i-1)
    (mark c (i+1) (f (i+1))-mark c i (f i)) (w (i+1))

theorem chain (hc : 2 ≤ c) (p : Runs x a b y) (hm : mark c m a ≤ b) :
    ∃ f w, Chain c x a m f w := by
  let P (i : ℕ) (s : ℕ × ℕ) := s.1 ≤ a ∧ (i ≤ m →
    mark c i s.1 ≤ b ∧ Tight x s.1 (mark c i s.1) s.2 ∧
    Runs s.2 (a-s.1) (b-mark c i s.1) y)
  let Q (i : ℕ) (s t : ℕ × ℕ) := s.1 ≤ t.1 ∧ (i < m →
    Runs s.2 (t.1-s.1) (mark c (i+1) t.1-mark c i s.1) t.2 ∧
    (s.1 < t.1 → Runs (3*s.2+1) (t.1-s.1-1) (mark c (i+1) t.1-mark c i s.1) t.2))
  have h₀ : P 0 (0,x) := by
    simpa [P,mark,Tight.nil] using p
  have step (i : ℕ) (s : ℕ × ℕ) (hs : P i s) : ∃ t, P (i+1) t ∧ Q i s t := by
    by_cases hi : i < m
    swap
    · exact ⟨s,⟨hs.1,by omega⟩,⟨le_rfl,by omega⟩⟩
    obtain ⟨ha,hp⟩ := hs
    obtain ⟨hb,q,r⟩ := hp hi.le
    have he : mark c i s.1 + 1 = mark c (i+1) s.1 := by unfold mark; omega
    have hl : mark c (i+1) (s.1+(a-s.1)) ≤ mark c i s.1+(b-mark c i s.1) := by
      rw [Nat.add_sub_of_le ha,Nat.add_sub_of_le hb]
      exact (mark_mono hc hi le_rfl).trans hm
    obtain ⟨A,B,z,hA,hB,hz,t,g,hu⟩ :=
      passage hc r (v:=mark c i s.1) (i:=i+1) (u:=s.1) (by omega) hl
    refine ⟨(s.1+A,z),?_,?_⟩
    · simp only [P,hz,Nat.sub_add_eq]
      exact ⟨by omega,fun _ => ⟨by omega,q.append t,g⟩⟩
    · simp only [Q,hz,Nat.add_sub_cancel_left]
      exact ⟨by omega,fun _ => ⟨t.runs,fun h => hu he (by omega)⟩⟩
  obtain ⟨g,hg⟩ := series (P:=P) (Q:=Q) ⟨_,h₀⟩ step
  exact ⟨fun i => (g i).1,fun i => (g i).2,monotone_nat_of_le_succ (fun i => (hg i).2.1),
    fun i => (hg i).1.1,fun i hi => ((hg i).1.2 hi).2.1,
    fun i hi => ((hg i).2.2 hi).1,fun i hi => ((hg i).2.2 hi).2⟩

variable {f w : ℕ → ℕ}

theorem Chain.time (s : Chain c x a m f w) (hc : 2 ≤ c) (hi : i ≤ j) :
    mark c i (f i) ≤ mark c j (f j) :=
  mark_mono hc hi (s.mono hi)

theorem Chain.segment (s : Chain c x a m f w) (hc : 2 ≤ c) (hi : i ≤ j) (hj : j ≤ m) :
    Runs (w i) (f j-f i) (mark c j (f j)-mark c i (f i)) (w j) := by
  induction j,hi using Nat.le_induction with
  | base => simp [Runs.nil]
  | succ j h ih =>
    have p := (ih (by omega)).append (s.edge j hj)
    have h₁ := s.mono h
    have h₂ := s.mono (show j ≤ j+1 by omega)
    have h₃ := s.time hc h
    have h₄ := s.time hc (show j ≤ j+1 by omega)
    rwa [show f j-f i+(f (j+1)-f j) = f (j+1)-f i by omega,
      show mark c j (f j)-mark c i (f i)+(mark c (j+1) (f (j+1))-mark c j (f j)) =
        mark c (j+1) (f (j+1))-mark c i (f i) by omega] at p

theorem Chain.skip (s : Chain c x a m f w) (hc : 2 ≤ c) (hi : i < j) (hj : j ≤ m)
    (hu : f i < f (i+1)) :
    Runs (3*w i+1) (f j-f i-1) (mark c j (f j)-mark c i (f i)) (w j) := by
  have p := (s.rise i (by omega) hu).append (s.segment hc hi hj)
  have h₁ := s.mono (show i+1 ≤ j from hi)
  have h₂ := s.time hc (show i+1 ≤ j from hi)
  have h₃ := s.time hc (show i ≤ i+1 by omega)
  rwa [show f (i+1)-f i-1+(f j-f (i+1)) = f j-f i-1 by omega,
    show mark c (i+1) (f (i+1))-mark c i (f i)+(mark c j (f j)-mark c (i+1) (f (i+1))) =
      mark c j (f j)-mark c i (f i) by omega] at p

end Bounds.Speed
