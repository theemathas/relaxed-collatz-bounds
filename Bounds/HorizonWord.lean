import Bounds.HorizonTrack

/-! Consistent infinite binary continuations via a finite branching
argument. Such a word need not be the expansion of a natural number. -/
noncomputable section
namespace Bounds.Steer
open Density Filter Real

def Word (i : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ k, w k < 2^(i+k) ∧ w (k+1) ≡ w k [MOD 2^(i+k)]

lemma compact (i x : ℕ) (hx : x<2^i) (u : ℕ → ℕ)
    (hu : ∀ n, u n ≡ x [MOD 2^i]) :
    ∃ w, w 0=x ∧ Word i w ∧ ∀ k, ∃ᶠ n in atTop, u n ≡ w k [MOD 2^(i+k)] := by
  let S := fun k : ℕ => {y : ℕ // y<2^(i+k) ∧ ∃ᶠ n in atTop, u n ≡ y [MOD 2^(i+k)]}
  have next (k : ℕ) (y : S k) :
      ∃ z : S (k+1), z.val ≡ y.val [MOD 2^(i+k)] := by
    have hs : ∃ᶠ n in atTop, ∃ z : Fin (2^(i+(k+1))), u n ≡ z.val [MOD 2^(i+(k+1))] ∧
        u n ≡ y.val [MOD 2^(i+k)] := by
      exact y.property.2.mono fun n h =>
        ⟨⟨u n%2^(i+(k+1)),Nat.mod_lt _ (by positivity)⟩,(Nat.mod_modEq ..).symm,h⟩
    obtain ⟨z,hz⟩ := frequently_exists.mp hs
    obtain ⟨n,ha,hb⟩ := hz.exists
    exact ⟨⟨z.val,z.isLt,hz.mono fun _ h => h.1⟩,
      (ha.symm.of_dvd (pow_dvd_pow _ (by omega))).trans hb⟩
  let start : S 0 := ⟨x,hx,(Eventually.of_forall hu).frequently⟩
  let a : ∀ k, S k := Nat.rec (motive:=S) start (fun k y => (next k y).choose)
  exact ⟨fun k => (a k).val,rfl,fun k => ⟨(a k).property.1,(next k (a k)).choose_spec⟩,
    fun k => (a k).property.2⟩

def cost (i : ℕ) (w : ℕ → ℕ) (k : ℕ) : ℝ :=
  ((best (i+k) (w k):ℝ) - best i (w 0))*log 3

theorem infinite :
    ∃ C : ℝ, 0<C ∧ ∀ i x : ℕ, x < 2^i → ∀ f : ℕ → ℝ, f 0 = 0 → Profile f →
    ∃ w, w 0=x ∧ Word i w ∧ ∀ k, |cost i w k - f k| ≤ C := by
  obtain ⟨C,hc,h⟩ := track
  refine ⟨C,hc,?_⟩
  intro i x hx f hf hp
  choose u _ hu hw using fun n => h i x n hx f hf hp
  obtain ⟨w,h₀,ha,hb⟩ := compact i x hx u hu
  refine ⟨w,h₀,ha,?_⟩
  intro k
  obtain ⟨n,hz,hn⟩ := ((hb k).and_eventually (eventually_ge_atTop k)).exists
  rw [cost,h₀,←best_modEq hz]
  exact hw n k hn

#print axioms infinite
end Bounds.Steer
