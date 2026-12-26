import Bounds.LadderRatioSampleDigit
import Bounds.LadderRatioSamplePrimitive
import Bounds.LadderRatioSampleShift

/-!
# A low-degree, low-height algebraic obstruction

A simultaneous approximation along a complete geometric window
produces two recurrences by integer pigeonholing. The first has
low degree, the second has low height. Their common primitive
divisor inherits both features and evaluates very close to zero.
-/

namespace Bounds.Ratio
open Polynomial

theorem extract {N L H K d P Q E : ℕ} {r : ℚ} {T : ℕ}
    (hr : 1 ≤ r) (hr' : r ≤ 3) (hT : 1 ≤ T) (hT' : T ≤ 2^(2*L))
    (hK : 2*K+2 ≤ N) (hd : d ≤ K) (hN : N ≤ L)
    (hP : 10*L ≤ P*d) (hQ : 10*L ≤ Q*K) (hQ' : Q ≤ P)
    (hE : P + 10*N + E*d + 10 ≤ H)
    (hW : ∀ i : Fin N, ∃ y : ℤ, 2^H * |(T:ℚ)*r^i.val - (y:ℚ)| ≤ 1) :
    ∃ p : ℤ[X], Small p (2*K+Q) ∧ Irreducible (rat p) ∧
      0 < p.natDegree ∧ p.natDegree ≤ d ∧ (2:ℚ)^E * |eval r (rat p)| < 1 := by
  choose y hy using hW
  let W := fun i : ℕ => if hi : i < N then y ⟨i,hi⟩ else 0
  have hap : Approx W T r H N := by
    intro i hi
    simpa [W,hi] using hy ⟨i,hi⟩
  have hsize := hap.size hr hr' hT hT' hN
  obtain ⟨A,hA,hdA,hPA,h₀A⟩ :=
    sample_relation (by omega) hP (fun i hi => hsize i (by omega))
  obtain ⟨B,hB,hdB,hQB,h₀B⟩ :=
    sample_relation (by omega) hQ (fun i hi => hsize i (by omega))
  have ha := hap.recurs hr hr' hK (by omega) (hdA.trans hd) hPA h₀A
  have hb := hap.recurs hr hr' hK (by omega) hdB hQB h₀B
  have rat_ne (f : ℤ[X]) (hf : f ≠ 0) : rat f ≠ 0 := by
    intro he
    apply hf
    apply Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int
    simpa using he
  have ha₀ := rat_ne A hA
  have hb₀ := rat_ne B hB
  obtain ⟨g,hg,hg₁,hg₂,hg₃⟩ := common_recursion ha₀ hb₀
    (by rw [degree_rat]; omega) (by rw [degree_rat]; omega) ha hb
  obtain ⟨p,hp,hp₁,hp₂,hpr⟩ := primitive_read hA hB hg hg₁ hg₂ hg₃

  have hdeg := (natDegree_le_of_dvd hp₁ hA).trans hdA
  have hQ₂ : 2 ≤ Q := by
    by_contra! h
    have := Nat.mul_le_mul_right K (show Q ≤ 1 by omega)
    omega
  have small_factor (f : ℤ[X]) (hf : f ∣ B) : Small f (2*K+Q) := by
    have h' := hQB.factor hB (K:=K+1) (by omega) hf
    rwa [show K+1+(K+1+(Q-2))=2*K+Q by omega] at h'
  have he : 2*K+Q + N + E*p.natDegree < H := by
    have := Nat.mul_le_mul_left E hdeg
    omega
  have hv := hap.tiny hT he (by omega) (small_factor p hp₂) hpr
  obtain ⟨q,hq,hq₀,hq₁,hq₂⟩ := tiny_factor hp (one_le_pow₀ (by norm_num)) hv
  exact ⟨q,small_factor q (hq.trans hp₂),hq₀,hq₁,
    (natDegree_le_of_dvd hq hp).trans hdeg,hq₂⟩

end Bounds.Ratio
