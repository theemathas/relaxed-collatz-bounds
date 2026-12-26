import Bounds.Eliminate
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.Pigeonhole

/-! Shortening a rational linear combination by restricting the exponent ranges.
The coefficient c can vary across the rows. -/
namespace Bounds.Compression
open Finset RelaxedCollatz

structure Table (J : ℕ) where
  z : ℕ → ℤ
  c : ℕ → Fin J → ℤ
  a : ℕ → Fin J → ℕ
  b : ℕ → Fin J → ℕ

variable {J K L w : ℕ} {rows : Finset ℕ}

def Table.u (T : Table J) (r : ℕ) (j : Fin J) : ℚ :=
  T.c r j * ratio (T.a r j) (T.b r j)

def Table.Good (T : Table J) (K L r : ℕ) : Prop :=
  r < L ∧ 2^r ≤ |(T.z r:ℚ)| ∧ |(T.z r:ℚ)| ≤ 2^(r+K) ∧
  ∀ j, |(T.c r j:ℚ)| ≤ 2^K ∧ T.a r j ≤ K*L ∧ T.b r j ≤ K*L ∧
    1 ≤ (2:ℚ)^K * ratio (T.a r j) (T.b r j) ∧
    ratio (T.a r j) (T.b r j) ≤ 2^K

def Table.Narrow (T : Table J) (w : ℕ) (rows : Finset ℕ) : Prop :=
  ∃ a b : Fin J → ℕ, ∀ r ∈ rows, ∀ j,
    T.a r j ≤ a j ∧ a j ≤ T.a r j + w ∧
    b j ≤ T.b r j ∧ T.b r j ≤ b j + w

def Table.Spans (T : Table J) (s : Finset (Fin J)) (rows : Finset ℕ) : Prop :=
  ∃ c : Fin J → ℚ, ∀ r ∈ rows, (T.z r:ℚ) = ∑ j ∈ s, c j * T.u r j

def Table.ModSpan (T : Table J) (s : Finset (Fin J)) (rows : Finset ℕ)
    (A P : ℕ) : Prop :=
  ∃ c : Fin J → ℚ, ∀ r ∈ rows, Vanishes A P (T.z r - ∑ j ∈ s, c j * T.u r j)

theorem Table.Spans.modSpan {T : Table J} {s : Finset (Fin J)} (h : T.Spans s rows)
    (A P : ℕ) : T.ModSpan s rows A P := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun r hr => ?_⟩
  rw [hc r hr,sub_self]
  exact vanish_zero ..

theorem Table.Good.bound {T : Table J} {r : ℕ} (h : T.Good K L r) (j : Fin J) :
    |T.u r j| ≤ 2^(K+K) := by
  obtain ⟨hc,_,_,_,hu⟩ := h.2.2.2 j
  unfold Table.u
  exact mul_bound hc (by rwa [abs_of_pos (ratio_pos ..)])

theorem int_factor {a b m n : ℕ}
    (ha : a ≤ m) (ha' : m ≤ a+w) (hb : n ≤ b) (hb' : b ≤ n+w) :
    ∃ e : ℕ, (e:ℚ) = ratio a b / ratio m n ∧ (e:ℚ) ≤ 2^(3*w) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨2^j*3^i,?_,?_⟩
  · unfold ratio
    push_cast
    rw [pow_add,pow_add]
    field_simp
  · have he : 2^j*3^i ≤ 2^(3*w) := by
      calc
        _ ≤ 2^w*(2^2)^w := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          ((Nat.pow_le_pow_left (show 3 ≤ 2^2 by decide) i).trans
            (Nat.pow_le_pow_right (by decide) (by omega)))
        _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
    exact_mod_cast he

theorem scale_entry {a b m n : ℕ} {c : ℤ}
    (hk : K ≤ w) (hc : |(c:ℚ)| ≤ 2^K) (hl : 1 ≤ (2:ℚ)^K * ratio a b)
    (ha : a ≤ m) (ha' : m ≤ a+w) (hb : n ≤ b) (hb' : b ≤ n+w) :
    ∃ e : ℤ, c * ratio a b = (e:ℚ) * ratio m n ∧
      |(e:ℚ)| ≤ 2^(4*w) ∧ 1 ≤ 2^(4*w) * ratio m n := by
  obtain ⟨v,hv,hve⟩ := int_factor ha ha' hb hb'
  have eq := (eq_div_iff (ratio_pos m n).ne').mp hv
  refine ⟨c*v,?_,?_,?_⟩
  · push_cast
    rw [mul_assoc,eq]
  · push_cast
    exact (mul_bound hc (show |(v:ℚ)| ≤ 2^(3*w) by rwa [abs_of_nonneg (by positivity)])).trans
      (two_mono (by omega))
  · rw [← eq,← mul_assoc] at hl
    apply hl.trans
    apply mul_le_mul_of_nonneg_right _ (ratio_pos ..).le
    apply (mul_le_mul_of_nonneg_left hve (by positivity : 0 ≤ (2:ℚ)^K)).trans
    rw [← pow_add]
    exact two_mono (by omega)

theorem loss_mono {i j : ℕ} (h : i ≤ j) : loss i ≤ loss j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [loss]; omega

def overhead (J : ℕ) : ℕ := 4 * loss J + 4

theorem shorten {T : Table J} {s : Finset (Fin J)} {A P X : ℕ}
    (hw : 0 < w) (hk : K ≤ w) (hj : J ≤ w)
    (good : ∀ r ∈ rows, T.Good K L r)
    (hz : ∀ r ∈ rows, |(T.z r:ℚ)| ≤ 2^X)
    (thin : T.Narrow w rows) (hp : X + overhead J * w < P)
    (cong : T.ModSpan s rows A P) :
    ∃ b : Fin J → ℚ, (∀ r ∈ rows, (T.z r:ℚ) = ∑ j ∈ s, b j * T.u r j) ∧
      ∀ j ∈ s, |b j| ≤ 2^(X + overhead J * w) := by
  by_cases ne : rows.Nonempty
  swap
  · refine ⟨fun _ => 0,fun r hr => (ne ⟨r, hr⟩).elim,fun j _ => ?_⟩
    simp only [abs_zero]; positivity
  obtain ⟨m,n,h⟩ := thin
  let R := fun j => ratio (m j) (n j)
  have aux : ∀ r ∈ rows, ∀ j, ∃ e : ℤ,
      T.u r j = (e:ℚ)*R j ∧ |(e:ℚ)| ≤ 2^(4*w) ∧ 1 ≤ 2^(4*w)*R j := by
    intro r hr j
    obtain ⟨ha,ha',hb,hb'⟩ := h r hr j
    obtain ⟨hc,_,_,hl,_⟩ := (good r hr).2.2.2 j
    exact scale_entry hk hc hl ha ha' hb hb'
  choose! e he using aux
  obtain ⟨c,hc⟩ := cong
  have ev : ∀ r ∈ rows, Vanishes A P
      (T.z r - ∑ j ∈ s, c j * R j * (e r j:ℚ)) := by
    intro r hr
    have eq : (∑ j ∈ s, c j * R j * (e r j:ℚ)) = ∑ j ∈ s, c j * T.u r j := by
      apply sum_congr rfl
      intro j _
      rw [(he r hr j).1]
      ring
    rw [eq]
    exact hc r hr
  have hs : s.card ≤ J := by simpa using s.card_le_univ
  have hsz := (two_self s.card).trans (two_mono (show s.card ≤ 4*w by omega))
  have hle : X + loss s.card*(4*w) + 4*w ≤ X + overhead J*w := by
    unfold overhead
    have hh := Nat.mul_le_mul_right (4*w) (loss_mono hs)
    nlinarith
  obtain ⟨b,hb,bd⟩ := eliminate s rows A P X (4*w) T.z e (by omega) hsz hz
    (fun r hr j _ => (he r hr j).2.1) (by omega) (fun j => c j*R j) ev
  refine ⟨fun j => b j / R j,?_,?_⟩
  · intro r hr
    rw [hb r hr]
    apply sum_congr rfl
    intro j _
    have hne : R j ≠ 0 := (ratio_pos ..).ne'
    rw [(he r hr j).1]
    field_simp
  · intro j hj'
    obtain ⟨r,hr⟩ := ne
    have hrj : 0 < R j := ratio_pos ..
    rw [abs_div,abs_of_pos hrj]
    apply le_trans _ (two_mono hle)
    rw [pow_add _ _ (4*w),div_le_iff₀ hrj,mul_assoc]
    exact (bd j hj').trans (le_mul_of_one_le_right (by positivity) (he r hr j).2.2)

end Bounds.Compression
