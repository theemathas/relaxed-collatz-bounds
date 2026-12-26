import Bounds.HorizonSteer

/-! Steering the minimum up count to track a prescribed profile,
uniformly in the horizon and the previously fixed low bits. -/
noncomputable section
namespace Bounds.Steer
open Density Real

variable {x i n k K : ℕ}

def err (x i k : ℕ) (f : ℕ → ℝ) : ℝ := best (i+k) x * log 3 - f k

lemma until_zero (g : ℕ → ℝ) (hz : g 0 ≤ 0) (hn : 0 < n)
    (h : ∀ k, g (k+1) ≤ g k + log 3) :
    ∃ m, 0 < m ∧ m ≤ n ∧ (m=n ∨ 0 ≤ g m) ∧ ∀ k ≤ m, g k ≤ log 3 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hp := log_pos (by norm_num : (1:ℝ) < 3)
    by_cases he : n=0
    · subst n
      refine ⟨1,by decide,le_rfl,.inl rfl,?_⟩
      intro k hk
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
      · linarith
      · linarith [h 0]
    obtain ⟨m,hm,hm',h₁,h₂⟩ := ih (by omega)
    by_cases hg : 0 ≤ g m
    · exact ⟨m,hm,by omega,.inr hg,h₂⟩
    have hmn := h₁.resolve_right hg
    subst m
    refine ⟨n+1,by omega,le_rfl,.inl rfl,?_⟩
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl|hw
    · linarith only [hg,h n]
    exact h₂ k (by omega)

def Profile (f : ℕ → ℝ) : Prop :=
  ∀ j, f j ≤ f (j+1) ∧ f (j+1) ≤ f j+log 2

variable {f : ℕ → ℝ}

lemma margins (h : Profile f) (k : ℕ) :
    f 0 ≤ f k ∧ f k ≤ f 0+k*log 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    constructor <;> linarith [h k]

lemma swing (h : Profile f) (x i k : ℕ) :
    err x i k f - log 3 ≤ err x i (k+1) f ∧
    err x i (k+1) f ≤ err x i k f + log 3 := by
  obtain ⟨y,p⟩ := best_run (i+k) x
  obtain ⟨z,q⟩ := best_run 1 y
  have h₁ : best (i+(k+1)) x ≤ best (i+k) x + 1 := by
    rw [← Nat.add_assoc]
    exact (best_le (p.append q)).trans (Nat.add_le_add_left (best_bound 1 y) _)
  have h₂ := best_mono (show i+k ≤ i+(k+1) by omega) x
  have hp := log_pos (by norm_num : (1:ℝ) < 3)
  have hl := log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤3)
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h₁) hp.le
  have h₄ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h₂) hp.le
  push_cast at h₃
  unfold err
  constructor <;> linarith [h k]

def width (K : ℕ) := log 3 + log (2*K+1:ℝ)

lemma step (hK : Narrow K) (h : Profile f) (hn : 0 < n)
    (he : |err x i 0 f| ≤ log 3) :
    ∃ y m, y ≡ x [MOD 2^i] ∧ 0<m ∧ m≤n ∧
      (m=n ∨ |err y i m f| ≤ log 3) ∧ ∀ k ≤ m, |err y i k f| ≤ width K := by
  have hl : 0 ≤ log (2*K+1:ℝ) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) K])
  have hp := log_pos (by norm_num : (1:ℝ) < 3)
  rw [abs_le] at he
  simp only [err,Nat.add_zero] at he
  rcases le_total ((best i x:ℝ)*log 3) (f 0) with ht|ht
  · obtain ⟨j,_,hj⟩ := hard hK i x n
    let y := x+2^i*j
    have hy : best i y = best i x := best_shift ..
    obtain ⟨m,hm,hm',ha,hb⟩ := until_zero (fun k => err y i k f)
      (by simp only [err,Nat.add_zero,hy];linarith) hn (fun k => (swing h y i k).2)
    refine ⟨y,m,by simp [Nat.ModEq,y],hm,hm',ha.imp_right (fun hz => abs_le.mpr
      ⟨by linarith,hb m le_rfl⟩),?_⟩
    intro k hk
    rw [abs_le,width]
    refine ⟨?_,(hb k hk).trans (by linarith)⟩
    have hw : (2:ℝ)^k ≤ 3^(best (i+k) y-best i x)*(2*K+1:ℝ) := by
      exact_mod_cast hj k (hk.trans hm')
    have hs := log_le_log (by positivity) hw
    have hm₁ := hy.ge.trans (best_mono (Nat.le_add_right i k) y)
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_sub hm₁] at hs
    unfold err
    linarith only [hs,he,(margins h k).2]
  obtain ⟨j,_,hj⟩ := flat i x n
  let y := x+2^i*j
  have hy : best i y = best i x := best_shift ..
  obtain ⟨m,hm,hm',ha,hb⟩ := until_zero (fun k => -err y i k f)
    (by simp only [err,Nat.add_zero,hy];linarith) hn (fun k => by linarith [(swing h y i k).1])
  refine ⟨y,m,by simp [Nat.ModEq,y],hm,hm',ha.imp_right (fun hz => abs_le.mpr
    ⟨by linarith [hb m le_rfl],by linarith⟩),?_⟩
  intro k hk
  rw [abs_le,width]
  refine ⟨by linarith [hb k hk],?_⟩
  have hw : best (i+k) y ≤ best i x := (best_mono (show i+k ≤ i+n by omega) y).trans hj
  unfold err
  linarith only [he,hl,(margins h k).1,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hw) hp.le]

theorem follow (hK : Narrow K) (h : Profile f) (he : |err x i 0 f| ≤ log 3) (n : ℕ) :
    ∃ z, z ≡ x [MOD 2^i] ∧ ∀ k ≤ n, |err z i k f| ≤ width K := by
  induction n using Nat.strong_induction_on generalizing x i f with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · refine ⟨x,Nat.ModEq.refl _,?_⟩
      intro k hk
      have hl : 0 ≤ log (2*K+1:ℝ) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) K])
      rw [Nat.eq_zero_of_le_zero hk,width]
      linarith only [hl,he]
    obtain ⟨y,m,hy,hm,hm',ha,hb⟩ := step hK h hn he
    rcases ha with rfl|ha
    · exact ⟨y,hy,hb⟩
    let g := fun j => f (m+j)
    have hg : Profile g := fun j => by simpa only [g,Nat.add_assoc] using h (m+j)
    have hs : |err y (i+m) 0 g| ≤ log 3 := by simpa [err,g] using ha
    obtain ⟨z,hz,hw⟩ := ih (n-m) (by omega) hg hs
    refine ⟨z,(hz.of_dvd (pow_dvd_pow _ (by omega))).trans hy,?_⟩
    intro k hk
    rcases le_total k m with hl|hl
    · unfold err
      rw [best_modEq (hz.of_dvd (pow_dvd_pow _ (show i+k ≤ i+m by omega)))]
      exact hb k hl
    simpa only [err,g,Nat.add_assoc,Nat.add_sub_of_le hl] using hw (k-m) (by omega)

theorem track :
    ∃ C : ℝ, 0<C ∧ ∀ i x n : ℕ, x < 2^i → ∀ f : ℕ → ℝ, f 0 = 0 → Profile f →
    ∃ z < 2^(i+n), z ≡ x [MOD 2^i] ∧ ∀ k ≤ n,
      |((best (i+k) z:ℝ) - best i x)*log 3 - f k| ≤ C := by
  obtain ⟨K,hK⟩ := narrow
  have hl : 0 ≤ log (2*K+1:ℝ) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) K])
  have hp := log_pos (by norm_num : (1:ℝ) < 3)
  refine ⟨width K,by unfold width; linarith,?_⟩
  intro i x n _ f hf h
  let g := fun j => f j+best i x*log 3
  have hg : Profile g := by intro j; unfold g; constructor <;> linarith [h j]
  have he : |err x i 0 g| ≤ log 3 := by simp [err,g,hf,hp.le]
  obtain ⟨z,hz,hw⟩ := follow hK hg he n
  have ht : z%2^(i+n) ≡ z [MOD 2^(i+n)] := Nat.mod_modEq ..
  refine ⟨_,Nat.mod_lt _ (by positivity),(ht.of_dvd (pow_dvd_pow _ (by omega))).trans hz,?_⟩
  intro k hk
  rw [best_modEq (ht.of_dvd (pow_dvd_pow _ (show i+k ≤ i+n by omega))),
    sub_mul,sub_sub,add_comm (_*log 3)]
  exact hw k hk

#print axioms track
end Bounds.Steer
