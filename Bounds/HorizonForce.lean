import Bounds.Horizon
import Bounds.PrefixLower
import Bounds.Lower

/-! A lower estimate on shortest paths, conditional on an arbitrary
low binary word and excluding a single family of record events. -/
noncomputable section
namespace Bounds.Horizon
open RelaxedCollatz Real Density Trade Progression Prefix

variable {G d y a b z e i j f B M T h : ℕ} {S D t p : ℝ}

def bits (A M : ℕ) : ℝ := M*log 2 + A*log 3

def target (G B d M : ℕ) : ℝ :=
  B + (best B d:ℝ) + speed * bits (best B d+G) M

lemma reach (hy : 0 < y) :
    ∃ a z e i j f, Trace (input G B d y) a B z e ∧ Trace z i j 1 f ∧
      a+B+i+j = tau (input G B d y) := by
  have hx : 0 < input G B d y := by unfold input; positivity
  obtain ⟨a,b,p,hp⟩ := steps_runs (tau_attained hx)
  have h₁ : 2^B ≤ 2^b := by
    have hu := (product_bounds p hx).1
    rw [Nat.mul_one] at hu
    exact ((Nat.le_mul_of_pos_right _ (show 0 < 3^G*y by positivity)).trans
      (Nat.le_add_left _ d)).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans hu)
  have hb : B ≤ b := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mp h₁
  obtain ⟨u,v,z,q,w,he⟩ := split_down p hb
  obtain ⟨_,q'⟩ := trace_of_runs q
  obtain ⟨_,w'⟩ := trace_of_runs w
  exact ⟨_,_,_,_,_,_,q',w',by omega⟩

lemma force (hS : 1 ≤ S) (hg : Guard S) (hy : 2^M ≤ 2*y)
    (hm : log S + 2 * log 2 ≤ M*log 2)
    (s : Setting D 0 t p) (hh : 0 < h)
    (htime : D*log 2 ≤ (1+p-D*drift p)*h)
    (good : ¬ Bad (Price.Cut t p h) G B d h T y)
    (hT : tau (input G B d y) ≤ T) :
    (B:ℝ) + best B d + D*(bits (best B d+G) M - log S - (h+4:ℝ)*log 2)
    ≤ tau (input G B d y) := by
  let x := input G B d y
  let A := best B d
  have h₀ : 0 < (2:ℕ)^M := by positivity
  have hyp : 0 < y := by omega
  have hx : 0 < x := by unfold x input; positivity
  have hs : 0 < S := by linarith
  have he : best B x = A := by simp [x,input,A,best_shift]
  have hz : 0 < slope A B / S := div_pos (slope_pos ..) hs
  obtain ⟨a,z,e,i,j,f,q,w,heq⟩ := reach (G:=G) (d:=d) (B:=B) hyp
  have hlo : bits (A+G) M - log S - log 2 ≤ log x + log (slope A B / S) := by
    have h₁ : (2^B * 3^G) * 2^M ≤ 2*x := by
      have hu := Nat.mul_le_mul_left (2^B*3^G) hy
      rw [mul_left_comm] at hu
      simp only [x,input,←Nat.mul_assoc]
      linarith only [hu,Nat.zero_le d]
    have h₂ := log_le_log (by positivity : 0 < (↑((2^B * 3^G) * 2^M : ℕ):ℝ)) (Nat.cast_le.mpr h₁)
    push_cast at h₂
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
      log_mul (by norm_num) (by positivity)] at h₂
    rw [log_div (slope_pos ..).ne' hs.ne',slope_log,bits,Nat.cast_add]
    linarith only [h₂]
  have hb : 2 ≤ slope A B / S * x := by
    rw [← log_le_log_iff (by norm_num) (mul_pos hz (by positivity)),
      log_mul hz.ne' (by positivity)]
    unfold bits at hlo
    linarith only [hlo,hm,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (A+G))
      (log_nonneg (by norm_num : (1:ℝ) ≤ 3))]
  have hf := force_any hz q (fun r hl _ =>
    (div_le_iff₀' hs).mpr (by rw [←he]; exact hg r.runs hl)) hx hb w s hh htime good
      (heq.trans_le hT)
  have ha : (best B d:ℝ) ≤ a := by
    change (A:ℝ) ≤ a
    rw [←he]
    exact_mod_cast best_le q.runs
  rw [←heq]
  push_cast
  dsimp [x,A] at hf hlo
  linarith only [hf,ha,mul_le_mul_of_nonneg_left hlo s.rate.le]

end Bounds.Horizon
