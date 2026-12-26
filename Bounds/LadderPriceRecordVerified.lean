import Bounds.LadderPriceRecordChain
import Bounds.SpeedRecordVerified
import Bounds.PriceMeanCost

/-!
# Restarting a weighted first passage

The restart certificate can replace the first up after a record.
That alternative is allowed one extra even-input up in the estimate.
-/

noncomputable section
namespace Bounds.Price
open RelaxedCollatz Density

variable {t c : ℝ} {x y a b e i j h m u : ℕ} {f g w : ℕ → ℕ}

theorem Chain.pure (s : Chain t c x a m f g w) (ht : 0 ≤ t) (hc : 2 ≤ c)
    (hi : i+h ≤ m) (hf : f (i+h) = f i) :
    ∃ l : ℕ, l ≤ 4 ∧ 2^h ∣ (3^(f i)*x/2^(clock t c f g i) + l) := by
  have hg : g (i+h) = g i := by
    have := s.lip (Nat.le_add_right i h)
    have := s.gm (Nat.le_add_right i h)
    omega
  obtain ⟨l,hl,he⟩ := (s.initial i (by omega)).read
  have p := (s.segment ht hc (Nat.le_add_right i h) hi).runs
  have heq : clock t c f g (i+h)-clock t c f g i=h := by
    unfold clock; rw [hg,hf]; omega
  rw [hf,heq] at p
  exact ⟨l,by omega,w (i+h),he.symm.trans (Speed.pure_down p (by omega))⟩

open Speed in
theorem Chain.join (s : Chain t c x a m f g w) (ht : 0 ≤ t) (hc : 2 ≤ c)
    (hi : i < j) (hj : j ≤ m) (hi' : 20 ≤ i) (hu : f i < f (i+1)) (h : u+14 ≤ f i) :
    let b := clock t c f g i - waitUp (f i-u)
    ∃ z l h : ℕ, l ≤ 1000 ∧ h ≤ 1000 ∧ z+h = 3^u*x/2^b + l ∧
      A t (clock t c f g j-b) z ≤ ((f j-u:ℕ):ℝ) + t*((g j-g i+(f i-u)+1:ℕ):ℝ) := by
  let d := f i-u
  let B := waitUp d
  have hd : 14 ≤ d := by unfold d; omega
  have hB : B ≤ clock t c f g i := by
    have := wait_upper (f i-u)
    have := ticks_min ht hc (f i) (g i)
    unfold clock B d
    omega
  have p := s.initial i (by omega)
  have hy := above p.runs (by omega)
  obtain ⟨hl,hh⟩ := wait_bounds d
  have hz := position p (u:=u) (by omega) hB
  let n := 3^u*x/2^(clock t c f g i-B)
  change (n:ℚ) ≤ ratio d B * w i ∧ ratio d B*w i < n+145 at hz
  have hm := s.time ht hc hi.le
  have hfi := s.mono hi.le
  have hfj := s.mono (show i+1 ≤ j from hi)
  have heq : B+(clock t c f g j-clock t c f g i) =
      clock t c f g j-(clock t c f g i-B) := by omega
  dsimp only
  rcases Bounds.restart hd (wait_lower hd) hy hl hh with ⟨k,hk,r⟩|⟨k,hk,r⟩
  · obtain ⟨l,h,hl',hh',he⟩ := shift_start hz.1 (by linarith [hz.2]) hk
    refine ⟨_,l,h,hl',hh',he,?_⟩
    obtain ⟨E,q⟩ := trace_of_runs r
    have hA := A_le t ht (q.append (s.segment ht hc hi.le hj))
    rw [heq,show d+(f j-f i)=f j-u by unfold d; omega] at hA
    have hE : E ≤ f i-u := q.exceptions
    exact hA.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (by omega : E+(g j-g i) ≤ g j-g i+(f i-u)+1)) ht))
  · have t₁ : (n:ℚ) ≤ ratio d B * (3*w i+1)/3 := by linarith [hz.1]
    have t₂ : ratio d B * (3*w i+1)/3 < (n:ℚ)+200 := by linarith [hz.2]
    obtain ⟨l,h,hl',hh',he⟩ := shift_start t₁ t₂ hk
    refine ⟨_,l,h,hl',hh',he,?_⟩
    obtain ⟨E,q⟩ := trace_of_runs r
    obtain ⟨F,hF,q'⟩ := s.skip ht hc hi hj hu
    have hA := A_le t ht (q.append q')
    rw [heq,show d+1+(f j-f i-1)=f j-u by unfold d; omega] at hA
    have hE : E ≤ f i-u+1 := q.exceptions
    exact hA.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (by omega : E+F ≤ g j-g i+(f i-u)+1)) ht))

theorem marks (ht : 0 ≤ t) (hc : 2 ≤ c) (p : Trace x a b y e)
    (hm : m+ticks t c a e ≤ b) :
    ∃ f g, Marks t c x a m f g := by
  obtain ⟨f,g,w,s⟩ := chain ht hc p hm
  exact ⟨f,g,s.mono,s.le,s.gm,s.gl,s.lip,fun _ _ => s.pure ht hc,
    fun _ _ _ => s.join ht hc⟩

#print axioms marks

end Bounds.Price
