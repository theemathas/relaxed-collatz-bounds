import Bounds.LadderClockPiece

/-!
# Direct uniform control to a terminal bit target

At each chosen record the square-root reserve contracts. Between two
records it pays for the maximal deviation, including trailing up steps.
-/

noncomputable section
namespace Bounds.Piece
open Real Density Variable Clock
open scoped Classical

variable {x y z a b i j T : ℕ} {M : ℝ}

def Kept (x : ℕ) (M : ℝ) (y : ℕ) :=
  ∃ a b, Mark x a b y 0 ∧ y ≤ x ∧ (a:ℝ)+b+fund M y ≤ fund M x ∧
    ∀ k ≤ a+b, (k:ℝ)+rate*log (Prefix.ordinary^[k] x) ≤ fund M x

theorem reserve (hm : 1≤M) {h : ℕ} (hh : log y ≤ 4*h)
    (hz : log z+h/50 ≤ log y) :
    1000000*√(M*log y)+10^9*√(M*log z) ≤ 10^9*√(M*log y) := by
  have hp := zero_le_one.trans hm
  have hy := log_nat_nonneg y
  have hs : √(M*log z) ≤ (1-1/500)*√(M*log y) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) (sqrt_nonneg _),?_⟩
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh hp,mul_le_mul_of_nonneg_left hz hp,mul_nonneg hp hy]
  linarith only [hs,sqrt_nonneg (M*log y)]

theorem onward (hm : 1≤M) (ht : (T:ℝ) ≤ exp M) (hx : 0 < x)
    (hx' : log x ≤ T) (hf : fund M x ≤ T) (hg : ¬ Dangerous M T x)
    (p : Kept x M y) (htall : 40000*M < log y) : ∃ z<y, Kept x M z := by
  obtain ⟨a,b,p,hy,hc,hv⟩ := p
  have hp := p.path.pos hx
  have hy' := (log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hy)).trans hx'
  have hb : a+b ≤ T := by
    have hh : 0 ≤ fund M y := add_nonneg (mul_nonneg rate_pos.le (log_nat_nonneg _))
      (mul_nonneg (by positivity) (sqrt_nonneg _))
    exact_mod_cast (show (a:ℝ)+b ≤ T by linarith only [hh,hc,hf])
  let h := ⌊log (y:ℝ)/3⌋₊
  have h₁ : (h:ℝ) ≤ log y/3 := Nat.floor_le (by linarith only [hm,htall])
  have h₂ : log y/3 < (h:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : 10000*M ≤ h := by linarith only [h₂,htall,hm]
  have hs := many hm T ht htall hy' p hb hg
    (by linarith only [h₁,htall,hm] : 2*(h:ℝ) ≤ log y) hh
  obtain ⟨w,q⟩ := ups_trace h y
  obtain ⟨i,j,z,r,hj,hz⟩ := descend hp
    (by linarith only [hm,hh] : 10000 ≤ (h:ℝ)) (by linarith only [h₁,htall,hm]) q hs.2
  have hz' : z<y := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [←log_lt_log_iff (Nat.cast_pos.mpr (r.path.pos hp)) (Nat.cast_pos.mpr hp)]
    linarith only [hz,hm,hh]
  have hw {l n m : ℕ} (s : Trace y l n m 0) (hn : n ≤ j) :
      (l:ℝ)+n+rate*log m ≤ rate*log y+1000000*√(M*log y) :=
    during hm T ht htall hy' hp p hb hg s (by
      linarith only [htall,h₁,hm,(Nat.cast_le (α:=ℝ)).mpr (hn.trans hj)])
  refine ⟨z,hz',_,_,p.append r,hz'.le.trans hy,?_,?_⟩
  · have h₃ := reserve hm (by linarith only [h₂,hh,hm] : log y ≤ 4*h) hz
    unfold fund at hc ⊢
    push_cast
    linarith only [h₃,hc,hw r.path le_rfl]
  intro k hk
  rcases le_total k (a+b) with hk'|hk'
  · exact hv _ hk'
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk'
  obtain ⟨c,g,v,f,s,hs',hu,hi⟩ := take_time r.path (i:=u) (by omega)
  rw [Nat.eq_zero_of_le_zero hs'] at s
  have hi' := hw s hi
  rw [add_comm (a+b),Function.iterate_add_apply,Prefix.iterate p.path rfl,←hu,Prefix.iterate s rfl]
  push_cast
  unfold fund at hc ⊢
  linarith only [hc,hi',sqrt_nonneg (M*log y)]

theorem arrive (hm : 1 ≤ M) (ht : (T:ℝ) ≤ exp M) (hx : 0 < x)
    (hx' : log x ≤ T) (hf : fund M x ≤ T) (hg : ¬ Dangerous M T x) :
    ∃ t : ℕ, log (Prefix.ordinary^[t] x) ≤ 40000*M ∧
      ∀ k ≤ t, (k:ℝ)+rate*log (Prefix.ordinary^[k] x) ≤ fund M x := by
  have hh : ∃ y, Kept x M y := by
    refine ⟨x,0,0,.nil _,le_rfl,by simp,fun k hk => ?_⟩
    have h : k=0 := by omega
    simp only [h,Function.iterate_zero_apply,Nat.cast_zero,zero_add,fund]
    exact le_add_of_nonneg_right (by positivity)
  have ha : log (Nat.find hh) ≤ 40000*M := by
    by_contra! htall
    obtain ⟨z,hz,h⟩ := onward hm ht hx hx' hf hg (Nat.find_spec hh) htall
    exact hz.not_ge (Nat.find_min' hh h)
  obtain ⟨a,b,p,_,_,hv⟩ := Nat.find_spec hh
  exact ⟨a+b,by rwa [Prefix.iterate p.path rfl],hv⟩

#print axioms arrive
end Bounds.Piece
