import Bounds.PriceTest
import Bounds.PriceTicks
import Bounds.SpeedFrame

/-! Locating active sites with two counters. The extra record span
absorbs the full price of the newly prepended exceptions. -/
noncomputable section
namespace Bounds.Price
open Density Finset
open Speed (bucket span width waitUp bucket_mono bucket_le bucket_gap bucket_cap
  wait_bound wait_lip sites)
open scoped Classical

def low (t c : ℝ) (n i u v : ℕ) := i*n+ticks t c (u*n) (v*n) - 7
def start (t c : ℝ) (n z a e : ℕ) :=
  z+ticks t c a e - waitUp (a-bucket n a*n)

variable {t c : ℝ} {C A z n a b i j u v m x e d : ℕ} {f g : ℕ → ℕ}

theorem frame_lower (ht : 0 ≤ t) (hc : 2 ≤ c) (h : i*n ≤ z) (hu : u ≤ bucket n a)
    (hv : v ≤ bucket n e) : low t c n i u v ≤ start t c n z a e := by
  have h' := Nat.mul_le_mul_right n hu
  have h₁ := ticks_rise ht hc (h'.trans (bucket_le n a))
    ((Nat.mul_le_mul_right n hv).trans (bucket_le n e))
  have h₂ := wait_bound (a-bucket n a*n)
  unfold start low
  omega

theorem frame_strict (ht : 0 ≤ t) (hc : 2 ≤ c) (hz : 20 ≤ z) (hj : z < j)
    (hab : a ≤ b) (hed : e ≤ d) (he : bucket n a = bucket n b) :
    start t c n z a e < start t c n j b d := by
  have h₁ := wait_lip (a-bucket n a*n) (b-a)
  have h₂ := bucket_le n a
  have h₃ := ticks_rise ht hc hab hed
  have h₄ := ticks_min ht hc a e
  have h₅ := wait_bound (a-bucket n a*n)
  rw [show a-bucket n a*n + (b-a) = b-bucket n a*n by omega] at h₁
  unfold start
  rw [← he]
  omega

theorem frame_upper (ht : 0 ≤ t) (hc : 2 ≤ c) (hC : 2*c*(1+t) ≤ C) (hn : 14 ≤ n)
    (hb : b ≤ a+A*n) (hd : d ≤ e+A*n) :
    (i+span C)*n+ticks t c b d ≤ low t c n i (bucket n a) (bucket n e) + width C A*n := by
  have he := ticks_extra (a:=bucket n a*n) (e:=bucket n e*n) (n:=(A+2)*n) (b:=b) (f:=d)
    ht hc hC (by rw [add_mul]; have := bucket_cap hn a; omega)
    (by rw [add_mul]; have := bucket_cap hn e; omega)
  unfold low width
  simp only [add_mul,mul_assoc] at *
  omega

private theorem restart_cost (ht : 0 ≤ t) (hc : 2 ≤ c) (hC : 2*c*(1+t) ≤ C)
    (hn : 14 ≤ n) (hab : a ≤ b) (hed : e ≤ d) :
    c*(((b-bucket n a*n:ℕ):ℝ) + t*((d-e+(a-bucket n a*n)+1:ℕ):ℝ)) + ticks t c a e ≤
      (ticks t c b d:ℝ) + 2*C*n + n := by
  have hc' : 0 ≤ c := by linarith
  have h₁ := Nat.le_ceil (c*((b:ℝ)+t*d))
  have h₂ := Nat.ceil_lt_add_one (by positivity : 0 ≤ c*((a:ℝ)+t*e))
  have h₃ : (a:ℝ) ≤ (bucket n a:ℝ)*n + 2*n := by exact_mod_cast bucket_cap hn _
  have h₄ : (14:ℝ) ≤ n := by exact_mod_cast hn
  have h₅ : c*((a:ℝ)-(bucket n a:ℝ)*n+t*((a:ℝ)-(bucket n a:ℝ)*n+1)) ≤ 2*C*n := by
    linarith only [mul_le_mul_of_nonneg_left
      (show (a:ℝ)-(bucket n a:ℝ)*n ≤ 4*n by linarith) hc',
      mul_le_mul_of_nonneg_left
        (show (a:ℝ)-(bucket n a:ℝ)*n+1 ≤ 4*n by linarith) (mul_nonneg hc' ht),
      mul_le_mul_of_nonneg_right hC (by positivity : (0:ℝ) ≤ n)]
  rw [Nat.cast_sub ((bucket_le _ _).trans hab),Nat.cast_add,Nat.cast_add,Nat.cast_sub hed,
    Nat.cast_sub (bucket_le _ _),Nat.cast_mul,Nat.cast_one]
  unfold ticks
  linarith only [h₁,h₂,h₄,h₅]

theorem frame_cost (ht : 0 ≤ t) (hc : 2 ≤ c) (hC : 2*c*(1+t) ≤ C) (hn : 14 ≤ n)
    (hz : z < (i+1)*n) (hab : a ≤ b) (hed : e ≤ d) :
    let v := (i+span C)*n+ticks t c b d - start t c n z a e
    n ≤ v ∧ ((b-bucket n a*n:ℕ):ℝ) + t*((d-e+(a-bucket n a*n)+1:ℕ):ℝ) ≤ (1/c)*v := by
  have hm := ticks_mono ht hc hab hed
  have h₁ : 2*C*n+n+z ≤ (i+span C)*n := by
    unfold span
    rw [add_mul,add_mul]
    rw [add_mul,one_mul] at hz
    omega
  have h₂ : start t c n z a e ≤ z + ticks t c a e := Nat.sub_le ..
  refine ⟨by omega,?_⟩
  have h₃ : (start t c n z a e:ℝ) ≤ (z:ℝ) + ticks t c a e := by exact_mod_cast h₂
  have h₄ : 2*(C:ℝ)*n+n+z ≤ ((i:ℝ)+span C)*n := by exact_mod_cast h₁
  rw [one_div,← div_eq_inv_mul, le_div_iff₀ (by linarith),
    Nat.cast_sub (show start t c n z a e ≤ (i+span C)*n+ticks t c b d by omega)]
  have h₅ := restart_cost ht hc hC hn hab hed
  push_cast at h₅ ⊢
  linarith only [h₃,h₄,h₅]

theorem frame_probe (ht : 0 ≤ t) (hc : 2 ≤ c) (hC : 2*c*(1+t) ≤ C) (hn : 14 ≤ n)
    (hm : (i+span C)*n ≤ m) (h : Marks t c x a m f g)
    (hs : z ∈ sites f n i) (hg : f ((i+span C)*n) ≤ f (i*n) + A*n) :
    bucket n (f (i*n)) ≤ bucket n (f z) ∧
    bucket n (f z) < bucket n (f (i*n))+(A+2) ∧
    low t c n i (bucket n (f (i*n))) (bucket n (g (i*n))) ≤ start t c n z (f z) (g z) ∧
    start t c n z (f z) (g z) < low t c n i (bucket n (f (i*n))) (bucket n (g (i*n))) + width C A*n ∧
    Probe t (1/c) n (width C A*n) (bucket n (f z)*n) (start t c n z (f z) (g z)) x := by
  obtain ⟨hz,h20,h14,ha⟩ := mem_filter.mp hs
  obtain ⟨hl,hu⟩ := mem_Ico.mp hz
  have hj : z < (i+span C)*n := lt_of_lt_of_le hu
    (Nat.mul_le_mul_right n (by unfold span; omega))
  have h₁ := h.mono hl
  have h₂ := h.mono hj.le
  have hlo := frame_lower ht hc hl (bucket_mono n h₁) (bucket_mono n (h.gm hl))
  have hup := frame_upper (i:=i) (d:=g ((i+span C)*n)) (e:=g (i*n)) ht hc hC hn hg
    (by have := h.lip (hl.trans hj.le); omega)
  obtain ⟨hcost,hp⟩ := frame_cost ht hc hC hn hu h₂ (h.gm hj.le)
  refine ⟨bucket_mono n h₁,?_,hlo,by omega,?_⟩
  · unfold bucket
    apply Nat.lt_of_mul_lt_mul_right (a:=n)
    rw [Nat.add_mul,Nat.add_mul]
    have := Nat.div_mul_le_self (f z-14) n
    have := Nat.lt_mul_div_succ (f (i*n)-14) (by omega : 0<n)
    rw [Nat.mul_succ,Nat.mul_comm n] at this
    omega
  · obtain ⟨y,l,j,hl,hj',he,hbest⟩ := h.join z _ _ hj hm h20 ha (bucket_gap h14)
    apply probe_of_join ht hl hj' he
    exact ⟨_,hcost,by omega,hbest.trans hp⟩

end Bounds.Price
