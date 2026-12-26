import Bounds.LadderPriceUpper
import Bounds.LadderPriceLower
import Bounds.PriceMeanShape
import Bounds.SpeedLimit

/-! The exact density speed and tails for a priced exception.
The price speed tends strictly increasingly to the ordinary value. -/

noncomputable section
namespace Bounds.Price
open Density Real Filter
open scoped Topology

variable {r s C ε : ℝ}

theorem strict (hr : 0 ≤ r) (h : r < s) : speed r < speed s := by
  have hu := speed_pos hr
  rw [lt_speed (hr.trans h.le) hu]
  change target (speed r) < _
  rw [← (speed_spec hr).2.2]
  exact μ_strict _ (price_nonneg hr hu.le) _ (div_lt_div_of_pos_right h (factor_pos hu.le))

theorem below (hr : 0 ≤ r) : speed r < response (1/2) :=
  (strict hr (lt_add_one r)).trans_le (speed_spec (hr.trans (lt_add_one r).le)).2.1

theorem response_half : response (1/2) = 3/log (4/3) := by
  rw [response,drift,log_div (by norm_num) (by norm_num),show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  rw [show 2*log 2-log 3=2*(log 2-1/2*log 3) by ring,← div_div]
  norm_num

theorem speed_limit : Tendsto speed atTop (𝓝 (3/log (4/3))) := by
  rw [← response_half]
  apply tendsto_order.2
  constructor
  · intro C hc
    by_cases hC : 0 < C
    swap
    · exact (eventually_ge_atTop 0).mono fun r hr => (le_of_not_gt hC).trans_lt (speed_pos hr)
    have ht := target_increasing hC.le hc
    rw [target_response (by norm_num) le_rfl] at ht
    have h : Tendsto (fun r : ℝ => r/(1+C*log 3)) atTop atTop :=
      tendsto_id.atTop_div_const (factor_pos hC.le)
    filter_upwards [eventually_ge_atTop 0,(μ_limit.comp h).eventually (lt_mem_nhds ht)] with r hr hm
    exact (lt_speed hr hC).mpr hm
  exact fun C hC => (eventually_ge_atTop 0).mono fun r hr => (below hr).trans hC

theorem lower_closed (hr : 0 ≤ r) (hC : C < speed r) :
    Rare 1 (Fits r C) := by
  obtain ⟨D,h,h'⟩ := exists_between (max_lt hC (speed_pos hr))
  obtain ⟨hd,hp⟩ := max_lt_iff.mp h
  apply (lower_speed hr hp h').mono_eventually (by decide)
  filter_upwards [eventually_ge_atTop 2] with x hx hx'
  obtain ⟨a,b,e,t,he⟩ := hx'
  exact ⟨a,b,e,t,he.trans_lt (mul_lt_mul_of_pos_right hd
    (log_pos (by exact_mod_cast show 1 < x by omega)))⟩

theorem speed_tails (hr : 0 ≤ r) (he : 0 < ε) :
    Rare 1 (Fits r (speed r-ε)) ∧
    Rare 2 (fun x => ¬ Fits r (speed r+ε) x) :=
  ⟨lower_closed hr (by linarith),upper_speed hr (add_pos (speed_pos hr) he) (by linarith)⟩

end Bounds.Price
