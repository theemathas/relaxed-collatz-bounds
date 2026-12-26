import Bounds.DensityMean

/-! Weighted dyadic costs. One ordinary continuation has at most b ups
and no exceptions. For nonnegative prices this makes the finite cutoff
in options harmless, as proved in Bounds.PriceMean. -/

noncomputable section
namespace Bounds.Price
open Density Finset
open scoped Classical

def options (b x : ℕ) : Finset (ℕ × ℕ) :=
  ((range (b+1)) ×ˢ (range (b+1))).filter fun j => ∃ y, Trace x j.1 b y j.2

theorem options_ne (b x : ℕ) : (options b x).Nonempty := by
  obtain ⟨y,p⟩ := ups_trace b x
  exact ⟨(ups b x,0),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (ups_le b x)),mem_range.mpr (Nat.zero_lt_succ _)⟩,y,p⟩⟩

def A (t : ℝ) (b x : ℕ) : ℝ :=
  ((options b x).image (fun j => (j.1:ℝ)+t*j.2)).min' ((options_ne b x).image _)

def mean (t : ℝ) (b : ℕ) : ℝ := avg b (A t b)

def μ (t : ℝ) : ℝ := ⨅ n : ℕ, mean t (n+1)/(n+1:ℝ)

def Over (t p : ℝ) (b x : ℕ) : Prop := p*b < A t b x

end Bounds.Price
