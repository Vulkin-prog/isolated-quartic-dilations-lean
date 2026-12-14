module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Density

/-! # Exact factors relative to the published Euler product -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

open Filter
open scoped Topology
variable {S : Set ℕ} {z n X p : ℕ}

theorem gain_pos (S : Set ℕ) : 0 < gain S := by unfold gain; split <;> norm_num

/-- Exact improvement at each cutoff from 11 on. -/
theorem gain_finite (S : Set ℕ) (hz : 11 ≤ z) :
    productTo S z = gain S * publishedTo S z := by
  have he : 11 ∈ primesTo S z ↔ 11 ∈ S := by
    have hh : large 11 := by unfold large;decide
    simp [primesTo,hh,hz]
  unfold gain publishedTo productTo
  split
  next h =>
    rw [← mul_prod_erase (primesTo S z) (fun p : ℕ => (1:ℝ)-4/(p:ℝ)) (he.mpr h)]
    push_cast
    ring
  next h =>
    rw [erase_eq_of_notMem (mt he.mp h)]
    ring

/-- The exact gain survives passage to an infinite product. -/
theorem previous_limit (S : Set ℕ) :
    Tendsto (publishedTo S) atTop (𝓝 (density S / gain S)) := by
  apply ((product_limit S).div_const (gain S)).congr'
  filter_upwards [eventually_ge_atTop 11] with z hz
  rw [gain_finite S hz,mul_div_cancel_left₀ _ (gain_pos S).ne']

/-- The new limit is strictly larger for every reciprocal-summable S. -/
theorem improvement (hf : Summable (fee S)) : density S / gain S < density S := by
  have : 1 < gain S := by unfold gain; split <;> norm_num
  exact div_lt_self (positive_density hf) this

end
end IsolatedQuartic
end
