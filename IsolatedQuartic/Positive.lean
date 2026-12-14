module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Product

/-! # Strict positivity of the support density under the summable-prime hypothesis -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

open Filter
open scoped Topology
variable {S : Set ℕ} {z n X p : ℕ}

theorem fee_nonneg (S : Set ℕ) (p : ℕ) : 0 ≤ fee S p := by
  unfold fee
  split <;> positivity

theorem tail_limit (hs : Summable (fee S)) : Tendsto (leftover S) atTop (𝓝 0) := by
  have hh := (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  unfold leftover
  simpa [Function.comp_def] using (tendsto_const_nhds (x:=∑' p, fee S p)).sub hh

theorem tail_nonneg (hs : Summable (fee S)) (z : ℕ) : 0 ≤ leftover S z :=
  sub_nonneg.mpr (hs.sum_le_tsum _ (fun p _ => fee_nonneg S p))

theorem product_step (S : Set ℕ) (z : ℕ) :
    productTo S (z+1) = productTo S z*(1-4*fee S (z+1)) := by
  have hh : z+1∉primesTo S z := by simp [primesTo]
  have he : primesTo S (z+1) = if z+1 ∈ S ∧ large (z+1) then
      insert (z+1) (primesTo S z) else primesTo S z :=
    by unfold primesTo; rw [range_add_one,filter_insert]
  unfold productTo fee
  rw [he]
  split
  · rw [prod_insert hh];ring
  ring

theorem product_positive (S : Set ℕ) (z : ℕ) : 0 < productTo S z := by
  unfold productTo
  apply mul_pos (by norm_num)
  apply prod_pos
  intro p hp
  have hh : 5 ≤ (p:ℝ) := by exact_mod_cast (through_large S z p hp).2
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith))

theorem decreasing (S : Set ℕ) : Antitone (productTo S) := by
  apply antitone_nat_of_succ_le
  intro z
  rw [product_step]
  exact mul_le_of_le_one_right (product_positive S z).le
    (sub_le_self _ (mul_nonneg (by norm_num) (fee_nonneg _ _)))

theorem product_limit (S : Set ℕ) : Tendsto (productTo S) atTop (𝓝 (density S)) :=
  tendsto_atTop_ciInf (decreasing S) ⟨0,fun _ ⟨z,hz⟩ => hz ▸ (product_positive S z).le⟩

theorem product_difference (S : Set ℕ) (h : z ≤ n) :
    productTo S z - productTo S n ≤
      productTo S z * 4 * (leftover S z - leftover S n) := by
  induction n,h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have he : leftover S (n+1) = leftover S n - fee S (n+1) := by
      unfold leftover
      rw [sum_range_succ]
      ring
    rw [he,product_step]
    linarith [mul_le_mul_of_nonneg_right (decreasing S hn) (fee_nonneg S (n+1))]

/-- Quantified lower bound by any finite truncation and its reciprocal tail. -/
theorem density_floor (hs : Summable (fee S)) (z : ℕ) :
    productTo S z * (1-4*leftover S z) ≤ density S := by
  apply le_ciInf
  intro n
  have h := product_difference S (le_max_left z n)
  have he := decreasing S (le_max_right z n)
  linarith [mul_nonneg (product_positive S z).le (tail_nonneg hs (max z n))]

/-- The infinite product for the improved support is strictly positive,
including when 11 is selected. -/
theorem positive_density (hs : Summable (fee S)) : 0 < density S := by
  obtain ⟨z,hz⟩ := ((tail_limit hs).eventually_lt_const (by norm_num : (0:ℝ)<1/4)).exists
  exact (mul_pos (product_positive S z) (by linarith : 0 < 1-4*leftover S z)).trans_le
    (density_floor hs z)

end
end IsolatedQuartic
end
