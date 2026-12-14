module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Geometry

/-! # The exact building-block law -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

/-- Nonnegative for every prescribed row mean in the closed interval. -/
theorem valid_block {t : ℝ} (ht : |t| ≤ 1) (a b c d : Bool) :
    0 ≤ block t a b c d := by
  have ha (x) : |sign x|=1 := by cases x <;> norm_num [sign]
  have h : |t*(sign a*sign b*sign c*sign d)| ≤ 1 := by simpa only [abs_mul,ha,mul_one] using ht
  unfold block
  exact div_nonneg (sub_nonneg.mpr (le_trans (le_abs_self _) h)) (by norm_num)

/-- Every triple is exactly fair, including at the two endpoint laws. -/
theorem proper (t : ℝ) (a b c : Bool) :
    (∑ d, block t d a b c)=1/8 ∧ (∑ d, block t a d b c)=1/8 ∧
    (∑ d, block t a b d c)=1/8 ∧ (∑ d, block t a b c d)=1/8 := by
  simp only [Fintype.sum_bool,block,sign,ite_true,Bool.false_eq_true,ite_false]
  exact ⟨by ring,by ring,by ring,by ring⟩

/-- The probability and the expected corrected product have no error. -/
theorem block_moment (t : ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, block t a b c d)=1 ∧
    (∑ a, ∑ b, ∑ c, ∑ d, block t a b c d * (-(sign a*sign b*sign c*sign d)))=t := by
  norm_num [Fintype.sum_bool,block,sign]
  constructor <;> ring

/-- Simultaneous reversal preserves the block, for all choices of the mean. -/
theorem flip (t : ℝ) (a b c d : Bool) :
    block t (!a) (!b) (!c) (!d) = block t a b c d := by
  have he (x : Bool) : sign (!x) = -sign x := by cases x <;> norm_num [sign]
  simp [block,he]

end
end IsolatedQuartic
end
