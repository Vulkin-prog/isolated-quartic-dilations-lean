module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Block

/-! # Influence counts without dyadic losses -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

variable {E : Finset ℕ} {d e : ℕ}

theorem shared (hd : 0 < d) (he : 0 < e) (X : ℕ) :
    (∑ u ∈ Icc 1 X, (if u*d ≤ X then (1:ℝ) else 0)*(if u*e ≤ X then (1:ℝ) else 0)) =
    ((X / max d e:ℕ):ℝ) := by
  have hh (u : ℕ) : (if u*d ≤ X then (1:ℝ) else 0)*(if u*e ≤ X then (1:ℝ) else 0) =
      if u ≤ X / max d e then (1:ℝ) else 0 := by
    simp only [Nat.le_div_iff_mul_le (by omega : 0 < max d e)]
    rcases le_total d e with h|h
    · have h' := Nat.mul_le_mul_left u h
      rw [max_eq_right h]
      split_ifs <;> norm_num
      omega
    have h' := Nat.mul_le_mul_left u h
    rw [max_eq_left h]
    split_ifs <;> norm_num
    omega
  have hI : {u ∈ Icc 1 X | u ≤ X/max d e} = Icc 1 (X/max d e) := by
    ext u
    simp only [mem_filter,mem_Icc]
    have := Nat.div_le_self X (max d e)
    omega
  simp only [hh,sum_boole,hI,Nat.card_Icc,Nat.add_sub_cancel]

/-- The first influence bound admits an exact floor-sum version. -/
theorem influence_identity (hE : ∀ d ∈ E, 0 < d) (X : ℕ) :
    (∑ u ∈ Icc 1 X, (load E X u:ℝ)^2) =
      ∑ d ∈ E, ∑ e ∈ E, ((X / max d e:ℕ):ℝ) := by
  have hl (u) : (load E X u:ℝ) = ∑ d ∈ E, if u*d ≤ X then (1:ℝ) else 0 := by
    rw [sum_boole]; rfl
  simp only [hl,sq,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  exact sum_congr rfl fun e he => shared (hE d hd) (hE e he) X

theorem single_bound (hd : 0 < d) (he : 0 < e) (X : ℕ) :
    ((X / max d e:ℕ):ℝ) ≤ (X:ℝ)*((1/Real.sqrt d)*(1/Real.sqrt e)) := by
  have hm : Real.sqrt d * Real.sqrt e ≤ ((max d e:ℕ):ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    calc
      _ ≤ Real.sqrt (((max d e:ℕ):ℝ)*((max d e:ℕ):ℝ)) := Real.sqrt_le_sqrt
        (mul_le_mul (Nat.cast_le.mpr (le_max_left _ _)) (Nat.cast_le.mpr (le_max_right _ _))
          (by positivity) (by positivity))
      _ = _ := Real.sqrt_mul_self (by positivity)
  apply Nat.cast_div_le.trans
  rw [one_div,one_div,← mul_inv,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hm

/-- Uniform estimate for an arbitrary finite collection of supported parts. -/
theorem influence (hE : ∀ d ∈ E, 0 < d) (X : ℕ) :
    (∑ u ∈ Icc 1 X, (load E X u:ℝ)^2) ≤ (X:ℝ)*(∑ d ∈ E, 1/Real.sqrt d)^2 := by
  rw [influence_identity hE,sq,sum_mul_sum,mul_sum]
  apply sum_le_sum
  intro d hd
  rw [mul_sum]
  exact sum_le_sum fun e he => single_bound (hE d hd) (hE e he) X

end
end IsolatedQuartic
end
