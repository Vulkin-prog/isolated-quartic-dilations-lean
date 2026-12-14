module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Geometry

/-! # Uniform ternary averages and the three-adic norm -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

open Filter
open scoped Topology
variable {x y z w n r l t : ℕ} {a b c : ℝ} {f g h : ℕ → ℝ}

theorem adic_three (n : ℕ) : adic (3*n) = adic n/3 := by
  by_cases hn : n=0
  · simp [hn,adic]
  simp [adic,hn,Nat.prime_three.factorization_self,
    pow_add,div_eq_mul_inv,mul_comm]

theorem bump_three (c : ℝ) (r n : ℕ) : bump c (r+1) (3*n) = c*bump c r n := by
  by_cases hn : n=0
  · simp [hn,bump,pow_succ',mul_comm]
  unfold bump
  simp only [mul_eq_zero,show (3:ℕ) ≠ 0 by decide,hn,or_self,ite_false,
    Nat.factorization_mul (by decide : 3 ≠ 0) hn,Finsupp.add_apply,Nat.prime_three.factorization_self]
  rw [show min (r+1) (1+n.factorization 3)=min r (n.factorization 3)+1 by omega,pow_succ']

theorem bump_zero (c : ℝ) (n : ℕ) : bump c 0 n = 1 := by simp [bump]

theorem unit_adic (h : ¬3 ∣ n) : adic n = 1 := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  simp [adic,hn,Nat.factorization_eq_zero_of_not_dvd h]

theorem unit_bump (c : ℝ) (r : ℕ) (h : ¬3 ∣ n) : bump c r n = 1 := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  simp [bump,hn,Nat.factorization_eq_zero_of_not_dvd h]

theorem split_three (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (3*N), f i = ∑ n ∈ range N, (f (3*n)+f (3*n+1)+f (3*n+2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

theorem box_step (hs : ∀ n, f (3*n)+f (3*n+1)+f (3*n+2) = 2+c*g n) (t : ℕ) :
    box f (t+1) = (2+c*box g t)/3 := by
  unfold box
  rw [pow_succ',split_three]
  simp only [hs,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,pow_succ]
  field_simp

/-- A digit split with two unit branches and one rescaled recursive branch. -/
theorem digit_step (hs : ∀ n, f (3*n)+f (3*n+1)+f (3*n+2) = 2+c*g n)
    (hg : clockMean g a) : clockMean f ((2+c*a)/3) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp_rw [box_step hs]
  unfold clockMean at hg
  exact ((hg.const_mul c).const_add _).div_const _

/-- Products with disjoint nonunit loci split into a sum of two means. -/
theorem combine (hf : clockMean f a) (hg : clockMean g b)
    (he : ∀ n, h n = f n+g n-1) : clockMean h (a+b-1) := by
  unfold clockMean at *
  apply ((hf.add hg).sub_const 1).congr
  intro t
  unfold box
  simp only [he,sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_one]
  field_simp

theorem adic_digit (x n : ℕ) :
    adic (3*n+x)+adic (3*n+1+x)+adic (3*n+2+x) = 2+(1/3)*adic (n+carry x) := by
  unfold carry
  rcases (by omega : x%3=0 ∨ x%3=1 ∨ x%3=2) with hx|hx|hx
  · rw [unit_adic (n:=3*n+1+x) (by omega),unit_adic (n:=3*n+2+x) (by omega),
      show 3*n+x=3*(n+(x+2)/3) by omega,adic_three]
    ring
  · rw [unit_adic (n:=3*n+x) (by omega),unit_adic (n:=3*n+1+x) (by omega),
      show 3*n+2+x=3*(n+(x+2)/3) by omega,adic_three]
    ring
  rw [unit_adic (n:=3*n+x) (by omega),unit_adic (n:=3*n+2+x) (by omega),
    show 3*n+1+x=3*(n+(x+2)/3) by omega,adic_three]
  ring

theorem single_error (x t : ℕ) :
    |box (fun n => adic (n+x)) t - 3/4| ≤ (1/9:ℝ)^t := by
  induction t generalizing x with
  | zero =>
    simp only [box,pow_zero,sum_range_one,zero_add,div_one,abs_le]
    unfold adic
    split
    · norm_num
    have hu := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1:ℝ)/3 ≤ 1) (n:=x.factorization 3)
    have hl : 0 ≤ (1/3:ℝ)^(x.factorization 3) := by positivity
    constructor <;> linarith
  | succ t ih =>
    rw [box_step (f:=fun n => adic (n+x)) (g:=fun n => adic (n+carry x)) (c:=1/3) (adic_digit x),
      pow_succ,abs_le]
    have := abs_le.mp (ih (carry x))
    constructor <;> linarith

/-- Exact limiting one-point mean, uniform in the translation at finite depth. -/
theorem single_mean (x : ℕ) : clockMean (fun n => adic (n+x)) (3/4) := by
  rw [clockMean,tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_const_nhds.squeeze'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/9:ℝ)) (by norm_num))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact single_error x t

end
end IsolatedQuartic
end
