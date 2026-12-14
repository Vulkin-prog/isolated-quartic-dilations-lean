module

public import IsolatedQuartic.Minimum

/-! # Fourier relation, clock samples and the leading constant per ternary digit -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
@[expose] public section

open Filter
open scoped Topology
variable {x y z w n r l t : ℕ} {a b c : ℝ} {f g h : ℕ → ℝ}

/-- The quadratic annihilator at distinct sites 0,h,k,h+k has one free
coordinate. This gives the ratios of all four frequencies. -/
theorem frequencies {a b c d h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) (hne : k ≠ h) :
    (a+b+c+d=0 ∧ h*b+k*c+(k+h)*d=0 ∧ h^2*b+k^2*c+(k+h)^2*d=0) ↔
      ∃ s : ℝ, a=(k-h)*s ∧ b=-(k+h)*s ∧ c=(k+h)*s ∧ d=-(k-h)*s := by
  constructor
  · rintro ⟨h₀,h₁,h₂⟩
    have hu : h*k*(b+c)=0 := by linear_combination (h+k)*h₁-h₂
    have he := (mul_eq_zero.mp hu).resolve_left (mul_ne_zero hh hk)
    have hd : d = -a := by linarith
    have hc : c*(k-h)=(k+h)*a := by linear_combination h₁-h*he-(k+h)*hd
    have ht : k-h ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨a/(k-h),?_,?_,?_,?_⟩
    · field_simp
    · rw [show b = -c by linarith]; field_simp;linear_combination -hc
    · field_simp;linear_combination hc
    · rw [hd];field_simp
  rintro ⟨s,rfl,rfl,rfl,rfl⟩
  exact ⟨by ring,by ring,by ring⟩

theorem clock_scale (hf : clockMean f a) (c : ℝ) :
    clockMean (fun n => c*f n) (c*a) := by
  unfold clockMean at *
  apply (hf.const_mul c).congr
  intro t
  unfold box
  rw [← mul_sum,mul_div_assoc]

/-- At h=1,k=2 the odd primitive weights have magnitude 1,3,3,1.
Both sampling conventions include their common Fourier prefactor 1/27. -/
theorem consecutive :
    clockMean (fun n => (1/27)*clock 1 0 3 1 2 (3*n)) (1/6) ∧
    clockMean (fun n => (1/27)*clock 1 0 3 1 2 n) (5/81) := by
  have he : depth (0+1) 0 3 := by unfold depth Nat.ModEq;decide
  constructor
  · have hh := clock_scale (plain_pair (x:=0) (y:=1) (r:=0)
      (by unfold depth Nat.ModEq;decide)) (1/3)
    have hf : (fun n => (1/27)*clock 1 0 3 1 2 (3*n)) =
        fun n => (1/3)* (adic (n+0)*adic (n+1)) := by
      funext n
      rw [one_site (l:=0) (r:=1) he (by unfold Nat.ModEq;omega) (by unfold Nat.ModEq;omega)]
      unfold quartet pair
      simp only [Nat.add_zero]
      rw [bump_three _ 0,adic_three,
        show 3*n+3=3*(n+1) by omega,adic_three,bump_zero,
        unit_adic (n:=3*n+1) (by omega),unit_adic (n:=3*n+2) (by omega)]
      ring
    rw [hf]
    norm_num [phi] at hh
    exact hh
  have hh := equal_orders he (z:=1) (w:=2) (by decide) (by decide) (by decide) 0
  have ht := clock_scale hh (1/27)
  norm_num [restore,closeValue] at ht
  exact ht

/-- Layer-cake decomposition of a finite ternary valuation. -/
theorem layers (r : ℕ) :
    (3:ℝ)^r = 1+∑ j ∈ range r, 2*(3:ℝ)^j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,pow_succ]
    linarith

/-- Mean weight of each nontrivial layer on a full period. -/
theorem per_layer (r : ℕ) : 2*(3:ℝ)^r / 3^(r+1) = 2/3 := by rw [pow_succ];field_simp

/-- The two singular branches give the coefficient per logarithmic digit.
Here u is 3^v₃(h) and W the periodic fourth-power weight after parity gating. -/
theorem leading_digit (u W : ℝ) (r : ℕ) :
    (5/18)*u^2*W*(2*(2*(3:ℝ)^r / 3^(r+1))) = (10/27)*u^2*W := by
  rw [per_layer]
  ring

end
end IsolatedQuartic
end
