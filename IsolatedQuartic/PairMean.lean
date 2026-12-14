module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Digits

/-! # Closed means of the two kinds of valuation pair -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

open Filter
open scoped Topology
variable {x y z w n r l t : ℕ} {a b c : ℝ} {f g h : ℕ → ℝ}

theorem depth_zero (h : depth 0 x y) : x%3 ≠ y%3 := h.2

theorem same_digit (h : depth (r+1) x y) : x%3 = y%3 :=
  h.1.of_dvd (by rw [pow_succ];exact dvd_mul_left _ _ : 3 ∣ 3^(r+1))

theorem drop_digit (h : depth (r+1) x y) : depth r (carry x) (carry y) := by
  have he := same_digit h
  let d := 3*carry x-x
  have hx : 3*carry x=x+d := by unfold d carry; omega
  have hy : 3*carry y=y+d := by unfold d carry; omega
  obtain ⟨hl,hu⟩ := h
  rw [pow_succ' _ r] at hl
  constructor
  · apply Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
    rw [hx,hy]
    exact hl.add_right _
  intro hh
  have ht := hh.mul_left' 3
  rw [hx,hy] at ht
  apply hu
  rw [pow_succ' _ (r+1)]
  exact Nat.ModEq.add_right_cancel' _ ht

theorem pair_unit (c : ℝ) (r : ℕ) (he : x%3=y%3) (hu : ¬3 ∣ n+x) :
    pair c r x y n = 1 := by
  simp [pair,unit_bump _ _ hu,unit_adic hu,unit_adic (n:=n+y) (by omega)]

theorem pair_digit (c : ℝ) (r : ℕ) (he : x%3=y%3) (n : ℕ) :
    pair c (r+1) x y (3*n)+pair c (r+1) x y (3*n+1)+pair c (r+1) x y (3*n+2) =
      2+(c/9)*pair c r (carry x) (carry y) n := by
  have hh (t : ℕ) (ht : t+x=3*(n+carry x)) (ht' : t+y=3*(n+carry y)) :
      pair c (r+1) x y t = (c/9)*pair c r (carry x) (carry y) n := by
    rw [pair,pair,ht,ht',bump_three,adic_three,adic_three]
    ring
  unfold carry at *
  rcases (by omega : x%3=0 ∨ x%3=1 ∨ x%3=2) with hx|hx|hx
  · rw [hh (3*n) (by omega) (by omega),pair_unit _ _ he (n:=3*n+1) (by omega),
      pair_unit _ _ he (n:=3*n+2) (by omega)]
    ring
  · rw [hh (3*n+2) (by omega) (by omega),pair_unit _ _ he (n:=3*n+1) (by omega),
      pair_unit _ _ he (n:=3*n) (by omega)]
    ring
  rw [hh (3*n+1) (by omega) (by omega),pair_unit _ _ he (n:=3*n) (by omega),
    pair_unit _ _ he (n:=3*n+2) (by omega)]
  ring

theorem pair_start (c : ℝ) (he : x%3 ≠ y%3) : clockMean (pair c 0 x y) (1/2) := by
  rw [show (1:ℝ)/2=3/4+3/4-1 by norm_num]
  apply combine (single_mean x) (single_mean y)
  intro n
  rw [pair,bump_zero]
  by_cases hu : 3 ∣ n+x
  · rw [unit_adic (n:=n+y) (by omega)];ring
  rw [unit_adic hu];ring

/-- Any proposed pair formula is certified by a scalar recursion. -/
theorem pair_recursion (c : ℝ) (F : ℕ → ℝ) (h₀ : F 0=1/2)
    (hs : ∀ t, F (t+1)=(2+(c/9)*F t)/3) (h : depth r x y) :
    clockMean (pair c r x y) (F r) := by
  induction r generalizing x y with
  | zero => rw [h₀];exact pair_start _ (depth_zero h)
  | succ r ih =>
    rw [hs r]
    exact digit_step (pair_digit c r (same_digit h)) (ih (drop_digit h))

/-- Ordinary pair mean in closed form. -/
theorem plain_pair (h : depth r x y) :
    clockMean (fun n => adic (n+x)*adic (n+y)) (phi r) := by
  have he := pair_recursion 1 phi (by norm_num [phi]) (by
    intro t; unfold phi;rw [pow_succ];ring) h
  rw [show pair 1 r x y = fun n => adic (n+x)*adic (n+y) by funext n;simp [pair,bump]] at he
  exact he

/-- Exact growth on the close, compensated pair. -/
theorem bonus_pair (h : depth r x y) : clockMean (pair 81 r x y) (psi r) :=
  pair_recursion 81 psi (by norm_num [psi]) (by intro t;unfold psi;rw [pow_succ];ring) h

end
end IsolatedQuartic
end
