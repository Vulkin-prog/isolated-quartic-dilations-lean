module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.PairMean

/-! # Evaluation of the four-site clock in both geometries -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

open Filter
open scoped Topology
variable {x y z w n r l t : ℕ} {a b c : ℝ} {f g h : ℕ → ℝ}

theorem disjoint_pair_mean (hf : clockMean f a) (hg : clockMean g b)
    (hu : ∀ n, f n = 1 ∨ g n = 1) :
    clockMean (fun n => f n*g n) (a+b-1) := by
  apply combine hf hg
  intro n
  rcases hu n with he|he <;> rw [he] <;> ring

theorem twin_mean (h₁ : depth (r+1) x y) (h₂ : depth (r+1) z w) (hd : x%3 ≠ z%3) :
    clockMean (quartet 0 x y z w) (twinValue (r+1)) := by
  have he := same_digit h₁
  have hd' := same_digit h₂
  rw [show twinValue (r+1) = phi (r+1)+phi (r+1)-1 by unfold twinValue phi;ring]
  have hq : quartet 0 x y z w = fun n => adic (n+x)*adic (n+y)*(adic (n+z)*adic (n+w)) := by
    funext n;simp [quartet,pair,bump_zero]
  rw [hq]
  apply disjoint_pair_mean (plain_pair h₁) (plain_pair h₂)
  intro n
  by_cases hu : 3 ∣ n+x
  · right
    rw [unit_adic (n:=n+z) (by omega),unit_adic (n:=n+w) (by omega),mul_one]
  left
  rw [unit_adic hu,unit_adic (n:=n+y) (by omega),mul_one]

theorem close_mean (h : depth (r+1) x y) (hz : x%3 ≠ z%3)
    (hw : x%3 ≠ w%3) (hd : z%3 ≠ w%3) :
    clockMean (quartet (r+1) x y z w) (closeValue (r+1)) := by
  have he := same_digit h
  have hl := plain_pair (r:=0) (x:=z) (y:=w) ⟨by simp [Nat.ModEq];omega,hd⟩
  rw [show closeValue (r+1) = psi (r+1)+phi 0-1 by unfold closeValue phi psi;ring]
  apply disjoint_pair_mean (bonus_pair h) hl
  intro n
  by_cases hu : 3 ∣ n+x
  · right
    rw [unit_adic (n:=n+z) (by omega),unit_adic (n:=n+w) (by omega),mul_one]
  exact Or.inl (pair_unit _ _ he hu)

theorem quartet_digit (x y z w r n : ℕ) :
    quartet (r+1) (3*x) (3*y) (3*z) (3*w) (3*n)+
      quartet (r+1) (3*x) (3*y) (3*z) (3*w) (3*n+1)+
      quartet (r+1) (3*x) (3*y) (3*z) (3*w) (3*n+2) =
      2+1*quartet r x y z w n := by
  have hh (t) (ht : ¬3 ∣ t) : quartet (r+1) (3*x) (3*y) (3*z) (3*w) t = 1 := by
    simp [quartet,pair_unit 81 _ (x:=3*x) (y:=3*y) (by omega) (n:=t) (by omega),
      unit_adic (n:=t+3*z) (by omega),unit_adic (n:=t+3*w) (by omega)]
  rw [hh (3*n+1) (by omega),hh (3*n+2) (by omega)]
  simp only [quartet,pair,← mul_add,bump_three,adic_three]
  ring

/-- Removing common powers of three is exact at the level of digit averages. -/
theorem restored (hm : clockMean (quartet r x y z w) a) (l : ℕ) :
    clockMean (quartet (l+r) (3^l*x) (3^l*y) (3^l*z) (3^l*w)) (restore l a) := by
  induction l with
  | zero => simpa [restore] using hm
  | succ l ih =>
    rw [show restore (l+1) a = (2+1*restore l a)/3 by unfold restore;rw [pow_succ];ring,
      Nat.succ_add,pow_succ',mul_assoc,mul_assoc,mul_assoc,mul_assoc]
    exact digit_step (quartet_digit _ _ _ _ _) ih

/-- Unequal valuations of h,k, in coordinates after removing 3^l.
The two pairs lie in different ternary classes. -/
theorem two_pairs (h₁ : depth (r+1) x y) (h₂ : depth (r+1) z w) (hd : x%3 ≠ z%3) (l : ℕ) :
    clockMean (quartet l (3^l*x) (3^l*y) (3^l*z) (3^l*w)) (restore l (twinValue (r+1))) :=
  restored (twin_mean h₁ h₂ hd) l

/-- Equal valuations of h,k. The cap is the full depth of the close pair. -/
theorem three_classes (h : depth (r+1) x y) (hz : x%3 ≠ z%3)
    (hw : x%3 ≠ w%3) (hd : z%3 ≠ w%3) (l : ℕ) :
    clockMean (quartet (l+(r+1)) (3^l*x) (3^l*y) (3^l*z) (3^l*w))
      (restore l (closeValue (r+1))) :=
  restored (close_mean h hz hw hd) l

/-- The non-decaying term in a close quartet, with its bounded remainder. -/
theorem main_term (l r : ℕ) :
    restore l (closeValue r) =
      (5/6)*(1/3:ℝ)^l*3^r + (1-(11/6)*(1/3:ℝ)^l) := by
  unfold restore closeValue
  ring

end
end IsolatedQuartic
end
