module

public import IsolatedQuartic.BasisData
public import Mathlib.Basic.Complex.Basic

/-! # Recursive cube and box averages on a finite abelian group -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
@[expose] public section

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Nonnegative mass one. -/
def law {G : Type} [Fintype G] (μ : G → ℝ) := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x=1

/-- Uniform probability. -/
def flat {G : Type} [Fintype G] (_ : G) := (Fintype.card G:ℝ)⁻¹

/-- Scalar average at a translated point. -/
def smooth {G : Type} [AddCommGroup G] [Fintype G] (μ g : G → ℝ) (t : G) :=
  ∑ u, μ u * g (t+u)

/-- Zeroth-order functional, real part of the uniform mean. -/
def anchor {G : Type} [Fintype G] (f : G → ℂ) := ∑ t, flat t * (f t).re

/-- Opposite faces with one extra conjugation on the second face. -/
def faces {G : Type} [AddCommGroup G] (f : G → ℂ) (u v t : G) :=
  f (t+u) * starRingEnd ℂ (f (t+v))

/-- One step averaging a pair of faces against two independent copies. -/
def step {G : Type} [AddCommGroup G] [Fintype G] (μ : G → ℝ)
    (F : (G → ℂ) → ℝ) (f : G → ℂ) :=
  ∑ u, ∑ v, μ u*μ v*F (faces f u v)

/-- Raw 2^s-th power, written by summing the two faces recursively. -/
def boxes {G : Type} [AddCommGroup G] [Fintype G] (P : List (G → ℝ)) :=
  P.foldr step anchor

end
end IsolatedQuartic
end
