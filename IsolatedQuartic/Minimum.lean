module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Quartet

/-! # Identifying the Fourier normalization with a single truncated valuation -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

open Filter
open scoped Topology
variable {x y z w n r l t : ℕ} {a b c : ℝ} {f g h : ℕ → ℝ}

theorem divisible (hn : n ≠ 0) : 3^r ∣ n ↔ r ≤ val n :=
  Nat.prime_three.pow_dvd_iff_le_factorization hn

/-- Two sites congruent through l digits have the same truncated valuation. -/
theorem transfer_floor (he : x ≡ y [MOD 3^l]) (hx : n+x ≠ 0) (hy : n+y ≠ 0) :
    min (val (n+x)) l ≤ val (n+y) := by
  apply (divisible hy).mp
  apply ((he.add_left n).dvd_iff (Nat.pow_dvd_pow _ (min_le_right _ _))).mp
  exact (divisible hx).mpr (min_le_left _ _)

/-- For a difference with valuation l the smaller site valuation is capped at l. -/
theorem cap_min (h : depth l x y) (hx : n+x ≠ 0) (hy : n+y ≠ 0) :
    min (val (n+x)) (val (n+y)) = min (val (n+x)) l := by
  have hh := transfer_floor h.1 hx hy
  by_contra he
  have hu : 3^(l+1) ∣ n+x := (divisible hx).mpr (by omega)
  have hv : 3^(l+1) ∣ n+y := (divisible hy).mpr (by omega)
  exact h.2 (Nat.ModEq.add_left_cancel' n
    ((Nat.modEq_zero_iff_dvd.mpr hu).trans (Nat.modEq_zero_iff_dvd.mpr hv).symm))

theorem zero_adic : adic 0 = 0 := by simp [adic]

/-- At each origin, the entire bonus can be read from just one site. -/
theorem one_site (h : depth (l+r) x y) (hz : x ≡ z [MOD 3^l]) (hw : x ≡ w [MOD 3^l]) :
    clock r x y z w = quartet (l+r) x y z w := by
  funext n
  by_cases hx : n+x=0
  · simp [clock,quartet,pair,hx,zero_adic]
  by_cases hy : n+y=0
  · simp [clock,quartet,pair,hy,zero_adic]
  by_cases hm : n+z=0
  · simp [clock,quartet,pair,hm,zero_adic]
  by_cases hn : n+w=0
  · simp [clock,quartet,pair,hn,zero_adic]
  have h₁ := transfer_floor hz hx hm
  have h₂ := transfer_floor hw hx hn
  have hh := cap_min h hx hy
  have he : min (min (val (n+x)) (val (n+y))) (min (val (n+z)+r) (val (n+w)+r)) =
      min (l+r) (val (n+x)) := by omega
  simp only [clock,quartet,pair,bump,hx,ite_false,he]
  rfl

theorem scaled_depth (h : depth r x y) (l : ℕ) :
    depth (l+r) (3^l*x) (3^l*y) := by
  constructor
  · rw [pow_add]
    exact h.1.mul_left' _
  intro he
  rw [Nat.add_assoc,pow_add] at he
  exact h.2 (Nat.ModEq.mul_left_cancel' (by positivity : 3^l ≠ 0) he)

theorem at_scale (x y l : ℕ) : 3^l*x ≡ 3^l*y [MOD 3^l] := by simp [Nat.ModEq]

/-- Evaluation of the full weighted minimum when the primitive residues
occupy three classes. -/
theorem equal_orders (h : depth (r+1) x y) (hz : x%3 ≠ z%3)
    (hw : x%3 ≠ w%3) (hd : z%3 ≠ w%3) (l : ℕ) :
    clockMean (clock (r+1) (3^l*x) (3^l*y) (3^l*z) (3^l*w))
      (restore l (closeValue (r+1))) := by
  rw [one_site (scaled_depth h l) (at_scale _ _ _) (at_scale _ _ _)]
  exact three_classes h hz hw hd l

/-- Evaluation of the full weighted minimum when the primitive residues
occur in two pairs. All four Fourier weights are units. -/
theorem unequal_orders (h₁ : depth (r+1) x y) (h₂ : depth (r+1) z w)
    (hd : x%3 ≠ z%3) (l : ℕ) :
    clockMean (clock 0 (3^l*x) (3^l*y) (3^l*z) (3^l*w))
      (restore l (twinValue (r+1))) := by
  have he : depth 0 x z := ⟨by simp [Nat.ModEq];omega,hd⟩
  have hr : clock 0 (3^l*x) (3^l*y) (3^l*z) (3^l*w) =
      clock 0 (3^l*x) (3^l*z) (3^l*y) (3^l*w) := by
    funext n
    unfold clock
    dsimp only [Nat.add_zero]
    rw [show ∀ a b c d : ℕ, min (min a b) (min c d) = min (min a c) (min b d)
      from fun _ _ _ _ => by omega]
    ring
  rw [hr,one_site (scaled_depth he l) (at_scale _ _ _) (at_scale _ _ _),Nat.add_zero]
  have hu : quartet l (3^l*x) (3^l*z) (3^l*y) (3^l*w) =
      quartet l (3^l*x) (3^l*y) (3^l*z) (3^l*w) := by
    funext n
    unfold quartet pair
    ring
  rw [hu]
  exact two_pairs h₁ h₂ hd l

end
end IsolatedQuartic
end
