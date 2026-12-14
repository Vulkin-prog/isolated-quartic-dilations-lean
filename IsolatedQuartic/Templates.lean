module

public import IsolatedQuartic.BasisData

/-! # Disjoint free labels on a denser periodic support -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

set_option maxHeartbeats 2400000 in
theorem rows_valid : ∀ a ∈ rows, validRow a := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem rows_disjoint : ∀ a ∈ rows, ∀ b ∈ rows, disjointRow a b := by decide +kernel

variable {a b : Row} {n m k l : ℕ}

theorem site_add (m n : ℕ) (i : Fin 4) :
    site (m+n) i = site m i + speed i * n := by
  have := i.isLt
  unfold site speed
  split_ifs <;> omega

theorem row_product (ha : a ∈ rows) (i : Fin 4) (k : ℕ) :
    site (a.1 + a.2*k) i = den a i * (headU a i + incU a i*k) := by
  obtain ⟨hl,hr,_⟩ := (rows_valid a ha).2.2.2.2.2 i
  rw [site_add,mul_add,hl,← mul_assoc (den a i),hr,mul_assoc]

theorem row_mod {x d y : ℕ} (h : d ∣ y) (k : ℕ) : x+y*k ≡ x [MOD d] := by
  simpa using (Nat.ModEq.refl x).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h k))

/-- The infinite progressions of free labels are pairwise disjoint, including
two distinct sites within one row and two different occurrences of one site. -/
theorem unique_label (ha : a ∈ rows) (hb : b ∈ rows) (i j : Fin 4)
    (h : headU a i + incU a i*k = headU b j + incU b j*l) :
    a = b ∧ i = j ∧ k = l := by
  have h₁ := row_mod (x:=headU a i) (Nat.gcd_dvd_left (incU a i) (incU b j)) k
  have h₂ := row_mod (x:=headU b j) (Nat.gcd_dvd_right (incU a i) (incU b j)) l
  rw [h] at h₁
  have h₃ := h₁.symm.trans h₂
  obtain ⟨rfl,rfl⟩ := (rows_disjoint a ha b hb i j).resolve_right (fun he => he h₃)
  have hc := ((rows_valid a ha).2.2.2.2.2 i).2.2.2.1
  exact ⟨rfl,rfl,mul_left_cancel₀ hc.ne' (Nat.add_left_cancel h)⟩

end
end IsolatedQuartic
end
