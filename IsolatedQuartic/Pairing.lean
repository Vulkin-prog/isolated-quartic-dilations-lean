module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Targets

/-! # An injective local matching respecting every prescribed congruence -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

variable {M q J n i j r s X L u v : ℕ}

/-- Every block of length L contains every residue modulo L. -/
theorem one_block (hL : 0 < L) (A r : ℕ) :
    ∃ n, A ≤ n ∧ n < A+L ∧ n ≡ r [MOD L] := by
  let d := L-A%L
  have hh : A%L < L := Nat.mod_lt _ hL
  have hu : A%L+d=L := by unfold d;omega
  have hd : A+d ≡ 0 [MOD L] := ((Nat.mod_modEq A L).symm.add_right d).trans (by
    rw [hu];simp [Nat.ModEq])
  refine ⟨A+((d+r)%L),by omega,Nat.add_lt_add_left (Nat.mod_lt _ hL) _,?_⟩
  apply ((Nat.mod_modEq (d+r) L).add_left A).trans
  rw [← add_assoc]
  simpa using hd.add_right r

variable {f : ℕ → Bool → ℕ}

theorem edge_exists (hq : 0 < q) (hm : 0 < M) (hc : q.Coprime M) (hf : reserved M J f)
    (hx : 2*(q*M) ≤ X) (hn : X < n ∧ n ≤ 2*X) (ha : n%M ∈ candidates M J) :
    ∃ v, edge X q M f n v := by
  let a := f (n%M) (decide (n+q*M ≤ 2*X))
  have hl : a < M := (hf.1 _ ha _).1
  let t := Nat.chineseRemainder hc n a
  let A := if n+q*M ≤ 2*X then n else n+1-q*M
  obtain ⟨v,hv,hu,he⟩ := one_block (Nat.mul_pos hq hm) A t.val
  obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr he
  have hv' : v % M = a := (show v%M=a%M from h₂.trans t.property.2).trans (Nat.mod_eq_of_lt hl)
  refine ⟨v,?_,?_,h₁.trans t.property.1,hv',?_⟩ <;> unfold A at hv hu <;> split_ifs at * <;> omega

theorem edge_safe (hf : reserved M J f) (hn : n%M ∈ candidates M J) (he : edge X q M f n v) :
    v%M ∉ candidates M J := by
  rw [he.2.2.2.1]
  exact (hf.1 _ hn _).2

theorem close_eq (he : n ≡ u [MOD L]) (hl : n < u+L) (hr : u < n+L) : n=u := by
  rcases le_total n u with h|h
  · have hh := (Nat.modEq_iff_dvd' h).mp he
    have := Nat.eq_zero_of_dvd_of_lt hh (by omega)
    omega
  have hh := (Nat.modEq_iff_dvd' h).mp he.symm
  have := Nat.eq_zero_of_dvd_of_lt hh (by omega)
  omega

/-- Common targets imply the same directional tag. The two sources are then
congruent modulo qM and separated by less than qM. -/
theorem edge_injective (hc : q.Coprime M) (hf : reserved M J f)
    (hn : n%M ∈ candidates M J) (hu : u%M ∈ candidates M J)
    (he : edge X q M f n v) (hd : edge X q M f u v) : n=u := by
  obtain ⟨_,_,hq,hr,hb⟩ := he
  obtain ⟨_,_,hq',hr',hb'⟩ := hd
  obtain ⟨hm,ht⟩ := hf.2 _ hn _ hu _ _ (hr.symm.trans hr')
  have hh := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hq.symm.trans hq',hm⟩
  have hh' : n+q*M ≤ 2*X ↔ u+q*M ≤ 2*X := by simpa using ht
  apply close_eq hh <;> split_ifs at * <;> omega

end
end IsolatedQuartic
end
