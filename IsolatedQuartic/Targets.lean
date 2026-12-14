module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Thin

/-! # Two safe targets for every candidate residue -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

variable {M q J n i j r s X L u v : ℕ}

theorem possible_le (hm : 0 < M) (i : ℕ) : #(possible M i) ≤ M.totient := by
  rw [Nat.totient_eq_card_coprime]
  apply card_le_card_of_injOn (fun r => (r+i)%M)
  · intro r hr
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),?_⟩
    rw [Nat.coprime_comm,Nat.Coprime,(Nat.mod_modEq _ M).gcd_eq]
    exact (mem_filter.mp hr).2
  intro r hr s hs he
  exact (Nat.ModEq.add_right_cancel' i (show r+i ≡ s+i [MOD M] from he)).eq_of_lt_of_lt
    (mem_range.mp (mem_filter.mp hr).1) (mem_range.mp (mem_filter.mp hs).1)

/-- The union bound also works when the window is longer than the period. -/
theorem candidates_le (hm : 0 < M) (J : ℕ) : #(candidates M J) ≤ (J+1)*M.totient := by
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul (range (J+1)) (fun i => #(possible M i))
    M.totient (fun i _ => possible_le hm i)

theorem candidates_sub (M J : ℕ) : candidates M J ⊆ range M := by
  intro r hr
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hr
  exact (mem_filter.mp h).1

theorem candidate_prime (hm : 0 < M) (hn : M < n) (hi : i ≤ J) (hp : (n+i).Prime) :
    n % M ∈ candidates M J := by
  refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_filter.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ hm),?_⟩⟩
  rw [Nat.Coprime,((Nat.mod_modEq n M).add_right i).gcd_eq]
  exact hp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hm hd; omega

/-- A density bound for the totatives suffices to allocate both directions. -/
theorem reserve (hm : 0 < M) (ht : 3*(J+1)*M.totient ≤ M) :
    ∃ f, reserved M J f := by
  let A := candidates M J
  let B := range M \ A
  have hh : Fintype.card (↥A × Bool) ≤ Fintype.card ↥B := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_bool]
    unfold B A
    rw [card_sdiff_of_subset (candidates_sub _ _),card_range]
    rw [mul_assoc] at ht
    have := candidates_le hm J
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hh
  let f (r) (b : Bool) := if h : r ∈ A then (e (⟨r,h⟩,b)).val else 0
  refine ⟨f,?_,?_⟩
  · intro r hr b
    have hx := mem_sdiff.mp (e (⟨r,hr⟩,b)).property
    rw [show f r b = (e (⟨r,hr⟩,b)).val by exact dite_eq_left hr]
    exact ⟨mem_range.mp hx.1,hx.2⟩
  intro r hr s hs b c he
  unfold f at he
  rw [dite_eq_left (show r ∈ A from hr),dite_eq_left (show s ∈ A from hs)] at he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (e.injective (Subtype.ext he))
  exact ⟨congrArg Subtype.val h₁,h₂⟩

end
end IsolatedQuartic
end
