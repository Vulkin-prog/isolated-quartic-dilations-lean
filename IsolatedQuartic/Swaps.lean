module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Pairing

/-! # Completing the disjoint transpositions -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

variable {M q J n i j r s X L u v : ℕ}

variable {f : ℕ → Bool → ℕ}

theorem edge_unique (hc : q.Coprime M) (he : edge X q M f n v) (hd : edge X q M f n u) :
    v=u := by
  obtain ⟨_,_,hq,hr,hb⟩ := he
  obtain ⟨_,_,hq',hr',hb'⟩ := hd
  have hh : v ≡ u [MOD q*M] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨hq.trans hq'.symm,hr.trans hr'.symm⟩
  apply close_eq hh <;> split_ifs at * <;> omega

theorem single_partner (hc : q.Coprime M) (hf : reserved M J f)
    (he : matched X q M J f n v) (hd : matched X q M J f n u) : v=u := by
  rcases he with ⟨_,_,ha,hb⟩|⟨_,_,ha,hb⟩ <;> rcases hd with ⟨_,_,hr,hs⟩|⟨_,_,hr,hs⟩
  · exact edge_unique hc hb hs
  · exact (edge_safe hf hr hs ha).elim
  · exact (edge_safe hf ha hb hr).elim
  exact edge_injective hc hf ha hr hb hs

theorem exchange_cases (X q M J : ℕ) (f : ℕ → Bool → ℕ) (n : ℕ) :
    matched X q M J f n (exchange X q M J f n) ∨
    (exchange X q M J f n = n ∧ ¬∃ v, matched X q M J f n v) := by
  unfold exchange
  split
  next h => exact Or.inl h.choose_spec
  next h => exact Or.inr ⟨rfl,h⟩

/-- A permutation using only disjoint transpositions, even on the last
incomplete period. -/
theorem involutive (hc : q.Coprime M) (hf : reserved M J f) (X : ℕ) :
    Function.Involutive (exchange X q M J f) := by
  intro n
  rcases exchange_cases X q M J f n with he|⟨he,_⟩
  · have hh : matched X q M J f (exchange X q M J f n) n := he.symm
    rcases exchange_cases X q M J f (exchange X q M J f n) with hd|⟨_,hn⟩
    · exact single_partner hc hf hd hh
    exact (hn ⟨_,hh⟩).elim
  rw [he,he]

/-- Every pair respects the same small displacement and congruence bounds. -/
theorem location (q M J : ℕ) (f : ℕ → Bool → ℕ) (hn : n ∈ Ioc X (2*X)) :
    let v := exchange X q M J f n
    v ∈ Ioc X (2*X) ∧ v ≡ n [MOD q] ∧ v ≤ n+q*M ∧ n ≤ v+q*M := by
  rcases exchange_cases X q M J f n with he|⟨he,_⟩
  · rcases he with ⟨_,_,_,ha,hb,hc,_,hd⟩|⟨ha,hb,_,_,_,hc,_,hd⟩
    · refine ⟨mem_Ioc.mpr ⟨ha,hb⟩,hc,?_⟩
      split_ifs at hd <;> omega
    refine ⟨mem_Ioc.mpr ⟨ha,hb⟩,hc.symm,?_⟩
    split_ifs at hd <;> omega
  rw [he]
  exact ⟨hn,Nat.ModEq.refl _,by omega⟩

/-- In a matched pair the two entire windows cannot both contain primes. -/
theorem separate (hq : 0 < q) (hm : 0 < M) (hc : q.Coprime M) (hf : reserved M J f)
    (hx : 2*(q*M) ≤ X) (hn : n ∈ Ioc X (2*X)) (hi : i ≤ J) (hj : j ≤ J)
    (hp : (n+i).Prime) : ¬(exchange X q M J f n+j).Prime := by
  have hh : M ≤ q*M := Nat.le_mul_of_pos_left _ hq
  have hn' := mem_Ioc.mp hn
  have ha := candidate_prime hm (by omega : M < n) hi hp
  obtain ⟨v,he⟩ := edge_exists hq hm hc hf hx hn' ha
  have hd : matched X q M J f n v := Or.inl ⟨hn'.1,hn'.2,ha,he⟩
  have hv : exchange X q M J f n = v := by
    rcases exchange_cases X q M J f n with he'|⟨_,hb⟩
    · exact single_partner hc hf he' hd
    exact (hb ⟨_,hd⟩).elim
  rw [hv]
  exact fun hp' => edge_safe hf ha he (candidate_prime hm (by have := he.1;omega) hj hp')

end
end IsolatedQuartic
end
