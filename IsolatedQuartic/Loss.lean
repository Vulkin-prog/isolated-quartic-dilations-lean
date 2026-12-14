module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Positive

/-! # A uniform bound on the rows erased by large selected primes -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

open Filter
open scoped Topology
variable {S : Set ℕ} {z n X p : ℕ}

/-- No additive error in counting a subset of the multiples of p. -/
theorem by_quotient (f : ℕ → ℕ) (hi : Function.Injective f) {H : ℕ}
    (hh : ∀ i ∈ Icc 1 X, 0 < f i ∧ f i ≤ H) (hp : 0 < p) :
    (#(multiples f X p):ℝ) ≤ H*(1/(p:ℝ)) := by
  have he : #(multiples f X p) ≤ #(Icc 1 (H/p)) := by
    refine card_le_card_of_injOn (fun i => f i/p) ?_ ?_
    · intro i hx
      obtain ⟨h,h'⟩ := mem_filter.mp hx
      apply mem_Icc.mpr
      refine ⟨(Nat.le_div_iff_mul_le hp).mpr ?_,Nat.div_le_div_right (hh i h).2⟩
      rw [one_mul]
      exact Nat.le_of_dvd (hh i h).1 h'
    intro i hi' j hj' h
    apply hi
    simpa only [Nat.div_mul_cancel (mem_filter.mp hi').2,
      Nat.div_mul_cancel (mem_filter.mp hj').2] using congrArg (fun x => x*p) h
  simp at he
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le hp).mp he

/-- All four sites, using the sum of the four individual endpoint bounds. -/
theorem loss_prime (hp : p.Prime) (X : ℕ) :
    (#(multiples D X p):ℝ) ≤ (8*X+4)*(1/(p:ℝ)) := by
  have h₀ := by_quotient (X:=X) (fun i => i) (fun _ _ h => h) (H:=X)
    (fun _ h => mem_Icc.mp h) hp.pos
  have h₁ := by_quotient (X:=X) (fun i => i+1) (fun _ _ h => Nat.add_right_cancel h) (H:=X+1)
    (fun _ h => by have := mem_Icc.mp h;omega) hp.pos
  have h₂ := by_quotient (X:=X) (fun i => 3*i+1) (by intro a b h;dsimp at h;omega) (H:=3*X+1)
    (fun _ h => by have := mem_Icc.mp h;omega) hp.pos
  have h₃ := by_quotient (X:=X) (fun i => 3*i+2) (by intro a b h;dsimp at h;omega) (H:=3*X+2)
    (fun _ h => by have := mem_Icc.mp h;omega) hp.pos
  have h : #(multiples D X p) ≤ #(multiples (fun i => i) X p) +
      (#(multiples (fun i => i+1) X p) +
      (#(multiples (fun i => 3*i+1) X p) + #(multiples (fun i => 3*i+2) X p))) := by
    refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add le_rfl
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl (card_union_le _ _)))))
    intro i h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    rcases one_column hp h' with h'|h'|h'|h'
    · exact mem_union_left _ (mem_filter.mpr ⟨h,h'⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h,h'⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h,h'⟩)))
    exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h,h'⟩)))
  have he := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at he h₁ h₂ h₃
  linarith

/-- The reciprocal mass of the finite set of remaining primes is bounded
by the tail. This bound is uniform in the upper endpoint. -/
theorem remaining_sum (hf : Summable (fee S)) (X z : ℕ) :
    (∑ p ∈ remaining S X z, 1/(p:ℝ)) ≤ leftover S z := by
  let T := remaining S X z
  have hd : Disjoint T (range (z+1)) := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    exact h₂ (mem_filter.mpr ⟨h,(mem_filter.mp h₁).2⟩)
  have he := hf.sum_le_tsum (T ∪ range (z+1)) (fun p _ => fee_nonneg S p)
  rw [sum_union hd] at he
  have h₀ : (∑ p ∈ T, 1/(p:ℝ)) = ∑ p ∈ T, fee S p := by
    refine sum_congr rfl fun p hp => ?_
    rw [fee,ite_eq_left (mem_filter.mp (mem_sdiff.mp hp).1).2]
  rw [h₀]
  exact le_sub_iff_add_le.mpr he

/-- Uniform loss in a positive prefix. -/
theorem extra_loss (hf : Summable (fee S)) (X z : ℕ) :
    (↑(#((remaining S X z).biUnion (multiples D X))):ℝ) ≤ (8*X+4)*leftover S z := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (remaining_sum hf X z) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun p hp => loss_prime (through_large _ _ p (mem_sdiff.mp hp).1).1 X

end
end IsolatedQuartic
end
