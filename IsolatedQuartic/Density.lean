module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Loss

/-! # Natural density of the new support for arbitrary summable prime sets -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

open Filter
open scoped Topology
variable {S : Set ℕ} {z n X p : ℕ}

/-- Membership automatically excludes zero. -/
theorem base_pos (h : base n) : 0 < n := by
  obtain ⟨a,ha,he⟩ := h
  have hh := (rows_valid a ha).1
  exact lt_of_lt_of_le (by rw [show n%a.2=a.1 from he];exact hh : 0 < n%a.2)
    (Nat.mod_le _ _)

theorem prime_ceiling (hp : p.Prime) (hn : 0 < n) (hd : p ∣ D n) : p ≤ 3*n+2 := by
  rcases one_column hp hd with h|h|h|h
  · have := Nat.le_of_dvd hn h
    omega
  · have := Nat.le_of_dvd (by omega : 0 < n+1) h
    omega
  · have := Nat.le_of_dvd (by omega : 0 < 3*n+1) h
    omega
  exact Nat.le_of_dvd (by omega) h

theorem count_pos (S : Set ℕ) (X : ℕ) :
    countA S X = #{n ∈ Icc 1 X | admissible S n} := by
  unfold countA hits
  congr 1
  ext n
  simp only [mem_filter,mem_range,mem_Icc]
  constructor
  · rintro ⟨he,h⟩
    exact ⟨⟨base_pos h.1,by omega⟩,h⟩
  rintro ⟨⟨_,h⟩,ha⟩
  exact ⟨by omega,ha⟩

theorem finite_comparison (hs : primeSet S) (X z : ℕ) :
    countA S X ≤ hits (X+1) (sift (primesTo S z)) ∧
    hits (X+1) (sift (primesTo S z)) ≤ countA S X + #((remaining S X z).biUnion (multiples D X)) := by
  unfold countA hits
  constructor
  · apply card_le_card
    intro n h
    obtain ⟨hm,hb,hp⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hm,hb,fun p he => hp p (mem_filter.mp he).2.1 (through_large S z p he).2⟩
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro n h
  obtain ⟨hm,hb,hp⟩ := mem_filter.mp h
  by_cases ha : admissible S n
  · exact mem_union_left _ (mem_filter.mpr ⟨hm,ha⟩)
  have he : ¬∀ p ∈ S, 5 ≤ p → ¬p ∣ D n := fun he => ha ⟨hb,he⟩
  push Not at he
  obtain ⟨p,hs',hl,hp'⟩ := he
  have hh := hs.2.2 p hs'
  have hn := base_pos hb
  have hc := prime_ceiling hh hn hp'
  have hu := mem_range.mp hm
  exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hs',hh,hl⟩,fun h => hp p h hp'⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,by omega⟩,hp'⟩⟩)

/-- The normalized error is bounded uniformly in X by a reciprocal tail. -/
theorem sieve_error (hs : primeSet S) (hf : Summable (fee S)) (z : ℕ) (hx : 0 < X) :
    let b := (hits (X+1) (sift (primesTo S z)):ℝ)/X
    b - 12*leftover S z ≤ (countA S X:ℝ)/X ∧ (countA S X:ℝ)/X ≤ b := by
  obtain ⟨hl,hu⟩ := finite_comparison hs X z
  have he := Nat.cast_le (α:=ℝ) |>.mpr hu
  rw [Nat.cast_add] at he
  have he' := mul_le_mul_of_nonneg_right
    (show (8:ℝ)*X+4 ≤ 12*X by linarith [show (1:ℝ) ≤ X by exact_mod_cast hx]) (tail_nonneg hf z)
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < (X:ℝ)),add_mul,
      div_mul_cancel₀ _ (by positivity : (X:ℝ) ≠ 0)]
    linarith [extra_loss hf X z]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity)

theorem sift_limit (S : Set ℕ) (z : ℕ) :
    Tendsto (fun X : ℕ => (hits (X+1) (sift (primesTo S z)):ℝ)/X)
      atTop (𝓝 (productTo S z)) := by
  rw [← density_product]
  exact periodic_limit (period_positive (through_large S z)) (sift_period _)

/-- The density formula for the new support, including infinite S. -/
theorem natural_density (hs : primeSet S) (hf : Summable (fee S)) :
    Tendsto (fun X : ℕ => (countA S X:ℝ)/X) atTop (𝓝 (density S)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have ht := (product_limit S).sub ((tail_limit hf).const_mul 12)
    rw [mul_zero,sub_zero] at ht
    obtain ⟨z,he⟩ := (ht.eventually_const_lt ha).exists
    have hx := (sift_limit S z).sub (tendsto_const_nhds (x:=(12:ℝ)*leftover S z))
    filter_upwards [hx.eventually_const_lt he,eventually_gt_atTop 0] with X hb hX
    exact hb.trans_le (sieve_error hs hf z hX).1
  intro a ha
  obtain ⟨z,he⟩ := ((product_limit S).eventually_lt_const ha).exists
  filter_upwards [(sift_limit S z).eventually_lt_const he,eventually_gt_atTop 0] with X hb hX
  exact lt_of_le_of_lt (sieve_error hs hf z hX).2 hb

/-- The mask before any extra sieving has density 5/96. -/
theorem base_density :
    Tendsto (fun X : ℕ => (hits (X+1) base:ℝ)/X) atTop (𝓝 (5/96)) := by
  have he : base = sift ∅ := by funext; simp [sift]
  rw [he,show (5:ℝ)/96 = 60/1152 by norm_num,← show (hits 1152 (sift ∅):ℝ)=60 by
    exact_mod_cast hits_base]
  exact periodic_limit (by decide : 0 < 1152) (by simpa [period] using sift_period ∅)

end
end IsolatedQuartic
end
