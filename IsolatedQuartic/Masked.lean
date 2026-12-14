module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Reflection

/-! # Natural density in a fixed residue class -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

open Filter
open scoped Topology
variable {S : Set ℕ} {z n X p : ℕ}

variable {q r s : ℕ}

theorem sliced_le {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (R : ℕ → Prop) (N : ℕ) :
    hits N (fun n => P n ∧ R n) ≤ hits N (fun n => Q n ∧ R n) := by
  rw [hits_code,hits_code]
  apply card_le_card
  intro n hn
  obtain ⟨hl,ha,hr⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hl,h n ha,hr⟩

theorem hits_split (P R : ℕ → Prop) (N : ℕ) :
    hits N (fun n => P n ∧ R n) + hits N (fun n => P n ∧ ¬R n) = hits N P := by
  unfold hits
  simpa only [filter_filter] using card_filter_add_card_filter_not (s:=(range N).filter P) R

/-- Intersecting both tests with any mask cannot increase the lost count. -/
theorem mask_loss {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (R : ℕ → Prop) (N : ℕ) :
    hits N (fun n => Q n ∧ R n) + hits N P ≤ hits N (fun n => P n ∧ R n) + hits N Q := by
  have hu := sliced_le h (fun n => ¬R n) N
  rw [← hits_split P R,← hits_split Q R]
  omega

theorem class_limit (S : Set ℕ) (hq : 0 < q) (r z : ℕ) :
    Tendsto (fun X : ℕ => (hits (X+1) (masked q r (sift (primesTo S z))):ℝ)/X)
      atTop (𝓝 (classTo S q r z)) :=
  periodic_limit (Nat.mul_pos (period_positive (through_large S z)) hq) (masked_period q r _)

theorem class_approx (S : Set ℕ) (hq : 0 < q) (r : ℕ) :
    Tendsto (classTo S q r) atTop (𝓝 (classDensity S q r)) := by
  apply tendsto_atTop_ciInf
  · intro j k hjk
    apply le_of_tendsto_of_tendsto' (class_limit S hq r k) (class_limit S hq r j)
    intro X
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply sliced_le (P:=sift (primesTo S k)) (Q:=sift (primesTo S j)) _ (fun n => n ≡ r [MOD q])
    rintro n ⟨hb,hh⟩
    refine ⟨hb,fun p he => hh p ?_⟩
    obtain ⟨hl,h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hl)
      (Nat.add_le_add_right hjk 1)),h⟩
  refine ⟨0,?_⟩
  rintro _ ⟨z,rfl⟩
  unfold classTo
  dsimp only
  positivity

theorem class_error (hs : primeSet S) (hf : Summable (fee S)) (q r z : ℕ) (hx : 0 < X) :
    let b := (hits (X+1) (masked q r (sift (primesTo S z))):ℝ)/X
    let a := (hits (X+1) (masked q r (admissible S)):ℝ)/X
    b - 12*leftover S z ≤ a ∧ a ≤ b := by
  have he (n) (hn : admissible S n) : sift (primesTo S z) n :=
    ⟨hn.1,fun p hp => hn.2 p (mem_filter.mp hp).2.1 (through_large S z p hp).2⟩
  have hl := mask_loss he (fun n => n ≡ r [MOD q]) (X+1)
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hl
  rw [Nat.cast_add,Nat.cast_add] at ht
  have hu := div_le_div_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) X)
  rw [add_div,add_div] at hu
  have hh := (sieve_error hs hf z hx).1
  unfold countA at hh
  dsimp only [masked]
  constructor
  · unfold masked
    linarith only [hu,hh]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (sliced_le he _ _)) (by positivity)

/-- The density exists in every fixed residue class, including for infinite S. -/
theorem masked_density (hs : primeSet S) (hf : Summable (fee S)) (hq : 0 < q) (r : ℕ) :
    Tendsto (fun X : ℕ => (hits (X+1) (masked q r (admissible S)):ℝ)/X)
      atTop (𝓝 (classDensity S q r)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have ht := (class_approx S hq r).sub ((tail_limit hf).const_mul 12)
    rw [mul_zero,sub_zero] at ht
    obtain ⟨z,he⟩ := (ht.eventually_const_lt ha).exists
    have hx := (class_limit S hq r z).sub (tendsto_const_nhds (x:=(12:ℝ)*leftover S z))
    filter_upwards [hx.eventually_const_lt he,eventually_gt_atTop 0] with X hb hX
    exact hb.trans_le (class_error hs hf q r z hX).1
  intro a ha
  obtain ⟨z,he⟩ := ((class_approx S hq r).eventually_lt_const ha).exists
  filter_upwards [(class_limit S hq r z).eventually_lt_const he,eventually_gt_atTop 0] with X hb hX
  exact lt_of_le_of_lt (class_error hs hf q r z hX).2 hb

/-- Equal densities in any two reflected classes. -/
theorem reflected_density (S : Set ℕ) (h : q ∣ r+s+1) :
    classDensity S q r = classDensity S q s := by
  unfold classDensity
  apply iInf_congr
  intro z
  simp only [classTo,masked_eq (through_large S z) h]

end
end IsolatedQuartic
end
