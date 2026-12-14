module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Gain

/-! # Reflection of the support through arbitrary residue masks -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

open Filter
open scoped Topology
variable {S : Set ℕ} {z n X p : ℕ}

variable {m q r s : ℕ} {F : Finset ℕ}

/-- An elementary way to transport a class by n ↦ −1−n. -/
theorem reflect_residue (h : q ∣ n+m+1) (h' : q ∣ r+s+1) (hn : n ≡ r [MOD q]) :
    m ≡ s [MOD q] := by
  apply Nat.ModEq.add_left_cancel' r
  apply Nat.ModEq.add_right_cancel' 1
  exact ((hn.symm.add_right m).add_right 1).trans
    ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr h').symm)

/-- The sixteen progressions come in reflected pairs. -/
theorem base_mirror (h : 1152 ∣ n+m+1) (hn : base n) : base m := by
  obtain ⟨a,ha,he⟩ := hn
  obtain ⟨_,hl,hd,hm,_⟩ := rows_valid a ha
  have hh : a.2 ∣ a.1+(a.2-1-a.1)+1 := by rw [show a.1+(a.2-1-a.1)+1=a.2 by omega]
  have hr : n ≡ a.1 [MOD a.2] := by rw [Nat.ModEq,Nat.mod_eq_of_lt hl]; exact he
  refine ⟨_,hm,?_⟩
  have ht := reflect_residue (dvd_trans hd h) hh hr
  rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : a.2-1-a.1<a.2)] at ht
  exact ht

theorem swap_multiple (h : p ∣ n+m) (hn : p ∣ n) : p ∣ m :=
  (Nat.dvd_add_iff_right hn).mpr h

theorem D_mirror (hp : p.Prime) (h : p ∣ n+m+1) (hn : p ∣ D n) : p ∣ D m := by
  have h₃ := dvd_mul_of_dvd_right h 3
  simp only [D,hp.dvd_mul,or_assoc]
  rcases one_column hp hn with he|he|he|he
  · exact Or.inr (Or.inl (swap_multiple (by rwa [← add_assoc]) he))
  · exact Or.inl (swap_multiple (by rwa [show n+1+m=n+m+1 by omega]) he)
  · exact Or.inr (Or.inr (Or.inr (swap_multiple (by
      rwa [show 3*n+1+(3*m+2)=3*(n+m+1) by omega]) he)))
  exact Or.inr (Or.inr (Or.inl (swap_multiple (by
    rwa [show 3*n+2+(3*m+1)=3*(n+m+1) by omega]) he)))

theorem sift_mirror (hf : ∀ p ∈ F, large p) (h : period F ∣ n+m+1) (hn : sift F n) :
    sift F m := by
  refine ⟨base_mirror (dvd_trans (dvd_mul_right _ _) h) hn.1,fun p he hp => hn.2 p he ?_⟩
  have hd : p ∣ period F := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q : ℕ => q) he) _
  exact D_mirror (hf p he).1 (by rw [add_comm m];exact dvd_trans hd h) hp

theorem masked_period (q r : ℕ) (F : Finset ℕ) :
    periodic (period F*q) (masked q r (sift F)) := by
  intro n m h
  have he := Nat.ModEq.of_dvd (show q ∣ period F*q from dvd_mul_left _ _) h
  exact and_congr (sift_period F n m (h.of_dvd (dvd_mul_right _ _)))
    ⟨he.symm.trans,he.trans⟩

theorem masked_le (hf : ∀ p ∈ F, large p) (h : q ∣ r+s+1) :
    hits (period F*q) (masked q r (sift F)) ≤ hits (period F*q) (masked q s (sift F)) := by
  let L := period F*q
  apply card_le_card_of_injOn (fun n => L-1-n)
  · intro n hn
    obtain ⟨he,ha,hr⟩ := mem_filter.mp hn
    have hh : n < L := mem_range.mp he
    have hu : n+(L-1-n)+1 = L := by omega
    refine mem_filter.mpr ⟨mem_range.mpr (show L-1-n < L by omega),
      sift_mirror hf (by rw [hu];exact dvd_mul_right _ _) ha,
      reflect_residue (by rw [hu];exact dvd_mul_left _ _) h hr⟩
  intro n hn m hm he
  have h₁ : n < L := mem_range.mp (mem_filter.mp hn).1
  have h₂ : m < L := mem_range.mp (mem_filter.mp hm).1
  change L-1-n=L-1-m at he
  omega

/-- Equal counts on a common period, with no coprimality condition on q. -/
theorem masked_eq (hf : ∀ p ∈ F, large p) (h : q ∣ r+s+1) :
    hits (period F*q) (masked q r (sift F)) = hits (period F*q) (masked q s (sift F)) :=
  le_antisymm (masked_le hf h) (masked_le hf (by rw [add_comm s];exact h))

end
end IsolatedQuartic
end
