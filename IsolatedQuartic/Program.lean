module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Strip

/-! # Programming arbitrary exact quartic signs on the new support -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

variable {S : Set ℕ} {a b : Row} {n m k l p : ℕ}

/-- A site and its row have a unique inverse on the entire sieved support. -/
theorem disjoint_free (hs : primeSet S) (hn : admissible S n) (hm : admissible S m)
    (i j : Fin 4) (h : free S (site n i) = free S (site m j)) :
    n = m ∧ i = j := by
  obtain ⟨a,ha,ha'⟩ := hn.1
  obtain ⟨b,hb,hb'⟩ := hm.1
  rw [(column_data hs hn ha ha' i).1,(column_data hs hm hb hb' j).1] at h
  obtain ⟨rfl,rfl,hk⟩ := unique_label ha hb i j h
  exact ⟨(row_number ha').trans (by rw [hk];exact (row_number hb').symm),rfl⟩

theorem col_parity : ∀ a ∈ rows,
    colSign a 0 * colSign a 1 * colSign a 2 * colSign a 3 = -1 := by
  decide +kernel

/-- Exactly three copies of 2 are removed, counting multiplicity. -/
theorem sign_correction (hs : primeSet S) (hn : admissible S n) : Q (mark S) n = -1 := by
  obtain ⟨a,ha,hh⟩ := hn.1
  have he (i) : mark S (site n i) = colSign a i := (column_data hs hn ha hh i).2
  simp only [Q,he,col_parity a ha]

theorem reads_label (hs : primeSet S) (hn : admissible S n)
    (v : ℕ → Fin 4 → ℤ) (single : ℕ → ℤ) (i : Fin 4) :
    labels S v single (free S (site n i)) = v n i := by
  let u := free S (site n i)
  have he : ∃ z, origin S u z := ⟨(n,i),hn,rfl⟩
  have hm := he.choose_spec
  obtain ⟨h₁,h₂⟩ := disjoint_free hs hm.1 hn he.choose.2 i hm.2
  rw [labels,dite_eq_left he,h₁,h₂]

/-- Simultaneous deterministic interpolation on the full sieved set. The
first three free signs at every row and all singleton labels are arbitrary. -/
theorem program (hs : primeSet S) (b a c d single : ℕ → ℤ)
    (hb : ∀ n, (b n)^2 = 1) (ha : ∀ n, (a n)^2 = 1) (hc : ∀ n, (c n)^2 = 1)
    (hd : ∀ n, (d n)^2 = 1) (hu : ∀ n, (single n)^2 = 1) :
    let v := fun n => frame (b n) (a n) (c n) (d n)
    let x := liftX S (labels S v single)
    x 1 = 1 ∧ (∀ n, (x n)^2 = 1) ∧
    (∀ p ∈ S, ∀ n : ℕ, 0 < n → x (p*n) = -x n) ∧
    ∀ n, admissible S n → Q x n = b n := by
  intro v x
  let L := labels S v single
  have hl (u : ℕ) : (L u)^2 = 1 := by
    unfold L labels
    split
    · unfold v frame
      split_ifs <;> simp [mul_pow,hb,ha,hc,hd]
    · exact hu _
  obtain ⟨h₁,h₂,h₃⟩ := signed_lift hs _ hl
  refine ⟨h₁,h₂,h₃,fun n hn => ?_⟩
  have he (i) : x (site n i) = L 1 * mark S (site n i) * v n i := by
    unfold x liftX
    rw [reads_label hs hn]
  have hv : v n 0 * v n 1 * v n 2 * v n 3 = -b n := by
    change a n * c n * d n * (-b n * a n * c n * d n) = _
    trans -b n * (a n)^2 * (c n)^2 * (d n)^2
    · ring
    · rw [ha,hc,hd];ring
  trans ((L 1)^2)^2 * Q (mark S) n * (v n 0 * v n 1 * v n 2 * v n 3)
  · simp only [Q,he]
    ring
  · rw [hl,sign_correction hs hn,hv]
    ring

end
end IsolatedQuartic
end
