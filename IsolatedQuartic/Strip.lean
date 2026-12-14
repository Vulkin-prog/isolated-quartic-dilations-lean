module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Templates

/-! # Signed division at every selected prime -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

variable {S : Set ℕ} {a b : Row} {n m k l p : ℕ}

theorem free_prime (hp : p.Prime) (hn : 0 < n) :
    free S (p*n) = if p ∈ S then free S n else p * free S n := by
  have he := ((Nat.perm_primeFactorsList_mul hp.ne_zero hn.ne').filter (fun a => decide (a ∉ S))).prod_eq
  rw [Nat.primeFactorsList_prime hp] at he
  unfold free
  by_cases hh : p ∈ S <;> simpa [hh] using he

theorem mark_prime (hp : p.Prime) (hn : 0 < n) :
    mark S (p*n) = if p ∈ S then -mark S n else mark S n := by
  have he := ((Nat.perm_primeFactorsList_mul hp.ne_zero hn.ne').filter (fun a => decide (a ∈ S))).length_eq
  rw [Nat.primeFactorsList_prime hp] at he
  unfold mark
  rw [he]
  by_cases hh : p ∈ S <;> simp [hh,pow_succ]

theorem free_one (S : Set ℕ) : free S 1 = 1 ∧ mark S 1 = 1 := by
  simp [free,mark]

/-- Every sign assignment gives a normalised sequence with all exact
dilations, before any use of probability. -/
theorem signed_lift (hs : primeSet S) (label : ℕ → ℤ) (hl : ∀ i, (label i)^2 = 1) :
    liftX S label 1 = 1 ∧ (∀ n, (liftX S label n)^2 = 1) ∧
    ∀ p ∈ S, ∀ n : ℕ, 0 < n → liftX S label (p*n) = -liftX S label n := by
  refine ⟨?_,?_,?_⟩
  · rw [liftX,(free_one S).1,(free_one S).2,mul_one,← sq,hl]
  · intro n
    have hh : mark S n ^2 = 1 := by
      unfold mark
      rw [← pow_mul,mul_comm,pow_mul]
      norm_num
    simp [liftX,mul_pow,hl,hh]
  · intro p hp n hn
    simp [liftX,free_prime (hs.2.2 p hp) hn,mark_prime (hs.2.2 p hp) hn,hp]

theorem no_selected (hn : 0 < n) (h : ∀ p ∈ S, ¬p ∣ n) :
    free S n = n ∧ mark S n = 1 := by
  have ht (p : ℕ) (hp : p ∈ n.primeFactorsList) : p ∉ S :=
    fun he => h p he (Nat.dvd_of_mem_primeFactorsList hp)
  unfold free mark
  have hx : n.primeFactorsList.filter (fun a => decide (a ∉ S)) = n.primeFactorsList :=
    List.filter_eq_self.mpr fun p hp => by simp [ht p hp]
  have hy : n.primeFactorsList.filter (fun a => decide (a ∈ S)) = [] :=
    List.filter_eq_nil_iff.mpr fun p hp => by simp [ht p hp]
  rw [hx,hy,Nat.prod_primeFactorsList hn.ne']
  simp

theorem argument_dvd (n : ℕ) (i : Fin 4) : site n i ∣ D n := by
  unfold site D
  split_ifs
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem row_number (h : inRow n a) : n = a.1 + a.2*(n/a.2) := by
  rw [← (show n%a.2=a.1 from h),Nat.mod_add_div]

theorem den_cases (a : Row) (i : Fin 4) : den a i = 1 ∨ den a i = 2 ∨ den a i = 4 := by
  unfold den
  split_ifs <;> simp

/-- The candidates retain their promised free parts after the prime sieve. -/
theorem column_data (hs : primeSet S) (hn : admissible S n) (ha : a ∈ rows) (hh : inRow n a)
    (i : Fin 4) :
    free S (site n i) = headU a i + incU a i*(n/a.2) ∧
      mark S (site n i) = if den a i = 2 then -1 else 1 := by
  let u := headU a i + incU a i*(n/a.2)
  have he : site n i = den a i*u := (congrArg (fun m => site m i) (row_number hh)).trans
    (row_product ha i _)
  obtain ⟨_,_,h₁,_,h₂,h₃⟩ := (rows_valid a ha).2.2.2.2.2 i
  have hu : 0 < u := by unfold u; omega
  have hc : u.Coprime 6 :=
    Nat.coprime_iff_gcd_eq_one.mpr ((row_mod (x:=headU a i) h₃ (n/a.2)).gcd_eq.trans h₂)
  have hm : ∀ p ∈ S, ¬p ∣ u := by
    intro p hp hd
    by_cases h : 5 ≤ p
    · exact hn.2 p hp h (dvd_trans (by rw [he];exact dvd_mul_of_dvd_right hd _ :
        p ∣ site n i) (argument_dvd _ _))
    have h₄ : p ≠ 4 := by rintro rfl;exact absurd (hs.2.2 _ hp) (by decide)
    have h₅ := (hs.2.2 p hp).two_le
    have hg : p ∣ 6 := by rcases (by omega : p=2 ∨ p=3) with rfl|rfl <;> decide
    have : p ∣ 1 := hc ▸ Nat.dvd_gcd hd hg
    exact (hs.2.2 p hp).not_dvd_one this
  obtain ⟨hf,hr⟩ := no_selected hu hm
  rw [he]
  have hp := hs.1
  change _ = u ∧ _
  rcases den_cases a i with h|h|h
  · simp [h,hf,hr]
  · simp [h,hp,free_prime Nat.prime_two hu,mark_prime Nat.prime_two hu,hf,hr]
  · have hx : 0 < 2*u := by omega
    rw [h,show 4*u=2*(2*u) by omega]
    simp [hp,free_prime Nat.prime_two hx,mark_prime Nat.prime_two hx,
      free_prime Nat.prime_two hu,mark_prime Nat.prime_two hu,hf,hr]

end
end IsolatedQuartic
end
