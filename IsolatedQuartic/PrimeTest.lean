module

public import IsolatedQuartic.Program
public import Mathlib.Data.Finset.Range

/-! # Exact local root counts on the improved support -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
@[expose] public section

variable {S : Set ℕ} {a b : Row} {n m k l p : ℕ}

/-- The excluded factors at a prime. -/
theorem one_column (hp : p.Prime) (h : p ∣ D n) :
    p ∣ n ∨ p ∣ n+1 ∨ p ∣ 3*n+1 ∨ p ∣ 3*n+2 := by
  simp only [D,hp.dvd_mul,or_assoc] at h
  exact h

theorem single_root (hp : p.Prime) (hl : 5 ≤ p) {r b : ℕ} (hn : n < p) (hr : r < p)
    (h : p ∣ 3*r+b) (hd : p ∣ 3*n+b) : n=r := by
  have hc : p.Coprime 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
  have he := (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr h).symm
  exact (Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_right_cancel' b he)).eq_of_lt_of_lt hn hr

theorem four_roots (hp : p.Prime) (hl : 5 ≤ p) (a b : ℕ)
    (ha : p ∣ 3*a+1) (hb : p ∣ 3*b+2) (h₁ : 0 < a) (h₂ : 0 < b)
    (h₃ : a < p-1) (h₄ : b < p-1) (hne : a ≠ b) :
    #{n ∈ range p | p ∣ D n} = 4 := by
  have he : {n ∈ range p | p ∣ D n} = ({0,a,b,p-1} : Finset ℕ) := by
    ext n
    simp only [mem_filter,mem_range,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hn,h⟩
      rcases one_column hp h with h|h|h|h
      · exact Or.inl (Nat.eq_zero_of_dvd_of_lt h hn)
      · have := Nat.le_of_dvd (by omega : 0 < n+1) h
        omega
      · exact Or.inr (Or.inl (single_root hp hl hn (by omega) ha h))
      exact Or.inr (Or.inr (Or.inl (single_root hp hl hn (by omega) hb h)))
    rintro (rfl|rfl|rfl|rfl)
    · simp [D,hp.pos]
    · exact ⟨by omega,dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ha _) _⟩
    · exact ⟨by omega,dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hb _) _⟩
    · have h : p ∣ p-1+1 := by rw [Nat.sub_add_cancel (by omega)]
      exact ⟨by omega,dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _⟩
  rw [he,card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    <;> simp only [mem_insert,mem_singleton] <;> omega

/-- All primes at least five, including 11, exclude exactly four classes. -/
theorem four_count (hp : p.Prime) (hl : 5 ≤ p) :
    #{n ∈ range p | p ∣ D n} = 4 := by
  have hh : ¬3 ∣ p := Nat.prime_three.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
  rw [Nat.dvd_iff_mod_eq_zero] at hh
  rcases (by omega : p%3=1 ∨ p%3=2) with h|h
  · exact four_roots hp hl (p/3) (2*(p/3)) ⟨1,by omega⟩ ⟨2,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
  exact four_roots hp hl (2*(p/3)+1) (p/3) ⟨2,by omega⟩ ⟨1,by omega⟩
    (by omega) (by omega) (by omega) (by omega) (by omega)

end
end IsolatedQuartic
end
