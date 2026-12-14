module

public import IsolatedQuartic.Strip

/-! # Divergence propagates to every later stratum -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
@[expose] public section

variable {S : Set ℕ} {m r p : ℕ} {g : ℕ → ℤ}

/-- Total prime-factor count with multiplicity. -/
def omegaN (n : ℕ) := n.primeFactorsList.length

/-- The Liouville function on positive integers. -/
def liouville (n : ℕ) : ℤ := (-1)^omegaN n

/-- The mass assigned to each erroneous integer of a prescribed stratum. -/
def defectFee (g : ℕ → ℤ) (r n : ℕ) : ℝ :=
  if omegaN n = r ∧ g n ≠ liouville n then 1/(n:ℝ) else 0

/-- Exact signed dilation for each prime in S. -/
def dilates (S : Set ℕ) (g : ℕ → ℤ) :=
  ∀ p ∈ S, ∀ n : ℕ, 0 < n → g (p*n) = -g n

theorem flip_prime (hp : p.Prime) (hm : 0 < m) :
    omegaN (p*m) = omegaN m+1 ∧ liouville (p*m) = -liouville m := by
  have he := (Nat.perm_primeFactorsList_mul hp.ne_zero hm.ne').length_eq
  rw [Nat.primeFactorsList_prime hp,List.length_append,List.length_singleton,add_comm] at he
  exact ⟨he,by simp [liouville,omegaN,he,pow_succ]⟩

/-- A single error gives divergent reciprocal mass one stratum higher. -/
theorem next_stratum (hs : ∀ p ∈ S, Nat.Prime p) (hd : dilates S g)
    (hu : ¬Summable (fun p : S => 1/(p.val:ℝ))) (hm : 0 < m) (he : g m ≠ liouville m) :
    ¬Summable (defectFee g (omegaN m+1)) := by
  intro hh
  have hi : Function.Injective (fun p : S => p.val*m) :=
    fun p q h => Subtype.ext (mul_right_cancel₀ hm.ne' h)
  apply hu
  apply ((hh.comp_injective hi).mul_left (m:ℝ)).congr
  intro p
  have hp := hs p.val p.property
  obtain ⟨h₁,h₂⟩ := flip_prime hp hm
  have h₃ : g (p.val*m) ≠ liouville (p.val*m) := by
    rw [hd _ p.property _ hm,h₂]
    omega
  change (m:ℝ) * defectFee g _ (p.val*m) = _
  rw [defectFee,ite_eq_left ⟨h₁,h₃⟩,Nat.cast_mul]
  have hx := hp.pos
  field_simp

theorem later_error (hs : ∀ p ∈ S, Nat.Prime p) (hd : dilates S g) (hp : p ∈ S)
    (hm : 0 < m) (he : g m ≠ liouville m) (j : ℕ) :
    ∃ n, 0 < n ∧ g n ≠ liouville n ∧ omegaN n = omegaN m+j := by
  induction j with
  | zero => exact ⟨m,hm,he,rfl⟩
  | succ j ih =>
    obtain ⟨n,hn,hh,ht⟩ := ih
    obtain ⟨h₁,h₂⟩ := flip_prime (hs p hp) hn
    refine ⟨p*n,mul_pos (hs p hp).pos hn,?_,by omega⟩
    rw [hd p hp n hn,h₂]
    omega

/-- Corollary 6.2 propagates through all later strata. -/
theorem every_later (hs : ∀ p ∈ S, Nat.Prime p) (hd : dilates S g)
    (hu : ¬Summable (fun p : S => 1/(p.val:ℝ))) (hm : 0 < m)
    (he : g m ≠ liouville m) (hr : omegaN m < r) :
    ¬Summable (defectFee g r) := by
  have hh : S.Nonempty := by
    by_contra hn
    have : IsEmpty S := ⟨fun p => hn ⟨p.val,p.property⟩⟩
    exact hu (by simp)
  obtain ⟨p,hp⟩ := hh
  obtain ⟨n,hn,hg,hk⟩ := later_error hs hd hp hm he (r-omegaN m-1)
  rw [show r=omegaN n+1 by omega]
  exact next_stratum hs hd hu hn hg

/-- Agreement follows as soon as the finite-mass strata are unbounded. -/
theorem cofinal (hs : ∀ p ∈ S, Nat.Prime p) (hd : dilates S g)
    (hu : ¬Summable (fun p : S => 1/(p.val:ℝ)))
    (hf : ∀ L : ℕ, ∃ r, L < r ∧ Summable (defectFee g r)) (hm : 0 < m) :
    g m = liouville m := by
  by_contra he
  obtain ⟨r,hr,hf'⟩ := hf (omegaN m)
  exact every_later hs hd hu hm he hr hf'

end
end IsolatedQuartic
end
