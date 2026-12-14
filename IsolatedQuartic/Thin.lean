module

public import IsolatedQuartic.Geometry
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Fintype.EquivFin

/-! # An elementary sieve for the coupling, uniform in a finite window -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
@[expose] public section

variable {M q J n i : ℕ} {P : Finset ℕ}

/-- A finite reciprocal mass of any prescribed size, above any lower cutoff. -/
theorem mass (q N : ℕ) : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ q < p) ∧
    (N:ℝ)/2 ≤ ∑ p ∈ P, 1/(p:ℝ) := by
  induction N with
  | zero => exact ⟨∅,by simp⟩
  | succ N ih =>
    obtain ⟨P,hp,hs⟩ := ih
    let k := P.sup id + q + 1
    let U := (4 ^ (#k.primesBelow+1)).succ.primesBelow \ k.primesBelow
    have hu (p) (h : p ∈ U) : Nat.Prime p ∧ k ≤ p := by
      obtain ⟨ha,hb⟩ := mem_sdiff.mp h
      have hh := Nat.prime_of_mem_primesBelow ha
      exact ⟨hh,not_lt.mp fun hl => hb (Nat.mem_primesBelow.mpr ⟨hl,hh⟩)⟩
    have hd : Disjoint P U := by
      rw [disjoint_left]
      intro p h he
      have hl : p ≤ P.sup id := le_sup (f:=id) h
      have ht := (hu p he).2
      unfold k at ht
      omega
    refine ⟨P ∪ U,?_,?_⟩
    · intro p h
      rcases mem_union.mp h with h | h
      · exact hp p h
      have hh := hu p h
      exact ⟨hh.1,by unfold k at hh;omega⟩
    rw [sum_union hd,Nat.cast_succ]
    have ht : 1/2 ≤ ∑ p ∈ U, 1/(p:ℝ) := one_half_le_sum_primes_ge_one_div k
    linarith

/-- Only the linear lower bound for the reciprocal Euler product is needed. -/
theorem mass_totient (hp : ∀ p ∈ P, Nat.Prime p) :
    ((∏ p ∈ P, p).totient:ℝ) * (1+∑ p ∈ P, 1/(p:ℝ)) ≤ ((∏ p ∈ P, p : ℕ):ℝ) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P h ih =>
    have hh := hp p (mem_insert_self _ _)
    have h' (x) (hx : x ∈ P) := hp x (mem_insert_of_mem hx)
    have hc : p.Coprime (∏ x ∈ P, x) := Nat.coprime_prod_right_iff.mpr fun x hx =>
      (Nat.coprime_primes hh (h' x hx)).mpr (by rintro rfl;exact h hx)
    rw [prod_insert h,Nat.totient_mul hc,Nat.totient_prime hh,sum_insert h,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_sub hh.one_le,Nat.cast_one]
    have hm : 0 ≤ ∑ x ∈ P, 1/(x:ℝ) := sum_nonneg fun _ _ => by positivity
    have ht : (0:ℝ) < p := by exact_mod_cast hh.pos
    calc
      _ ≤ p * ((∏ x ∈ P, x).totient:ℝ) * (1+∑ x ∈ P, 1/(x:ℝ)) := by
        have h₁ : ((p:ℝ)-1) * (1+(1/p+∑ x ∈ P, 1/(x:ℝ))) ≤
            p * (1+∑ x ∈ P, 1/(x:ℝ)) := by
          have hr : (0:ℝ) < 1 / p := by positivity
          have hr' : (p:ℝ)*(1/p)=1 := mul_one_div_cancel ht.ne'
          nlinarith
        nlinarith only [mul_le_mul_of_nonneg_right h₁
          (Nat.cast_nonneg (α:=ℝ) (∏ x ∈ P, x).totient)]
      _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (ih h') ht.le

/-- Period M coprime to any prescribed positive modulus and with as small
a totient ratio as desired. -/
theorem thin_period (hq : 0 < q) (L : ℕ) :
    ∃ M, 0 < M ∧ q.Coprime M ∧ L * M.totient ≤ M := by
  obtain ⟨P,hp,hs⟩ := mass q (2*L)
  refine ⟨∏ p ∈ P, p,prod_pos (fun p h => (hp p h).1.pos),?_,?_⟩
  · exact Nat.coprime_prod_right_iff.mpr fun p h =>
      ((hp p h).1.coprime_iff_not_dvd.mpr fun he =>
        (Nat.le_of_dvd hq he).not_gt (hp p h).2).symm
  have hh := mass_totient (P:=P) fun p h => (hp p h).1
  push_cast at hs
  have hl : (L:ℝ) ≤ 1+∑ p ∈ P, 1/(p:ℝ) := by linarith
  rw [mul_comm]
  exact_mod_cast (mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (α:=ℝ) (∏ x ∈ P, x).totient)).trans hh

end
end IsolatedQuartic
end
