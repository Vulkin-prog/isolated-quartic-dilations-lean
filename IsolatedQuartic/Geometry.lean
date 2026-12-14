module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Masked

/-! # Collisions and roots in the displaced product -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

variable {S : Set ℕ} {a b : Row} {n m k l p : ℕ}

/-- No prime outside S can identify the two free labels of n and pn. -/
theorem outside (hp : p.Prime) (he : p ∉ S) (hn : 0 < n) :
    free S n < free S (p*n) := by
  have hh : 0 < free S n := List.prod_pos fun _ ha =>
    Nat.pos_of_mem_primeFactorsList (List.mem_filter.mp ha).1
  rw [free_prime hp hn,ite_eq_right he]
  exact lt_mul_of_one_lt_left hh hp.one_lt

/-- In coordinates opposite to the roots in 3n, only the unshifted
configuration of distinct roots can be a progression. -/
theorem isolates {h r d : ℤ} (hd : 0 < d)
    (hu : h ≠ -2 ∧ h ≠ -1 ∧ h ≠ 1 ∧ h ≠ 2)
    (h₀ : among r d 0) (h₃ : among r d 3)
    (h₁ : among r d (h+1)) (h₂ : among r d (h+2)) :
    h = 0 ∧ r = 0 ∧ d = 1 := by
  obtain ⟨i,hi,hi',he⟩ := h₁
  obtain ⟨j,hj,hj',hf⟩ := h₂
  have hdiv : d ∣ 1 := ⟨j-i,by rw [mul_sub];omega⟩
  have hx := Int.eq_one_of_dvd_one hd.le hdiv
  subst d
  obtain ⟨k,hk,hk',hg⟩ := h₀
  obtain ⟨l,hl,hl',hh⟩ := h₃
  omega

/-- Repeated roots give four exact binary products. -/
theorem repeated (x : ℕ → ℤ) (hx : ∀ i, (x i)^2 = 1)
    (hx₃ : ∀ i, 0 < i → x (3*i) = -x i) (hn : 0 < n) :
    -shifted x n (-2) = x (n+1)*x (3*n-1) ∧
    -shifted x n (-1) = x (n+1)*x (3*n+1) ∧
    -shifted x n 1 = x n*x (3*n+2) ∧
    -shifted x n 2 = x n*x (3*n+4) := by
  have hh : x (3*n+3) = -x (n+1) := by rw [show 3*n+3=3*(n+1) by omega,hx₃ _ (by omega)]
  unfold shifted
  rw [show (3*(n:ℤ)+ -2+1).toNat=3*n-1 by omega,
    show (3*(n:ℤ)+ -2+2).toNat=3*n by omega,
    show (3*(n:ℤ)+ -1+1).toNat=3*n by omega,
    show (3*(n:ℤ)+ -1+2).toNat=3*n+1 by omega,
    show (3*(n:ℤ)+1+1).toNat=3*n+2 by omega,
    show (3*(n:ℤ)+1+2).toNat=3*n+3 by omega,
    show (3*(n:ℤ)+2+1).toNat=3*n+3 by omega,
    show (3*(n:ℤ)+2+2).toNat=3*n+4 by omega,hx₃ _ hn,hh]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination x (n+1)*x (3*n-1) * hx n
  · linear_combination x (n+1)*x (3*n+1) * hx n
  · linear_combination x n*x (3*n+2) * hx (n+1)
  · linear_combination x n*x (3*n+4) * hx (n+1)

/-- If two affine lines agree twice they agree at every real argument. -/
theorem agree_twice {a b c d t u : ℝ} (h : t ≠ u) (ht : a*t+b=c*t+d)
    (hu : a*u+b=c*u+d) : a=c ∧ b=d := by
  have he : (a-c)*(t-u) = 0 := by linear_combination ht-hu
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h))
  subst c
  exact ⟨rfl,by linarith⟩

end
end IsolatedQuartic
end
