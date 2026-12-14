module

public import IsolatedQuartic.BoxData

/-! # A single direction of the local box inequality -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
@[expose] public section

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {μ ν : G → ℝ}

theorem flat_law : law (flat : G → ℝ) := by
  refine ⟨fun _ => by unfold flat; positivity,?_⟩
  have hc : (Fintype.card G:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [flat,nsmul_eq_mul,hc]

theorem flat_translate (f : G → ℝ) (u : G) : ∑ t, flat t * f (t+u) = ∑ t, flat t * f t :=
  Equiv.sum_comp (Equiv.addRight u) (fun t => flat t * f t)

theorem flat_smooth (g : G → ℝ) (t : G) : smooth flat g t = ∑ u, flat u*g u :=
  Equiv.sum_comp (Equiv.addLeft t) (fun u => flat u * g u)

theorem smooth_mean (hμ : law μ) (g : G → ℝ) :
    ∑ t, flat t * smooth μ g t = ∑ t, flat t * g t := by
  simp only [smooth,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ u, μ u * ∑ t, flat t * g t := by
      apply sum_congr rfl
      intro u _
      rw [← flat_translate g u,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [← sum_mul,hμ.2,one_mul]

/-- Difference of the scalar energies is the spatial variance. -/
theorem variance (hμ : law μ) (g : G → ℝ) :
    (∑ t, flat t * (smooth μ g t)^2) - (∑ t, flat t * (smooth flat g t)^2) =
      ∑ t, flat t * (smooth μ g t - smooth flat g t)^2 := by
  let m := ∑ t, flat t*g t
  have hu : ∑ t : G, flat t * m^2 = m^2 := by rw [← sum_mul,flat_law.2,one_mul]
  have hv : ∑ t, flat t * smooth μ g t * (2*m) = m*(2*m) := by
    rw [← sum_mul,smooth_mean hμ]
  simp_rw [flat_smooth]
  change _ - (∑ t : G, flat t * m^2) = ∑ t, flat t * (smooth μ g t - m)^2
  have he (t : G) : flat t * (smooth μ g t - m)^2 =
      flat t * (smooth μ g t)^2 - flat t * smooth μ g t * (2*m) + flat t * m^2 := by ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,hv,hu]
  ring

theorem scalar_step (hμ : law μ) (g : G → ℝ) :
    (∑ t, flat t*(smooth flat g t)^2) ≤ ∑ t, flat t*(smooth μ g t)^2 := by
  rw [← sub_nonneg,variance hμ]
  exact sum_nonneg fun t _ => mul_nonneg (flat_law.1 t) (sq_nonneg _)

omit [AddCommGroup G] in
theorem rotate_three (F : G → G → G → ℝ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  rw [sum_comm (f:=fun c a => ∑ b, F a b c)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem one_energy (μ : G → ℝ) (f : G → ℂ) :
    step μ anchor f =
      (∑ t, flat t*(smooth μ (fun u => (f u).re) t)^2) +
      (∑ t, flat t*(smooth μ (fun u => (f u).im) t)^2) := by
  unfold step anchor
  simp only [mul_sum]
  rw [rotate_three,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [smooth,sq,sum_mul_sum]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [faces,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem first_direction (hμ : law μ) (f : G → ℂ) :
    step flat anchor f ≤ step μ anchor f := by
  rw [one_energy,one_energy]
  exact add_le_add (scalar_step hμ _) (scalar_step hμ _)

end
end IsolatedQuartic
end
