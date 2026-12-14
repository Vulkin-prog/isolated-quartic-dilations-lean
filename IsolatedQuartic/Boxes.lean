module

public import IsolatedQuartic.Jensen

/-! # The box bound in every order, with unrelated coordinate laws -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
@[expose] public section

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {μ ν : G → ℝ} {F K : (G → ℂ) → ℝ} {P : List (G → ℝ)}

theorem steps_mono (hμ : law μ) (h : ∀ g, F g ≤ K g) (f : G → ℂ) :
    step μ F f ≤ step μ K f := by
  exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h _) (mul_nonneg (hμ.1 u) (hμ.1 v))

omit [Fintype G] in
theorem face_square (u v x y : G) (f : G → ℂ) :
    faces (faces f u v) x y = faces (faces f x y) u v := by
  funext t
  simp only [faces,map_mul,starRingEnd_self_apply,add_assoc]
  rw [add_comm x u,add_comm x v,add_comm y u,add_comm y v]
  ring

omit [AddCommGroup G] in
theorem switch_pairs (W : G → G → G → G → ℝ) :
    ∑ u, ∑ v, ∑ x, ∑ y, W u v x y = ∑ x, ∑ y, ∑ u, ∑ v, W u v x y := by
  rw [rotate_three (fun u v x => ∑ y, W u v x y)]
  exact sum_congr rfl fun x _ => rotate_three (fun u v y => W u v x y)

/-- Adjacent directions of the box can always be interchanged. -/
theorem commute_steps (μ ν : G → ℝ) (F : (G → ℂ) → ℝ) (f : G → ℂ) :
    step μ (step ν F) f = step ν (step μ F) f := by
  simp only [step,mul_sum]
  rw [switch_pairs]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [face_square]
  ring

/-- Only one direction needs replacement at a time. -/
theorem replace_one (hP : ∀ ν ∈ P, law ν) (hμ : law μ) (f : G → ℂ) :
    step flat (boxes P) f ≤ step μ (boxes P) f := by
  induction P generalizing f with
  | nil => exact first_direction hμ f
  | cons ν P ih =>
    have hv := hP ν List.mem_cons_self
    have hu (w) (h : w ∈ P) := hP w (List.mem_cons_of_mem _ h)
    change step flat (step ν (boxes P)) f ≤ step μ (step ν (boxes P)) f
    rw [commute_steps flat ν,commute_steps μ ν]
    exact steps_mono hv (ih hu) f

/-- Lemma 5.2 with a different probability distribution in every direction,
stated on the raw cube averages. The empty list gives equality. -/
theorem mixed_boxes (hP : ∀ ν ∈ P, law ν) (f : G → ℂ) :
    boxes (List.replicate P.length flat) f ≤ boxes P f := by
  induction P generalizing f with
  | nil => exact le_rfl
  | cons μ P ih =>
    have hm := hP μ List.mem_cons_self
    have hu (w) (h : w ∈ P) := hP w (List.mem_cons_of_mem _ h)
    rw [List.length_cons,List.replicate_succ]
    exact (steps_mono flat_law (ih hu) f).trans (replace_one hu hm f)

/-- The single-law formulation of the paper for any finite abelian group. -/
theorem local_boxes (hμ : law μ) (s : ℕ) (f : G → ℂ) :
    boxes (List.replicate s flat) f ≤ boxes (List.replicate s μ) f := by
  have hh (ν) (h : ν ∈ List.replicate s μ) : law ν := (List.mem_replicate.mp h).2.symm ▸ hμ
  simpa only [List.length_replicate] using mixed_boxes hh f

end
end IsolatedQuartic
end
