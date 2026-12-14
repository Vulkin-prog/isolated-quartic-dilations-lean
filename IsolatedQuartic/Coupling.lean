module

public import IsolatedQuartic.BasisData
public import IsolatedQuartic.Swaps

/-! # An involutive coupling separating all pairs of growing prime windows -/
open Finset
open scoped Classical
noncomputable section
namespace IsolatedQuartic
public section

variable {M q J n i j r s X L u v : ℕ}

open Filter
open scoped Topology

/-- Explicit conditions with no remainder or incomplete-cell correction. -/
theorem finite_coupling (hq : 0 < q) (hm : 0 < M) (hc : q.Coprime M)
    (ht : 3*(J+1)*M.totient ≤ M) (hx : 2*(q*M) ≤ X) {H : ℝ} (hh : (q*M:ℕ) ≤ H) :
    couples X q J H := by
  obtain ⟨f,hf⟩ := reserve hm ht
  have he := involutive hc hf X
  refine ⟨exchange X q M J f,he,?_,?_⟩
  · ext n
    constructor
    · intro hn
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
      exact (location _ _ _ _ hu).1
    exact fun hn => mem_image.mpr ⟨_,(location q M J f hn).1,he n⟩
  intro n hn
  obtain ⟨_,hd,h₁,h₂⟩ := location q M J f hn
  refine ⟨hd,?_,fun i hi j hj => separate hq hm hc hf hx hn hi hj⟩
  have h₃ : (exchange X q M J f n:ℝ) ≤ n+((q*M:ℕ):ℝ) := by exact_mod_cast h₁
  have h₄ : (n:ℝ) ≤ exchange X q M J f n+((q*M:ℕ):ℝ) := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith

variable {H : ℕ → ℝ}

theorem eventual_coupling (hh : Tendsto H atTop atTop) (hq : 0 < q) (J : ℕ) :
    ∀ᶠ X in atTop, couples X q J (H X) := by
  obtain ⟨M,hm,hc,ht⟩ := thin_period hq (3*(J+1))
  filter_upwards [eventually_ge_atTop (2*(q*M)),hh.eventually (eventually_ge_atTop
    ((q*M:ℕ):ℝ))] with X hx hX
  exact finite_coupling hq hm hc ht hx hX

/-- Stronger form of Proposition 8.1. The same involution handles every pair
of offsets through a common diverging cutoff, including (0,2). -/
theorem window_coupling (hh : Tendsto H atTop atTop) :
    ∃ B : ℕ → ℕ, Tendsto B atTop atTop ∧
    (∀ d : ℕ, 0 < d → ∀ᶠ X in atTop, d ∣ (B X).factorial) ∧
    ∀ᶠ X in atTop, couples X (B X).factorial (B X) (H X) := by
  let P (X j : ℕ) := couples X j.factorial j (H X)
  let B (X : ℕ) := Nat.findGreatest (P X) X
  have hb : Tendsto B atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop j,eventual_coupling hh (Nat.factorial_pos j) j]
      with X hx hX
    exact Nat.le_findGreatest (P:=P X) hx hX
  refine ⟨B,hb,fun d hd => ?_,?_⟩
  · filter_upwards [hb.eventually (eventually_ge_atTop d)] with X hx
    exact Nat.dvd_factorial hd hx
  filter_upwards [eventual_coupling hh (Nat.factorial_pos 0) 0] with X hx
  exact Nat.findGreatest_spec (P:=P X) (Nat.zero_le X) hx

/-- The uniform-law formulation encoded by two exact finite populations
and a bijection. The second sample is σ(n)+2. -/
theorem prime_coupling (hh : Tendsto H atTop atTop) :
    ∃ Q : ℕ → ℕ, (∀ X, 0 < Q X) ∧ (∀ d : ℕ, 0 < d → ∀ᶠ X in atTop, d ∣ Q X) ∧
    ∀ᶠ X in atTop, ∃ σ : ℕ → ℕ, Function.Involutive σ ∧
      (Ioc X (2*X)).image σ = Ioc X (2*X) ∧
      (Ioc X (2*X)).image (fun n => σ n + 2) = Ioc (X+2) (2*X+2) ∧
      ∀ n ∈ Ioc X (2*X), σ n+2 ≡ n+2 [MOD Q X] ∧ |((σ n+2:ℕ):ℝ)-n-2| ≤ H X ∧
        (n.Prime → ¬(σ n+2).Prime) := by
  obtain ⟨B,hb,hd,he⟩ := window_coupling hh
  refine ⟨fun X => (B X).factorial,fun _ => Nat.factorial_pos _,hd,?_⟩
  filter_upwards [he,hb.eventually (eventually_ge_atTop 2)] with X hx hX
  obtain ⟨σ,hs,hm,hu⟩ := hx
  refine ⟨σ,hs,hm,?_,?_⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
      have h : σ n ∈ Ioc X (2*X) := hm ▸ (mem_image_of_mem σ hn)
      simp only [mem_Ioc] at h ⊢
      omega
    intro hv
    have hl := mem_Ioc.mp hv
    have ht : v-2 ∈ (Ioc X (2*X)).image σ := by rw [hm,mem_Ioc];omega
    obtain ⟨n,hn,hen⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨n,hn,by omega⟩
  intro n hn
  obtain ⟨hc,hl,hr⟩ := hu n hn
  refine ⟨hc.add_right 2,?_,?_⟩
  · push_cast
    rwa [show (σ n:ℝ)+2-n-2=σ n-n by ring]
  simpa using hr 0 (Nat.zero_le _) 2 hX

end
end IsolatedQuartic
end
