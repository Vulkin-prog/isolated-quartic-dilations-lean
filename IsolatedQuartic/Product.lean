module

public import IsolatedQuartic.BasisData
/- Adapted from small-roots-fundamental-units-lean, SmallRoots/Product.lean, by Brice Pouly.
   Apache-2.0, commit 90e1295fb8a3c30fe48192298347608c6b44dc41. See docs/reuse.json. -/

public import IsolatedQuartic.Periodic

/-! # Exact finite products of the local densities -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace IsolatedQuartic
public section

end
public section
variable {M p : ℕ} {S : Finset ℕ}

theorem hits_code (M : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    hits M P=#{n ∈ range M | P n} := by unfold hits;congr 1;ext;simp

theorem accepted_base (n : ℕ) : accepted n = true ↔ base n := by
  simp [accepted,base,inRow]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem hits_base : hits 1152 (sift ∅) = 60 := by
  rw [hits_iff (Q:=fun n => accepted n = true) (by simp [sift,accepted_base]),hits_code]
  decide +kernel

theorem hits_prime (hp : large p) : hits (p) (fun n => ¬p∣D n)=p-4 := by
  rw [hits_code]
  have hh := card_filter_add_card_filter_not (s:=range (p)) (fun n => p∣D n)
  rw [card_range,four_count hp.1 hp.2] at hh
  omega

theorem D_mod (d : ℕ) (hd : d∣M) : periodic M (fun n => ¬d∣D n) := by
  intro a b hab
  have he : D a ≡ D b [MOD M] := (hab.mul (hab.add_right 1)).mul
    (((hab.mul_left 3).add_right 1).mul ((hab.mul_left 3).add_right 2))
  exact not_congr (he.dvd_iff hd)

theorem sift_period (S : Finset ℕ) : periodic (period S) (sift S) := by
  intro a b he
  have hm := Nat.ModEq.of_dvd (show 1152 ∣ period S from dvd_mul_right _ _) he
  refine and_congr ?_ ?_
  · unfold base
    refine exists_congr fun t => and_congr_right (fun ht => ?_)
    have hx : a % t.2 = b % t.2 := Nat.ModEq.of_dvd (rows_valid t ht).2.2.1 hm
    simp only [inRow,hx]
  exact forall_congr' (fun p => forall_congr' (fun hp =>
    D_mod _ (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q : ℕ => q) hp) _) _ _ he))

theorem period_positive (hs : ∀ p ∈ S, large p) : 0<period S :=
  Nat.mul_pos (by decide) (prod_pos fun p hp => (hs p hp).1.pos)

theorem coprime_period (hs : ∀ a ∈ S, large a) (hp : large p) (h : p∉S) :
    (p).Coprime (period S) := by
  have hc : p.Coprime 2 := (Nat.coprime_primes hp.1 Nat.prime_two).mpr (by have := hp.2;omega)
  have he : p.Coprime 3 := (Nat.coprime_primes hp.1 Nat.prime_three).mpr (by have := hp.2;omega)
  refine Nat.coprime_mul_iff_right.mpr ⟨?_,Nat.coprime_prod_right_iff.mpr ?_⟩
  · rw [show 1152=2^7*3^2 by decide,Nat.coprime_mul_iff_right]
    exact ⟨hc.pow_right _,he.pow_right _⟩
  intro a ha
  exact (Nat.coprime_primes hp.1 (hs a ha).1).mpr (fun e => h (e ▸ ha))

theorem count_product (hs : ∀ p ∈ S, large p) :
    hits (period S) (sift S) = 60 * ∏ p ∈ S, (p-4) := by
  induction S using Finset.induction_on with
  | empty => simpa [period] using hits_base
  | @insert p S h ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht (a) (ha : a ∈ S) := hs a (mem_insert_of_mem ha)
    have he : period (insert p S)=p*period S := by unfold period;rw [prod_insert h];ring
    have hh (n) : sift (insert p S) n ↔ ¬p∣D n ∧ sift S n := by
      simp only [sift,forall_mem_insert];tauto
    rw [he,hits_iff hh,hits_crt hp.1.pos (period_positive ht)
      (coprime_period ht hp h) (D_mod _ (dvd_refl _)) (sift_period S),hits_prime hp,ih ht,
      prod_insert h]
    ring

theorem through_large (S : Set ℕ) (z : ℕ) : ∀ p ∈ primesTo S z, large p := fun _ h => (mem_filter.mp h).2.2

theorem density_product (S : Set ℕ) (z : ℕ) :
    (hits (period (primesTo S z)) (sift (primesTo S z)):ℝ)/period (primesTo S z)=productTo S z := by
  rw [count_product (through_large S z)]
  unfold period productTo
  push_cast
  rw [mul_div_mul_comm,←prod_div_distrib,show (60:ℝ)/1152=5/96 by norm_num]
  congr 1
  apply prod_congr rfl
  intro p hp
  have hh := (through_large S z p hp).2
  rw [Nat.cast_sub (by nlinarith : 4≤p)]
  push_cast
  field_simp

end
end IsolatedQuartic
end
