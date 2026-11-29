import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Go1
open Finset

theorem core (a c u : ℕ) (S : Finset ℕ) (L : Finset ℕ) (hc : 0 < c)
    (hp : ∀ p ∈ S, p.Prime)
    (hbal : u * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p))
    (hLS : L ⊆ S)
    (hL : ∀ p ∈ L, (∀ r ∈ S, ¬r ∣ 1+p) ∧ ordCompl[2] (1+p) ≠ 1) :
    3 ^ L.card ≤ c := by
  have hge : ∀ p ∈ L, 3 ≤ ordCompl[2] (1+p) := by
    intro p hpL
    have h1 := (hL p hpL).2
    have h2 : ¬ 2 ∣ ordCompl[2] (1+p) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have h0 : 0 < ordCompl[2] (1+p) := Nat.ordCompl_pos 2 (by omega)
    omega
  have hle : 3 ^ L.card ≤ ∏ p ∈ L, ordCompl[2] (1+p) :=
    Finset.pow_card_le_prod L _ 3 hge
  have hcop : Nat.Coprime (∏ p ∈ L, ordCompl[2] (1+p)) (2 ^ (a+1) * ∏ r ∈ S, r) := by
    apply Nat.Coprime.prod_left
    intro p hpL
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      exact (Nat.coprime_ordCompl Nat.prime_two (by omega)).symm
    · apply Nat.Coprime.prod_right
      intro r hr
      apply Nat.Coprime.symm
      apply ((hp r hr).coprime_iff_not_dvd).mpr
      intro h
      exact (hL p hpL).1 r hr (h.trans (Nat.ordCompl_dvd (1+p) 2))
  have hdvd : (∏ p ∈ L, ordCompl[2] (1+p)) ∣ c * (2 ^ (a+1) * ∏ r ∈ S, r) := by
    have h1 : (∏ p ∈ L, ordCompl[2] (1+p)) ∣ ∏ p ∈ L, (1+p) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.ordCompl_dvd (1+p) 2)
    have h2 : (∏ p ∈ L, (1+p)) ∣ ∏ p ∈ S, (1+p) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hLS
    have h3 : (∏ p ∈ S, (1+p)) ∣ c * (2 ^ (a+1) * ∏ r ∈ S, r) := by
      refine ⟨u, ?_⟩
      rw [mul_comm _ u, hbal]
      ring
    exact h1.trans (h2.trans h3)
  have hdc : (∏ p ∈ L, ordCompl[2] (1+p)) ∣ c := hcop.dvd_of_dvd_mul_right hdvd
  exact hle.trans (Nat.le_of_dvd hc hdc)

end Go1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1_H1_R1.H1 := by
  intro a c u S hc hp hbal
  exact Go1.core a c u S _ hc hp hbal (Finset.filter_subset _ _) (fun p h => (Finset.mem_filter.mp h).2)
