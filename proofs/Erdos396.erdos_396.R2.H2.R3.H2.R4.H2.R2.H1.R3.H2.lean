import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3
import Mathlib

open Finset

namespace Go2

lemma key (T K : ℕ) (A Bs : Finset ℕ) (hK : 0 < K)
    (hsub : ∀ t ∈ A, T ≤ 2 * K * (t + 1) → t ∈ Bs)
    (h : T ≤ K * A.card) : T ≤ 2 * K * Bs.card := by
  have hs : A ⊆ Bs ∪ range (T / (2 * K)) := by
    intro t ht
    rw [mem_union, mem_range]
    by_cases hlow : 2 * K * (t + 1) < T
    · right
      have h1 : t + 1 ≤ T / (2 * K) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        nlinarith
      omega
    · left
      exact hsub t ht (by omega)
  have hcard := card_le_card hs
  have hun := card_union_le Bs (range (T / (2 * K)))
  rw [card_range] at hun
  have hdiv : 2 * K * (T / (2 * K)) ≤ T := Nat.mul_div_le T (2 * K)
  have h2 : K * A.card ≤ K * (Bs.card + T / (2 * K)) :=
    Nat.mul_le_mul_left K (hcard.trans hun)
  nlinarith

end Go2

open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3.H2 := by
  intro k K B M T hK hM h
  refine Go2.key T K _ _ hK ?_ h
  intro t ht hge
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨ht1, fun p hp _ i hi hdiv => ?_⟩
  have h1 := ht2 i hi p hp hdiv
  have h2 : M * T ≤ M * (2 * K * (t + 1)) := Nat.mul_le_mul_left M hge
  have h3 : 2 * K * p ^ 2 ≤ 2 * K * (M * (t + 1)) := by
    calc 2 * K * p ^ 2 ≤ M * T := h1
      _ ≤ M * (2 * K * (t + 1)) := h2
      _ = 2 * K * (M * (t + 1)) := by ring
  have h4 : p ^ 2 ≤ M * (t + 1) := Nat.le_of_mul_le_mul_left h3 (by omega)
  have h5 : 2 ≤ M * (t + 1) := by nlinarith
  omega
