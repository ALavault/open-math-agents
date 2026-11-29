import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H3_R1
import Mathlib

namespace Go2

lemma iter_sub (S : Finset ℕ) (F : Finset ℕ → Finset ℕ)
    (hF : ∀ A ⊆ S, A ⊆ F A ∧ F A ⊆ S) :
    ∀ (k : ℕ) (A : Finset ℕ), A ⊆ S → (F^[k]) A ⊆ S := by
  intro k
  induction k with
  | zero => intro A hA; simpa using hA
  | succ k ih =>
    intro A hA
    rw [Function.iterate_succ_apply]
    exact ih (F A) (hF A hA).2

lemma stab (S : Finset ℕ) (F : Finset ℕ → Finset ℕ)
    (hF : ∀ A ⊆ S, A ⊆ F A ∧ F A ⊆ S) :
    ∀ (d : ℕ) (I : Finset ℕ), I ⊆ S → (S \ I).card ≤ d →
      ∀ k : ℕ, (F^[k]) I ⊆ (F^[d]) I := by
  intro d
  induction d with
  | zero =>
    intro I hI hc k
    have hemp : S \ I = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
    have hSI : S ⊆ I := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have h1 : (F^[k]) I ⊆ S := iter_sub S F hF k I hI
    simpa using h1.trans hSI
  | succ d ih =>
    intro I hI hc k
    by_cases hfix : F I = I
    · rw [Function.iterate_fixed hfix, Function.iterate_fixed hfix]
    · have hsub : I ⊆ F I := (hF I hI).1
      have hFS : F I ⊆ S := (hF I hI).2
      have hss : I ⊂ F I := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hfix h.symm⟩
      have hlt : (S \ F I).card < (S \ I).card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset_sdiff (le_refl S) hsub, ?_⟩
        intro heq
        obtain ⟨x, hxF, hxI⟩ := Finset.exists_of_ssubset hss
        have hx : x ∈ S \ I := Finset.mem_sdiff.mpr ⟨hFS hxF, hxI⟩
        rw [← heq] at hx
        exact (Finset.mem_sdiff.mp hx).2 hxF
      have hc' : (S \ F I).card ≤ d := by omega
      have key := ih (F I) hFS hc'
      rw [Function.iterate_succ_apply]
      cases k with
      | zero =>
        have := key 0
        simp only [Function.iterate_zero, id_eq] at this ⊢
        exact hsub.trans this
      | succ k =>
        rw [Function.iterate_succ_apply]
        exact key k

end Go2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H3_R1.H2 := by
  intro S I F hI hF d hd k
  exact Go2.stab S F hF d I hI hd k
