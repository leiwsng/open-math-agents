import FormalConjectures.ErdosProblems.«359»

/-!
This shortens the prefix certificate proof by Riccardo Trezzi, which builds on
the original proof by carl2sheriff and the certificate by MMexicann.
-/

open Finset

private def B (i : ℕ) : ℕ := [1, 2, 4, 5, 8, 10, 14, 15].getD i 0

private lemma P : ∀ j < 7, B j < B (j+1) ∧
    (∀ a ≤ j, ∀ b ≤ j, B (j+1) ≠ ∑ i ∈ Icc a b, B i) ∧
    ∀ m < B (j+1), B j < m → ∃ a ≤ j, ∃ b ≤ j, m = ∑ i ∈ Icc a b, B i := by
  decide

theorem OMA.solution : type_of% @Erdos359.erdos_359.variants.isGoodFor_1_low_values := by
  intro A hA
  have H (i) (hi : i ≤ 7) : A i = B i := by
    induction i using Nat.case_strong_induction_on with
    | hz => exact hA.1
    | hi j ih =>
      obtain ⟨p,q,r⟩ := P j (by omega)
      have h i hi := ih i hi (by omega)
      have k a b (s : Icc a b ⊆ Iic j) :
          ∑ i ∈ Icc a b, A i = ∑ i ∈ Icc a b, B i :=
        sum_congr rfl fun i hi => h i (mem_Iic.1 (s hi))
      refine (hA.2.2 j).unique ⟨⟨h j le_rfl ▸ p, fun a b s => ?_⟩,
        fun m ⟨hm,t⟩ => not_lt.1 fun l => ?_⟩
      · rw [k a b s]
        have hb (e : a ≤ b) := mem_Iic.1 (s (right_mem_Icc.2 e))
        grind [Icc_eq_empty_of_lt, Finset.sum_empty]
      · obtain ⟨a,_,b,hb,e⟩ := r m l (h j le_rfl ▸ hm)
        have s : Icc a b ⊆ Iic j := Icc_subset_Iic_self.trans (Iic_subset_Iic.2 hb)
        exact t a b s (k a b s ▸ e)
  rw [show Set.Iic 7 = {0, 1, 2, 3, 4, 5, 6, 7} by ext; simp; omega]
  simp [Set.image_insert_eq, H, B]
