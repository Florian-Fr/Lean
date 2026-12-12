module

public import TopComb.Kneser.Sarkaria
public import TopComb.ColoredTverberg.Rainbow

/-!
# Colored Tverberg from forbidden monochromatic pairs

Theorem 2.4 of arXiv:1607.01003, with the total-vertex hypothesis needed for the
derivation following Corollary 4.6. The join of the color classes is the rainbow complex.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace IntersectionPatterns

variable {r d k N : ℕ}

/-- Theorem 2.4 of arXiv:1607.01003, with the total-vertex hypothesis
`N + 1 ≥ (r - 1)(d + m + 1) + 1` for `m = k + 1` color classes.
The color classes have at most `2r - 1` vertices each. -/
theorem theorem_2_4 (hpp : IsPrimePow r)
    (_hk : (r - 1) * (d + k + 1) + 1 < r * (k + 2))
    (col : Fin (N + 1) → Fin (k + 1))
    (hcol : ∀ c, (univ.filter fun v => col v = c).card ≤ 2 * r - 1)
    (hN : (r - 1) * (d + (k + 1) + 1) + 1 ≤ N + 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Cx.rainbow col).space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ (Cx.rainbow col).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  classical
  let C : Fin (k + 1) → Set (Finset (Fin (N + 1))) :=
    fun c => {σ | σ.card = 2 ∧ ∀ v ∈ σ, col v = c}
  let G : Set (Finset (Fin (N + 1))) := ⋃ c, C c
  have hC (c : Fin (k + 1)) : NoDisjointFamily r (C c) := by
    intro σ hσ hdj
    have hsub : univ.biUnion σ ⊆ univ.filter (fun v => col v = c) := by
      intro v hv
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
      exact mem_filter.mpr ⟨mem_univ _, (hσ i).2 v hi⟩
    have hcount := (card_le_card hsub).trans (hcol c)
    rw [card_biUnion (fun i _ j _ hij => hdj i j hij)] at hcount
    have htwo (i : Fin r) : (σ i).card = 2 := (hσ i).1
    simp only [htwo, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hcount
    have hr := hpp.two_le
    omega
  have hcomplex : Cx.ofMissing G = Cx.rainbow col := by
    apply Cx.eq_of_faces_eq
    ext σ
    constructor
    · rintro ⟨hne, havoid⟩
      refine ⟨hne, ?_⟩
      intro a ha b hb hab
      by_contra hneab
      have hpair : ({a, b} : Finset (Fin (N + 1))) ∈ G := by
        refine Set.mem_iUnion.mpr ⟨col a, ?_⟩
        refine ⟨by simp [hneab], ?_⟩
        intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · rfl
        · have heq : v = b := mem_singleton.mp hv
          simpa [heq] using hab.symm
      exact havoid {a, b} hpair
        (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
    · rintro ⟨hne, hinj⟩
      refine ⟨hne, ?_⟩
      intro τ hτ hτσ
      obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hτ
      obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hc.1
      have ha : a ∈ τ := by simp [heq]
      have hb : b ∈ τ := by simp [heq]
      exact hab (hinj (hτσ ha) (hτσ hb) ((hc.2 a ha).trans (hc.2 b hb).symm))
  have hbound : (r - 1) * (d + (k + 1) + 1) ≤ N := by omega
  have hf' : ContinuousOn f (Cx.ofMissing G).space := by simpa only [hcomplex] using hf
  obtain ⟨σ, hσ, hdj, hmeet⟩ := sarkaria hpp hbound G C hC Set.Subset.rfl f hf'
  exact ⟨σ, by simpa only [hcomplex] using hσ, hdj, hmeet⟩

end IntersectionPatterns
