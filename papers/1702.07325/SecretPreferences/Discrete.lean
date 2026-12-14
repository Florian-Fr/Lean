module

public import SecretPreferences.Rental
public import SecretPreferences.Sperner
public import TopComb.FairDivision.FineTriangulation

@[expose] public section

/-!
# The discrete form of Theorem 1

§4 of arXiv:1702.07325 proves Theorem 1 on a fine triangulation of the price simplex. The known
roommates' room choices at the vertices are Sperner labelings, after the rooms are renamed by the
cyclic permutation `i ↦ i + 1` (`corner_relabeling`). The average of the piecewise linear label
maps hits the barycenter in a facet `τ`; on `τ` every `k` of the `n - 1` labelings show at least
`k + 1` labels, so Hall's theorem assigns the known roommates to the rooms left by the secretive
roommate (`theorem_1_discrete`). With triangulations of small mesh this is Theorem 1 up to
one-cent error margins (`theorem_1_one_cent`).
-/

noncomputable section

-- The paper uses Mathlib's set of barycentric coordinates.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

open Set
open scoped BigOperators

namespace SecretPreferences

/-- **Theorem 1 of arXiv:1702.07325, discrete form** (the argument of §4). For `m` Sperner
labelings of a finite triangulation of the simplex with `m + 1` vertices, there is a facet `σ` on
which every nonempty set of `k` labelings shows at least `k + 1` labels. Consequently, whichever
label `j₀` is removed, the labelings can be matched bijectively to the remaining labels, each to a
label it shows on `σ`. -/
theorem theorem_1_discrete {m : ℕ} {T : Geometry.SimplicialComplex ℝ (Fin (m + 1) → ℝ)}
    (hfin : T.faces.Finite) (hspace : T.space = stdSimplex ℝ (Fin (m + 1)))
    (ℓ : Fin m → (Fin (m + 1) → ℝ) → Fin (m + 1)) (hℓ : ∀ j, IsSpernerLabeling T (ℓ j)) :
    ∃ σ ∈ T.faces, σ.card = m + 1 ∧
      (∀ S : Finset (Fin m), S.Nonempty →
        S.card + 1 ≤ ((S ×ˢ σ).image fun p => ℓ p.1 p.2).card) ∧
      ∀ j₀ : Fin (m + 1), ∃ e : Fin m ≃ {j // j ≠ j₀}, ∀ i, ∃ v ∈ σ, ℓ i v = e i := by
  classical
  by_cases hm : m = 0
  · subst m
    obtain ⟨σ, hσ, hcard, -⟩ := sperner hfin hspace (fun _ => 0) (fun v hv => by
      have hvΔ : v ∈ stdSimplex ℝ (Fin 1) := hspace ▸ T.vertices_subset_space hv
      have h1 := hvΔ.2
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1
      rw [h1]
      exact one_pos)
    refine ⟨σ, hσ.1, hcard, fun S hS => ?_, fun j₀ => ?_⟩
    · obtain ⟨i, -⟩ := hS
      exact i.elim0
    · let e : Fin 0 ≃ {j : Fin 1 // j ≠ j₀} := Fintype.equivOfCardEq (by
        simp [Ne, Fintype.card_subtype_compl])
      exact ⟨e, fun i => i.elim0⟩
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  obtain ⟨x, hx, heq⟩ := weighted_labelingMap_surjective hfin hspace ℓ hℓ (fun _ => (m : ℝ)⁻¹)
    (fun _ => inv_nonneg.mpr hmpos.le) (by simp [hmpos.ne'])
    (TopComb.FairDivision.barycenter_mem (ι := Fin (m + 1)))
  obtain ⟨s, hs, hxs⟩ := T.mem_space_iff.mp (hspace ▸ hx)
  obtain ⟨σ, hσ, hsσ, -, hσcard⟩ := TopComb.FairDivision.exists_face_card_eq_of_supportedIn hfin
    hspace Finset.univ hs (fun v _ i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ, Fintype.card_fin] at hσcard
  let a : Fin m → Fin (m + 1) → ℝ := fun i j => labelingMap T hfin (ℓ i) x j
  have ha0 : ∀ i j, 0 ≤ a i j := fun i j => (labelingMap_mem hfin hspace (ℓ i) hx).1 j
  have hrow : ∀ i, ∑ j, a i j = 1 := fun i => (labelingMap_mem hfin hspace (ℓ i) hx).2
  have hcol : ∀ j, ∑ i, a i j = (m : ℝ) / ((m : ℝ) + 1) := by
    intro j
    have hj := congrFun heq j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TopComb.FairDivision.barycenter,
      Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum] at hj
    change ∑ i, a i j = _
    field_simp at hj ⊢
    linarith
  -- a positive entry is a label shown on `s ⊆ σ`
  have hshow : ∀ i j, 0 < a i j → ∃ v ∈ σ, ℓ i v = j := by
    intro i j hpos
    by_contra hnone
    push Not at hnone
    have hj : j ∉ s.image (ℓ i) := by
      intro hj
      obtain ⟨v, hv, hvj⟩ := Finset.mem_image.mp hj
      exact hnone v (hsσ hv) hvj
    have := labelingMap_zero_of_not_mem_image hfin (ℓ i) hs hxs hj
    exact hpos.ne' this
  refine ⟨σ, hσ, hσcard, fun S hS => ?_, fun j₀ => ?_⟩
  · have hlt := TopComb.FairDivision.card_lt_positive_columns a ha0 hrow hcol S hS
    refine Nat.succ_le_of_lt (hlt.trans_le (Finset.card_le_card ?_))
    intro j hj
    obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨v, hv, hvj⟩ := hshow i j (Finset.mem_filter.mp hj).2
    exact Finset.mem_image.mpr ⟨(i, v), Finset.mem_product.mpr ⟨hi, hv⟩, hvj⟩
  · obtain ⟨e, he⟩ := TopComb.FairDivision.matching_of_row_col_sums a ha0 hrow hcol j₀
    exact ⟨e, fun i => hshow i _ (he i)⟩

/-- **Corner relabeling** (§4 of arXiv:1702.07325). Let every known roommate accept some room at
every price vector, and every free room whenever a room is free. Then each roommate can choose
an accepted room `finRotate (m + 1) (ℓ i v)` at every vertex `v` of the simplex such that the
labels `ℓ i` are Sperner labelings, and on the boundary the chosen room is free. At the corner
`e_k` the chosen room is `k + 1`, the paper's `π(k) = k + 1`. -/
theorem corner_relabeling {m : ℕ} (hm : 0 < m)
    (D : Fin m → (Fin (m + 1) → ℝ) → Set (Fin (m + 1)))
    (hne : ∀ i p, p ∈ stdSimplex ℝ (Fin (m + 1)) → (D i p).Nonempty)
    (hfree : ∀ i p, p ∈ stdSimplex ℝ (Fin (m + 1)) → ∀ j, p j = 0 → j ∈ D i p) :
    ∃ ℓ : Fin m → (Fin (m + 1) → ℝ) → Fin (m + 1), ∀ i, ∀ v ∈ stdSimplex ℝ (Fin (m + 1)),
      0 < v (ℓ i v) ∧ finRotate (m + 1) (ℓ i v) ∈ D i v ∧
        ((∃ j, v j = 0) → v (finRotate (m + 1) (ℓ i v)) = 0) := by
  classical
  let π := finRotate (m + 1)
  let ℓ : Fin m → (Fin (m + 1) → ℝ) → Fin (m + 1) := fun i v =>
    if h : v ∈ stdSimplex ℝ (Fin (m + 1)) ∧ ∃ j, v j = 0 then
      Classical.choose (exists_pos_rotate_zero hm h.1 h.2)
    else if h' : v ∈ stdSimplex ℝ (Fin (m + 1)) then π.symm (Classical.choose (hne i v h'))
    else 0
  refine ⟨ℓ, fun i v hv => ?_⟩
  by_cases hb : ∃ j, v j = 0
  · have h : v ∈ stdSimplex ℝ (Fin (m + 1)) ∧ ∃ j, v j = 0 := ⟨hv, hb⟩
    have hspec := Classical.choose_spec (exists_pos_rotate_zero hm h.1 h.2)
    have hℓ : ℓ i v = Classical.choose (exists_pos_rotate_zero hm h.1 h.2) := by
      simp only [ℓ, dif_pos h]
    rw [hℓ]
    exact ⟨hspec.1, hfree i v hv _ hspec.2, fun _ => hspec.2⟩
  · have h : ¬ (v ∈ stdSimplex ℝ (Fin (m + 1)) ∧ ∃ j, v j = 0) := fun h => hb h.2
    have hspec := Classical.choose_spec (hne i v hv)
    have hℓ : ℓ i v = π.symm (Classical.choose (hne i v hv)) := by
      simp only [ℓ, dif_neg h, dif_pos hv]
    rw [hℓ]
    push Not at hb
    refine ⟨lt_of_le_of_ne (hv.1 _) (Ne.symm (hb _)), ?_, fun ⟨j, hj⟩ => absurd hj (hb j)⟩
    simpa [π] using hspec

/-- **Theorem 1 of arXiv:1702.07325, up to one-cent error margins.** Let every known roommate
accept some room at every division of the rent, and every free room whenever a room is free. For
every `ε > 0` there is a division `p` of the rent such that, whichever room `j₀` the secretive
roommate takes, the known roommates can be assigned bijectively to the other rooms, each roommate
to a room that they accept at a division of the rent within `ε` of `p`. No closedness of the
preferences is assumed. -/
theorem theorem_1_one_cent {m : ℕ} (D : Fin m → (Fin (m + 1) → ℝ) → Set (Fin (m + 1)))
    (hne : ∀ i p, p ∈ stdSimplex ℝ (Fin (m + 1)) → (D i p).Nonempty)
    (hfree : ∀ i p, p ∈ stdSimplex ℝ (Fin (m + 1)) → ∀ j, p j = 0 → j ∈ D i p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ stdSimplex ℝ (Fin (m + 1)), ∀ j₀ : Fin (m + 1), ∃ e : Fin m ≃ {j // j ≠ j₀},
      ∀ i, ∃ q ∈ stdSimplex ℝ (Fin (m + 1)), dist q p ≤ ε ∧ (e i : Fin (m + 1)) ∈ D i q := by
  classical
  by_cases hm : m = 0
  · subst m
    refine ⟨_, TopComb.FairDivision.barycenter_mem (ι := Fin 1), fun j₀ => ?_⟩
    let e : Fin 0 ≃ {j : Fin 1 // j ≠ j₀} := Fintype.equivOfCardEq (by
      simp [Ne, Fintype.card_subtype_compl])
    exact ⟨e, fun i => i.elim0⟩
  obtain ⟨ℓ, hℓ⟩ := corner_relabeling (Nat.pos_of_ne_zero hm) D hne hfree
  obtain ⟨T, hfin, hspace, hmesh⟩ := TopComb.FairDivision.exists_fine_triangulation m hε
  have hvΔ : ∀ v ∈ T.vertices, v ∈ stdSimplex ℝ (Fin (m + 1)) :=
    fun v hv => hspace ▸ T.vertices_subset_space hv
  obtain ⟨σ, hσ, -, -, hmatch⟩ := theorem_1_discrete hfin hspace ℓ
    (fun i v hv => (hℓ i v (hvΔ v hv)).1)
  obtain ⟨p, hp⟩ := T.nonempty_of_mem_faces hσ
  have hσΔ : ∀ v ∈ σ, v ∈ stdSimplex ℝ (Fin (m + 1)) :=
    fun v hv => hspace ▸ T.subset_space hσ hv
  refine ⟨p, hσΔ p hp, fun j₀ => ?_⟩
  let π := finRotate (m + 1)
  obtain ⟨e', he'⟩ := hmatch (π.symm j₀)
  let e : Fin m ≃ {j // j ≠ j₀} := e'.trans (π.subtypeEquiv fun j => by
    simp only [ne_eq]
    exact not_congr (Equiv.eq_symm_apply π))
  refine ⟨e, fun i => ?_⟩
  obtain ⟨v, hv, hvi⟩ := he' i
  refine ⟨v, hσΔ v hv, hmesh σ hσ v hv p hp, ?_⟩
  have := (hℓ i v (hσΔ v hv)).2.1
  rw [hvi] at this
  exact this

end SecretPreferences
