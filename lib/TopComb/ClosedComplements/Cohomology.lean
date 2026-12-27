module

public import TopComb.ClosedComplements.Manifolds
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TopComb.Volovikov.FieldAcyclic

@[expose] public section

/-!
# The cohomology of the complement of a closed set of small dimension in a manifold

Let `M` be a Hausdorff `n`-manifold without boundary and `A ⊆ M` a closed set of covering dimension
at most `e`. Orientability, compactness and countability are not assumed.

* The inclusion `M ∖ A → M` induces isomorphisms on singular homology in the degrees `q` with
  `q + e + 2 ≤ n` and epimorphisms for `q + e + 1 ≤ n`
  (`ClosedComplements.isIso_singularHomologyMap_compl`, `epi_singularHomologyMap_compl`).
* It induces isomorphisms on singular cohomology with coefficients in any module for
  `q + e + 2 ≤ n` and monomorphisms for `q + e + 1 ≤ n`
  (`ClosedComplements.bijective_singularCohomologyMap_compl`,
  `injective_singularCohomologyMap_compl`).
* If `M` is path connected and `e + 2 ≤ n`, then `M ∖ A` is path connected
  (`ClosedComplements.pathConnectedSpace_compl`).
* If `e + 1 ≤ n`, then `M ∖ A` is dense in `M` (`ClosedComplements.dense_compl`).

In terms of `coveringDim A` the first ranges are `coveringDim A + (q + 1) < n` and
`coveringDim A + q < n`; the empty set has dimension `⊥`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology Module TauCeti AlgebraicTopology

namespace TopComb.ClosedComplements

open Volovikov

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ} {A : Set M} {e : ℕ}

/-- The inclusion of the complement of a subset. -/
abbrev complIncl (A : Set M) : TopCat.of (Aᶜ : Set M) ⟶ TopCat.of M :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-! ### Homology -/

section Homology

variable {R : Type} [Ring R] (N : ModuleCat.{0} R)

/-- For a closed set `A` of covering dimension at most `e` in an `n`-manifold `M` the inclusion
induces epimorphisms `H_q(M ∖ A; N) → H_q(M; N)` for `q + e + 1 ≤ n`. -/
theorem epi_singularHomologyMap_compl (hn : finrank ℝ E = n) (hA : IsClosed A)
    (hdim : HasCoveringDimLE A e) {q : ℕ} (hq : q + e + 1 ≤ n) :
    Epi (((singularHomologyFunctor (ModuleCat.{0} R) q).obj N).map (complIncl A)) := by
  have h := (TopPair.ofSubset (X := TopCat.of M) Aᶜ).epi_homologyMap_map_of_isZero N
    (isZero_singularHomology_compl N hn hA hdim hq)
  exact h

/-- For a closed set `A` of covering dimension at most `e` in an `n`-manifold `M` the inclusion
induces isomorphisms `H_q(M ∖ A; N) ≅ H_q(M; N)` for `q + e + 2 ≤ n`. -/
theorem isIso_singularHomologyMap_compl (hn : finrank ℝ E = n) (hA : IsClosed A)
    (hdim : HasCoveringDimLE A e) {q : ℕ} (hq : q + e + 2 ≤ n) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} R) q).obj N).map (complIncl A)) := by
  have h := (TopPair.ofSubset (X := TopCat.of M) Aᶜ).isIso_homologyMap_map_of_isZero N (n := q)
    (isZero_singularHomology_compl N hn hA hdim (by omega))
    (isZero_singularHomology_compl N hn hA hdim (by omega))
  exact h

end Homology

/-! ### Cohomology -/

section Cohomology

variable (R : Type) [Ring R] (k : Type) [Ring k] [Linear k (ModuleCat.{0} R)] (N : ModuleCat.{0} R)

/-- **Relative cohomology**: `H^q(M, M ∖ A; N) = 0` for `q + e + 1 ≤ n`, for a closed set `A` of
covering dimension at most `e` in an `n`-manifold `M` and every coefficient module `N`. -/
theorem isZero_singularCohomology_compl (hn : finrank ℝ E = n) (hA : IsClosed A)
    (hdim : HasCoveringDimLE A e) {q : ℕ} (hq : q + e + 1 ≤ n) :
    IsZero ((TopPair.ofSubset (X := TopCat.of M) Aᶜ).singularCohomology
      (ModuleCat.of R R) k N q) :=
  TopPair.isZero_singularCohomology_of_isZero_singularHomology _ (ModuleCat.of R R) N q
    fun _ hj => isZero_singularHomology_compl _ hn hA hdim (by omega)

theorem mono_singularCohomologyMap_compl (hn : finrank ℝ E = n) (hA : IsClosed A)
    (hdim : HasCoveringDimLE A e) {q : ℕ} (hq : q + e + 1 ≤ n) :
    Mono (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := N)
      (complIncl A) q) :=
  ((TopPair.ofSubset (X := TopCat.of M) Aᶜ).singularCohomology_exact_space _ k N q).mono_g
    ((isZero_singularCohomology_compl R k N hn hA hdim hq).eq_of_src _ _)

theorem epi_singularCohomologyMap_compl (hn : finrank ℝ E = n) (hA : IsClosed A)
    (hdim : HasCoveringDimLE A e) {q : ℕ} (hq : q + e + 2 ≤ n) :
    Epi (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := N)
      (complIncl A) q) :=
  ((TopPair.ofSubset (X := TopCat.of M) Aᶜ).singularCohomology_exact_subspace _ k N q
    (q + 1)).epi_f ((isZero_singularCohomology_compl R k N hn hA hdim (by omega)).eq_of_tgt _ _)

/-- The restriction `H^q(M; N) → H^q(M ∖ A; N)` is injective for `q + e + 1 ≤ n`, for a closed set
`A` of covering dimension at most `e` in an `n`-manifold `M` and every coefficient module `N`. -/
theorem injective_singularCohomologyMap_compl (hn : finrank ℝ E = n) (hA : IsClosed A)
    (hdim : HasCoveringDimLE A e) {q : ℕ} (hq : q + e + 1 ≤ n) :
    Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := N)
      (complIncl A) q) :=
  (ModuleCat.mono_iff_injective _).1 (mono_singularCohomologyMap_compl R k N hn hA hdim hq)

/-- **The cohomology of the complement of a closed set of small dimension.** Let `M` be a Hausdorff
`n`-manifold without boundary and `A ⊆ M` a closed set of covering dimension at most `e`. Then the
restriction `H^q(M; N) → H^q(M ∖ A; N)` is bijective for `q + e + 2 ≤ n`, for every coefficient
module `N`. -/
theorem bijective_singularCohomologyMap_compl (hn : finrank ℝ E = n) (hA : IsClosed A)
    (hdim : HasCoveringDimLE A e) {q : ℕ} (hq : q + e + 2 ≤ n) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := N)
      (complIncl A) q) :=
  ⟨injective_singularCohomologyMap_compl R k N hn hA hdim (by omega),
    (ModuleCat.epi_iff_surjective _).1 (epi_singularCohomologyMap_compl R k N hn hA hdim hq)⟩

end Cohomology

/-! ### Connectedness and density -/

/-- **The complement of a closed set of codimension at least two is path connected**: let `M` be a
path connected Hausdorff `n`-manifold without boundary and `A ⊆ M` a closed set of covering
dimension at most `e` with `e + 2 ≤ n`. Then `M ∖ A` is path connected; in particular it is not
empty. -/
theorem pathConnectedSpace_compl [PathConnectedSpace M] (hn : finrank ℝ E = n) (hA : IsClosed A)
    (hdim : HasCoveringDimLE A e) (he : e + 2 ≤ n) : PathConnectedSpace (Aᶜ : Set M) := by
  refine (pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one ℚ
    (TopCat.of (Aᶜ : Set M))).2 ?_
  rw [← (LinearEquiv.ofBijective _ (bijective_singularCohomologyMap_compl ℚ ℚ (ModuleCat.of ℚ ℚ)
    hn hA hdim (q := 0) (by omega))).finrank_eq]
  exact (pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one ℚ (TopCat.of M)).1 ‹_›

/-- **A closed set of dimension less than `n` is nowhere dense**: the complement of a closed set
`A` of covering dimension at most `e` with `e + 1 ≤ n` is dense in the `n`-manifold `M`. -/
theorem dense_compl (hn : finrank ℝ E = n) (hA : IsClosed A) (hdim : HasCoveringDimLE A e)
    (he : e + 1 ≤ n) : Dense Aᶜ := by
  refine dense_iff_inter_open.2 fun U hU hne => by_contra fun hUA => ?_
  have hUA : ((⟨U, hU⟩ : Opens M) : Set M) \ A = ∅ := not_nonempty_iff_eq_empty.1 hUA
  have : IsEmpty (((⟨U, hU⟩ : Opens M) : Set M) \ A : Set M) := isEmpty_coe_sort.2 hUA
  let W : Opens M := ⟨U, hU⟩
  have hepi := (diffPair A (W : Set M)).epi_homologyMap_map_of_isZero (ModuleCat.of ℚ ℚ)
    (isZero_singularHomology_diff (ModuleCat.of ℚ ℚ) hn hA hdim W (q := 0) (by omega))
  have h0 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of (W : Set M))) :=
    @IsZero.of_epi _ _ _ _ _ _ hepi (isZero_singularHomologyFunctor_zero_of_isEmpty _
      (TopCat.of ((W : Set M) \ A : Set M)))
  obtain ⟨x, hx⟩ := hne
  have h1 := singularHomology₀Section_singularHomology₀ε (ModuleCat.of ℚ ℚ)
    (X := TopCat.of (W : Set M)) ⟨x, hx⟩
  rw [h0.eq_of_tgt (singularHomology₀Section (ModuleCat.of ℚ ℚ) _) 0, zero_comp] at h1
  exact one_ne_zero (ConcreteCategory.congr_hom h1 (1 : ℚ)).symm

/-! ### Statements in terms of the covering dimension -/

omit [T2Space M] in
/-- A bound `dim A + q < n` for the covering dimension: either `A` is empty or `dim A ≤ e` for some
`e` with `q + e + 1 ≤ n`. -/
theorem eq_empty_or_exists_hasCoveringDimLE {q : ℕ} (h : coveringDim A + q < n) :
    A = ∅ ∨ ∃ e, HasCoveringDimLE A e ∧ q + e + 1 ≤ n := by
  rcases eq_empty_or_nonempty A with hA | hA
  · exact .inl hA
  refine .inr ?_
  have hb : coveringDim A ≠ ⊥ := fun h' =>
    (coveringDim_eq_bot_iff.1 h').false (⟨_, hA.some_mem⟩ : A)
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 hb
  rw [← hd] at h
  have h' : d + q < n := by exact_mod_cast h
  obtain ⟨e, rfl⟩ := ENat.ne_top_iff_exists.1 (fun ht : d = ⊤ => by simp [ht] at h')
  have h'' : e + q < n := by exact_mod_cast h'
  exact ⟨e, coveringDim_le_iff.1 hd.symm.le, by omega⟩

/-- `H_q(M, M ∖ A; N) = 0` for `dim A + q < n`, for a closed set `A` in an `n`-manifold `M`. -/
theorem isZero_singularHomology_compl_of_coveringDim_lt {R : Type} [Ring R] (N : ModuleCat.{0} R)
    (hn : finrank ℝ E = n) (hA : IsClosed A) {q : ℕ} (hq : coveringDim A + q < n) :
    IsZero ((TopPair.ofSubset (X := TopCat.of M) Aᶜ).singularHomology N q) := by
  rcases eq_empty_or_exists_hasCoveringDimLE hq with rfl | ⟨e, he, hq⟩
  · exact TopPair.isZero_singularHomology_of_surjective_map
      (TopPair.ofSubset (X := TopCat.of M) ∅ᶜ) N
      (fun y : M => ⟨(⟨y, notMem_empty y⟩ : (∅ᶜ : Set M)), rfl⟩) q
  · exact isZero_singularHomology_compl N hn hA he hq

/-- The restriction `H^q(M; N) → H^q(M ∖ A; N)` is bijective for `dim A + (q + 1) < n`, for a closed
set `A` in an `n`-manifold `M` and every coefficient module `N`. -/
theorem bijective_singularCohomologyMap_compl_of_coveringDim_lt (R : Type) [Ring R] (k : Type)
    [Ring k] [Linear k (ModuleCat.{0} R)] (N : ModuleCat.{0} R) (hn : finrank ℝ E = n)
    (hA : IsClosed A) {q : ℕ} (hq : coveringDim A + (q + 1 : ℕ) < n) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := N)
      (complIncl A) q) := by
  rcases eq_empty_or_exists_hasCoveringDimLE hq with rfl | ⟨e, he, hq⟩
  · let φ : (∅ᶜ : Set M) ≃ₜ M := (Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ M)
    have : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := N)
      (TopCat.ofHom (φ : C((∅ᶜ : Set M), M))) q) :=
      φ.toHomotopyEquiv.isIso_singularCohomologyMap (ModuleCat.of R R) k N q
    exact ConcreteCategory.bijective_of_isIso (TopCat.singularCohomologyMap
      (R := ModuleCat.of R R) (k := k) (M := N) (TopCat.ofHom (φ : C((∅ᶜ : Set M), M))) q)
  · exact bijective_singularCohomologyMap_compl R k N hn hA he (by omega)

/-- The complement of a closed set `A` with `dim A + 1 < n` in a path connected `n`-manifold is path
connected. -/
theorem pathConnectedSpace_compl_of_coveringDim_lt [PathConnectedSpace M] (hn : finrank ℝ E = n)
    (hA : IsClosed A) (h : coveringDim A + (1 : ℕ) < n) : PathConnectedSpace (Aᶜ : Set M) := by
  rcases eq_empty_or_exists_hasCoveringDimLE h with rfl | ⟨e, he, hq⟩
  · exact ((Homeomorph.setCongr compl_empty).trans
      (Homeomorph.Set.univ M)).symm.surjective.pathConnectedSpace (Homeomorph.continuous _)
  · exact pathConnectedSpace_compl hn hA he (by omega)

end TopComb.ClosedComplements
