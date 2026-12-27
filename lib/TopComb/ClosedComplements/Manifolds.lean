module

public import TopComb.ClosedComplements.OrientedManifolds
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.Singular.DirectedUnion
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Relative

@[expose] public section

/-!
# Relative homology of a manifold modulo the complement of a closed set of small dimension

Let `M` be a Hausdorff `n`-manifold without boundary and let `A ⊆ M` be a closed set of covering
dimension at most `e`. No orientability, compactness or countability is assumed. Then

`H_q(M, M ∖ A; N) = 0` for `q + e + 1 ≤ n`

for every module `N` over every ring (`ClosedComplements.isZero_singularHomology_compl`), and more
generally `H_q(U, U ∖ A; N) = 0` for every open set `U ⊆ M`
(`ClosedComplements.isZero_singularHomology_diff`).

For an open set that corresponds to a convex set in a chart the statement follows from
Alexander–Lefschetz duality (`ClosedComplements.bijective_homologyMap_compl`), since such a set is
simply connected and hence orientable. The class of the open sets `U` with the property is closed
under `U, V, U ∩ V ↦ U ∪ V` by the Mayer–Vietoris sequence of the pairs, and under directed
unions, since singular homology has compact supports; so it contains all open sets.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Set Topology Module TauCeti AlgebraicTopology

namespace TopComb.ClosedComplements

open AlexanderDuality

/-! ### Change of the ring of scalars -/

section Scalars

variable {R : Type} [Ring R] (N : ModuleCat.{0} R) {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ)

/-- The abelian group of a module. -/
abbrev underlyingGroup : ModuleCat.{0} ℤ :=
  (ModuleCat.restrictScalars.{0} (Int.castRingHom R)).obj N

/-- The homomorphism induced on singular homology with coefficients in a module does not depend on
the ring of scalars, up to isomorphisms. -/
theorem nonempty_arrowIso_underlyingGroup :
    Nonempty (Arrow.mk ((ModuleCat.restrictScalars.{0} (Int.castRingHom R)).map
      (((singularHomologyFunctor (ModuleCat.{0} R) q).obj N).map f)) ≅
        Arrow.mk (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (underlyingGroup N)).map
          f)) := by
  have : ∀ T : Type, PreservesColimitsOfShape (Discrete T)
      (ModuleCat.restrictScalars.{0} (Int.castRingHom R)) := fun _ => ⟨inferInstance⟩
  let e := (ModuleCat.restrictScalars.{0} (Int.castRingHom R)).singularHomologyFunctorObjCompIso
    N q
  exact ⟨Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm⟩

theorem epi_singularHomologyMap_iff_underlyingGroup :
    Epi (((singularHomologyFunctor (ModuleCat.{0} R) q).obj N).map f) ↔
      Epi (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (underlyingGroup N)).map f) := by
  obtain ⟨e⟩ := nonempty_arrowIso_underlyingGroup N f q
  exact ((ModuleCat.restrictScalars.{0} (Int.castRingHom R)).epi_map_iff_epi _).symm.trans
    ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff e)

theorem mono_singularHomologyMap_iff_underlyingGroup :
    Mono (((singularHomologyFunctor (ModuleCat.{0} R) q).obj N).map f) ↔
      Mono (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (underlyingGroup N)).map f) := by
  obtain ⟨e⟩ := nonempty_arrowIso_underlyingGroup N f q
  exact ((ModuleCat.restrictScalars.{0} (Int.castRingHom R)).mono_map_iff_mono _).symm.trans
    ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff e)

end Scalars

/-! ### The dimension of the trace on an open set -/

/-- The trace of a closed set `A` of dimension at most `e` on a second countable open subset of a
locally compact Hausdorff space has dimension at most `e`. -/
theorem hasCoveringDimLE_preimage_val {M : Type*} [TopologicalSpace M] [T2Space M]
    [LocallyCompactSpace M] {A U : Set M} (hA : IsClosed A) (hU : IsOpen U)
    [SecondCountableTopology U] {e : ℕ} (hdim : HasCoveringDimLE A e) :
    HasCoveringDimLE (Subtype.val ⁻¹' A : Set U) e := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have hAU : IsClosed (Subtype.val ⁻¹' A : Set U) := hA.preimage continuous_subtype_val
  have : LocallyCompactSpace (Subtype.val ⁻¹' A : Set U) := hAU.locallyCompactSpace
  have : MetrizableSpace U := metrizableSpace_of_t3_secondCountable U
  let K := compactCovering (Subtype.val ⁻¹' A : Set U)
  refine hasCoveringDimLE_of_countable_isClosed_cover (F := K)
    (fun i => (isCompact_compactCovering _ i).isClosed) (iUnion_compactCovering _) fun i => ?_
  have : CompactSpace (K i) := isCompact_iff_compactSpace.1 (isCompact_compactCovering _ i)
  let f : K i → A := fun x => ⟨x.1.1.1, x.1.2⟩
  have hf : Continuous f := by fun_prop
  refine (hf.isClosedEmbedding fun x y h => ?_).hasCoveringDimLE hdim
  exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (Subtype.val : A → M) h)))

/-! ### The pairs `(U, U ∖ A)` -/

section Pairs

variable {M : Type} [TopologicalSpace M] (A : Set M) {U V W : Set M}

/-- The pair `(U, U ∖ A)` of subsets of a space `M`. -/
abbrev diffPair (U : Set M) : TopPair.{0} :=
  TopPair.ofInclusion (X := TopCat.of M) (sdiff_subset : U \ A ⊆ U)

/-- The inclusion of pairs `(U, U ∖ A) → (V, V ∖ A)` for `U ⊆ V`. -/
def diffPairMap (h : U ⊆ V) : diffPair A U ⟶ diffPair A V :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion h) fun x hx => ⟨h x.2, hx.2⟩

theorem diffPairMap_refl (U : Set M) : diffPairMap A (subset_refl U) = 𝟙 _ :=
  TopPair.ofInclusionMap_id

theorem diffPairMap_comp (h : U ⊆ V) (h' : V ⊆ W) :
    diffPairMap A (h.trans h') = diffPairMap A h ≫ diffPairMap A h' :=
  TopPair.ofInclusionMap_comp (X := TopCat.of M) (Y := TopCat.of M) (Z := TopCat.of M)
    (sdiff_subset : W \ A ⊆ W) (ContinuousMap.inclusion h) (ContinuousMap.inclusion h')
    (hst := (sdiff_subset : U \ A ⊆ U)) (hst' := (sdiff_subset : V \ A ⊆ V))
    (fun x hx => ⟨h x.2, hx.2⟩) (fun x hx => ⟨h' x.2, hx.2⟩)

theorem diffPairMap_fst (h : U ⊆ V) :
    TopPair.Hom.fst (diffPairMap A h) = TopCat.ofHom (ContinuousMap.inclusion h) :=
  TopPair.ofInclusionMap_fst _ _

theorem diffPairMap_snd_apply (h : U ⊆ V) (x : (U \ A : Set M)) :
    (TopPair.Hom.snd (diffPairMap A h) x).1 = x.1 :=
  TopPair.ofInclusionMap_snd_apply _ _ _

end Pairs

section Manifold

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ} {A : Set M} {e : ℕ}
  {R : Type} [Ring R] (N : ModuleCat.{0} R)

/-! ### Convex open subsets of charts -/

omit [T2Space M] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- An open subset of a manifold that corresponds to a nonempty convex set in a chart is
homeomorphic to this convex set. -/
theorem nonempty_homeomorph_imageOpens (x : M) (C : Opens E)
    (hCt : (C : Set E) ⊆ (chartAt E x).target) :
    Nonempty (((chartAt E x).symm.imageOpens C : Opens M) ≃ₜ C) := by
  let φ := (chartAt E x).symm
  have hφ : IsOpenEmbedding ((φ : E → M) ∘ (Subtype.val : C → E)) :=
    φ.isOpenEmbedding_comp C.isOpen.isOpenEmbedding_subtypeVal (by rwa [Subtype.range_coe])
  refine ⟨(hφ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ?_)).symm⟩
  rw [range_comp, Subtype.range_coe, OpenPartialHomeomorph.coe_imageOpens]
  exact (φ.symm.symm_image_eq_source_inter_preimage hCt).trans rfl

/-- The vanishing of the relative homology for open sets that are convex in a chart. -/
theorem isZero_singularHomology_diff_of_convex (hn : finrank ℝ E = n) (hA : IsClosed A)
    (hdim : HasCoveringDimLE A e) (x : M) (C : Opens E) (hC : Convex ℝ (C : Set E))
    (hCt : (C : Set E) ⊆ (chartAt E x).target) {q : ℕ} (hq : q + e + 1 ≤ n) :
    IsZero ((diffPair A ((chartAt E x).symm.imageOpens C : Set M)).singularHomology N q) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let W : Opens M := (chartAt E x).symm.imageOpens C
  obtain ⟨φ⟩ := nonempty_homeomorph_imageOpens x C hCt
  rcases isEmpty_or_nonempty W with hW | ⟨⟨w⟩⟩
  · exact TopPair.isZero_singularHomology_of_surjective_map _ N (fun y => (hW.false y).elim) q
  have : ContractibleSpace C := hC.contractibleSpace ⟨(φ w).1, (φ w).2⟩
  have : ContractibleSpace W := φ.symm.contractibleSpace_iff.1 this
  have : SecondCountableTopology W := φ.isEmbedding.secondCountableTopology
  have hAW : IsClosed (Subtype.val ⁻¹' A : Set W) := hA.preimage continuous_subtype_val
  have hdimW : HasCoveringDimLE (Subtype.val ⁻¹' A : Set W) e :=
    hasCoveringDimLE_preimage_val hA W.isOpen hdim
  obtain ⟨o⟩ : Nonempty (HomologicalOrientation W E n) := by
    rcases n with - | n
    · omega
    obtain ⟨z⟩ := exists_localOrientation_of_chart (E := E) w hn
    exact ⟨.ofSimplyConnectedSpace (E := E) w z⟩
  refine IsZero.of_iso ?_ (TopPair.singularHomologyMapIso N
    (TopPair.ofSubsetPreimageValIso (X := TopCat.of M) (sdiff_subset : (W : Set M) \ A ⊆ W)) q).symm
  have hs : (Subtype.val ⁻¹' ((W : Set M) \ A) : Set W) = (Subtype.val ⁻¹' A : Set W)ᶜ := by
    ext y
    exact ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩
  change IsZero ((TopPair.ofSubset (X := TopCat.of W)
    (Subtype.val ⁻¹' ((W : Set M) \ A) : Set W)).singularHomology N q)
  rw [hs]
  have he : ∀ r, r + e + 1 ≤ n → Epi (((singularHomologyFunctor (ModuleCat.{0} R) r).obj N).map
      (complVal hAW)) := fun r hr =>
    (epi_singularHomologyMap_iff_underlyingGroup N _ r).2 ((ModuleCat.epi_iff_surjective _).2
      (surjective_homologyMap_compl o hn (underlyingGroup N) hAW hdimW hr))
  have hm : ∀ r, r + e + 2 ≤ n → Mono (((singularHomologyFunctor (ModuleCat.{0} R) r).obj N).map
      (complVal hAW)) := fun r hr =>
    (mono_singularHomologyMap_iff_underlyingGroup N _ r).2 ((ModuleCat.mono_iff_injective _).2
      (bijective_homologyMap_compl o hn (underlyingGroup N) hAW hdimW hr).1)
  rcases q with - | r
  · exact TopPair.isZero_singularHomology_zero_of_epi _ N (he 0 hq)
  · exact TopPair.isZero_singularHomology_of_epi_of_mono _ N rfl (he (r + 1) hq)
      (hm r (by omega))

/-! ### Unions of open sets -/

omit [T2Space M] in
/-- Unions of two open sets. -/
theorem isZero_singularHomology_diff_sup (hA : IsClosed A) (U V : Opens M) {q : ℕ}
    (hU : IsZero ((diffPair A (U : Set M)).singularHomology N q))
    (hV : IsZero ((diffPair A (V : Set M)).singularHomology N q))
    (hUV : ∀ m, m + 1 = q →
      IsZero ((diffPair A ((U ⊓ V : Opens M) : Set M)).singularHomology N m)) :
    IsZero ((diffPair A ((U ⊔ V : Opens M) : Set M)).singularHomology N q) := by
  have ho : ∀ W : Opens M, ∀ S : Set M, IsOpen ((↑) ⁻¹' ((W : Set M) \ A) : Set S) := fun W S =>
    (W.isOpen.sdiff hA).preimage continuous_subtype_val
  refine (TopPair.isZero_singularHomology_ofInclusion_congr N (X := TopCat.of M) _ _
    (Opens.coe_sup U V).symm (union_sdiff_distrib (s := (U : Set M)) (t := V) (u := A)).symm q).1
    (TopCat.isZero_singularHomology_ofInclusion_union N (X := TopCat.of M) sdiff_subset sdiff_subset
      (U.isOpen.preimage continuous_subtype_val) (V.isOpen.preimage continuous_subtype_val)
      (ho U _) (ho V _) hU hV fun m hm => ?_)
  refine (TopPair.isZero_singularHomology_ofInclusion_congr N (X := TopCat.of M) _ _
    (Opens.coe_inf U V) ?_ m).1 (hUV m hm)
  ext y
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩⟩

omit [T2Space M] in
/-- Directed unions of open sets. -/
theorem isZero_singularHomology_diff_iSup (A : Set M) {ι : Type} [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] {U : ι → Opens M} (hmono : Monotone U) {q : ℕ}
    (hU : ∀ i, IsZero ((diffPair A (U i : Set M)).singularHomology N q)) :
    IsZero ((diffPair A ((iSup U : Opens M) : Set M)).singularHomology N q) := by
  let D : ι ⥤ TopPair.{0} :=
    { obj i := diffPair A (U i)
      map f := diffPairMap A (hmono f.le)
      map_id i := diffPairMap_refl A _
      map_comp f g := diffPairMap_comp A _ _ }
  let c : Cocone D :=
    { pt := diffPair A ((iSup U : Opens M) : Set M)
      ι :=
        { app i := diffPairMap A (le_iSup U i)
          naturality i j f := (diffPairMap_comp A _ _).symm } }
  have hcov : ∀ S : Set M, S ⊆ (iSup U : Opens M) → ∀ K : Set S, IsCompact K →
      ∃ i, ∀ y ∈ K, y.1 ∈ U i := fun S hS K hK =>
    hK.elim_directed_cover (fun i => (Subtype.val ⁻¹' (U i : Set M) : Set S))
      (fun i => (U i).isOpen.preimage continuous_subtype_val)
      (fun y _ => mem_iUnion.2 (Opens.mem_iSup.1 (hS y.2)))
      (Monotone.directed_le fun _ _ h => preimage_mono (hmono h))
  have hc := TopPair.isColimitMapCoconeSingularHomology N q c
    (fun i => by
      have h := diffPairMap_fst A (le_iSup U i)
      exact h ▸ IsEmbedding.inclusion (le_iSup U i))
    (fun K hK => by
      obtain ⟨i, hi⟩ := hcov _ subset_rfl K hK
      exact ⟨i, fun y hy => ⟨⟨y.1, hi y hy⟩,
        ConcreteCategory.congr_hom (diffPairMap_fst A (le_iSup U i)) _⟩⟩)
    (fun K hK => by
      obtain ⟨i, hi⟩ := hcov _ sdiff_subset K hK
      exact ⟨i, fun y hy => ⟨⟨y.1, hi y hy, y.2.2⟩,
        Subtype.ext (diffPairMap_snd_apply A (le_iSup U i) _)⟩⟩)
  refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 (hc.hom_ext fun i => ?_))
    (eqToIso (TopPair.singularHomologyFunctor_obj _ N q)).symm
  exact (IsZero.of_iso (hU i) (eqToIso (TopPair.singularHomologyFunctor_obj _ N q))).eq_of_src _ _

/-! ### The vanishing theorem -/

/-- **Relative homology modulo the complement of a closed set of small dimension**, for the open
subsets `U` of a Hausdorff `n`-manifold `M` and a closed set `A ⊆ M` of covering dimension at most
`e`: `H_q(U, U ∖ A; N) = 0` for `q + e + 1 ≤ n`. -/
theorem isZero_singularHomology_diff (hn : finrank ℝ E = n) (hA : IsClosed A)
    (hdim : HasCoveringDimLE A e) (U : Opens M) {q : ℕ} (hq : q + e + 1 ≤ n) :
    IsZero ((diffPair A (U : Set M)).singularHomology N q) := by
  let P (U : Opens M) : Prop :=
    ∀ q, q + e + 1 ≤ n → IsZero ((diffPair A (U : Set M)).singularHomology N q)
  refine mayerVietoris_induction_chartAt_of_monotone_iSup (E := E) P ?_
    (fun x C hC hCt q hq => isZero_singularHomology_diff_of_convex N hn hA hdim x C hC hCt hq)
    (fun U V hU hV hUV q hq => isZero_singularHomology_diff_sup N hA U V (hU q hq) (hV q hq)
      fun m hm => hUV m (by omega))
    (fun hmono hU q hq => isZero_singularHomology_diff_iSup N A hmono fun i => hU i q hq) U q hq
  exact fun q _ => TopPair.isZero_singularHomology_of_surjective_map
    (diffPair A ((⊥ : Opens M) : Set M)) N (fun y => (show False from y.2).elim) q

/-- **Relative homology modulo the complement of a closed set of small dimension**: let `M` be a
Hausdorff `n`-manifold without boundary and `A ⊆ M` a closed set of covering dimension at most `e`.
Then `H_q(M, M ∖ A; N) = 0` for `q + e + 1 ≤ n`, for every module `N` over every ring. No
orientability, compactness or countability of `M` is needed. -/
theorem isZero_singularHomology_compl (hn : finrank ℝ E = n) (hA : IsClosed A)
    (hdim : HasCoveringDimLE A e) {q : ℕ} (hq : q + e + 1 ≤ n) :
    IsZero ((TopPair.ofSubset (X := TopCat.of M) Aᶜ).singularHomology N q) :=
  (isZero_singularHomology_diff N hn hA hdim ⊤ hq).of_iso (TopPair.singularHomologyMapIso N
    (TopPair.ofInclusionIsoOfSubset (X := TopCat.of M) (s := ((⊤ : Opens M) : Set M) \ A)
      (t := ((⊤ : Opens M) : Set M)) (s₀ := Aᶜ) sdiff_subset (fun _ => trivial)
      fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩) q).symm

end Manifold

end TopComb.ClosedComplements
