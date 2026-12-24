module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.CategoryTheory.Abelian.Projective.Resolution
public import TopComb.ClassifyingSpaces.PeriodicCells.ContractibleChains
public import TopComb.GCW.ObstructionLie.Discrete
public import TopComb.TransformationGroups.RepresentationObstruction.TangentRepresentations

/-!
# The representations at two fixed points of an action of a finite group

Let `E` be a contractible free `G`-complex of a discrete group `G`. Its cellular chain complex is a
free resolution of the trivial representation, so that its equivariant cohomology is the cohomology
of the group `G`.

* `TopComb.RelGCWComplex.exists_projectiveResolution`: the resolution.
* `TopComb.RelGCWComplex.nonempty_cellularCohomology_iso`: the comparison `H^n(G; A) ≅ 𝔥ⁿ_G(E; A)`.
* `TopComb.nonempty_homotopyCohomology_iso`: for a finite group the groups `H^i(B_G; π_i(M))` are
  the groups `H^i(G; π_i(M))`.
* `TopComb.pointPullback_tangentRep_skeleton_eq_zero_of_finite`: if a finite group `G` acts smoothly
  on the simply connected manifold `M` with fixed points `x` and `y`, and `H^i(G; π_i(M)) = 0` for
  `2 ≤ i ≤ m`, then `Θ_x - Θ_y` is in the kernel of `KO_G(pt) → KO_G(X^(m))` for every free
  `G`-complex `X` with finitely many cells in the dimensions `≤ m`. The complex version is
  `TopComb.pointPullback_tangentDifference_skeleton_eq_zero_of_finite`.

See G. E. Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.10.2 and its proof
(p. 355).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology Manifold
open Algebra (GrothendieckAddGroup)
open scoped ContDiff

namespace TopComb.RelGCWComplex

variable {G E : Type} [Group G] [TopologicalSpace G] [TopologicalSpace E] [MulAction G E]

/-- A nonempty `G`-complex has a cell of dimension zero. -/
theorem nonempty_cell_zero [Nonempty E] (K : GCWComplex G (univ : Set E)) :
    Nonempty (K.cell 0) := by
  by_contra h
  have h0 : ∀ n, K.skeletonLT n = ∅ := fun n ↦ by
    induction n with
    | zero => exact K.skeletonLT_zero
    | succ n ih =>
      refine eq_empty_of_forall_notMem fun z hz ↦ ?_
      obtain ⟨j, -⟩ := (K.cells n).exists_mem_openCell hz
        (ih.symm.subst (motive := (z ∉ ·)) (notMem_empty z))
      rcases n with _ | n
      · exact h ⟨j⟩
      · have hm := (K.cells (n + 1)).charMap_mem_base j ⟨fun _ ↦ 1, by simp⟩ (by simp)
        exact notMem_empty _ (ih.subset hm)
  obtain ⟨n, hn⟩ := mem_iUnion.1
    (K.iUnion_skeletonLT.symm.subset (mem_univ (Classical.arbitrary E)))
  exact notMem_empty _ ((h0 n).subset hn)

variable [DiscreteTopology G] [T2Space E] [ContinuousSMul G E]

/-- **The cellular chains of a contractible free `G`-complex** of a discrete group are the complex
of a projective resolution of the trivial representation `R`. -/
theorem exists_projectiveResolution (K : GCWComplex G (univ : Set E)) (R : Type) [CommRing R]
    [ContractibleSpace E] (hfree : ∀ n j, K.isotropy n j = ⊥) :
    ∃ P : ProjectiveResolution (Rep.trivial R G R), P.complex = K.cellularChains R := by
  have : ContractibleSpace (univ : Set E) := (Homeomorph.Set.univ E).contractibleSpace
  obtain ⟨⟨ε, h₁, h₂⟩, h₃⟩ := K.exists_augmentation_exact R
  let e : (K.cellularChains R).X 0 ⟶ Rep.trivial R G R := Rep.ofHom {
    toLinearMap := ε
    isIntertwining' := fun g ↦ (K.cellularBasis R 0).ext fun j ↦ by
      refine (congrArg ε (K.cellularChains_basis R 0 g j)).trans ?_
      exact (h₁ _).trans (h₁ j).symm }
  have he : (K.cellularChains R).d 1 0 ≫ e = 0 :=
    Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
      (LinearMap.ext fun x ↦ h₂.apply_apply_eq_zero x))
  have hepi : Epi e := (Rep.epi_iff_surjective e).2 fun n ↦ by
    obtain ⟨j⟩ := K.nonempty_cell_zero
    refine ⟨n • K.cellularBasis R 0 ⟨j, (1 : G)⟩, ?_⟩
    refine (map_smul ε _ _).trans ?_
    rw [h₁]
    exact mul_one n
  have key {A B C : Rep R G} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0)
      (h : Function.Exact f.hom.toLinearMap g.hom.toLinearMap) : (ShortComplex.mk f g w).Exact :=
    (ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep R G) (ModuleCat R))).1
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 h)
  refine ⟨(K.cellularChains R).toProjectiveResolution e he (fun n ↦ Projective.of_iso
    (K.cellularChainsIsoFree R n (hfree n)) inferInstance) (key _ _ _ h₂) fun n ↦ ?_, rfl⟩
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  exact key _ _ _ (h₃ n)

/-- **The equivariant cohomology of a contractible free `G`-complex** of a discrete group is the
cohomology of the group. -/
theorem nonempty_cellularCohomology_iso (K : GCWComplex G (univ : Set E)) (R : Type) [CommRing R]
    [ContractibleSpace E] (hfree : ∀ n j, K.isotropy n j = ⊥) (A : Rep.{0} R G) (n : ℕ) :
    Nonempty (groupCohomology A n ≅ K.cellularCohomology R A n) := by
  obtain ⟨P, hP⟩ := K.exists_projectiveResolution R hfree
  have key : ∀ L : ChainComplex (Rep R G) ℕ, P.complex = L →
      Nonempty (groupCohomology A n ≅ (L.linearYonedaObj R A).homology n) := by
    rintro _ rfl
    exact ⟨groupCohomologyIso A n P⟩
  exact key _ hP

end TopComb.RelGCWComplex

namespace TopComb

open EquivariantVectorBundle

/-- The coefficients `π_{i+2}(M)` over the group of components, considered as a representation of
`G`, are the representation of `G` on `π_{i+2}(M, x)` by translations, for a fixed point `x`. -/
def inflateHomotopyCoefficientsIso {G : Type} [Group G] [TopologicalSpace G] {M : Type}
    [TopologicalSpace M] [PathConnectedSpace M] [MulAction G M] [ContinuousSMul G M]
    (N : Subgroup G) [N.Normal] [PathConnectedSpace N] {i : ℕ}
    (hM : TopologicalSpace.IsNSimple (i + 2) M) {x : M} (hx : ∀ g : G, g • x = x) :
    inflateComponentRep (homotopyCoefficients N hM x) ≅ homotopyRep hx i :=
  Rep.mkIso (.mk (.refl ℤ (Additive (HomotopyGroup (Fin (i + 2)) M x))) fun g ↦
    LinearMap.ext fun a ↦ homotopyCoefficients_ρ_fixed N hM hx g (Additive.toMul a))

section Finite

variable {G E : Type} [Group G] [TopologicalSpace G] [Finite G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [TopologicalSpace E] [MulAction G E]
  [ContinuousSMul G E] (K : GCWComplex G (univ : Set E)) [ContractibleSpace E]
  (hfree : ∀ (g : G) (z : E), g • z = z → g = 1) {M : Type} [TopologicalSpace M]
  [SimplyConnectedSpace M] [MulAction G M] [ContinuousSMul G M] {x : M}
  (hx : ∀ g : G, g • x = x)

include hfree

/-- **The groups `H^{i+2}(B_G; π_{i+2}(M))` for a finite group** are the cohomology groups of `G`
with coefficients in the `G`-module `π_{i+2}(M, x)`, for a fixed point `x`. -/
theorem nonempty_homotopyCohomology_iso (i : ℕ) :
    Nonempty (groupCohomology (homotopyRep hx i) (i + 2) ≅ K.homotopyCohomology hG x i) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : DiscreteTopology G := inferInstance
  have := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hG
  have := OrbitProjection.pathConnected_component G
  have hE := K.t2Space
  have : T2Space E := (Homeomorph.Set.univ E).t2Space
  let N := Subgroup.connectedComponentOfOne G
  let A := homotopyCoefficients N (isNSimple_of_simplyConnected (Y := M) (i + 2)) x
  obtain ⟨e⟩ := K.nonempty_cellularCohomology_iso ℤ (K.isotropy_eq_bot_of_free fun z _ _ ↦
    (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ hfree g z hg) (inflateComponentRep A) (i + 2)
  exact ⟨(groupCohomology.functor ℤ G (i + 2)).mapIso
    (inflateHomotopyCoefficientsIso N _ hx).symm ≪≫ e ≪≫ (K.discreteCohomologyIso ℤ A _).symm⟩

end Finite

section Tangent

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G] [Finite G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [SimplyConnectedSpace M]
  [MulAction G M] [ContinuousSMul G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
  (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) {m : ℕ}
  (hM : ∀ i, i + 2 ≤ m → Subsingleton (groupCohomology (homotopyRep hx i) (i + 2)))
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (L : GCWComplex G (univ : Set X)) (hL : ∀ (g : G) (z : X), g • z = z → g = 1)
  (hfin : ∀ n ≤ m, Finite (L.cell n))

include hM hL hfin

/-- **The representations at two fixed points of a finite group.** Let the finite group `G` act
smoothly on the simply connected manifold `M` with fixed points `x` and `y`, and let
`H^i(G; π_i(M)) = 0` for `2 ≤ i ≤ m`. Then `Θ_x - Θ_y` is in the kernel of
`KO_G(pt) → KO_G(X^(m))` for the skeleton `X^(m)` of every free `G`-complex `X` with finitely many
cells in the dimensions `≤ m`. See G. E. Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.10.2 (p. 355). -/
theorem pointPullback_tangentRep_skeleton_eq_zero_of_finite :
    pointPullback ℝ G (L.skeletonAction m) (GrothendieckAddGroup.of (tangentRep J IM hx).cls -
      GrothendieckAddGroup.of (tangentRep J IM hy).cls) = 0 := by
  have : CompactSpace G := Finite.compactSpace
  have hG := isFiniteDimRealLieGroup_of_lieGroup J G
  obtain ⟨E, _, _, _, K, _, hK, -⟩ := exists_contractible_free_complex_lie G hG
  refine pointPullback_tangentRep_skeleton_eq_zero_of_cohomology J IM hx hy K hK (fun i hi ↦ ?_)
    L hL hfin
  obtain ⟨e⟩ := nonempty_homotopyCohomology_iso hG K hK hx i
  exact e.toLinearEquiv.toEquiv.subsingleton_congr.1 (hM i hi)

/-- The analogue of `TopComb.pointPullback_tangentRep_skeleton_eq_zero_of_finite` for the
difference of the complexifications of `Θ_x` and `Θ_y` and complex `G`-vector bundles. -/
theorem pointPullback_tangentDifference_skeleton_eq_zero_of_finite :
    pointPullback ℂ G (L.skeletonAction m) (tangentDifference J IM hx hy) = 0 := by
  have : CompactSpace G := Finite.compactSpace
  have hG := isFiniteDimRealLieGroup_of_lieGroup J G
  obtain ⟨E, _, _, _, K, _, hK, -⟩ := exists_contractible_free_complex_lie G hG
  refine pointPullback_tangentDifference_skeleton_eq_zero_of_cohomology J IM hx hy K hK
    (fun i hi ↦ ?_) L hL hfin
  obtain ⟨e⟩ := nonempty_homotopyCohomology_iso hG K hK hx i
  exact e.toLinearEquiv.toEquiv.subsingleton_congr.1 (hM i hi)

end Tangent

end TopComb
