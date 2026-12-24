module

public import TopComb.TransformationGroups.KnotManifoldComplement
public import TopComb.TransformationGroups.KnotManifoldSpheres

/-!
# Knot manifolds over the ball are cohomology spheres

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.11.2 (p. 288). Let `Σ ⊂ S^{k+2}` be a closed connected oriented `k`-manifold, possibly
wild but not wild at every point, and let `M` be the amenable `O(n)`-space over `D^{k+3}` with
fixed set `Σ`.

* `TopComb.BoundaryCollar.exists_compl_cell`: `M` contains an open `(2n + k)`-cell `U` such that
  `(M - U, y)` is acyclic for a point `y ∉ U`, for `Σ` in the boundary of a compact contractible
  manifold whose interior is an open cell.
* `TopComb.isModCohomologySphere_knotSpace`: if `Σ` is a mod 2 cohomology sphere, `M` is a mod 2
  cohomology `(2n + k)`-sphere.
* `TopComb.isIntCohomologySphere_knotSpace`: if `n` is even and `Σ` is an integral cohomology
  sphere, `M` is an integral cohomology `(2n + k)`-sphere.
-/

@[expose] public section

noncomputable section

open Set Function Topology MulAction Matrix Module TauCeti TopComb.Cech Metric

namespace TopComb

open AlexanderDuality

universe v

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

namespace BoundaryCollar

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  [T2Space X] [CompactSpace X] {A : Set B} {k : ℕ} [T2Space B] [SecondCountableTopology B]
  [CompactSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2)) (hA : IsClosed A)
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) {n : ℕ} (hn : 2 ≤ n)
  {R : Type v} [CommRing R] {M : ModuleCat.{v} R}

omit [T2Space X] [CompactSpace X] [T2Space B] [SecondCountableTopology B] [CompactSpace B] in
theorem isLocallyEuclidean_range_bottom : IsLocallyEuclidean (k + 2) ↥(range c.bottom) :=
  (isLocallyEuclidean_of_chartedSpace (X := B)).homeomorph
    c.isClosedEmbedding_bottom.isEmbedding.toHomeomorph

section Pairs

variable {S : C(X, gramCone)} (φ : KnotChart n S (range c.bottom) (c.bottom '' A) k)

include hA in
omit [T2Space X] [CompactSpace X] [T2Space B] [SecondCountableTopology B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B] [ChartedSpace (EuclideanSpace ℝ (Fin k)) A] in
/-- **The knot is not contained in the range of one chart.** -/
theorem exists_notMem_range (hk : k ≠ 0) : ∃ x ∈ c.bottom '' A, x ∉ range φ.j := by
  by_contra! hcon
  have : CompactSpace ↥(c.bottom '' A) :=
    isCompact_iff_compactSpace.1 (hA.isCompact.image c.isClosedEmbedding_bottom.continuous)
  have huniv : (Subtype.val ⁻¹' range φ.j : Set ↥(c.bottom '' A)) = univ :=
    eq_univ_of_forall fun y => hcon y y.2
  obtain ⟨-, ⟨e⟩⟩ := φ.isOpenCell_knot
  rw [huniv] at e
  have : CompactSpace (EuclideanSpace ℝ (Fin k)) :=
    ((Homeomorph.Set.univ _).symm.trans e).compactSpace
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  exact not_compactSpace_iff.2 (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin k)))
    inferInstance

variable [IsNoetherian R M] {x : X} (hx : x ∈ c.bottom '' A) (hxj : x ∉ range φ.j)

include hxj in
omit [CompactSpace X] [T2Space B] [ChartedSpace (EuclideanSpace ℝ (Fin k)) A] in
/-- The complement of the disk in the boundary has the cohomology of a point. -/
theorem isAcyclicPair_compl_boundary [PreconnectedSpace B]
    (hB : HasSphereCohomology M B (k + 2)) :
    IsAcyclicPair M ↥(Subtype.val ⁻¹' range φ.j : Set (range c.bottom))ᶜ
      (Subtype.val ⁻¹' {⟨x, image_subset_range _ _ hx⟩}) := by
  let e : B ≃ₜ ↥(range c.bottom) := c.isClosedEmbedding_bottom.isEmbedding.toHomeomorph
  have : CompactSpace ↥(range c.bottom) := e.compactSpace
  have : SecondCountableTopology ↥(range c.bottom) := e.symm.isInducing.secondCountableTopology
  have : PreconnectedSpace ↥(range c.bottom) :=
    e.surjective.denseRange.preconnectedSpace e.continuous
  have hB' := hasSphereCohomology_of_homeomorph e hB
  exact isAcyclicPair_compl_cell (c.isLocallyEuclidean_range_bottom) (Nat.succ_ne_zero _) hB'.1
    hB'.2.some φ.isOpenCell_boundary hxj

include hA hxj in
omit [CompactSpace X] [T2Space B] [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B] in
/-- The complement of the disk in the knot has the cohomology of a point. -/
theorem isAcyclicPair_compl_knot (hk : k ≠ 0) [PreconnectedSpace A]
    (hAs : HasSphereCohomology M A k) :
    IsAcyclicPair M ↥(Subtype.val ⁻¹' range φ.j : Set ↥(c.bottom '' A))ᶜ
      (Subtype.val ⁻¹' {⟨x, hx⟩}) := by
  let e : A ≃ₜ ↥(c.bottom '' A) := c.isClosedEmbedding_bottom.isEmbedding.homeomorphImage A
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have : CompactSpace ↥(c.bottom '' A) := e.compactSpace
  have : SecondCountableTopology ↥(c.bottom '' A) := e.symm.isInducing.secondCountableTopology
  have : PreconnectedSpace ↥(c.bottom '' A) :=
    e.surjective.denseRange.preconnectedSpace e.continuous
  have hA' := hasSphereCohomology_of_homeomorph e hAs
  exact isAcyclicPair_compl_cell ((isLocallyEuclidean_of_chartedSpace (X := A)).homeomorph e)
    hk hA'.1 hA'.2.some φ.isOpenCell_knot hxj

end Pairs

include hA oB oA in
/-- **The complement of a linear disk** (Bredon, *Introduction to Compact Transformation Groups*,
the proof of Theorem V.11.2, pp. 288–289). Let `X` be a compact manifold with boundary `B` whose
interior is an open cell, let `A ⊂ B` be a connected closed `k`-manifold, `k ≥ 1`, where `B` and `A`
have the cohomology of spheres, and let `W(S)` be an amenable space. Around a locally flat point of
`A` there is an open `(2n + k)`-cell `U` in `W(S)` such that `(W(S) - U, p)` is acyclic for a point
`p` outside `U`. The condition on `n` is that on pairs of parallel vectors of `ℝⁿ`. -/
theorem exists_compl_cell [IsNoetherian R M] (hk : k ≠ 0)
    (hcell : IsOpenCell (k + 3) (range c.bottom)ᶜ) [PreconnectedSpace B] [PreconnectedSpace A]
    (hB : HasSphereCohomology M B (k + 2)) (hAs : HasSphereCohomology M A k)
    (hpar : ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (w : C(Z, ℂ)),
      IsAcyclicPair M Z {z | w z = 0} →
        IsAcyclicPair M _ (ParallelPairs.zeros w (EuclideanSpace ℝ (Fin n))))
    {S : C(X, gramCone)} (h : IsGramFamily (range c.bottom) (c.bottom '' A) S)
    (hu : ∀ a, IsUnit (c.knotDegree hA oB oA h a)) {a : A} (ha : IsLocallyFlatAt k A (a : B)) :
    ∃ (U : Set (GramSpace hn S)) (p : GramSpace hn S), IsOpenCell (2 * n + k) U ∧ p ∉ U ∧
      IsAcyclicPair M (Uᶜ : Set (GramSpace hn S)) (Subtype.val ⁻¹' {p}) := by
  obtain ⟨φ, -⟩ := c.exists_knotChart oB hA oA hn h hu ha
  obtain ⟨x, hx, hxj⟩ := c.exists_notMem_range hA φ hk
  have hAB : c.bottom '' A ⊆ range c.bottom := image_subset_range _ _
  have hpv : pairGram (0 : FramePair n) = S x := by
    have h₀ := h.zero x hx
    rw [pairGram_zero]
    exact Prod.ext h₀.symm (norm_le_zero_iff.1 ((S x).2.trans h₀.le)).symm
  let p : GramSpace hn S := GramSpace.mk x 0 hpv
  refine ⟨Pullback.fst _ ⁻¹' range φ.j, p, φ.isOpenCell_total hn h, hxj, ?_⟩
  exact φ.isAcyclicPair_compl hn c.isClosedEmbedding_bottom.isClosed_range hAB h hx hxj
    (c.isAcyclicPair_compl_boundary φ hx hxj hB) (c.isAcyclicPair_compl_knot hA φ hx hxj hk hAs)
    hcell hpar rfl

end BoundaryCollar

/-! ### The closed ball -/

section Ball

variable {k : ℕ}
  (oB : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)
    (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
  {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)} (hA : IsClosed A)
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) {n : ℕ} (hn : 2 ≤ n)
  {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
  (s : SpaceOver (knotStructure n (range (closedBallCollar (EuclideanSpace ℝ
    (Fin (k + 2 + 1)))).bottom) ((closedBallCollar _).bottom '' A)) M)
  (hs : (closedBallCollar _).IsAmenable hA oB oA hn s) (hw : wildPoints k A ≠ A)

/-- **The interior of the closed ball is an open cell.** -/
theorem isOpenCell_interior_closedBallCollar (d : ℕ) : IsOpenCell d
    (range (closedBallCollar (EuclideanSpace ℝ (Fin d))).bottom)ᶜ := by
  have hi := isOpenEmbedding_interior_closedBallCollar (EuclideanSpace ℝ (Fin d))
  refine ⟨(closedBallCollar _).isClosedEmbedding_bottom.isClosed_range.isOpen_compl, ⟨?_⟩⟩
  refine (hi.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ?_)).trans
    Homeomorph.unitBall.symm
  ext x
  rw [mem_ball_zero_iff]
  constructor
  · rintro ⟨y, rfl⟩
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 y.1.2) fun h => y.2 ?_
    exact ⟨⟨y.1.1, mem_sphere_zero_iff_norm.2 h⟩, Subtype.ext (closedBallCollar_bottom _ _)⟩
  · intro hx
    refine ⟨⟨⟨x, mem_closedBall_zero_iff.2 hx.le⟩, ?_⟩, rfl⟩
    rintro ⟨y, hy⟩
    have h : y.1 = x := (closedBallCollar_bottom _ y).symm.trans (congrArg Subtype.val hy)
    rw [← h, mem_sphere_zero_iff_norm.1 y.2] at hx
    exact hx.false

include hA oB oA hn hs hw in
omit [T2Space M] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M] in
/-- **The complement of a linear disk in a knot manifold over the ball** (Bredon, *Introduction to
Compact Transformation Groups*, the proof of Theorem V.11.2, pp. 288–289): an open `(2n + k)`-cell
`U` of `M` such that `(M - U, p)` is acyclic for some `p ∉ U`. -/
theorem exists_compl_cell_knotSpace {R : Type v} [CommRing R] {K : ModuleCat.{v} R}
    [IsNoetherian R K] (hk : k ≠ 0) [PreconnectedSpace A] (hAs : HasSphereCohomology K A k)
    (hpar : ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (w : C(Z, ℂ)),
      IsAcyclicPair K Z {z | w z = 0} →
        IsAcyclicPair K _ (ParallelPairs.zeros w (EuclideanSpace ℝ (Fin n)))) :
    CompactSpace M ∧ ∃ (U : Set M) (p : M), IsOpenCell (2 * n + k) U ∧ p ∉ U ∧
      IsAcyclicPair K (Uᶜ : Set M) (Subtype.val ⁻¹' {p}) := by
  obtain ⟨a, haA, haf⟩ : ∃ a ∈ A, IsLocallyFlatAt k A a := by
    by_contra! h
    exact hw (Subset.antisymm (fun _ h => h.1) fun b hb => ⟨hb, h b hb⟩)
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1) := by
    refine isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere ?_ _ _)
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < k + 2 + 1)
  obtain ⟨S, h, ⟨θ, -⟩, hu⟩ := hs
  obtain ⟨U, p, hU, hp, hac⟩ := (closedBallCollar _).exists_compl_cell oB hA oA hn hk
    (isOpenCell_interior_closedBallCollar (k + 2 + 1))
    (hasSphereCohomology_unitSphere (n := k + 2) (Nat.succ_ne_zero _)) hAs hpar h hu
    (a := ⟨a, haA⟩) haf
  let T : GramSpace hn S ≃ₜ M := θ.toHomeomorph.symm
  refine ⟨T.compactSpace, T '' U, T p, hU.image_homeomorph T,
    fun ⟨q, hq, hqp⟩ => hp (T.injective hqp ▸ hq), ?_⟩
  refine hac.of_isEmbedding (X := GramSpace hn S) (T := {p}) (i := Subtype.val)
    (j := fun q : ((T '' U)ᶜ : Set M) => T.symm q.1) .subtypeVal
    (T.symm.isEmbedding.comp .subtypeVal) ?_ rfl ?_
  · ext q
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨⟨T q.1, fun ⟨q', hq', h⟩ => q.2 (T.injective h ▸ hq')⟩, T.symm_apply_apply _⟩
    · rintro ⟨q, rfl⟩
      exact ⟨⟨T.symm q.1, fun h => q.2 ⟨_, h, T.apply_symm_apply _⟩⟩, rfl⟩
  · ext q
    exact T.symm_apply_eq

include hA oB oA hn hs hw in
omit [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M] in
/-- **Mod 2 cohomology spheres** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.11.2 (p. 288)): let `A ⊆ S^{k+2}` be a closed connected oriented `k`-manifold, `k ≥ 1`,
not wild at all of its points, let `n ≥ 2`, and let `M` be an amenable `O(n)`-space over `D^{k+3}`
with orbit types `O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on `S^{k+2} - A` and `O(n)/O(n - 2)` in the
interior. If `A` is a mod 2 cohomology `k`-sphere, `M` is a mod 2 cohomology `(2n + k)`-sphere. -/
theorem isModCohomologySphere_knotSpace (hk : k ≠ 0) (hAs : IsModCohomologySphere 2 A k) :
    IsModCohomologySphere 2 M (2 * n + k) := by
  have := hAs.preconnectedSpace hk
  have : IsNoetherian (ZMod 2) (Smith.fieldCoeff.{0, 0} (ZMod 2)) :=
    inferInstanceAs (IsNoetherian (ZMod 2) (ULift.{0} (ZMod 2)))
  obtain ⟨_, U, p, hU, hp, hac⟩ := exists_compl_cell_knotSpace oB hA oA hn s hs hw hk
    (hAs.hasSphereCohomology hk) fun Z _ _ _ w h =>
      ParallelPairs.isAcyclicPair_euclideanSpace_mod_two (by omega) h
  exact isModCohomologySphere_of_hasSphereCohomology (by omega) p
    (subsingleton_pointedCohomology_of_compl_cell hU hp hac (by omega))
    (hasSphereCohomology_of_compl_cell (by omega) hU hp hac)

include hA oB oA hn hs hw in
omit [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M] in
/-- **Integral cohomology spheres** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.11.2 (p. 288)): in the situation of `TopComb.isModCohomologySphere_knotSpace` let `n` be
even. If `A` is an integral cohomology `k`-sphere, `M` is an integral cohomology
`(2n + k)`-sphere. -/
theorem isIntCohomologySphere_knotSpace (hk : k ≠ 0) (he : Even n)
    (hAs : IsIntCohomologySphere A k) : IsIntCohomologySphere M (2 * n + k) := by
  have := hAs.preconnectedSpace hk
  have : IsNoetherian ℤ intCoeff.{0} := inferInstanceAs (IsNoetherian ℤ (ULift.{0} ℤ))
  obtain ⟨_, U, p, hU, hp, hac⟩ := exists_compl_cell_knotSpace oB hA oA hn s hs hw hk
    (hAs.hasSphereCohomology hk) fun Z _ _ _ w h =>
      ParallelPairs.isAcyclicPair_euclideanSpace_of_even (by omega) he h
  have : Nonempty A := by
    by_contra hne
    rw [not_nonempty_iff, isEmpty_coe_sort] at hne
    exact hw (by rw [hne]; exact subset_empty_iff.1 fun _ h => h.1)
  exact isIntCohomologySphere_of_hasSphereCohomology (by omega) p
    (subsingleton_pointedCohomology_of_compl_cell hU hp hac (by omega))
    (hasSphereCohomology_of_compl_cell (by omega) hU hp hac) hk hAs

end Ball

end TopComb
