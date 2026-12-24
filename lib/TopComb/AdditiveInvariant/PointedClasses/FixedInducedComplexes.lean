module

public import TopComb.AdditiveInvariant.PointedClasses.AdjunctionComplex
public import TopComb.AdditiveInvariant.GComplex.OrbitEuler
public import TopComb.BurnsideRing.UniversalInvariants.ComponentComplexes
public import TopComb.BurnsideRingLie.Restriction.FixedPointEquivalence
public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.IsotropyStrata

/-!
# Fixed points and induction for pointed complexes

Let `H` be a closed subgroup of the compact group `G` and `WH = NH/H`.

* `RelGCWComplex.inflate`: a `W`-complex is an `N`-complex, for a quotient homomorphism `N → W`;
* `PointedGSpace.exists_complex_fixed`: for a pointed `G`-complex `X` the space `X^H` is a pointed
  `WH`-complex with skeleta `X_n^H`, if `NH` has finitely many orbits on the sets `(G/L)^H`
  (`FiniteFixedOrbits`);
* `PointedGSpace.exists_complex_induced`: for a pointed `WH`-complex `Y` the space `G⁺ ∧_{NH} Y` is
  a pointed `G`-complex of the same dimension;
* `PointedGSpace.isFiniteGComplex_iff`: a pointed `G`-complex is finite if and only if it is
  compact;
* `PointedGSpace.isFiniteGComplex_fixed`, `PointedGSpace.isFiniteGComplex_induced`: both
  constructions preserve finite complexes;
* `ConeGroup.finiteFixedPointsEquiv`: hence `K(C(H)) ≅ K(C_{WH}(1))` for the classes of finite
  complexes.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

universe u v w

namespace TopComb

/-! ### Inflation -/

section Inflation

variable {N : Type v} {W : Type w} [Group N] [Group W] [TopologicalSpace N] [TopologicalSpace W]
  {Y : Type u} [TopologicalSpace Y] [MulAction N Y] [MulAction W Y] (φ : N →* W)
  (hφ : IsOpenQuotientMap φ) (h : ∀ (n : N) (y : Y), n • y = φ n • y)

/-- Cells `W/K × Dⁿ` as cells `N/φ⁻¹(K) × Dⁿ`, for a quotient homomorphism `φ : N → W`. -/
def GCellAttachment.inflate {A B : Set Y} {n : ℕ} (c : GCellAttachment.{u, w, u} W A B n) :
    GCellAttachment.{u, v, u} N A B n where
  ι := c.ι
  isotropy j := (c.isotropy j).comap φ
  isClosed_isotropy j := (c.isClosed_isotropy j).preimage hφ.continuous
  charMap := c.charMap
  smul_charMap j k hk x := (h _ _).trans (c.smul_charMap j _ hk x)
  subset := c.subset
  smul_mem_base k a ha := (congrArg (· ∈ A) (h k a)).mpr (c.smul_mem_base _ a ha)
  smul_charMap_mem j k x := (congrArg (· ∈ B) (h k _)).mpr (c.smul_charMap_mem j _ x)
  charMap_mem_base := c.charMap_mem_base
  charMap_notMem_base := c.charMap_notMem_base
  injective {j j' g g' x x'} hx hx' he := by
    rw [h, h] at he
    obtain ⟨h₁, h₂, h₃⟩ := c.injective hx hx' he
    refine ⟨h₁, h₂, Subgroup.mem_comap.2 ?_⟩
    rwa [map_mul, map_inv]
  exists_eq y hy hy' := by
    obtain ⟨j, g, x, hx, he⟩ := c.exists_eq y hy hy'
    obtain ⟨k, rfl⟩ := hφ.surjective g
    exact ⟨j, k, x, hx, (h _ _).trans he⟩
  isClosed_of S hS hSA hS' := by
    refine c.isClosed_of S hS hSA fun j ↦ ?_
    refine ((hφ.prodMap .id).isQuotientMap.isClosed_preimage).1 ?_
    convert hS' j using 1
    ext p
    exact (congrArg (· ∈ S) (h p.1 (c.charMap j p.2))).symm.to_iff

/-- A relative `W`-complex as a relative `N`-complex, for a quotient homomorphism `N → W`. -/
def RelGCWComplex.inflate {C D : Set Y} (K : RelGCWComplex W C D) : RelGCWComplex N C D where
  skeletonLT := K.skeletonLT
  skeletonLT_zero := K.skeletonLT_zero
  isGCellAttachment n := ⟨(K.isGCellAttachment n).some.inflate φ hφ h⟩
  isClosed_base := K.isClosed_base
  iUnion_skeletonLT := K.iUnion_skeletonLT
  isClosed_of_inter := K.isClosed_of_inter

end Inflation

/-! ### Finite complexes and compact complexes -/

/-- A relative `G`-complex in a compact space has finitely many cells. -/
theorem RelGCWComplex.finite_cells_of_compactSpace {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X : Type u} [TopologicalSpace X] [CompactSpace X] [MulAction G X]
    [ContinuousSMul G X] {D : Set X} (K : RelGCWComplex G (univ : Set X) D) : Finite K.Cells := by
  obtain ⟨I, hI⟩ := K.exists_finset_of_isCompact isCompact_univ subset_rfl
  refine Finite.of_surjective (fun i : I ↦ (i.1 : K.Cells)) fun p ↦ ?_
  obtain ⟨x, hx⟩ := p.openCell_nonempty
  rcases hI (mem_univ x) with h | h
  · exact absurd (K.skeletonLT_zero.symm.subset h)
      (disjoint_left.1 (K.disjoint_openCell_skeletonLT (Nat.zero_le p.1) p.2) hx)
  · obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.1 h
    exact ⟨⟨i, hi⟩, RelGCWComplex.Cells.eq_of_mem hx' hx⟩

namespace PointedGSpace

section Compact

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **A pointed `G`-complex of a compact group is finite if and only if it is compact.** -/
theorem isFiniteGComplex_iff {X : PointedGSpace.{u} G} :
    isFiniteGComplex G X ↔ ContinuousSMul G X ∧ isGComplex G X ∧ CompactSpace X := by
  constructor
  · rintro ⟨X', rfl⟩
    exact ⟨X'.space.cont, ⟨X'.complex⟩, X'.compactSpace⟩
  · rintro ⟨h₁, ⟨K⟩, h₂⟩
    exact ⟨⟨⟨X⟩, X.pt, K, K.finite_cells_of_compactSpace⟩, rfl⟩

end Compact

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G}

/-- **The fixed points `X^H` of a pointed `G`-complex** are a pointed `WH`-complex with skeleta
`X_n^H`. Compact Lie groups and finite groups satisfy `FiniteFixedOrbits`. -/
theorem exists_complex_fixed [T2Space G] [FiniteFixedOrbits G] (hH : IsClosed (H : Set G))
    {X : PointedGSpace.{u} G} [ContinuousSMul G X] [T2Space X]
    (K : RelGCWComplex G (univ : Set X) {X.pt}) :
    ∃ M : RelGCWComplex (NormalizerQuotient H) (univ : Set ((fixedFunctor H).obj X))
      {((fixedFunctor H).obj X).pt}, ∀ n, M.skeletonLT n = Subtype.val ⁻¹' K.skeletonLT n := by
  refine ⟨((K.fixedPoints H hH fun L hL ↦ FiniteFixedOrbits.finite H L hH hL).toWeyl H
    inter_subset_right
    (isClosed_fixedPoints_of_subgroup H)).copy ?_ ?_, fun n ↦ ?_⟩
  · ext x
    exact ⟨fun _ ↦ ⟨mem_univ _, x.2⟩, fun _ ↦ mem_univ _⟩
  · ext x
    constructor
    · rintro rfl
      exact ⟨rfl, fun h ↦ X.smul_pt h⟩
    · exact fun hx ↦ Subtype.ext hx.1
  · ext x
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.2⟩⟩

/-- **The induced space `G⁺ ∧_{NH} Y` of a pointed `WH`-complex** is a pointed `G`-complex, with the
skeleta induced by those of `Y`. -/
theorem exists_complex_induced (hH : IsClosed (H : Set G))
    {Y : PointedGSpace.{u} (NormalizerQuotient H)} [ContinuousSMul (NormalizerQuotient H) Y]
    (K : RelGCWComplex (NormalizerQuotient H) (univ : Set Y) {Y.pt}) :
    ∃ M : RelGCWComplex G (univ : Set ((inducedFunctor H).obj Y)) {((inducedFunctor H).obj Y).pt},
      ∀ n, K.skeletonLT n = univ → M.skeletonLT n = univ := by
  have hN := isClosed_normalizer hH
  let _ : MulAction (NormalizerQuotient H) (NormalizerSpace Y) :=
    inferInstanceAs (MulAction (NormalizerQuotient H) Y)
  let K' : RelGCWComplex (Subgroup.normalizer (H : Set G)) (univ : Set (NormalizerSpace Y))
      {toNormalizerSpace Y.pt} :=
    RelGCWComplex.inflate (Y := NormalizerSpace Y) (QuotientGroup.mk' _)
      QuotientGroup.isOpenQuotientMap_mk (fun _ _ ↦ rfl) K
  have huniv : TwistedProduct.induced (Subgroup.normalizer (H : Set G))
      (univ : Set (NormalizerSpace Y)) = univ :=
    eq_univ_of_forall fun z ↦ TwistedProduct.ind (fun g y ↦ ⟨g, y, mem_univ _, rfl⟩) z
  let I : RelGCWComplex G univ (inducedBase Y : Set _) := (K'.induce hN).copy huniv.symm rfl
  refine ⟨RelGCWComplex.quotient I.isSubcomplex_base, fun n hn ↦ eq_univ_of_forall fun z ↦ ?_⟩
  obtain ⟨g, y, rfl⟩ := indPt_surjective z
  exact .inl ⟨_, ⟨g, toNormalizerSpace y, hn.symm.subset (mem_univ y), rfl⟩, rfl⟩

/-! ### Orbit types -/

/-- The points of `X^H` with orbits of type `G/H` have trivial isotropy groups in `WH`. -/
theorem orbitTypeOf_fixed (hH : IsClosed (H : Set G)) {X : PointedGSpace.{u} G}
    (hX : ∀ x : X, x ≠ X.pt → orbitTypeOf G x = OrbitType.mk H) (x : (fixedFunctor H).obj X)
    (hx : x ≠ ((fixedFunctor H).obj X).pt) :
    orbitTypeOf (NormalizerQuotient H) x = OrbitType.mk ⊥ := by
  have h := stabilizer_eq_of_orbitTypeOf hH x.2 (hX x.1 fun h ↦ hx (Subtype.ext h))
  refine congrArg OrbitType.mk (eq_bot_iff.2 fun w hw ↦ ?_)
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  have hn : (n : G) ∈ stabilizer G x.1 := congrArg Subtype.val hw
  rw [h] at hn
  exact Subgroup.mem_bot.2 ((QuotientGroup.eq_one_iff n).2 (Subgroup.mem_subgroupOf.2 hn))

omit [CompactSpace G] in
/-- If `WH` acts freely on `Y` apart from the base point, then the orbits of `G⁺ ∧_{NH} Y` apart
from the base point have type `G/H`. -/
theorem orbitTypeOf_induced {Y : PointedGSpace.{u} (NormalizerQuotient H)}
    (hY : ∀ y : Y, y ≠ Y.pt → orbitTypeOf (NormalizerQuotient H) y = OrbitType.mk ⊥)
    (z : (inducedFunctor H).obj Y) (hz : z ≠ ((inducedFunctor H).obj Y).pt) :
    orbitTypeOf G z = OrbitType.mk H := by
  obtain ⟨g, y, rfl⟩ := indPt_surjective z
  have hy : y ≠ Y.pt := fun h ↦ hz (indPt_eq_pt_iff.2 h)
  have hs : stabilizer (NormalizerQuotient H) y = ⊥ := by
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (hY y hy).symm
    rw [← ha, Subgroup.map_bot]
  refine (orbitType_mk_eq_mk_iff.2 ⟨g, ?_⟩).symm
  ext a
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  change _ ↔ a • indPt g y = indPt g y
  refine Iff.trans ?_ (Eq.congr_left (smul_indPt a g y).symm)
  refine Iff.trans ?_ eq_comm
  rw [indPt_eq_iff hy]
  constructor
  · intro h
    refine ⟨⟨g⁻¹ * a * g, Subgroup.le_normalizer h⟩, by simp [mul_assoc], ?_⟩
    have : ((⟨g⁻¹ * a * g, Subgroup.le_normalizer h⟩ : Subgroup.normalizer (H : Set G)) :
        NormalizerQuotient H) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 h)
    rw [this, one_smul]
  · rintro ⟨n, hn, hny⟩
    have h1 : (n : NormalizerQuotient H) ∈ stabilizer (NormalizerQuotient H) y := hny.symm
    rw [hs, Subgroup.mem_bot, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
    rwa [mul_assoc, hn, inv_mul_cancel_left]

/-! ### Finite complexes -/

omit [CompactSpace G] in
theorem continuousSMul_fixed {X : PointedGSpace.{u} G} [ContinuousSMul G X] :
    ContinuousSMul (NormalizerQuotient H) ((fixedFunctor H).obj X) :=
  continuousSMul_weyl (H := H) (X := X)

omit [CompactSpace G] in
theorem t2Space_of_isGComplex {X : PointedGSpace.{u} G} [ContinuousSMul G X]
    (h : isGComplex G X) : T2Space X :=
  have := h.some.t2Space
  (Homeomorph.Set.univ X).symm.isEmbedding.t2Space

/-- **Fixed points of finite complexes**: for a pointed finite `G`-complex `X` the space `X^H` is a
pointed finite `WH`-complex. -/
theorem isFiniteGComplex_fixed [T2Space G] [FiniteFixedOrbits G] (hH : IsClosed (H : Set G))
    {X : PointedGSpace.{u} G} (hX : isFiniteGComplex G X) :
    isFiniteGComplex (NormalizerQuotient H) ((fixedFunctor H).obj X) := by
  have := isCompact_iff_compactSpace.1 (isClosed_normalizer hH).isCompact
  obtain ⟨h₁, h₂, h₃⟩ := isFiniteGComplex_iff.1 hX
  have := t2Space_of_isGComplex h₂
  obtain ⟨M, -⟩ := exists_complex_fixed hH h₂.some
  exact isFiniteGComplex_iff.2 ⟨continuousSMul_fixed, ⟨M⟩,
    isCompact_iff_compactSpace.1 (isClosed_fixedPoints_of_subgroup H).isCompact⟩

/-- **Induction of finite complexes**: for a pointed finite `WH`-complex `Y` the space `G⁺ ∧_{NH} Y`
is a pointed finite `G`-complex. -/
theorem isFiniteGComplex_induced (hH : IsClosed (H : Set G))
    {Y : PointedGSpace.{u} (NormalizerQuotient H)}
    (hY : isFiniteGComplex (NormalizerQuotient H) Y) :
    isFiniteGComplex G ((inducedFunctor H).obj Y) := by
  have := isCompact_iff_compactSpace.1 (isClosed_normalizer hH).isCompact
  obtain ⟨h₁, h₂, h₃⟩ := isFiniteGComplex_iff.1 hY
  obtain ⟨M, -⟩ := exists_complex_induced hH h₂.some
  refine isFiniteGComplex_iff.2 ⟨inferInstanceAs (ContinuousSMul G (Collapse (inducedBase Y))), ⟨M⟩,
    Function.Surjective.compactSpace (f := fun p : G × Y ↦ indPt p.1 p.2) continuous_indPt
      fun z ↦ ?_⟩
  obtain ⟨g, y, h⟩ := indPt_surjective z
  exact ⟨(g, y), h⟩

end PointedGSpace

section Equivalence

open PointedGSpace

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [FiniteFixedOrbits G] {H : Subgroup G} (hH : IsClosed (H : Set G))

/-- **`K(C(H)) ≅ K(C_{WH}(1))` for the classes of pointed finite complexes**, induced by
`X ↦ X^H`. -/
def ConeGroup.finiteFixedPointsEquiv :
    ConeGroup (ofType (isFiniteGComplex G) (OrbitType.mk H)) ≃+
      ConeGroup (ofType (isFiniteGComplex (NormalizerQuotient H)) (OrbitType.mk ⊥)) :=
  ConeGroup.fixedPointsEquiv hH
    (fun _ hX ↦
      have := (isFiniteGComplex_iff.1 hX.1).1
      ⟨this, t2Space_of_isGComplex (isFiniteGComplex_iff.1 hX.1).2.1, hX.2⟩)
    (fun Y hY ↦ by
      have := isCompact_iff_compactSpace.1 (isClosed_normalizer hH).isCompact
      have := (isFiniteGComplex_iff.1 hY.1).1
      have := t2Space_of_isGComplex (isFiniteGComplex_iff.1 hY.1).2.1
      exact ⟨inferInstance, inferInstance, hY.2⟩)
    (fun _ hX ↦ ⟨isFiniteGComplex_fixed hH hX.1, orbitTypeOf_fixed hH hX.2⟩)
    fun _ hY ↦ ⟨isFiniteGComplex_induced hH hY.1, orbitTypeOf_induced hY.2⟩

theorem ConeGroup.finiteFixedPointsEquiv_univ
    (X : (ofType (isFiniteGComplex G) (OrbitType.mk H)).FullSubcategory) :
    finiteFixedPointsEquiv hH ((univ _).k X) =
      (univ (ofType (isFiniteGComplex (NormalizerQuotient H)) (OrbitType.mk ⊥))).k
        ⟨(fixedFunctor H).obj X.obj,
          isFiniteGComplex_fixed hH X.property.1, orbitTypeOf_fixed hH X.property.2⟩ :=
  ConeGroup.fixedPointsEquiv_univ hH _ _ _ _ X

end Equivalence

end TopComb
