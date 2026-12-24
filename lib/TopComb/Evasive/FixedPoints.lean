module

public import TopComb.AdditiveInvariant.PointedClasses.FixedInducedComplexes
public import TopComb.Evasive.CyclicExtension
public import TopComb.Evasive.Nonevasive
public import TopComb.Evasive.OrbitSimplices
public import TopComb.EquivariantHomotopy.LefschetzIndex.DegreeFormula
public import TopComb.GCW.SimplicialAction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

/-!
# Fixed points of simplicial actions on acyclic complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Theorem 13.5, p. 228, and its use in the proof on
p. 229; R. Oliver, *Fixed-point sets of group actions on finite acyclic complexes*, Comment. Math.
Helv. 50 (1975).

Let `G` be a finite group with a normal `p`-subgroup `H` such that `G/H` is cyclic, and let `G` act
by simplicial maps on a finite simplicial complex `K` that is acyclic with coefficients in `𝔽_p`.
Then the fixed point set `|K|^G` in the realization has the Euler characteristic `1`. No regularity
of the action is assumed. In terms of `K` this says that the invariant simplices of `K`, counted
with the sign `(-1)^(m-1)` for a simplex that is the union of `m` orbits of vertices, have the sum
`1`. In particular `K` has an invariant simplex.

* `isGENR_realization`: the realization of a finite complex with a simplicial action of a finite
  group `G` is a `G`-ENR;
* `eulerChar_fixedPoints_realization_eq_one`: `χ(|K|^G) = 1`;
* `FiniteGComplex.finiteCWType_and_eulerChar_eq_one`: the same for finite `G`-CW complexes;
* `finsum_invariantFaces_eq_one`: the count of the invariant simplices;
* `exists_invariant_mem_of_isSingularModAcyclic`, `exists_invariant_mem_of_collapsible`: an
  invariant simplex in complexes that are given by their nonempty simplices;
* `IsNonevasive.univ_mem_of_isPretransitive`: if `G` acts transitively on the vertices of a
  nonevasive complex, then the complex is a full simplex.
-/

@[expose] public section

noncomputable section

open Set TauCeti AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Smith

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

universe u

namespace TopComb

/-! ### Euler characteristics -/

/-- The Euler characteristics in Čech cohomology and in singular homology agree for compact
Euclidean neighbourhood retracts of finite CW type. -/
theorem IsENR.cechEulerChar_eq_eulerChar {X : Type} [TopologicalSpace X] [CompactSpace X]
    [FiniteCWType X] (h : IsENR X) : Cech.eulerChar X ∅ = TauCeti.eulerChar X := by
  have key := h.lefschetzNumber_id_eq_eulerChar
  rw [ContinuousMap.lefschetzNumber_id] at key
  exact_mod_cast key.symm

/-- The homeomorphism between the set of the points fixed by `G` and the set of the points fixed by
the subgroup `⊤`. -/
def fixedPointsHomeomorphTop (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] : fixedSubMulAction (⊤ : Subgroup G) X ≃ₜ MulAction.fixedPoints G X where
  toFun x := ⟨x.1, fun k => x.2 k trivial⟩
  invFun x := ⟨x.1, fun k _ => x.2 k⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The fixed point set of a `G`-ENR is a Euclidean neighbourhood retract. -/
theorem IsGENR.isENR_fixedPoints {G : Type u} [Group G] [TopologicalSpace G] {X : Type u}
    [TopologicalSpace X] [MulAction G X] (h : IsGENR G X) :
    IsENR (MulAction.fixedPoints G X) :=
  (h.fixedPoints ⊤).isENR.of_homeomorph (fixedPointsHomeomorphTop G X)

/-! ### The realization as a retract -/

section Retract

variable {V : Type u} [Finite V] (K : AbstractSimplicialComplex V) (G : Type u) [Group G]
  [MulAction G V] [K.IsSimplicialAction G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- **Finite complexes with a simplicial action are equivariant retracts**: the realization of a
finite simplicial complex with a simplicial action of a finite group `G` is a `G`-ENR. -/
theorem isGENR_realization : IsGENR G K.Realization := by
  obtain ⟨W, _, K', _, e, he, -⟩ := exists_regularModel K G
  have : CompactSpace K'.Realization := e.symm.compactSpace
  obtain ⟨L⟩ := nonempty_gCWComplex_realization K' G
    fun _ _ hσ hg => IsRegularAction.conditionA'.smul_eq_of_map_eq hσ hg
  have := K'.continuousConstSMul_realization G
  have : ContinuousSMul G K'.Realization :=
    ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⟩
  have : Finite L.Cells := L.finite_cells_of_compactSpace
  exact (L.isGENR_of_finite isFiniteDimRealLieGroup_of_finite).of_homeomorph e he

end Retract

/-! ### Fixed points -/

section FixedPoints

variable {V : Type} [Finite V] (K : AbstractSimplicialComplex V) {G : Type} [Group G]
  [Finite G] [MulAction G V] [K.IsSimplicialAction G] {p : ℕ} [Fact p.Prime]

/-- **Fixed point sets of extensions of `p`-groups by cyclic groups** (Kozlov, Theorem 13.5, p. 228;
R. Oliver). Let `G` be a finite group with a normal `p`-subgroup `H` such that `G/H` is cyclic. If
`G` acts by simplicial maps on a finite simplicial complex `K` that is acyclic with coefficients in
`𝔽_p`, then the fixed point set in the realization has the Euler characteristic `1`. -/
theorem eulerChar_fixedPoints_realization_eq_one (H : Subgroup G) [H.Normal] (hH : IsPGroup p H)
    [IsCyclic (G ⧸ H)] (hK : IsSingularModAcyclic p K.Realization) :
    TauCeti.eulerChar (MulAction.fixedPoints G K.Realization) = 1 := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have h := isGENR_realization K G
  rw [← h.eulerChar_fixedPoints_eq_one H hH
    (h.isENR.isModCohomologyDisk_iff_isSingularModAcyclic.2 hK)]
  have hF := h.isENR_fixedPoints
  classical
  have : CompactSpace (MulAction.fixedPoints G K.Realization) :=
    (fixedPointsHomeomorphOrbitSimplices K G).symm.compactSpace
  exact hF.cechEulerChar_eq_eulerChar.symm

/-- **The invariant simplices of an acyclic complex.** Under the hypotheses of
`eulerChar_fixedPoints_realization_eq_one`, the sum of the signs `(-1)^(m-1)` of the invariant
simplices of `K` is `1`, where `m` is the number of the orbits of `G` on the vertices of the
simplex. -/
theorem finsum_invariantFaces_eq_one (H : Subgroup G) [H.Normal] (hH : IsPGroup p H)
    [IsCyclic (G ⧸ H)] (hK : IsSingularModAcyclic p K.Realization) :
    ∑ᶠ σ ∈ invariantFaces K G, (-1 : ℤ) ^ ((orbitQuotMk G '' (σ : Set V)).ncard + 1) = 1 := by
  rw [← eulerChar_fixedPoints_realization K G, eulerChar_fixedPoints_realization_eq_one K H hH hK]

/-- **Fixed points**: under the hypotheses of `eulerChar_fixedPoints_realization_eq_one`, the
group `G` has a fixed point in the realization of `K`. -/
theorem nonempty_fixedPoints_realization (H : Subgroup G) [H.Normal] (hH : IsPGroup p H)
    [IsCyclic (G ⧸ H)] (hK : IsSingularModAcyclic p K.Realization) :
    (MulAction.fixedPoints G K.Realization).Nonempty := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have h := isGENR_realization K G
  exact h.nonempty_fixedPoints_of_isCyclic_quotient H hH
    (h.isENR.isModCohomologyDisk_iff_isSingularModAcyclic.2 hK)

omit [Finite G] in
/-- **The barycentre is the only candidate for a fixed point** if the group acts transitively on the
vertices (Kozlov, p. 229): then the barycentric coordinates of a fixed point are all equal to
`1 / |V|`. -/
theorem apply_eq_inv_card_of_mem_fixedPoints [MulAction.IsPretransitive G V] {x : K.Realization}
    (hx : x ∈ MulAction.fixedPoints G K.Realization) (v : V) : x.1 v = (Nat.card V : ℝ)⁻¹ := by
  have := Fintype.ofFinite V
  have h : ∀ w, x.1 w = x.1 v := fun w => by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G v w
    exact mem_fixedPoints_realization_iff.1 hx g v
  have hsum := Realization.sum_eq_one K x
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.sum_congr rfl fun w _ => h w,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

/-- **Invariant simplices**: under the hypotheses of `eulerChar_fixedPoints_realization_eq_one`,
some simplex of `K` is mapped to itself by all elements of `G`. -/
theorem nonempty_invariantFaces (H : Subgroup G) [H.Normal] (hH : IsPGroup p H)
    [IsCyclic (G ⧸ H)] (hK : IsSingularModAcyclic p K.Realization) :
    (invariantFaces K G).Nonempty :=
  let ⟨_, hx⟩ := nonempty_fixedPoints_realization K H hH hK
  ⟨_, support_mem_invariantFaces hx⟩

/-- A finite complex with contractible realization is acyclic mod `p`. -/
theorem isSingularModAcyclic_realization_of_contractibleSpace [ContractibleSpace K.Realization] :
    IsSingularModAcyclic p K.Realization := by
  -- the trivial group acts
  let G := (⊥ : Subgroup (Equiv.Perm V))
  have hG : ∀ g : G, (⟨(g • ·), MulAction.injective g⟩ : V ↪ V) = Function.Embedding.refl V :=
    fun g => by
      obtain rfl : g = 1 := Subsingleton.elim _ _
      exact Function.Embedding.ext fun v => one_smul G v
  have : K.IsSimplicialAction G := ⟨fun g σ hσ => by rwa [hG, Finset.map_refl]⟩
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have h := (isGENR_realization K G).isENR
  exact h.isModCohomologyDisk_iff_isSingularModAcyclic.1
    Cech.isModCohomologyDisk_of_contractibleSpace

end FixedPoints

/-! ### Finite `G`-CW complexes -/

/-- **Fixed points on finite `G`-CW complexes** (Kozlov, Theorem 13.5, p. 228; R. Oliver). Let `G`
be a finite group with a normal `p`-subgroup `H` such that `G/H` is cyclic. If a finite `G`-CW
complex `X` has the singular homology of a point with coefficients in `𝔽_p`, then the fixed point
set is homotopy equivalent to a finite CW complex, and its Euler characteristic is `1`. -/
theorem FiniteGComplex.finiteCWType_and_eulerChar_eq_one {G : Type} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] {p : ℕ} [Fact p.Prime] (X : FiniteGComplex.{0} G)
    (H : Subgroup G) [H.Normal] (hH : IsPGroup p H) [IsCyclic (G ⧸ H)]
    (hX : IsSingularModAcyclic p X.space) :
    ∃ _ : FiniteCWType (MulAction.fixedPoints G X.space),
      TauCeti.eulerChar (MulAction.fixedPoints G X.space) = 1 := by
  have := X.finite
  have hG : TopologicalGroup.IsFiniteDimRealLieGroup G := isFiniteDimRealLieGroup_of_finite
  have := hG.isTopologicalGroup
  have := (X.complex.compactSpace_metrizableSpace_of_finite hG).1
  have := (X.complex.compactSpace_metrizableSpace_of_finite hG).2.1
  have h : IsGENR G X.space := X.isGENR hG
  obtain ⟨hT, -⟩ := X.finiteCWType_fixed_and_eulerChar ⊤
  have hF : FiniteCWType (MulAction.fixedPoints G X.space) := by
    obtain ⟨Y, _, hY, C, hC, hfin, ⟨e⟩⟩ := hT.exists_homotopyEquiv
    exact ⟨Y, _, hY, C, hC, hfin,
      ⟨(fixedPointsHomeomorphTop G X.space).symm.toHomotopyEquiv.trans e⟩⟩
  have : CompactSpace (fixedSubMulAction (⊤ : Subgroup G) X.space) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := ⊤) (X := X.space)).isCompact
  have := (fixedPointsHomeomorphTop G X.space).compactSpace
  refine ⟨hF, ?_⟩
  rw [← h.isENR_fixedPoints.cechEulerChar_eq_eulerChar]
  exact h.eulerChar_fixedPoints_eq_one H hH
    (h.isENR.isModCohomologyDisk_iff_isSingularModAcyclic.2 hX)

/-! ### Complexes given by their nonempty simplices -/

section Invariant

variable {ι : Type} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {G : Type} [Group G]
  [Finite G] [MulAction G ι] [IsInvariant K G] {p : ℕ} [Fact p.Prime]

/-- **Invariant simplices of acyclic complexes** (the use of Kozlov, Theorem 13.5, on p. 229). Let
`G` be a finite group with a normal `p`-subgroup `H` such that `G/H` is cyclic, and let `K` be a
complex with finitely many simplices (the points need not all be vertices). If `K` is invariant
under an action of `G` on the points, and acyclic with coefficients in `𝔽_p`, then some simplex of
`K` is a union of orbits. -/
theorem exists_invariant_mem_of_isSingularModAcyclic (hfin : K.faces.Finite) (H : Subgroup G)
    [H.Normal] (hH : IsPGroup p H) [IsCyclic (G ⧸ H)]
    (hK : IsSingularModAcyclic p K.vertexComplex.Realization) :
    ∃ σ ∈ K, ∀ g : G, ∀ v ∈ σ, g • v ∈ σ := by
  have hv : ∀ (g : G) (v : ι), v ∈ K.vertices → g • v ∈ K.vertices := fun g v hv => by
    have := IsInvariant.smul_mem (L := K) g (show ({v} : Finset ι) ∈ K from hv)
    rwa [Finset.map_singleton] at this
  let _ : MulAction G K.vertices :=
    { smul := fun g v => ⟨g • v.1, hv g v.1 v.2⟩
      one_smul := fun v => Subtype.ext (one_smul G v.1)
      mul_smul := fun g h v => Subtype.ext (mul_smul g h v.1) }
  have hval : ∀ (g : G) (v : K.vertices), ((g • v : K.vertices) : ι) = g • (v : ι) :=
    fun _ _ => rfl
  have : K.vertexComplex.IsSimplicialAction G := ⟨fun g σ hσ => by
    rw [mem_vertexComplex] at hσ ⊢
    have := IsInvariant.smul_mem (L := K) g hσ
    convert this using 1
    ext v
    simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩
  have : Finite K.vertices :=
    (hfin.preimage (f := fun v : ι => ({v} : Finset ι))
      Finset.singleton_injective.injOn).to_subtype
  obtain ⟨σ, hσ, hinv⟩ := nonempty_invariantFaces K.vertexComplex H hH hK
  refine ⟨σ.image Subtype.val, hσ, fun g v hv => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
  exact Finset.mem_image.2 ⟨_, hinv g w hw, rfl⟩

/-- A collapsible complex is acyclic mod `p`. -/
theorem isSingularModAcyclic_of_collapsible (hK : Collapsible K) :
    IsSingularModAcyclic p K.vertexComplex.Realization := by
  have : Finite K.vertices :=
    (hK.finite_faces.preimage (f := fun v : ι => ({v} : Finset ι))
      Finset.singleton_injective.injOn).to_subtype
  have hle : K ≤ (⊤ : AbstractSimplicialComplex ι).toPreAbstractSimplicialComplex := le_top
  have := hK.contractibleSpace hle
  have := (subcomplexPolyhedronHomeomorph hle).contractibleSpace
  exact isSingularModAcyclic_realization_of_contractibleSpace _

/-- **Invariant simplices of collapsible complexes**: under the hypotheses on the group of
`exists_invariant_mem_of_isSingularModAcyclic`, a collapsible complex that is invariant under `G`
has a simplex that is a union of orbits. -/
theorem exists_invariant_mem_of_collapsible (hK : Collapsible K) (H : Subgroup G) [H.Normal]
    (hH : IsPGroup p H) [IsCyclic (G ⧸ H)] : ∃ σ ∈ K, ∀ g : G, ∀ v ∈ σ, g • v ∈ σ :=
  exists_invariant_mem_of_isSingularModAcyclic hK.finite_faces H hH
    (isSingularModAcyclic_of_collapsible hK)

/-- **Nonevasive complexes with a transitive action** (the argument of Kozlov, p. 229). Let `G` be a
finite group with a normal `p`-subgroup `H` such that `G/H` is cyclic, acting transitively on the
finite set `ι`. An invariant collapsible complex with points in `ι` is the full simplex. -/
theorem univ_mem_of_collapsible_of_isPretransitive [Fintype ι] [MulAction.IsPretransitive G ι]
    (hK : Collapsible K) (H : Subgroup G) [H.Normal] (hH : IsPGroup p H) [IsCyclic (G ⧸ H)] :
    Finset.univ ∈ K := by
  obtain ⟨σ, hσ, hinv⟩ := exists_invariant_mem_of_collapsible hK H hH
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  rwa [show σ = Finset.univ from Finset.eq_univ_iff_forall.2 fun w => by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G v w
    exact hinv g v hv] at hσ

/-- **Nonevasive complexes with a transitive action**: the case of nonevasive complexes in
`univ_mem_of_collapsible_of_isPretransitive`. -/
theorem IsNonevasive.univ_mem_of_isPretransitive [Fintype ι] [MulAction.IsPretransitive G ι]
    (hK : IsNonevasive K) (H : Subgroup G) [H.Normal] (hH : IsPGroup p H) [IsCyclic (G ⧸ H)] :
    Finset.univ ∈ K :=
  univ_mem_of_collapsible_of_isPretransitive hK.collapsible H hH

end Invariant

end TopComb
