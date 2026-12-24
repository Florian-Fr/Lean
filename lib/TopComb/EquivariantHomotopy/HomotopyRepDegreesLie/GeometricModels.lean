module

public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.CellModels
public import TopComb.EquivariantHomotopy.HomotopyRepLie.ContinuousDimension
public import TopComb.GCW.HopfTheoremLie.WeylPair
public import TopComb.GCW.HopfTheoremLie.WeylRestriction
public import TopComb.TransformationGroups.FixedTorusDimension
public import TopComb.TransformationGroups.LocallySmoothRestrict

/-!
# Homotopy representations of compact Lie groups have cell models

Let `G` be a compact Lie group and let `X` be a `G`-complex which satisfies the conditions
(i)–(iv) of T. tom Dieck, *Transformation Groups*, II (10.1), p. 168, and p. 171.

* `TopComb.exists_isLocallyEuclideanAt_orbit`: the fixed sets `(G/Λ)^H` are locally Euclidean.
* `TopComb.HomotopyRep.Geometric.orbitBound`: a cell `G/Λ × Dⁿ` of `X` contributes to `X^H` a space
  of dimension less than `d(H)`, since it contains a disk of this dimension.
* `TopComb.HomotopyRep.Geometric.weyl`: if `WK` is finite, `X^K` is a homotopy representation of
  `WK`.
* `TopComb.HomotopyRep.Geometric.cellModel`: the `G`-space `X` is a cell model.
* `TopComb.HomotopyRep.cellModelTypes`: the `G`-homotopy types of the spaces with cell models form a
  submonoid of the monoid of the `G`-homotopy types under the join. It contains the types of the
  homotopy representations, and it is contained in the monoid of the types with spherical fixed sets
  and continuous dimension function.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace Metric

namespace TopComb

/-- **The fixed sets of an orbit are locally Euclidean** (Bredon, *Introduction to Compact
Transformation Groups*, IV.1). Here `H` is a closed subgroup of a compact Lie group `G` which acts
on `Γ/Λ` through a homomorphism. -/
theorem exists_isLocallyEuclideanAt_orbit {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {Λ : Subgroup G}
    (hΛ : IsClosed (Λ : Set G)) {H : Subgroup G} (hH : IsClosed (H : Set G))
    (x : fixedPoints H (G ⧸ Λ)) : ∃ k, IsLocallyEuclideanAt x k := by
  have := hG.isTopologicalGroup
  have : IsClosed (Λ : Set G) := hΛ
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have h := (isLocallySmooth_quotient (G := G) hΛ).subgroup hG H hH
  obtain ⟨U, k, hU, hxU, ⟨e⟩⟩ := h.exists_fixedPoints_homeomorph x.2
  let V : Set (fixedPoints H (G ⧸ Λ)) := Subtype.val ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_subtype_val
  let i : (U ∩ fixedPoints H (G ⧸ Λ) : Set (G ⧸ Λ)) → fixedPoints H (G ⧸ Λ) := fun y => ⟨y, y.2.2⟩
  have hi : IsOpenEmbedding i := by
    refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal, ?_⟩
    convert hV using 1
    ext y
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2.1, fun hy => ⟨⟨y, hy, y.2⟩, rfl⟩⟩
  exact ⟨k, i ∘ e.symm, hi.comp e.symm.isOpenEmbedding, e ⟨x, hxU, x.2⟩,
    congrArg i (e.symm_apply_apply _)⟩

namespace HomotopyRep

open HomotopySphere

variable {G X : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] {d : Subgroup G → ℕ}

/-- **The contribution of a cell** `G/Λ × Dⁿ` to the fixed set `X^H`: if `(G/Λ)^H` is not empty,
then `dim (G/Λ)^H + n < d(H)`. -/
theorem Geometric.orbitBound [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : Geometric X d)
    (K : GCWComplex.{0, 0} G (univ : Set X)) (n : ℕ) (j : K.cell n) (H : Subgroup G) :
    OrbitBound (MonoidHom.id G) H (K.isotropy n j) n (closureDim d H) := by
  have := h.continuous
  have := Lashof.t2_of_complex K
  let Λ := K.isotropy n j
  have hΛ : IsClosed (Λ : Set G) := (K.cells n).isClosed_isotropy j
  let L := H.topologicalClosure
  have hL : IsClosed (L : Set G) := H.isClosed_topologicalClosure
  let M := fixedPoints L (OrbitRes (MonoidHom.id G) Λ)
  have := OrbitRes.metrizableSpace hG (MonoidHom.id G) hΛ
  have := (OrbitRes.isGENR hG (φ := MonoidHom.id G) continuous_id hΛ).continuousSMul
  have hMc : IsClosed M := isClosed_fixedPoints_of_subgroup L
  have : CompactSpace M := isCompact_iff_compactSpace.mp hMc.isCompact
  have hMH : M = fixedPoints H (OrbitRes (MonoidHom.id G) Λ) := fixedPoints_topologicalClosure H
  change (fixedPoints H (OrbitRes (MonoidHom.id G) Λ)).Nonempty → ∃ a,
    HasCoveringDimLE (fixedPoints H (OrbitRes (MonoidHom.id G) Λ)) a ∧ a + n < d L
  rw [← hMH]
  have hloc (x : M) : ∃ k, IsLocallyEuclideanAt x k := exists_isLocallyEuclideanAt_orbit hG hΛ hL x
  -- a disk in the fixed set
  have key (x : M) (k : ℕ) (hk : IsLocallyEuclideanAt x k) : k + n < d L := by
    let C := closedBall (0 : Fin n → ℝ) (1 / 2)
    let z (b : C) : FixedDisk G n :=
      (⟨b.1, closedBall_subset_closedBall one_half_lt_one.le b.2⟩ : CubeDisk n)
    have hz : Continuous z := continuous_subtype_val.subtype_mk _
    have hzr (b : C) : (z b).radius < 1 :=
      (mem_closedBall_zero_iff.mp b.2).trans_lt one_half_lt_one
    let f : M × C → fixedPoints L X := fun p =>
      ⟨(K.cells n).orbitMap (MonoidHom.id G) j (p.1.1, z p.2), fun k => by
        have h1 := (K.cells n).orbitMap_smul (MonoidHom.id G) j (fun _ _ => rfl) (k : G)
          (p.1.1, z p.2)
        refine h1.symm.trans (congrArg _ (Prod.ext (p.1.2 k) rfl))⟩
    have hf : Continuous f := Continuous.subtype_mk (((K.cells n).continuous_orbitMap _ j).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (hz.comp continuous_snd))) _
    have hfi : Function.Injective f := fun p q hpq => by
      have h2 : (p.1.1, z p.2) ∉ OrbitCell.boundary (MonoidHom.id G) Λ n := (hzr p.2).ne
      have h3 := eq_of_heq (Sigma.mk.inj ((K.cells n).orbitMap_inj _ h2
        (congrArg Subtype.val hpq))).2
      refine Prod.ext (Subtype.ext (congrArg Prod.fst h3)) (Subtype.ext ?_)
      exact congrArg (fun y : FixedDisk G n => (show CubeDisk n from y).1) (congrArg Prod.snd h3)
    have : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have h1 : HasCoveringDimLT (M × C) (d L) := (hf.isClosedEmbedding hfi).hasCoveringDimLT
      (hasExpectedDimension_iff.mp (h.dimension L hL)).1
    have hC : IsLocallyEuclideanAt (⟨0, mem_closedBall_self one_half_pos.le⟩ : C) n := by
      have h0 : IsLocallyEuclideanAt (0 : Fin n → ℝ) n := by
        have := isLocallyEuclideanAt_finiteDimensional (0 : Fin n → ℝ)
        rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
      have h1 : IsLocallyEuclideanAt
          (⟨0, mem_ball_self one_half_pos⟩ : ball (0 : Fin n → ℝ) (1 / 2)) n :=
        .of_map isOpen_ball.isOpenEmbedding_subtypeVal h0
      refine h1.map (f := inclusion ball_subset_closedBall) ⟨.inclusion _, ?_⟩
      rw [range_inclusion]
      exact isOpen_ball.preimage continuous_subtype_val
    have h2 := (hk.prod hC).le_coveringDim
    obtain ⟨e, he⟩ : ∃ e, d L = e + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      rw [h0] at h1
      exact (hasCoveringDimLT_zero_iff.mp h1).false (x, ⟨0, mem_closedBall_self one_half_pos.le⟩)
    rw [he] at h1 ⊢
    have h3 : k + n ≤ e := by exact_mod_cast h2.trans (coveringDim_le_iff.mpr h1)
    omega
  intro hne
  obtain ⟨x₀⟩ := hne.to_subtype
  obtain ⟨k₀, hk₀⟩ := hloc x₀
  have h0 := key x₀ k₀ hk₀
  refine ⟨d L - 1 - n, coveringDim_le_iff.mp
    (coveringDim_le_of_forall_isLocallyEuclideanAt fun x => ?_), by omega⟩
  obtain ⟨k, hk⟩ := hloc x
  have := key x k hk
  exact ⟨k, by omega, hk⟩

/-- The fixed set `X^K` is a homotopy representation of `WK` if this group is finite. -/
theorem Geometric.weyl [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : Geometric X d) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) [Finite (NormalizerQuotient K)] :
    Geometric (fixedPoints K X) (weylDimFunction d K) := by
  have := h.continuous
  have := hG.t2Space
  have : FiniteFixedOrbits G := .of_isFiniteDimRealLieGroup hG
  have := discreteTopology_normalizerQuotient hK
  obtain ⟨L, n, hL⟩ := h.bounded
  have := Lashof.t2_of_complex L
  have hM := isWeylModel_subtype K X
  have hc (S : Subgroup (NormalizerQuotient K)) : IsClosed (weylPreimage K S : Set G) :=
    isClosed_weylPreimage hK S
  refine ⟨⟨continuousSMul_weylFixedPoints K,
    ⟨(L.closedWeylPair hK).copy rfl (preimage_empty (f := Subtype.val)).symm, n, ?_⟩,
    toFinite _, fun S _ => ⟨(hM.fixedHomeomorph S).toHomotopyEquiv.trans
      (h.spheres _ (hc S)).some⟩⟩, fun S _ => ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    exact (L.mem_closedWeylPair_skeletonLT hK (n + 1) x).mpr (hL.ge (mem_univ _))
  · have h1 := h.dimension _ (hc S)
    rw [hasExpectedDimension_iff] at h1 ⊢
    exact ⟨((hM.fixedHomeomorph S).hasCoveringDimLT _).mpr h1.1,
      fun m hm hlt => h1.2 m hm (((hM.fixedHomeomorph S).hasCoveringDimLT _).mp hlt)⟩

/-- **Homotopy representations are cell models**, with `Γ = G`. The dimension function is extended
to all subgroups by the values at the closures. -/
def Geometric.cellModel [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : Geometric X d) :
    CellModel G X (closureDim d) :=
  have := h.continuous
  let K := h.bounded.choose
  { Γ := G
    isLie := hG
    hom := .id G
    continuous_hom := continuous_id
    smul_eq := fun _ _ => rfl
    complex := K
    bound := h.bounded.choose_spec.choose + 1
    skeletonLT_bound := h.bounded.choose_spec.choose_spec
    orbitTypes := h.orbitTypes
    spheres := h.spherical.spheres
    orbitBound := fun n j H => h.orbitBound hG K n j H
    weyl := fun L hL hW => by
      have hd : weylDimFunction (closureDim d) L = weylDimFunction d L := funext fun S => by
        have := discreteTopology_normalizerQuotient hL
        exact closureDim_of_isClosed d (isClosed_weylPreimage hL S)
      rw [hd]
      exact ⟨_, _, _, h.weyl hG hL, .refl _ _⟩ }

/-! ### The monoid of the types with cell models -/

section Types

open GHType

variable [IsTopologicalGroup G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

/-- **The types with cell models.** The `G`-homotopy types of the spaces with cell models form a
submonoid of the monoid of all `G`-homotopy types, with the join as addition. -/
def cellModelTypes : AddSubmonoid (GHType G) where
  carrier := {a | ∃ (X : GSpaceCat.{0} G) (d : Subgroup G → ℕ), mk (G := G) X = a ∧
    HasCellModel G X d}
  zero_mem' := ⟨⟨PEmpty⟩, _, rfl, _, _, _, .refl _ _,
    ⟨(ordinary_empty G).1.toGeometric.cellModel hG⟩⟩
  add_mem' := by
    rintro _ _ ⟨X, d, rfl, hX⟩ ⟨Y, d', rfl, hY⟩
    exact ⟨⟨PairJoin X Y⟩, d + d', rfl, hX.join hG hY⟩

/-- The homotopy representations have cell models. -/
theorem geometricRepTypes_le_cellModelTypes : geometricRepTypes G ≤ cellModelTypes hG := by
  refine AddSubmonoid.closure_le.mpr ?_
  rintro _ ⟨X, d, rfl, hX⟩
  exact ⟨X, _, rfl, _, _, _, .refl _ _, ⟨hX.cellModel hG⟩⟩

/-- The types with cell models have spherical fixed sets and continuous dimension functions. -/
theorem cellModelTypes_le_continuousTypes : cellModelTypes hG ≤ continuousTypes G := by
  rintro _ ⟨X, d, rfl, T, _, _, e, ⟨M⟩⟩
  have hT := M.spherical
  have := hT.continuous
  have := hT.t2
  have he : mk (G := G) X = GHType.mk T := mk_eq_mk.mpr e
  have ha : mk (G := G) T ∈ sphereTypes G := ⟨⟨T⟩, d, rfl, hT.hasDimensions⟩
  rw [he]
  exact mem_continuousTypes.mpr
    ⟨ha, isLocallyConstant_dimension (X := ⟨T⟩) hG hT.hasDimensions hT.orbitTypes ha⟩

end Types

end HomotopyRep

end TopComb
