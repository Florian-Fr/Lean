module

public import TopComb.EquivariantHomotopy.StableStemSplittingLie.IndexMaps
public import TopComb.EquivariantHomotopy.WirthmullerLie.InducedSphereMaps

/-!
# The transfer of an index map

Let `H` be a closed subgroup of a compact Lie group `G`, `X` a `G`-space and `Y` a compact
`H`-space.

* `TopComb.OrbitTube.isIndexMap_orbitMap`: the transfer of the orbit `G/H` maps an index map of an
  `H`-map `φ : Y → X` to an index map of the `G`-map `G ×_H Y → X`, `[g, y] ↦ g φ(y)`. For `X` a
  point this is the statement on the induced index in T. tom Dieck, *Transformation Groups*, de
  Gruyter, 1987, p. 244.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti unitInterval

namespace TopComb

/-- Index neighbourhoods of equal sets. -/
theorem IndexNeighbourhood.exists_of_eq {G V : Type*} [Group G] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [DistribMulAction G V] {f : SphereSelfMap G V} {K K' : Set V} (h : K = K')
    (d : IndexNeighbourhood f K) : ∃ d' : IndexNeighbourhood f K',
      d'.domain = d.domain ∧ d'.retr = d.retr ∧ d'.map = d.map := by
  subst h
  exact ⟨d, rfl, rfl, rfl⟩

namespace OrbitTube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G} [CompactSpace H] {L : Type*} [NormedAddCommGroup L]
  [DistribMulAction H L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {s : LocalSection H L} {V : Type} {W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [DistribMulAction G V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [DistribMulAction H W] (T : OrbitTube s V W) [FiniteDimensional ℝ W] [ContinuousSMul G V]
  [SMulCommClass H ℝ W] {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [FiniteDimensional ℂ U] [DistribMulAction G U] [ContinuousSMul G U] [SMulCommClass G ℝ V]
  [SMulCommClass G ℝ U]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {Y : Type} [TopologicalSpace Y] [MulAction H Y]

/-- The transfer on representatives as a map of `S^{V ⊕ U} ∧ S⁰`. -/
def sumOrbitMap (F : PointedEquivariantMap H (RepSuspension H U (ZeroSphere.fix.{0} H))
      (RepSuspension H U (AddBasepoint.smul_base (G := H) (Z := X))) Smash.base Smash.base) :
    PointedEquivariantMap G (RepSuspension G (V × U) (ZeroSphere.fix.{0} G))
      (RepSuspension G (V × U) (AddBasepoint.smul_base (G := G) (Z := X))) Smash.base Smash.base :=
  (assocMap _).comp ((T.orbitMap (ZeroSphere.fix.{0} G) (AddBasepoint.smul_base (G := G)
    (Z := X)) F).comp (assocInv _))

omit [CompactSpace G] [ContinuousSMul G V] [ContinuousSMul G U] [SMulCommClass G ℝ V]
  [SMulCommClass G ℝ U] [ContinuousSMul G X] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem assocInv_mk_coe (p : V × U) (z : ZeroSphere.{0}) :
    (assocInv (V := V) (A := U) (ZeroSphere.fix.{0} G)).1 (Smash.mk (p : OnePoint (V × U)) z) =
      Smash.mk (p.1 : OnePoint V) (Smash.mk (p.2 : OnePoint U) z) :=
  (congrArg (assocInv (ZeroSphere.fix.{0} G)).1
    (assocMap_mk (ZeroSphere.fix.{0} G) p.1 p.2 z).symm).trans (assocInv_assocMap _ _)

omit [SMulCommClass G ℝ V] [SMulCommClass G ℝ U] in
/-- The value of the transfer at the points `(g(v + w), u)`. -/
theorem sumOrbitMap_mk (F : PointedEquivariantMap H (RepSuspension H U (ZeroSphere.fix.{0} H))
      (RepSuspension H U (AddBasepoint.smul_base (G := H) (Z := X))) Smash.base Smash.base)
    (g : G) {w : W} (hw : ‖w‖ ≤ 1) (u : U) {b : OnePoint U} {x : AddBasepoint X}
    (h : F.1 (Smash.mk ((g⁻¹ • u : U) : OnePoint U) (Sum.inl PUnit.unit)) = Smash.mk b x) :
    (T.sumOrbitMap F).1 (Smash.mk (((g • T.slice w, u) : V × U) : OnePoint (V × U))
      (Sum.inl PUnit.unit)) = Smash.mk (sphereAdd (LinearEquiv.refl ℝ (V × U))
        (g • sphereAdd T.sum (((0 : L) : OnePoint L), ballExpand w), g • b)) (g • x) := by
  refine (congrArg (fun z ↦ (assocMap _).1 ((T.orbitMap (ZeroSphere.fix.{0} G)
    (AddBasepoint.smul_base (G := G) (Z := X)) F).1 z)) (assocInv_mk_coe (G := G) _ _)).trans ?_
  refine (congrArg (assocMap _).1 (T.orbitMap_mk (ZeroSphere.fix.{0} G)
    (AddBasepoint.smul_base (G := G) (Z := X)) F g hw _)).trans ?_
  have h1 : (ofRes H (AddBasepoint.smul_base (G := G) (Z := X)) U).1 (F.1 ((toRes H
      (ZeroSphere.fix.{0} G) U).1 (g⁻¹ • Smash.mk (u : OnePoint U) (Sum.inl PUnit.unit)))) =
        Smash.mk b x := congrArg (ofRes H (AddBasepoint.smul_base (G := G) (Z := X)) U).1 h
  rw [h1]
  exact sphereSumHomeomorph_mk (AddBasepoint.smul_base (G := G) (Z := X))
    (LinearEquiv.refl ℝ (V × U)) _ _ _

omit [SMulCommClass G ℝ V] [SMulCommClass G ℝ U] in
/-- The transfer is constant outside of the tube. -/
theorem sumOrbitMap_of_forall_ne
    (F : PointedEquivariantMap H (RepSuspension H U (ZeroSphere.fix.{0} H))
      (RepSuspension H U (AddBasepoint.smul_base (G := H) (Z := X))) Smash.base Smash.base) {x : V}
    (hx : ∀ (g : G) (w : W), ‖w‖ < 1 → (x : OnePoint V) ≠ ((g • T.slice w : V) : OnePoint V))
    (u : U) : (T.sumOrbitMap F).1 (Smash.mk (((x, u) : V × U) : OnePoint (V × U))
      (Sum.inl PUnit.unit)) = Smash.base := by
  refine (congrArg (fun z ↦ (assocMap _).1 ((T.orbitMap (ZeroSphere.fix.{0} G)
    (AddBasepoint.smul_base (G := G) (Z := X)) F).1 z)) (assocInv_mk_coe (G := G) _ _)).trans ?_
  exact (congrArg (assocMap _).1 (T.orbitMap_of_forall_ne (ZeroSphere.fix.{0} G)
    (AddBasepoint.smul_base (G := G) (Z := X)) F hx _)).trans (assocMap _).2

/-- **The transfer of an index map**: if the pointed `H`-map `F : S^U ∧ S⁰ → S^U ∧ X⁺` is an index
map of the `H`-map `φ : Y → X`, then its transfer `S^{V ⊕ U} ∧ S⁰ → S^{V ⊕ U} ∧ X⁺` is an index map
of the `G`-map `G ×_H Y → X`, `[g, y] ↦ g φ(y)` (compare T. tom Dieck, *Transformation Groups*,
p. 244). -/
theorem isIndexMap_orbitMap
    {F : PointedEquivariantMap H (RepSuspension H U (ZeroSphere.fix.{0} H))
      (RepSuspension H U (AddBasepoint.smul_base (G := H) (Z := X))) Smash.base Smash.base}
    {φ : EquivariantMap H Y X} (hF : IsIndexMap F φ) :
    IsIndexMap (T.sumOrbitMap F) (TwistedProduct.extendInduction φ) := by
  obtain ⟨f, i, hi, d, h1, h2⟩ := hF
  let i' : EquivariantMap H Y (V × U) := ⟨⟨fun x ↦ (T.point, i x),
    continuous_const.prodMk i.continuous⟩, fun h x ↦ Prod.ext (T.smul_point h).symm
      (i.map_smul h x)⟩
  let j : EquivariantMap G (TwistedProduct H Y) (V × U) := TwistedProduct.extendInduction i'
  have hj : ∀ g x, j (TwistedProduct.mk g x) = (g • T.point, g • i x) :=
    fun g x ↦ TwistedProduct.extendInduction_mk i' g x
  have hr : T.inducedSet (range i) = range j := by
    ext p
    constructor
    · rintro ⟨g, _, ⟨x, rfl⟩, rfl⟩
      exact ⟨TwistedProduct.mk g x, hj g x⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨g, x, rfl⟩ := TwistedProduct.mk_surjective z
      exact ⟨g, i x, mem_range_self x, hj g x⟩
  have hslice : ∀ g : G, g • (T.point + T.sum (0, (0 : W))) = g • T.point := fun g ↦ by
    rw [Prod.mk_zero_zero, map_zero, add_zero]
  have hj' : Function.Injective j := fun z z' h ↦ by
    obtain ⟨g, x, rfl⟩ := TwistedProduct.mk_surjective z
    obtain ⟨g', x', rfl⟩ := TwistedProduct.mk_surjective z'
    rw [hj, hj] at h
    have h1 : g • T.point = g' • T.point := congrArg Prod.fst h
    have h2 : g • i x = g' • i x' := congrArg Prod.snd h
    have h3 : g⁻¹ * g' ∈ H := T.mem_of_smul_eq _ (0 : W) (0 : W) (norm_zero.trans_le zero_le_one)
      (norm_zero.trans_le zero_le_one) (by
        rw [hslice, mul_smul, ← h1, inv_smul_smul, Prod.mk_zero_zero, map_zero, add_zero])
    refine TwistedProduct.mk_eq_mk_iff.2 ⟨⟨_, h3⟩, (mul_inv_cancel_left g g').symm, hi ?_⟩
    rw [i.map_smul]
    change i x = (g⁻¹ * g') • i x'
    rw [mul_smul, ← h2, inv_smul_smul]
  obtain ⟨d', hd, hdr, -⟩ := (T.indexNeighbourhood d).exists_of_eq hr
  refine ⟨T.inducedSphereMap f, j, hj', d', fun v ↦ ?_, fun p hp z hz ↦ ?_⟩
  · cases v with
    | infty => exact .inl ⟨(congrArg _ (Smash.mk_left _)).trans (T.sumOrbitMap F).2,
        (T.inducedSphereMap f).2⟩
    | coe p =>
      obtain ⟨x, u⟩ := p
      rcases T.tube_cases (B := U) (x : OnePoint V) with ⟨g, w, hw, hx⟩ | ⟨h, -⟩
      · obtain rfl : x = g • T.slice w := OnePoint.coe_injective hx
        have h4 := T.inducedSphereMap_mk f g hw.le u
        rcases h1 ((g⁻¹ • u : U) : OnePoint U) with ⟨h, h3⟩ | ⟨b, y, h, h3⟩
        · refine .inl ⟨(T.sumOrbitMap_mk F g hw.le u (h.trans (Smash.mk_left (Sum.inr ())).symm)
            ).trans ?_, ?_⟩
          · rw [onePoint_smul_infty, sphereAdd_infty_right]
            exact Smash.mk_left _
          · rw [h4, h3, onePoint_smul_infty, sphereAdd_infty_right]
        · exact .inr ⟨_, g • y, T.sumOrbitMap_mk F g hw.le u h, by rw [h4, h3]⟩
      · exact .inl ⟨T.sumOrbitMap_of_forall_ne F h u, T.inducedSphereMap_of_forall_ne f h u⟩
  · have hp' := hp
    rw [hd] at hp'
    obtain ⟨a, ha, rfl⟩ := hp'
    obtain ⟨⟨g, w⟩, u⟩ := a
    obtain ⟨hw, hu⟩ : ‖(w : W)‖ < 1 ∧ g⁻¹ • u ∈ d.domain := ha
    obtain ⟨y, hy⟩ := d.retr_mem _ hu
    have hz' : z = TwistedProduct.mk g y := by
      refine hj' (hz.trans ?_)
      rw [hdr, hj, hy]
      exact T.inducedRetr_tubeProd d.retr_smul ⟨hw, hu⟩
    have h3 := h2 _ hu y hy
    have h4 := d'.apply_eq _ hp
    rw [← h4, hz', TwistedProduct.extendInduction_mk]
    refine (T.sumOrbitMap_mk F g hw.le u h3).trans ?_
    refine congrArg (fun t ↦ Smash.mk t _) ?_
    refine Eq.trans ?_ (T.inducedSphereMap_mk f g hw.le u).symm
    rw [d.apply_eq _ hu]

end OrbitTube

end TopComb
