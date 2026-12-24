module

public import TopComb.EquivariantHomotopy.StableStem.SelfDegree
public import TopComb.EquivariantHomotopy.StableStem.SphereMaps
public import TopComb.EquivariantHomotopy.StableTheory.StableRange
public import TopComb.GCW.BorelCofibration
public import TopComb.GCW.HopfTheorem.Classification
public import TopComb.GCW.HopfTheorem.Pointed

/-!
# The equivariant Hopf theorem for self-maps of representation spheres

Let `G` be a finite group, `V` a real representation of `G` and `f : S^V → S^V` a pointed `G`-map.
For a subgroup `H` the fixed point set of `S^V` is the sphere `S^{V^H}`, and `f` has a degree
`deg f^H` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 156).

* `TopComb.onePointFixedHomeomorph`: the homeomorphism `S^{V^H} ≅ (S^V)^H`.
* `TopComb.sphereFixedDegree f H`: the degree `deg f^H`; its behaviour under composition, homotopies
  and conjugation.
* `TopComb.HasEvenGaps V`: `dim V^G ≥ 2`, and `dim V^K ≥ dim V^H + 2` if `V^H` is a proper subspace
  of `V^K`. Complex representations with `V^G ≠ 0` have this property
  (`TopComb.hasEvenGaps_of_complex`).
* `TopComb.sphereSelfMap_homotopic_iff`: for these `V`, two pointed self-maps `f`, `f'` of `S^V` are
  pointed `G`-homotopic if and only if `deg f^H = deg f'^H` for all `H`; this is the equivariant
  Hopf theorem (tom Dieck, II.(4.11)).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval TauCeti
open scoped Pointwise

namespace TopComb

/-- The `G`-map which underlies a pointed `G`-map. -/
abbrev PointedEquivariantMap.gMap {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {x₀ : X} {y₀ : Y}
    (f : PointedEquivariantMap G X Y x₀ y₀) : GMap G X Y :=
  ⟨f.1.toContinuousMap, f.1.map_smul⟩

/-- The two descriptions of pointed `G`-homotopies agree. -/
theorem isPointedGHomotopic_gMap_iff {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {x₀ : X} {y₀ : Y}
    {f f' : PointedEquivariantMap G X Y x₀ y₀} :
    IsPointedGHomotopic G x₀ y₀ f.gMap.1 f'.gMap.1 ↔ PointedEquivariantHomotopic f f' := by
  constructor
  · rintro ⟨F, hG, hb, h0, h1⟩
    exact ⟨⟨⟨F, h0, h1⟩, fun t g x ↦ hG g t x⟩, hb⟩
  · rintro ⟨F, hb⟩
    exact ⟨F.toHomotopy.toContinuousMap, fun g t x ↦ F.map_smul t g x, hb, F.apply_zero,
      F.apply_one⟩

/-- A representation of a finite-dimensional real vector space acts by continuous maps. -/
theorem continuousConstSMul_of_real {G : Type*} [Group G] (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] :
    ContinuousConstSMul G V :=
  ⟨fun g ↦ (DistribSMul.toLinearMap ℝ V g).continuous_of_finiteDimensional⟩

/-- A complex representation is a real representation. -/
theorem realSMulCommClass_of_complex {G : Type*} [Group G] (V : Type*) [AddCommGroup V]
    [Module ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] : SMulCommClass G ℝ V :=
  ⟨fun g r v ↦ smul_comm g (r : ℂ) v⟩

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]

/-! ### The fixed point sets of a representation sphere -/

/-- The map `S^{V^H} → (S^V)^H` given by the inclusion `V^H ⊆ V`. -/
def fixedSphereFun (H : Subgroup G) (z : OnePoint (repFixed V H)) :
    MulAction.fixedPoints H (OnePoint V) :=
  ⟨OnePoint.map Subtype.val z, fun h ↦ by
    cases z with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (v.2 h h.2)⟩

theorem continuous_fixedSphereFun (H : Subgroup G) :
    Continuous (fixedSphereFun (V := V) H) := by
  refine Continuous.subtype_mk (OnePoint.continuous_map continuous_subtype_val ?_) _
  rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
  exact (repFixed V H).isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.tendsto_cocompact

omit [FiniteDimensional ℝ V] in
theorem bijective_fixedSphereFun (H : Subgroup G) :
    Function.Bijective (fixedSphereFun (V := V) H) := by
  refine ⟨fun z w h ↦ Option.map_injective Subtype.val_injective (congrArg Subtype.val h), ?_⟩
  rintro ⟨z, hz⟩
  cases z with
  | infty => exact ⟨∞, rfl⟩
  | coe v => exact ⟨((⟨v, fun g hg ↦ OnePoint.coe_injective (hz ⟨g, hg⟩)⟩ : repFixed V H) :
      OnePoint (repFixed V H)), rfl⟩

/-- **The fixed point set** `(S^V)^H` is the sphere `S^{V^H}`. -/
def onePointFixedHomeomorph (H : Subgroup G) :
    OnePoint (repFixed V H) ≃ₜ MulAction.fixedPoints H (OnePoint V) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_fixedSphereFun H))
    (continuous_fixedSphereFun H)

theorem nonempty_orientation_fixedPoints {H : Subgroup G} (h : 2 ≤ finrank ℝ (repFixed V H)) :
    Nonempty (CohomologyOrientation (MulAction.fixedPoints H (OnePoint V))
      (finrank ℝ (repFixed V H))) :=
  (nonempty_orientation_onePoint h).map fun o ↦ o.congr (onePointFixedHomeomorph H)

/-! ### The degrees of the fixed point maps -/

/-- **The degree** `deg f^H` of the map `f^H : S^{V^H} → S^{V^H}` of a pointed `G`-map
`f : S^V → S^V`. It is used for `dim V^H ≥ 2`. -/
def sphereFixedDegree (f : SphereSelfMap G V) (H : Subgroup G) : ℤ :=
  selfMapDegree (finrank ℝ (repFixed V H)) (f.gMap.fixed H)

theorem sphereFixedDegree_id {H : Subgroup G} (h : 2 ≤ finrank ℝ (repFixed V H)) :
    sphereFixedDegree (.id G ∞ : SphereSelfMap G V) H = 1 :=
  selfMapDegree_id (nonempty_orientation_fixedPoints h)

omit [FiniteDimensional ℝ V] in
theorem sphereFixedDegree_comp (f g : SphereSelfMap G V) (H : Subgroup G) :
    sphereFixedDegree (f.comp g) H = sphereFixedDegree f H * sphereFixedDegree g H := by
  have h : (f.comp g).gMap.fixed H = (f.gMap.fixed H).comp (g.gMap.fixed H) := rfl
  rw [sphereFixedDegree, h, selfMapDegree_comp, sphereFixedDegree, sphereFixedDegree]

omit [FiniteDimensional ℝ V] in
/-- Homotopic maps have the same degrees. -/
theorem sphereFixedDegree_eq_of_homotopic {f g : SphereSelfMap G V}
    (h : PointedEquivariantHomotopic f g) (H : Subgroup G) :
    sphereFixedDegree f H = sphereFixedDegree g H := by
  obtain ⟨K, -⟩ := h
  exact selfMapDegree_eq_of_homotopic ⟨{
    toFun := fun p ↦ ⟨K (p.1, p.2.1), fun k ↦
      (K.map_smul p.1 (k : G) p.2.1).symm.trans (congrArg (fun x ↦ K (p.1, x)) (p.2.2 k))⟩
    continuous_toFun := (K.continuous.comp (by fun_prop)).subtype_mk _
    map_zero_left := fun x ↦ Subtype.ext (K.apply_zero x.1)
    map_one_left := fun x ↦ Subtype.ext (K.apply_one x.1) }⟩

omit [FiniteDimensional ℝ V] in
theorem sphereFixedDegree_const {H : Subgroup G} (h : 0 < finrank ℝ (repFixed V H)) :
    sphereFixedDegree (.const ∞ onePoint_smul_infty : SphereSelfMap G V) H = 0 := by
  have h1 : (.const ∞ onePoint_smul_infty : SphereSelfMap G V).gMap.fixed H =
      ContinuousMap.const _ ⟨∞, fun _ ↦ rfl⟩ := rfl
  rw [sphereFixedDegree, h1, selfMapDegree_const h]

/-- Translation by `g` is an isomorphism `V^H ≅ V^{gHg⁻¹}`. -/
def repFixedConj (g : G) {H L : Subgroup G} (h : ∀ k, k ∈ H ↔ g * k * g⁻¹ ∈ L) :
    repFixed V H ≃ₗ[ℝ] repFixed V L where
  toFun v := ⟨g • v.1, fun l hl ↦ by
    have h1 : g⁻¹ * l * g ∈ H := (h _).2 (by simpa [mul_assoc] using hl)
    have h2 : l • g • v.1 = g • ((g⁻¹ * l * g) • v.1) := by
      rw [smul_smul, smul_smul]
      congr 1
      group
    rw [h2, v.2 _ h1]⟩
  invFun v := ⟨g⁻¹ • v.1, fun k hk ↦ by
    have h2 : k • g⁻¹ • v.1 = g⁻¹ • ((g * k * g⁻¹) • v.1) := by
      rw [smul_smul, smul_smul]
      congr 1
      group
    rw [h2, v.2 _ ((h k).1 hk)]⟩
  map_add' _ _ := Subtype.ext (smul_add g _ _)
  map_smul' c _ := Subtype.ext (smul_comm g c _)
  left_inv _ := Subtype.ext (inv_smul_smul g _)
  right_inv _ := Subtype.ext (smul_inv_smul g _)

/-- The degree `deg f^H` depends only on the conjugacy class of `H`. -/
theorem sphereFixedDegree_eq_of_isConjugate (f : SphereSelfMap G V) {H L : Subgroup G}
    (h : Subgroup.IsConjugate H L) : sphereFixedDegree f H = sphereFixedDegree f L := by
  have := continuousConstSMul_of_real (G := G) V
  obtain ⟨g, rfl⟩ := h
  have hc : ContinuousConstSMul G (OnePoint V) := ⟨fun k ↦
    (Homeomorph.smul k : V ≃ₜ V).onePointCongr.continuous⟩
  have hk : ∀ k, k ∈ H ↔ g * k * g⁻¹ ∈ MulAut.conj g • H := fun k ↦
    (Subgroup.smul_mem_pointwise_smul_iff (a := MulAut.conj g) (S := H) (x := k)).symm
  let e : MulAction.fixedPoints H (OnePoint V) ≃ₜ
      MulAction.fixedPoints (MulAut.conj g • H : Subgroup G) (OnePoint V) :=
    (Homeomorph.smul g).subtype fun x ↦ by
      constructor
      · rintro hx ⟨l, hl⟩
        have h1 : g⁻¹ * l * g ∈ H := (hk _).2 (by simpa [mul_assoc] using hl)
        have h2 : l • g • x = g • ((g⁻¹ * l * g) • x) := by
          rw [smul_smul, smul_smul]
          congr 1
          group
        exact h2.trans (congrArg (g • ·) (hx ⟨_, h1⟩))
      · rintro hx ⟨k, hk'⟩
        have h2 : k • x = g⁻¹ • ((g * k * g⁻¹) • g • x) := by
          rw [smul_smul, smul_smul]
          congr 1
          group
        exact h2.trans ((congrArg (g⁻¹ • ·) (hx ⟨_, (hk k).1 hk'⟩)).trans (inv_smul_smul g x))
  rw [sphereFixedDegree, sphereFixedDegree, ← (repFixedConj (V := V) g hk).finrank_eq]
  exact selfMapDegree_eq_of_semiconj e fun x ↦ Subtype.ext (f.1.map_smul g x).symm

/-! ### Dimensions of fixed spaces -/

variable (G V) in
/-- The dimension condition on a real representation `V` under which the equivariant Hopf theorem is
used for self-maps of `S^V`: the space `V^G` has dimension at least `2`, and `dim V^H + 2 ≤ dim V^K`
if `V^H` is a proper subspace of `V^K`. -/
structure HasEvenGaps : Prop where
  two_le : 2 ≤ finrank ℝ (repFixed V (⊤ : Subgroup G))
  add_two_le : ∀ H K : Subgroup G, repFixed V H < repFixed V K →
    finrank ℝ (repFixed V H) + 2 ≤ finrank ℝ (repFixed V K)

omit [FiniteDimensional ℝ V] in
theorem HasEvenGaps.two_le_finrank [FiniteDimensional ℝ V] (h : HasEvenGaps G V)
    (H : Subgroup G) : 2 ≤ finrank ℝ (repFixed V H) :=
  h.two_le.trans (Submodule.finrank_mono (repFixed_anti le_top))

section Complex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [DistribMulAction G E]
  [SMulCommClass G ℂ E]

attribute [local instance] realSMulCommClass_of_complex

/-- The fixed spaces of a complex representation have even real dimension. -/
theorem even_finrank_repFixed (H : Subgroup G) : Even (finrank ℝ (repFixed E H)) := by
  let F : Submodule ℂ E :=
    { carrier := {v | ∀ g ∈ H, g • v = v}
      add_mem' := fun hv hw g hg ↦ (smul_add g _ _).trans (congrArg₂ (· + ·) (hv g hg) (hw g hg))
      zero_mem' := fun g _ ↦ smul_zero g
      smul_mem' := fun c v hv g hg ↦ (smul_comm g c v).trans (congrArg (c • ·) (hv g hg)) }
  let e : repFixed E H ≃ₗ[ℝ] F :=
    { toFun := fun v ↦ ⟨v.1, v.2⟩
      invFun := fun v ↦ ⟨v.1, v.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, finrank_real_of_complex]
  exact even_two_mul _

/-- A complex representation `E` with `E^G ≠ 0` satisfies the dimension condition. -/
theorem hasEvenGaps_of_complex [FiniteDimensional ℂ E]
    (h : 0 < finrank ℝ (repFixed E (⊤ : Subgroup G))) : HasEvenGaps G E where
  two_le := by
    obtain ⟨k, hk⟩ := even_finrank_repFixed (E := E) (⊤ : Subgroup G)
    omega
  add_two_le H K hHK := by
    have h1 := Submodule.finrank_lt_finrank_of_lt hHK
    obtain ⟨k, hk⟩ := even_finrank_repFixed (E := E) H
    obtain ⟨l, hl⟩ := even_finrank_repFixed (E := E) K
    omega

end Complex

/-! ### The assumptions of the equivariant Hopf theorem -/

section Hopf

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G] [ContinuousConstSMul G V]

variable (G V) in
/-- **The sphere `S^V` is a `G`-complex** in which a point `x` lies in the skeleton of dimension
`dim V^{G_x}`. -/
theorem exists_gcwComplex_onePoint :
    ∃ K : RelGCWComplex.{0, 0} G (univ : Set (OnePoint V)) ∅, ∀ x : OnePoint V,
      x ∈ K.skeletonLT (finrank ℝ (repFixed V (MulAction.stabilizer G x)) + 1) := by
  have : ContinuousSMul G (RepSphere.sphere G V) := continuousSMul_of_discreteTopology G _
  obtain ⟨K, hK⟩ := RepSphere.exists_relGCWComplex_of_isClosed G V (D := ∅) isClosed_empty
    (fun _ _ h ↦ absurd h (notMem_empty _)) fun _ _ h ↦ absurd h (notMem_empty _)
  have he := RepSphere.homeomorph_smul (G := G) (V := V)
  let K' := (K.preimageHomeomorph (RepSphere.homeomorph G V) he).copy (C' := univ) (D' := ∅)
    preimage_univ.symm preimage_empty.symm
  refine ⟨K', fun x ↦ ?_⟩
  have hst : MulAction.stabilizer G (RepSphere.homeomorph G V x) = MulAction.stabilizer G x := by
    ext g
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← he,
      (RepSphere.homeomorph G V).injective.eq_iff]
  obtain ⟨m, hm⟩ : ∃ m, x ∈ K'.skeletonLT m :=
    mem_iUnion.1 (K'.iUnion_skeletonLT.symm.subset (mem_univ x))
  rcases K'.mem_base_or_exists_mem_openCell hm with h | ⟨n, -, j, hj⟩
  · exact absurd h (notMem_empty x)
  · have h1 : x ∈ K'.skeletonLT (n + 1) := K'.openCell_subset_skeletonLT n j hj
    have h2 : x ∉ K'.skeletonLT n := fun h ↦
      disjoint_left.1 (K'.disjoint_openCell_skeletonLT le_rfl j) hj h
    have h3 := (hK n _ h1 h2).1
    rw [hst] at h3
    exact K'.skeletonLT_mono (Nat.succ_le_succ h3) h1

instance : ContinuousSMul G (OnePoint V) :=
  have : ContinuousSMul G V := continuousSMul_of_discreteTopology G V
  inferInstance

variable (G V) in
/-- The dimension function `H ↦ dim V^H` of a representation. -/
def sphereFixedDim (H : Subgroup G) : ℕ := finrank ℝ (repFixed V H)

/-- **The assumptions (4.10) of the equivariant Hopf theorem** hold for `X = Y = S^V`. -/
theorem hopfAssumptions_onePoint (hV : HasEvenGaps G V)
    {K : RelGCWComplex.{0, 0} G (univ : Set (OnePoint V)) ∅} (hK : ∀ x : OnePoint V,
      x ∈ K.skeletonLT (finrank ℝ (repFixed V (MulAction.stabilizer G x)) + 1)) :
    HopfAssumptions K (OnePoint V) (sphereFixedDim G V) where
  dim_le H _ x hx := K.skeletonLT_mono (Nat.succ_le_succ (Submodule.finrank_mono
    (repFixed_anti fun g hg ↦ hx ⟨g, hg⟩))) (hK x)
  nonempty _ _ := ⟨⟨∞, fun _ ↦ rfl⟩⟩
  connected H _ k hk y := by
    have h2 := hV.two_le_finrank H
    obtain ⟨m, hm⟩ : ∃ m, finrank ℝ (repFixed V H) = m + 2 := ⟨_, (Nat.sub_add_cancel h2).symm⟩
    have h1 := subsingleton_homotopyGroup_onePoint hm (hk.trans_eq hm)
      ((onePointFixedHomeomorph H).symm y)
    exact (HomotopyGroup.homeomorphEquiv (N := Fin k)
      (onePointFixedHomeomorph (V := V) H).symm y).subsingleton_congr.2 h1
  cohomology H _ _ := nonempty_orientation_fixedPoints (hV.two_le_finrank H)
  homotopy_equiv H _ m hm y := by
    have h2 := hV.two_le_finrank H
    change finrank ℝ (repFixed V H) = m + 1 at hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact (nonempty_homotopyGroup_onePoint_mulEquiv hm ((onePointFixedHomeomorph H).symm y)).map
      (HomotopyGroup.homeomorphMulEquivOfEq (onePointFixedHomeomorph (V := V) H).symm rfl).trans
  behaviour _ _ _ := ⟨LinearEquiv.refl ℤ _, fun _ _ ↦ rfl⟩

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [ContinuousConstSMul G V] in
/-- All isotropy groups of `S^V` occur in the equivariant Hopf theorem. -/
theorem mem_hopfSupport_onePoint (hV : HasEvenGaps G V) {H : Subgroup G}
    (hH : H ∈ isotropyTypes G (OnePoint V)) :
    H ∈ hopfSupport (OnePoint V) (OnePoint V) (sphereFixedDim G V) := by
  have h2 := hV.two_le_finrank H
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ (repFixed V H) = m + 2 := ⟨_, (Nat.sub_add_cancel h2).symm⟩
  refine ⟨hH, onePointFixedHomeomorph H ∞, ?_⟩
  obtain ⟨i⟩ := nonempty_homotopyGroup_onePoint_mulEquiv hm ∞
  rw [show sphereFixedDim G V H = m + 2 from hm]
  exact ((HomotopyGroup.homeomorphMulEquivOfEq (N := Fin (m + 2))
    (onePointFixedHomeomorph (V := V) H) rfl).symm.trans i).toEquiv.nontrivial

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousConstSMul G V] [Finite G]
  [FiniteDimensional ℝ V] in
/-- The dimension of a fixed space decreases by at least `2` above an isotropy group. -/
theorem HasEvenGaps.finrank_add_two_le (hV : HasEvenGaps G V) {H L : Subgroup G}
    (hH : H ∈ isotropyTypes G (OnePoint V)) (hL : H < L) :
    finrank ℝ (repFixed V L) + 2 ≤ finrank ℝ (repFixed V H) := by
  refine hV.add_two_le L H (lt_of_le_of_ne (repFixed_anti hL.le) fun he ↦ ?_)
  obtain ⟨x, rfl⟩ := hH
  cases x with
  | infty => exact hL.not_ge ((le_top : L ≤ ⊤).trans (stabilizer_onePoint_infty (G := G)).ge)
  | coe v =>
    have h1 : v ∈ repFixed V L := he.ge fun g hg ↦ OnePoint.coe_injective hg
    exact hL.not_ge fun g hg ↦ congrArg OnePoint.some (h1 g hg)

omit [ContinuousConstSMul G V] [TopologicalSpace G] [DiscreteTopology G] [Finite G] in
/-- Orientations of the spheres `S^{V^H}`, the same for source and target, exist, and the degrees
of the equivariant Hopf theorem are the degrees `deg f^H`. -/
theorem exists_hopfOrientation_onePoint (hV : HasEvenGaps G V) :
    ∃ O : HopfOrientation G (OnePoint V) (OnePoint V) (sphereFixedDim G V), ∀ (H : Subgroup G)
      (hH : H ∈ hopfSupport (OnePoint V) (OnePoint V) (sphereFixedDim G V))
      (h0 : 0 < sphereFixedDim G V H)
      (f : SphereSelfMap G V), O.degree hH h0 f.gMap = sphereFixedDegree f H := by
  let o := fun H : Subgroup G ↦
    Classical.choice (nonempty_orientation_fixedPoints (hV.two_le_finrank H))
  exact ⟨⟨fun H _ _ ↦ o H, fun H _ _ ↦ o H⟩, fun H _ _ f ↦ (selfMapDegree_eq (o H) _).symm⟩

end Hopf

/-- **The equivariant Hopf theorem for self-maps of `S^V`** (tom Dieck, *Transformation Groups*,
II.(4.11), p. 126). Let `G` be a finite group and let `V` satisfy the dimension condition, for
instance a complex representation with `V^G ≠ 0`. Two pointed `G`-maps `f, f' : S^V → S^V` are
pointed `G`-homotopic if and only if `deg f^H = deg f'^H` for all subgroups `H`. -/
theorem sphereSelfMap_homotopic_iff [Finite G] (hV : HasEvenGaps G V) (f f' : SphereSelfMap G V) :
    PointedEquivariantHomotopic f f' ↔
      ∀ H : Subgroup G, sphereFixedDegree f H = sphereFixedDegree f' H := by
  refine ⟨sphereFixedDegree_eq_of_homotopic, fun h ↦ ?_⟩
  have := continuousConstSMul_of_real (G := G) V
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨K, hK⟩ := exists_gcwComplex_onePoint G V
  obtain ⟨O, hO⟩ := exists_hopfOrientation_onePoint hV
  have h1 : IsGHomotopic G f.gMap.1 f'.gMap.1 :=
    ((hopfAssumptions_onePoint hV hK).isGHomotopic_iff O (fun H hH ↦ by
      refine ⟨zero_lt_two.trans_le (hV.two_le_finrank H), fun x hx ↦ ?_⟩
      have h2 : H < MulAction.stabilizer G x :=
        lt_of_le_of_ne (fun g hg ↦ hx.1 ⟨g, hg⟩) (Ne.symm hx.2)
      have h3 := hV.finrank_add_two_le hH.1 h2
      have h4 : finrank ℝ (repFixed V (MulAction.stabilizer G x)) + 1 ≤
          sphereFixedDim G V H - 1 := by
        rw [sphereFixedDim]
        omega
      exact K.skeletonLT_mono h4 (hK x)) (fun H _ h1 ↦ by
        have h2 := hV.two_le_finrank H
        change finrank ℝ (repFixed V H) = 1 at h1
        omega) f.gMap f'.gMap).2 fun H hH ↦ by rw [hO, hO, h]
  obtain ⟨K₀, -⟩ := RepSphere.exists_pointedGCWComplex_onePoint G V
  have : SimplyConnectedSpace (MulAction.fixedPoints G (OnePoint V)) := by
    have h2 := simplyConnectedSpace_onePoint hV.two_le
    let e : MulAction.fixedPoints (⊤ : Subgroup G) (OnePoint V) ≃ₜ
        MulAction.fixedPoints G (OnePoint V) :=
      (Homeomorph.refl _).subtype fun x ↦ ⟨fun hx g ↦ hx ⟨g, trivial⟩, fun hx g ↦ hx g⟩
    exact ((onePointFixedHomeomorph ⊤).trans e).symm.toHomotopyEquiv.simplyConnectedSpace
  exact isPointedGHomotopic_gMap_iff.1
    (h1.isPointedGHomotopic K₀.isGCofibration f.2 f'.2)

end TopComb
