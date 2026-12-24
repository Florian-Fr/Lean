module

public import TopComb.EquivariantHomotopy.StableStemSplittingLie.OrbitSplitting

/-!
# The class of a point and conjugate subgroups

Let `G` be a compact Lie group, `H` a closed subgroup, `Y` a pointed `G`-space and `y ∈ Y^H`. The
class of `y` in `ω₀ᴳ(S⁰; Y)` is defined with the transfer of the orbit `G/H`
(`TopComb.StableClassesOver.orbitPointClass`). For `g ∈ G` it is equal to the class of the point
`g y`, which is fixed by `g H g⁻¹` (`TopComb.StableClassesOver.orbitPointClass_conj`). The proof
compares the maps which belong to tubular neighbourhoods of the orbit `G v = G (g v)`, where `v` is
a point with isotropy group `H`: the normal representation of the orbit at `g v` is obtained from
the one at `v` by means of `g`.

Hence the elements `x(f)` of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, Exercise 7 of
II.(8.13), p. 160, depend only on the isomorphism class of the map `f : G/H → X`.
-/

@[expose] public section

noncomputable section

open Set Topology Function Manifold Module TauCeti TauCeti.Lie

open scoped ContDiff Manifold

universe u v

namespace TopComb

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### The tangent space at another point of the orbit -/

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G] [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]

/-- The differential of the orbit map of `g v` is obtained from the one of `v` by `g`. -/
theorem orbitDifferential_smul (g : G) (v : V) (X : LeftInvariantDerivation I G) :
    orbitDifferential I (g • v) (Ad (I := I) g X) = g • orbitDifferential I v X := by
  refine (hasDerivAt_orbitDifferential I (g • v) _).unique ?_
  have h1 := (actionHom G V g).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_orbitDifferential I v X)
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  change lieExp (I := I) (t • Ad (I := I) g X) • g • v = g • lieExp (I := I) (t • X) • v
  rw [← map_smul, ← conj_lieExp, mul_smul, mul_smul, inv_smul_smul]

/-- The tangent space of the orbit at `g v` is the image under `g` of the tangent space at `v`. -/
theorem mem_range_orbitDifferential_smul (g : G) (v w : V) :
    g • w ∈ LinearMap.range (orbitDifferential (G := G) I (g • v)) ↔
      w ∈ LinearMap.range (orbitDifferential (G := G) I v) := by
  have h (g : G) (v w : V) (hw : w ∈ LinearMap.range (orbitDifferential (G := G) I v)) :
      g • w ∈ LinearMap.range (orbitDifferential (G := G) I (g • v)) := by
    obtain ⟨X, rfl⟩ := hw
    exact ⟨_, orbitDifferential_smul I g v X⟩
  refine ⟨fun hw ↦ ?_, h g v w⟩
  have := h g⁻¹ _ _ hw
  rwa [inv_smul_smul, inv_smul_smul] at this

end Tangent

/-! ### Conjugate tubular neighbourhoods -/

section Tubes

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H H' : Subgroup G} [CompactSpace H] [CompactSpace H'] {L L' : Type*}
  [NormedAddCommGroup L] [DistribMulAction H L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [NormedAddCommGroup L'] [DistribMulAction H' L'] [NormedSpace ℝ L'] [FiniteDimensional ℝ L']
  {s : LocalSection H L} {s' : LocalSection H' L'}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [ContinuousSMul G V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction H W] [SMulCommClass H ℝ W]
  [DistribMulAction H' W] [SMulCommClass H' ℝ W]
  {X Y : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [DistribMulAction G U] [ContinuousSMul G U]

/-- Let `T` and `T'` be tubular neighbourhoods of the orbit of `v` for the subgroups `H` and
`H' = g H g⁻¹`, with the points `v` and `g v` and the slices `v + w` and `g (v + w)`. The maps of
the transfer for an `H`-map `f` and the `H'`-map `z ↦ g f(g⁻¹ z)` are equal. -/
theorem OrbitTube.orbitMap_conj (T : OrbitTube s V W) (T' : OrbitTube s' V W) (g : G)
    (hp : T'.point = g • T.point) (hT : ∀ w, T'.sum (0, w) = g • T.sum (0, w))
    (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
      (RepSuspension H U (resFix H hy₀)) Smash.base Smash.base)
    (f' : PointedEquivariantMap H' (RepSuspension H' U (resFix H' hx₀))
      (RepSuspension H' U (resFix H' hy₀)) Smash.base Smash.base)
    (hf : ∀ z : RepSuspension G U hx₀, (ofRes H' hy₀ U).1 (f'.1 ((toRes H' hx₀ U).1 (g • z))) =
      g • (ofRes H hy₀ U).1 (f.1 ((toRes H hx₀ U).1 z))) :
    T'.orbitMap hx₀ hy₀ f' = T.orbitMap hx₀ hy₀ f := by
  have hs : ∀ w, T'.slice w = g • T.slice w := fun w ↦ by rw [slice, slice, hp, hT, smul_add]
  refine Smash.map_ext fun a z ↦ ?_
  rcases T.tube_cases (B := X) a with ⟨k, w, hw, rfl⟩ | ⟨h, -⟩
  · refine Eq.trans ?_ (T.orbitMap_mk hx₀ hy₀ f k hw.le z).symm
    have h1 : k • T.slice w = (k * g⁻¹) • T'.slice w := by
      rw [hs, mul_smul, inv_smul_smul]
    rw [h1]
    refine (T'.orbitMap_mk hx₀ hy₀ f' (k * g⁻¹) hw.le z).trans ?_
    have h2 : (k * g⁻¹)⁻¹ • z = g • k⁻¹ • z := by rw [mul_inv_rev, inv_inv, mul_smul]
    rw [h2, hf, ← mul_smul (k * g⁻¹) g, inv_mul_cancel_right]
    refine congrArg (fun b ↦ Smash.mk b _) ?_
    cases ballExpand w with
    | infty => rfl
    | coe w =>
      refine congrArg (fun v : V ↦ (v : OnePoint V)) ?_
      change (k * g⁻¹) • T'.sum (0, w) = k • T.sum (0, w)
      rw [hT, mul_smul, inv_smul_smul]
  · refine (T'.orbitMap_of_forall_ne hx₀ hy₀ f' (fun k w hw ↦ ?_) z).trans
      (T.orbitMap_of_forall_ne hx₀ hy₀ f h z).symm
    rw [hs, ← mul_smul]
    exact h _ w hw

end Tubes

/-! ### The class of a point -/

namespace StableClassesOver

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {I : ModelWithCorners ℝ E M}
  {I' : ModelWithCorners ℝ E' M'} [I.Boundaryless] [I'.Boundaryless]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [ChartedSpace M' G] [LieGroup I' ∞ G] [T2Space G] [CompactSpace G]
  {H H' : Subgroup G} [CompactSpace H] [CompactSpace H'] {hH : IsClosed (H : Set G)}
  {hH' : IsClosed (H' : Set G)} {L L' : Type*}
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction H L]
  [SMulCommClass H ℝ L] {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H}
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [FiniteDimensional ℝ L'] [DistribMulAction H' L']
  [SMulCommClass H' ℝ L'] {θ' : L' ≃ₗ[ℝ] Subgroup.QuotientModelSpace I' H'}
  (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l)
  (hL' : ∀ (h : H') (l : L'), ‖h • l‖ = ‖l‖)
  (hθ' : letI := cosetIsotropyAction I' hH'; ∀ (h : H') l, θ' (h • l) = h • θ' l)
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀)

/-- The class of `y` and the class of `g y` are equal if there are tubular neighbourhoods as in
`TopComb.OrbitTube.orbitMap_conj`. -/
theorem orbitPointClass_eq_of_tubes (g : G) (y : Y) (hy : ∀ h : H, h • y = y)
    (hy' : ∀ h : H', h • g • y = g • y) {s : LocalSection H L} (hs : IsTangentSection I hH θ s)
    {s' : LocalSection H' L'} (hs' : IsTangentSection I' hH' θ' s') {V : ComplexRep G}
    (hV : V ∈ AdmissibleReps.continuous G) [ContinuousSMul G V] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction H W]
    [SMulCommClass H ℝ W] [DistribMulAction H' W] [SMulCommClass H' ℝ W] (T : OrbitTube s V W)
    (T' : OrbitTube s' V W) (hp : T'.point = g • T.point)
    (hT : ∀ w, T'.sum (0, w) = g • T.sum (0, w)) :
    orbitPointClass.{u} hL' hθ' hy₀ (g • y) hy' = orbitPointClass.{u} hL hθ hy₀ y hy := by
  let U := ComplexRep.line G
  have hU : U ∈ AdmissibleReps.continuous G := AdmissibleReps.line_mem
  have : ContinuousSMul G U := AdmissibleReps.mem_continuous_iff.1 hU
  have hx := ZeroSphere.fix.{u} G
  let f : PointedEquivariantMap H (RepSuspension H U (resFix H hx))
      (RepSuspension H U (resFix H hy₀)) Smash.base Smash.base :=
    repSmashMap (resFix H hx) (resFix H hy₀) U (ZeroSphere.toPoint (resFix H hy₀) y hy)
  let f' : PointedEquivariantMap H' (RepSuspension H' U (resFix H' hx))
      (RepSuspension H' U (resFix H' hy₀)) Smash.base Smash.base :=
    repSmashMap (resFix H' hx) (resFix H' hy₀) U (ZeroSphere.toPoint (resFix H' hy₀) (g • y) hy')
  have h1 := T.orbitMap_conj (hx₀ := hx) (hy₀ := hy₀) T' g hp hT f f' fun z ↦ by
    induction z using RepSuspension.induction with
    | hbase => rfl
    | hmk u t =>
      rcases t with t | t
      · rfl
      · refine congrArg (Smash.mk ((g • u : U) : OnePoint U)) ?_
        exact (hy₀ g).symm
  have h2 := orbitTransferLie_stableClassOver (hx₀ := hx) (hy₀ := hy₀) hL hθ hs hV T hU f
  have h2' := orbitTransferLie_stableClassOver (hx₀ := hx) (hy₀ := hy₀) hL' hθ' hs' hV T' hU f'
  rw [h1] at h2'
  refine Eq.trans (Eq.trans ?_ h2') (h2.symm.trans ?_)
  · exact congrArg (orbitTransferLie hL' hθ') (stableClassOver_mk_repSmashMap _ _).symm
  · exact congrArg (orbitTransferLie hL hθ) (stableClassOver_mk_repSmashMap _ _)

/-- **The class of a point and conjugation**: for `y ∈ Y^H` and `g ∈ G` the class of `y`, which is
defined with the transfer of `G/H`, is the class of `g y`, which is defined with the transfer of
`G/H'`, `H' = g H g⁻¹`. In particular the class of `y` does not depend on the smooth structure of
the compact Lie group `G` and on the choice of the tangent representation. -/
theorem orbitPointClass_conj (g : G) (hg : ∀ k : G, k ∈ H' ↔ g⁻¹ * k * g ∈ H) (y : Y)
    (hy : ∀ h : H, h • y = y) (hy' : ∀ h : H', h • g • y = g • y) :
    orbitPointClass.{u} hL' hθ' hy₀ (g • y) hy' = orbitPointClass.{u} hL hθ hy₀ y hy := by
  obtain ⟨ι, hι⟩ := exists_isTangentLift θ hθ
  obtain ⟨ι', hι'⟩ := exists_isTangentLift θ' hθ'
  obtain ⟨V, hV, v, hv⟩ := exists_complexRep_isotropy I hH
  have := V.smulCommClass_real
  have : ContinuousSMul G V := AdmissibleReps.mem_continuous_iff.1 hV
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨W, _, _, _, _, _, hW, j, hj, hjH, hjc⟩ :=
    exists_normal_representation (V := V) hι.map_smul hv
  -- the action of `H'` on `W`
  let c : H' →* H :=
    { toFun := fun k ↦ ⟨g⁻¹ * k * g, (hg k).1 k.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun k k' ↦ Subtype.ext (by simp [mul_assoc]) }
  let _ : DistribMulAction H' W := DistribMulAction.compHom W c
  have : SMulCommClass H' ℝ W := ⟨fun k r w ↦ smul_comm (c k) r w⟩
  have hv' : ∀ k : G, k • g • v = g • v ↔ k ∈ H' := fun k ↦ by
    rw [hg, ← hv, mul_smul, mul_smul, inv_smul_eq_iff]
  let j' : W →ₗ[ℝ] V := (DistribSMul.toLinearMap ℝ V g).comp j
  have hj' : Injective j' := (MulAction.injective g).comp hj
  have hjH' : ∀ (k : H') w, j' (k • w) = (k : G) • j' w := fun k w ↦ by
    refine (congrArg (g • ·) (hjH (c k) w)).trans ?_
    change g • (g⁻¹ * k * g) • j w = (k : G) • g • j w
    rw [mul_assoc, mul_smul, smul_inv_smul, mul_smul]
  have hjc' : IsCompl (LinearMap.range (orbitDifferential I' (g • v) ∘ₗ ι'))
      (LinearMap.range j') := by
    rw [range_orbitDifferential_comp I' hv' hι'.isCompl.2, range_orbitDifferential_eq I' I]
    rw [range_orbitDifferential_comp I hv hι.isCompl.2] at hjc
    let e : V ≃ₗ[ℝ] V := DistribMulAction.toLinearEquiv ℝ V g
    have h1 := (Submodule.orderIsoMapComap e).isCompl hjc
    have h2 : (LinearMap.range (orbitDifferential (G := G) I v)).map (e : V →ₗ[ℝ] V) =
        LinearMap.range (orbitDifferential (G := G) I (g • v)) := by
      ext w
      refine (Submodule.mem_map_equiv (e := e) _).trans ?_
      refine (mem_range_orbitDifferential_smul I g v (g⁻¹ • w)).symm.trans ?_
      rw [smul_inv_smul]
    have h3 : (LinearMap.range j).map (e : V →ₗ[ℝ] V) = LinearMap.range j' :=
      (LinearMap.range_comp j (e : V →ₗ[ℝ] V)).symm
    rw [← h2, ← h3]
    exact h1
  obtain ⟨r₀, hr₀, h⟩ := exists_orbitTube_lieExp hL hι.map_smul hι.isCompl.1 hι.isCompl.2 hv hW j hj
    hjH hjc
  obtain ⟨r₀', hr₀', h'⟩ := exists_orbitTube_lieExp hL' hι'.map_smul hι'.isCompl.1 hι'.isCompl.2
    hv' (fun k w ↦ hW (c k) w) j' hj' hjH' hjc'
  have hr : 0 < min r₀ r₀' := lt_min hr₀ hr₀'
  obtain ⟨s, hs, T, hT, hTs⟩ := h _ hr (min_le_left _ _)
  obtain ⟨s', hs', T', hT', hTs'⟩ := h' _ hr (min_le_right _ _)
  have hst : IsTangentSection I hH θ s := ⟨ι, hι, _, hr, hs⟩
  have hst' : IsTangentSection I' hH' θ' s' := ⟨ι', hι', _, hr, hs'⟩
  exact orbitPointClass_eq_of_tubes hL hθ hL' hθ' hy₀ g y hy hy' hst hst' hV T T'
    (hT'.trans (congrArg (g • ·) hT).symm) fun w ↦ by
      rw [hTs, hTs', map_zero, map_zero, map_zero, map_zero, zero_add, zero_add, smul_comm g]
      rfl

end StableClassesOver

end TopComb
