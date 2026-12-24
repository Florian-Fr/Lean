module

public import TopComb.EquivariantHomotopy.WirthmullerLie.UnstableMaps
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Wirthmüller map and the projection of the induced space

Let `H` be a closed subgroup of a compact group `G` with a local section `s : L → G`, let `V` be a
representation of `G` with a tube around an orbit `G/H`, `V = L ⊕ W`, and let `Y` be a pointed
`H`-space. Let `p : G₊ ∧_H Y → S^L ∧ Y` be the projection (`TopComb.LocalSection.project`) and let
`wirthmullerMap f : S^V ∧ Z → S^V ∧ (G₊ ∧_H Y)` be the pointed `G`-map of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, (6.13), for a pointed `H`-map `f : Z → S^L ∧ Y`
(`TopComb.OrbitTube.wirthmullerMap`). We show:

* `TopComb.OrbitTube.project_wirthmullerMap_homotopic`: the composite of `wirthmullerMap f` with
  `id ∧ p` is `H`-homotopic to `id ∧ (-1) f`, where `-1` is the reflection of `S^L`. This is the
  computation in the proof of (6.14), p. 149.
* `TopComb.OrbitTube.wirthmullerMap_project_homotopic`: the pointed `G`-map `wirthmullerMap p` of
  `S^V ∧ (G₊ ∧_H Y)` to itself is `G`-homotopic to the involution
  `x ∧ [g, y] ↦ g(-1_L ⊕ 1_W)g⁻¹ x ∧ [g, y]` (`TopComb.OrbitTube.twist`).

By naturality `wirthmullerMap (p F) = wirthmullerMap p ∘ (id ∧ F)` for each pointed `G`-map
`F : Z → G₊ ∧_H Y`. The two statements therefore show that `F ↦ p F` is stably bijective, and that
the Wirthmüller map is the inverse up to the reflection of `S^L`.

Both homotopies replace the element `s(l)` by `s(t l)`, `0 ≤ t ≤ 1`, and use that the collapse
`s(l)(v + w) ↦ l / (1 - ‖l‖) + w / (1 - ‖w‖)` of `S^V` is homotopic to the identity
(`TopComb.OrbitTube.localCollapse_homotopic`). The first one uses in addition a rotation in `L ⊕ L`,
which connects the interchange of the summands with `(l, l') ↦ (l, -l')`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint unitInterval

namespace TopComb.OrbitTube

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G} {L : Type*}
  [NormedAddCommGroup L] [DistribMulAction H L] [NormedSpace ℝ L] {s : LocalSection H L}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction H W] (T : OrbitTube s V W)

/-! ### The rotation in `L ⊕ L` -/

section Rotation

/-- The reflection `(l, l') ↦ (cos θ l + sin θ l', sin θ l - cos θ l')` of `L ⊕ L`, as an
automorphism of `V ⊕ L = (L ⊕ W) ⊕ L`. -/
def reflect (θ : ℝ) : (V × L) ≃ₗ[ℝ] (V × L) :=
  LinearEquiv.ofInvolutive
    { toFun := fun p ↦ (T.sum (Real.cos θ • (T.sum.symm p.1).1 + Real.sin θ • p.2,
        (T.sum.symm p.1).2), Real.sin θ • (T.sum.symm p.1).1 - Real.cos θ • p.2)
      map_add' := fun p q ↦ by
        refine Prod.ext ?_ ?_
        · refine (congrArg T.sum (Prod.ext ?_ ?_)).trans (map_add T.sum _ _)
          · simp only [Prod.fst_add, Prod.snd_add, map_add]
            module
          · simp only [Prod.fst_add, Prod.snd_add, map_add]
        · simp only [Prod.fst_add, Prod.snd_add, map_add]
          module
      map_smul' := fun c p ↦ by
        refine Prod.ext ?_ ?_
        · refine (congrArg T.sum (Prod.ext ?_ ?_)).trans (map_smul T.sum c _)
          · simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
            module
          · simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
        · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply]
          module } fun p ↦ by
    have h := Real.sin_sq_add_cos_sq θ
    obtain ⟨x, l⟩ := p
    obtain ⟨⟨l', w⟩, rfl⟩ := T.sum.surjective x
    refine Prod.ext (congrArg T.sum (Prod.ext ?_ ?_)) ?_
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply]
      refine Eq.trans ?_ ((congrArg (· • l') h).trans (one_smul ℝ l'))
      module
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply]
      refine Eq.trans ?_ ((congrArg (· • l) h).trans (one_smul ℝ l))
      module

theorem reflect_apply (θ : ℝ) (l l' : L) (w : W) : T.reflect θ (T.sum (l, w), l') =
    (T.sum (Real.cos θ • l + Real.sin θ • l', w), Real.sin θ • l - Real.cos θ • l') := by
  change (T.sum (Real.cos θ • (T.sum.symm (T.sum (l, w))).1 + Real.sin θ • l',
    (T.sum.symm (T.sum (l, w))).2), Real.sin θ • (T.sum.symm (T.sum (l, w))).1 -
      Real.cos θ • l') = _
  rw [LinearEquiv.symm_apply_apply]

theorem reflect_smul [SMulCommClass H ℝ L] (θ : ℝ) (h : H) (p : V × L) :
    T.reflect θ (h • p) = h • T.reflect θ p := by
  obtain ⟨x, l'⟩ := p
  obtain ⟨⟨l, w⟩, rfl⟩ := T.sum.surjective x
  have h1 : h • (T.sum (l, w), l') = (T.sum (h • l, h • w), h • l') :=
    Prod.ext (T.sum_smul h (l, w)).symm rfl
  rw [h1, reflect_apply, reflect_apply]
  refine Prod.ext ?_ ?_
  · have h2 : (Real.cos θ • h • l + Real.sin θ • h • l', h • w) =
        h • (Real.cos θ • l + Real.sin θ • l', w) := by
      refine Prod.ext ?_ rfl
      change _ = h • (Real.cos θ • l + Real.sin θ • l')
      rw [smul_add, smul_comm h, smul_comm h]
    change T.sum _ = (h : G) • T.sum _
    rw [h2, T.sum_smul]
  · change _ = h • (Real.sin θ • l - Real.cos θ • l')
    rw [smul_sub, smul_comm h, smul_comm h]

theorem continuous_reflect [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] :
    Continuous fun p : ℝ × (V × L) ↦ T.reflect p.1 p.2 := by
  have : FiniteDimensional ℝ V := T.sum.finiteDimensional
  have h1 : Continuous T.sum := T.sum.toContinuousLinearEquiv.continuous
  have h2 : Continuous T.sum.symm := T.sum.symm.toContinuousLinearEquiv.continuous
  change Continuous fun p : ℝ × (V × L) ↦
    (T.sum (Real.cos p.1 • (T.sum.symm p.2.1).1 + Real.sin p.1 • p.2.2, (T.sum.symm p.2.1).2),
      Real.sin p.1 • (T.sum.symm p.2.1).1 - Real.cos p.1 • p.2.2)
  fun_prop

end Rotation

variable [FiniteDimensional ℝ L] [FiniteDimensional ℝ W]
  {Y : Type*} [TopologicalSpace Y] [MulAction H Y] {y₀ : Y} (hy₀ : ∀ h : H, h • y₀ = y₀)

section Exchange

variable [SMulCommClass H ℝ L]

/-- The pointed `H`-map of `S^V ∧ (S^L ∧ Y) ≅ S^{V ⊕ L} ∧ Y` given by the reflection with angle
`θ`. -/
def reflectSmash (θ : ℝ) : PointedEquivariantMap H (RepSuspension H V (suspBase L hy₀))
    (RepSuspension H V (suspBase L hy₀)) Smash.base Smash.base :=
  have : FiniteDimensional ℝ V := T.sum.finiteDimensional
  (assocInv hy₀).comp ((linSmashMap hy₀ (T.reflect θ) (T.reflect_smul θ)).comp (assocMap hy₀))

theorem reflectSmash_coe (θ : ℝ) (l l' : L) (w : W) (y : Y) :
    (T.reflectSmash hy₀ θ).1 (Smash.mk (T.sum (l, w) : OnePoint V)
      (Smash.mk (l' : OnePoint L) y)) =
      Smash.mk (T.sum (Real.cos θ • l + Real.sin θ • l', w) : OnePoint V)
        (Smash.mk ((Real.sin θ • l - Real.cos θ • l' : L) : OnePoint L) y) := by
  have : FiniteDimensional ℝ V := T.sum.finiteDimensional
  have h : (assocMap hy₀).1 ((T.reflectSmash hy₀ θ).1 (Smash.mk (T.sum (l, w) : OnePoint V)
      (Smash.mk (l' : OnePoint L) y))) = (assocMap hy₀).1 (Smash.mk
        (T.sum (Real.cos θ • l + Real.sin θ • l', w) : OnePoint V)
          (Smash.mk ((Real.sin θ • l - Real.cos θ • l' : L) : OnePoint L) y)) := by
    rw [assocMap_mk]
    refine (assocMap_assocInv hy₀ _).trans ?_
    refine (congrArg (linSmashMap hy₀ (T.reflect θ) (T.reflect_smul θ)).1
      (assocMap_mk hy₀ _ _ y)).trans ((linSmashMap_mk hy₀ _ _ _ y).trans ?_)
    exact congrArg (fun p : V × L ↦ (Smash.mk (p : OnePoint (V × L)) y :
      RepSuspension H (V × L) hy₀)) (T.reflect_apply θ l l' w)
  have h1 := congrArg (assocInv hy₀).1 h
  rwa [assocInv_assocMap, assocInv_assocMap] at h1

theorem reflectSmash_homotopic (θ θ' : ℝ) :
    PointedEquivariantHomotopic (T.reflectSmash hy₀ θ) (T.reflectSmash hy₀ θ') := by
  have : FiniteDimensional ℝ V := T.sum.finiteDimensional
  have h := linSmashMap_homotopic hy₀ (fun t : I ↦ T.reflect ((1 - (t : ℝ)) * θ + t * θ'))
    (T.continuous_reflect.comp (f := fun p : I × (V × L) ↦
      ((1 - (p.1 : ℝ)) * θ + p.1 * θ', p.2)) (by fun_prop)) fun t ↦ T.reflect_smul _
  have h0 : T.reflectSmash hy₀ θ = (assocInv hy₀).comp ((linSmashMap hy₀
      (T.reflect ((1 - ((0 : I) : ℝ)) * θ + ((0 : I) : ℝ) * θ')) (T.reflect_smul _)).comp
        (assocMap hy₀)) := by
    simp only [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    rfl
  have h1 : T.reflectSmash hy₀ θ' = (assocInv hy₀).comp ((linSmashMap hy₀
      (T.reflect ((1 - ((1 : I) : ℝ)) * θ + ((1 : I) : ℝ) * θ')) (T.reflect_smul _)).comp
        (assocMap hy₀)) := by
    simp only [Icc.coe_one, sub_self, one_mul, zero_mul, zero_add]
    rfl
  rw [h0, h1]
  exact (PointedEquivariantHomotopic.refl _).comp (h.comp (.refl _))

/-- The reflection with angle `π / 2` interchanges the two summands `L`. -/
theorem reflectSmash_pi_div_two (l l' : OnePoint L) (w : OnePoint W) (y : Y) :
    (T.reflectSmash hy₀ (Real.pi / 2)).1 (Smash.mk (sphereAdd T.sum (l, w)) (Smash.mk l' y)) =
      Smash.mk (sphereAdd T.sum (l', w)) (Smash.mk l y) := by
  have e1 : ∀ (a : OnePoint V), (Smash.mk a (Smash.mk ∞ y : RepSuspension H L hy₀) :
      RepSuspension H V (suspBase L hy₀)) = Smash.base := fun a ↦
    (congrArg (Smash.mk a) (Smash.mk_left y)).trans (Smash.mk_right a)
  have e2 : ∀ z : RepSuspension H L hy₀, (Smash.mk ∞ z : RepSuspension H V (suspBase L hy₀)) =
    Smash.base := Smash.mk_left
  cases w with
  | infty => rw [sphereAdd_infty_right, sphereAdd_infty_right, e2, e2, (T.reflectSmash hy₀ _).2]
  | coe w =>
    cases l with
    | infty => rw [sphereAdd_infty_left, e2, e1, (T.reflectSmash hy₀ _).2]
    | coe l =>
      cases l' with
      | infty => rw [sphereAdd_infty_left, e2, e1, (T.reflectSmash hy₀ _).2]
      | coe l' =>
        rw [sphereAdd_coe, sphereAdd_coe, reflectSmash_coe]
        simp

/-- The reflection with angle `0` is the reflection of the second summand. -/
theorem reflectSmash_zero :
    T.reflectSmash hy₀ 0 = repSmashMap (suspBase L hy₀) (suspBase L hy₀) V (negSmash hy₀ L) := by
  refine Smash.map_ext fun a z ↦ ?_
  obtain ⟨⟨l', y⟩, rfl⟩ := Smash.exists_mk_eq z
  refine Eq.trans ?_ (congrArg (Smash.mk a) (negSmash_mk hy₀ l' y)).symm
  have e1 : ∀ (a : OnePoint V), (Smash.mk a (Smash.mk ∞ y : RepSuspension H L hy₀) :
      RepSuspension H V (suspBase L hy₀)) = Smash.base := fun a ↦
    (congrArg (Smash.mk a) (Smash.mk_left y)).trans (Smash.mk_right a)
  have e2 : ∀ z : RepSuspension H L hy₀, (Smash.mk ∞ z : RepSuspension H V (suspBase L hy₀)) =
    Smash.base := Smash.mk_left
  cases a with
  | infty => rw [e2, e2, (T.reflectSmash hy₀ _).2]
  | coe a =>
    cases l' with
    | infty => exact ((congrArg _ (e1 a)).trans (T.reflectSmash hy₀ 0).2).trans (e1 a).symm
    | coe l' =>
      obtain ⟨⟨l, w⟩, rfl⟩ := T.sum.surjective a
      refine (T.reflectSmash_coe hy₀ 0 l l' w y).trans ?_
      simp

end Exchange

/-! ### The composite with the projection -/

section Project

variable [ContinuousSMul G V] [IsTopologicalGroup G] [CompactSpace G] [SMulCommClass H ℝ L]
  [SMulCommClass H ℝ W]

/-- The function `S^L ∧ Y → S^V ∧ (S^L ∧ Y)`, `l' ∧ y ↦ k(l' + w) ∧ (l ∧ y)`, of elements `k ∈ G`,
`w ∈ S^W` and `l ∈ S^L`. -/
def pairing (k : G) (w : OnePoint W) (l : OnePoint L) :
    RepSuspension H L hy₀ → RepSuspension H V (suspBase L hy₀) :=
  Smash.lift fun l' y ↦ Smash.mk (k • sphereAdd T.sum (l', w)) (Smash.mk l y)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] [ContinuousSMul G V] [IsTopologicalGroup G]
  [CompactSpace G] [SMulCommClass H ℝ L] [SMulCommClass H ℝ W] [TopologicalSpace Y] in
theorem pairing_wedge (k : G) (w : OnePoint W) (l : OnePoint L) :
    (∀ y, (Smash.mk (k • sphereAdd T.sum (∞, w)) (Smash.mk l y) :
      RepSuspension H V (suspBase L hy₀)) = Smash.base) ∧
    ∀ l', (Smash.mk (k • sphereAdd T.sum (l', w)) (Smash.mk l y₀) :
      RepSuspension H V (suspBase L hy₀)) = Smash.base :=
  ⟨fun _ ↦ by rw [sphereAdd_infty_left, onePoint_smul_infty, Smash.mk_left],
    fun l' ↦ (congrArg (Smash.mk _) (Smash.mk_right l)).trans (Smash.mk_right _)⟩

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] [ContinuousSMul G V] [IsTopologicalGroup G]
  [CompactSpace G] [SMulCommClass H ℝ L] [SMulCommClass H ℝ W] [TopologicalSpace Y] in
theorem pairing_mk (k : G) (w : OnePoint W) (l l' : OnePoint L) (y : Y) :
    T.pairing hy₀ k w l (Smash.mk l' y) =
      Smash.mk (k • sphereAdd T.sum (l', w)) (Smash.mk l y) :=
  Smash.lift_mk (F := fun l' y ↦ (Smash.mk (k • sphereAdd T.sum (l', w)) (Smash.mk l y) :
    RepSuspension H V (suspBase L hy₀))) (T.pairing_wedge hy₀ k w l).1
      (T.pairing_wedge hy₀ k w l).2 l' y

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] [ContinuousSMul G V] [IsTopologicalGroup G]
  [CompactSpace G] [SMulCommClass H ℝ L] [SMulCommClass H ℝ W] [TopologicalSpace Y] in
theorem pairing_base (k : G) (w : OnePoint W) (l : OnePoint L) :
    T.pairing hy₀ k w l Smash.base = Smash.base :=
  Smash.lift_base (T.pairing_wedge hy₀ k w l).1 (T.pairing_wedge hy₀ k w l).2

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] [ContinuousSMul G V] [IsTopologicalGroup G]
  [CompactSpace G] [SMulCommClass H ℝ L] [SMulCommClass H ℝ W] [TopologicalSpace Y] in
theorem pairing_infty (k : G) (w : OnePoint W) (l : OnePoint L) (h : l = ∞ ∨ w = ∞)
    (z : RepSuspension H L hy₀) : T.pairing hy₀ k w l z = Smash.base := by
  obtain ⟨⟨l', y⟩, rfl⟩ := Smash.exists_mk_eq z
  rw [pairing_mk]
  rcases h with rfl | rfl
  · exact (congrArg (Smash.mk _) (Smash.mk_left y)).trans (Smash.mk_right _)
  · rw [sphereAdd_infty_right, onePoint_smul_infty, Smash.mk_left]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] [ContinuousSMul G V] [IsTopologicalGroup G]
  [CompactSpace G] [SMulCommClass H ℝ L] [SMulCommClass H ℝ W] [TopologicalSpace Y] in
theorem pairing_smul (h : H) (k : G) (w : OnePoint W) (l : OnePoint L)
    (z : RepSuspension H L hy₀) : T.pairing hy₀ (h * k * (h : G)⁻¹) (h • w) (h • l) (h • z) =
      h • T.pairing hy₀ k w l z := by
  obtain ⟨⟨l', y⟩, rfl⟩ := Smash.exists_mk_eq z
  rw [Smash.smul_mk, pairing_mk, pairing_mk, Smash.smul_mk, Smash.smul_mk]
  refine congrArg (fun a : OnePoint V ↦ (Smash.mk a (Smash.mk (h • l) (h • y)) :
    RepSuspension H V (suspBase L hy₀))) ?_
  have h1 : sphereAdd T.sum (h • l', h • w) = (h : G) • sphereAdd T.sum (l', w) :=
    T.sphereAdd_sum_smul h (l', w)
  rw [h1, ← mul_smul, inv_mul_cancel_right, mul_smul]
  rfl

omit [SMulCommClass H ℝ L] [SMulCommClass H ℝ W] in
theorem continuous_pairing : Continuous fun p : (G × (OnePoint W × OnePoint L)) ×
    RepSuspension H L hy₀ ↦ T.pairing hy₀ p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have : FiniteDimensional ℝ V := T.sum.finiteDimensional
  have : ProperSpace L := FiniteDimensional.proper_real L
  have : ProperSpace W := FiniteDimensional.proper_real W
  refine Smash.continuous_lift_prod (T := G × (OnePoint W × OnePoint L))
    (F := fun p l' y ↦ Smash.mk (p.1 • sphereAdd T.sum (l', p.2.1)) (Smash.mk p.2.2 y)) ?_
    (fun p ↦ (T.pairing_wedge hy₀ p.1 p.2.1 p.2.2).1)
    fun p ↦ (T.pairing_wedge hy₀ p.1 p.2.1 p.2.2).2
  refine Collapse.continuous_mk.comp (Continuous.prodMk ?_ (Collapse.continuous_mk.comp ?_))
  · exact (continuous_fst.comp continuous_fst).smul ((continuous_sphereAdd T.sum).comp
      (by fun_prop))
  · fun_prop

variable [ContinuousSMul H Y] [T2Space G] [CompactSpace H] [SMulCommClass G ℝ V]
  {Z : Type*} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] {z₀ : Z}
  (hz₀ : ∀ g : G, g • z₀ = z₀)

/-- **The composite of the Wirthmüller map with the projection**: for a pointed `H`-map
`f : Z → S^L ∧ Y` the composite of `wirthmullerMap f : S^V ∧ Z → S^V ∧ (G₊ ∧_H Y)` with
`id ∧ p : S^V ∧ (G₊ ∧_H Y) → S^V ∧ (S^L ∧ Y)` is `H`-homotopic to `id ∧ (-1) f`, where `-1` is the
reflection of `S^L` (T. tom Dieck, *Transformation Groups*, p. 149). -/
theorem project_wirthmullerMap_homotopic
    (f : PointedEquivariantMap H Z (RepSuspension H L hy₀) z₀ Smash.base) :
    PointedEquivariantHomotopic
      ((repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) V (s.project hy₀)).comp
        (resMap H (T.wirthmullerMap hy₀ hz₀ f)))
      (repSmashMap (resFix H hz₀) (suspBase L hy₀) V ((negSmash hy₀ L).comp f)) := by
  -- the homotopy which moves `s(l)` to `1`
  let F : I → L → W → Z → RepSuspension H V (suspBase L hy₀) := fun t l w z ↦
    T.pairing hy₀ (s ((t : ℝ) • l)) (ballExpand w) (ballExpand l) (f.1 ((s ((t : ℝ) • l))⁻¹ • z))
  have hF₀ : ∀ t l w z, 1 ≤ ‖l‖ ∨ 1 ≤ ‖w‖ → F t l w z = Smash.base := fun t l w z h ↦
    T.pairing_infty hy₀ _ _ _ (h.imp ballExpand_of_le ballExpand_of_le) _
  have key : PointedEquivariantHomotopic
      (((T.reflectSmash hy₀ (Real.pi / 2)).comp (smashLeft onePoint_smul_infty onePoint_smul_infty
        (suspBase L hy₀) T.localCollapse)).comp (repSmashMap (resFix H hz₀) (suspBase L hy₀) V f))
      ((repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) V (s.project hy₀)).comp
        (resMap H (T.wirthmullerMap hy₀ hz₀ f))) := by
    refine T.smash_homotopic_of_local Smash.smul_base F ?_ hF₀ (fun t l w ↦ ?_)
      (fun t h l w z ↦ ?_) (fun a z ↦ ?_) fun a z ↦ ?_
    · have h1 : Continuous fun p : (I × Z) × (UnitBall L × UnitBall W) ↦
          s ((p.1.1 : ℝ) • (p.2.1 : L)) := s.continuous.comp (by fun_prop)
      exact (T.continuous_pairing hy₀).comp ((h1.prodMk ((continuous_ballExpand.comp
        (by fun_prop)).prodMk (continuous_ballExpand.comp (by fun_prop)))).prodMk
          (f.1.continuous.comp (h1.inv.smul (continuous_snd.comp continuous_fst))))
    · simp only [F]
      rw [hz₀, f.2, pairing_base]
    · simp only [F]
      rw [ballExpand_smul (s.norm_smul h l), ballExpand_smul (T.norm_smul h w),
        ← smul_comm h (t : ℝ) l, s.map_smul, ← T.pairing_smul hy₀ h, ← f.1.map_smul]
      refine congrArg (fun z ↦ T.pairing hy₀ _ _ _ (f.1 z)) ?_
      change ((h : G) * s ((t : ℝ) • l) * (h : G)⁻¹)⁻¹ • (h : G) • z =
        (h : G) • (s ((t : ℝ) • l))⁻¹ • z
      rw [← mul_smul, ← mul_smul]
      congr 1
      group
    · -- the beginning of the homotopy
      obtain ⟨⟨l', y⟩, hy⟩ := Smash.exists_mk_eq (f.1 z)
      change (T.reflectSmash hy₀ (Real.pi / 2)).1 (Smash.mk (T.localCollapse.1 a) (f.1 z)) = _
      rcases T.local_cases (B := RepSuspension H V (suspBase L hy₀)) a with
        ⟨l, w, hl, hw, rfl⟩ | ⟨h1, h2⟩
      · rw [T.localExtend_apply (fun l w h ↦ hF₀ 0 l w z h) hl.le hw.le,
          T.localCollapse_apply hl.le hw.le]
        simp only [F, Icc.coe_zero, zero_smul, s.map_zero, inv_one, one_smul]
        rw [← hy, reflectSmash_pi_div_two, pairing_mk, one_smul]
      · rw [h2, show T.localCollapse.1 a = ∞ from T.localMap_of_forall_ne _ _ _ _ _ h1,
          Smash.mk_left, (T.reflectSmash hy₀ _).2]
    · -- the end of the homotopy
      change (repSmashMap (resFix H PointedInduced.smul_base) (suspBase L hy₀) V
        (s.project hy₀)).1 ((toRes H PointedInduced.smul_base V).1
          ((T.wirthmullerMap hy₀ hz₀ f).1 (Smash.mk a z))) = _
      rcases T.local_cases (B := RepSuspension H V (suspBase L hy₀)) a with
        ⟨l, w, hl, hw, rfl⟩ | ⟨h1, h2⟩
      · rw [T.localExtend_apply (fun l w h ↦ hF₀ 1 l w z h) hl.le hw.le]
        simp only [F, Icc.coe_one, one_smul]
        obtain ⟨⟨l', y⟩, hy⟩ := Smash.exists_mk_eq (f.1 ((s l)⁻¹ • z))
        rw [T.wirthmullerMap_mk_of_eq hy₀ hz₀ f (s l) hw.le hy.symm, ← hy, pairing_mk]
        refine congrArg (Smash.mk _) ?_
        have h3 := s.project_mk hy₀ hl.le 1 y
        rwa [H.coe_one, mul_one, one_smul] at h3
      · rw [h2]
        rcases T.tube_cases (B := Z) a with ⟨g, w, hw, rfl⟩ | ⟨h3, -⟩
        · obtain ⟨⟨l', y⟩, hy⟩ := Smash.exists_mk_eq (f.1 (g⁻¹ • z))
          rw [T.wirthmullerMap_mk_of_eq hy₀ hz₀ f g hw.le hy.symm]
          refine (congrArg (Smash.mk _) (s.project_of_forall_ne hy₀ (fun l h hl hg ↦ ?_) y)).trans
            (Smash.mk_right _)
          refine h1 l (h • w) hl ((T.norm_smul h w).trans_lt hw) ?_
          rw [hg, mul_smul, T.smul_slice]
        · rw [T.wirthmullerMap_of_forall_ne hy₀ hz₀ f h3]
          exact (congrArg _ (toRes H PointedInduced.smul_base V).2).trans (repSmashMap _ _ V _).2
  refine key.symm.trans ?_
  have h1 : repSmashMap (resFix H hz₀) (suspBase L hy₀) V ((negSmash hy₀ L).comp f) =
      ((T.reflectSmash hy₀ 0).comp (.id H _)).comp
        (repSmashMap (resFix H hz₀) (suspBase L hy₀) V f) := by
    rw [reflectSmash_zero]
    exact Smash.map_ext fun a z ↦ rfl
  rw [h1]
  refine ((T.reflectSmash_homotopic hy₀ _ _).comp ?_).comp (.refl _)
  refine (smashLeft_homotopic onePoint_smul_infty onePoint_smul_infty (suspBase L hy₀)
    T.localCollapse_homotopic).trans ?_
  rw [show smashLeft onePoint_smul_infty onePoint_smul_infty (suspBase L hy₀)
    (.id H (∞ : OnePoint V)) = .id H _ from Smash.map_ext fun _ _ ↦ rfl]
  exact .refl _

end Project

/-! ### The Wirthmüller map of the projection -/

section Twist

variable [ContinuousSMul G V] [IsTopologicalGroup G]

/-- The automorphism `-1_L ⊕ 1_W` of `V = L ⊕ W`. -/
def negLeft : V ≃ₗ[ℝ] V :=
  T.sum.symm.trans (((LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ W)).trans T.sum)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] [ContinuousSMul G V] [IsTopologicalGroup G] in
theorem negLeft_sum (l : L) (w : W) : T.negLeft (T.sum (l, w)) = T.sum (-l, w) := by
  change T.sum (-(T.sum.symm (T.sum (l, w))).1, (T.sum.symm (T.sum (l, w))).2) = _
  rw [LinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] [ContinuousSMul G V] [IsTopologicalGroup G] in
theorem negLeft_negLeft (x : V) : T.negLeft (T.negLeft x) = x := by
  obtain ⟨⟨l, w⟩, rfl⟩ := T.sum.surjective x
  rw [negLeft_sum, negLeft_sum, neg_neg]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] [ContinuousSMul G V] [IsTopologicalGroup G] in
theorem negLeft_smul (h : H) (x : V) : T.negLeft (h • x) = h • T.negLeft x := by
  obtain ⟨⟨l, w⟩, rfl⟩ := T.sum.surjective x
  have h1 : ∀ p : L × W, h • T.sum p = T.sum (h • p.1, h • p.2) := fun p ↦ (T.sum_smul h p).symm
  rw [h1, negLeft_sum, negLeft_sum, h1, smul_neg]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] [ContinuousSMul G V] [IsTopologicalGroup G] in
theorem map_negLeft_sphereAdd (l : OnePoint L) (w : OnePoint W) :
    OnePoint.map T.negLeft (sphereAdd T.sum (l, w)) =
      sphereAdd T.sum (OnePoint.map Neg.neg l, w) := by
  cases w with
  | infty => rw [sphereAdd_infty_right, sphereAdd_infty_right]; rfl
  | coe w =>
    cases l with
    | infty => rw [sphereAdd_infty_left]; exact (sphereAdd_infty_left _ _).symm
    | coe l =>
      rw [sphereAdd_coe]
      exact congrArg _ (T.negLeft_sum l w)

variable [CompactSpace G] [ContinuousSMul H Y]

/-- The pointed `H`-map `S^V ∧ Y → S^V ∧ (G₊ ∧_H Y)`, `(l + w) ∧ y ↦ (-l + w) ∧ [e, y]`. -/
def twistUnit : PointedEquivariantMap H (RepSuspension H V hy₀)
    (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base Smash.base :=
  have : FiniteDimensional ℝ V := T.sum.finiteDimensional
  (ofRes H PointedInduced.smul_base V).comp ((repSmashMap hy₀
    (resFix H PointedInduced.smul_base) V (PointedInduced.unit y₀)).comp
      (linSmashMap hy₀ T.negLeft T.negLeft_smul))

omit [ContinuousSMul G V] [CompactSpace G] [ContinuousSMul H Y] in
theorem twistUnit_mk (a : OnePoint V) (y : Y) : (T.twistUnit hy₀).1 (Smash.mk a y) =
    Smash.mk (OnePoint.map T.negLeft a) (PointedInduced.mk 1 y) := by
  have : FiniteDimensional ℝ V := T.sum.finiteDimensional
  exact congrArg (fun z ↦ (ofRes H PointedInduced.smul_base V).1 ((repSmashMap hy₀
    (resFix H PointedInduced.smul_base) V (PointedInduced.unit y₀)).1 z))
      (linSmashMap_mk hy₀ T.negLeft T.negLeft_smul a y)

/-- The pointed `G`-map `S^V ∧ (G₊ ∧_H Y) → S^V ∧ (G₊ ∧_H Y)`,
`x ∧ [g, y] ↦ g(-1_L ⊕ 1_W)g⁻¹ x ∧ [g, y]`. -/
def twist : PointedEquivariantMap G
    (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀)))
    (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base Smash.base :=
  have : FiniteDimensional ℝ V := T.sum.finiteDimensional
  smashInducedExtend hy₀ Smash.smul_base (T.twistUnit hy₀)

theorem twist_mk (a : OnePoint V) (g : G) (y : Y) :
    (T.twist hy₀).1 (Smash.mk a (PointedInduced.mk g y)) =
      Smash.mk (g • OnePoint.map T.negLeft (g⁻¹ • a)) (PointedInduced.mk g y) := by
  have : FiniteDimensional ℝ V := T.sum.finiteDimensional
  refine (smashInducedExtend_mk hy₀ Smash.smul_base _ a g y).trans ?_
  rw [twistUnit_mk, Smash.smul_mk, PointedInduced.smul_mk, mul_one]

/-- The map `twist` is an involution. -/
theorem twist_twist (z : RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) :
    (T.twist hy₀).1 ((T.twist hy₀).1 z) = z := by
  obtain ⟨⟨a, z⟩, rfl⟩ := Smash.exists_mk_eq z
  obtain ⟨⟨g, y⟩, rfl⟩ := PointedInduced.exists_mk_eq z
  have h : ∀ b : OnePoint V, OnePoint.map T.negLeft (OnePoint.map T.negLeft b) = b := fun b ↦ by
    cases b with
    | infty => rfl
    | coe b => exact congrArg _ (T.negLeft_negLeft b)
  rw [twist_mk, twist_mk, inv_smul_smul, h, smul_inv_smul]

variable [SMulCommClass H ℝ L] [SMulCommClass H ℝ W] [SMulCommClass G ℝ V] [T2Space G]
  [CompactSpace H]

/-- **The Wirthmüller map of the projection** `p : G₊ ∧_H Y → S^L ∧ Y` is `G`-homotopic to the
involution `twist` of `S^V ∧ (G₊ ∧_H Y)`. -/
theorem wirthmullerMap_project_homotopic : PointedEquivariantHomotopic
    (T.wirthmullerMap hy₀ (PointedInduced.smul_base (H := H) (x₀ := y₀)) (s.project hy₀))
    (T.twist hy₀) := by
  have : FiniteDimensional ℝ V := T.sum.finiteDimensional
  let F : I → L → W → Y → RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀)) :=
    fun t l w y ↦ Smash.mk (s ((t : ℝ) • l) • sphereAdd T.sum (ballExpand (-l), ballExpand w))
      (PointedInduced.mk (s ((t : ℝ) • l)) y)
  have hF₀ : ∀ t l w y, 1 ≤ ‖l‖ ∨ 1 ≤ ‖w‖ → F t l w y = Smash.base := fun t l w y h ↦ by
    simp only [F]
    rcases h with h | h
    · rw [ballExpand_of_le ((norm_neg l).symm ▸ h), sphereAdd_infty_left, onePoint_smul_infty,
        Smash.mk_left]
    · rw [ballExpand_of_le h, sphereAdd_infty_right, onePoint_smul_infty, Smash.mk_left]
  have hcont : Continuous fun p : (I × Y) × (UnitBall L × UnitBall W) ↦
      F p.1.1 p.2.1 p.2.2 p.1.2 := by
    have h1 : Continuous fun p : (I × Y) × (UnitBall L × UnitBall W) ↦
        s ((p.1.1 : ℝ) • (p.2.1 : L)) := s.continuous.comp (by fun_prop)
    refine Collapse.continuous_mk.comp ((h1.smul ((continuous_sphereAdd T.sum).comp
      ((continuous_ballExpand.comp (by fun_prop)).prodMk (continuous_ballExpand.comp
        (by fun_prop))))).prodMk ((Collapse.continuous_mk.comp
        TwistedProduct.continuous_mk').comp
          (h1.prodMk (continuous_snd.comp continuous_fst))))
  have hsm : ∀ t (h : H) l w y, F t (h • l) (h • w) (h • y) = h • F t l w y :=
      fun t h l w y ↦ by
    simp only [F]
    have h1 : sphereAdd T.sum (h • ballExpand (-l), h • ballExpand w) =
      (h : G) • sphereAdd T.sum (ballExpand (-l), ballExpand w) := T.sphereAdd_sum_smul h
        (ballExpand (-l), ballExpand w)
    rw [← smul_neg, ballExpand_smul (s.norm_smul h _), ballExpand_smul (T.norm_smul h w),
      ← smul_comm h (t : ℝ) l, s.map_smul, h1, ← mul_smul, inv_mul_cancel_right]
    change _ = (h : G) • Smash.mk _ _
    rw [Smash.smul_mk, PointedInduced.smul_mk, mul_smul]
    refine congrArg (Smash.mk _) ?_
    rw [← PointedInduced.mk_mul_smul, inv_mul_cancel_right]
  have hu : ∀ (k : PointedEquivariantMap G
      (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀)))
      (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base Smash.base),
      ∃ k' : PointedEquivariantMap H (RepSuspension H V hy₀)
        (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base Smash.base,
        ∀ a y, k'.1 (Smash.mk a y) = k.1 (Smash.mk a (PointedInduced.mk 1 y)) := fun k ↦
    ⟨(k.res H).comp ((ofRes H PointedInduced.smul_base V).comp (repSmashMap hy₀
      (resFix H PointedInduced.smul_base) V (PointedInduced.unit y₀))), fun a y ↦ rfl⟩
  obtain ⟨k₁, hk₁⟩ := hu (T.wirthmullerMap hy₀ PointedInduced.smul_base (s.project hy₀))
  obtain ⟨k₀, hk₀⟩ := hu (T.twist hy₀)
  let c : PointedEquivariantMap H (RepSuspension H V hy₀) (RepSuspension H V hy₀) Smash.base
    Smash.base := smashLeft onePoint_smul_infty onePoint_smul_infty hy₀ T.localCollapse
  have key : PointedEquivariantHomotopic (k₀.comp c) k₁ := by
    refine T.smash_homotopic_of_local (fun h ↦ Smash.smul_base (h : G)) F hcont hF₀
      (fun t l w ↦ ?_) hsm (fun a y ↦ ?_) fun a y ↦ ?_
    · exact (congrArg (Smash.mk _) (PointedInduced.mk_basepoint _)).trans (Smash.mk_right _)
    · -- the beginning of the homotopy
      change k₀.1 (Smash.mk (T.localCollapse.1 a) y) = _
      rcases T.local_cases
        (B := RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) a with
        ⟨l, w, hl, hw, rfl⟩ | ⟨h1, h2⟩
      · rw [T.localExtend_apply (fun l w h ↦ hF₀ 0 l w y h) hl.le hw.le,
          T.localCollapse_apply hl.le hw.le, hk₀, twist_mk, inv_one, one_smul, one_smul,
          map_negLeft_sphereAdd]
        simp only [F, Icc.coe_zero, zero_smul, s.map_zero, one_smul]
        rw [ballExpand_neg]
      · rw [h2, show T.localCollapse.1 a = ∞ from T.localMap_of_forall_ne _ _ _ _ _ h1,
          Smash.mk_left, k₀.2]
    · -- the end of the homotopy
      rw [hk₁]
      rcases T.local_cases
        (B := RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) a with
        ⟨l, w, hl, hw, rfl⟩ | ⟨h1, h2⟩
      · rw [T.localExtend_apply (fun l w h ↦ hF₀ 1 l w y h) hl.le hw.le]
        simp only [F, Icc.coe_one, one_smul]
        refine T.wirthmullerMap_mk_of_eq hy₀ PointedInduced.smul_base _ (s l) hw.le ?_
        have h3 := s.project_mk hy₀ (l := -l) ((norm_neg l).trans_le hl.le) 1 y
        rw [H.coe_one, mul_one, one_smul] at h3
        rw [PointedInduced.smul_mk, mul_one, ← s.map_neg, h3]
      · rw [h2]
        rcases T.tube_cases (B := Y) a with ⟨g, w, hw, rfl⟩ | ⟨h3, -⟩
        · rw [T.wirthmullerMap_mk hy₀ PointedInduced.smul_base _ g hw.le, PointedInduced.smul_mk,
            mul_one, s.project_of_forall_ne hy₀ (fun l h hl hg ↦ ?_), Smash.mk_right,
            (T.sumUnit hy₀).2, Smash.smul_base]
          refine h1 (-(h⁻¹ • l)) (h⁻¹ • w) (by rwa [norm_neg, s.norm_smul])
            ((T.norm_smul _ w).trans_lt hw) ?_
          rw [← T.smul_slice, ← mul_smul, s.map_neg, s.map_smul]
          refine congrArg (fun g : G ↦ ((g • T.slice w : V) : OnePoint V)) ?_
          rw [← inv_inv g, hg, H.coe_inv]
          group
        · exact T.wirthmullerMap_of_forall_ne hy₀ PointedInduced.smul_base _ h3 _
  have h2 : PointedEquivariantHomotopic k₀ k₁ := by
    refine PointedEquivariantHomotopic.trans ?_ key
    have h3 := (smashLeft_homotopic onePoint_smul_infty onePoint_smul_infty hy₀
      T.localCollapse_homotopic).symm
    rw [show smashLeft onePoint_smul_infty onePoint_smul_infty hy₀
      (.id H (∞ : OnePoint V)) = .id H _ from Smash.map_ext fun _ _ ↦ rfl] at h3
    exact (PointedEquivariantHomotopic.refl k₀).comp h3
  exact homotopic_of_smashInduced hy₀ Smash.smul_base h2.symm hk₁ hk₀

end Twist

end TopComb.OrbitTube
