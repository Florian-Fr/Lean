module

public import TopComb.EquivariantHomotopy.WirthmullerLie.InducedMaps
public import TopComb.EquivariantHomotopy.WirthmullerLie.TubeCollapse
public import TopComb.EquivariantHomotopy.StableTheory.StableHom

/-!
# The Wirthmüller map before stabilization

Let `H` be a closed subgroup of a compact group `G` with a local section `s : L → G`, and let `V`
be a representation of `G` with a tube around an orbit `G/H` (`TopComb.OrbitTube`), `V = L ⊕ W` as
an `H`-representation. Let `Z` be a pointed `G`-space and `Y` a pointed `H`-space. T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, (6.13), assigns to a pointed `H`-map `f : Z → S^L ∧ Y`
the pointed `G`-map
`S^V ∧ Z → (G₊ ∧_H S^W) ∧ Z ≅ G₊ ∧_H (S^W ∧ Z) → G₊ ∧_H (S^W ∧ S^L ∧ Y) ≅ S^V ∧ (G₊ ∧_H Y)`,
`TopComb.OrbitTube.wirthmullerMap f`. If `x = g(v + w)` is a point of the tube and `f(g⁻¹ z) = l ∧
y`, then `x ∧ z` is sent to `g(l + w') ∧ [g, y]`, `w' = w / (1 - ‖w‖)`.

The map is natural for `G`-maps `F : Z' → Z` (`TopComb.OrbitTube.wirthmullerMap_comp`), and its
homotopy class depends only on the homotopy class of `f`
(`TopComb.OrbitTube.wirthmullerMap_homotopic`).
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint unitInterval

namespace TopComb

/-! ### Functions on smash products -/

namespace Smash

variable {G S X B : Type*} [Group G] [MulAction G S] [MulAction G X] {s₀ : S} {x₀ : X}
  {hs₀ : ∀ g : G, g • s₀ = s₀} {hx₀ : ∀ g : G, g • x₀ = x₀}

theorem exists_mk_eq (z : Smash hs₀ hx₀) : ∃ p : S × X, mk p.1 p.2 = z := by
  induction z using Collapse.induction with
  | hmk p => exact ⟨p, rfl⟩
  | hpt => exact ⟨(s₀, x₀), mk_left x₀⟩

/-- The function on `S ∧ X` of a function on `S × X` which is constant on the wedge. -/
def lift (F : S → X → B) (z : Smash hs₀ hx₀) : B :=
  F (exists_mk_eq z).choose.1 (exists_mk_eq z).choose.2

theorem lift_mk {F : S → X → B} {b₀ : B} (hs : ∀ x, F s₀ x = b₀) (hx : ∀ s, F s x₀ = b₀) (s : S)
    (x : X) : lift F (mk s x : Smash hs₀ hx₀) = F s x := by
  have key : ∀ p : S × X, p ∈ wedgeSubMulAction hs₀ hx₀ → F p.1 p.2 = b₀ := by
    rintro ⟨s, x⟩ (h | h)
    · obtain rfl : s = s₀ := h
      exact hs x
    · obtain rfl : x = x₀ := h
      exact hx s
  have h := (exists_mk_eq (mk s x : Smash hs₀ hx₀)).choose_spec
  set p := (exists_mk_eq (mk s x : Smash hs₀ hx₀)).choose
  change F p.1 p.2 = F s x
  by_cases hp : (s, x) ∈ wedgeSubMulAction hs₀ hx₀
  · rw [key (s, x) hp]
    exact key p (Collapse.mk_eq_pt_iff.1 (h.trans (Collapse.mk_of_mem hp)))
  · have h1 : (s, x) = p := (Collapse.mk_eq_mk_iff hp).1 h.symm
    rw [← h1]

theorem lift_base {F : S → X → B} {b₀ : B} (hs : ∀ x, F s₀ x = b₀) (hx : ∀ s, F s x₀ = b₀) :
    lift F (base : Smash hs₀ hx₀) = b₀ := by
  rw [← mk_left x₀, lift_mk hs hx, hs]

theorem continuous_lift_prod [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace B]
    {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T] {F : T → S → X → B} {b₀ : B}
    (hF : Continuous fun p : T × (S × X) ↦ F p.1 p.2.1 p.2.2) (hs : ∀ t x, F t s₀ x = b₀)
    (hx : ∀ t s, F t s x₀ = b₀) :
    Continuous fun p : T × Smash hs₀ hx₀ ↦ lift (F p.1) p.2 := by
  refine AdjunctionSpace.continuous_prod_iff.2 ⟨hF.congr fun p ↦ ?_, ?_⟩
  · exact (lift_mk (hs p.1) (hx p.1) p.2.1 p.2.2).symm
  · exact continuous_const.congr fun p ↦ (lift_base (hs p.1) (hx p.1)).symm

end Smash

/-! ### Linear homotopies -/

section Linear

variable {G : Type*} [Group G] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [DistribMulAction G W] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- The pointed `G`-map `S^W ∧ X → S^W ∧ X` of an equivariant linear automorphism of `W`. -/
def linSmashMap (e : W ≃ₗ[ℝ] W) (he : ∀ (g : G) w, e (g • w) = g • e w) :
    PointedEquivariantMap G (RepSuspension G W hx₀) (RepSuspension G W hx₀) Smash.base
      Smash.base :=
  ⟨⟨⟨linSmash hx₀ e, (sphereSumHomeomorph hx₀ _).continuous.comp
    (Collapse.continuous_mk.comp (continuous_const.prodMk continuous_id))⟩, linSmash_smul e he⟩,
      linSmash_base e⟩

theorem linSmashMap_mk (e : W ≃ₗ[ℝ] W) (he : ∀ (g : G) w, e (g • w) = g • e w) (w : OnePoint W)
    (x : X) : (linSmashMap hx₀ e he).1 (Smash.mk w x) = Smash.mk (OnePoint.map e w) x :=
  linSmash_mk e w x

/-- A path of equivariant linear automorphisms defines a homotopy. -/
theorem linSmashMap_homotopic (E : I → W ≃ₗ[ℝ] W) (hE : Continuous fun p : I × W ↦ E p.1 p.2)
    (hEG : ∀ t (g : G) w, E t (g • w) = g • E t w) :
    PointedEquivariantHomotopic (linSmashMap hx₀ (E 0) (hEG 0)) (linSmashMap hx₀ (E 1) (hEG 1)) :=
  ⟨{
    toFun := fun p ↦ linSmash hx₀ (E p.1) p.2
    continuous_toFun := continuous_linSmash_family E hE
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun _ ↦ rfl
    prop' := fun t g z ↦ linSmash_smul (E t) (hEG t) g z }, fun t ↦ linSmash_base (E t)⟩

/-- The reflection `-1` of `S^L ∧ X`. -/
def negSmash (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [DistribMulAction G L] : PointedEquivariantMap G (RepSuspension G L hx₀)
      (RepSuspension G L hx₀) Smash.base Smash.base :=
  linSmashMap hx₀ (LinearEquiv.neg ℝ) fun g l ↦ (smul_neg g l).symm

theorem negSmash_mk {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [DistribMulAction G L] (l : OnePoint L) (x : X) :
    (negSmash hx₀ L).1 (Smash.mk l x) = Smash.mk (OnePoint.map Neg.neg l) x :=
  linSmashMap_mk hx₀ _ _ l x

theorem negSmash_negSmash {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] [DistribMulAction G L] (z : RepSuspension G L hx₀) :
    (negSmash hx₀ L).1 ((negSmash hx₀ L).1 z) = z := by
  obtain ⟨⟨l, x⟩, rfl⟩ := Smash.exists_mk_eq z
  rw [negSmash_mk, negSmash_mk]
  cases l with
  | infty => rfl
  | coe l =>
    exact congrArg (fun l : L ↦ (Smash.mk (l : OnePoint L) x : RepSuspension G L hx₀)) (neg_neg l)

end Linear

namespace OrbitTube

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G} {L : Type*}
  [NormedAddCommGroup L] [DistribMulAction H L] [NormedSpace ℝ L] {s : LocalSection H L}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction H W] (T : OrbitTube s V W)
  [FiniteDimensional ℝ L] [FiniteDimensional ℝ W] [ContinuousSMul G V]

/-! ### Homotopies on `S^V ∧ Z` given on the tube -/

section Local

variable {Z : Type*} [TopologicalSpace Z] [MulAction H Z] {z₀ : Z} {hz₀ : ∀ h : H, h • z₀ = z₀}
  {B : Type*} [TopologicalSpace B] [MulAction H B] {b₀ : B}

/-- A family of functions on `I × L × W × Z`, constant at the boundary of the unit balls, defines a
homotopy of pointed `H`-maps on `S^V ∧ Z`. -/
theorem smash_homotopic_of_local (hb₀ : ∀ h : H, h • b₀ = b₀) (F : I → L → W → Z → B)
    (hc : Continuous fun p : (I × Z) × (UnitBall L × UnitBall W) ↦ F p.1.1 p.2.1 p.2.2 p.1.2)
    (h₀ : ∀ t l w z, 1 ≤ ‖l‖ ∨ 1 ≤ ‖w‖ → F t l w z = b₀) (hz : ∀ t l w, F t l w z₀ = b₀)
    (hs : ∀ t (h : H) l w z, F t (h • l) (h • w) (h • z) = h • F t l w z)
    {f₀ f₁ : PointedEquivariantMap H (RepSuspension H V hz₀) B Smash.base b₀}
    (hf₀ : ∀ a z, f₀.1 (Smash.mk a z) = T.localExtend (fun l w ↦ F 0 l w z) b₀ a)
    (hf₁ : ∀ a z, f₁.1 (Smash.mk a z) = T.localExtend (fun l w ↦ F 1 l w z) b₀ a) :
    PointedEquivariantHomotopic f₀ f₁ := by
  refine Smash.homotopic_of hb₀ (fun t a z ↦ T.localExtend (fun l w ↦ F t l w z) b₀ a) ?_
    (fun h t a z ↦ T.localExtend_smul (k := (h • ·)) (fun l w ↦ h₀ t l w z)
      (fun l w ↦ h₀ t l w _) (hb₀ h) (fun l w ↦ hs t h l w z) a)
    (fun t z ↦ T.localExtend_infty _ _) (fun t a ↦ ?_) (fun a z ↦ (hf₀ a z).symm)
    fun a z ↦ (hf₁ a z).symm
  · exact (T.continuous_localExtend (S := I × Z) (F := fun p l w ↦ F p.1 l w p.2) hc
      fun t l w ↦ h₀ t.1 l w t.2).comp (f := fun p : I × (OnePoint V × Z) ↦ ((p.1, p.2.2), p.2.1))
        (by fun_prop)
  · rcases T.local_cases (B := B) a with ⟨l, w, hl, hw, rfl⟩ | ⟨-, h⟩
    · exact (T.localExtend_apply (fun l w ↦ h₀ t l w z₀) hl.le hw.le).trans (hz t l w)
    · exact h _ _

end Local

/-! ### Homotopy invariance of the transfer -/

section Transfer

variable [IsTopologicalGroup G] [CompactSpace G] [SMulCommClass H ℝ W] {Z : Type*}
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] {z₀ : Z} (hz₀ : ∀ g : G, g • z₀ = z₀)
  {B : Type*} [TopologicalSpace B] [MulAction G B] [ContinuousSMul G B] {b₀ : B}
  (hb₀ : ∀ g : G, g • b₀ = b₀)

/-- The homotopy class of the `G`-map `S^V ∧ Z → B` depends only on the homotopy class of the
`H`-map `S^W ∧ Z → B`. -/
theorem transferMap_homotopic
    {q q' : PointedEquivariantMap H (RepSuspension H W (resFix H hz₀)) B Smash.base b₀}
    (h : PointedEquivariantHomotopic q q') :
    PointedEquivariantHomotopic (T.transferMap hz₀ hb₀ q) (T.transferMap hz₀ hb₀ q') := by
  obtain ⟨K, hK⟩ := h
  -- the homotopy at time `t` as an `H`-map
  let Q : I → PointedEquivariantMap H (RepSuspension H W (resFix H hz₀)) B Smash.base b₀ :=
    fun t ↦ ⟨⟨⟨fun y ↦ K (t, y), K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun h y ↦ K.map_smul t h y⟩, hK t⟩
  have h₀ : ∀ t z (g : G) (w : W), 1 ≤ ‖w‖ →
      g • (Q t).1 (Smash.mk (ballExpand w) (g⁻¹ • z)) = b₀ :=
    fun t z g w hw ↦ by rw [ballExpand_of_le hw, map_mk_infty hz₀ hb₀]
  have hF : ∀ t z (g : G) (h : H) (w : W), (g * (h : G)) •
      (Q t).1 (Smash.mk (ballExpand w) ((g * (h : G))⁻¹ • z)) =
        g • (Q t).1 (Smash.mk (ballExpand (h • w)) (g⁻¹ • z)) := fun t z g h w ↦ by
    rw [smul_map_mul hz₀, ballExpand_smul (T.norm_smul h w)]
  have key : ∀ t a z, (T.transferMap hz₀ hb₀ (Q t)).1 (Smash.mk a z) =
      T.tubeExtend (fun g w ↦ g • (Q t).1 (Smash.mk (ballExpand w) (g⁻¹ • z))) b₀ a :=
    fun _ _ _ ↦ rfl
  have hq : ∀ y, (Q 0).1 y = q.1 y := K.apply_zero
  have hq' : ∀ y, (Q 1).1 y = q'.1 y := K.apply_one
  refine Smash.homotopic_of hb₀ (fun t a z ↦ (T.transferMap hz₀ hb₀ (Q t)).1 (Smash.mk a z)) ?_
    (fun g t a z ↦ (T.transferMap hz₀ hb₀ (Q t)).1.map_smul g (Smash.mk a z))
    (fun t z ↦ Smash.map_mk_left _ z) (fun t a ↦ Smash.map_mk_right _ a) (fun a z ↦ ?_)
    fun a z ↦ ?_
  · refine ((T.continuous_tubeExtend (S := I × Z) (F := fun p g w ↦ g • (Q p.1).1
      (Smash.mk (ballExpand w) (g⁻¹ • p.2))) ?_ (fun p ↦ h₀ p.1 p.2) fun p ↦ hF p.1 p.2).comp
        (f := fun p : I × (OnePoint V × Z) ↦ ((p.1, p.2.2), p.2.1)) (by fun_prop)).congr
          fun p ↦ (key _ _ _).symm
    refine (continuous_fst.comp continuous_snd).smul (K.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk (Collapse.continuous_mk.comp
        ((continuous_ballExpand.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_snd))).prodMk
          ((continuous_fst.comp continuous_snd).inv.smul (continuous_snd.comp continuous_fst))))))
  · exact congrArg (fun q ↦ (T.transferMap hz₀ hb₀ q).1 (Smash.mk a z))
      (Subtype.ext (EquivariantMap.ext hq))
  · exact congrArg (fun q ↦ (T.transferMap hz₀ hb₀ q).1 (Smash.mk a z))
      (Subtype.ext (EquivariantMap.ext hq'))

end Transfer

/-! ### The Wirthmüller map -/

section Wirthmuller

variable [IsTopologicalGroup G] [CompactSpace G] [SMulCommClass H ℝ W]
  {Y : Type*} [TopologicalSpace Y] [MulAction H Y] {y₀ : Y} (hy₀ : ∀ h : H, h • y₀ = y₀)

/-- The pointed `H`-map `S^W ∧ (S^L ∧ Y) → S^V ∧ (G₊ ∧_H Y)`, `w ∧ l ∧ y ↦ (l + w) ∧ [e, y]`. -/
def sumUnit : PointedEquivariantMap H (RepSuspension H W (suspBase L hy₀))
    (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base Smash.base :=
  (ofRes H PointedInduced.smul_base V).comp ((repSmashMap hy₀
    (resFix H PointedInduced.smul_base) V (PointedInduced.unit y₀)).comp
      (sphereSumMap hy₀ ((LinearEquiv.prodComm ℝ W L).trans T.sum) fun h p ↦
        T.sum_smul h (p.2, p.1)))

omit [ContinuousSMul G V] [CompactSpace G] [SMulCommClass H ℝ W] in
theorem sumUnit_mk (w : OnePoint W) (l : OnePoint L) (y : Y) :
    (T.sumUnit hy₀).1 (Smash.mk w (Smash.mk l y)) =
      Smash.mk (sphereAdd T.sum (l, w)) (PointedInduced.mk 1 y) := by
  have h : sphereAdd ((LinearEquiv.prodComm ℝ W L).trans T.sum) (w, l) =
      sphereAdd T.sum (l, w) := by
    cases w with
    | infty => rw [sphereAdd_infty_left, sphereAdd_infty_right]
    | coe w =>
      cases l with
      | infty => rfl
      | coe l => rfl
  rw [← h]
  exact congrArg (fun z ↦ (ofRes H PointedInduced.smul_base V).1 ((repSmashMap hy₀
    (resFix H PointedInduced.smul_base) V (PointedInduced.unit y₀)).1 z))
      (sphereSumHomeomorph_mk hy₀ _ w l y)

variable [ContinuousConstSMul H Y] {Z : Type*} [TopologicalSpace Z] [MulAction G Z]
  [ContinuousSMul G Z] {z₀ : Z} (hz₀ : ∀ g : G, g • z₀ = z₀)

/-- **The Wirthmüller map** of a pointed `H`-map `f : Z → S^L ∧ Y`, for a pointed `G`-space `Z` and
a pointed `H`-space `Y`: the composite
`S^V ∧ Z → (G₊ ∧_H S^W) ∧ Z ≅ G₊ ∧_H (S^W ∧ Z) → G₊ ∧_H (S^W ∧ S^L ∧ Y) ≅ S^V ∧ (G₊ ∧_H Y)` of
T. tom Dieck, *Transformation Groups*, (6.13). -/
def wirthmullerMap (f : PointedEquivariantMap H Z (RepSuspension H L hy₀) z₀ Smash.base) :
    PointedEquivariantMap G (RepSuspension G V hz₀)
      (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := y₀))) Smash.base Smash.base :=
  T.transferMap hz₀ Smash.smul_base
    ((T.sumUnit hy₀).comp (repSmashMap (resFix H hz₀) (suspBase L hy₀) W f))

theorem wirthmullerMap_mk (f : PointedEquivariantMap H Z (RepSuspension H L hy₀) z₀ Smash.base)
    (g : G) {w : W} (hw : ‖w‖ ≤ 1) (z : Z) :
    (T.wirthmullerMap hy₀ hz₀ f).1 (Smash.mk ((g • T.slice w : V) : OnePoint V) z) =
      g • (T.sumUnit hy₀).1 (Smash.mk (ballExpand w) (f.1 (g⁻¹ • z))) :=
  T.transferMap_mk hz₀ Smash.smul_base _ g hw z

/-- The Wirthmüller map in coordinates. -/
theorem wirthmullerMap_mk_of_eq
    (f : PointedEquivariantMap H Z (RepSuspension H L hy₀) z₀ Smash.base) (g : G) {w : W}
    (hw : ‖w‖ ≤ 1) {z : Z} {l : OnePoint L} {y : Y} (h : f.1 (g⁻¹ • z) = Smash.mk l y) :
    (T.wirthmullerMap hy₀ hz₀ f).1 (Smash.mk ((g • T.slice w : V) : OnePoint V) z) =
      Smash.mk (g • sphereAdd T.sum (l, ballExpand w)) (PointedInduced.mk g y) := by
  rw [wirthmullerMap_mk _ _ _ _ _ hw, h, sumUnit_mk, Smash.smul_mk, PointedInduced.smul_mk, mul_one]

theorem wirthmullerMap_of_forall_ne
    (f : PointedEquivariantMap H Z (RepSuspension H L hy₀) z₀ Smash.base) {a : OnePoint V}
    (h : ∀ (g : G) (w : W), ‖w‖ < 1 → a ≠ ((g • T.slice w : V) : OnePoint V)) (z : Z) :
    (T.wirthmullerMap hy₀ hz₀ f).1 (Smash.mk a z) = Smash.base :=
  T.transferMap_of_forall_ne hz₀ Smash.smul_base _ h z

/-- **The Wirthmüller map is natural** with respect to `G`-maps `F : Z' → Z`. -/
theorem wirthmullerMap_comp {Z' : Type*} [TopologicalSpace Z'] [MulAction G Z']
    [ContinuousSMul G Z'] {z₀' : Z'} (hz₀' : ∀ g : G, g • z₀' = z₀')
    (f : PointedEquivariantMap H Z (RepSuspension H L hy₀) z₀ Smash.base)
    (F : PointedEquivariantMap G Z' Z z₀' z₀) :
    T.wirthmullerMap hy₀ hz₀' (f.comp (F.res H)) =
      (T.wirthmullerMap hy₀ hz₀ f).comp (repSmashMap hz₀' hz₀ V F) := by
  refine Smash.map_ext fun a z ↦ ?_
  change _ = (T.wirthmullerMap hy₀ hz₀ f).1 (Smash.mk a (F.1 z))
  rcases T.tube_cases (B := Z) a with ⟨g, w, hw, rfl⟩ | ⟨h, -⟩
  · rw [wirthmullerMap_mk _ _ _ _ _ hw.le, wirthmullerMap_mk _ _ _ _ _ hw.le, ← F.1.map_smul]
    rfl
  · rw [wirthmullerMap_of_forall_ne _ _ _ _ h, wirthmullerMap_of_forall_ne _ _ _ _ h]

/-- The homotopy class of the Wirthmüller map of `f` depends only on the homotopy class of `f`. -/
theorem wirthmullerMap_homotopic {f f' : PointedEquivariantMap H Z (RepSuspension H L hy₀) z₀
    Smash.base} (h : PointedEquivariantHomotopic f f') :
    PointedEquivariantHomotopic (T.wirthmullerMap hy₀ hz₀ f) (T.wirthmullerMap hy₀ hz₀ f') :=
  T.transferMap_homotopic hz₀ Smash.smul_base ((PointedEquivariantHomotopic.refl _).comp
    (repSmashMap_homotopic h))

end Wirthmuller

end OrbitTube

end TopComb
