module

public import TopComb.BorelGeneralGroups.FreeActions
public import TopComb.BorelGeneralGroups.SubgroupModels
public import TopComb.EulerCharacteristic.FreeTorusOrbits
public import TopComb.PolyhedralProducts.DavisJanuszkiewicz
public import TopComb.PolyhedralProducts.HomotopyInvariance
public import TopComb.QuasitoricManifolds.Charts
public import TopComb.QuasitoricManifolds.Classes
public import TauCeti.Topology.Homotopy.Contractible

/-!
# The kernel on the moment-angle complex and on a free model

Let `EG` be Milnor's join and `A ⊆ EG` the orbit of its first vertex, the points of weight one at
this vertex. The polyhedral product `(EG, A)^K` is a free space for the group `G^ι`, and its orbit
space is the Davis–Januszkiewicz space `(BG, b)^K`. The map `EG → D(E)` that sends a point with the
weight `t` and the label `g` at the first vertex to `t g e`, for the chosen unit vector `e`, induces
an equivariant map `(EG, A)^K → (D(E), S(E))^K`, and this map is a homotopy equivalence. Hence, for
every closed subgroup `H` of `G^ι` that acts freely on `(D(E), S(E))^K`, the orbit spaces of `H` on
these two spaces have the same cohomology.

* `joinSub G K`: the space `(EG, A)^K` with the action of `G^ι`.
* `joinProj`, `isOpenQuotientMap_joinProj`, `joinProj_eq_iff`: the projection to `(BG, b)^K`.
* `joinToMoment`, `exists_homotopyEquiv_joinToMoment`: the map to `(D(E), S(E))^K` is a homotopy
  equivalence.
* `bijective_ringPull_onOrbits`: an equivariant map between numerable principal spaces that is a
  homotopy equivalence induces an isomorphism of the cohomology rings of the orbit spaces.
* `bijective_ringPull_joinToToric`: the comparison for the kernel of a characteristic function.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Metric TauCeti TopComb.FaceRing TopComb.PolyhedralProducts
  PreAbstractSimplicialComplex
open TopComb.JoinStages (vertexPoint vertexWeight weight_vertexPoint_self continuous_vertexPoint)

namespace TopComb.QuasitoricManifolds

/-! ### Equivariant homotopy equivalences and orbit spaces -/

section Orbits

variable {H X Y : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction H X] [MulAction H Y] [ContinuousSMul H X] [ContinuousSMul H Y]
  (R : Type) [CommRing R]

omit [IsTopologicalGroup H] in
/-- An equivariant homotopy equivalence induces an isomorphism of the cohomology rings of the orbit
spaces. -/
theorem bijective_ringPull_onOrbits_of_equiv {f : C(X, Y)}
    (h : MilnorJoin.IsEquivariantHomotopyEquiv H f) :
    Function.Bijective (ringPull R (MilnorJoin.onOrbits f h.1)) := by
  obtain ⟨hf, u, hu, h₁, h₂⟩ := h
  let e : ContinuousMap.HomotopyEquiv (orbitRel.Quotient H X) (orbitRel.Quotient H Y) :=
    { toFun := MilnorJoin.onOrbits f hf
      invFun := MilnorJoin.onOrbits u hu
      left_inv := MilnorJoin.homotopy_onOrbits (F₀ := u.comp f) (F₁ := .id _) (fun _ => rfl)
        (fun _ => rfl) h₁
      right_inv := MilnorJoin.homotopy_onOrbits (F₀ := f.comp u) (F₁ := .id _) (fun _ => rfl)
        (fun _ => rfl) h₂ }
  exact bijective_ringPull R e

/-- **Orbit spaces of free actions.** An equivariant map between numerable principal spaces that is
a homotopy equivalence induces an isomorphism of the cohomology rings of the orbit spaces. -/
theorem bijective_ringPull_onOrbits (hX : MilnorJoin.IsNumerablePrincipal H X)
    (hY : MilnorJoin.IsNumerablePrincipal H Y) (f : ContinuousMap.HomotopyEquiv X Y)
    (hf : ∀ (h : H) x, f (h • x) = h • f x) :
    Function.Bijective (ringPull R (MilnorJoin.onOrbits f.toFun hf)) := by
  have h₁ := bijective_ringPull_onOrbits_of_equiv R (MilnorJoin.snd_equiv hX)
  have h₂ := bijective_ringPull_onOrbits_of_equiv R (MilnorJoin.snd_equiv hY)
  have h₃ := bijective_ringPull_onOrbits_of_equiv R (MilnorJoin.prod_equiv f hf)
  have h : (ringPull R (MilnorJoin.onOrbits _ (MilnorJoin.snd_equiv hX).1)) ∘
      ringPull R (MilnorJoin.onOrbits f.toFun hf) =
      ringPull R (MilnorJoin.onOrbits _ (MilnorJoin.prod_equiv f hf).1) ∘
        ringPull R (MilnorJoin.onOrbits _ (MilnorJoin.snd_equiv hY).1) := by
    funext z
    rw [Function.comp_apply, Function.comp_apply, ← ringPull_comp, ← ringPull_comp]
    exact congrArg (fun u => ringPull R u z)
      (ContinuousMap.ext fun x => Quotient.inductionOn x fun _ => rfl)
  exact (Function.Bijective.of_comp_iff' h₁ _).mp (h ▸ h₃.comp h₂)

end Orbits

/-! ### The free model -/

section Model

variable {G : Type} [Group G] [TopologicalSpace G] {ι : Type}

variable (G) in
/-- The points of Milnor's join of weight one at the first vertex. -/
def firstOrbit : Set (MilnorJoin G) := {x | x.weight 0 = 1}

variable (G) in
/-- **The free model** `(EG, A)^K` with the action of `G^ι`. -/
def joinSub (K : PreAbstractSimplicialComplex ι) : SubMulAction (ι → G) (ι → MilnorJoin G) where
  carrier := polyhedralProduct K fun _ => firstOrbit G
  smul_mem' _ _ := fun ⟨σ, hσ, h⟩ => ⟨σ, hσ, h⟩

variable {K : PreAbstractSimplicialComplex ι}

instance [IsTopologicalGroup G] : ContinuousSMul (ι → G) (joinSub G K) where
  continuous_smul := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact ((continuous_apply i).comp continuous_fst).smul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

omit [TopologicalSpace G] in
theorem mk_eq_basePoint_iff {x : MilnorJoin G} :
    (Quotient.mk _ x : MilnorJoin.Base G) = basePoint G ↔ x ∈ firstOrbit G :=
  ⟨fun h => (congrArg firstWeight h).trans firstWeight_basePoint, mk_eq_basePoint⟩

omit [TopologicalSpace G] in
theorem mem_joinSub_iff {x : ι → MilnorJoin G} : x ∈ joinSub G K ↔
    (fun i => (Quotient.mk _ (x i) : MilnorJoin.Base G)) ∈
      polyhedralProduct K fun _ => ({basePoint G} : Set (MilnorJoin.Base G)) := by
  refine exists_congr fun σ => and_congr_right fun _ => forall₂_congr fun i _ => ?_
  exact mk_eq_basePoint_iff.symm

variable (G K) in
/-- The projection of the free model to the Davis–Januszkiewicz space `(BG, b)^K`. -/
def joinProj : C(joinSub G K,
    polyhedralProduct K fun _ => ({basePoint G} : Set (MilnorJoin.Base G))) :=
  ⟨fun x => ⟨fun i => Quotient.mk _ (x.1 i), mem_joinSub_iff.mp x.2⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact continuous_quotient_mk'.comp ((continuous_apply i).comp continuous_subtype_val)⟩

theorem isOpenQuotientMap_joinProj [IsTopologicalGroup G] :
    IsOpenQuotientMap (joinProj G K) := by
  have h : IsOpenQuotientMap (Pi.map fun _ : ι => (Quotient.mk (orbitRel G (MilnorJoin G)))) :=
    IsOpenQuotientMap.piMap fun _ => isOpenQuotientMap_quotientMk
  refine ⟨fun y => ?_, (joinProj G K).continuous, fun U hU => ?_⟩
  · obtain ⟨x, hx⟩ := h.surjective y.1
    have hy := y.2
    rw [← hx] at hy
    exact ⟨⟨x, mem_joinSub_iff.mpr hy⟩, Subtype.ext hx⟩
  · obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    refine isOpen_induced_iff.mpr ⟨_, h.isOpenMap V hV, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hy := y.2
      rw [← hxy] at hy
      exact ⟨⟨x, mem_joinSub_iff.mpr hy⟩, hx, Subtype.ext hxy⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, rfl⟩

theorem joinProj_eq_iff (x y : joinSub G K) :
    joinProj G K x = joinProj G K y ↔ ∃ g : ι → G, g • x = y := by
  constructor
  · intro h
    have h₁ (i : ι) : ∃ g : G, g • x.1 i = y.1 i := by
      have h₂ : (Quotient.mk _ (y.1 i) : MilnorJoin.Base G) = Quotient.mk _ (x.1 i) :=
        (congrFun (congrArg Subtype.val h) i).symm
      obtain ⟨g, hg⟩ := Quotient.exact h₂
      exact ⟨g, hg⟩
    choose g hg using h₁
    exact ⟨g, Subtype.ext (funext hg)⟩
  · rintro ⟨g, rfl⟩
    refine Subtype.ext (funext fun i => ?_)
    exact (Quotient.sound ⟨g i, rfl⟩ : (Quotient.mk _ (g i • x.1 i) : MilnorJoin.Base G) = _).symm

variable (G K) in
/-- The equivariant map of the free model to the universal space of `G^ι`. -/
def joinLift [Fintype ι] : C(joinSub G K, MilnorJoin (ι → G)) :=
  (piBackward fun _ : ι => G).comp ⟨Subtype.val, continuous_subtype_val⟩

theorem joinLift_smul [Fintype ι] (g : ι → G) (x : joinSub G K) :
    joinLift G K (g • x) = g • joinLift G K x := piBackward_smul _ g x.1

/-! ### The cofibration -/

/-- The orbit of the first vertex is a deformation retract of a neighbourhood. -/
def firstOrbitNDR : NDRPair (firstOrbit G) where
  control := ⟨fun x => ⟨min 1 (2 * (1 - x.weight 0)), le_min zero_le_one
      (mul_nonneg zero_le_two (sub_nonneg.mpr (weight_le_one x 0))), min_le_left _ _⟩,
    (continuous_const.min (continuous_const.mul
      (continuous_const.sub (MilnorJoin.continuous_weight 0)))).subtype_mk _⟩
  control_eq_zero_iff x := by
    refine Subtype.ext_iff.trans ?_
    change min 1 (2 * (1 - x.weight 0)) = 0 ↔ x.weight 0 = 1
    constructor
    · intro h
      rcases min_choice 1 (2 * (1 - x.weight 0)) with h' | h' <;> linarith
    · intro h
      rw [h]
      norm_num
  deformation := ⟨fun p => shrink p.1 p.2, continuous_shrink⟩
  deformation_zero x := shrink_zero x
  deformation_of_mem t x hx := by
    have hx' : x.weight 0 = 1 := hx
    have h₀ : ∀ n ≠ 0, x.weight n = 0 := fun n hn => by
      have h₁ := sum_le_hasSum {0, n} (fun m _ => x.nonneg m) x.sum
      rw [Finset.sum_pair hn.symm, hx'] at h₁
      linarith [x.nonneg n]
    refine MilnorJoin.ext (fun n => ?_) fun _ _ _ => rfl
    change shrinkWeight t x n = x.weight n
    by_cases hn : n = 0
    · subst hn
      simp [shrinkWeight, shrinkTotal, hx']
    · simp [shrinkWeight, h₀ n hn, hn]
  deformation_one_mem {x} hx := by
    refine weight_shrink_one ?_
    by_contra! h
    refine hx.ne (Subtype.ext ?_)
    exact min_eq_left (by linarith)

end Model

/-! ### The map to the disk -/

section Disk

variable {G E : Type} [CommGroup G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MulAction G E] [SphereAction G E] [ContinuousSMul G E]

open Classical in
variable (E) in
/-- The vector `t g e` for the weight `t` and the label `g` at the first vertex. -/
def joinVector (x : MilnorJoin G) : E :=
  if h : 0 < x.weight 0 then x.weight 0 • x.label 0 h • SphereAction.base G else 0

omit [TopologicalSpace G] [ContinuousSMul G E] in
theorem norm_joinVector (x : MilnorJoin G) : ‖joinVector E x‖ = x.weight 0 := by
  by_cases h : 0 < x.weight 0
  · rw [joinVector, dite_eq_left h, norm_smul, SphereAction.norm_smul, SphereAction.norm_base,
      mul_one, Real.norm_of_nonneg h.le]
  · rw [joinVector, dite_eq_right h, norm_zero]
    exact le_antisymm (x.nonneg 0) (not_lt.mp h)

omit [TopologicalSpace G] [ContinuousSMul G E] in
theorem joinVector_smul (g : G) (x : MilnorJoin G) :
    joinVector E (g • x) = g • joinVector E x := by
  by_cases h : 0 < x.weight 0
  · have h' : 0 < (g • x).weight 0 := h
    rw [joinVector, dite_eq_left h', joinVector, dite_eq_left h, MilnorJoin.label_smul,
      MilnorJoin.weight_smul, SphereAction.smul_real, smul_eq_mul, mul_smul]
  · have h' : ¬ 0 < (g • x).weight 0 := h
    rw [joinVector, dite_eq_right h', joinVector, dite_eq_right h]
    exact (norm_eq_zero.mp (by rw [SphereAction.norm_smul, norm_zero])).symm

theorem continuous_joinVector : Continuous (joinVector E : MilnorJoin G → E) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : 0 < x.weight 0
  · have ho : IsOpen {x : MilnorJoin G | 0 < x.weight 0} :=
      isOpen_lt continuous_const (MilnorJoin.continuous_weight 0)
    have hc : ContinuousOn (joinVector E) {x : MilnorJoin G | 0 < x.weight 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (((MilnorJoin.continuous_weight 0).comp continuous_subtype_val).smul
        ((MilnorJoin.continuous_label 0).smul
          (continuous_const (y := (SphereAction.base G : E))))).congr fun y => ?_
      change _ = joinVector E y.1
      rw [joinVector, dite_eq_left y.2]
      rfl
    exact hc.continuousAt (ho.mem_nhds h)
  · have h₀ : x.weight 0 = 0 := le_antisymm (not_lt.mp h) (x.nonneg 0)
    have h₁ : joinVector E x = 0 := dite_eq_right h
    rw [ContinuousAt, h₁, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_joinVector]
    rw [← h₀]
    exact (MilnorJoin.continuous_weight 0).tendsto x

variable (G E) in
/-- The map from Milnor's join to the unit disk. -/
def joinToDisk : C(MilnorJoin G, closedBall (0 : E) 1) :=
  ⟨fun x => ⟨joinVector E x, mem_closedBall_zero_iff.mpr
    ((norm_joinVector x).trans_le (weight_le_one x 0))⟩, continuous_joinVector.subtype_mk _⟩

/-- The orbit of the first vertex is homeomorphic to the group. -/
def firstOrbitHomeomorph : firstOrbit G ≃ₜ G where
  toFun x := x.1.label 0 (by rw [show x.1.weight 0 = 1 from x.2]; exact one_pos)
  invFun g := ⟨vertexPoint 0 g, weight_vertexPoint_self 0 g⟩
  left_inv x := by
    have hx : x.1.weight 0 = 1 := x.2
    have h₀ : ∀ n ≠ 0, x.1.weight n = 0 := fun n hn => by
      have h₁ := sum_le_hasSum {0, n} (fun m _ => x.1.nonneg m) x.1.sum
      rw [Finset.sum_pair hn.symm, hx] at h₁
      linarith [x.1.nonneg n]
    refine Subtype.ext (MilnorJoin.ext (fun n => ?_) fun n hn hn' => ?_)
    · change vertexWeight 0 n = x.1.weight n
      unfold vertexWeight
      split_ifs with h
      · rw [h, hx]
      · exact (h₀ n h).symm
    · obtain rfl : n = 0 := by
        by_contra h
        exact hn'.ne' (h₀ n h)
      rfl
  right_inv _ := rfl
  continuous_toFun := (MilnorJoin.continuous_label 0).comp
    (continuous_subtype_val.subtype_mk fun x : firstOrbit G => by
      rw [show x.1.weight 0 = 1 from x.2]; exact one_pos)
  continuous_invFun := (continuous_vertexPoint 0).subtype_mk _

theorem isHomotopyEquivOn_joinToDisk [CompactSpace G] : IsHomotopyEquivOn (joinToDisk G E)
    (firstOrbit G) (Subtype.val ⁻¹' sphere (0 : E) 1) := by
  let j : sphere (0 : E) 1 ≃ₜ (Subtype.val ⁻¹' sphere (0 : E) 1 : Set (closedBall (0 : E) 1)) :=
    { toFun := fun x => ⟨⟨x.1, sphere_subset_closedBall x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨((firstOrbitHomeomorph.trans (groupSphereHomeomorph G E)).trans j).toHomotopyEquiv,
    fun x => Subtype.ext ?_⟩
  have hx : x.1.weight 0 = 1 := x.2
  have hx' : 0 < x.1.weight 0 := by rw [hx]; exact one_pos
  change x.1.label 0 _ • (SphereAction.base G : E) = joinVector E x.1
  rw [joinVector, dite_eq_left hx', hx, one_smul]

variable {ι : Type} {K : PreAbstractSimplicialComplex ι}

omit [TopologicalSpace G] [ContinuousSMul G E] in
theorem joinVector_mem {x : ι → MilnorJoin G} (hx : x ∈ joinSub G K) :
    (fun i => joinVector E (x i)) ∈ momentSub G E K := by
  obtain ⟨σ, hσ, h⟩ := hx
  exact mem_momentSub.mpr ⟨fun i => (norm_joinVector _).trans_le (weight_le_one _ 0), σ, hσ,
    fun i hi => (norm_joinVector _).trans (h i hi)⟩

variable (G E K) in
/-- The equivariant map from the free model to `(D(E), S(E))^K`. -/
def joinToMoment : C(joinSub G K, momentSub G E K) :=
  ⟨fun x => ⟨fun i => joinVector E (x.1 i), joinVector_mem x.2⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact continuous_joinVector.comp ((continuous_apply i).comp continuous_subtype_val)⟩

theorem joinToMoment_smul (g : ι → G) (x : joinSub G K) :
    joinToMoment G E K (g • x) = g • joinToMoment G E K x :=
  Subtype.ext (funext fun i => joinVector_smul (g i) (x.1 i))

/-- **The map from the free model to `(D(E), S(E))^K` is a homotopy equivalence.** -/
theorem exists_homotopyEquiv_joinToMoment [Finite ι] [CompactSpace G] :
    ∃ e : ContinuousMap.HomotopyEquiv (joinSub G K) (momentSub G E K),
      e.toFun = joinToMoment G E K := by
  have := Lashof.contractible G
  have : ContractibleSpace (closedBall (0 : E) 1) :=
    (convex_closedBall (0 : E) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have h₁ : ∃ e : ContinuousMap.HomotopyEquiv (MilnorJoin G) (closedBall (0 : E) 1),
      e.toFun = joinToDisk G E :=
    ⟨{  toFun := joinToDisk G E
        invFun := .const _ (vertexPoint 0 1)
        left_inv := ContinuousMap.homotopic_of_contractibleSpace _ _
        right_inv := ContinuousMap.homotopic_of_contractibleSpace _ _ }, rfl⟩
  obtain ⟨e, he⟩ := exists_homotopyEquiv_map K (X := fun _ : ι => MilnorJoin G)
    (Y := fun _ : ι => closedBall (0 : E) 1) (A := fun _ => firstOrbit G)
    (B := fun _ => Subtype.val ⁻¹' sphere (0 : E) 1) (fun _ => firstOrbitNDR.isClosed)
    (fun _ => isClosed_sphere.preimage continuous_subtype_val)
    (fun _ => firstOrbitNDR.hasHomotopyExtensionProperty)
    (fun _ => hasHomotopyExtensionProperty_sphere_closedBall) (fun _ => joinToDisk G E)
    (fun _ => h₁) fun _ => isHomotopyEquivOn_joinToDisk
  let j : polyhedralProduct K (fun _ : ι => (Subtype.val ⁻¹' sphere (0 : E) 1 :
      Set (closedBall (0 : E) 1))) ≃ₜ momentSub G E K :=
    { toFun := fun x => ⟨fun i => (x.1 i).1, by
        obtain ⟨σ, hσ, h⟩ := x.2
        exact mem_momentSub.mpr ⟨fun i => mem_closedBall_zero_iff.mp (x.1 i).2, σ, hσ,
          fun i hi => mem_sphere_zero_iff_norm.mp (h i hi)⟩⟩
      invFun := fun x => ⟨fun i => ⟨x.1 i, mem_closedBall_zero_iff.mpr
          ((mem_momentSub.mp x.2).1 i)⟩, by
        obtain ⟨-, σ, hσ, h⟩ := mem_momentSub.mp x.2
        exact ⟨σ, hσ, fun i hi => mem_sphere_zero_iff_norm.mpr (h i hi)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => Continuous.subtype_mk ?_ _) _
        exact (continuous_apply i).comp continuous_subtype_val }
  refine ⟨e.trans j.toHomotopyEquiv, ContinuousMap.ext fun x => ?_⟩
  have h := ContinuousMap.congr_fun he x
  exact congrArg j h

end Disk

/-! ### The comparison for the kernel -/

section Kernel

variable {S G E ι : Type} [CommRing S] [CommGroup G] [TopologicalSpace G] [PowerGroup S G]
  [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E] [MulAction G E]
  [SphereAction G E] [ContinuousSMul G E] [CompactSpace G] [Fintype ι] {d : ℕ}
  {Λ : Matrix (Fin d) ι S} {K : PreAbstractSimplicialComplex ι}

omit [IsTopologicalGroup G] in
/-- A finite power of a compact Lie group is a compact Lie group, for every finite index set. -/
theorem isFiniteDimRealLieGroup_piFintype (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    TopologicalGroup.IsFiniteDimRealLieGroup (ι → G) := by
  let e := (Fintype.equivFin ι).symm
  refine (isFiniteDimRealLieGroup_pi hG (Fintype.card ι)).of_continuousMulEquiv
    { toFun := fun f i => f (e i)
      invFun := fun f i => f (e.symm i)
      left_inv := fun f => funext fun i => congrArg f (e.apply_symm_apply i)
      right_inv := fun f => funext fun i => congrArg f (e.symm_apply_apply i)
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_pi fun i => continuous_apply _
      continuous_invFun := continuous_pi fun i => continuous_apply _ }

variable (E) in
/-- The map of the orbit spaces of the kernel. -/
def joinToToric (K : PreAbstractSimplicialComplex ι) (Λ : Matrix (Fin d) ι S) :
    C(orbitRel.Quotient (characterKernel G Λ) (joinSub G K), toricSpace G E K Λ) :=
  MilnorJoin.onOrbits (joinToMoment G E K) fun g x => joinToMoment_smul g.1 x

/-- The action of the kernel of a characteristic function on `(D(E), S(E))^K` is a numerable
principal action. -/
theorem isNumerablePrincipal_momentSub (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hΛ : IsCharacteristic K Λ) :
    MilnorJoin.IsNumerablePrincipal (characterKernel G Λ) (momentSub G E K) := by
  have := hG.t2Space
  have hT := isFiniteDimRealLieGroup_piFintype (ι := ι) hG
  have hc : IsClosed (characterKernel G Λ : Set (ι → G)) := isClosed_characterKernel Λ
  have : CompactSpace (characterKernel G Λ) := isCompact_iff_compactSpace.mp hc.isCompact
  have : ContinuousSMul (characterKernel G Λ) (momentSub G E K) :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  exact JoinBorel.isNumerablePrincipal_of_free (isFiniteDimRealLieGroup_subgroup_of_isClosed hT
    _ hc) fun g x h => Subtype.ext (eq_one_of_smul_eq hΛ g.2 h)

/-- **The comparison of the orbit spaces of the kernel** of a characteristic function on the free
model and on `(D(E), S(E))^K`: the cohomology rings are isomorphic. -/
theorem bijective_ringPull_joinToToric (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (R : Type) [CommRing R] (hΛ : IsCharacteristic K Λ) :
    Function.Bijective (ringPull R (joinToToric E K Λ : C(_, toricSpace G E K Λ))) := by
  have := hG.t2Space
  have hT := isFiniteDimRealLieGroup_piFintype (ι := ι) hG
  have hc : IsClosed (characterKernel G Λ : Set (ι → G)) := isClosed_characterKernel Λ
  have : CompactSpace (characterKernel G Λ) := isCompact_iff_compactSpace.mp hc.isCompact
  have : ContinuousSMul (characterKernel G Λ) (joinSub G K) :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  have : ContinuousSMul (characterKernel G Λ) (momentSub G E K) :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  have h₁ : MilnorJoin.IsNumerablePrincipal (characterKernel G Λ) (joinSub G K) :=
    MilnorJoin.IsNumerablePrincipal.restrictSubgroup ⟨joinLift G K, joinLift_smul⟩
      (JoinBorel.isNumerablePrincipal_subgroup_of_isClosed hT hc)
  have h₂ := isNumerablePrincipal_momentSub (E := E) hG hΛ
  obtain ⟨e, he⟩ := exists_homotopyEquiv_joinToMoment (G := G) (E := E) (K := K)
  have he' : ∀ x, e x = joinToMoment G E K x := fun x => ContinuousMap.congr_fun he x
  have h := bijective_ringPull_onOrbits R h₁ h₂ e fun g x => by
    rw [he', he']
    exact joinToMoment_smul g.1 x
  have h₃ : MilnorJoin.onOrbits e.toFun (fun (g : characterKernel G Λ) x =>
      (he' _).trans ((joinToMoment_smul g.1 x).trans (congrArg (g • ·) (he' x).symm))) =
        joinToToric E K Λ :=
    ContinuousMap.ext fun x => Quotient.inductionOn x fun x => congrArg (Quotient.mk _) (he' x)
  rwa [← h₃]

end Kernel

end TopComb.QuasitoricManifolds
