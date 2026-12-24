module

public import TopComb.EquivariantHomotopy.StableStemSplitting.StemBasis

/-!
# The transfer map of a finite `G`-set

Let `S` be a finite `G`-set which is embedded in a representation `V` of the finite group `G`, with
disjoint balls about the points of `S` (`TopComb.SeparatedPoints`). The **transfer map**

`S^V → S^V ∧ S⁺`

(`TopComb.SeparatedPoints.transferMap`) sends a point `v` of the ball about `s` to `q_s(v) ∧ s`,
where `q_s` is the collapse onto this ball, and the complement of the balls to the base point. This
is the composition `S^V → M(ν) → M⁺ ∧ S^V` of T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, p. 157, for the zero-dimensional manifold `M = S`.

* The composite with the projection `S^V ∧ S⁺ → S^V` is the index map, and represents `I(S)`
  (`TopComb.SeparatedPoints.zeroStemEquiv_map_transferClass`).
* The transfer map of an orbit `S ≅ G/H` represents the image of the class of the identity under the
  extension homomorphism (6.13), `ω₀ᴴ(S⁰; S⁰) → ω₀ᴳ(S⁰; S⁺)`
  (`TopComb.SeparatedPoints.transferClass_eq_orbitUnit`). For `G = W`, `S = W` this gives the
  representative `S^V → W⁺ ∧ S^V → EW⁺ ∧ S^V` of the element `1_H` in the proof of (8.5), p. 158
  (`TopComb.SeparatedPoints.map_transferClass_eq_freeUnit`), and `ζ_H(1_H)` is represented by the
  composite `S^V → S^V ∧ (G/H)⁺ → S^V` (`TopComb.stemSplitting_freeUnit_eq_transferClass`).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

universe u

attribute [local instance] continuousConstSMul_of_discreteSpace realSMulCommClass_of_complex

namespace SeparatedPoints

/-! ### The transfer map -/

section Map

variable {G : Type*} [Group G] {S V : Type*} [MulAction G S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V] (a : SeparatedPoints G S V)

open Classical in
/-- The underlying function of the transfer map. -/
def transferFun (x : OnePoint V) : RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := S)) :=
  if h : ∃ s, x ∈ a.ball s then Smash.mk (a.collapse h.choose x) (Sum.inl h.choose)
  else Smash.base

/-- In the ball about `s` the transfer map is `x ↦ q_s(x) ∧ s`. -/
theorem transferFun_of_mem {s : S} {x : OnePoint V} (h : x ∈ a.ball s) :
    a.transferFun x = Smash.mk (a.collapse s x) (Sum.inl s) := by
  have h1 : ∃ s, x ∈ a.ball s := ⟨s, h⟩
  have h2 : h1.choose = s := by
    by_contra h3
    exact disjoint_left.1 (a.disjoint_ball h3) h1.choose_spec h
  rw [transferFun, dite_eq_left h1, h2]

/-- Outside the balls the transfer map has the base point as value. -/
theorem transferFun_of_notMem {x : OnePoint V} (h : ∀ s, x ∉ a.ball s) :
    a.transferFun x = Smash.base :=
  dite_eq_right fun ⟨s, hs⟩ ↦ h s hs

/-- The transfer map is continuous. -/
theorem continuous_transferFun [TopologicalSpace S] [Finite S] [FiniteDimensional ℝ V] :
    Continuous a.transferFun := by
  let C : Option S → Set (OnePoint V) := fun o ↦ o.elim {x | ∀ s, a.collapse s x = ∞} a.ball
  have hC : ∀ x, ∃ o, x ∈ C o := fun x ↦ by
    by_cases h : ∃ s, x ∈ a.ball s
    · obtain ⟨s, hs⟩ := h
      exact ⟨Option.some s, hs⟩
    · exact ⟨none, fun s ↦ a.collapse_eq_infty fun hs ↦ h ⟨s, hs⟩⟩
  refine (locallyFinite_of_finite C).continuous (eq_univ_of_forall fun x ↦ mem_iUnion.2 (hC x))
    (fun o ↦ ?_) fun o ↦ ?_
  · cases o with
    | none =>
      change IsClosed {x | ∀ s, a.collapse s x = ∞}
      rw [ofPred_forall]
      exact isClosed_iInter fun s ↦ isClosed_eq (a.continuous_collapse s) continuous_const
    | some s => exact a.isClosed_ball s
  · cases o with
    | none =>
      refine (continuousOn_const (c := Smash.base)).congr fun x hx ↦ ?_
      by_cases h : ∃ s, x ∈ a.ball s
      · obtain ⟨s, hs⟩ := h
        refine (a.transferFun_of_mem hs).trans ?_
        rw [hx s]
        exact Smash.mk_left _
      · exact a.transferFun_of_notMem fun s hs ↦ h ⟨s, hs⟩
    | some s =>
      have h1 : Continuous fun x : OnePoint V ↦ (Smash.mk (a.collapse s x) (Sum.inl s) :
          RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := S))) :=
        Collapse.continuous_mk.comp ((a.continuous_collapse s).prodMk continuous_const)
      exact h1.continuousOn.congr fun x hx ↦ a.transferFun_of_mem hx

/-- The transfer map is equivariant. -/
theorem transferFun_smul [SMulCommClass G ℝ V] (g : G) (x : OnePoint V) :
    a.transferFun (g • x) = g • a.transferFun x := by
  by_cases h : ∃ s, x ∈ a.ball s
  · obtain ⟨s, hs⟩ := h
    rw [a.transferFun_of_mem hs, a.transferFun_of_mem (a.smul_mem_ball g hs), collapse,
      a.point_smul]
    exact congrArg (fun y ↦ Smash.mk y (Sum.inl (g • s)))
      (sphereBallMap_smul_smul a.norm_smul g 0 x)
  · rw [a.transferFun_of_notMem fun s hs ↦ h ⟨s, hs⟩, a.transferFun_of_notMem fun s hs ↦ ?_]
    · exact (Smash.smul_base g).symm
    · have h1 := a.smul_mem_ball g⁻¹ hs
      rw [inv_smul_smul] at h1
      exact h ⟨_, h1⟩

variable [TopologicalSpace S] [Finite S] [FiniteDimensional ℝ V] [SMulCommClass G ℝ V]

/-- **The transfer map** `S^V → S^V ∧ S⁺` of a finite `G`-set `S ⊆ V` (T. tom Dieck, *Transformation
Groups*, p. 157, for `M = S`): in the ball about `s ∈ S` it is `v ↦ q_s(v) ∧ s`, where `q_s` is the
collapse onto the ball, and it sends the complement of the balls to the base point. -/
def transferMap : PointedEquivariantMap G (OnePoint V)
    (RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := S))) ∞ Smash.base :=
  ⟨⟨⟨a.transferFun, a.continuous_transferFun⟩, a.transferFun_smul⟩,
    a.transferFun_of_notMem fun _ h ↦ by
      obtain ⟨v, -, hv⟩ := h
      exact OnePoint.coe_ne_infty v hv⟩

/-- The projection `S⁺ → S⁰` which sends `S` to `1`. -/
def _root_.TopComb.AddBasepoint.toZeroSphere (G : Type*) [Group G] (S : Type*) [TopologicalSpace S]
    [MulAction G S] : PointedEquivariantMap G (AddBasepoint S) ZeroSphere.{u} (Sum.inr ())
      (Sum.inr ()) :=
  ⟨⟨⟨Sum.map (fun _ ↦ PUnit.unit) id, continuous_const.sumMap continuous_id⟩, fun g t ↦ by
    rcases t with t | t <;> rfl⟩, rfl⟩

/-- **The composite of the transfer map with the projection** `S^V ∧ S⁺ → S^V ∧ S⁰` is the index
map (T. tom Dieck, *Transformation Groups*, p. 157). -/
theorem projection_transferMap (x : OnePoint V) :
    (repSmashMap AddBasepoint.smul_base (ZeroSphere.fix.{u} G) V
      (AddBasepoint.toZeroSphere.{u} G S)).1 (a.transferMap.1 x) =
        Smash.mk (a.indexMap.1 x) (Sum.inl PUnit.unit) := by
  by_cases h : ∃ s, x ∈ a.ball s
  · obtain ⟨s, hs⟩ := h
    refine (congrArg _ (a.transferFun_of_mem hs)).trans ?_
    exact congrArg (fun y ↦ Smash.mk y (Sum.inl PUnit.unit)) (a.indexFun_of_mem hs).symm
  · refine (congrArg _ (a.transferFun_of_notMem fun s hs ↦ h ⟨s, hs⟩)).trans ?_
    refine (repSmashMap AddBasepoint.smul_base (ZeroSphere.fix.{u} G) V
      (AddBasepoint.toZeroSphere.{u} G S)).2.trans
        ((Smash.mk_left (Sum.inl PUnit.unit)).symm.trans ?_)
    exact congrArg (fun y ↦ Smash.mk y (Sum.inl PUnit.unit))
      (a.indexFun_of_notMem fun s hs ↦ h ⟨s, hs⟩).symm

/-- The map `S^V ∧ S⁰ ≅ S^V → S^V ∧ S⁺` of the transfer map. -/
def transferRep : PointedEquivariantMap G (RepSuspension G V (ZeroSphere.fix.{u} G))
    (RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := S))) Smash.base Smash.base :=
  Smash.desc _ _ Smash.smul_base
    (fun x t ↦ Sum.elim (fun _ ↦ a.transferMap.1 x) (fun _ ↦ Smash.base) t)
    (continuous_prod_of_discrete_right.2 fun t ↦ by
      rcases t with t | t
      · exact a.transferMap.1.continuous
      · exact continuous_const)
    (fun g x t ↦ by
      rcases t with t | t
      · exact a.transferMap.1.map_smul g x
      · exact (Smash.smul_base g).symm)
    (fun t ↦ by
      rcases t with t | t
      · exact a.transferMap.2
      · rfl) fun _ ↦ rfl

end Map

/-! ### The stable class of the transfer map -/

section Class

variable {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {S V : Type*} [TopologicalSpace S] [DiscreteTopology S] [MulAction G S] [Finite S]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V] (a : SeparatedPoints G S V)

/-- **The class** in `ω₀ᴳ(S⁰; S⁺)` of the transfer map of a finite `G`-set `S`. -/
def transferClass :
    StableClasses (ZeroSphere.fix.{u} G) (AddBasepoint.smul_base (G := G) (Z := S)) :=
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  stableClass (V := V) (.mk a.transferRep)

variable {H : Subgroup G} {s : S}

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [DiscreteTopology S]
  [TopologicalSpace S] [Finite S] in
/-- The collapse onto the ball about a point `s` with isotropy group `H`, as an `H`-map, is
homotopic to the identity. -/
theorem exists_collapse_homotopic (hs : IsOrbitPoint H s) :
    ∃ q : PointedEquivariantMap H (OnePoint V) (OnePoint V) ∞ ∞, (∀ x, q.1 x = a.collapse s x) ∧
      PointedEquivariantHomotopic q (.id H ∞) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have hfix : ∀ h ∈ H, h • a.point s = a.point s := fun h hh ↦
    (a.point_smul h s).symm.trans (congrArg a.point (hs.smul_eq h hh))
  have hsep : ∀ g ∉ H, 2 * a.radius < ‖g • a.point s - a.point s‖ := fun g hg ↦ by
    rw [← a.point_smul]
    exact a.separated _ _ fun h ↦ hg ((hs.smul_eq_iff g).1 h)
  exact ⟨_, fun _ ↦ rfl, ballCollapse_homotopic (H := H) a.norm_smul hfix (a.norm_point_le s)
    a.radius_pos a.radius_le hsep⟩

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [Finite S] [FiniteDimensional ℂ V]
  [SMulCommClass G ℂ V] in
/-- The composite of the transfer map with the projection `r_s : S⁺ → S⁰` is `q_s ∧ id`, where `q_s`
is the collapse onto the ball about `s`. -/
theorem orbitPointProjection_transferFun (hs : ∀ h ∈ H, h • s = s) (x : OnePoint V) :
    (repSmashMap (resFix H AddBasepoint.smul_base) (resFix H (ZeroSphere.fix.{u} G)) V
      (orbitPointProjection.{u} hs)).1 ((toRes H AddBasepoint.smul_base V).1 (a.transferFun x)) =
        Smash.mk (a.collapse s x) (Sum.inl PUnit.unit) := by
  let P := (repSmashMap (resFix H AddBasepoint.smul_base) (resFix H (ZeroSphere.fix.{u} G)) V
      (orbitPointProjection.{u} hs)).comp (toRes H (AddBasepoint.smul_base (G := G) (Z := S)) V)
  have hbase (h : x ∉ a.ball s) : (Smash.mk (a.collapse s x) (Sum.inl PUnit.unit) :
      RepSuspension H V (resFix H (ZeroSphere.fix.{u} G))) = Smash.base :=
    (congrArg (fun y ↦ Smash.mk y (Sum.inl PUnit.unit)) (a.collapse_eq_infty h)).trans
      (Smash.mk_left _)
  have hP (t : S) : P.1 (Smash.mk (a.collapse t x) (Sum.inl t)) =
      Smash.mk (a.collapse t x) ((orbitPointProjection.{u} hs).1 (Sum.inl t)) := rfl
  change P.1 (a.transferFun x) = _
  by_cases h : ∃ t, x ∈ a.ball t
  · obtain ⟨t, ht⟩ := h
    rw [a.transferFun_of_mem ht, hP]
    by_cases hts : t = s
    · subst hts
      rw [orbitPointProjection_self]
    · rw [orbitPointProjection_of_ne hs hts,
        hbase fun h ↦ disjoint_left.1 (a.disjoint_ball hts) ht h]
      exact Smash.mk_right _
  · rw [a.transferFun_of_notMem fun t ht ↦ h ⟨t, ht⟩, hbase fun hs' ↦ h ⟨s, hs'⟩]
    exact P.2

/-- **The transfer map of an orbit and the extension homomorphism** (T. tom Dieck, *Transformation
Groups*, pp. 157–158): the transfer map `S^V → S^V ∧ S⁺` of an orbit `S = Gs ≅ G/H` represents the
image of the class of the identity under the extension homomorphism (6.13)
`ω₀ᴴ(S⁰; S⁰) → ω₀ᴳ(S⁰; S⁺)`. -/
theorem transferClass_eq_orbitUnit (hs : IsOrbitPoint H s) :
    a.transferClass = StableClasses.orbitUnit.{u} hs := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  refine StableClasses.eq_orbitUnit hs ?_
  rw [StableClasses.orbitProjectionHom_apply, transferClass, StableClasses.res_stableClass,
    resRep_mk, StableClasses.map_stableClass_of, repClassesMap_mk,
    ← StableClasses.stableClass_mk_repSmashMap (V := V)]
  refine congrArg stableClass (PointedEquivariantHomotopyClasses.mk_eq_mk_iff.2 ?_)
  obtain ⟨q, hq, hq'⟩ := a.exists_collapse_homotopic hs
  refine Eq.mp ?_ (smashLeft_homotopic onePoint_smul_infty onePoint_smul_infty
    (resFix H (ZeroSphere.fix.{u} G)) hq')
  refine congrArg₂ PointedEquivariantHomotopic (Smash.map_ext fun x t ↦ ?_)
    (Smash.map_ext fun x t ↦ rfl)
  rcases t with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · refine Eq.trans ?_ (a.orbitPointProjection_transferFun hs.smul_eq x).symm
    exact congrArg (fun y ↦ Smash.mk y (Sum.inl PUnit.unit)) (hq x)
  · exact (Smash.map_mk_right _ x).trans (Smash.map_mk_right _ x).symm

end Class

/-! ### The transfer map and the index -/

section Index

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {S V : Type} [TopologicalSpace S] [DiscreteTopology S] [MulAction G S] [Finite S]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V] (a : SeparatedPoints G S V)

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [DiscreteTopology S] in
/-- The image of the class of the transfer map in `ω₀ᴳ` is the class of the index map. -/
theorem zeroStemEquiv_map_transferClass_eq_stemClass :
    zeroStemEquiv G (StableClasses.map (.id G _) (AddBasepoint.toZeroSphere.{0} G S)
      a.transferClass) = stemClass a.indexMap := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  rw [zeroStemEquiv_apply, StableClasses.map_map, transferClass, StableClasses.map_stableClass_of,
    repClassesMap_mk, stemClass, smashZeroClass]
  refine congrArg (fun F ↦ stableClass (PointedEquivariantHomotopyClasses.mk F))
    (Smash.map_ext fun x t ↦ ?_)
  rcases sphereZero_cases t with rfl | rfl
  · exact (Smash.map_mk_right _ x).trans (Smash.map_mk_right _ x).symm
  · have h1 : (repSmashMap AddBasepoint.smul_base (smul_infty_sphereZero G) V
        ((zeroSphereToSphere.{0} G).comp (AddBasepoint.toZeroSphere.{0} G S))).1
          (a.transferMap.1 x) = (repSmashMap (ZeroSphere.fix.{0} G) (smul_infty_sphereZero G) V
            (zeroSphereToSphere.{0} G)).1 ((repSmashMap AddBasepoint.smul_base
              (ZeroSphere.fix.{0} G) V (AddBasepoint.toZeroSphere.{0} G S)).1
                (a.transferMap.1 x)) := by
      rw [repSmashMap_comp (hx₀' := ZeroSphere.fix.{0} G)]
      rfl
    refine h1.trans ((congrArg _ (a.projection_transferMap.{0} x)).trans ?_)
    rfl

omit [TopologicalSpace G] [DiscreteTopology G] [DiscreteTopology S] in
/-- **The transfer map and the index** (T. tom Dieck, *Transformation Groups*, p. 157): the
composition of the transfer map of `S` with the projection `S^V ∧ S⁺ → S^V` represents `I(S)`. -/
theorem zeroStemEquiv_map_transferClass (hV : 0 < finrank ℝ (repFixed V (⊤ : Subgroup G))) :
    zeroStemEquiv G (StableClasses.map (.id G _) (AddBasepoint.toZeroSphere.{0} G S)
      a.transferClass) = stemIndex G S :=
  a.zeroStemEquiv_map_transferClass_eq_stemClass.trans (stemClass_indexMap a hV)

end Index

/-! ### The element `1_H` -/

section FreeUnit

variable {W : Type*} [Group W] [Finite W] [TopologicalSpace W] [DiscreteTopology W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction W V] [SMulCommClass W ℂ V] (a : SeparatedPoints W W V)
  {E : Type*} [TopologicalSpace E] [MulAction W E]

/-- **A representative of the element** `1 ∈ ω₀ᵂ(S⁰; E⁺)` (T. tom Dieck, *Transformation Groups*,
p. 158): it is represented by the composite `S^V → S^V ∧ W⁺ → S^V ∧ E⁺` of the transfer map of the
orbit `W ⊆ V` and the map induced by `W → E`, `w ↦ we`. -/
theorem map_transferClass_eq_freeUnit (e : E) :
    StableClasses.map (.id W _) (freeOrbitMap e) (transferClass.{u} a) = freeUnit.{u} e := by
  rw [a.transferClass_eq_orbitUnit isOrbitPoint_one]
  rfl

end FreeUnit

end SeparatedPoints

/-- **The element** `ζ_H(1_H)` **and the transfer map of the orbit** `G/H` (T. tom Dieck,
*Transformation Groups*, proof of (8.5), p. 158): for each embedding of `G/H` in a complex
representation `V` the element `ζ_H(1_H)` of `ω₀ᴳ` is represented by the composite
`S^V → S^V ∧ (G/H)⁺ → S^V` of the transfer map and the projection. -/
theorem stemSplitting_freeUnit_eq_transferClass {G : Type} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] (H : Subgroup G) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
    (a : SeparatedPoints G (G ⧸ H) V) {E : Type} [TopologicalSpace E]
    [MulAction (NormalizerQuotient H) E] [ContinuousSMul (NormalizerQuotient H) E] (e : E) :
    stemSplitting H E (freeUnit.{0} e) = zeroStemEquiv G (StableClasses.map (.id G _)
      (AddBasepoint.toZeroSphere.{0} G (G ⧸ H)) a.transferClass) := by
  rw [stemSplitting_apply, zeroSphereSplitting_freeUnit,
    a.transferClass_eq_orbitUnit (isOrbitPoint_quotient H)]
  refine congrArg (fun f ↦ zeroStemEquiv G (StableClasses.map (.id G _) f _)) ?_
  exact (isOrbitPoint_quotient H).ext_map
    ((isOrbitPoint_quotient H).lift_self (ZeroSphere.fix.{0} G) _ _)

end TopComb
