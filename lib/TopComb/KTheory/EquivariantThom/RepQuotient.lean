module

public import TopComb.EquivariantHomotopy.StableTheory.ChangeOfGroups
public import TopComb.KTheory.EquivariantPeriodicity.SphereExchange
public import TopComb.KTheory.EquivariantPeriodicity.SphereQuotient
public import TopComb.KTheory.EquivariantThom.IndexMap

/-!
# The K-groups of `S^V ∧ Y` and of `Y × S^V`

Let `Y` be a pointed compact Hausdorff `G`-space with base point `y₀`, for a finite group `G`, and
let `V` be a representation of `G`. The quotient map `Y × S^V → S^V ∧ Y` collapses
`Y × ∞ ∪ y₀ × S^V`. The two parts are retracts of `Y × S^V`, and therefore the pullback
`K̃_G(S^V ∧ Y) → K_G(Y × S^V)` is injective (`TopComb.EquivariantThom.pull_repQuot_injective`), and
its image consists of the elements whose restrictions to `Y × ∞` and to `y₀ × S^V` are zero
(`TopComb.EquivariantThom.exists_pull_repQuot_eq`).

For a complex representation `V` the exchange `S^V ∧ S^V ∧ Y → S^V ∧ S^V ∧ Y` of the two spheres is
homotopic to the identity (`TopComb.EquivariantThom.homotopic_exchangeRep`).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set unitInterval

universe u v

namespace TopComb.EquivariantThom

open BurnsideRing PointedGSpace

variable {G : Type u} [Group G]

/-! ### The product with a representation sphere -/

section Sphere

variable (V : Type) [NormedAddCommGroup V] [DistribMulAction G V]

section Maps

variable (Y : PointedGSpace.{v} G)

/-- The quotient map `Y × S^V → S^V ∧ Y`. -/
def repQuot : Y × OnePoint V →[G] (suspension V).obj Y where
  toFun p := Smash.mk p.2 p.1
  map_smul' _ _ := rfl

theorem continuous_repQuot : Continuous (repQuot V Y) :=
  Collapse.continuous_mk.comp (continuous_snd.prodMk continuous_fst)

/-- The inclusion `Y → Y × S^V`, `y ↦ (y, ∞)`. -/
def inftyIncl (X : Type v) [MulAction G X] : X →[G] X × OnePoint V where
  toFun y := (y, OnePoint.infty)
  map_smul' _ _ := rfl

theorem continuous_inftyIncl (X : Type v) [MulAction G X] [TopologicalSpace X] :
    Continuous (inftyIncl (G := G) V X) := continuous_id.prodMk continuous_const

/-- The product `Y × S^V` as a pointed space. -/
def repProd : PointedGSpace.{v} G :=
  ⟨Y × OnePoint V, (Y.pt, OnePoint.infty), fun g ↦ Prod.ext (Y.smul_pt g) rfl⟩

variable (G) in
/-- The representation sphere as a pointed space in a given universe. -/
def liftSphere : PointedGSpace.{v} G :=
  ⟨ULift.{v} (OnePoint V), ULift.up OnePoint.infty, fun _ ↦ rfl⟩

/-- The subset `Y × ∞ ∪ y₀ × S^V` of `Y × S^V`. -/
def repWedgeSet : SubMulAction G (Y × OnePoint V) where
  carrier := {p | p.1 = Y.pt ∨ p.2 = OnePoint.infty}
  smul_mem' g _ hp := hp.imp (fun h ↦ (congrArg (g • ·) h).trans (Y.smul_pt g))
    fun h ↦ congrArg (g • ·) h

/-- The wedge `Y × ∞ ∪ y₀ × S^V` as a pointed space. -/
def repWedge : PointedGSpace.{v} G :=
  ⟨repWedgeSet V Y, ⟨(Y.pt, OnePoint.infty), .inl rfl⟩,
    fun g ↦ Subtype.ext (Prod.ext (Y.smul_pt g) rfl)⟩

/-- The inclusion of `y₀ × S^V`. -/
def repSphereIn : liftSphere G V ⟶ repWedge V Y :=
  ⟨⟨⟨fun s ↦ ⟨(Y.pt, s.down), .inl rfl⟩, (continuous_const.prodMk
    continuous_uliftDown).subtype_mk _⟩, fun g _ ↦ Subtype.ext (Prod.ext (Y.smul_pt g).symm rfl)⟩,
      rfl⟩

/-- The collapse of `y₀ × S^V`. -/
def repWedgeFst : repWedge V Y ⟶ Y :=
  ⟨⟨⟨fun p ↦ p.1.1, continuous_fst.comp continuous_subtype_val⟩, fun _ _ ↦ rfl⟩, rfl⟩

/-- The inclusion of `Y × ∞`. -/
def repSpaceIn : Y ⟶ repWedge V Y :=
  ⟨⟨⟨fun y ↦ ⟨(y, OnePoint.infty), .inr rfl⟩, (continuous_id.prodMk
    continuous_const).subtype_mk _⟩, fun _ _ ↦ rfl⟩, rfl⟩

/-- The inclusion of the wedge into the product. -/
def repWedgeIncl : repWedge V Y ⟶ repProd V Y :=
  ⟨⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl⟩, rfl⟩

/-- The quotient map, as a pointed map. -/
def repQuotHom : repProd V Y ⟶ (suspension V).obj Y :=
  ⟨⟨⟨repQuot V Y, continuous_repQuot V Y⟩, (repQuot V Y).map_smul⟩, Smash.mk_right _⟩

/-- The projection onto the sphere. -/
def repProdSnd : repProd V Y ⟶ liftSphere G V :=
  ⟨⟨⟨fun p ↦ ULift.up p.2, continuous_uliftUp.comp continuous_snd⟩, fun _ _ ↦ rfl⟩, rfl⟩

/-- The projection onto `Y`. -/
def repProdFst : repProd V Y ⟶ Y := ⟨⟨⟨Prod.fst, continuous_fst⟩, fun _ _ ↦ rfl⟩, rfl⟩

end Maps

variable [ProperSpace V] [ContinuousConstSMul G V] {Y : PointedGSpace.{v} G} (hY : IsCompactT2 Y)
include hY

/-- The suspension `S^V ∧ Y` is a compact Hausdorff `G`-space. -/
theorem isCompactT2_repSuspension : IsCompactT2 ((suspension V).obj Y) where
  compactSpace :=
    have := hY.compactSpace
    compactSpace_repSuspension V Y.smul_pt
  t2Space :=
    have := hY.t2Space
    Smash.t2Space _ _
  continuousConstSMul := ⟨fun g ↦ by
    have := hY.continuousConstSMul
    have := continuousConstSMul_onePoint (G := G) V
    have h : Continuous fun p : Unit × (suspension V).obj Y ↦ g • p.2 := by
      refine Smash.continuous_prod ?_
      have h1 : Continuous fun p : OnePoint V × Y ↦ (g • p.1, g • p.2) :=
        ((continuous_const_smul g).comp continuous_fst).prodMk
          ((continuous_const_smul g).comp continuous_snd)
      exact ((Collapse.continuous_mk.comp h1).comp continuous_snd).congr fun p ↦ rfl
    exact h.comp (continuous_const.prodMk continuous_id : Continuous fun z ↦ ((), z))⟩

theorem isCompactT2_repProd : IsCompactT2 (repProd V Y) where
  compactSpace :=
    have := hY.compactSpace
    inferInstanceAs (CompactSpace (Y × OnePoint V))
  t2Space :=
    have := hY.t2Space
    inferInstanceAs (T2Space (Y × OnePoint V))
  continuousConstSMul := ⟨fun g ↦
    have := hY.continuousConstSMul
    have := continuousConstSMul_onePoint (G := G) V
    ((continuous_const_smul g).comp continuous_fst).prodMk
      ((continuous_const_smul g).comp continuous_snd)⟩

omit [ProperSpace V] [ContinuousConstSMul G V] in
theorem isClosed_repWedgeSet : IsClosed (repWedgeSet V Y : Set (Y × OnePoint V)) :=
  have := hY.t2Space
  (isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd)

theorem isCompactT2_repWedge : IsCompactT2 (repWedge V Y) where
  compactSpace :=
    have : CompactSpace (Y × OnePoint V) := (isCompactT2_repProd V hY).compactSpace
    isCompact_iff_compactSpace.1 (isClosed_repWedgeSet V hY).isCompact
  t2Space :=
    have : T2Space (Y × OnePoint V) := (isCompactT2_repProd V hY).t2Space
    inferInstanceAs (T2Space (repWedgeSet V Y))
  continuousConstSMul := ⟨fun g ↦
    have := (isCompactT2_repProd V hY).continuousConstSMul
    ((continuous_const_smul (T := repProd V Y) g).comp continuous_subtype_val).subtype_mk _⟩

omit hY in
theorem isCompactT2_liftSphere : IsCompactT2 (liftSphere.{u, v} G V) where
  compactSpace := inferInstanceAs (CompactSpace (ULift (OnePoint V)))
  t2Space := inferInstanceAs (T2Space (ULift (OnePoint V)))
  continuousConstSMul := ⟨fun g ↦
    have := continuousConstSMul_onePoint (G := G) V
    continuous_uliftUp.comp ((continuous_const_smul (T := OnePoint V) g).comp
      continuous_uliftDown)⟩

theorem retractWedge_rep : RetractWedge (repSphereIn V Y) (repWedgeFst V Y) (repSpaceIn V Y)
    (repWedgeIncl V Y) (repQuotHom V Y) (repProdSnd V Y) (repProdFst V Y) := by
  have hC := isCompactT2_repWedge V hY
  have hM := isCompactT2_repProd V hY
  have hQ := isCompactT2_repSuspension V hY
  have hS := isCompactT2_liftSphere.{u, v} (G := G) V
  have := hC.compactSpace
  have := hC.t2Space
  have := hM.compactSpace
  have := hM.t2Space
  have := hQ.t2Space
  have := hY.t2Space
  have := hS.compactSpace
  have hw : range (map (repWedgeIncl V Y)).1 = (repWedgeSet V Y : Set (Y × OnePoint V)) :=
    Subtype.range_val
  refine ⟨hC, hY, hM, hQ, hS, ?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact (map (repSphereIn V Y)).1.continuous.isClosedEmbedding fun s s' h ↦
      ULift.down_injective (congrArg (fun p : repWedge V Y ↦ p.1.2) h)
  · refine isCollapse_of_compact (map (repWedgeFst V Y)).1.continuous
      (fun y ↦ ⟨(map (repSpaceIn V Y)).1 y, rfl⟩) (by rintro _ ⟨s, rfl⟩; rfl) fun p p' h hp ↦ ?_
    have hy : p.1.1 ≠ Y.pt := fun hy ↦ hp ⟨ULift.up p.1.2, Subtype.ext (Prod.ext hy.symm rfl)⟩
    have h1 := p.2.resolve_left hy
    have h2 := p'.2.resolve_left fun h' ↦ hy (Eq.trans h h')
    exact Subtype.ext (Prod.ext h (h1.trans h2.symm))
  · exact (isClosed_repWedgeSet V hY).isClosedEmbedding_subtypeVal
  · rw [hw]
    refine isCollapse_of_compact (continuous_repQuot V Y) (fun z ↦ ?_) (fun p hp ↦ ?_)
      fun p p' h hp ↦ ?_
    · induction z using Smash.mk_induction with
      | h s y => exact ⟨(y, s), rfl⟩
    · exact smash_mk_eq_pt_iff.2 hp.symm
    · obtain ⟨h1, h2⟩ := not_or.1 hp
      obtain ⟨h3, h4⟩ := (smash_mk_eq_iff h2 h1).1 h
      exact Prod.ext h4 h3

variable [Finite G]

variable {V} in
/-- The pullback `K̃_G(S^V ∧ Y) → K_G(Y × S^V)` is injective. -/
theorem pull_repQuot_injective {z z' : reducedContinuousK ((suspension V).obj Y)}
    (h : pullContinuousK (repQuot V Y) (continuous_repQuot V Y) z.1 =
      pullContinuousK (repQuot V Y) (continuous_repQuot V Y) z'.1) : z = z' :=
  reducedKMap_injective_of_retracts (retractWedge_rep V hY) (Subtype.ext h)

variable {V} in
/-- The image of the pullback `K̃_G(S^V ∧ Y) → K_G(Y × S^V)` consists of the elements whose
restrictions to `Y × ∞` and to `y₀ × S^V` are zero. -/
theorem exists_pull_repQuot_eq {u : ContinuousK G (Y × OnePoint V)}
    (h1 : pullContinuousK (inftyIncl V Y) (continuous_inftyIncl V Y) u = 0)
    (h2 : pullContinuousK (prodMap (OnePoint V) (baseMap Y))
      (continuous_prodMap (baseMap Y) continuous_const) u = 0) :
    ∃ z : reducedContinuousK ((suspension V).obj Y),
      pullContinuousK (repQuot V Y) (continuous_repQuot V Y) z.1 = u := by
  have h3 : u ∈ reducedContinuousK (repProd V Y) := by
    refine mem_reducedContinuousK.2 ((pullContinuousK_comp (baseMap Y) continuous_const
      (inftyIncl V Y) (continuous_inftyIncl V Y) u).trans ?_)
    rw [h1, map_zero]
  have h4 : reducedKMap (repSphereIn V Y ≫ repWedgeIncl V Y) ⟨u, h3⟩ = 0 := by
    let k : ULift.{v} (OnePoint V) →[G] PUnit.{1} × OnePoint V :=
      ⟨fun s ↦ (PUnit.unit, s.down), fun _ _ ↦ rfl⟩
    refine Subtype.ext ((pullContinuousK_comp k (continuous_const.prodMk continuous_uliftDown)
      (prodMap (OnePoint V) (baseMap Y)) (continuous_prodMap (baseMap Y) continuous_const)
        u).trans ?_)
    rw [h2, map_zero]
    rfl
  obtain ⟨z, hz⟩ := exists_reducedKMap_eq_of_retracts (retractWedge_rep V hY) h4 (Subtype.ext h1)
  exact ⟨z, congrArg Subtype.val hz⟩

end Sphere

/-! ### The exchange of two representation spheres -/

section Exchange

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The isomorphism `½(1 + c) + ½(1 - c) T` of `V ⊕ V` for the exchange `T`. -/
def repExchange (c : Circle) : (V × V) ≃ₗ[ℂ] (V × V) where
  toFun p := (((1 + (c : ℂ)) / 2) • p.1 + ((1 - (c : ℂ)) / 2) • p.2,
    ((1 - (c : ℂ)) / 2) • p.1 + ((1 + (c : ℂ)) / 2) • p.2)
  invFun p := (((1 + ((c⁻¹ : Circle) : ℂ)) / 2) • p.1 + ((1 - ((c⁻¹ : Circle) : ℂ)) / 2) • p.2,
    ((1 - ((c⁻¹ : Circle) : ℂ)) / 2) • p.1 + ((1 + ((c⁻¹ : Circle) : ℂ)) / 2) • p.2)
  map_add' p q := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; module)
    (by simp only [Prod.fst_add, Prod.snd_add]; module)
  map_smul' a p := Prod.ext
    (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; module)
    (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; module)
  left_inv p := by
    have h : ((c⁻¹ : Circle) : ℂ) * (c : ℂ) = 1 := by rw [← Circle.coe_mul, inv_mul_cancel]; rfl
    refine Prod.ext ?_ ?_
    · linear_combination (norm := module) h • ((1 / 2 : ℂ) • (p.1 - p.2))
    · linear_combination (norm := module) h • ((1 / 2 : ℂ) • (p.2 - p.1))
  right_inv p := by
    have h : ((c⁻¹ : Circle) : ℂ) * (c : ℂ) = 1 := by rw [← Circle.coe_mul, inv_mul_cancel]; rfl
    refine Prod.ext ?_ ?_
    · linear_combination (norm := module) h • ((1 / 2 : ℂ) • (p.1 - p.2))
    · linear_combination (norm := module) h • ((1 / 2 : ℂ) • (p.2 - p.1))

theorem repExchange_one (p) : repExchange V 1 p = p := Prod.ext
  (by change ((1 + ((1 : Circle) : ℂ)) / 2) • p.1 + ((1 - ((1 : Circle) : ℂ)) / 2) • p.2 = p.1
      rw [Circle.coe_one]; module)
  (by change ((1 - ((1 : Circle) : ℂ)) / 2) • p.1 + ((1 + ((1 : Circle) : ℂ)) / 2) • p.2 = p.2
      rw [Circle.coe_one]; module)

theorem repExchange_neg_one {c : Circle} (hc : (c : ℂ) = -1) (p) :
    repExchange V c p = p.swap := Prod.ext
  (by change ((1 + (c : ℂ)) / 2) • p.1 + ((1 - (c : ℂ)) / 2) • p.2 = p.2
      rw [hc]; module)
  (by change ((1 - (c : ℂ)) / 2) • p.1 + ((1 + (c : ℂ)) / 2) • p.2 = p.1
      rw [hc]; module)

theorem continuous_repExchange :
    Continuous fun p : I × (V × V) ↦ repExchange V (Circle.exp (Real.pi * p.1)) p.2 := by
  have hc : Continuous fun p : I × (V × V) ↦
      ((Circle.exp (Real.pi * p.1) : Circle) : ℂ) := by fun_prop
  have h1 : Continuous fun p : I × (V × V) ↦ p.2.1 := continuous_fst.comp continuous_snd
  have h2 : Continuous fun p : I × (V × V) ↦ p.2.2 := continuous_snd.comp continuous_snd
  refine Continuous.prodMk ?_ ?_
  · exact (((continuous_const.add hc).div_const 2).smul h1).add
      (((continuous_const.sub hc).div_const 2).smul h2)
  · exact (((continuous_const.sub hc).div_const 2).smul h1).add
      (((continuous_const.add hc).div_const 2).smul h2)

variable [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
  (Y : PointedGSpace.{v} G)

/-- The exchange `S^V ∧ S^V ∧ Y → S^V ∧ S^V ∧ Y`. -/
def exchangeRep : (suspension V).obj ((suspension V).obj Y) ⟶
    (suspension V).obj ((suspension V).obj Y) := twistMap Y.smul_pt V V

omit [SMulCommClass G ℂ V] in
theorem exchangeRep_mk (s t : OnePoint V) (y : Y) :
    (map (exchangeRep V Y)).1 (Smash.mk s (Smash.mk t y)) = Smash.mk t (Smash.mk s y) :=
  twistMap_mk Y.smul_pt s t y

/-- **The exchange of two complex representation spheres is homotopic to the identity.** -/
theorem homotopic_exchangeRep : Homotopic (exchangeRep V Y) (𝟙 _) := by
  have h := homotopic_sphereSumMap Y.smul_pt (LinearEquiv.refl ℝ (V × V)) (swapIso V V ℝ)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun t ↦ (repExchange V (Circle.exp (Real.pi * t))).restrictScalars ℝ)
    (continuous_repExchange V)
    (fun t g w ↦ Prod.ext
      (by change _ • (g • w.1) + _ • (g • w.2) = g • (_ • w.1 + _ • w.2)
          rw [smul_add, smul_comm g, smul_comm g])
      (by change _ • (g • w.1) + _ • (g • w.2) = g • (_ • w.1 + _ • w.2)
          rw [smul_add, smul_comm g, smul_comm g]))
    (fun w ↦ by
      change repExchange V (Circle.exp (Real.pi * 0)) w = w
      rw [mul_zero, Circle.exp_zero, repExchange_one])
    (fun w ↦ repExchange_neg_one V (by
      change ((Circle.exp (Real.pi * 1) : Circle) : ℂ) = -1
      rw [mul_one, Circle.coe_exp, Complex.exp_pi_mul_I]) w)
  have h1 := PointedEquivariantHomotopic.comp (PointedEquivariantHomotopic.refl
    (assocInv (V := V) (A := V) Y.smul_pt)) h
  have h2 : (assocInv (V := V) (A := V) Y.smul_pt).comp (assocMap Y.smul_pt) = .id G _ :=
    Subtype.ext (EquivariantMap.ext fun z ↦ assocInv_assocMap Y.smul_pt z)
  exact Homotopic.symm (h2 ▸ h1 : PointedEquivariantHomotopic (.id G _) _)

end Exchange

end TopComb.EquivariantThom
