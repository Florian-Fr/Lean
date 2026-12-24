module

public import TopComb.Cohomology.AlexanderDuality.LinkingCircle
public import TopComb.TransformationGroups.KnotSpaceClass
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.HomologyLift
public import TauCeti.AlgebraicTopology.UniversalCover.Action
public import TauCeti.Topology.Circle.FreeLoop
public import Mathlib.Topology.PartitionOfUnity

/-!
# Maps to the circle and the first homology group

For a path-connected space `Y`, a map `γ : Y → S¹` has a winding number on each loop, hence defines
a homomorphism `H₁(Y; ℤ) → ℤ` (`TopComb.circlePairing`). If `Y` is locally path connected and
semilocally simply connected, normal and paracompact, for instance a connected manifold, then this
is a bijection from the homotopy classes of maps `Y → S¹` to `Hom(H₁(Y; ℤ), ℤ)`, that is
`[Y, S¹] = H¹(Y; ℤ)`; this is used in Section V.10 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 284.

* `TopComb.circlePairing_eq_iff_homotopic`: two maps are homotopic exactly when their homomorphisms
  agree. A map with the homomorphism `0` lifts to `ℝ` by the lifting criterion.
* `TopComb.exists_circlePairing_eq`: every homomorphism occurs. The universal covering `E → Y` has a
  map `f : E → ℝ` with `f(g e) = f(e) + φ(g)`, glued from the sheets by a partition of unity,
  and `e^{2πi f}` descends to `Y`.
* `TopComb.exists_circlePairing_generator`: the value on a generator of `H₁(S¹; ℤ)` of a map
  `S¹ → S¹` is its degree up to sign.
-/

@[expose] public section

noncomputable section

open Set Function Topology TauCeti CategoryTheory unitInterval

open TopComb.AlexanderDuality (intModule singularHomology singularHomologyMap)

namespace TopComb

variable {Y : Type} [TopologicalSpace Y]

/-! ### The pairing of maps to the circle with first homology -/

/-- The degree as a homomorphism from the fundamental group of the circle. -/
def degreeHom (x : Circle) : FundamentalGroup Circle x →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (Quotient.lift Circle.degree
    (fun _ _ h => Circle.degree_eq_of_homotopic h) g.toPath)
  map_one' := congrArg Multiplicative.ofAdd (Circle.degree_refl x)
  map_mul' g h := by
    obtain ⟨p, hp⟩ := Quotient.exists_rep g.toPath
    obtain ⟨q, hq⟩ := Quotient.exists_rep h.toPath
    obtain rfl : g = FundamentalGroup.fromPath ⟦p⟧ := by rw [hp]
    obtain rfl : h = FundamentalGroup.fromPath ⟦q⟧ := by rw [hq]
    exact congrArg Multiplicative.ofAdd ((Circle.degree_trans q p).trans (add_comm _ _))

theorem degreeHom_mk {x : Circle} (l : Path x x) :
    (degreeHom x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).toAdd =
      Circle.degree l :=
  rfl

/-- **The class in `H₁(Y; ℤ)` of a loop.** -/
def loopHomology {y : Y} (l : Path y y) : singularHomology intModule 1 (TopCat.of Y) :=
  HurewiczOne.H₁AddEquivHomology (TopCat.of Y) (HurewiczOne.loopClass l)

theorem singularHomologyMap_loopHomology {Z : Type} [TopologicalSpace Z] (f : C(Y, Z)) {y : Y}
    (l : Path y y) :
    singularHomologyMap intModule 1 (TopCat.ofHom f) (loopHomology l) =
      loopHomology (l.map f.continuous) :=
  ContinuousMap.singularHomologyMap_loopClass f l

/-- In a path-connected space every class of `H₁` is the class of a loop at the base point. -/
theorem exists_loopHomology_eq [PathConnectedSpace Y] (y : Y)
    (z : singularHomology intModule 1 (TopCat.of Y)) : ∃ l : Path y y, loopHomology l = z := by
  obtain ⟨b, hb⟩ := (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of Y) y).surjective z
  obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of b
  obtain ⟨l, hl⟩ := Quotient.exists_rep g.toPath
  obtain rfl : g = FundamentalGroup.fromPath ⟦l⟧ := by rw [hl]
  exact ⟨l, (HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of Y) l).symm.trans hb⟩

/-- The degree as a homomorphism `H₁(S¹; ℤ) → ℤ`. -/
def circleHomologyDegree : singularHomology intModule 1 (TopCat.of Circle) →+ ℤ :=
  HurewiczOne.homologyLift (X := Circle) 1 (degreeHom 1)

theorem circleHomologyDegree_loopHomology {x : Circle} (l : Path x x) :
    circleHomologyDegree (loopHomology l) = Circle.degree l := by
  let p : Path x 1 := PathConnectedSpace.somePath x 1
  have h := HurewiczOne.hurewiczHomologyAddEquiv_fundamentalGroupMulEquivOfPath
    (X := TopCat.of Circle) p (FundamentalGroup.fromPath ⟦l⟧)
  have h₁ : loopHomology (p.symm.trans (l.trans p)) = loopHomology l :=
    (HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of Circle) _).symm.trans
      (h.trans (HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of Circle) l))
  rw [← h₁]
  exact (HurewiczOne.homologyLift_H₁AddEquivHomology_loopClass (degreeHom 1) _).trans
    ((degreeHom_mk _).trans (Circle.degree_symm_trans_trans l p))

/-- **The homomorphism `H₁(Y; ℤ) → ℤ` of a map `γ : Y → S¹`**: the degree of `γ_*(z)`. -/
def circlePairing (γ : C(Y, Circle)) : singularHomology intModule 1 (TopCat.of Y) →+ ℤ :=
  circleHomologyDegree.comp
    (singularHomologyMap intModule 1 (TopCat.ofHom γ)).hom.toAddMonoidHom

theorem circlePairing_apply (γ : C(Y, Circle)) (z : singularHomology intModule 1 (TopCat.of Y)) :
    circlePairing γ z =
      circleHomologyDegree (singularHomologyMap intModule 1 (TopCat.ofHom γ) z) :=
  rfl

theorem circlePairing_loopHomology (γ : C(Y, Circle)) {y : Y} (l : Path y y) :
    circlePairing γ (loopHomology l) = Circle.degree (l.map γ.continuous) := by
  rw [circlePairing_apply, singularHomologyMap_loopHomology, circleHomologyDegree_loopHomology]

/-- The pairing is natural. -/
theorem circlePairing_map {Z : Type} [TopologicalSpace Z] (γ : C(Z, Circle)) (f : C(Y, Z))
    (z : singularHomology intModule 1 (TopCat.of Y)) :
    circlePairing γ (singularHomologyMap intModule 1 (TopCat.ofHom f) z) =
      circlePairing (γ.comp f) z :=
  congrArg circleHomologyDegree
    (ConcreteCategory.congr_hom
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj intModule).map_comp
        (TopCat.ofHom f) (TopCat.ofHom γ)) z).symm

/-- Homotopic maps to the circle define the same homomorphism on a path-connected space. -/
theorem circlePairing_congr [PathConnectedSpace Y] {γ δ : C(Y, Circle)} (h : γ.Homotopic δ) :
    circlePairing γ = circlePairing δ := by
  obtain ⟨H⟩ := h
  ext z
  obtain ⟨l, rfl⟩ := exists_loopHomology_eq (Classical.arbitrary Y) z
  rw [circlePairing_loopHomology, circlePairing_loopHomology]
  refine Circle.degree_eq_of_homotopy _ _ ⟨fun p => H (p.1, l p.2), by fun_prop⟩
    (fun t => by simp) (fun t => by simp) fun s => by simp

theorem circlePairing_mul [PathConnectedSpace Y] (γ δ : C(Y, Circle)) :
    circlePairing (γ * δ) = circlePairing γ + circlePairing δ := by
  ext z
  obtain ⟨l, rfl⟩ := exists_loopHomology_eq (Classical.arbitrary Y) z
  rw [AddMonoidHom.add_apply, circlePairing_loopHomology, circlePairing_loopHomology,
    circlePairing_loopHomology, ← Circle.degree_mul]
  exact Circle.degree_congr _ _ fun t => rfl

theorem circlePairing_inv [PathConnectedSpace Y] (γ : C(Y, Circle)) :
    circlePairing γ⁻¹ = -circlePairing γ := by
  ext z
  obtain ⟨l, rfl⟩ := exists_loopHomology_eq (Classical.arbitrary Y) z
  rw [AddMonoidHom.neg_apply, circlePairing_loopHomology, circlePairing_loopHomology,
    ← Circle.degree_inv]
  exact Circle.degree_congr _ _ fun t => rfl

/-- **The value on a generator of `H₁(S¹; ℤ)`** of the homomorphism of a map `S¹ → S¹` is its
degree up to sign. -/
theorem exists_circlePairing_generator {g : singularHomology intModule 1 (TopCat.of Circle)}
    (hg : ∀ z : singularHomology intModule 1 (TopCat.of Circle), ∃ m : ℤ, z = m • g) :
    ∃ u : ℤˣ, ∀ δ : C(Circle, Circle), circlePairing δ g = u * δ.circleDegree := by
  have h₁ (δ : C(Circle, Circle)) :
      circlePairing δ (loopHomology Circle.expLoop) = δ.circleDegree := by
    rw [circlePairing_loopHomology]
    exact (δ.circleDegree_eq_degree _ fun t => by simp [unitToCircle_apply]).symm
  obtain ⟨m, hm⟩ := hg (loopHomology Circle.expLoop)
  have h₂ : m * circlePairing (ContinuousMap.id Circle) g = 1 := by
    rw [← smul_eq_mul, ← map_zsmul, ← hm, h₁, ContinuousMap.circleDegree_id]
  obtain ⟨u, rfl⟩ : IsUnit m := .of_mul_eq_one _ h₂
  refine ⟨u, fun δ => ?_⟩
  rw [← h₁, hm, map_zsmul, smul_eq_mul, ← mul_assoc, Int.units_coe_mul_self, one_mul]

/-! ### Maps with the homomorphism zero -/

/-- A loop of degree `0` lifts to a loop. -/
theorem exists_loop_lift {x : Circle} (l : Path x x) (hl : Circle.degree l = 0) {s : ℝ}
    (hs : Circle.exp s = x) :
    ∃ L : Path s s, ∀ t, Circle.exp (L t) = l t := by
  obtain ⟨θ, hθ, hθ0⟩ := Circle.isCoveringMap_exp.exists_path_lifts l.toContinuousMap s
    (by rw [hs]; exact l.source)
  have h1 := Circle.sub_eq_degree_mul l θ.continuous fun t => congrFun hθ t
  rw [hl, Int.cast_zero, zero_mul, sub_eq_zero] at h1
  exact ⟨⟨θ, hθ0, h1.trans hθ0⟩, fun t => congrFun hθ t⟩

/-- **A map to the circle without winding is an exponential**, by the lifting criterion. -/
theorem exists_exp_eq_of_degree_eq_zero [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (γ : C(Y, Circle)) (y : Y) (h : ∀ l : Path y y, Circle.degree (l.map γ.continuous) = 0) :
    ∃ θ : C(Y, ℝ), ∀ x, γ x = Circle.exp (θ x) := by
  obtain ⟨s, hs⟩ := Circle.exp_surjective (γ y)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le (f := γ) (a₀ := y)
      (e₀ := s) hs (by
        rintro _ ⟨g, rfl⟩
        obtain ⟨l, hl⟩ := Quotient.exists_rep g.toPath
        obtain rfl : g = FundamentalGroup.fromPath ⟦l⟧ := by rw [hl]
        obtain ⟨L, hL⟩ := exists_loop_lift (l.map γ.continuous) (h l) hs
        refine ⟨FundamentalGroup.fromPath ⟦L⟧, ?_⟩
        rw [FundamentalGroup.mapOfEq_apply]
        have hL' : (L.map Circle.isCoveringMap_exp.continuous).cast hs.symm hs.symm =
            l.map γ.continuous := Path.ext (funext hL)
        exact congrArg (fun p : Path (γ y) (γ y) => FundamentalGroup.fromPath ⟦p⟧) hL')
  exact ⟨θ, fun x => (congrFun hθ x).symm⟩

/-- **Maps to the circle with the same homomorphism are homotopic.** -/
theorem circlePairing_eq_iff_homotopic [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {γ δ : C(Y, Circle)} : circlePairing γ = circlePairing δ ↔ γ.Homotopic δ := by
  refine ⟨fun h => ?_, circlePairing_congr⟩
  obtain ⟨θ, hθ⟩ := exists_exp_eq_of_degree_eq_zero (γ * δ⁻¹) (Classical.arbitrary Y) fun l => by
    rw [← circlePairing_loopHomology, circlePairing_mul, circlePairing_inv, h, add_neg_cancel]
    rfl
  exact homotopic_of_exp_mul_eq (θ := θ) fun x => by
    rw [← hθ]
    simp

/-! ### Every homomorphism occurs -/

section Equivariant

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]

open Classical in
/-- The value `φ(g)` on the points `e` with `g⁻¹ e ∈ V`, and `0` where there is no such `g`. -/
def sheetValue (φ : G →* Multiplicative ℝ) (V : Set E) (e : E) : ℝ :=
  if h : ∃ g : G, g⁻¹ • e ∈ V then (φ h.choose).toAdd else 0

omit [TopologicalSpace E] in
theorem sheetValue_eq {φ : G →* Multiplicative ℝ} {V : Set E}
    (hV : ∀ g : G, ((g • ·) '' V ∩ V).Nonempty → g = 1) {e : E} {g : G} (hg : g⁻¹ • e ∈ V) :
    sheetValue φ V e = (φ g).toAdd := by
  have h : ∃ g : G, g⁻¹ • e ∈ V := ⟨g, hg⟩
  rw [sheetValue, dite_eq_left h]
  have h₁ := hV (g⁻¹ * h.choose) ⟨g⁻¹ • e, ⟨h.choose⁻¹ • e, h.choose_spec, by
    simp [mul_smul]⟩, hg⟩
  rw [inv_mul_eq_one] at h₁
  rw [← h₁]

/-- **An equivariant function on a regular covering**: for a homomorphism `φ : G → ℝ` there is a
continuous `f : E → ℝ` with `f(g e) = φ(g) + f(e)`, when the base is normal and paracompact. -/
theorem exists_equivariant_real [NormalSpace X] [ParacompactSpace X] {p : E → X}
    (hp : IsQuotientCoveringMap p G) (φ : G →* Multiplicative ℝ) :
    ∃ f : C(E, ℝ), ∀ (g : G) (e : E), f (g • e) = (φ g).toAdd + f e := by
  have := hp.toContinuousConstSMul
  choose e he using hp.surjective
  have h₁ (x : X) : ∃ V : Set E, IsOpen V ∧ e x ∈ V ∧
      ∀ g : G, ((g • ·) '' V ∩ V).Nonempty → g = 1 := by
    obtain ⟨U, hU, hU'⟩ := hp.disjoint (e x)
    obtain ⟨V, hVU, hV, hx⟩ := mem_nhds_iff.1 hU
    exact ⟨V, hV, hx, fun g ⟨y, hy⟩ => hU' g ⟨y, image_mono hVU hy.1, hVU hy.2⟩⟩
  choose V hVo hVx hVd using h₁
  have hUo (x : X) : IsOpen (p '' V x) := hp.isOpenQuotientMap.isOpenMap _ (hVo x)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun x => p '' V x) hUo
    fun x _ => mem_iUnion.2 ⟨x, e x, hVx x, he x⟩
  have hex {x : X} {y : E} (hy : p y ∈ p '' V x) : ∃ g : G, g⁻¹ • y ∈ V x := by
    obtain ⟨v, hv, hvy⟩ := hy
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hvy
    have hg' : g • y = v := hg
    exact ⟨g⁻¹, by rwa [inv_inv, hg']⟩
  let ρ' : PartitionOfUnity X E := {
    toFun := fun i => (ρ i).comp ⟨p, hp.continuous⟩
    locallyFinite' := ρ.locallyFinite.preimage_continuous hp.continuous
    nonneg' := fun i y => ρ.nonneg i (p y)
    sum_eq_one' := fun y _ => ρ.sum_eq_one (mem_univ (p y))
    sum_le_one' := fun y => ρ.sum_le_one (p y) }
  have hc (i : X) (y : E) (hy : y ∈ tsupport (ρ' i)) :
      ContinuousAt (sheetValue φ (V i)) y := by
    have h₂ : p y ∈ p '' V i :=
      hρ i (tsupport_comp_subset_preimage (ρ i) hp.continuous hy)
    obtain ⟨g, hg⟩ := hex h₂
    have h₃ : ∀ᶠ z in 𝓝 y, g⁻¹ • z ∈ V i :=
      ((continuous_const_smul g⁻¹).continuousAt).eventually ((hVo i).mem_nhds hg)
    exact continuousAt_const.congr (h₃.mono fun z hz => (sheetValue_eq (hVd i) hz).symm)
  refine ⟨⟨fun y => ∑ᶠ i, ρ' i y • sheetValue φ (V i) y, ρ'.continuous_finsum_smul hc⟩,
    fun g y => ?_⟩
  have h₂ (i : X) : ρ' i (g • y) • sheetValue φ (V i) (g • y) =
      ρ' i y • (φ g).toAdd + ρ' i y • sheetValue φ (V i) y := by
    have h₃ : ρ' i (g • y) = ρ' i y := congrArg (ρ i) (hp.map_smul g)
    rw [h₃, ← smul_add]
    by_cases h₄ : ρ' i y = 0
    · rw [h₄, zero_smul, zero_smul]
    · obtain ⟨k, hk⟩ := hex (hρ i (subset_tsupport _ (mem_support.2 h₄)))
      rw [sheetValue_eq (hVd i) hk, sheetValue_eq (hVd i) (g := g * k) (by
        rwa [mul_inv_rev, mul_smul, inv_smul_smul]), map_mul, toAdd_mul]
  have hf : (support fun i => ρ' i y).Finite := ρ'.locallyFinite.point_finite y
  change ∑ᶠ i, ρ' i (g • y) • sheetValue φ (V i) (g • y) =
    (φ g).toAdd + ∑ᶠ i, ρ' i y • sheetValue φ (V i) y
  rw [finsum_congr h₂, finsum_add_distrib
    (f := fun i => ρ' i y • (φ g).toAdd) (g := fun i => ρ' i y • sheetValue φ (V i) y)
    (hf.subset fun i hi h => hi (by simp [h])) (hf.subset fun i hi h => hi (by simp [h])),
    ← finsum_smul, ρ'.sum_eq_one (mem_univ y), one_smul]

end Equivariant

/-- **Every homomorphism `H₁(Y; ℤ) → ℤ` comes from a map `Y → S¹`**, when `Y` is path connected,
locally path connected, semilocally simply connected, normal and paracompact. -/
theorem exists_circlePairing_eq [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    [SemilocallySimplyConnectedSpace Y] [NormalSpace Y] [ParacompactSpace Y]
    (ψ : singularHomology intModule 1 (TopCat.of Y) →+ ℤ) :
    ∃ γ : C(Y, Circle), circlePairing γ = ψ := by
  let y : Y := Classical.arbitrary Y
  let φ : FundamentalGroup Y y →* Multiplicative ℤ := AddMonoidHom.toMultiplicativeRight
    ((ψ.comp (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of Y) y).toAddMonoidHom).comp
      (MonoidHom.toAdditive Group.Abelianization.of))
  have hφ (l : Path y y) : (φ (FundamentalGroup.fromPath ⟦l⟧)).toAdd = ψ (loopHomology l) :=
    congrArg ψ (HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of Y) l)
  let φ' : FundamentalGroup Y y →* Multiplicative ℝ :=
    (AddMonoidHom.toMultiplicative (-Int.castAddHom ℝ)).comp φ
  have hφ' (g : FundamentalGroup Y y) : (φ' g).toAdd = -((φ g).toAdd : ℝ) := rfl
  have hp := UniversalCover.isQuotientCoveringMap (x₀ := y)
  obtain ⟨f, hf⟩ := exists_equivariant_real hp φ'
  let F : C(UniversalCover y, Circle) := ⟨fun e => Circle.exp (2 * Real.pi * f e), by fun_prop⟩
  have hF (e e' : UniversalCover y) (h : UniversalCover.proj e = UniversalCover.proj e') :
      F e = F e' := by
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 h
    change Circle.exp (2 * Real.pi * f (g • e')) = Circle.exp (2 * Real.pi * f e')
    rw [hf, hφ', Circle.exp_eq_exp]
    exact ⟨-(φ g).toAdd, by push_cast; ring⟩
  let pr : C(UniversalCover y, Y) := ⟨UniversalCover.proj, hp.continuous⟩
  have hpr : IsQuotientMap pr := hp.toIsQuotientMap
  have hF' : FactorsThrough F pr := fun e e' h => hF e e' h
  let γ : C(Y, Circle) := hpr.lift F hF'
  have hγ (e : UniversalCover y) : γ (UniversalCover.proj e) = F e :=
    congrArg (fun k : C(UniversalCover y, Circle) => k e) (hpr.lift_comp F hF')
  refine ⟨γ, ?_⟩
  ext z
  obtain ⟨l, rfl⟩ := exists_loopHomology_eq y z
  rw [circlePairing_loopHomology, ← hφ]
  let e₀ := UniversalCover.basepointLift y
  have h₀ : l 0 = UniversalCover.proj (e₀ : UniversalCover y) := l.source.trans e₀.2.symm
  let L := (UniversalCover.isCoveringMap y).liftPath l.toContinuousMap e₀ h₀
  have hL (t : I) : UniversalCover.proj (L t) = l t :=
    congrFun ((UniversalCover.isCoveringMap y).liftPath_lifts l.toContinuousMap e₀ h₀) t
  have hL0 : L 0 = e₀ := (UniversalCover.isCoveringMap y).liftPath_zero l.toContinuousMap e₀ h₀
  have hL1 : L 1 = (FundamentalGroup.fromPath ⟦l⟧)⁻¹ • (e₀ : UniversalCover y) :=
    UniversalCover.monodromy_basepointLift y (FundamentalGroup.fromPath ⟦l⟧)
  refine Circle.degree_eq_of_sub_eq _ (θ := fun t => 2 * Real.pi * f (L t)) (by fun_prop)
    (fun t => ?_) ?_
  · rw [Path.map_coe, comp_apply, ← hL, hγ]
    rfl
  · rw [hL0, hL1, hf, hφ', map_inv, toAdd_inv]
    push_cast
    ring

end TopComb
