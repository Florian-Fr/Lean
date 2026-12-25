module

public import TopComb.ChernClasses.Frames
public import TopComb.ChernClasses.LerayHirschRing
public import TopComb.ClassifyingSpaces.CyclicPeriodicity.QuaternionicRing
public import TopComb.ClassifyingSpaces.CyclicPeriodicity.SphereQuotients
public import TopComb.Cohomology.BorelDimension.JoinThom

/-!
# The Leray–Hirsch theorem for projective bundles

Let `E` be a complex vector bundle of rank `r` over an arbitrary space `X`, given as a family of
projections, `K` a commutative ring and `x ∈ H²(P(E); K)` the class of the circle space `S(E)`.

* `HasRank.projectivePairOver`: the frames of `E` identify the fibres of `P(E)` with the projective
  space of `ℂ^r`;
* `bijective_smul_modelTaut`: the groups `H^{2i}` of the projective space of `ℂ^r`, `i < r`, are
  free on `xⁱ`, and the other groups vanish;
* `HasRank.bijective_sum_taut`: **the Leray–Hirsch theorem**: every element of `H*(P(E); K)` is
  uniquely of the form `∑_{i < r} π^*(a i) xⁱ` with `a i ∈ H*(X; K)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology Module Set MulAction TauCeti
open scoped ComplexInnerProductSpace

namespace TopComb

namespace ComplexProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E : ComplexProjectionBundle X V} {r : ℕ}

/-! ### The projective bundle and the frames -/

/-- The space `ℂ^r` as a bundle over a point. -/
abbrev modelBundle (r : ℕ) : ComplexProjectionBundle Unit (EuclideanSpace ℂ (Fin r)) :=
  trivial Unit (EuclideanSpace ℂ (Fin r))

theorem mem_modelBundle (v : EuclideanSpace ℂ (Fin r)) : v ∈ (modelBundle r).fiber () :=
  (mem_fiber _).2 rfl

namespace Frame

theorem lin_ne_zero (s : E.Frame r) {v} (hv : v ≠ 0) : s.lin v ≠ 0 := fun h ↦
  hv ((s.inv_lin v).symm.trans ((congrArg s.inv h).trans (map_zero _)))

theorem inv_ne_zero (s : E.Frame r) {w} (hw : w ∈ E.fiber s.pt) (h0 : w ≠ 0) : s.inv w ≠ 0 :=
  fun h ↦ h0 ((s.lin_inv_of_mem hw).symm.trans ((congrArg s.lin h).trans (map_zero _)))

/-- The map `(s, v) ↦ s v / ‖s v‖` of the unit spheres. -/
def sphMap : C(E.Frame r × (modelBundle r).Sph, E.Sph) where
  toFun z := .of z.1.pt (unitVector (z.1.lin z.2.vec)) ((E.fiber _).smul_mem _ (z.1.lin_mem _))
    (norm_unitVec (z.1.lin_ne_zero z.2.vec_ne_zero))
  continuous_toFun := Sph.continuous_iff.2 ⟨continuous_pt.comp continuous_fst,
    continuous_unitVec ((continuous_lin.comp continuous_fst).clm_apply
      (Sph.continuous_vec.comp continuous_snd)) fun z ↦ z.1.lin_ne_zero z.2.vec_ne_zero⟩

theorem vec_sphMap (z : E.Frame r × (modelBundle r).Sph) :
    (sphMap z).vec = unitVector (z.1.lin z.2.vec) := rfl

theorem sphMap_smul (s : E.Frame r) (g : Circle) (v : (modelBundle r).Sph) :
    sphMap (s, g • v) = g • sphMap (s, v) :=
  Sph.ext rfl (by
    rw [vec_sphMap, Sph.vec_smul, Sph.vec_smul, vec_sphMap, map_smul, unitVec_circle_smul])

theorem isQuotientMap_prod_line (S : Type*) [TopologicalSpace S] :
    IsOpenQuotientMap (Prod.map id E.line : S × E.Sph → S × E.Projective) :=
  IsOpenQuotientMap.id.prodMap E.isOrbitMap_line.isOpenQuotientMap

theorem factorsThrough_sphMap : Function.FactorsThrough (E.line.comp sphMap)
    (Prod.map id (modelBundle r).line : E.Frame r × _ → _) := by
  rintro ⟨s, v⟩ ⟨s', v'⟩ h
  obtain rfl : s = s' := congrArg Prod.fst h
  obtain ⟨g, rfl⟩ := ((modelBundle r).isOrbitMap_line.eq_iff v v').1 (congrArg Prod.snd h)
  exact (congrArg E.line (sphMap_smul s g v')).trans (E.isOrbitMap_line.map_smul g _)

/-- The map `(s, ℓ) ↦ s ℓ` of the projective spaces. -/
def projMap : C(E.Frame r × (modelBundle r).Projective, E.Projective) :=
  IsQuotientMap.lift (f := ⟨Prod.map id (modelBundle r).line, by fun_prop⟩)
    (isQuotientMap_prod_line _).isQuotientMap (E.line.comp sphMap) factorsThrough_sphMap

theorem projMap_line (s : E.Frame r) (v : (modelBundle r).Sph) :
    projMap (s, (modelBundle r).line v) = E.line (sphMap (s, v)) :=
  DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ⟨Prod.map id (modelBundle r).line, by fun_prop⟩)
    (isQuotientMap_prod_line _).isQuotientMap (E.line.comp sphMap) factorsThrough_sphMap) (s, v)

/-- The pairs of a frame and a line over the same point of the base. -/
abbrev Over (E : ComplexProjectionBundle X V) (r : ℕ) : Set (E.Frame r × E.Projective) :=
  {z | z.1.pt = E.toBase z.2}

/-- The pairs of a frame and a unit vector over the same point of the base. -/
abbrev OverSph (E : ComplexProjectionBundle X V) (r : ℕ) : Set (E.Frame r × E.Sph) :=
  Prod.map id E.line ⁻¹' Over E r

theorem OverSph.pt_eq (z : OverSph E r) : z.1.1.pt = z.1.2.pt := Eq.trans z.2 (E.toBase_line _)

theorem inv_vec_ne_zero (z : OverSph E r) : z.1.1.inv z.1.2.vec ≠ 0 :=
  z.1.1.inv_ne_zero (OverSph.pt_eq z ▸ z.1.2.vec_mem) z.1.2.vec_ne_zero

/-- The map `(s, w) ↦ s⁻¹ w / ‖s⁻¹ w‖` on the unit vectors over the base point of `s`. -/
def sphCoord : C(OverSph E r, (modelBundle r).Sph) where
  toFun z := .of () (unitVector (z.1.1.inv z.1.2.vec)) (mem_modelBundle _)
    (norm_unitVec (inv_vec_ne_zero z))
  continuous_toFun := Sph.continuous_iff.2 ⟨continuous_const,
    continuous_unitVec ((continuous_inv.comp (continuous_fst.comp continuous_subtype_val)).clm_apply
      (Sph.continuous_vec.comp (continuous_snd.comp continuous_subtype_val))) inv_vec_ne_zero⟩

theorem vec_sphCoord (z : OverSph E r) : (sphCoord z).vec = unitVector (z.1.1.inv z.1.2.vec) := rfl

/-- The map from the unit vectors over the base points of the frames to the lines. -/
def overLine (E : ComplexProjectionBundle X V) (r : ℕ) : C(OverSph E r, Over E r) :=
  ⟨(Over E r).restrictPreimage (Prod.map id E.line),
    (isQuotientMap_prod_line _).continuous.restrictPreimage⟩

theorem isQuotientMap_overLine : IsQuotientMap (overLine E r) :=
  (JoinBorel.isOpenQuotientMap_restrictPreimage (isQuotientMap_prod_line (E := E) (E.Frame r))
    (Over E r)).isQuotientMap

theorem overLine_coe (z : OverSph E r) : (overLine E r z).1 = (z.1.1, E.line z.1.2) := rfl

theorem inv_vec_smul (g : Circle) (s : E.Frame r) (v : E.Sph) :
    unitVector (s.inv (g • v).vec) = (g : ℂ) • unitVector (s.inv v.vec) := by
  rw [Sph.vec_smul, map_smul, unitVec_circle_smul]

theorem vec_sphCoord_mk (s : E.Frame r) (v : E.Sph) (hv : (s, v) ∈ OverSph E r) :
    (sphCoord ⟨(s, v), hv⟩).vec = unitVector (s.inv v.vec) := rfl

theorem sphCoord_smul (g : Circle) (s : E.Frame r) (v : E.Sph) (hv : (s, g • v) ∈ OverSph E r)
    (hv' : (s, v) ∈ OverSph E r) : sphCoord ⟨(s, g • v), hv⟩ = g • sphCoord ⟨(s, v), hv'⟩ := by
  refine Sph.ext (Subsingleton.elim _ _) ?_
  rw [vec_sphCoord_mk, inv_vec_smul, Sph.vec_smul, vec_sphCoord_mk]

theorem factorsThrough_sphCoord :
    Function.FactorsThrough ((modelBundle r).line.comp sphCoord) (overLine E r) := by
  rintro ⟨⟨s, v⟩, hv⟩ ⟨⟨s', v'⟩, hv'⟩ h
  have h₀ : (s, E.line v) = (s', E.line v') :=
    (overLine_coe _).symm.trans ((congrArg Subtype.val h).trans (overLine_coe _))
  obtain rfl : s = s' := congrArg Prod.fst h₀
  obtain ⟨g, rfl⟩ := (E.isOrbitMap_line.eq_iff v v').1 (congrArg Prod.snd h₀)
  exact (congrArg (modelBundle r).line (sphCoord_smul g s v' hv hv')).trans
    ((modelBundle r).isOrbitMap_line.map_smul g _)

/-- The map `(s, ℓ) ↦ s⁻¹ ℓ` on the lines over the base point of `s`. -/
def projCoord : C(Over E r, (modelBundle r).Projective) :=
  isQuotientMap_overLine.lift ((modelBundle r).line.comp sphCoord) factorsThrough_sphCoord

theorem projCoord_overLine (z : OverSph E r) :
    projCoord (overLine E r z) = (modelBundle r).line (sphCoord z) :=
  DFunLike.congr_fun (isQuotientMap_overLine.lift_comp ((modelBundle r).line.comp sphCoord)
    factorsThrough_sphCoord) z

end Frame

/-- The operation of an invertible operator of `ℂ^r` on the projective space. -/
def modelMap (g : FrameGroup r) : FiberMap (.id Unit) (modelBundle r) (modelBundle r) where
  op := .const _ g.1
  mem _ _ _ := mem_modelBundle _
  inj _ v _ h := (DFunLike.congr_fun g.inv_mul v).symm.trans
    ((congrArg (g⁻¹).1 h).trans (map_zero _))

variable [FiniteDimensional ℂ V]

theorem HasRank.sphMap_smul (hr : E.HasRank r) (g : FrameGroup r) (s : E.Frame r)
    (v : (modelBundle r).Sph) : Frame.sphMap (hr.frameSpace.smul (g, s), v) =
      Frame.sphMap (s, (modelMap g).sphMap v) :=
  Sph.ext rfl (unitVec_map_unitVec s.lin ((modelMap g).op_vec_ne_zero v)).symm

theorem HasRank.projMap_smul (hr : E.HasRank r) (g : FrameGroup r) (s : E.Frame r)
    (y : (modelBundle r).Projective) : Frame.projMap (hr.frameSpace.smul (g, s), y) =
      Frame.projMap (s, (modelMap g).projMap y) := by
  obtain ⟨v, rfl⟩ := (modelBundle r).isOrbitMap_line.surjective y
  rw [Frame.projMap_line, FiberMap.projMap_line, Frame.projMap_line, hr.sphMap_smul]

/-- **The projective bundle and the frames.** The frames of `E` identify the fibres of `P(E)` with
the projective space of `ℂ^r`. -/
def HasRank.projectivePairOver (hr : E.HasRank r) :
    hr.frameSpace.PairOver (emptyPair (TopCat.of (modelBundle r).Projective))
      (emptyPair (TopCat.of E.Projective)) (TopCat.ofHom E.toBase) where
  act g := pairHom (modelMap g).projMap fun a ↦ a.2.elim
  map := Frame.projMap
  proj_map s y := by
    obtain ⟨v, rfl⟩ := (modelBundle r).isOrbitMap_line.surjective y
    exact (congrArg E.toBase (Frame.projMap_line s v)).trans (E.toBase_line _)
  map_smul := hr.projMap_smul
  mem_iff _ _ := ⟨fun ⟨a, _⟩ ↦ a.2.elim, fun ⟨a, _⟩ ↦ a.2.elim⟩
  coord := Frame.projCoord
  map_coord := by
    rintro ⟨⟨s, y⟩, h⟩
    obtain ⟨⟨⟨s', w⟩, h'⟩, hw⟩ :=
      Frame.isQuotientMap_overLine.surjective (⟨(s, y), h⟩ : Frame.Over E r)
    obtain rfl : s' = s := congrArg (fun z ↦ z.1.1) hw
    obtain rfl : E.line w = y := congrArg (fun z ↦ z.1.2) hw
    have hpt : s'.pt = w.pt := Frame.OverSph.pt_eq ⟨(s', w), h'⟩
    refine (congrArg (fun y ↦ Frame.projMap (s', y)) (Frame.projCoord_overLine ⟨(s', w), h'⟩)).trans
      ((Frame.projMap_line s' _).trans (congrArg E.line (Sph.ext hpt ?_)))
    refine (unitVec_map_unitVec s'.lin (Frame.inv_vec_ne_zero ⟨(s', w), h'⟩)).trans ?_
    change unitVector (s'.lin (s'.inv w.vec)) = w.vec
    rw [s'.lin_inv_of_mem (hpt ▸ w.vec_mem), unitVec_of_norm_eq_one w.norm_vec]
  coord_map s y := by
    obtain ⟨v, rfl⟩ := (modelBundle r).isOrbitMap_line.surjective y
    let z : Frame.OverSph E r := ⟨(s, Frame.sphMap (s, v)),
      show s.pt = E.toBase (E.line (Frame.sphMap (s, v))) from
        (E.toBase_line (Frame.sphMap (s, v))).symm⟩
    have h (h') : (⟨(s, Frame.projMap (s, (modelBundle r).line v)), h'⟩ : Frame.Over E r) =
        Frame.overLine E r z := Subtype.ext (Prod.ext rfl (Frame.projMap_line s v))
    refine (congrArg Frame.projCoord (h _)).trans ((Frame.projCoord_overLine z).trans
      (congrArg (modelBundle r).line (Sph.ext rfl ?_)))
    refine (unitVec_map_unitVec s.inv (s.lin_ne_zero v.vec_ne_zero)).trans ?_
    rw [s.inv_lin, unitVec_of_norm_eq_one v.norm_vec]

/-! ### The cohomology of the projective space -/

section Model

variable (n : ℕ)

/-- The unit sphere of the bundle `ℂⁿ⁺¹` over a point is the sphere `S(ℂⁿ⁺¹)`. -/
def modelSph : C((modelBundle (n + 1)).Sph, ScalarSphere n) :=
  ⟨fun z ↦ .ofVec z.vec z.norm_vec, Sph.continuous_vec.subtype_mk _⟩

/-- The sphere `S(ℂⁿ⁺¹)` is the unit sphere of the bundle `ℂⁿ⁺¹` over a point. -/
def modelSphInv : C(ScalarSphere n, (modelBundle (n + 1)).Sph) :=
  ⟨fun x ↦ .of () x.vec (mem_modelBundle _) x.norm_vec,
    Sph.continuous_iff.2 ⟨continuous_const, ScalarSphere.continuous_vec⟩⟩

/-- The map from the projective space of `ℂⁿ⁺¹` to the orbit space of the sphere. -/
def modelOrbit : C((modelBundle (n + 1)).Projective, orbitRel.Quotient Circle (ScalarSphere n)) :=
  (modelBundle (n + 1)).isOrbitMap_line.lift
    ((⟨Quotient.mk _, continuous_quotient_mk'⟩ : C(_, orbitRel.Quotient Circle (ScalarSphere n))
      ).comp (modelSph n)) fun g _ ↦ Quotient.sound ⟨g, rfl⟩

theorem modelOrbit_line (v : (modelBundle (n + 1)).Sph) :
    modelOrbit n ((modelBundle (n + 1)).line v) = Quotient.mk _ (modelSph n v) :=
  (modelBundle (n + 1)).isOrbitMap_line.lift_apply _ _ v

/-- The projective space of `ℂⁿ⁺¹` is the orbit space of the sphere. -/
def modelHomeomorph :
    (modelBundle (n + 1)).Projective ≃ₜ orbitRel.Quotient Circle (ScalarSphere n) where
  toFun := modelOrbit n
  invFun := (isOrbitMap_quotient Circle (ScalarSphere n)).lift
    ((modelBundle (n + 1)).line.comp (modelSphInv n)) fun g x ↦
      (modelBundle (n + 1)).isOrbitMap_line.map_smul g (modelSphInv n x)
  left_inv y := by
    obtain ⟨v, rfl⟩ := (modelBundle (n + 1)).isOrbitMap_line.surjective y
    exact (congrArg _ (IsOrbitSpaceMap.lift_apply _ _ _ v)).trans
      ((isOrbitMap_quotient Circle (ScalarSphere n)).lift_apply _ _ (modelSph n v))
  right_inv y := by
    obtain ⟨v, rfl⟩ := (isOrbitMap_quotient Circle (ScalarSphere n)).surjective y
    exact (congrArg _ ((isOrbitMap_quotient Circle (ScalarSphere n)).lift_apply _ _ v)).trans
      (modelOrbit_line n (modelSphInv n v))
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

variable (K : Type) [CommRing K]

omit n in
open MonoidalCategory in
/-- The two forms of the product with a class agree. -/
theorem cupRight_apply_eq {K : Type} [CommRing K] {B : Type} [TopologicalSpace B] {p q m : ℕ}
    (h : p + q = m) (a : CohomologyGroup K (TopCat.of B) p)
    (b : CohomologyGroup K (TopCat.of B) q) :
    cupRight (ModuleCat.of K K) b p m h a = cohomologyCup h a b := by
  have h' : (ρ_ (𝟙_ (ModuleCat.{0} K))).hom = (λ_ (𝟙_ (ModuleCat.{0} K))).hom :=
    unitors_equal.symm
  exact congrArg (fun μ : 𝟙_ (ModuleCat.{0} K) ⊗ 𝟙_ (ModuleCat.{0} K) ⟶ 𝟙_ (ModuleCat.{0} K) ↦
    (TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv μ p q m h a b) h'

/-- The isomorphism in cohomology. -/
def modelPullback (i : ℕ) :
    CohomologyGroup K (TopCat.of (orbitRel.Quotient Circle (ScalarSphere n))) i
      ≃ₗ[K] CohomologyGroup K (TopCat.of (modelBundle (n + 1)).Projective) i :=
  homotopyPullback (modelHomeomorph n).toHomotopyEquiv (ModuleCat.of K K) i

theorem modelPullback_apply (i : ℕ) (x) : modelPullback n K i x =
    cohomologyMap (TopCat.ofHom (modelOrbit n)) i x := rfl

/-- Up to a unit the class of the projective space is the class of the orbit space of the sphere. -/
theorem exists_unit_modelTaut : ∃ ε : Kˣ, (modelBundle (n + 1)).taut K =
    (ε : K) • modelPullback n K 2 (ScalarSphere.orbitChern n K) := by
  obtain ⟨ε, hε⟩ := exists_unit_chernGenerator K
  refine ⟨ε, ?_⟩
  have h₁ := cohomologyMap_orbitClass K (modelBundle (n + 1)).isOrbitMap_line _
    (modelBundle (n + 1)).toJoin_smul (isOrbitMap_quotient Circle (ScalarSphere n))
    (ScalarSphere.toJoin n) (ScalarSphere.toJoin_smul n) (modelSph n)
    (modelOrbit n) (modelOrbit_line n) fun _ _ ↦ rfl
  have h₂ : circleOrbitClass K (isOrbitMap_quotient Circle (ScalarSphere n)) (ScalarSphere.toJoin n)
      (ScalarSphere.toJoin_smul n) = (ε : K) • ScalarSphere.orbitChern n K := by
    rw [circleOrbitClass, hε, map_smul]
    refine congrArg _ (congrArg (fun f ↦ cohomologyMap (TopCat.ofHom f) 2 (circleChern K)) ?_)
    refine ContinuousMap.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := (isOrbitMap_quotient Circle (ScalarSphere n)).surjective y
    exact IsOrbitSpaceMap.classify_apply _ _ _ v
  rw [← map_smul, ← h₂]
  exact h₁.symm

theorem subsingleton_modelCohomology_of_odd {i : ℕ} (hi : Odd i) :
    Subsingleton (CohomologyGroup K (TopCat.of (modelBundle (n + 1)).Projective) i) := by
  have := ScalarSphere.subsingleton_cohomology_orbit_of_odd (n := n) (ModuleCat.of K K) hi
  exact (modelPullback n K i).symm.injective.subsingleton

theorem subsingleton_modelCohomology_of_lt {i : ℕ} (hi : 2 * n < i) :
    Subsingleton (CohomologyGroup K (TopCat.of (modelBundle (n + 1)).Projective) i) := by
  have := ScalarSphere.subsingleton_cohomology_orbit_of_lt (n := n) (ModuleCat.of K K) hi
  exact (modelPullback n K i).symm.injective.subsingleton

/-- The product with `x` is bijective below the top degree. -/
theorem bijective_cup_modelTaut {k : ℕ} (hk : k + 2 ≤ 2 * n) : Function.Bijective
    fun a : CohomologyGroup K (TopCat.of (modelBundle (n + 1)).Projective) k ↦
      (cohomologyCup rfl a ((modelBundle (n + 1)).taut K) : CohomologyGroup K _ (k + 2)) := by
  obtain ⟨ε, hε⟩ := exists_unit_modelTaut n K
  have h := ScalarSphere.bijective_cup_orbitChern (n := n) (ModuleCat.of K K) hk
  have h' : (fun a : CohomologyGroup K (TopCat.of (modelBundle (n + 1)).Projective) k ↦
      (cohomologyCup rfl a ((modelBundle (n + 1)).taut K) : CohomologyGroup K _ (k + 2))) =
      ((LinearEquiv.smulOfUnit ε : _ ≃ₗ[K] _) ∘ modelPullback n K (k + 2)) ∘
        cupRight (ModuleCat.of K K) (ScalarSphere.orbitChern n K) k (k + 2) rfl ∘
          (modelPullback n K k).symm := funext fun a ↦ by
    obtain ⟨b, rfl⟩ := (modelPullback n K k).surjective a
    rw [hε, map_smul, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    refine congrArg ((ε : K) • ·) ?_
    refine Eq.trans ?_ (congrArg (modelPullback n K (k + 2)) (cupRight_apply_eq rfl b
      (ScalarSphere.orbitChern n K))).symm
    exact (cohomologyMap_cup _ rfl b (ScalarSphere.orbitChern n K)).symm
  rw [h']
  exact ((LinearEquiv.bijective _).comp (LinearEquiv.bijective _)).comp
    (h.comp (LinearEquiv.bijective _))

/-- **The cohomology of the projective space of `ℂⁿ⁺¹`**: in degree `2i`, `i ≤ n`, it is free with
the generator `xⁱ`. -/
theorem bijective_smul_modelTaut {i : ℕ} (hi : i ≤ n) : Function.Bijective fun a : K ↦
    a • degreePow ((modelBundle (n + 1)).taut K) i := by
  induction i with
  | zero =>
    have : PathConnectedSpace (orbitRel.Quotient Circle (ScalarSphere n)) :=
      Quotient.instPathConnectedSpace
    have : PathConnectedSpace (modelBundle (n + 1)).Projective :=
      (modelHomeomorph n).symm.surjective.pathConnectedSpace (modelHomeomorph n).symm.continuous
    exact bijective_cohomologyUnit K (TopCat.of (modelBundle (n + 1)).Projective)
  | succ i ih =>
    have h : (fun a : K ↦ a • degreePow ((modelBundle (n + 1)).taut K) (i + 1)) =
        (fun a ↦ cohomologyCup rfl a ((modelBundle (n + 1)).taut K)) ∘
          fun a : K ↦ a • degreePow ((modelBundle (n + 1)).taut K) i := funext fun a ↦ by
      change a • cohomologyCup rfl (degreePow _ i) _ = cohomologyCup rfl (a • degreePow _ i) _
      rw [map_smul, LinearMap.smul_apply]
    rw [h]
    exact (bijective_cup_modelTaut n K (by omega)).comp (ih (by omega))

end Model

/-! ### The Leray–Hirsch theorem -/

/-- The classes `xⁱ`, `i < r`, restrict to a basis of the cohomology of the projective space. -/
theorem basis_modelTaut (r : ℕ) (K : Type) [CommRing K] (p : ℕ) :
    LinearIndependent K (degreeFamily (d := fun i : Fin r ↦ 2 * i.1)
      (H := CohomologyGroup K (TopCat.of (modelBundle r).Projective))
        (fun i ↦ degreePow ((modelBundle r).taut K) i.1) p) ∧
      ⊤ ≤ Submodule.span K (range (degreeFamily (d := fun i : Fin r ↦ 2 * i.1)
        (H := CohomologyGroup K (TopCat.of (modelBundle r).Projective))
          (fun i ↦ degreePow ((modelBundle r).taut K) i.1) p)) := by
  have hsub : Subsingleton (DegreeIndex (fun i : Fin r ↦ 2 * i.1) p) :=
    ⟨fun i j ↦ Subtype.ext (Fin.ext (by
      have hi : 2 * i.1.1 = p := i.2
      have hj : 2 * j.1.1 = p := j.2
      omega))⟩
  by_cases hp : ∃ i : Fin r, 2 * i.1 = p
  · obtain ⟨⟨i, hi⟩, rfl⟩ := hp
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    have hb := bijective_smul_modelTaut n K (i := i) (by omega)
    let i₀ : DegreeIndex (fun i : Fin (n + 1) ↦ 2 * i.1) (2 * i) := ⟨⟨i, hi⟩, rfl⟩
    have : Unique (DegreeIndex (fun i : Fin (n + 1) ↦ 2 * i.1) (2 * i)) :=
      { default := i₀, uniq := fun _ ↦ hsub.elim _ _ }
    constructor
    · refine Fintype.linearIndependent_iff.2 fun g hg j ↦ ?_
      obtain rfl : j = i₀ := hsub.elim _ _
      rw [Fintype.sum_eq_single i₀ fun j hj ↦ (hj (hsub.elim _ _)).elim] at hg
      exact hb.1 (hg.trans (zero_smul K _).symm)
    · intro x _
      obtain ⟨a, rfl⟩ := hb.2 x
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨i₀, rfl⟩)
  · have : IsEmpty (DegreeIndex (fun i : Fin r ↦ 2 * i.1) p) := ⟨fun i ↦ hp ⟨i.1, i.2⟩⟩
    have : Subsingleton (CohomologyGroup K (TopCat.of (modelBundle r).Projective) p) := by
      rcases r with _ | n
      · have : IsEmpty (TopCat.of (modelBundle 0).Projective) :=
          HasRank.isEmpty_projective fun _ ↦ by
            rw [fiber_trivial, finrank_top, finrank_euclideanSpace_fin]
        exact ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty _ _ _ _ _)
      · rcases Nat.even_or_odd' p with ⟨i, rfl | rfl⟩
        · refine subsingleton_modelCohomology_of_lt n K (not_le.1 fun h ↦ hp ⟨⟨i, by omega⟩, rfl⟩)
        · exact subsingleton_modelCohomology_of_odd n K ⟨i, rfl⟩
    exact ⟨linearIndependent_empty_type, fun x _ ↦ by
      rw [Subsingleton.elim x 0]; exact zero_mem _⟩

omit [FiniteDimensional ℂ V] in
/-- The linear isomorphism of `ℂ^r` onto a fibre given by a frame. -/
def Frame.fibreMap (s : E.Frame r) : FiberMap (.const Unit s.pt) (modelBundle r) E where
  op := .const _ s.lin
  mem _ v _ := s.lin_mem v
  inj _ v _ h := (s.inv_lin v).symm.trans ((congrArg s.inv h).trans (map_zero _))

theorem HasRank.fst_fibre (hr : E.HasRank r) (s : E.Frame r) :
    TopPair.Hom.fst (hr.projectivePairOver.fibre s) = TopCat.ofHom s.fibreMap.projMap := by
  refine TopCat.ext fun y ↦ ?_
  obtain ⟨v, rfl⟩ := (modelBundle r).isOrbitMap_line.surjective y
  exact (Frame.projMap_line s v).trans (s.fibreMap.projMap_line v).symm

/-- Pullbacks preserve powers. -/
theorem _root_.TopComb.cohomologyMap_degreePow {K : Type} [CommRing K] {Y Z : TopCat.{0}}
    (f : Y ⟶ Z) {d : ℕ} (e : CohomologyGroup K Z d) (i : ℕ) :
    cohomologyMap f (d * i) (degreePow e i) = degreePow (cohomologyMap f d e) i := by
  induction i with
  | zero => exact cohomologyMap_one f
  | succ i ih =>
    refine (cohomologyMap_cup f _ _ _).trans ?_
    rw [ih]
    rfl

/-- **The Leray–Hirsch theorem for the projective bundle.** For a complex vector bundle `E` of rank
`r` over an arbitrary space `X` and a commutative ring `K` every element of `H*(P(E); K)` is
uniquely of the form `∑_{i < r} π^*(a i) xⁱ` with `a i ∈ H*(X; K)`. -/
theorem HasRank.bijective_sum_taut (hr : E.HasRank r) (K : Type) [CommRing K] :
    Function.Bijective fun a : Fin r → CohomologyRing K (TopCat.of X) ↦
      ∑ i, cohomologyRingMap (TopCat.ofHom E.toBase) (a i) * cohomologyOf 2 (E.taut K) ^ i.1 := by
  have h := hr.projectivePairOver.bijective_classSum (K := K) (d := fun i : Fin r ↦ 2 * i.1)
    (fun i ↦ degreePow (E.taut K) i.1) fun x ↦ ?_
  · refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mp h
    rw [classSum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (cohomologyOf_degreePow _ _)
  · obtain ⟨U, -, hx, σ, hσ⟩ := hr.frameSpace.exists_section x
    obtain ⟨s, hs⟩ : ∃ s, hr.frameSpace.proj s = x := ⟨σ ⟨x, hx⟩, hσ _⟩
    refine ⟨s, hs ▸ Joined.refl _, fun p ↦ ?_⟩
    have h₁ (f : TopCat.of (modelBundle r).Projective ⟶ TopCat.of E.Projective)
        (hf : f = TopCat.ofHom s.fibreMap.projMap) :
        (fun i : Fin r ↦ cohomologyMap f (2 * i.1) (degreePow (E.taut K) i.1)) =
          fun i : Fin r ↦ degreePow ((modelBundle r).taut K) i.1 := by
      funext i
      rw [hf, cohomologyMap_degreePow, FiberMap.cohomologyMap_projMap]
    have h₂ := basis_modelTaut r K p
    rw [← h₁ _ (hr.fst_fibre s)] at h₂
    exact h₂

end ComplexProjectionBundle

end TopComb
