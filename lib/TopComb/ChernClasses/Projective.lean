module

public import TopComb.ChernClasses.Bundles
public import TopComb.ChernClasses.OrbitClasses
public import TopComb.ClassifyingSpaces.OrbitDimension.SphereOrbits

/-!
# The projective bundle of a complex vector bundle

Let `E` be a complex vector bundle over `X`, given as a family of projections of a complex inner
product space `V` of finite dimension.

* `ComplexProjectionBundle.Sph`: the unit sphere bundle `S(E) ⊆ X × V`, a circle space by scalar
  multiplication;
* `ComplexProjectionBundle.Projective`: the projective bundle `P(E) = S(E)/S¹`, with the orbit map
  `E.line : S(E) → P(E)` and the projection `E.toBase : P(E) → X`;
* `ComplexProjectionBundle.taut`: the class `x ∈ H²(P(E); K)` of the circle space `S(E)`. It is the
  first Chern class of the dual of the tautological line bundle;
* `FiberMap.projMap`: the map `P(E) → P(E')` of a fibrewise injective map `E → E'`, which pulls
  the class `x` of `E'` back to the class `x` of `E` (`FiberMap.cohomologyMap_projMap`);
* `HasRank.isOrbitMap_pt`: for a line bundle `L` over `X` the projection `S(L) → X` is an orbit map
  of the circle, and `HasRank.sphClass` is its class.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology Module MulAction
open scoped ComplexInnerProductSpace

namespace TopComb

/-! ### Unit vectors -/

section UnitVec

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The unit vector `v / ‖v‖`. -/
def unitVector (v : V) : V := (‖v‖ : ℂ)⁻¹ • v

theorem norm_unitVec {v : V} (hv : v ≠ 0) : ‖unitVector v‖ = 1 := norm_smul_inv_norm hv

theorem unitVec_ne_zero {v : V} (hv : v ≠ 0) : unitVector v ≠ 0 := fun h ↦ by
  have h' := norm_unitVec hv
  rw [h, norm_zero] at h'
  exact zero_ne_one h'

theorem unitVec_of_norm_eq_one {v : V} (hv : ‖v‖ = 1) : unitVector v = v := by
  rw [unitVector, hv, Complex.ofReal_one, inv_one, one_smul]

theorem unitVec_circle_smul (g : Circle) (v : V) :
    unitVector ((g : ℂ) • v) = (g : ℂ) • unitVector v := by
  rw [unitVector, unitVector, norm_smul, Circle.norm_coe, one_mul, smul_comm]

/-- Positive multiples of a vector have the same unit vector. -/
theorem unitVec_smul_of_pos {r : ℝ} (hr : 0 < r) (v : V) :
    unitVector ((r : ℂ) • v) = unitVector v := by
  rw [unitVector, unitVector, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le, smul_smul,
    Complex.ofReal_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne'),
    one_mul]

theorem unitVec_map_unitVec {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (T : V →L[ℂ] W)
    {v : V} (hv : v ≠ 0) : unitVector (T (unitVector v)) = unitVector (T v) := by
  rw [show unitVector v = ((‖v‖⁻¹ : ℝ) : ℂ) • v by rw [unitVector, Complex.ofReal_inv], map_smul,
    unitVec_smul_of_pos (inv_pos.2 (norm_pos_iff.2 hv))]

theorem continuous_unitVec {A : Type*} [TopologicalSpace A] {f : A → V} (hf : Continuous f)
    (h : ∀ a, f a ≠ 0) : Continuous fun a ↦ unitVector (f a) :=
  ((Complex.continuous_ofReal.comp hf.norm).inv₀ fun a ↦
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h a))).smul hf

end UnitVec

namespace ComplexProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (E : ComplexProjectionBundle X V)

/-! ### The sphere bundle -/

/-- The unit sphere bundle of `E`. -/
def Sph : Type := {z : X × V // E.pr z.1 z.2 = z.2 ∧ ‖z.2‖ = 1}

instance : TopologicalSpace E.Sph := inferInstanceAs (TopologicalSpace {_z : X × V // _})

namespace Sph

variable {E}

/-- The base point of a unit vector. -/
def pt (z : E.Sph) : X := z.1.1

/-- The underlying vector. -/
def vec (z : E.Sph) : V := z.1.2

/-- A unit vector of the fibre over `x`, as a point of the sphere bundle. -/
def of (x : X) (v : V) (hv : v ∈ E.fiber x) (h : ‖v‖ = 1) : E.Sph :=
  ⟨(x, v), E.mem_fiber.1 hv, h⟩

@[simp] theorem pt_of (x : X) (v : V) (hv : v ∈ E.fiber x) (h : ‖v‖ = 1) :
    (of x v hv h).pt = x := rfl

@[simp] theorem vec_of (x : X) (v : V) (hv : v ∈ E.fiber x) (h : ‖v‖ = 1) :
    (of x v hv h).vec = v := rfl

theorem vec_mem (z : E.Sph) : z.vec ∈ E.fiber z.pt := E.mem_fiber.2 z.2.1

@[simp] theorem norm_vec (z : E.Sph) : ‖z.vec‖ = 1 := z.2.2

theorem vec_ne_zero (z : E.Sph) : z.vec ≠ 0 := fun h ↦ by
  have := z.norm_vec
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem ext {z z' : E.Sph} (h : z.pt = z'.pt) (h' : z.vec = z'.vec) : z = z' :=
  Subtype.ext (Prod.ext h h')

theorem continuous_pt : Continuous (pt : E.Sph → X) := continuous_fst.comp continuous_subtype_val

theorem continuous_vec : Continuous (vec : E.Sph → V) := continuous_snd.comp continuous_subtype_val

/-- Continuity of a map into the sphere bundle. -/
theorem continuous_iff {A : Type*} [TopologicalSpace A] {f : A → E.Sph} :
    Continuous f ↔ Continuous (fun a ↦ (f a).pt) ∧ Continuous fun a ↦ (f a).vec :=
  ⟨fun h ↦ ⟨continuous_pt.comp h, continuous_vec.comp h⟩,
    fun h ↦ Continuous.subtype_mk (h.1.prodMk h.2) _⟩

/-- The action of the circle by scalar multiplication. -/
instance : MulAction Circle E.Sph where
  smul g z := of z.pt ((g : ℂ) • z.vec) ((E.fiber z.pt).smul_mem _ z.vec_mem) (by
    rw [norm_smul, Circle.norm_coe, one_mul, z.norm_vec])
  one_smul z := ext rfl (one_smul ℂ z.vec)
  mul_smul g h z := ext rfl (mul_smul (g : ℂ) (h : ℂ) z.vec)

@[simp] theorem pt_smul (g : Circle) (z : E.Sph) : (g • z).pt = z.pt := rfl

@[simp] theorem vec_smul (g : Circle) (z : E.Sph) : (g • z).vec = (g : ℂ) • z.vec := rfl

instance : ContinuousSMul Circle E.Sph where
  continuous_smul := continuous_iff.2 ⟨(continuous_pt.comp continuous_snd :
      Continuous fun a : Circle × E.Sph ↦ a.2.pt),
    ((continuous_induced_dom.comp continuous_fst).smul (continuous_vec.comp continuous_snd) :
      Continuous fun a : Circle × E.Sph ↦ (a.1 : ℂ) • a.2.vec)⟩

/-- Unit vectors over nearby points: the projection of `z` to the fibres near its base point. -/
theorem exists_section (z : E.Sph) : ∃ (U : Set X) (_ : IsOpen U) (_ : z.pt ∈ U) (s : C(U, E.Sph)),
    (∀ x, (s x).pt = x) ∧ s ⟨z.pt, ‹_›⟩ = z := by
  let U : Set X := {x | E.pr x z.vec ≠ 0}
  have hc : Continuous fun x ↦ E.pr x z.vec := E.pr.continuous.clm_apply continuous_const
  have hz : E.pr z.pt z.vec = z.vec := E.mem_fiber.1 z.vec_mem
  refine ⟨U, isOpen_ne_fun hc continuous_const, by
      change E.pr z.pt z.vec ≠ 0
      rw [hz]
      exact z.vec_ne_zero,
    ⟨fun x ↦ of x.1 (unitVector (E.pr x.1 z.vec)) ((E.fiber _).smul_mem _ (E.pr_mem _ _))
      (norm_unitVec x.2), continuous_iff.2 ⟨continuous_subtype_val,
        continuous_unitVec (hc.comp continuous_subtype_val) fun x ↦ x.2⟩⟩, fun _ ↦ rfl, ?_⟩
  refine ext rfl ?_
  change unitVector (E.pr z.pt z.vec) = z.vec
  rw [hz, unitVec_of_norm_eq_one z.norm_vec]

/-- The projection of the sphere bundle onto the base is an open map. -/
theorem isOpenMap_pt : IsOpenMap (pt : E.Sph → X) := by
  refine isOpenMap_iff_nhds_le.2 fun z ↦ ?_
  obtain ⟨U, hU, hz, s, hs, hs₀⟩ := z.exists_section
  intro A hA
  have h₁ : s ⁻¹' (pt ⁻¹' A) ∈ 𝓝 (⟨z.pt, hz⟩ : U) :=
    s.continuous.continuousAt.preimage_mem_nhds (by rw [hs₀]; exact hA)
  refine Filter.mem_of_superset ((hU.isOpenEmbedding_subtypeVal.image_mem_nhds).2 h₁) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' : (s x).pt ∈ A := hx
  rwa [hs] at hx'

end Sph

/-- The map `S(E) → S(V)` that forgets the base point. -/
def toUnitSphere : C(E.Sph, Metric.sphere (0 : V) 1) :=
  ⟨fun z ↦ ⟨z.vec, mem_sphere_zero_iff_norm.2 z.norm_vec⟩, Sph.continuous_vec.subtype_mk _⟩

theorem toUnitSphere_smul (g : Circle) (z : E.Sph) :
    E.toUnitSphere (g • z) = g • E.toUnitSphere z := Subtype.ext rfl

/-! ### The projective bundle -/

/-- The projective bundle `P(E)`, the orbit space of the unit sphere bundle. -/
def Projective : Type := orbitRel.Quotient Circle E.Sph

instance : TopologicalSpace E.Projective :=
  inferInstanceAs (TopologicalSpace (Quotient (orbitRel Circle E.Sph)))

/-- The line spanned by a unit vector of a fibre. -/
def line : C(E.Sph, E.Projective) :=
  ⟨Quotient.mk (orbitRel Circle E.Sph), continuous_quotient_mk'⟩

/-- The map `S(E) → P(E)` is an orbit map of the circle. -/
theorem isOrbitMap_line : IsOrbitSpaceMap Circle E.line := isOrbitMap_quotient Circle E.Sph

/-- The projection of the projective bundle onto the base. -/
def toBase : C(E.Projective, X) :=
  E.isOrbitMap_line.lift ⟨Sph.pt, Sph.continuous_pt⟩ fun _ _ ↦ rfl

@[simp] theorem toBase_line (z : E.Sph) : E.toBase (E.line z) = z.pt :=
  E.isOrbitMap_line.lift_apply _ _ z

variable [FiniteDimensional ℂ V]

/-- An equivariant map `S(E) → ES¹`. -/
def toJoin : C(E.Sph, MilnorJoin Circle) := (OrbitDimension.sphereMap V).comp E.toUnitSphere

theorem toJoin_smul (g : Circle) (z : E.Sph) : E.toJoin (g • z) = g • E.toJoin z :=
  (congrArg _ (E.toUnitSphere_smul g z)).trans (OrbitDimension.sphereMap_smul V g _)

/-- **The class** `x ∈ H²(P(E); K)` of the circle space `S(E)` over `P(E)`. -/
def taut (K : Type) [CommRing K] : CohomologyGroup K (TopCat.of E.Projective) 2 :=
  circleOrbitClass K E.isOrbitMap_line E.toJoin E.toJoin_smul

/-! ### The rank and the projective bundle -/

variable {E}

/-- A bundle of rank zero has an empty projective bundle. -/
theorem HasRank.isEmpty_projective (h : E.HasRank 0) : IsEmpty E.Projective := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := E.isOrbitMap_line.surjective y
  have h0 : E.fiber z.pt = ⊥ := Submodule.finrank_eq_zero.1 (h z.pt)
  exact z.vec_ne_zero ((Submodule.mem_bot ℂ).1 (h0 ▸ z.vec_mem))

omit [FiniteDimensional ℂ V] in
/-- The sphere bundle of a bundle of positive rank maps onto the base. -/
theorem HasRank.pt_surjective {r : ℕ} (h : E.HasRank (r + 1)) :
    Function.Surjective (Sph.pt : E.Sph → X) := fun x ↦ by
  have hne : E.fiber x ≠ ⊥ := fun h0 ↦ by
    have := h x
    rw [h0, finrank_bot] at this
    omega
  obtain ⟨v, hv, hv0⟩ := (E.fiber x).ne_bot_iff.1 hne
  exact ⟨.of x (unitVector v) ((E.fiber x).smul_mem _ hv) (norm_unitVec hv0), rfl⟩

omit [FiniteDimensional ℂ V] in
/-- **The sphere bundle of a line bundle** is a free circle space over the base. -/
theorem HasRank.isOrbitMap_pt (h : E.HasRank 1) :
    IsOrbitSpaceMap Circle (⟨Sph.pt, Sph.continuous_pt⟩ : C(E.Sph, X)) where
  isOpenQuotientMap := ⟨h.pt_surjective, Sph.continuous_pt, Sph.isOpenMap_pt⟩
  eq_iff z z' := by
    refine ⟨fun hz ↦ ?_, ?_⟩
    · change z.pt = z'.pt at hz
      have h0 : (⟨z'.vec, z'.vec_mem⟩ : E.fiber z'.pt) ≠ 0 := fun h ↦
        z'.vec_ne_zero (congrArg Subtype.val h)
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ h0).1 (h z'.pt)
        ⟨z.vec, hz ▸ z.vec_mem⟩
      have hc' : c • z'.vec = z.vec := congrArg Subtype.val hc
      have hn : ‖c‖ = 1 := by
        have := congrArg norm hc'
        rwa [norm_smul, z'.norm_vec, z.norm_vec, mul_one] at this
      exact ⟨⟨c, mem_sphere_zero_iff_norm.2 hn⟩, Sph.ext hz.symm hc'⟩
    · rintro ⟨g, rfl⟩
      rfl

/-- The class in `H²(X; K)` of the sphere bundle of a line bundle, as a free circle space. -/
def HasRank.sphClass (h : E.HasRank 1) (K : Type) [CommRing K] :
    CohomologyGroup K (TopCat.of X) 2 :=
  circleOrbitClass K h.isOrbitMap_pt E.toJoin E.toJoin_smul

/-- For a line bundle the class `x` is the pullback of the class of the sphere bundle. -/
theorem HasRank.taut_eq (h : E.HasRank 1) (K : Type) [CommRing K] :
    E.taut K = cohomologyMap (TopCat.ofHom E.toBase) 2 (h.sphClass K) :=
  (cohomologyMap_orbitClass K E.isOrbitMap_line _ E.toJoin_smul h.isOrbitMap_pt _ E.toJoin_smul
    (.id E.Sph) E.toBase E.toBase_line fun _ _ ↦ rfl).symm

/-! ### The maps of the projective bundles -/

namespace FiberMap

variable {Y W : Type} [TopologicalSpace Y] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {E' : ComplexProjectionBundle Y W} {g : C(X, Y)} (φ : FiberMap g E E')

omit [FiniteDimensional ℂ V] in
theorem op_vec_ne_zero (z : E.Sph) : φ.op z.pt z.vec ≠ 0 := fun h ↦
  z.vec_ne_zero (φ.inj _ _ z.vec_mem h)

/-- The map of the unit sphere bundles, `(x, v) ↦ (g x, φ v / ‖φ v‖)`. -/
def sphMap : C(E.Sph, E'.Sph) where
  toFun z := .of (g z.pt) (unitVector (φ.op z.pt z.vec))
    ((E'.fiber _).smul_mem _ (φ.mem _ _ z.vec_mem)) (norm_unitVec (φ.op_vec_ne_zero z))
  continuous_toFun := Sph.continuous_iff.2 ⟨g.continuous.comp Sph.continuous_pt,
    continuous_unitVec ((φ.op.continuous.comp Sph.continuous_pt).clm_apply Sph.continuous_vec)
      φ.op_vec_ne_zero⟩

omit [FiniteDimensional ℂ V] in
theorem vec_sphMap (z : E.Sph) : (φ.sphMap z).vec = unitVector (φ.op z.pt z.vec) := rfl

omit [FiniteDimensional ℂ V] in
theorem sphMap_smul (a : Circle) (z : E.Sph) : φ.sphMap (a • z) = a • φ.sphMap z := by
  refine Sph.ext rfl ?_
  rw [vec_sphMap, Sph.vec_smul, Sph.vec_smul, vec_sphMap, map_smul, unitVec_circle_smul,
    Sph.pt_smul]

/-- The map `P(E) → P(E')` of the projective bundles. -/
def projMap : C(E.Projective, E'.Projective) :=
  E.isOrbitMap_line.lift (E'.line.comp φ.sphMap) fun a z ↦
    (congrArg E'.line (φ.sphMap_smul a z)).trans (E'.isOrbitMap_line.map_smul a _)

omit [FiniteDimensional ℂ V] in
@[simp] theorem projMap_line (z : E.Sph) : φ.projMap (E.line z) = E'.line (φ.sphMap z) :=
  E.isOrbitMap_line.lift_apply _ _ z

omit [FiniteDimensional ℂ V] in
/-- The map of the projective bundles lies over `g`. -/
theorem toBase_projMap : E'.toBase.comp φ.projMap = g.comp E.toBase := by
  ext y
  obtain ⟨z, rfl⟩ := E.isOrbitMap_line.surjective y
  rw [ContinuousMap.comp_apply, projMap_line, toBase_line, ContinuousMap.comp_apply, toBase_line]
  rfl

variable [FiniteDimensional ℂ W] (K : Type) [CommRing K]

/-- **Naturality of the class `x`.** The map of the projective bundles pulls the class of `E'`
back to the class of `E`. -/
theorem cohomologyMap_projMap :
    cohomologyMap (TopCat.ofHom φ.projMap) 2 (E'.taut K) = E.taut K :=
  cohomologyMap_orbitClass K E.isOrbitMap_line _ E.toJoin_smul E'.isOrbitMap_line _ E'.toJoin_smul
    φ.sphMap φ.projMap φ.projMap_line φ.sphMap_smul

include φ in
/-- The class of the sphere bundle of a line bundle is natural. -/
theorem cohomologyMap_sphClass (h : E.HasRank 1) (h' : E'.HasRank 1) :
    cohomologyMap (TopCat.ofHom g) 2 (h'.sphClass K) = h.sphClass K :=
  cohomologyMap_orbitClass K h.isOrbitMap_pt _ E.toJoin_smul h'.isOrbitMap_pt _ E'.toJoin_smul
    φ.sphMap g (fun _ ↦ rfl) φ.sphMap_smul

end FiberMap

end ComplexProjectionBundle

end TopComb
