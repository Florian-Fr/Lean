module

public import TopComb.StiefelWhitney.FamilyProjective
public import TopComb.Cohomology.Projective.Detection
public import TopComb.Cohomology.ModTwo.CupProducts

/-!
# Fibrewise injective linear maps and projective bundles

Let `E` be a vector bundle over `X` and `E'` a vector bundle over `Y`, given as families of
projections of `V` and `W`, and let `g : X → Y`.

* `ProjectionBundle.FiberMap g E E'`: a continuous family of linear maps `V → W` which map the
  fibre of `E` over `x` injectively into the fibre of `E'` over `g x`. Pullbacks, isomorphisms and
  inclusions of summands are special cases;
* `FiberMap.projMap : P(E) → P(E')`, over `g`, with `FiberMap.pull_projMap`: it pulls the class
  `x` of `E'` back to the class `x` of `E`;
* `ProjectionBundle.toRP`, `ProjectionBundle.mono_taut_finrank`: a bundle in the trivial bundle
  with fibre `V` has a map `P(E) → ℝP^{M-1}`, `M = dim V`, which pulls the antipodal class back to
  `x`; hence `x^M = 0`. By `FiberMap.mono_taut_eq_zero` the same holds for a bundle with a
  fibrewise injective linear map to a trivial bundle of rank `M`;
* `ProjectionBundle.lineBundle`: the line bundle of a double cover with an equivariant map to the
  unit sphere of `V`, and `ProjectionBundle.tautLine`, the tautological line bundle on `P(E)`.
-/

@[expose] public section

noncomputable section

open Topology Module
open scoped RealInnerProductSpace
open TopComb.Height TopComb.Height.DoubleCover
open TopComb.Postnikov (pull pull_comp)

namespace TopComb

namespace ProjectionBundle

/-- A continuous family of linear maps `op x : V → W` that maps the fibre of `E` over `x`
injectively into the fibre of `E'` over `g x`. -/
structure FiberMap {X Y V W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (g : C(X, Y)) (E : ProjectionBundle X V) (E' : ProjectionBundle Y W) where
  /-- The linear map over a point. -/
  op : C(X, V →L[ℝ] W)
  /-- The linear maps preserve the fibres. -/
  mem : ∀ x, ∀ v ∈ E.fiber x, op x v ∈ E'.fiber (g x)
  /-- The linear maps are injective on the fibres. -/
  inj : ∀ x, ∀ v ∈ E.fiber x, op x v = 0 → v = 0

namespace FiberMap

section General

variable {X Y Z V W U : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {E : ProjectionBundle X V} {E' : ProjectionBundle Y W} {E'' : ProjectionBundle Z U}

/-- The restriction to a fibre. -/
def fiberMap {g : C(X, Y)} (φ : FiberMap g E E') (x : X) : E.fiber x →ₗ[ℝ] E'.fiber (g x) :=
  (φ.op x : V →ₗ[ℝ] W).restrict (φ.mem x)

theorem fiberMap_injective {g : C(X, Y)} (φ : FiberMap g E E') (x : X) :
    Function.Injective (φ.fiberMap x) :=
  (injective_iff_map_eq_zero _).2 fun v hv =>
    Subtype.ext (φ.inj x v v.2 (congrArg Subtype.val hv))

/-- A fibrewise injective map does not decrease the rank. -/
theorem rank_le [FiniteDimensional ℝ W] [Nonempty X] {g : C(X, Y)} (φ : FiberMap g E E')
    {r s : ℕ} (h : E.HasRank r) (h' : E'.HasRank s) : r ≤ s := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [← h x, ← h' (g x)]
  exact LinearMap.finrank_le_finrank_of_injective (φ.fiberMap_injective x)

variable (E) in
/-- The identity. -/
def id : FiberMap (.id X) E E where
  op := .const X (.id ℝ V)
  mem _ _ hv := hv
  inj _ _ _ h := h

/-- The composition of two fibrewise injective maps. -/
def comp {g : C(X, Y)} {h : C(Y, Z)} (ψ : FiberMap h E' E'') (φ : FiberMap g E E') :
    FiberMap (h.comp g) E E'' where
  op := ⟨fun x => (ψ.op (g x)).comp (φ.op x),
    (ψ.op.continuous.comp g.continuous).clm_comp φ.op.continuous⟩
  mem x v hv := ψ.mem _ _ (φ.mem x v hv)
  inj x v hv h0 := φ.inj x v hv (ψ.inj _ _ (φ.mem x v hv) h0)

/-- The map of a pullback to the given bundle. -/
def ofPullback (E' : ProjectionBundle Y W) (g : C(X, Y)) : FiberMap g (E'.pullback g) E' where
  op := .const X (.id ℝ W)
  mem _ _ hv := hv
  inj _ _ _ h := h

/-- A map over `g` is a map to the pullback along `g`. -/
def toPullback {g : C(X, Y)} (φ : FiberMap g E E') : FiberMap (.id X) E (E'.pullback g) where
  op := φ.op
  mem := φ.mem
  inj := φ.inj

/-- The map of a bundle to the descended bundle. -/
def toDescend (E : ProjectionBundle X V) {q : C(X, Y)} (hq : IsQuotientMap q)
    (h : ∀ x x', q x = q x' → E.fiber x = E.fiber x') : FiberMap q E (E.descend hq h) where
  op := .const X (.id ℝ V)
  mem x v hv := by rw [fiber_descend]; exact hv
  inj _ _ _ h := h

/-- The isomorphism of a bundle with its image under a family of fibrewise isometric maps. -/
def toIsomImage [CompleteSpace V] [CompleteSpace W] (E : ProjectionBundle X V)
    (T : C(X, V →L[ℝ] W)) (hT : ∀ x, ∀ v ∈ E.fiber x, ‖T x v‖ = ‖v‖) :
    FiberMap (.id X) E (E.isomImage T hT) where
  op := T
  mem x v hv := by
    change _ ∈ (E.isomImage T hT).fiber x
    rw [fiber_isomImage]
    exact ⟨v, hv, rfl⟩
  inj x v hv h0 := by rw [← norm_eq_zero, ← hT x v hv, h0, norm_zero]

/-- A fibrewise injective linear map to a vector space is a map to a trivial bundle. -/
def toTrivial (E : ProjectionBundle X V) (op : C(X, V →L[ℝ] W))
    (inj : ∀ x, ∀ v ∈ E.fiber x, op x v = 0 → v = 0) :
    FiberMap (.id X) E (trivial X W) where
  op := op
  mem x v _ := by rw [fiber_trivial]; exact Submodule.mem_top
  inj := inj

/-- The inclusion of the first summand. -/
def inl (E : ProjectionBundle X V) (E' : ProjectionBundle X W) :
    FiberMap (.id X) E (E.sum E') where
  op := .const X ((WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap.comp
    (.inl ℝ V W))
  mem x _ hv := E.mem_fiber_sum.2 ⟨hv, (E'.fiber x).zero_mem⟩
  inj _ _ _ h0 := congrArg WithLp.fst h0

/-- The inclusion of the second summand. -/
def inr (E : ProjectionBundle X V) (E' : ProjectionBundle X W) :
    FiberMap (.id X) E' (E.sum E') where
  op := .const X ((WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap.comp
    (.inr ℝ V W))
  mem x _ hv := E.mem_fiber_sum.2 ⟨(E.fiber x).zero_mem, hv⟩
  inj _ _ _ h0 := congrArg WithLp.snd h0

/-- The direct sum of two fibrewise injective maps. -/
def sum {V' W' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {g : C(X, Y)} {F : ProjectionBundle X V'} {F' : ProjectionBundle Y W'}
    (φ : FiberMap g E E') (ψ : FiberMap g F F') : FiberMap g (E.sum F) (E'.sum F') where
  op := ⟨fun x => prodOp (φ.op x, ψ.op x),
    prodOp.continuous.comp (φ.op.continuous.prodMk ψ.op.continuous)⟩
  mem x _ hv := E'.mem_fiber_sum.2
    ⟨φ.mem x _ (E.mem_fiber_sum.1 hv).1, ψ.mem x _ (E.mem_fiber_sum.1 hv).2⟩
  inj x _ hv h0 := WithLp.ofLp_injective 2
    (Prod.ext (φ.inj x _ (E.mem_fiber_sum.1 hv).1 (congrArg WithLp.fst h0))
      (ψ.inj x _ (E.mem_fiber_sum.1 hv).2 (congrArg WithLp.snd h0)))

/-- The exchange of the summands. -/
def swap (E : ProjectionBundle X V) (E' : ProjectionBundle X W) :
    FiberMap (.id X) (E.sum E') (E'.sum E) where
  op := .const X ((WithLp.prodContinuousLinearEquiv 2 ℝ W V).symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.snd ℝ V W).prod (.fst ℝ V W)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ V W).toContinuousLinearMap))
  mem _ _ hv := E'.mem_fiber_sum.2 (E.mem_fiber_sum.1 hv).symm
  inj _ _ _ h0 := WithLp.ofLp_injective 2
    (Prod.ext (congrArg WithLp.snd h0) (congrArg WithLp.fst h0))

end General

/-! ### The map of the projective bundles -/

section Projective

variable {X Y Z V W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {E : ProjectionBundle X V} {E' : ProjectionBundle Y W} {g : C(X, Y)} (φ : FiberMap g E E')

theorem op_vec_ne_zero (z : E.Sph) : φ.op z.pt z.vec ≠ 0 := fun h =>
  z.vec_ne_zero (φ.inj _ _ z.vec_mem h)

/-- The map of the unit sphere bundles, `(x, v) ↦ (g x, φ v / ‖φ v‖)`. -/
def sphMap : C(E.Sph, E'.Sph) where
  toFun z := .of (g z.pt) (‖φ.op z.pt z.vec‖⁻¹ • φ.op z.pt z.vec)
    ((E'.fiber _).smul_mem _ (φ.mem _ _ z.vec_mem)) (norm_smul_inv_norm (φ.op_vec_ne_zero z))
  continuous_toFun := by
    have h : Continuous fun z : E.Sph => φ.op z.pt z.vec :=
      (φ.op.continuous.comp Sph.continuous_pt).clm_apply Sph.continuous_vec
    exact Sph.continuous_iff.2 ⟨g.continuous.comp Sph.continuous_pt,
      (h.norm.inv₀ fun z => norm_ne_zero_iff.2 (φ.op_vec_ne_zero z)).smul h⟩

@[simp] theorem pt_sphMap (z : E.Sph) : (φ.sphMap z).pt = g z.pt := rfl

theorem vec_sphMap (z : E.Sph) :
    (φ.sphMap z).vec = ‖φ.op z.pt z.vec‖⁻¹ • φ.op z.pt z.vec := rfl

theorem sphMap_neg (z : E.Sph) : φ.sphMap ((-1 : ℤˣ) • z) = (-1 : ℤˣ) • φ.sphMap z := by
  refine Sph.ext rfl ?_
  rw [Sph.vec_neg_one_smul, vec_sphMap, vec_sphMap, Sph.vec_neg_one_smul, Sph.pt_smul, map_neg,
    norm_neg, smul_neg]

/-- The map `P(E) → P(E')` of the projective bundles. -/
def projMap : C(E.Projective, E'.Projective) := coverMap E.isCover E'.isCover φ.sphMap φ.sphMap_neg

@[simp] theorem projMap_line (z : E.Sph) : φ.projMap (E.line z) = E'.line (φ.sphMap z) :=
  coverMap_apply _ _ _ _ z

/-- The map of the projective bundles lies over `g`. -/
theorem toBase_projMap : E'.toBase.comp φ.projMap = g.comp E.toBase := by
  ext y
  obtain ⟨z, rfl⟩ := E.line_surjective y
  rw [ContinuousMap.comp_apply, projMap_line, toBase_line, ContinuousMap.comp_apply, toBase_line,
    pt_sphMap]

/-- **Naturality of the class `x`.** The map of the projective bundles pulls the class of `E'`
back to the class of `E`. -/
theorem pull_projMap : pull φ.projMap R 1 E'.taut = E.taut :=
  pull_coverMap E.isCover E'.isCover φ.sphMap φ.sphMap_neg

end Projective

end FiberMap

/-! ### The map to a real projective space -/

section Trivial

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (E : ProjectionBundle X V)

open TopComb.Examples _root_.TopComb.Geometry TauCeti

/-- The map of the sphere bundle to a sphere given by an orthonormal basis of `V`. -/
def toSphere {d : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) : C(E.Sph, Sphere d) where
  toFun z := ⟨e z.vec, mem_sphere_zero_iff_norm.2 ((e.norm_map _).trans z.norm_vec)⟩
  continuous_toFun := (e.continuous.comp Sph.continuous_vec).subtype_mk _

/-- The map `P(E) → ℝP^d` of a bundle `E` in a space of dimension `d + 1`, given by the inclusions
of the fibres. -/
def toRP {d : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) : C(E.Projective, RP d) :=
  coverMap E.isCover (antipodal_principal d) (E.toSphere e) fun z => Subtype.ext (by
    rw [TauCeti.Sphere.neg_one_smul]
    change e ((-1 : ℤˣ) • z).vec = -e z.vec
    rw [Sph.vec_neg_one_smul, map_neg])

/-- The map to the real projective space pulls the antipodal class back to `x`. -/
theorem pull_toRP {d : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    pull (E.toRP e) R 1 (antipodalClass d) = E.taut :=
  pull_coverMap E.isCover (antipodal_principal d) (E.toSphere e) _

/-- For a bundle in a space of dimension `M` the class `x ∈ H¹(P(E); 𝔽₂)` satisfies `x^M = 0`. -/
theorem mono_taut_finrank [FiniteDimensional ℝ V] : mono E.taut (finrank ℝ V) = 0 := by
  have e := (stdOrthonormalBasis ℝ V).repr
  generalize finrank ℝ V = M at e
  cases M with
  | zero =>
    have : IsEmpty E.Projective := by
      refine ⟨fun y => ?_⟩
      obtain ⟨z, rfl⟩ := E.line_surjective y
      exact z.vec_ne_zero (e.injective (Subsingleton.elim _ _))
    have : Subsingleton (H E.Projective 0) := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_of_isEmpty R F R (TopCat.of E.Projective) 0)
    exact Subsingleton.elim _ _
  | succ d =>
    have h : mono (antipodalClass d) (d + 1) = 0 := by
      by_contra h
      exact absurd ((antipodal_power_iff d d).1 h) (lt_irrefl d)
    rw [← E.pull_toRP e, ← pull_mono, h, map_zero]

/-- A bundle with a fibrewise injective linear map to a bundle in a space of dimension `M`, for
example to a trivial bundle of rank `M`, satisfies `x^M = 0`. -/
theorem FiberMap.mono_taut_eq_zero {Y W : Type} [TopologicalSpace Y] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {E : ProjectionBundle X V}
    {E' : ProjectionBundle Y W} {g : C(X, Y)} (φ : FiberMap g E E') :
    mono E.taut (finrank ℝ W) = 0 := by
  rw [← φ.pull_projMap, ← pull_mono, E'.mono_taut_finrank, map_zero]

end Trivial

/-! ### Line bundles -/

section Line

variable {A X V : Type} [TopologicalSpace A] [TopologicalSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- The line bundle spanned by a family of unit vectors. -/
def unitLine (f : C(A, V)) (hf : ∀ a, ‖f a‖ = 1) : ProjectionBundle A V where
  pr := ⟨fun a => (innerSL ℝ (f a)).smulRight (f a),
    ((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp
      ((innerSL ℝ (E := V)).continuous.comp f.continuous)).clm_apply f.continuous⟩
  idem a v := by
    change ⟪f a, ⟪f a, v⟫ • f a⟫ • f a = ⟪f a, v⟫ • f a
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hf, one_pow, mul_one]
  symm a v w := by
    change ⟪⟪f a, v⟫ • f a, w⟫ = ⟪v, ⟪f a, w⟫ • f a⟫
    rw [real_inner_smul_left, inner_smul_right, real_inner_comm v, mul_comm]

theorem unitLine_pr (f : C(A, V)) (hf : ∀ a, ‖f a‖ = 1) (a : A) (v : V) :
    (unitLine f hf).pr a v = ⟪f a, v⟫ • f a := rfl

theorem fiber_unitLine (f : C(A, V)) (hf : ∀ a, ‖f a‖ = 1) (a : A) :
    (unitLine f hf).fiber a = ℝ ∙ f a := by
  ext v
  rw [mem_fiber, unitLine_pr, Submodule.mem_span_singleton]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨c, rfl⟩
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hf, one_pow, mul_one]

theorem hasRank_unitLine (f : C(A, V)) (hf : ∀ a, ‖f a‖ = 1) : (unitLine f hf).HasRank 1 :=
  fun a => by
    rw [fiber_unitLine]
    exact finrank_span_singleton fun h => by simpa [h] using hf a

variable [MulAction ℤˣ A] {p : C(A, X)} (hp : IsQuotientCoveringMap p ℤˣ) (f : C(A, V))
  (hf : ∀ a, ‖f a‖ = 1) (hodd : ∀ a, f ((-1 : ℤˣ) • a) = -f a)

include hp hodd in
theorem fiber_unitLine_eq (a b : A) (h : p a = p b) :
    (unitLine f hf).fiber a = (unitLine f hf).fiber b := by
  rcases (apply_eq_iff hp).1 h with rfl | rfl
  · rfl
  · rw [fiber_unitLine, fiber_unitLine, hodd, ← Set.neg_singleton, Submodule.span_neg]

/-- **The line bundle of a double cover** `p : A → X` with an equivariant map `f` of `A` to the unit
sphere of `V`. The fibre over `p a` is the line `ℝ f(a)`. -/
def lineBundle : ProjectionBundle X V :=
  (unitLine f hf).descend hp.toIsQuotientMap (fiber_unitLine_eq hp f hf hodd)

theorem fiber_lineBundle (a : A) : (lineBundle hp f hf hodd).fiber (p a) = ℝ ∙ f a :=
  (fiber_descend _ _ _ a).trans (fiber_unitLine f hf a)

theorem hasRank_lineBundle : (lineBundle hp f hf hodd).HasRank 1 :=
  (hasRank_unitLine f hf).descend _ _

/-- The unit vector `f(a)` in the fibre of the line bundle over `p a`. -/
def lineSphMap : C(A, (lineBundle hp f hf hodd).Sph) where
  toFun a := .of (p a) (f a) (by
    rw [fiber_lineBundle]
    exact Submodule.mem_span_singleton_self _) (hf a)
  continuous_toFun := Sph.continuous_iff.2 ⟨p.continuous, f.continuous⟩

theorem lineSphMap_neg (a : A) : lineSphMap hp f hf hodd ((-1 : ℤˣ) • a) =
    (-1 : ℤˣ) • lineSphMap hp f hf hodd a :=
  Sph.ext (hp.map_smul _)
    ((hodd a).trans (Sph.vec_neg_one_smul (lineSphMap hp f hf hodd a)).symm)

/-- The section `X → P(L)` of the projective bundle of the line bundle `L` of a double cover. -/
def lineSection : C(X, (lineBundle hp f hf hodd).Projective) :=
  coverMap hp (lineBundle hp f hf hodd).isCover (lineSphMap hp f hf hodd)
    (lineSphMap_neg hp f hf hodd)

theorem toBase_lineSection (x : X) :
    (lineBundle hp f hf hodd).toBase (lineSection hp f hf hodd x) = x := by
  obtain ⟨a, rfl⟩ := hp.surjective x
  rw [lineSection, coverMap_apply, toBase_line]
  rfl

/-- The section pulls the class `x` of the line bundle back to the class of the double cover. -/
theorem pull_lineSection :
    pull (lineSection hp f hf hodd) R 1 (lineBundle hp f hf hodd).taut = w₁ hp :=
  pull_coverMap hp (lineBundle hp f hf hodd).isCover (lineSphMap hp f hf hodd)
    (lineSphMap_neg hp f hf hodd)

/-- The tautological line bundle on the projective bundle of `E`. -/
def tautLine (E : ProjectionBundle X V) : ProjectionBundle E.Projective V :=
  lineBundle E.isCover ⟨Sph.vec, Sph.continuous_vec⟩ Sph.norm_vec Sph.vec_neg_one_smul

theorem fiber_tautLine (E : ProjectionBundle X V) (z : E.Sph) :
    E.tautLine.fiber (E.line z) = ℝ ∙ z.vec :=
  fiber_lineBundle E.isCover _ _ _ z

end Line

end ProjectionBundle

end TopComb
