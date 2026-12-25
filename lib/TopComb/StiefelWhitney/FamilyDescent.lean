module

public import TopComb.StiefelWhitney.FamilyMaps

/-!
# Descent of maps between vector bundles

Let `q : A → B` be a quotient map and `φ : E → S` a map of vector bundles over `q` that maps the
fibres of `E` isometrically onto the fibres of `S` (`FiberMap.IsFiberIsom`), for bundles given as
families of projections. For example `S` is obtained from `E` by `isomImage` and `descend`. A map
`ψ : E → F` that takes the same value on two vectors with the same image under `φ` induces a map
`S → F` (`FiberMap.desc`).

`FiberMap.mapPullback` is the map of pullbacks given by a commutative square.
-/

@[expose] public section

noncomputable section

open Topology Module
open scoped RealInnerProductSpace

namespace TopComb.ProjectionBundle.FiberMap

/-! ### Maps of pullbacks -/

section Pullback

variable {X Y Z Z' V W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace Z'] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {E : ProjectionBundle X V} {E' : ProjectionBundle Y W} {g : C(X, Y)}

/-- The map `h^*E → h'^*E'` over `l : Z → Z'` given by a map `E → E'` over `g` and a commutative
square `h' ∘ l = g ∘ h`. -/
def mapPullback (φ : FiberMap g E E') (h : C(Z, X)) (h' : C(Z', Y)) (l : C(Z, Z'))
    (hc : ∀ z, h' (l z) = g (h z)) : FiberMap l (E.pullback h) (E'.pullback h') where
  op := φ.op.comp h
  mem z v hv := by
    rw [fiber_pullback, hc]
    exact φ.mem (h z) v hv
  inj z := φ.inj (h z)

@[simp] theorem mapPullback_op (φ : FiberMap g E E') (h : C(Z, X)) (h' : C(Z', Y)) (l : C(Z, Z'))
    (hc : ∀ z, h' (l z) = g (h z)) (z : Z) : (φ.mapPullback h h' l hc).op z = φ.op (h z) := rfl

/-- The same family of linear maps, over an equal map of the bases. -/
def congrBase {g' : C(X, Y)} (φ : FiberMap g E E') (h : ∀ x, g x = g' x) : FiberMap g' E E' where
  op := φ.op
  mem x v hv := h x ▸ φ.mem x v hv
  inj := φ.inj

@[simp] theorem congrBase_op {g' : C(X, Y)} (φ : FiberMap g E E') (h : ∀ x, g x = g' x) :
    (φ.congrBase h).op = φ.op := rfl

end Pullback

/-! ### Fibrewise isometric isomorphisms -/

variable {A B C V U W : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {q : C(A, B)}
  {E : ProjectionBundle A V} {S : ProjectionBundle B U} {F : ProjectionBundle C W}

/-- The map `φ : E → S` maps the fibres of `E` isometrically onto the fibres of `S`. -/
structure IsFiberIsom (φ : FiberMap q E S) : Prop where
  /-- The map is isometric on the fibres. -/
  norm_op : ∀ a, ∀ v ∈ E.fiber a, ‖φ.op a v‖ = ‖v‖
  /-- The map is surjective on the fibres. -/
  exists_op_eq : ∀ a, ∀ w ∈ S.fiber (q a), ∃ v ∈ E.fiber a, φ.op a v = w

/-- The map of a bundle to its image under an isometric family, followed by the map to the
descended bundle, is a fibrewise isometric isomorphism. -/
theorem isFiberIsom_isomImage_descend [CompleteSpace V] [CompleteSpace U] (hq : IsQuotientMap q)
    (T : C(A, V →L[ℝ] U)) (hT : ∀ x, ∀ v ∈ E.fiber x, ‖T x v‖ = ‖v‖)
    (h : ∀ x x', q x = q x' → (E.isomImage T hT).fiber x = (E.isomImage T hT).fiber x') :
    IsFiberIsom (q := q)
      ((toDescend (E.isomImage T hT) hq h).comp (toIsomImage E T hT)) where
  norm_op := hT
  exists_op_eq a w hw := by
    rw [fiber_descend, fiber_isomImage] at hw
    exact hw

namespace IsFiberIsom

variable [CompleteSpace V] [CompleteSpace U] {φ : FiberMap q E S} (hφ : φ.IsFiberIsom)

include hφ in
/-- The adjoint of the composition of `φ` with the projection is the inverse of `φ`. -/
theorem adjoint_apply (a : A) {v : V} (hv : v ∈ E.fiber a) :
    ContinuousLinearMap.adjoint ((φ.op a).comp (E.pr a)) (φ.op a v) = v :=
  ext_inner_right ℝ fun w => by
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 := hφ.norm_op a _ hv
    have h2 := hφ.norm_op a _ (E.pr_mem a w)
    have h3 := hφ.norm_op a _ ((E.fiber a).add_mem hv (E.pr_mem a w))
    rw [map_add] at h3
    change ⟪φ.op a v, φ.op a (E.pr a w)⟫ = _
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, h1, h2, h3,
      ← real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← E.symm,
      E.mem_fiber.1 hv]

omit hφ in
/-- The adjoint depends only on the component in the fibre of `S`. -/
theorem adjoint_pr (φ : FiberMap q E S) (a : A) (w : U) :
    ContinuousLinearMap.adjoint ((φ.op a).comp (E.pr a)) (S.pr (q a) w) =
      ContinuousLinearMap.adjoint ((φ.op a).comp (E.pr a)) w :=
  ext_inner_right ℝ fun u => by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, S.symm]
    exact congrArg (⟪w, ·⟫) (S.mem_fiber.1 (φ.mem a _ (E.pr_mem a u)))

variable {g : C(B, C)} (ψ : FiberMap (g.comp q) E F)

/-- The operators `ψ ∘ φ⁻¹`, on the source of `q`. -/
def descOp (_ : φ.IsFiberIsom) (ψ : FiberMap (g.comp q) E F) : C(A, U →L[ℝ] W) :=
  ⟨fun a => (ψ.op a).comp (ContinuousLinearMap.adjoint ((φ.op a).comp (E.pr a))),
    ψ.op.continuous.clm_comp
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := U)).continuous.comp
        (φ.op.continuous.clm_comp E.pr.continuous))⟩

theorem descOp_apply (a : A) {v : V} (hv : v ∈ E.fiber a) :
    hφ.descOp ψ a (φ.op a v) = ψ.op a v :=
  congrArg (ψ.op a) (hφ.adjoint_apply a hv)

variable (h : ∀ a a', q a = q a' → ∀ v ∈ E.fiber a, ∀ v' ∈ E.fiber a',
  φ.op a v = φ.op a' v' → ψ.op a v = ψ.op a' v')

include h in
theorem descOp_factorsThrough : Function.FactorsThrough (hφ.descOp ψ) q := fun a a' ha => by
  ext w
  obtain ⟨v, hv, h1⟩ := hφ.exists_op_eq a _ (S.pr_mem (q a) w)
  obtain ⟨v', hv', h2⟩ := hφ.exists_op_eq a' _ (S.pr_mem (q a') w)
  have h3 : ∀ a, hφ.descOp ψ a w = hφ.descOp ψ a (S.pr (q a) w) := fun a =>
    congrArg (ψ.op a) (adjoint_pr φ a w).symm
  rw [h3, h3 a', ← h1, ← h2, hφ.descOp_apply ψ a hv, hφ.descOp_apply ψ a' hv']
  exact h a a' ha v hv v' hv' (by rw [h1, h2, ha])

end IsFiberIsom

variable [CompleteSpace V] [CompleteSpace U] {φ : FiberMap q E S}

/-- **Descent of maps.** Let `φ : E → S` be a map over a quotient map `q` that maps the fibres
isometrically onto the fibres, and let `ψ : E → F` be a map over `g ∘ q` that takes the same value
on vectors with the same image under `φ`. Then `ψ` induces a map `S → F` over `g`. -/
def desc (hq : IsQuotientMap q) (hφ : φ.IsFiberIsom) {g : C(B, C)} (ψ : FiberMap (g.comp q) E F)
    (h : ∀ a a', q a = q a' → ∀ v ∈ E.fiber a, ∀ v' ∈ E.fiber a',
      φ.op a v = φ.op a' v' → ψ.op a v = ψ.op a' v') : FiberMap g S F := by
  have key : ∀ a, hq.lift (hφ.descOp ψ) (hφ.descOp_factorsThrough ψ h) (q a) = hφ.descOp ψ a :=
    DFunLike.congr_fun (hq.lift_comp (hφ.descOp ψ) (hφ.descOp_factorsThrough ψ h))
  exact
    { op := hq.lift (hφ.descOp ψ) (hφ.descOp_factorsThrough ψ h)
      mem := hq.surjective.forall.2 fun a w hw => by
        obtain ⟨v, hv, rfl⟩ := hφ.exists_op_eq a w hw
        rw [key, hφ.descOp_apply ψ a hv]
        exact ψ.mem a v hv
      inj := hq.surjective.forall.2 fun a w hw h0 => by
        obtain ⟨v, hv, rfl⟩ := hφ.exists_op_eq a w hw
        rw [key, hφ.descOp_apply ψ a hv] at h0
        rw [ψ.inj a v hv h0, map_zero] }

/-- The induced map on the images of vectors. -/
theorem desc_op_apply (hq : IsQuotientMap q) (hφ : φ.IsFiberIsom) {g : C(B, C)}
    (ψ : FiberMap (g.comp q) E F)
    (h : ∀ a a', q a = q a' → ∀ v ∈ E.fiber a, ∀ v' ∈ E.fiber a',
      φ.op a v = φ.op a' v' → ψ.op a v = ψ.op a' v') (a : A) {v : V} (hv : v ∈ E.fiber a) :
    (desc hq hφ ψ h).op (q a) (φ.op a v) = ψ.op a v := by
  have key := DFunLike.congr_fun (hq.lift_comp (hφ.descOp ψ) (hφ.descOp_factorsThrough ψ h)) a
  exact (congrArg (fun T : U →L[ℝ] W => T (φ.op a v)) key).trans (hφ.descOp_apply ψ a hv)

end TopComb.ProjectionBundle.FiberMap
