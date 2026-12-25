module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Analysis.Normed.Operator.IdempotentRange

/-!
# Vector bundles as families of projections

A real vector bundle over `X` inside the trivial bundle with fibre `V`, for an inner product space
`V`, is given by the continuous family of the orthogonal projections onto its fibres.

* `TopComb.ProjectionBundle X V`: a continuous family of orthogonal projections of `V`;
* `ProjectionBundle.fiber`, `ProjectionBundle.HasRank`: the fibres and the rank, which is locally
  constant (`ProjectionBundle.isLocallyConstant_rank`);
* `ProjectionBundle.trivial`, `ProjectionBundle.zero`, `ProjectionBundle.pullback`,
  `ProjectionBundle.sum`, `ProjectionBundle.compl`: trivial bundles, pullbacks, direct sums and
  orthogonal complements;
* `ProjectionBundle.isomImage`: the image of a bundle under a continuous family of linear maps
  that are isometric on the fibres;
* `ProjectionBundle.descend`: descent along a quotient map.

See M. F. Atiyah, *K-Theory* (1967), Chapter I, for the correspondence between vector bundles over
compact spaces and families of projections.
-/

@[expose] public section

noncomputable section

open Topology Module
open scoped RealInnerProductSpace

namespace TopComb

/-- A vector bundle over `X`, given as a continuous family of orthogonal projections of the inner
product space `V`. The fibre over `x` is the range of `pr x`. -/
structure ProjectionBundle (X V : Type*) [TopologicalSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] where
  /-- The projection of `V` onto the fibre over a point. -/
  pr : C(X, V →L[ℝ] V)
  /-- The operators are idempotent. -/
  idem : ∀ x v, pr x (pr x v) = pr x v
  /-- The operators are symmetric. -/
  symm : ∀ x v w, ⟪pr x v, w⟫ = ⟪v, pr x w⟫

namespace ProjectionBundle

variable {X Y V W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (E : ProjectionBundle X V)

/-- The fibre over a point, a subspace of `V`. -/
def fiber (x : X) : Submodule ℝ V := (E.pr x).range

/-- A vector lies in the fibre if and only if the projection fixes it. -/
theorem mem_fiber {x : X} {v : V} : v ∈ E.fiber x ↔ E.pr x v = v :=
  ⟨fun ⟨w, hw⟩ => by rw [← hw]; exact E.idem x w, fun h => ⟨v, h⟩⟩

/-- The projection maps into the fibre. -/
theorem pr_mem (x : X) (v : V) : E.pr x v ∈ E.fiber x := ⟨v, rfl⟩

/-- The operators of the family are idempotent elements. -/
theorem isIdempotentElem (x : X) : IsIdempotentElem (E.pr x) :=
  ContinuousLinearMap.ext (E.idem x)

/-- A projection does not increase the norm. -/
theorem norm_pr_le (x : X) (v : V) : ‖E.pr x v‖ ≤ ‖v‖ := by
  have h : ‖E.pr x v‖ * ‖E.pr x v‖ ≤ ‖v‖ * ‖E.pr x v‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, ← E.symm, E.idem, real_inner_comm]
    exact real_inner_le_norm _ _
  rcases (norm_nonneg (E.pr x v)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg v
  · exact le_of_mul_le_mul_right h h0

/-- Two bundles in the same space `V` with the same fibres are equal. -/
theorem ext_fiber {E E' : ProjectionBundle X V} (h : ∀ x, E.fiber x = E'.fiber x) : E = E' := by
  have key : ∀ x v, E.pr x v = E'.pr x v := fun x v => by
    have h1 : ∀ w, E'.pr x (E.pr x w) = E.pr x w := fun w =>
      E'.mem_fiber.1 (h x ▸ E.pr_mem x w)
    have h2 : ∀ w, E.pr x (E'.pr x w) = E'.pr x w := fun w =>
      E.mem_fiber.1 (h x ▸ E'.pr_mem x w)
    refine ext_inner_right ℝ fun w => ?_
    rw [← h1, E'.symm, E.symm, h2, ← E'.symm]
  obtain ⟨p, _, _⟩ := E
  obtain ⟨p', _, _⟩ := E'
  obtain rfl : p = p' := ContinuousMap.ext fun x => ContinuousLinearMap.ext (key x)
  rfl

/-! ### The rank -/

/-- All fibres have dimension `r`. -/
def HasRank (r : ℕ) : Prop := ∀ x, finrank ℝ (E.fiber x) = r

/-- The rank of a bundle is locally constant. -/
theorem isLocallyConstant_rank [CompleteSpace V] :
    IsLocallyConstant fun x => finrank ℝ (E.fiber x) :=
  TauCeti.isLocallyConstant_finrank_range E.pr.continuous E.isIdempotentElem

/-- Over a connected space every bundle has a rank. -/
theorem exists_hasRank [CompleteSpace V] [PreconnectedSpace X] : ∃ r, E.HasRank r := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => h.elim x⟩
  · exact ⟨_, fun x => E.isLocallyConstant_rank.apply_eq_of_preconnectedSpace x x₀⟩

/-- The rank is at most the dimension of the surrounding space. -/
theorem HasRank.le_finrank [FiniteDimensional ℝ V] [Nonempty X] {E : ProjectionBundle X V}
    {r : ℕ} (h : E.HasRank r) : r ≤ finrank ℝ V :=
  h (Classical.arbitrary X) ▸ Submodule.finrank_le _

/-! ### Constructions -/

variable (X V) in
/-- The trivial bundle with fibre `V`. -/
def trivial : ProjectionBundle X V where
  pr := .const X (.id ℝ V)
  idem _ _ := rfl
  symm _ _ _ := rfl

@[simp] theorem trivial_pr (x : X) (v : V) : (trivial X V).pr x v = v := rfl

@[simp] theorem fiber_trivial (x : X) : (trivial X V).fiber x = ⊤ :=
  top_unique fun v _ => ⟨v, rfl⟩

theorem hasRank_trivial : (trivial X V).HasRank (finrank ℝ V) := fun x => by
  rw [fiber_trivial, finrank_top]

variable (X V) in
/-- The bundle with zero fibres. -/
def zero : ProjectionBundle X V where
  pr := .const X 0
  idem _ _ := rfl
  symm _ _ _ := (inner_zero_left _).trans (inner_zero_right _).symm

theorem hasRank_zero : (zero X V).HasRank 0 := fun x => by
  have h : (zero X V).fiber x = ⊥ := bot_unique fun v ⟨w, hw⟩ => hw.symm
  rw [h, finrank_bot]

/-- The pullback of a bundle. -/
def pullback (g : C(Y, X)) : ProjectionBundle Y V where
  pr := E.pr.comp g
  idem y := E.idem (g y)
  symm y := E.symm (g y)

@[simp] theorem pullback_pr (g : C(Y, X)) (y : Y) : (E.pullback g).pr y = E.pr (g y) := rfl

@[simp] theorem fiber_pullback (g : C(Y, X)) (y : Y) :
    (E.pullback g).fiber y = E.fiber (g y) := rfl

variable {E} in
theorem HasRank.pullback {r : ℕ} (h : E.HasRank r) (g : C(Y, X)) : (E.pullback g).HasRank r :=
  fun y => h (g y)

theorem pullback_id : E.pullback (.id X) = E := rfl

theorem pullback_comp {Z : Type*} [TopologicalSpace Z] (g : C(Y, X)) (h : C(Z, Y)) :
    E.pullback (g.comp h) = (E.pullback g).pullback h := rfl

/-- The orthogonal complement of a bundle in the trivial bundle with fibre `V`. -/
def compl : ProjectionBundle X V where
  pr := ⟨fun x => .id ℝ V - E.pr x, continuous_const.sub E.pr.continuous⟩
  idem x v := by
    change (v - E.pr x v) - E.pr x (v - E.pr x v) = v - E.pr x v
    rw [map_sub, E.idem, sub_self, sub_zero]
  symm x v w := by
    change ⟪v - E.pr x v, w⟫ = ⟪v, w - E.pr x w⟫
    rw [inner_sub_left, inner_sub_right, E.symm]

@[simp] theorem compl_pr (x : X) (v : V) : E.compl.pr x v = v - E.pr x v := rfl

theorem mem_fiber_compl {x : X} {v : V} : v ∈ E.compl.fiber x ↔ E.pr x v = 0 := by
  rw [mem_fiber, compl_pr, sub_eq_self]

/-- The product of two operators, between the Euclidean products of the spaces. -/
def prodOp {V' W' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] :
    (V →L[ℝ] V') × (W →L[ℝ] W') →L[ℝ] (WithLp 2 (V × W) →L[ℝ] WithLp 2 (V' × W')) :=
  (ContinuousLinearMap.compL ℝ (WithLp 2 (V × W)) (V' × W') (WithLp 2 (V' × W'))
      (WithLp.prodContinuousLinearEquiv 2 ℝ V' W').symm.toContinuousLinearMap).comp
    (((ContinuousLinearMap.compL ℝ (WithLp 2 (V × W)) (V × W) (V' × W')).flip
      (WithLp.prodContinuousLinearEquiv 2 ℝ V W).toContinuousLinearMap).comp
        (ContinuousLinearMap.prodMapL ℝ V V' W W'))

theorem prodOp_apply {V' W' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (a : (V →L[ℝ] V') × (W →L[ℝ] W'))
    (v : WithLp 2 (V × W)) : prodOp a v = WithLp.toLp 2 (a.1 v.fst, a.2 v.snd) := rfl

/-- The direct sum of two bundles, in the Euclidean product of the surrounding spaces. -/
def sum (E' : ProjectionBundle X W) : ProjectionBundle X (WithLp 2 (V × W)) where
  pr := ⟨fun x => prodOp (E.pr x, E'.pr x),
    prodOp.continuous.comp (E.pr.continuous.prodMk E'.pr.continuous)⟩
  idem x v := by
    change prodOp (E.pr x, E'.pr x) (prodOp (E.pr x, E'.pr x) v) = prodOp (E.pr x, E'.pr x) v
    rw [prodOp_apply, prodOp_apply]
    exact congrArg (WithLp.toLp 2) (Prod.ext (E.idem x _) (E'.idem x _))
  symm x v w := by
    change ⟪prodOp (E.pr x, E'.pr x) v, w⟫ = ⟪v, prodOp (E.pr x, E'.pr x) w⟫
    simp only [prodOp_apply, WithLp.prod_inner_apply, E.symm, E'.symm]
    rfl

@[simp] theorem sum_pr (E' : ProjectionBundle X W) (x : X) (v : WithLp 2 (V × W)) :
    (E.sum E').pr x v = WithLp.toLp 2 (E.pr x v.fst, E'.pr x v.snd) :=
  prodOp_apply _ _

theorem mem_fiber_sum {E' : ProjectionBundle X W} {x : X} {v : WithLp 2 (V × W)} :
    v ∈ (E.sum E').fiber x ↔ v.fst ∈ E.fiber x ∧ v.snd ∈ E'.fiber x := by
  rw [mem_fiber, mem_fiber, mem_fiber, sum_pr]
  constructor
  · intro h
    exact ⟨congrArg WithLp.fst h, congrArg WithLp.snd h⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    rfl

/-- The fibre of a direct sum is the product of the fibres. -/
def fiberSumEquiv (E' : ProjectionBundle X W) (x : X) :
    (E.sum E').fiber x ≃ₗ[ℝ] E.fiber x × E'.fiber x where
  toFun v := (⟨v.1.fst, (E.mem_fiber_sum.1 v.2).1⟩, ⟨v.1.snd, (E.mem_fiber_sum.1 v.2).2⟩)
  invFun v := ⟨WithLp.toLp 2 (v.1.1, v.2.1), E.mem_fiber_sum.2 ⟨v.1.2, v.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {E} in
/-- The rank of a direct sum. -/
theorem HasRank.sum [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {E' : ProjectionBundle X W}
    {r s : ℕ} (h : E.HasRank r) (h' : E'.HasRank s) : (E.sum E').HasRank (r + s) := fun x => by
  rw [(E.fiberSumEquiv E' x).finrank_eq, finrank_prod, h, h']

/-! ### Images under isometric families and descent -/

section Image

variable [CompleteSpace V] [CompleteSpace W]

/-- The image of a bundle under a continuous family of linear maps `T x : V → W` that are
isometric on the fibres. -/
def isomImage (T : C(X, V →L[ℝ] W)) (hT : ∀ x, ∀ v ∈ E.fiber x, ‖T x v‖ = ‖v‖) :
    ProjectionBundle X W := by
  have key : ∀ x v w, ⟪T x (E.pr x v), T x (E.pr x w)⟫ = ⟪E.pr x v, E.pr x w⟫ := fun x v w => by
    have h1 := hT x _ (E.pr_mem x v)
    have h2 := hT x _ (E.pr_mem x w)
    have h3 := hT x _ (E.pr_mem x (v + w))
    rw [map_add, map_add] at h3
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, h1, h2, h3]
  let S : X → V →L[ℝ] W := fun x => (T x).comp (E.pr x)
  have hS : Continuous S := T.continuous.clm_comp E.pr.continuous
  have adj : ∀ x v, ContinuousLinearMap.adjoint (S x) (S x v) = E.pr x v := fun x v =>
    ext_inner_right ℝ fun w => by
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (key x v w).trans (by rw [E.symm, E.idem, ← E.symm])
  exact
    { pr := ⟨fun x => (S x).comp (ContinuousLinearMap.adjoint (S x)),
        hS.clm_comp ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := W)).continuous.comp hS)⟩
      idem := fun x v => by
        change S x (ContinuousLinearMap.adjoint (S x) (S x (ContinuousLinearMap.adjoint (S x) v))) =
          S x (ContinuousLinearMap.adjoint (S x) v)
        rw [adj]
        exact congrArg (T x) (E.idem x _)
      symm := fun x v w => by
        change ⟪S x (ContinuousLinearMap.adjoint (S x) v), w⟫ =
          ⟪v, S x (ContinuousLinearMap.adjoint (S x) w)⟫
        rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left] }

variable (T : C(X, V →L[ℝ] W)) (hT : ∀ x, ∀ v ∈ E.fiber x, ‖T x v‖ = ‖v‖)

theorem isomImage_pr (x : X) (w : W) : (E.isomImage T hT).pr x w =
    T x (E.pr x (ContinuousLinearMap.adjoint ((T x).comp (E.pr x)) w)) := rfl

/-- On the image of the fibre the projection of `isomImage` is the identity. -/
theorem isomImage_pr_apply (x : X) {v : V} (hv : v ∈ E.fiber x) :
    (E.isomImage T hT).pr x (T x v) = T x v := by
  have h : ∀ w, ⟪T x v, (T x).comp (E.pr x) w⟫ = ⟪v, w⟫ := fun w => by
    have h1 := hT x _ hv
    have h2 := hT x _ (E.pr_mem x w)
    have h3 := hT x _ ((E.fiber x).add_mem hv (E.pr_mem x w))
    rw [map_add] at h3
    change ⟪T x v, T x (E.pr x w)⟫ = _
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, h1, h2, h3,
      ← real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← E.symm,
      E.mem_fiber.1 hv]
  have h' : ContinuousLinearMap.adjoint ((T x).comp (E.pr x)) (T x v) = v :=
    ext_inner_right ℝ fun w => by rw [ContinuousLinearMap.adjoint_inner_left, h]
  rw [isomImage_pr, h', E.mem_fiber.1 hv]

/-- The fibre of the image is the image of the fibre. -/
theorem fiber_isomImage (x : X) :
    (E.isomImage T hT).fiber x = (E.fiber x).map (T x : V →ₗ[ℝ] W) := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, E.pr_mem x _, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ((E.isomImage T hT).mem_fiber).2 (E.isomImage_pr_apply T hT x hv)

variable {E} in
theorem HasRank.isomImage {r : ℕ} (h : E.HasRank r) : (E.isomImage T hT).HasRank r := fun x => by
  rw [fiber_isomImage, ← h x]
  refine (LinearEquiv.finrank_eq (LinearEquiv.ofBijective
    ((T x : V →ₗ[ℝ] W).submoduleMap (E.fiber x)) ⟨?_, ?_⟩)).symm
  · refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_
    have h0 : T x v = 0 := congrArg Subtype.val hv
    rw [ZeroMemClass.coe_zero, ← norm_eq_zero, ← hT x v v.2, h0, norm_zero]
  · exact (T x : V →ₗ[ℝ] W).submoduleMap_surjective (E.fiber x)

end Image

omit [TopologicalSpace Y] in
/-- The projections of a bundle are constant where the fibres are. -/
theorem factorsThrough_pr {q : X → Y} (h : ∀ x x', q x = q x' → E.fiber x = E.fiber x') :
    Function.FactorsThrough E.pr q := fun x x' hx => by
  have h1 : E.pullback (.const Unit x) = E.pullback (.const Unit x') :=
    ext_fiber fun _ => h x x' hx
  exact congrArg (fun E' : ProjectionBundle Unit V => E'.pr ()) h1

/-- The projections of the descended bundle, on representatives. -/
theorem lift_pr {q : C(X, Y)} (hq : IsQuotientMap q)
    (h : ∀ x x', q x = q x' → E.fiber x = E.fiber x') (x : X) :
    hq.lift E.pr (E.factorsThrough_pr h) (q x) = E.pr x :=
  DFunLike.congr_fun (hq.lift_comp E.pr (E.factorsThrough_pr h)) x

/-- Descent along a quotient map: a bundle whose fibres are constant on the fibres of `q` comes
from the quotient. -/
def descend {q : C(X, Y)} (hq : IsQuotientMap q)
    (h : ∀ x x', q x = q x' → E.fiber x = E.fiber x') : ProjectionBundle Y V where
  pr := hq.lift E.pr (E.factorsThrough_pr h)
  idem := hq.surjective.forall.2 fun x => by rw [E.lift_pr hq h]; exact E.idem x
  symm := hq.surjective.forall.2 fun x => by rw [E.lift_pr hq h]; exact E.symm x

@[simp] theorem descend_pr {q : C(X, Y)} (hq : IsQuotientMap q)
    (h : ∀ x x', q x = q x' → E.fiber x = E.fiber x') (x : X) :
    (E.descend hq h).pr (q x) = E.pr x :=
  E.lift_pr hq h x

/-- The pullback of the descended bundle is the given bundle. -/
theorem pullback_descend {q : C(X, Y)} (hq : IsQuotientMap q)
    (h : ∀ x x', q x = q x' → E.fiber x = E.fiber x') : (E.descend hq h).pullback q = E :=
  ext_fiber fun x => by
    ext v
    rw [mem_fiber, mem_fiber, pullback_pr, descend_pr]

theorem fiber_descend {q : C(X, Y)} (hq : IsQuotientMap q)
    (h : ∀ x x', q x = q x' → E.fiber x = E.fiber x') (x : X) :
    (E.descend hq h).fiber (q x) = E.fiber x :=
  congrArg (fun E' : ProjectionBundle X V => E'.fiber x) (E.pullback_descend hq h)

variable {E} in
theorem HasRank.descend {q : C(X, Y)} (hq : IsQuotientMap q)
    (h : ∀ x x', q x = q x' → E.fiber x = E.fiber x') {r : ℕ} (hr : E.HasRank r) :
    (E.descend hq h).HasRank r :=
  hq.surjective.forall.2 fun x => by rw [fiber_descend]; exact hr x

end ProjectionBundle

end TopComb
