module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Analysis.Normed.Operator.IdempotentRange

/-!
# Complex vector bundles as families of projections

A complex vector bundle over `X` inside the trivial bundle with fibre `V`, for a complex inner
product space `V`, is given by the continuous family of the orthogonal projections onto its fibres.

* `TopComb.ComplexProjectionBundle X V`: a continuous family of orthogonal projections of `V`;
* `ComplexProjectionBundle.fiber`, `ComplexProjectionBundle.HasRank`: the fibres and the rank,
  which is locally constant (`ComplexProjectionBundle.isLocallyConstant_rank`);
* `ComplexProjectionBundle.trivial`, `ComplexProjectionBundle.zero`,
  `ComplexProjectionBundle.pullback`, `ComplexProjectionBundle.compl`,
  `ComplexProjectionBundle.sum`: trivial bundles, pullbacks, orthogonal complements, direct sums;
* `ComplexProjectionBundle.descend`: descent along a quotient map;
* `ComplexProjectionBundle.FiberMap`: continuous families of linear maps that are injective on the
  fibres.

See M. F. Atiyah, *K-Theory* (1967), Chapter I, for the correspondence between vector bundles over
compact spaces and families of projections. The real case is `TopComb.ProjectionBundle`.
-/

@[expose] public section

noncomputable section

open Topology Module
open scoped ComplexInnerProductSpace

namespace TopComb

/-- A complex vector bundle over `X`, given as a continuous family of orthogonal projections of the
complex inner product space `V`. The fibre over `x` is the range of `pr x`. -/
structure ComplexProjectionBundle (X V : Type*) [TopologicalSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] where
  /-- The projection of `V` onto the fibre over a point. -/
  pr : C(X, V →L[ℂ] V)
  /-- The operators are idempotent. -/
  idem : ∀ x v, pr x (pr x v) = pr x v
  /-- The operators are symmetric. -/
  symm : ∀ x v w, ⟪pr x v, w⟫ = ⟪v, pr x w⟫

namespace ComplexProjectionBundle

variable {X Y V W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (E : ComplexProjectionBundle X V)

/-- The fibre over a point, a subspace of `V`. -/
def fiber (x : X) : Submodule ℂ V := (E.pr x).range

/-- A vector lies in the fibre if and only if the projection fixes it. -/
theorem mem_fiber {x : X} {v : V} : v ∈ E.fiber x ↔ E.pr x v = v :=
  ⟨fun ⟨w, hw⟩ => by rw [← hw]; exact E.idem x w, fun h => ⟨v, h⟩⟩

/-- The projection maps into the fibre. -/
theorem pr_mem (x : X) (v : V) : E.pr x v ∈ E.fiber x := ⟨v, rfl⟩

/-- The operators of the family are idempotent elements. -/
theorem isIdempotentElem (x : X) : IsIdempotentElem (E.pr x) :=
  ContinuousLinearMap.ext (E.idem x)

/-- Two bundles in the same space `V` with the same fibres are equal. -/
theorem ext_fiber {E E' : ComplexProjectionBundle X V} (h : ∀ x, E.fiber x = E'.fiber x) :
    E = E' := by
  have key : ∀ x v, E.pr x v = E'.pr x v := fun x v => by
    have h1 : ∀ w, E'.pr x (E.pr x w) = E.pr x w := fun w =>
      E'.mem_fiber.1 (h x ▸ E.pr_mem x w)
    have h2 : ∀ w, E.pr x (E'.pr x w) = E'.pr x w := fun w =>
      E.mem_fiber.1 (h x ▸ E'.pr_mem x w)
    refine ext_inner_right ℂ fun w => ?_
    rw [← h1, E'.symm, E.symm, h2, ← E'.symm]
  obtain ⟨p, _, _⟩ := E
  obtain ⟨p', _, _⟩ := E'
  obtain rfl : p = p' := ContinuousMap.ext fun x => ContinuousLinearMap.ext (key x)
  rfl

/-! ### The rank -/

/-- All fibres have complex dimension `r`. -/
def HasRank (r : ℕ) : Prop := ∀ x, finrank ℂ (E.fiber x) = r

/-- The rank of a bundle is locally constant. -/
theorem isLocallyConstant_rank [CompleteSpace V] :
    IsLocallyConstant fun x => finrank ℂ (E.fiber x) :=
  TauCeti.isLocallyConstant_finrank_range E.pr.continuous E.isIdempotentElem

/-- Over a connected space every bundle has a rank. -/
theorem exists_hasRank [CompleteSpace V] [PreconnectedSpace X] : ∃ r, E.HasRank r := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => h.elim x⟩
  · exact ⟨_, fun x => E.isLocallyConstant_rank.apply_eq_of_preconnectedSpace x x₀⟩

/-- The rank is at most the dimension of the surrounding space. -/
theorem HasRank.le_finrank [FiniteDimensional ℂ V] [Nonempty X] {E : ComplexProjectionBundle X V}
    {r : ℕ} (h : E.HasRank r) : r ≤ finrank ℂ V :=
  h (Classical.arbitrary X) ▸ Submodule.finrank_le _

/-! ### Constructions -/

variable (X V) in
/-- The trivial bundle with fibre `V`. -/
def trivial : ComplexProjectionBundle X V where
  pr := .const X (.id ℂ V)
  idem _ _ := rfl
  symm _ _ _ := rfl

@[simp] theorem trivial_pr (x : X) (v : V) : (trivial X V).pr x v = v := rfl

@[simp] theorem fiber_trivial (x : X) : (trivial X V).fiber x = ⊤ :=
  top_unique fun v _ => ⟨v, rfl⟩

theorem hasRank_trivial : (trivial X V).HasRank (finrank ℂ V) := fun x => by
  rw [fiber_trivial, finrank_top]

variable (X V) in
/-- The bundle with zero fibres. -/
def zero : ComplexProjectionBundle X V where
  pr := .const X 0
  idem _ _ := rfl
  symm _ _ _ := (inner_zero_left _).trans (inner_zero_right _).symm

theorem hasRank_zero : (zero X V).HasRank 0 := fun x => by
  have h : (zero X V).fiber x = ⊥ := bot_unique fun v ⟨w, hw⟩ => hw.symm
  rw [h, finrank_bot]

/-- The pullback of a bundle. -/
def pullback (g : C(Y, X)) : ComplexProjectionBundle Y V where
  pr := E.pr.comp g
  idem y := E.idem (g y)
  symm y := E.symm (g y)

@[simp] theorem pullback_pr (g : C(Y, X)) (y : Y) : (E.pullback g).pr y = E.pr (g y) := rfl

@[simp] theorem fiber_pullback (g : C(Y, X)) (y : Y) :
    (E.pullback g).fiber y = E.fiber (g y) := rfl

variable {E} in
theorem HasRank.pullback {r : ℕ} (h : E.HasRank r) (g : C(Y, X)) : (E.pullback g).HasRank r :=
  fun y => h (g y)

/-- The orthogonal complement of a bundle in the trivial bundle with fibre `V`. -/
def compl : ComplexProjectionBundle X V where
  pr := ⟨fun x => .id ℂ V - E.pr x, continuous_const.sub E.pr.continuous⟩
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
def prodOp {V' W' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] :
    (V →L[ℂ] V') × (W →L[ℂ] W') →L[ℂ] (WithLp 2 (V × W) →L[ℂ] WithLp 2 (V' × W')) :=
  (ContinuousLinearMap.compL ℂ (WithLp 2 (V × W)) (V' × W') (WithLp 2 (V' × W'))
      (WithLp.prodContinuousLinearEquiv 2 ℂ V' W').symm.toContinuousLinearMap).comp
    (((ContinuousLinearMap.compL ℂ (WithLp 2 (V × W)) (V × W) (V' × W')).flip
      (WithLp.prodContinuousLinearEquiv 2 ℂ V W).toContinuousLinearMap).comp
        (ContinuousLinearMap.prodMapL ℂ V V' W W'))

theorem prodOp_apply {V' W' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] (a : (V →L[ℂ] V') × (W →L[ℂ] W'))
    (v : WithLp 2 (V × W)) : prodOp a v = WithLp.toLp 2 (a.1 v.fst, a.2 v.snd) := rfl

/-- The direct sum of two bundles, in the Euclidean product of the surrounding spaces. -/
def sum (E' : ComplexProjectionBundle X W) : ComplexProjectionBundle X (WithLp 2 (V × W)) where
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

@[simp] theorem sum_pr (E' : ComplexProjectionBundle X W) (x : X) (v : WithLp 2 (V × W)) :
    (E.sum E').pr x v = WithLp.toLp 2 (E.pr x v.fst, E'.pr x v.snd) :=
  prodOp_apply _ _

theorem mem_fiber_sum {E' : ComplexProjectionBundle X W} {x : X} {v : WithLp 2 (V × W)} :
    v ∈ (E.sum E').fiber x ↔ v.fst ∈ E.fiber x ∧ v.snd ∈ E'.fiber x := by
  rw [mem_fiber, mem_fiber, mem_fiber, sum_pr]
  constructor
  · intro h
    exact ⟨congrArg WithLp.fst h, congrArg WithLp.snd h⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    rfl

/-- The fibre of a direct sum is the product of the fibres. -/
def fiberSumEquiv (E' : ComplexProjectionBundle X W) (x : X) :
    (E.sum E').fiber x ≃ₗ[ℂ] E.fiber x × E'.fiber x where
  toFun v := (⟨v.1.fst, (E.mem_fiber_sum.1 v.2).1⟩, ⟨v.1.snd, (E.mem_fiber_sum.1 v.2).2⟩)
  invFun v := ⟨WithLp.toLp 2 (v.1.1, v.2.1), E.mem_fiber_sum.2 ⟨v.1.2, v.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {E} in
/-- The rank of a direct sum. -/
theorem HasRank.sum [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {E' : ComplexProjectionBundle X W} {r s : ℕ} (h : E.HasRank r) (h' : E'.HasRank s) :
    (E.sum E').HasRank (r + s) := fun x => by
  rw [(E.fiberSumEquiv E' x).finrank_eq, finrank_prod, h, h']

/-! ### Descent -/

omit [TopologicalSpace Y] in
/-- The projections of a bundle are constant where the fibres are. -/
theorem factorsThrough_pr {q : X → Y} (h : ∀ x x', q x = q x' → E.fiber x = E.fiber x') :
    Function.FactorsThrough E.pr q := fun x x' hx => by
  have h1 : E.pullback (.const Unit x) = E.pullback (.const Unit x') :=
    ext_fiber fun _ => h x x' hx
  exact congrArg (fun E' : ComplexProjectionBundle Unit V => E'.pr ()) h1

/-- The projections of the descended bundle, on representatives. -/
theorem lift_pr {q : C(X, Y)} (hq : IsQuotientMap q)
    (h : ∀ x x', q x = q x' → E.fiber x = E.fiber x') (x : X) :
    hq.lift E.pr (E.factorsThrough_pr h) (q x) = E.pr x :=
  DFunLike.congr_fun (hq.lift_comp E.pr (E.factorsThrough_pr h)) x

/-- Descent along a quotient map: a bundle whose fibres are constant on the fibres of `q` comes
from the quotient. -/
def descend {q : C(X, Y)} (hq : IsQuotientMap q)
    (h : ∀ x x', q x = q x' → E.fiber x = E.fiber x') : ComplexProjectionBundle Y V where
  pr := hq.lift E.pr (E.factorsThrough_pr h)
  idem := hq.surjective.forall.2 fun x => by rw [E.lift_pr hq h]; exact E.idem x
  symm := hq.surjective.forall.2 fun x => by rw [E.lift_pr hq h]; exact E.symm x

@[simp] theorem descend_pr {q : C(X, Y)} (hq : IsQuotientMap q)
    (h : ∀ x x', q x = q x' → E.fiber x = E.fiber x') (x : X) :
    (E.descend hq h).pr (q x) = E.pr x :=
  E.lift_pr hq h x

theorem fiber_descend {q : C(X, Y)} (hq : IsQuotientMap q)
    (h : ∀ x x', q x = q x' → E.fiber x = E.fiber x') (x : X) :
    (E.descend hq h).fiber (q x) = E.fiber x := by
  ext v
  rw [mem_fiber, mem_fiber, descend_pr]

variable {E} in
theorem HasRank.descend {q : C(X, Y)} (hq : IsQuotientMap q)
    (h : ∀ x x', q x = q x' → E.fiber x = E.fiber x') {r : ℕ} (hr : E.HasRank r) :
    (E.descend hq h).HasRank r :=
  hq.surjective.forall.2 fun x => by rw [fiber_descend]; exact hr x

/-! ### Fibrewise injective linear maps -/

/-- A continuous family of linear maps `op x : V → W` that maps the fibre of `E` over `x`
injectively into the fibre of `E'` over `g x`. -/
structure FiberMap {X Y V W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (g : C(X, Y)) (E : ComplexProjectionBundle X V) (E' : ComplexProjectionBundle Y W) where
  /-- The linear map over a point. -/
  op : C(X, V →L[ℂ] W)
  /-- The linear maps preserve the fibres. -/
  mem : ∀ x, ∀ v ∈ E.fiber x, op x v ∈ E'.fiber (g x)
  /-- The linear maps are injective on the fibres. -/
  inj : ∀ x, ∀ v ∈ E.fiber x, op x v = 0 → v = 0

namespace FiberMap

variable {Z U : Type*} [TopologicalSpace Z] [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  {E : ComplexProjectionBundle X V} {E' : ComplexProjectionBundle Y W}
  {E'' : ComplexProjectionBundle Z U}

variable (E) in
/-- The identity. -/
def id : FiberMap (.id X) E E where
  op := .const X (.id ℂ V)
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
def ofPullback (E' : ComplexProjectionBundle Y W) (g : C(X, Y)) :
    FiberMap g (E'.pullback g) E' where
  op := .const X (.id ℂ W)
  mem _ _ hv := hv
  inj _ _ _ h := h

/-- A map over `g` is a map to the pullback along `g`. -/
def toPullback {g : C(X, Y)} (φ : FiberMap g E E') : FiberMap (.id X) E (E'.pullback g) where
  op := φ.op
  mem := φ.mem
  inj := φ.inj

/-- The map of a bundle to the descended bundle. -/
def toDescend (E : ComplexProjectionBundle X V) {q : C(X, Y)} (hq : IsQuotientMap q)
    (h : ∀ x x', q x = q x' → E.fiber x = E.fiber x') : FiberMap q E (E.descend hq h) where
  op := .const X (.id ℂ V)
  mem x v hv := by rw [fiber_descend]; exact hv
  inj _ _ _ h := h

/-- A fibrewise injective linear map to a vector space is a map to a trivial bundle. -/
def toTrivial (E : ComplexProjectionBundle X V) (op : C(X, V →L[ℂ] W))
    (inj : ∀ x, ∀ v ∈ E.fiber x, op x v = 0 → v = 0) :
    FiberMap (.id X) E (trivial X W) where
  op := op
  mem x v _ := by rw [fiber_trivial]; exact Submodule.mem_top
  inj := inj

/-- The direct sum of two fibrewise injective maps. -/
def sum {V' W' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [NormedAddCommGroup W']
    [InnerProductSpace ℂ W'] {g : C(X, Y)} {F : ComplexProjectionBundle X V'}
    {F' : ComplexProjectionBundle Y W'} (φ : FiberMap g E E') (ψ : FiberMap g F F') :
    FiberMap g (E.sum F) (E'.sum F') where
  op := ⟨fun x => prodOp (φ.op x, ψ.op x),
    prodOp.continuous.comp (φ.op.continuous.prodMk ψ.op.continuous)⟩
  mem x _ hv := E'.mem_fiber_sum.2
    ⟨φ.mem x _ (E.mem_fiber_sum.1 hv).1, ψ.mem x _ (E.mem_fiber_sum.1 hv).2⟩
  inj x _ hv h0 := WithLp.ofLp_injective 2
    (Prod.ext (φ.inj x _ (E.mem_fiber_sum.1 hv).1 (congrArg WithLp.fst h0))
      (ψ.inj x _ (E.mem_fiber_sum.1 hv).2 (congrArg WithLp.snd h0)))

/-- Over the total space of a bundle split into two orthogonal summands `E = F ⊕ F'` inside `V`, the
map `(v, w) ↦ v + w`. -/
def addMap {F F' : ComplexProjectionBundle X V} (hF : ∀ x, F.fiber x ≤ E.fiber x)
    (hF' : ∀ x, F'.fiber x ≤ E.fiber x) (h : ∀ x, ∀ v ∈ F'.fiber x, F.pr x v = 0) :
    FiberMap (.id X) (F.sum F') E where
  op := .const X (((ContinuousLinearMap.fst ℂ V V) + (.snd ℂ V V)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ V V).toContinuousLinearMap)
  mem x _ hv := (E.fiber x).add_mem (hF x (F.mem_fiber_sum.1 hv).1) (hF' x (F.mem_fiber_sum.1 hv).2)
  inj x v hv h0 := by
    obtain ⟨h1, h2⟩ := F.mem_fiber_sum.1 hv
    have h0' : v.fst + v.snd = 0 := h0
    have h3 := congrArg (F.pr x) h0'
    rw [map_add, F.mem_fiber.1 h1, h x _ h2, add_zero, map_zero] at h3
    rw [h3, zero_add] at h0'
    exact WithLp.ofLp_injective 2 (Prod.ext h3 h0')

end FiberMap

end ComplexProjectionBundle

end TopComb
