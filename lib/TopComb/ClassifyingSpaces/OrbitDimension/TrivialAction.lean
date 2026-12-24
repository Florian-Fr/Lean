module

public import TopComb.ClassifyingSpaces.OrbitDimension.SphereOrbits

/-!
# The multiplication by `t` for trivial actions

Let `X` be a circle space with an invariant subset `A` and `K` a field. By the Gysin sequence the
multiplication by `t` on `H^*_{S¹}(X, A; K)` is injective if and only if the restriction
`H^*_{S¹}(X, A; K) → H^*(X, A; K)` is onto. This is the case if the action is trivial, since then
the projection `ES¹ × X → X` factors through the orbit space. So the equality (6.3) in T. tom Dieck,
*Transformation Groups* (de Gruyter 1987), III.6, p. 219, holds for the fixed point set of a circle
space.

* `TopComb.OrbitDimension.injective_chernOperator`: the criterion for free circle spaces;
* `TopComb.OrbitDimension.injective_borelOperator_of_trivial`: trivial actions.
-/

public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti
open TopComb.PairLocalization (H R pull rel)

namespace TopComb.OrbitDimension

open CircleNumeration RelativeDouble OrbitPairs
open PairCohomology (Total of)

variable {K : Type} [Field K]

section Criterion

variable {P : Type} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  (l : C(P, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)
  (B : SubMulAction Circle P)

omit [ContinuousSMul Circle P] in
/-- The components of the product with `c`. -/
theorem chernOperator_apply (x : Total K (pair (orbitSet B))) (n : ℕ) :
    chernOperator l hl B x (n + 2) =
      relCup (ModuleCat.of K K) (orbitSet B) (chern K l hl) n (n + 2) (add_comm 2 n) (x n) := by
  induction x using DirectSum.induction_on with
  | zero =>
    rw [map_zero]
    exact (map_zero _).symm
  | of i x =>
    refine (congrArg (fun y : Total K (pair (orbitSet B)) ↦ y (n + 2))
      (chernOperator_of l hl B i (i + 2) (add_comm 2 i) x)).trans ?_
    by_cases h : i = n
    · subst h
      refine (DirectSum.lof_apply K _ _).trans (congrArg _ (DirectSum.lof_apply K i x).symm)
    · refine (DirectSum.of_eq_of_ne _ _ _ (by omega)).trans ?_
      have h₀ : (DirectSum.of (PairCohomology.Group K (pair (orbitSet B))) i x) n = 0 :=
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)
      exact (map_zero _).symm.trans (congrArg _ h₀.symm)
  | add x y hx hy =>
    rw [map_add]
    refine (congrArg₂ (· + ·) hx hy).trans ?_
    exact (map_add _ (x n) (y n)).symm

/-- **The criterion**: the product with `c` on `H^*(P/S¹, B/S¹; K)` is injective if the restriction
`H^*(P/S¹, B/S¹; K) → H^*(P, B; K)` is onto. -/
theorem injective_chernOperator
    (h : ∀ n, Function.Surjective (relProj (ModuleCat.of K K) B n)) :
    Function.Injective (chernOperator (K := K) l hl B) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ DFinsupp.ext fun n ↦ ?_
  have h₀ := (chernOperator_apply l hl B x n).symm.trans
    (congrArg (fun y : Total K (pair (orbitSet B)) ↦ y (n + 2)) hx)
  obtain ⟨y, hy⟩ := (exact_relativeGysin_relCup (ModuleCat.of K K) l hl B (n + 1) n rfl
    (add_comm 2 n) (x n)).1 h₀
  obtain ⟨z, rfl⟩ := h (n + 1) y
  exact hy.symm.trans ((exact_relProj_relativeGysin (ModuleCat.of K K) l hl B (n + 1) n rfl _).2
    ⟨z, rfl⟩)

end Criterion

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  (A : SubMulAction Circle X)

/-- The multiplication by `t` is injective if `H^*_{S¹}(X, A; K) → H^*(ES¹ × X, ES¹ × A; K)` is
onto. -/
theorem injective_borelOperator
    (h : ∀ n, Function.Surjective
      (relProj (ModuleCat.of K K) (CirclePeriodicity.total A) n)) :
    Function.Injective (borelOperator K A) :=
  injective_chernOperator _ _ _ h

omit [ContinuousSMul Circle X] in
/-- For a trivial action the restriction to the fibre is onto. -/
theorem surjective_relProj_of_trivial (ht : ∀ (g : Circle) (x : X), g • x = x) (n : ℕ) :
    Function.Surjective (relProj (ModuleCat.of K K) (CirclePeriodicity.total A) n) := by
  let q : C(orbitRel.Quotient Circle (MilnorJoin Circle × X), X) :=
    ⟨Quotient.lift (fun z ↦ z.2) (by
      rintro _ z ⟨g, rfl⟩
      exact ht g z.2), continuous_snd.quotient_lift _⟩
  have hq : MapsTo q (orbitSet (CirclePeriodicity.total A)) (A : Set X) := by
    intro z hz
    induction z using Quotient.inductionOn with | _ z
    exact (mk_mem_orbitSet (CirclePeriodicity.total A)).1 hz
  intro y
  obtain ⟨x, hx⟩ := (CirclePeriodicity.bijective_totalProj (ModuleCat.of K K) (A : Set X) n).2 y
  refine ⟨rel _ (pairMap q hq) n x, ?_⟩
  refine (rel_rel _ _ n x).trans (Eq.trans (congrArg (fun φ ↦ rel (ModuleCat.of K K) φ n x) ?_) hx)
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl

/-- **Trivial actions**: the multiplication by `t` on `H^*_{S¹}(X, A; K)` is injective if `S¹` acts
trivially on `X`. -/
theorem injective_borelOperator_of_trivial (ht : ∀ (g : Circle) (x : X), g • x = x) :
    Function.Injective (borelOperator K A) :=
  injective_borelOperator A (surjective_relProj_of_trivial A ht)

end TopComb.OrbitDimension
