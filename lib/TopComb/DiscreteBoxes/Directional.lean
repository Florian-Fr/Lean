module

public import TopComb.DiscreteBoxes.Chains
public import TopComb.AbstractConvexity.Halfspace
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Traces of boxes and H-convex sets

A finite set of directions gives a convexity on any point set. Its Radon number is at
most one more than the number of directions, by the argument of Lemma 2.4 of
arXiv:2404.14308. The strict cuts in these directions give a separating family.
-/

@[expose] public section

open Finset TopComb.AbstractConvexity

namespace TopComb.DiscreteBoxes

variable {D X Y V : Type*} {d k : ℕ}

/-- A point outside the set exceeds all its points in some direction. Both open and
closed upper bounds are allowed. -/
def IsDirectional (L : D → X → ℝ) (A : Set X) : Prop :=
  ∀ x ∉ A, ∃ i, ∀ y ∈ A, L i y < L i x

theorem IsDirectional.preimage {L : D → X → ℝ} {A : Set X} (h : IsDirectional L A)
    (f : Y → X) : IsDirectional (fun i => L i ∘ f) (f ⁻¹' A) := by
  intro x hx
  obtain ⟨i, hi⟩ := h (f x) hx
  exact ⟨i, fun y hy => hi (f y) hy⟩

/-- The conditions in each direction form a chain under inclusion. -/
theorem nonempty_chainPresentation_of_isDirectional {L : D → X → ℝ} {B : V → Set X}
    (hB : ∀ v, IsDirectional L (B v)) : Nonempty (ChainPresentation B D) := by
  let U (i : D) (v : V) := {x | ∃ y ∈ B v, L i x ≤ L i y}
  refine ⟨⟨U, fun i v w => or_iff_not_imp_left.2 fun h => ?_, fun v x => ?_⟩⟩
  · obtain ⟨x, hx, hxw⟩ := Set.not_subset.1 h
    obtain ⟨p, hp, hxp⟩ := hx
    rintro z ⟨q, hq, hzq⟩
    exact ⟨p, hp, hzq.trans ((le_of_not_ge fun hqx => hxw ⟨q, hq, hqx⟩).trans hxp)⟩
  · refine ⟨fun hx i => ⟨x, hx, le_rfl⟩, fun hx => ?_⟩
    by_contra h
    obtain ⟨i, hi⟩ := hB v x h
    obtain ⟨y, hy, hxy⟩ := hx i
    exact (hi y hy).not_ge hxy

section Convexity

variable [Nonempty D] (L : D → X → ℝ)

/-- Convexity determined by upper bounds on the functions `L i`. -/
def directionalConvexity : Convex.ClosureSpace X where
  sets := {A | IsDirectional L A}
  empty_mem := fun _ _ => ⟨Classical.arbitrary D, fun _ hy => hy.elim⟩
  univ_mem := fun x hx => (hx (Set.mem_univ x)).elim
  sInter_mem F hF := by
    intro x hx
    simp only [Set.mem_sInter, not_forall] at hx
    obtain ⟨A, hA, hxA⟩ := hx
    obtain ⟨i, hi⟩ := hF hA x hxA
    exact ⟨i, fun y hy => hi y (hy A hA)⟩

/-- Strict cuts in the given directions. -/
def directionalCuts (L : D → X → ℝ) : Set (Set X) :=
  {A | ∃ i b, A = {x | L i x < b}}

/-- The strict cuts separate points outside a hull from the points of the hull. -/
theorem separates_directional :
    IsSeparatingFamily (directionalConvexity L) (directionalCuts L) where
  mem_sets := by
    rintro _ ⟨i, b, rfl⟩ x hx
    exact ⟨i, fun _ hy => lt_of_lt_of_le hy (le_of_not_gt hx)⟩
  exists_separating S _ x hx := by
    obtain ⟨i, hi⟩ := (directionalConvexity L).hull_mem S x hx
    exact ⟨_, ⟨i, L i x, rfl⟩, fun y hy => hi y ((directionalConvexity L).subset_hull S hy),
      lt_irrefl (L i x)⟩

/-- The directional Radon bound from Section 2.2 of arXiv:2404.14308. A singleton
outside the chosen maxima and its complement have intersecting hulls. -/
theorem radonNumber_directional_le [Fintype D] :
    (directionalConvexity L).radonNumber 2 ≤ (Fintype.card D + 1 : ℕ) := by
  refine partitionBound_two_iff.1 fun x => ?_
  choose m _ hm using fun i => univ.exists_max_image (fun j => L i (x j)) univ_nonempty
  obtain ⟨a, ha⟩ : ∃ a, ∀ i, m i ≠ a := by
    by_contra! hall
    have := Fintype.card_le_of_surjective m hall
    simp at this
  let π := fun j => if j = a then (0 : Fin 2) else 1
  refine ⟨π, x a, Set.mem_iInter.2 fun j => ?_⟩
  fin_cases j
  · exact (directionalConvexity L).subset_hull _ ⟨a, by simp [π], rfl⟩
  · by_contra hx
    obtain ⟨i, hi⟩ := (directionalConvexity L).hull_mem _ _ hx
    exact (hi _ ((directionalConvexity L).subset_hull _
      ⟨m i, by simp [π, ha], rfl⟩)).not_ge (hm i a (mem_univ _))

end Convexity

/-- The coordinate directions, with both signs. -/
noncomputable def boxDirections : Bool × Fin d → (Fin d → ℝ) →ₗ[ℝ] ℝ
  | (true, j) => LinearMap.proj j
  | (false, j) => -LinearMap.proj j

/-- Products of intervals are directional sets for the signed coordinates. -/
theorem isDirectional_of_isIntervalProduct {A : Set (Fin d → ℝ)}
    (hA : Piercing.IsIntervalProduct A) : IsDirectional (fun i => ⇑(boxDirections i)) A := by
  obtain ⟨I, hI, rfl⟩ := hA
  intro x hx
  rw [Set.mem_univ_pi] at hx
  obtain ⟨j, hj⟩ := not_forall.1 hx
  by_cases h : ∀ a ∈ I j, a < x j
  · exact ⟨(true, j), fun y hy => h _ (Set.mem_univ_pi.1 hy j)⟩
  push Not at h
  obtain ⟨a, ha, hxa⟩ := h
  refine ⟨(false, j), fun y hy => ?_⟩
  change -(y j) < -(x j)
  exact neg_lt_neg (lt_of_not_ge fun hyx =>
    hj ((hI j).out (Set.mem_univ_pi.1 hy j) ha ⟨hyx, hxa⟩))

/-- Definition 5.1 of arXiv:2404.14308. An intersection of closed halfspaces with normals
from the finite family `H`. The offsets allowed for a direction may form the empty set. -/
def IsHConvex (H : Fin k → Fin d → ℝ) (A : Set (Fin d → ℝ)) : Prop :=
  ∃ C : Fin k → Set ℝ, ∀ x, x ∈ A ↔ ∀ i, ∀ c ∈ C i, H i ⬝ᵥ x ≤ c

/-- The linear forms associated to the normals of the halfspaces. -/
noncomputable def normalForms (H : Fin k → Fin d → ℝ) (i : Fin k) :
    (Fin d → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ (H i)

variable {H : Fin k → Fin d → ℝ}

/-- Any violated halfspace exhibits a separating direction for an H-convex set. -/
theorem IsHConvex.isDirectional {A : Set (Fin d → ℝ)} (hA : IsHConvex H A) :
    IsDirectional (fun i => ⇑(normalForms H i)) A := by
  obtain ⟨C, hC⟩ := hA
  intro x hx
  rw [hC] at hx
  push Not at hx
  obtain ⟨i, c, hc, hcx⟩ := hx
  exact ⟨i, fun y hy => lt_of_le_of_lt ((hC y).1 hy i c hc) hcx⟩

/-- The chain presentation of a family of H-convex sets uses one chain per normal. -/
theorem nonempty_chainPresentation_of_isHConvex {B : V → Set (Fin d → ℝ)}
    (hB : ∀ v, IsHConvex H (B v)) : Nonempty (ChainPresentation B (Fin k)) :=
  nonempty_chainPresentation_of_isDirectional fun v => (hB v).isDirectional

end TopComb.DiscreteBoxes
