module

public import TopComb.MetricThickening.Complex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Metric spaces with centers

Let `½ ≤ λ < 1` and `D₀ > 0`. A metric space `X` has *`λ`-centers below `D₀`* if to every finite
nonempty set `A ⊆ X` of diameter `< D₀` a point `c(A)` is assigned with `d(c(A), a) ≤ λ diam A` for
`a ∈ A` and `d(c(A), c(B)) ≤ λ diam A` for every nonempty `B ⊆ A` (Definition 2.1 of
R. Komendarczyk, *Homotopy stability and Vietoris–Rips reconstruction for spaces with centers*,
arXiv:2612.46767).

* `TopComb.SpacesWithCenters.CenterMap X lam D₀`: an assignment of centers;
  `TopComb.SpacesWithCenters.HasCenters X lam D₀`: such an assignment exists.
* `half_le_of_dist_lt`, `CenterMap.diam_insert_center`: the two statements of Remark 2.2
  of arXiv:2612.46767. The first shows that `½ ≤ λ` is a consequence of the first condition as
  soon as `X` has two distinct points at distance `< D₀`.
* `HasCenters.mono`: the parameters may be weakened, to a larger `λ` or a smaller `D₀`.
* `TopComb.SpacesWithCenters.HasRipsModelBelow X D₀`: a closed Vietoris–Rips complex of `X` at
  some scale `0 < t₀ < D₀` is homotopy equivalent to `X`, the second hypothesis of Theorem 6.1 of
  arXiv:2612.46767. Vietoris–Rips complexes are closed here: `ℛ_β(X)` (`ripsComplex X hβ`) has as
  simplices the finite nonempty subsets of diameter `≤ β`, and realizations carry the weak
  topology.
-/

@[expose] public section

noncomputable section

open Metric AbstractSimplicialComplex

namespace TopComb.SpacesWithCenters

universe u

variable {X : Type u} [MetricSpace X] {lam D₀ : ℝ}

/-! ### Closed Vietoris–Rips complexes -/

/-- The closed Vietoris–Rips complex `ℛ_β(X)`, for `0 < β`: its simplices are the finite nonempty
subsets of `X` of diameter at most `β`. -/
abbrev ripsComplex (X : Type*) [MetricSpace X] {β : ℝ} (hβ : 0 < β) : AbstractSimplicialComplex X :=
  vietorisRipsLeComplex X hβ.le

theorem mem_ripsComplex {β : ℝ} {hβ : 0 < β} {σ : Finset X} :
    σ ∈ ripsComplex X hβ ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ β := Iff.rfl

/-- A finite nonempty set is a simplex of `ℛ_β(X)` exactly when its diameter is at most `β`. -/
theorem mem_ripsComplex_iff_diam_le {β : ℝ} {hβ : 0 < β} {σ : Finset X} :
    σ ∈ ripsComplex X hβ ↔ σ.Nonempty ∧ diam (σ : Set X) ≤ β := by
  rw [mem_ripsComplex]
  refine and_congr_right fun _ =>
    ⟨fun h => diam_le_of_forall_dist_le hβ.le h, fun h x hx y hy => ?_⟩
  exact (dist_le_diam_of_mem σ.finite_toSet.isBounded hx hy).trans h

theorem ripsComplex_mono {β β' : ℝ} (hβ : 0 < β) (hβ' : 0 < β') (h : β ≤ β') :
    ripsComplex X hβ ≤ ripsComplex X hβ' :=
  fun _ hσ => ⟨hσ.1, fun x hx y hy => (hσ.2 x hx y hy).trans h⟩

variable (X) in
/-- Some closed Vietoris–Rips complex `ℛ_{t₀}(X)` with `0 < t₀ < D₀` is homotopy equivalent to `X`
(the second hypothesis on `X` in Theorem 6.1 of arXiv:2612.46767). -/
def HasRipsModelBelow (D₀ : ℝ) : Prop :=
  ∃ (t₀ : ℝ) (ht₀ : 0 < t₀), t₀ < D₀ ∧
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex X ht₀)) X)

/-! ### Centers -/

variable (X lam D₀) in
/-- An assignment of **`λ`-centers below `D₀`** (Definition 2.1 of arXiv:2612.46767): a point
`c(A)` for every finite nonempty `A ⊆ X`, with the two conditions of the definition for all `A` of
diameter `< D₀`. The values at sets of diameter `≥ D₀` are not used. -/
structure CenterMap where
  /-- The center `c(A)` of a finite nonempty set. -/
  center : (A : Finset X) → A.Nonempty → X
  half_le : 1 / 2 ≤ lam
  lt_one : lam < 1
  pos : 0 < D₀
  /-- Condition (1): `c(A)` is within `λ diam A` of every point of `A`. -/
  dist_center_le : ∀ (A : Finset X) (hA : A.Nonempty), diam (A : Set X) < D₀ →
    ∀ a ∈ A, dist (center A hA) a ≤ lam * diam (A : Set X)
  /-- Condition (2): centers of nested sets are within `λ diam A` of each other. -/
  dist_center_center_le : ∀ (A : Finset X) (hA : A.Nonempty), diam (A : Set X) < D₀ →
    ∀ (B : Finset X) (hB : B.Nonempty), B ⊆ A →
      dist (center A hA) (center B hB) ≤ lam * diam (A : Set X)

variable (X lam D₀) in
/-- `X` has **`λ`-centers below `D₀`** (Definition 2.1 of arXiv:2612.46767). -/
def HasCenters : Prop := Nonempty (CenterMap X lam D₀)

namespace CenterMap

variable (c : CenterMap X lam D₀)

include c in
theorem lam_pos : 0 < lam := by linarith [c.half_le]

include c in
theorem lam_nonneg : 0 ≤ lam := c.lam_pos.le

include c in
theorem one_sub_pos : 0 < 1 - lam := by linarith [c.lt_one]

/-- Condition (1) with a bound `d < D₀` on the pairwise distances. -/
theorem dist_center_le_of_forall {A : Finset X} (hA : A.Nonempty) {d : ℝ} (hd : d < D₀)
    (h : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ d) {a : X} (ha : a ∈ A) :
    dist (c.center A hA) a ≤ lam * d := by
  have hdiam : diam (A : Set X) ≤ d :=
    diam_le_of_forall_dist_le (dist_nonneg.trans (h a ha a ha)) h
  exact (c.dist_center_le A hA (hdiam.trans_lt hd) a ha).trans
    (mul_le_mul_of_nonneg_left hdiam c.lam_nonneg)

/-- Condition (2) with a bound `d < D₀` on the pairwise distances. -/
theorem dist_center_center_le_of_forall {A : Finset X} (hA : A.Nonempty) {d : ℝ} (hd : d < D₀)
    (h : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ d) {B : Finset X} (hB : B.Nonempty) (hBA : B ⊆ A) :
    dist (c.center A hA) (c.center B hB) ≤ lam * d := by
  obtain ⟨a, ha⟩ := hA
  have hdiam : diam (A : Set X) ≤ d :=
    diam_le_of_forall_dist_le (dist_nonneg.trans (h a ha a ha)) h
  exact (c.dist_center_center_le A ⟨a, ha⟩ (hdiam.trans_lt hd) B hB hBA).trans
    (mul_le_mul_of_nonneg_left hdiam c.lam_nonneg)

/-- The center of a one-point set is its point. -/
theorem center_singleton (x : X) : c.center {x} (Finset.singleton_nonempty x) = x := by
  have h := c.dist_center_le {x} (Finset.singleton_nonempty x) (by simpa using c.pos) x (by simp)
  simpa using h

/-- Remark 2.2 of arXiv:2612.46767, second statement: adding `c(A)` to `A` does not increase the
diameter. -/
theorem diam_insert_center [DecidableEq X] {A : Finset X} (hA : A.Nonempty)
    (h : diam (A : Set X) < D₀) :
    diam ((insert (c.center A hA) A : Finset X) : Set X) = diam (A : Set X) := by
  refine le_antisymm (diam_le_of_forall_dist_le diam_nonneg ?_)
    (diam_mono (by simp) (Finset.finite_toSet _).isBounded)
  have hle : lam * diam (A : Set X) ≤ diam (A : Set X) := by
    nlinarith [c.lt_one, diam_nonneg (s := (A : Set X))]
  intro x hx y hy
  rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
  · simpa using diam_nonneg
  · exact (c.dist_center_le A hA h y hy).trans hle
  · rw [dist_comm]
    exact (c.dist_center_le A hA h x hx).trans hle
  · exact dist_le_diam_of_mem A.finite_toSet.isBounded hx hy

end CenterMap

/-- Remark 2.2 of arXiv:2612.46767, first statement: if every finite nonempty `A ⊆ X` of diameter
`< D₀` has a point within `λ diam A` of all its points and `X` has two distinct points at distance
`< D₀`, then `λ ≥ ½`. -/
theorem half_le_of_dist_lt {mu : ℝ}
    (h : ∀ A : Finset X, A.Nonempty → diam (A : Set X) < D₀ →
      ∃ z, ∀ a ∈ A, dist z a ≤ mu * diam (A : Set X))
    {x y : X} (hxy : x ≠ y) (hD : dist x y < D₀) : 1 / 2 ≤ mu := by
  classical
  have hdiam : diam (({x, y} : Finset X) : Set X) = dist x y := by simp [diam_pair]
  obtain ⟨z, hz⟩ := h {x, y} ⟨x, by simp⟩ (by rwa [hdiam])
  have h1 := hz x (by simp)
  have h2 := hz y (by simp)
  rw [hdiam] at h1 h2
  have := dist_triangle_left x y z
  have hpos := dist_pos.2 hxy
  by_contra hlt
  push Not at hlt
  nlinarith

namespace HasCenters

/-- `λ`-centers below `D₀` are `λ'`-centers below `D₀'` for `λ ≤ λ' < 1` and `0 < D₀' ≤ D₀`. -/
theorem mono (h : HasCenters X lam D₀) {lam' D₀' : ℝ} (hl : lam ≤ lam') (hl' : lam' < 1)
    (hD : 0 < D₀') (hD' : D₀' ≤ D₀) : HasCenters X lam' D₀' := by
  obtain ⟨c⟩ := h
  exact ⟨{
    center := c.center
    half_le := c.half_le.trans hl
    lt_one := hl'
    pos := hD
    dist_center_le := fun A hA hd a ha => (c.dist_center_le A hA (hd.trans_le hD') a ha).trans
      (mul_le_mul_of_nonneg_right hl diam_nonneg)
    dist_center_center_le := fun A hA hd B hB hBA =>
      (c.dist_center_center_le A hA (hd.trans_le hD') B hB hBA).trans
        (mul_le_mul_of_nonneg_right hl diam_nonneg) }⟩

end HasCenters

end TopComb.SpacesWithCenters
