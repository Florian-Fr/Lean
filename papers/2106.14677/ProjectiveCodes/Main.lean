module

public import TopComb.OddMaps.Balanced
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

/-!
# Projective codes and zeros of odd maps

Theorem 1 and the projective-code form of Corollary 4.4 of Adams–Bush–Frick,
arXiv:2106.14677. The balancing theorem proves a stronger statement for arbitrary
odd functions; continuity is not needed in these results.
-/

noncomputable section
open scoped BigOperators
open TopComb TopComb.Rips TopComb.OddMaps

namespace ProjectiveCodes

/-- One probability vector annihilates every function in a finite-dimensional
family of odd functions. -/
theorem exists_balanced_evaluations {d n : ℕ} (hn : 1 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (hdim : Module.finrank ℝ V ≤ n) (e : V →ₗ[ℝ] (S d → ℝ))
    (hodd : ∀ v x, e v (-x) = -e v x) :
    ∃ (A : Finset (S d)) (w : S d → ℝ), A.Nonempty ∧ A.card ≤ n + 1 ∧
      (∀ a ∈ A, 0 < w a) ∧ (∑ a ∈ A, w a = 1) ∧
      (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ Real.pi - projCode d (n+1)) ∧
      ∀ v, ∑ a ∈ A, w a * e v a = 0 := by
  let ev (x : S d) : Module.Dual ℝ V :=
    { toFun := fun v => e v x
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have he : ∀ x, ev (-x) = -ev x := by
    intro x
    ext v
    exact hodd v x
  obtain ⟨A, w, hA, hcard, hw, hs, hdiam, hz⟩ :=
    exists_balanced hn (by simpa using hdim) ev he
  refine ⟨A, w, hA, hcard, hw, hs, hdiam, fun v => ?_⟩
  have h := congrArg (fun l : Module.Dual ℝ V => l v) hz
  simpa [ev] using h

/-- Theorem 1 of arXiv:2106.14677 for arbitrary odd functions: dimension at most `n`, at most
`n+1` points, and one strictly positive probability vector for the whole space. -/
theorem theorem_1' {d n : ℕ} (hn : 1 ≤ n) (V : Submodule ℝ (S d → ℝ))
    [Module.Finite ℝ V] (hdim : Module.finrank ℝ V ≤ n)
    (hodd : ∀ f ∈ V, ∀ x, f (-x) = -f x) :
    ∃ (A : Finset (S d)) (w : S d → ℝ), A.Nonempty ∧ A.card ≤ n + 1 ∧
      (∀ a ∈ A, 0 < w a) ∧ (∑ a ∈ A, w a = 1) ∧
      (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ Real.pi - projCode d (n+1)) ∧
      ∀ f ∈ V, ∑ a ∈ A, w a * f a = 0 := by
  obtain ⟨A, w, hA, hc, hw, hs, hd, hz⟩ :=
    exists_balanced_evaluations hn hdim V.subtype (fun f => hodd f f.property)
  exact ⟨A, w, hA, hc, hw, hs, hd, fun f hf => hz ⟨f, hf⟩⟩

/-- Theorem 1 of arXiv:2106.14677. -/
theorem theorem_1 {d n : ℕ} (hn : 1 ≤ n) (V : Submodule ℝ C(S d, ℝ))
    (hodd : ∀ f ∈ V, ∀ x, f (-x) = -f x) (hdim : Module.finrank ℝ V = n) :
    ∃ A : Set (S d), (∀ a ∈ A, ∀ b ∈ A, θ a b ≤ Real.pi - projCode d (n+1)) ∧
      ∀ f ∈ V, ¬ ∀ a ∈ A, 0 < f a := by
  let : Module.Finite ℝ V := Module.finite_of_finrank_pos (by omega)
  let e : V →ₗ[ℝ] (S d → ℝ) := (ContinuousMap.coeFnLinearMap ℝ).comp V.subtype
  obtain ⟨A, w, hA, _, hw, _, hd, hz⟩ :=
    exists_balanced_evaluations hn hdim.le e (fun f => hodd f f.property)
  refine ⟨A, hd, fun f hf hp => ?_⟩
  have hpos : 0 < ∑ a ∈ A, w a * f a :=
    Finset.sum_pos (fun a ha => mul_pos (hw a ha) (hp a ha)) hA
  have hzero := hz ⟨f, hf⟩
  change ∑ a ∈ A, w a * f a = 0 at hzero
  linarith

/-- Corollary 4.4 of arXiv:2106.14677 at the projective-code bound, for any map. The same
coefficients give the common point of the two convex hulls. -/
theorem corollary_4_4 {d n : ℕ} (hn : 1 ≤ n) (f : S d → Fin n → ℝ) {δ : ℝ}
    (hδ : Real.pi - projCode d (n+1) ≤ δ) :
    ∃ (X : Finset (S d)) (w : S d → ℝ), X.Nonempty ∧ X.card ≤ n + 1 ∧
      (∀ a ∈ X, 0 < w a) ∧ (∑ a ∈ X, w a = 1) ∧
      (∀ a ∈ X, ∀ b ∈ X, θ a b ≤ δ) ∧
      ∑ a ∈ X, w a • f a = ∑ a ∈ X, w a • f (-a) := by
  let F : S d → Fin n → ℝ := fun x => f x - f (-x)
  have hF : ∀ x, F (-x) = -F x := by intro x; simp [F]
  obtain ⟨X, w, hX, hc, hw, hs, hd, hz⟩ :=
    exists_balanced hn (by simp) F hF
  refine ⟨X, w, hX, hc, hw, hs, fun a ha b hb => (hd a ha b hb).trans hδ, ?_⟩
  simpa [F, smul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hz

/-- A probability average belongs to the convex hull of its values. -/
theorem weighted_sum_mem_hull {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : Finset X) (w : X → ℝ) (f : X → V)
    (hw : ∀ a ∈ A, 0 ≤ w a) (hs : ∑ a ∈ A, w a = 1) :
    (∑ a ∈ A, w a • f a) ∈ convexHull ℝ (f '' (A : Set X)) := by
  have h : A.centerMass w f ∈ convexHull ℝ (f '' (A : Set X)) :=
    A.centerMass_mem_convexHull hw (by rw [hs]; norm_num)
    (fun a ha => (show f a ∈ f '' (A : Set X) from ⟨a, ha, rfl⟩))
  simpa [Finset.centerMass, hs] using h

/-- Corollary 4.4 of arXiv:2106.14677 at the projective-code bound, convex-hull form. -/
theorem corollary_4_4_hulls {d n : ℕ} (hn : 1 ≤ n) (f : S d → Fin n → ℝ) {δ : ℝ}
    (hδ : Real.pi - projCode d (n+1) ≤ δ) :
    ∃ X : Finset (S d), X.card ≤ n+1 ∧
      (∀ a ∈ X, ∀ b ∈ X, θ a b ≤ δ) ∧
      (convexHull ℝ (f '' (X : Set (S d))) ∩
        convexHull ℝ ((fun x => f (-x)) '' (X : Set (S d)))).Nonempty := by
  obtain ⟨X, w, _, hc, hw, hs, hd, he⟩ := corollary_4_4 hn f hδ
  refine ⟨X, hc, hd, ∑ a ∈ X, w a • f a, weighted_sum_mem_hull X w f
    (fun a ha => (hw a ha).le) hs, ?_⟩
  rw [he]
  exact weighted_sum_mem_hull X w (fun x => f (-x)) (fun a ha => (hw a ha).le) hs

end ProjectiveCodes
