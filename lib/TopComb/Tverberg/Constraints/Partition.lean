module

public import TopComb.Prescribable.Defs

@[expose] public section

/-! # Tverberg partitions and their coincidence points -/

noncomputable section

open Finset

namespace TopComb

variable {r N d : ℕ}

/-- A Tverberg partition consists of nonempty, pairwise disjoint faces whose
images have a common point. The faces need not exhaust the vertex set. -/
def IsTvPartition (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (σ : Fin r → Finset (Fin (N + 1))) : Prop :=
  (∀ i, (σ i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ

/-- Choose coincidence points in each face of a Tverberg partition. -/
theorem ImagesMeet.exists_points {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Fin r → Finset (Fin (N + 1))} (h : ImagesMeet f σ) :
    ∃ x : Fin r → Fin (N + 1) → ℝ,
      (∀ i, x i ∈ face (σ i)) ∧ ∀ i j, f (x i) = f (x j) := by
  obtain ⟨y, hy⟩ := h
  simp only [Set.mem_image] at hy
  choose x hx hxy using hy
  exact ⟨x, hx, fun i j => (hxy i).trans (hxy j).symm⟩

/-- Coincidence points in a nonempty family of faces give a common image. -/
theorem ImagesMeet.of_points (hr : 0 < r)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Fin r → Finset (Fin (N + 1))}
    {x : Fin r → Fin (N + 1) → ℝ}
    (hx : ∀ i, x i ∈ face (σ i)) (heq : ∀ i j, f (x i) = f (x j)) :
    ImagesMeet f σ :=
  ⟨f (x ⟨0, hr⟩), fun i => ⟨x i, hx i, heq i ⟨0, hr⟩⟩⟩

/-- Shrinking coincidence faces to the supports of their coincidence points
preserves the Tverberg partition. -/
theorem IsTvPartition.supports (hr : 0 < r)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Fin r → Finset (Fin (N + 1))}
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    {x : Fin r → Fin (N + 1) → ℝ}
    (hx : ∀ i, x i ∈ face (σ i)) (heq : ∀ i j, f (x i) = f (x j)) :
    IsTvPartition f (fun i => supp (x i)) := by
  refine ⟨fun i => supp_nonempty_of_mem_Simplex (hx i).1,
    fun i j hij => (hdisj i j hij).mono (hx i).2 (hx j).2, ?_⟩
  exact ImagesMeet.of_points hr (fun i => mem_face_supp (hx i).1) heq

end TopComb
