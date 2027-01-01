module

public import TopComb.Nerve.MappingCylinder
public import TopComb.Prescribable.Defs
public import TopComb.Prime.DomainJoin

/-!
# Tverberg faces of the deleted join

Let `Δ_n` be the simplex with the vertices `p_0, …, p_n` and `Λ` a finite set of labels. The
vertices of the deleted join of the copies of `Δ_n` indexed by `Λ` are the pairs `⟨j, c⟩` of a
vertex `p_j` and a label `c`, and a set `σ` of vertices is a face if it contains at most one vertex
`⟨j, c⟩` for every `j`. So the deleted join is the join of the `n + 1` copies `Q_j = {j} × Λ` of `Λ`
(`TauCeti.indexedJoin`), and a face is a partial assignment of labels to the vertices of `Δ_n`.
These are the conventions of Section 2.1 of arXiv:2610.32086.

* `TopComb.TverbergCounts.IsTverbergPartition`: ordered Tverberg partitions `(F_c)_{c ∈ Λ}`;
* `TopComb.TverbergCounts.labelFace`: the face `F_c` of `Δ_n` that belongs to the label `c`;
* `TopComb.TverbergCounts.IsTverbergFace`: Tverberg faces of the deleted join;
* `TopComb.TverbergCounts.IsBox`: `G`-boxes.
-/

@[expose] public section

noncomputable section

open Finset Function TopologicalSpace

namespace TopComb.TverbergCounts

variable {Λ : Type} {n d : ℕ}

/-- The vertices `⟨j, c⟩` of the deleted join of the copies of `Δ_n` indexed by `Λ`. -/
abbrev Vertex (n : ℕ) (Λ : Type) : Type := Σ _ : Fin (n + 1), Λ

/-- The faces `F_c` of `Δ_n`, `c ∈ Λ`, form an ordered **Tverberg partition** of `f : Δ_n → ℝ^d`:
they are pairwise disjoint and their images have a common point. The faces are given by their sets
of vertices. -/
def IsTverbergPartition (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) (F : Λ → Finset (Fin (n + 1))) : Prop :=
  Pairwise (Disjoint on F) ∧ (⋂ c, f '' face (F c)).Nonempty

theorem IsTverbergPartition.nonempty {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    {F : Λ → Finset (Fin (n + 1))} (h : IsTverbergPartition f F) (c : Λ) : (F c).Nonempty := by
  obtain ⟨y, hy⟩ := h.2
  obtain ⟨x, hx, -⟩ := Set.mem_iInter.1 hy c
  exact (supp_nonempty_of_mem_Simplex hx.1).mono hx.2

theorem face_mono {A B : Finset (Fin (n + 1))} (h : A ⊆ B) : face A ⊆ face B :=
  fun _ hx => ⟨hx.1, hx.2.trans h⟩

section

variable [DecidableEq Λ]

/-- The face `F_c` of `Δ_n` for the label `c`, where `σ = *_c F_c` is a set of vertices of the
deleted join. -/
def labelFace (σ : Finset (Vertex n Λ)) (c : Λ) : Finset (Fin (n + 1)) := {j | ⟨j, c⟩ ∈ σ}

@[simp] theorem mem_labelFace {σ : Finset (Vertex n Λ)} {c : Λ} {j : Fin (n + 1)} :
    j ∈ labelFace σ c ↔ ⟨j, c⟩ ∈ σ := by simp [labelFace]

/-- A face `σ = *_c F_c` of the deleted join is a **Tverberg face** of `f` if the images of the
faces `F_c` have a common point. -/
def IsTverbergFace (f : (Fin (n + 1) → ℝ) → Fin d → ℝ) (σ : Finset (Vertex n Λ)) : Prop :=
  (⋂ c, f '' face (labelFace σ c)).Nonempty

theorem IsTverbergFace.mono {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} {σ τ : Finset (Vertex n Λ)}
    (h : IsTverbergFace f σ) (hτ : σ ⊆ τ) : IsTverbergFace f τ :=
  Set.Nonempty.mono (Set.iInter_mono fun _ => Set.image_mono (face_mono fun _ hj =>
    mem_labelFace.2 (hτ (mem_labelFace.1 hj)))) h

/-- A Tverberg face is a face of the deleted join whose faces `F_c` form a Tverberg partition. -/
theorem IsTverbergFace.isTverbergPartition {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    {σ : Finset (Vertex n Λ)} (h : IsTverbergFace f σ)
    (hσ : σ ∈ TauCeti.indexedJoin fun _ : Fin (n + 1) => Λ) :
    IsTverbergPartition f (labelFace σ) := by
  refine ⟨fun c c' hc => disjoint_left.2 fun j hj hj' => hc ?_, h⟩
  have := (TauCeti.mem_indexedJoin_iff.1 hσ).2 (mem_coe.2 (mem_labelFace.1 hj))
    (mem_coe.2 (mem_labelFace.1 hj')) rfl
  exact eq_of_heq (Sigma.mk.inj this).2

end

/-- The set `*_c F_c` of vertices of the deleted join for a family of faces `F_c` of `Δ_n`. -/
def joinFace [Fintype Λ] (F : Λ → Finset (Fin (n + 1))) : Finset (Vertex n Λ) :=
  {v | v.1 ∈ F v.2}

@[simp] theorem mem_joinFace [Fintype Λ] {F : Λ → Finset (Fin (n + 1))} {v : Vertex n Λ} :
    v ∈ joinFace F ↔ v.1 ∈ F v.2 := by simp [joinFace]

@[simp] theorem joinFace_labelFace [Fintype Λ] [DecidableEq Λ] (σ : Finset (Vertex n Λ)) :
    joinFace (labelFace σ) = σ := by
  ext v
  simp

/-- A set `U` of vertices of the deleted join is a **`G`-box** if `U ∩ Q_j` is a nonempty union of
`G`-orbits for every `j`. -/
def IsBox (G : Type*) [Group G] [MulAction G Λ] (U : Set (Vertex n Λ)) : Prop :=
  ∀ j, (∃ c, ⟨j, c⟩ ∈ U) ∧ ∀ (g : G) (c : Λ), ⟨j, c⟩ ∈ U → ⟨j, g • c⟩ ∈ U

end TopComb.TverbergCounts
