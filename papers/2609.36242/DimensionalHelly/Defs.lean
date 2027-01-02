module

public import TopComb.Leray.LinkLerayMatroid
public import Mathlib.Combinatorics.Matroid.Closure

/-!
# Complements of spans and faces of a complex

The notation of W. Rao, *Dimensional colorful Helly theorems and topological variants*,
arXiv:2609.36242, for matroids. A matroid `M` on the vertex set `V` of a complex is a
`M : Matroid α` with ground set `univ`, where `α` is the finite type of vertices. Its elements may
be loops.

* `outside M A`: the set `V ∖ Span_M(A)`.
* `exists_isBase_of_eRk_compl`: for a set `τ` with `r(V ∖ τ) = n` there are a basis `B` and a subset
  `J` of `B` with `n` elements that spans `V ∖ τ`. Then `V ∖ Span_M(A) ⊆ τ` for every set `A ⊇ J`.
-/

@[expose] public section

noncomputable section

open Finset

namespace DimensionalHelly

variable {α : Type*} [Fintype α]

/-- The complement `V ∖ Span_M(A)` of the span of `A` in the matroid `M` on `V`. -/
def outside (M : Matroid α) (A : Finset α) : Finset α :=
  open Classical in univ.filter fun v => v ∉ M.closure A

@[simp] theorem mem_outside {M : Matroid α} {A : Finset α} {v : α} :
    v ∈ outside M A ↔ v ∉ M.closure A := by
  simp [outside]

theorem outside_anti (M : Matroid α) {A A' : Finset α} (h : A ⊆ A') :
    outside M A' ⊆ outside M A := fun _ hv =>
  mem_outside.2 fun h' => mem_outside.1 hv (M.closure_subset_closure (coe_subset.2 h) h')

/-- Every set `V ∖ τ` of rank `n` is spanned by `n` elements of a basis of the matroid. -/
theorem exists_isBase_of_eRk_compl {M : Matroid α} (hE : M.E = Set.univ) {τ : Finset α} {n : ℕ}
    (h : M.eRk (τ : Set α)ᶜ = n) :
    ∃ J B : Finset α, J ⊆ B ∧ M.IsBase B ∧ #J = n ∧ Disjoint J τ ∧ outside M J ⊆ τ := by
  classical
  obtain ⟨J, hJ⟩ := M.exists_isBasis (τ : Set α)ᶜ (by rw [hE]; exact Set.subset_univ _)
  obtain ⟨B, hB, hJB⟩ := hJ.indep.exists_isBase_superset
  have hJ' : ((Set.toFinite J).toFinset : Set α) = J := Set.Finite.coe_toFinset _
  have hB' : ((Set.toFinite B).toFinset : Set α) = B := Set.Finite.coe_toFinset _
  refine ⟨(Set.toFinite J).toFinset, (Set.toFinite B).toFinset, ?_, ?_, ?_, ?_, fun v hv => ?_⟩
  · rw [← coe_subset, hJ', hB']; exact hJB
  · rwa [hB']
  · rw [← hJ.encard_eq_eRk, ← hJ', Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  · rw [disjoint_left]
    intro v hv hvτ
    exact hJ.subset (by simpa using hv) (mem_coe.2 hvτ)
  · by_contra hvτ
    refine mem_outside.1 hv ?_
    rw [hJ', hJ.closure_eq_closure]
    exact M.subset_closure (τ : Set α)ᶜ (by rw [hE]; exact Set.subset_univ _) (by simpa using hvτ)

end DimensionalHelly
