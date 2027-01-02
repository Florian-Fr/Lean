module

public import TopComb.CohenMacaulay.Purity
public import TopComb.CohenMacaulay.Shellable
public import TopComb.Evasive.Decomposable
public import TopComb.Leray.CollapsibilityNumber

@[expose] public section

/-!
# Vertex decomposable complexes that need not be pure

Vertex decomposability in the sense of Björner and Wachs, for complexes that need not be pure. The
complexes are sets of finite sets, which contain the empty set. The class
`TopComb.IsVertexDecomposable` of the library consists of pure complexes.

* `TopComb.Leray.IsVertexDecomposable S`: `S` is a simplex, or there is a vertex `v` whose link and
  deletion are vertex decomposable, such that no face of the link is a facet of the deletion (`v` is
  a *shedding vertex*).
* `TopComb.Leray.IsVertexDecomposable.of_isPure`: a pure complex that is vertex decomposable in this
  sense belongs to `TopComb.IsVertexDecomposable`.
* `TopComb.Leray.IsVertexDecomposable.isCohenMacaulay`: pure vertex decomposable complexes are
  Cohen–Macaulay over every commutative ring.

## References

* A. Björner, M. L. Wachs, *Shellable nonpure complexes and posets II*, Trans. Amer. Math. Soc. 349
  (1997), 3945–3975.
-/

open Finset PreAbstractSimplicialComplex

namespace TopComb.Leray

variable {α : Type*} [DecidableEq α] {S : Set (Finset α)}

/-- The vertex `v` is a **shedding vertex** of `S` if no face of the link of `v` is a facet of the
deletion of `v`. -/
def IsSheddingVertex (S : Set (Finset α)) (v : α) : Prop :=
  ∀ σ ∈ link S {v}, ¬ Maximal (· ∈ vertexDeletion S v) σ

/-- **Vertex decomposable complexes**, which need not be pure: the simplices, and the complexes with
a shedding vertex whose link and deletion are vertex decomposable. -/
inductive IsVertexDecomposable : Set (Finset α) → Prop
  /-- Simplices are vertex decomposable. -/
  | simplex (ρ : Finset α) : IsVertexDecomposable {σ | σ ⊆ ρ}
  /-- The recursive step. -/
  | step {S : Set (Finset α)} (v : α) (hv : {v} ∈ S) (hshed : IsSheddingVertex S v)
      (hlink : IsVertexDecomposable (link S {v}))
      (hdel : IsVertexDecomposable (vertexDeletion S v)) : IsVertexDecomposable S

/-- The recursion for vertex decomposable complexes. -/
theorem isVertexDecomposable_iff : IsVertexDecomposable S ↔ (∃ ρ : Finset α, S = {σ | σ ⊆ ρ}) ∨
    ∃ v, {v} ∈ S ∧ IsSheddingVertex S v ∧ IsVertexDecomposable (link S {v}) ∧
      IsVertexDecomposable (vertexDeletion S v) := by
  constructor
  · intro h
    cases h with
    | simplex ρ => exact .inl ⟨ρ, rfl⟩
    | step v hv hshed hlink hdel => exact .inr ⟨v, hv, hshed, hlink, hdel⟩
  · rintro (⟨ρ, rfl⟩ | ⟨v, hv, hshed, hlink, hdel⟩)
    · exact .simplex ρ
    · exact .step v hv hshed hlink hdel

omit [DecidableEq α] in
/-- A complex is **pure** if all its facets have the same number of elements. -/
def IsPure (S : Set (Finset α)) : Prop :=
  ∀ σ τ, Maximal (· ∈ S) σ → Maximal (· ∈ S) τ → #σ = #τ

omit [DecidableEq α] in
/-- A pure complex in the sense of `TopComb.Leray.IsPure` with a nonempty facet `σ` is pure of the
dimension of `σ`. -/
theorem IsPure.isPure (h : IsPure S) (hfin : S.Finite) {K : PreAbstractSimplicialComplex α}
    (hK : ∀ σ, σ ∈ K ↔ σ.Nonempty ∧ σ ∈ S) {σ : Finset α} (hσ : Maximal (· ∈ S) σ)
    (hne : σ.Nonempty) : K.IsPure (#σ - 1) := by
  refine isPure_iff.2 fun τ hτ => ?_
  obtain ⟨ρ, hτρ, hρ⟩ := hfin.exists_le_maximal ((hK τ).1 hτ).2
  refine ⟨ρ, (hK ρ).2 ⟨((hK τ).1 hτ).1.mono hτρ, hρ.prop⟩, hτρ, ?_⟩
  rw [h ρ σ hρ hσ, Nat.sub_add_cancel (card_pos.2 hne)]

/-- The deletion of a shedding vertex of a pure complex is pure. -/
theorem IsPure.vertexDeletion (hS : IsLowerSet S) (h : IsPure S) {v : α}
    (hv : IsSheddingVertex S v) : IsPure (Leray.vertexDeletion S v) := by
  have key : ∀ σ, Maximal (· ∈ Leray.vertexDeletion S v) σ → Maximal (· ∈ S) σ := by
    refine fun σ hσ => ⟨hσ.prop.1, fun ρ hρ hle => ?_⟩
    by_cases hvρ : v ∈ ρ
    · exact absurd hσ (hv σ ⟨disjoint_singleton_right.2 hσ.prop.2,
        hS (union_subset hle (singleton_subset_iff.2 hvρ)) hρ⟩)
    · exact hσ.le_of_ge ⟨hρ, hvρ⟩ hle
  exact fun σ τ hσ hτ => h σ τ (key σ hσ) (key τ hτ)

/-- The links of the vertices of a pure complex are pure. -/
theorem IsPure.link (h : IsPure S) {v : α} : IsPure (Leray.link S {v}) := by
  have key : ∀ σ, Maximal (· ∈ Leray.link S {v}) σ → Maximal (· ∈ S) (insert v σ) ∧ v ∉ σ := by
    refine fun σ hσ => ⟨⟨by simpa using hσ.prop.2, fun ρ hρ hle => ?_⟩,
      disjoint_singleton_right.1 hσ.prop.1⟩
    have hvρ : v ∈ ρ := hle (mem_insert_self v σ)
    have hvσ : v ∉ σ := disjoint_singleton_right.1 hσ.prop.1
    have h1 : ρ.erase v ∈ Leray.link S {v} := ⟨disjoint_singleton_right.2 (notMem_erase v ρ), by
      rwa [union_singleton, insert_erase hvρ]⟩
    have h2 := hσ.le_of_ge h1 (subset_erase.2 ⟨(subset_insert v σ).trans hle, hvσ⟩)
    exact (insert_erase hvρ).ge.trans (insert_subset_insert v h2)
  intro σ τ hσ hτ
  have h1 := h _ _ (key σ hσ).1 (key τ hτ).1
  rw [card_insert_of_notMem (key σ hσ).2, card_insert_of_notMem (key τ hτ).2] at h1
  omega

/-- **Pure vertex decomposable complexes.** If `S` is a finite pure complex that is vertex
decomposable, the complex `K` of its nonempty faces belongs to the class
`TopComb.IsVertexDecomposable` of pure vertex decomposable complexes. -/
theorem IsVertexDecomposable.of_isPure (h : IsVertexDecomposable S) (hS : IsLowerSet S)
    (hfin : S.Finite) (hp : IsPure S) {K : PreAbstractSimplicialComplex α}
    (hK : ∀ σ, σ ∈ K ↔ σ.Nonempty ∧ σ ∈ S) : TopComb.IsVertexDecomposable K := by
  induction h generalizing K with
  | simplex ρ =>
    obtain rfl : K = PreAbstractSimplicialComplex.simplex ρ :=
      SetLike.ext fun σ => (hK σ).trans mem_simplex.symm
    exact isVertexDecomposable_simplex ρ
  | @step S v hv hshed _ _ ih₁ ih₂ =>
    obtain ⟨σ, hvσ, hσ⟩ := hfin.exists_le_maximal hv
    have hsub : Leray.link S {v} ⊆ S := link_subset hS {v}
    refine .of_link_deletion ⟨_, hp.isPure hfin hK hσ ((singleton_nonempty v).mono hvσ)⟩
      ((hK _).2 ⟨singleton_nonempty v, hv⟩)
      (ih₁ (isLowerSet_link hS {v}) (hfin.subset hsub) hp.link fun τ => ?_)
      (ih₂ (isLowerSet_vertexDeletion hS) (hfin.subset fun _ h => h.1)
        (hp.vertexDeletion hS hshed) fun τ => ?_)
    · rw [PreAbstractSimplicialComplex.mem_link, hK, hK, Leray.mem_link]
      exact ⟨fun h => ⟨h.1.1, h.2.1, h.2.2.2⟩, fun h => ⟨⟨h.1, hS subset_union_left h.2.2⟩, h.2.1,
        h.1.mono subset_union_left, h.2.2⟩⟩
    · rw [PreAbstractSimplicialComplex.mem_deletion, hK, singleton_subset_iff, and_assoc]
      exact Iff.rfl

/-- Finite pure vertex decomposable complexes are Cohen–Macaulay over every commutative ring. -/
theorem IsVertexDecomposable.isCohenMacaulay (h : IsVertexDecomposable S) (hS : IsLowerSet S)
    (hfin : S.Finite) (hp : IsPure S) {K : PreAbstractSimplicialComplex α}
    (hK : ∀ σ, σ ∈ K ↔ σ.Nonempty ∧ σ ∈ S) (R : Type*) [CommRing R] : IsCohenMacaulay R K := by
  have h1 := h.of_isPure hS hfin hp hK
  obtain ⟨d, hd⟩ := h1.exists_isPure
  exact isCohenMacaulay_of_isShellable (h1.isShellable hd)

/-- If the complex `K` of the nonempty faces of a finite complex `S` is Cohen–Macaulay over a
nonzero ring, then `S` is pure. -/
theorem isPure_of_isCohenMacaulay {K : PreAbstractSimplicialComplex α}
    (hK : ∀ σ, σ ∈ K ↔ σ.Nonempty ∧ σ ∈ S) {R : Type*} [CommRing R] [Nontrivial R]
    (h : IsCohenMacaulay R K) : IsPure S := by
  have key : ∀ σ, Maximal (· ∈ S) σ → σ.Nonempty → Maximal (· ∈ K) σ := fun σ hσ hne =>
    ⟨(hK σ).2 ⟨hne, hσ.prop⟩, fun τ hτ hle => hσ.le_of_ge ((hK τ).1 hτ).2 hle⟩
  have h0 : ∀ σ τ, Maximal (· ∈ S) σ → Maximal (· ∈ S) τ → σ = ∅ → τ = ∅ := by
    rintro σ τ hσ hτ rfl
    exact subset_empty.1 (hσ.le_of_ge hτ.prop (empty_subset τ))
  intro σ τ hσ hτ
  rcases σ.eq_empty_or_nonempty with h1 | h1
  · rw [h1, h0 σ τ hσ hτ h1]
  rcases τ.eq_empty_or_nonempty with h2 | h2
  · rw [h2, h0 τ σ hτ hσ h2]
  · exact h.card_eq_of_maximal (key σ hσ h1) (key τ hτ h2)

end TopComb.Leray
