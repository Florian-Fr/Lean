module

public import TopComb.TverbergCounts.Basic
public import TopComb.TverbergGraphs.ListColorings

/-!
# Tverberg graphs

A graph `H` on the vertices of the simplex `Δ_n` is a Tverberg graph for a family of maps
`Δ_n → ℝ^d` if every map of the family has a Tverberg partition into `r` faces that contain all
vertices of `Δ_n` such that the two vertices of every edge of `H` lie in different faces
(Definition 1.1 of arXiv:2611.41670).

* `TopComb.TverbergGraphs.IsTverbergGraph`: Tverberg graphs;
* `TopComb.TverbergGraphs.affineMaps`, `TopComb.TverbergGraphs.continuousMaps`: the two families of
  maps;
* `TopComb.TverbergGraphs.exists_tverbergFace_forall_mem`: if every vertex of `H` has fewer
  neighbors than there are labels, a Tverberg face in the coloring complex of `H` extends to a
  labeling of all vertices;
* `TopComb.TverbergGraphs.largestPrimePow`: the largest prime power `b(r)` that divides `r`.
-/

@[expose] public section

noncomputable section

open Finset TauCeti

namespace TopComb.TverbergGraphs

open TverbergCounts

variable {n d : ℕ}

/-! ### Definitions -/

/-- The faces `F_c`, `c ∈ Λ`, **respect** the graph `H`: no face contains an edge of `H`. -/
def Respects {Y Λ : Type*} (H : SimpleGraph Y) (F : Λ → Finset Y) : Prop :=
  ∀ v w, H.Adj v w → ∀ c, ¬(v ∈ F c ∧ w ∈ F c)

/-- The affine maps `Δ_n → ℝ^d`. -/
def affineMaps (n d : ℕ) : Set ((Fin (n + 1) → ℝ) → Fin d → ℝ) :=
  {f | ∃ a : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ), f = a}

/-- The continuous maps `Δ_n → ℝ^d`, as functions that are continuous on the simplex. -/
def continuousMaps (n d : ℕ) : Set ((Fin (n + 1) → ℝ) → Fin d → ℝ) :=
  {f | ContinuousOn f (Simplex n)}

/-- A graph `H` on the vertices of `Δ_n` is a **Tverberg graph** for the family `𝓕` of maps
`Δ_n → ℝ^d` and `r` parts if every map in `𝓕` has a Tverberg partition `(F_1, …, F_r)` whose faces
contain all vertices of `Δ_n` such that the two vertices of every edge of `H` lie in different faces
(Definition 1.1 of arXiv:2611.41670). -/
def IsTverbergGraph (r : ℕ) (𝓕 : Set ((Fin (n + 1) → ℝ) → Fin d → ℝ))
    (H : SimpleGraph (Fin (n + 1))) : Prop :=
  ∀ f ∈ 𝓕, ∃ F : Fin r → Finset (Fin (n + 1)),
    IsTverbergPartition f F ∧ (∀ v, ∃ i, v ∈ F i) ∧ Respects H F

/-! ### Extension of Tverberg faces -/

section Extension

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : SimpleGraph (Fin (n + 1))}

omit [DecidableEq Λ] in
/-- The faces of the coloring complex label every vertex at most once. -/
theorem coloringComplex_le_indexedJoin :
    coloringComplex Λ H ≤
      (indexedJoin fun _ : Fin (n + 1) => Λ).toPreAbstractSimplicialComplex :=
  fun _ hσ => mem_indexedJoin_iff.2 ⟨hσ.1, fun _ hv _ hw h => hσ.2.2.1 _ hv _ hw h⟩

/-- The faces `F_c` of a face of the coloring complex respect the graph. -/
theorem respects_labelFace {σ : Finset (Vertex n Λ)} (hσ : σ ∈ coloringComplex Λ H) :
    Respects H (labelFace σ) := fun _ _ h _ hvw =>
  hσ.2.2.2 _ (mem_labelFace.1 hvw.1) _ (mem_labelFace.1 hvw.2) h rfl

/-- **Greedy extension.** If every vertex of `H` has fewer neighbors than there are labels, every
face of the coloring complex is contained in a face that labels all vertices. -/
theorem exists_superset_forall_mem (hdeg : ∀ v, (H.neighborSet v).ncard < Fintype.card Λ)
    {σ : Finset (Vertex n Λ)} (hσ : σ ∈ coloringComplex Λ H) :
    ∃ τ ∈ coloringComplex Λ H, σ ⊆ τ ∧ ∀ v, ∃ c, (⟨v, c⟩ : Vertex n Λ) ∈ τ := by
  classical
  obtain ⟨τ, hστ, hτ⟩ := (Set.toFinite {τ | τ ∈ coloringComplex Λ H}).exists_le_maximal hσ
  refine ⟨τ, hτ.1, hστ, fun v => ?_⟩
  by_contra! hv
  obtain ⟨c, hc⟩ : ∃ c, ∀ w, H.Adj v w → (⟨w, c⟩ : Vertex n Λ) ∉ τ := by
    by_contra! hall
    choose w hw hwτ using hall
    have hinj : Function.Injective fun c => (⟨w c, hw c⟩ : H.neighborSet v) := by
      intro c c' h
      have h' : w c = w c' := congrArg Subtype.val h
      have := hτ.1.2.2.1 _ (hwτ c) _ (hwτ c') h'
      exact eq_of_heq (Sigma.mk.inj this).2
    have h1 := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h1
    exact absurd (hdeg v) (not_lt.2 h1)
  refine hv c (hτ.2 (y := insert ⟨v, c⟩ τ) ⟨insert_nonempty _ _, fun _ _ => mem_univ _,
    fun x hx y hy h => ?_, fun x hx y hy h => ?_⟩ (subset_insert _ _) (mem_insert_self _ _))
  · rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hy with rfl | hy
    · rfl
    · obtain ⟨y, b⟩ := y
      obtain rfl : v = y := h
      exact absurd hy (hv b)
    · obtain ⟨x, b⟩ := x
      obtain rfl : x = v := h
      exact absurd ‹_› (hv b)
    · exact hτ.1.2.2.1 x hx y hy h
  · rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hy with rfl | hy
    · exact absurd rfl h.ne
    · obtain ⟨y, b⟩ := y
      intro hbc
      obtain rfl : c = b := hbc
      exact hc y h ‹_›
    · obtain ⟨x, b⟩ := x
      intro hbc
      obtain rfl : b = c := hbc
      exact hc x h.symm ‹_›
    · exact hτ.1.2.2.2 x hx y hy h

/-- A Tverberg face in the coloring complex of `H` extends to a Tverberg partition that contains all
vertices and respects `H` if every vertex has fewer neighbors than there are labels. -/
theorem exists_tverbergFace_forall_mem (hdeg : ∀ v, (H.neighborSet v).ncard < Fintype.card Λ)
    {f : (Fin (n + 1) → ℝ) → Fin d → ℝ} (h : ∃ σ ∈ coloringComplex Λ H, IsTverbergFace f σ) :
    ∃ F : Λ → Finset (Fin (n + 1)), IsTverbergPartition f F ∧ (∀ v, ∃ c, v ∈ F c) ∧
      Respects H F := by
  obtain ⟨σ, hσ, hT⟩ := h
  obtain ⟨τ, hτ, hστ, hcov⟩ := exists_superset_forall_mem hdeg hσ
  exact ⟨labelFace τ, (hT.mono hστ).isTverbergPartition (coloringComplex_le_indexedJoin hτ),
    fun v => (hcov v).imp fun _ hc => mem_labelFace.2 hc, respects_labelFace hτ⟩

end Extension

end TopComb.TverbergGraphs
