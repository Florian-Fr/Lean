module

public import TopComb.Trisp.StarIso

/-!
# Chapter 2, Section 3: Links, stars and deletions in trisps

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 2.3, p. 31.

For a trisp given by gluing data `S` and an `m`-simplex `σ`, the gluing data of the link of `σ` is
`link σ`, the star is `star σ`, and the deletion is `deletion σ`. An order-preserving injection from
a set with `m + 1` elements to a set with `n + 1` elements is an order embedding
`Fin (m + 1) ↪o Fin (n + 1)`, and `B_f` is `faceEmb f`.
-/

@[expose] public section

open CategoryTheory Opposite TopComb TopComb.GluingData

open scoped Simplicial

universe u

namespace CombinatorialAlgebraicTopology

variable {S : GluingData.{u}} {m : ℕ} (σ : S.Simplex m)

/-- **Deletion** in Section 2.3 (p. 31): the simplices of the deletion of `σ` are the simplices of
the trisp that do not have `σ` as a face, with the same gluing maps. -/
theorem section_2_3_deletion : ∃ ι : deletion σ ⟶ S, ∀ n : ℕ,
    Function.Injective (ι.app (op ⦋n⦌ₛ)) ∧
      ∀ τ : S.Simplex n, τ ∈ Set.range (ι.app (op ⦋n⦌ₛ)) ↔ ∀ f, faceEmb f τ ≠ σ :=
  ⟨deletionι σ, fun n => ⟨deletionι_app_injective σ n, fun τ =>
    Set.ext_iff.mp (range_deletionι_app σ n) τ⟩⟩

/-- **The link** in Section 2.3 (p. 31). For an `m`-simplex `σ` the `k`-simplices of the link are
the pairs `(f, τ)` of an order-preserving injection `f` and a `(k + m + 1)`-simplex `τ` with
`B_f τ = σ`. Let `φ` be an order-preserving injection to the numbers of the vertices of a
`k`-simplex `(f, τ)`; they are identified with the complement of the image of `f` by the
order-preserving injection `complFace f`. The face of `(f, τ)` along `φ` is `(g, B_h τ)`, where `h`
is the order-preserving injection whose image is the union of the images of `f` and `φ`, and `g` is
the injection with `h ∘ g = f`. -/
theorem section_2_3_link :
    ∃ e : ∀ k, (link σ).Simplex k ≃
        {p : (Fin (m + 1) ↪o Fin (k + m + 2)) × S.Simplex (k + m + 1) // faceEmb p.1 p.2 = σ},
      ∀ {l k : ℕ} (φ : Fin (l + 1) ↪o Fin (k + 1)) (c : (link σ).Simplex k),
        ∃ h : Fin (l + m + 2) ↪o Fin (k + m + 2),
          Set.range h = Set.range (e k c).1.1 ∪ Set.range (φ.trans (complFace (e k c).1.1)) ∧
          (e l (faceEmb φ c)).1.1.trans h = (e k c).1.1 ∧
          (e l (faceEmb φ c)).1.2 = faceEmb h (e k c).1.2 := by
  refine ⟨fun k => LinkSimplex.equivPairs k σ, fun {l k} φ c => ?_⟩
  obtain ⟨h, h1, h2, h3⟩ := LinkSimplex.exists_restrict φ c
  refine ⟨h, ?_, h2, h1⟩
  change _ = Set.range (LinkSimplex.pos c) ∪ Set.range (φ.trans (complFace (LinkSimplex.pos c)))
  rw [← h3, ← h2]
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j ∈ Set.range (LinkSimplex.restrict φ c).pos
    · obtain ⟨a, rfl⟩ := hj
      exact .inl ⟨a, rfl⟩
    · obtain ⟨a, rfl⟩ := (range_complFace (LinkSimplex.restrict φ c).pos).superset hj
      exact .inr ⟨a, rfl⟩
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> exact ⟨_, rfl⟩

/-- **The star** in Section 2.3 (p. 31): the star of `σ` is a cone over the link of `σ`. Its
simplices are the simplices of the link, the apex, and for every simplex of the link one simplex
spanned by the simplex and the apex. -/
theorem section_2_3_star : star σ = (link σ).cone (afterVertices σ) ∧
    ∃ (ι : link σ ⟶ star σ) (a : (star σ).Simplex 0)
      (j : ∀ n, (link σ).Simplex n → (star σ).Simplex (n + 1)),
      (∀ n, Function.Injective (ι.app (op ⦋n⦌ₛ))) ∧ a ∉ Set.range (ι.app (op ⦋0⦌ₛ)) ∧
      (∀ n, Function.Injective (j n)) ∧
      (∀ (n : ℕ) (τ : (link σ).Simplex n), ∃ i : Fin (n + 2), vertex (j n τ) i = a ∧
        faceEmb (Fin.succAboveOrderEmb i) (j n τ) = ι.app (op ⦋n⦌ₛ) τ) ∧
      (∀ s : (star σ).Simplex 0, s = a ∨ s ∈ Set.range (ι.app (op ⦋0⦌ₛ))) ∧
      ∀ (n : ℕ) (s : (star σ).Simplex (n + 1)),
        s ∈ Set.range (ι.app (op ⦋n + 1⦌ₛ)) ∨ s ∈ Set.range (j n) :=
  ⟨rfl, starBase σ, starApex σ, fun _ => coneInsert (isCut_afterVertices σ),
    coneBase_app_injective _, coneApex_notMem_range_coneBase,
    fun _ => coneInsert_injective (isCut_afterVertices σ),
    fun _ τ => ⟨_, coneInsert_faces (isCut_afterVertices σ) τ⟩, eq_coneApex_or_mem_range_coneBase,
    fun _ s => mem_range_coneBase_or_coneInsert (isCut_afterVertices σ) s⟩

/-- **The star** in Section 2.3 (p. 31): the star of a simplex is contractible. -/
theorem section_2_3_star_contractible : ContractibleSpace (star σ).Space :=
  contractibleSpace_star σ

end CombinatorialAlgebraicTopology
