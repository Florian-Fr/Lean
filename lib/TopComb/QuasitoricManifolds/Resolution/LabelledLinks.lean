module

public import TopComb.QuasitoricManifolds.Resolution.LabelledFamilies
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Links of labelled incidence families

Let `H` be a face of a simple polytope, and let `C` be the set of the facets that contain `H`. The
vertices of `H` correspond to the cells `I ⊇ C`, and the facets of `H` are given by the elements of
`I ∖ C`. So `H` is described by the family of the sets `I ∖ C`, the **link** of `C`. For a linear
map `g` on the space of labels there is the labelling `g ∘ label` of the link; the quotient
labelling uses the quotient by the span of the labels of `C` and one further vector.

A truncation of a proper face of `H` is a truncation of a face of the polytope in `H`. It is
admissible if it is admissible for the link.

## Main definitions

* `TopComb.QuasitoricManifolds.LabelledFamily.link`: the link with the induced labels.
* `TopComb.QuasitoricManifolds.LabelledFamily.Step`: an admissible truncation at a set that contains
  an element of a given collection of sets, with a label from a given set.

## Main results

* `TopComb.QuasitoricManifolds.LabelledFamily.link_truncate`: truncation and link.
* `TopComb.QuasitoricManifolds.LabelledFamily.exists_step_of_step_link`: admissible truncations of
  the link are induced by admissible truncations.

## References

* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219, Lemma 4; `link_truncate`,
  `isAdmissible_union` and `isAdmissible_of_link` are its parts (i), (ii) and (iii).
-/

@[expose] public section

open Finset Function

namespace TopComb.QuasitoricManifolds.LabelledFamily

variable {k U U' : Type*} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U']
  {s : LabelledFamily U} {S C : Finset ℕ} {w d : ℕ} {μ : U}

/-- **The link** of `C`: the sets `I ∖ C` for the cells `I ⊇ C`, with the labels `g (label i)`. -/
def link (s : LabelledFamily U) (C : Finset ℕ) (g : U →ₗ[k] U') : LabelledFamily U' where
  ground := s.ground
  cells := {I ∈ s.cells | C ⊆ I}.image fun I => I \ C
  label := g ∘ s.label

theorem mem_cells_link {g : U →ₗ[k] U'} {J : Finset ℕ} :
    J ∈ (s.link C g).cells ↔ ∃ I ∈ s.cells, C ⊆ I ∧ I \ C = J := by
  simp [link, and_assoc]

theorem IsUniform.link (h : s.IsUniform d) (g : U →ₗ[k] U') :
    (s.link C g).IsUniform (d - C.card) := by
  intro J hJ
  obtain ⟨I, hI, hC, rfl⟩ := mem_cells_link.1 hJ
  exact ⟨sdiff_subset.trans (h I hI).1, by rw [card_sdiff_of_subset hC, (h I hI).2]⟩

/-- **Truncations of proper faces of a face**: the truncation at `S ∪ C`, where `S` is nonempty and
disjoint from `C`, induces the truncation at `S` of the link of `C`. -/
theorem link_truncate (hw : w ∉ s.ground) (hC : C ⊆ s.ground)
    (hSC : Disjoint S C) (g : U →ₗ[k] U') :
    (s.truncate (S ∪ C) w μ).link C g = (s.link C g).truncate S w (g μ) := by
  have hwC : w ∉ C := fun h => hw (hC h)
  have h1 {I : Finset ℕ} (hCI : C ⊆ I) : S ∪ C ⊆ I ↔ S ⊆ I \ C := by
    rw [union_subset_iff, subset_sdiff]
    exact ⟨fun h => ⟨h.1, hSC⟩, fun h => ⟨h.1, hCI⟩⟩
  have h2 : ((s.truncate (S ∪ C) w μ).link C g).cells =
      ((s.link C g).truncate S w (g μ)).cells := by
    ext J
    rw [mem_cells_link, mem_cells_truncate]
    constructor
    · rintro ⟨I', hI', hCI, rfl⟩
      rcases mem_cells_truncate.1 hI' with ⟨hI, hS⟩ | ⟨I, hI, hS, i, hi, rfl⟩
      · exact .inl ⟨mem_cells_link.2 ⟨I', hI, hCI, rfl⟩, fun h => hS ((h1 hCI).2 h)⟩
      · have hiC : i ∉ C := fun h' => by
          rcases mem_insert.1 (hCI h') with rfl | h''
          · exact hwC h'
          · exact notMem_erase i I h''
        have hCI' : C ⊆ I := subset_union_right.trans hS
        refine .inr ⟨I \ C, mem_cells_link.2 ⟨I, hI, hCI', rfl⟩, (h1 hCI').1 hS, i,
          (mem_union.1 hi).resolve_right hiC, ?_⟩
        rw [insert_sdiff_of_notMem _ hwC, erase_sdiff_comm]
    · rintro (⟨hJ, hS⟩ | ⟨J', hJ', hS, i, hi, rfl⟩)
      · obtain ⟨I, hI, hCI, rfl⟩ := mem_cells_link.1 hJ
        exact ⟨I, mem_cells_truncate.2 (.inl ⟨hI, fun h => hS ((h1 hCI).1 h)⟩), hCI, rfl⟩
      · obtain ⟨I, hI, hCI, rfl⟩ := mem_cells_link.1 hJ'
        have hiC : i ∉ C := disjoint_left.1 hSC hi
        refine ⟨insert w (I.erase i), mem_cells_truncate.2 (.inr ⟨I, hI, (h1 hCI).2 hS, i,
          mem_union_left _ hi, rfl⟩), fun j hj => mem_insert_of_mem (mem_erase.2
            ⟨by rintro rfl; exact hiC hj, hCI hj⟩), ?_⟩
        rw [insert_sdiff_of_notMem _ hwC, erase_sdiff_comm]
  have h3 : ((s.truncate (S ∪ C) w μ).link C g).label =
      ((s.link C g).truncate S w (g μ)).label := comp_update ..
  change (⟨_, _, _⟩ : LabelledFamily U') = ⟨_, _, _⟩
  exact congrArg₂ (fun a b => (⟨insert w s.ground, a, b⟩ : LabelledFamily U')) h2 h3

variable (k) in
/-- **An admissible truncation** of the face given by a set `S` that contains an element of `𝒞`,
with a label from `X`. -/
def Step (𝒞 : Set (Finset ℕ)) (X : Set U) (s t : LabelledFamily U) : Prop :=
  ∃ (S : Finset ℕ) (w : ℕ) (μ : U), S.Nonempty ∧ (∃ I ∈ s.cells, S ⊆ I) ∧ (∃ C ∈ 𝒞, C ⊆ S) ∧
    w ∉ s.ground ∧ μ ∈ X ∧ IsAdmissible k s S μ ∧ t = s.truncate S w μ

theorem Step.mono {𝒞 𝒞' : Set (Finset ℕ)} (h : 𝒞 ⊆ 𝒞') {X : Set U} {s t : LabelledFamily U}
    (hs : Step k 𝒞 X s t) : Step k 𝒞' X s t := by
  obtain ⟨S, w, μ, h1, h2, ⟨C, hC, hCS⟩, h3⟩ := hs
  exact ⟨S, w, μ, h1, h2, ⟨C, h hC, hCS⟩, h3⟩

/-- **Lifts of admissible truncations.** Let `g` be a linear map that vanishes on the labels of `C`.
If the truncation of the link of `C` at `S` with the label `g μ` is admissible, then the truncation
at `S ∪ C` with the label `μ` is admissible. -/
theorem isAdmissible_union {g : U →ₗ[k] U'} (hg : ∀ i ∈ C, g (s.label i) = 0)
    (h : IsAdmissible k (s.link C g) S (g μ)) (hSC : Disjoint S C) :
    IsAdmissible k s (S ∪ C) μ := by
  intro I hI hS hμ
  have hCI := subset_union_right.trans hS
  refine h (I \ C) (mem_cells_link.2 ⟨I, hI, hCI, rfl⟩)
    (subset_sdiff.2 ⟨subset_union_left.trans hS, hSC⟩) ?_
  have h1 := Submodule.mem_map_of_mem (f := g) hμ
  rw [Submodule.map_span, ← Set.image_comp] at h1
  refine (Submodule.span_le.2 ?_) h1
  rintro _ ⟨i, hi, rfl⟩
  by_cases hiC : i ∈ C
  · change g (s.label i) ∈ _
    rw [hg i hiC]
    exact zero_mem _
  · exact Submodule.subset_span ⟨i, mem_coe.2 (mem_sdiff.2 ⟨hi, hiC⟩), rfl⟩

/-- An admissible truncation of the link of `C` is induced by an admissible truncation at a set that
contains `C`. The label can be chosen in `X` if the label in the link is in the image of `X`. -/
theorem exists_step_of_step_link (hC : C ⊆ s.ground) {g : U →ₗ[k] U'}
    (hg : ∀ i ∈ C, g (s.label i) = 0) {𝒞 : Set (Finset ℕ)} {X : Set U} {t : LabelledFamily U'}
    (ht : Step k 𝒞 (g '' X) (s.link C g) t) :
    ∃ s', Step k {C} X s s' ∧ s'.link C g = t := by
  obtain ⟨S, w, _, hne, ⟨J, hJ, hSJ⟩, -, hw, ⟨μ, hμ, rfl⟩, ha, rfl⟩ := ht
  obtain ⟨I, hI, hCI, rfl⟩ := mem_cells_link.1 hJ
  have hSC : Disjoint S C := (subset_sdiff.1 hSJ).2
  exact ⟨_, ⟨S ∪ C, w, μ, hne.mono subset_union_left,
    ⟨I, hI, union_subset (subset_sdiff.1 hSJ).1 hCI⟩, ⟨C, rfl, subset_union_right⟩, hw, hμ,
    isAdmissible_union hg ha hSC, rfl⟩, link_truncate (s := s) hw hC hSC g⟩

/-- **The truncation of the whole face.** Let the labels of `C` be dependent and let `g` vanish on
these labels and on `u`, such that the kernel of `g` is spanned by them. If the cells of the link of
`C` have labels that span `U'`, then the truncation at `C` with the label `u` is admissible. -/
theorem isAdmissible_of_link (h : s.IsUniform (Module.finrank k U))
    {g : U →ₗ[k] U'} {u : U}
    (hker : LinearMap.ker g = Submodule.span k (insert u (s.label '' (C : Set ℕ))))
    (hsurj : ∀ J ∈ (s.link C g).cells, Submodule.span k ((s.link C g).label '' (J : Set ℕ)) = ⊤)
    (hdep : ¬ LinearIndepOn k s.label (C : Set ℕ)) : IsAdmissible k s C u := by
  intro I hI hCI hu
  have h1 := hsurj (I \ C) (mem_cells_link.2 ⟨I, hI, hCI, rfl⟩)
  have hle : LinearMap.ker g ≤ Submodule.span k (s.label '' (I : Set ℕ)) := by
    rw [hker, Submodule.span_le, Set.insert_subset_iff]
    exact ⟨hu, (Set.image_mono (by exact_mod_cast hCI)).trans Submodule.subset_span⟩
  have htop : Submodule.span k (s.label '' (I : Set ℕ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h2 : g x ∈ Submodule.span k ((s.link C g).label '' ((I \ C : Finset ℕ) : Set ℕ)) := by
      rw [h1]; trivial
    have h3 : (s.link C g).label '' ((I \ C : Finset ℕ) : Set ℕ) =
        g '' (s.label '' ((I \ C : Finset ℕ) : Set ℕ)) := by
      rw [← Set.image_comp]; rfl
    rw [h3, ← Submodule.map_span] at h2
    obtain ⟨y, hy, hxy⟩ := h2
    have h4 : x - y ∈ LinearMap.ker g := by rw [LinearMap.mem_ker, map_sub, hxy, sub_self]
    have h5 := add_mem (hle h4) (Submodule.span_mono (Set.image_mono
      (by exact_mod_cast sdiff_subset (s := I) (t := C))) hy)
    rwa [sub_add_cancel] at h5
  refine hdep (LinearIndepOn.mono ?_ (by exact_mod_cast hCI : (C : Set ℕ) ⊆ I))
  have h6 : Set.range (fun i : I => s.label i) = s.label '' (I : Set ℕ) := by
    ext x
    simp only [Set.mem_range, Subtype.exists, Set.mem_image, mem_coe, exists_prop]
  exact linearIndependent_of_top_le_span_of_card_eq_finrank (b := fun i : I => s.label i)
    (by rw [h6, htop]) (by rw [Fintype.card_coe, (h I hI).2])

end TopComb.QuasitoricManifolds.LabelledFamily
