module

public import TopComb.HW.SBGenPosDouble

@[expose] public section

/-!
# Step B by the single ball: the protected faces `X` and estimate (2)

For the single-ball proof of Step B. In the situation
`Prop7Sit`, the set `X` (`protSet`) is the union of the images of the faces (`protFaces`)

1. disjoint from `σ`;
2. in `S` of rank smaller than that of `τ`;
3. of a coface of `σ` (`σ` counts as its own coface) which do not contain `σ`.

* `disjoint_protSet_openFace`: `X` misses `f(σ̊)` (by disjointness, earlier cleanness, and
  injectivity on a coface); `disjoint_protSet_double`: hence `Z ∩ X = ∅` for the double points
  `Z = (P ∩ Q) \ R`.
* `not_subset_of_mem_protFaces`: no face of `X` contains `τ` (by `σ ∩ τ ≠ ∅`, the order, and the
  absence of a common coface).
* `dimLE_openFace_inter_protSet`: estimate (2), `dim (f(τ̊) ∩ X) ≤ dim τ + n - d`, by general
  position on the pairs `(η, τ)`, `τ ⊄ η`: a point of `τ̊` lies in no facet of `τ`.
* `isCompactPolyhedron_protSet`: `X` is a compact polyhedron.
-/

noncomputable section

open Set Finset

namespace TopComb.HW

variable {N d : ℕ}

/-- **The protected faces**: the faces of `K` disjoint from `σ`, the faces of `S`
of rank smaller than that of `τ`, and the faces of a coface of `σ` not containing `σ`. -/
def protFaces (K : Cx N) (S : Set (Finset (Fin (N + 1)))) (σ τ : Finset (Fin (N + 1)))
    (rank : Finset (Fin (N + 1)) → ℕ) : Set (Finset (Fin (N + 1))) :=
  {η ∈ K.faces | Disjoint η σ ∨ (η ∈ S ∧ rank η < rank τ) ∨
    (¬ σ ⊆ η ∧ ∃ η' ∈ K.faces, σ ⊆ η' ∧ η ⊆ η')}

/-- **The protected set `X`**: the union of the images of the protected faces. -/
def protSet (K : Cx N) (S : Set (Finset (Fin (N + 1)))) (σ τ : Finset (Fin (N + 1)))
    (rank : Finset (Fin (N + 1)) → ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Set (Fin d → ℝ) :=
  ⋃ η ∈ protFaces K S σ τ rank, f '' face η

variable {n : ℕ} {K : Cx N} {S : Set (Finset (Fin (N + 1)))} {σ τ : Finset (Fin (N + 1))}
  {rank : Finset (Fin (N + 1)) → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}

/-- **`X` misses the image of the open face `σ`.** -/
theorem disjoint_protSet_openFace (h : Prop7Sit n d K S σ τ rank f) :
    Disjoint (protSet K S σ τ rank f) (f '' openFace σ) := by
  rw [Set.disjoint_left]
  rintro z hz ⟨x, hxo, rfl⟩
  obtain ⟨η, ⟨hηK, hη⟩, hzη⟩ := mem_iUnion₂.1 hz
  obtain ⟨y, hy, hyx⟩ := hzη
  have hσK := h.memσ
  have hxσ : x ∈ face σ := ⟨hxo.1, hxo.2.le⟩
  rcases hη with hdis | ⟨hηS, hr⟩ | ⟨hση, η', hη'K, hση', hηη'⟩
  · -- a face disjoint from `σ`
    exact Set.disjoint_left.1 (h.inv.2.2 η hηK σ hσK hdis) ⟨y, hy, hyx⟩ ⟨x, hxσ, rfl⟩
  · -- an earlier clean face
    obtain ⟨x', hx', hx'x⟩ := h.first η hηS hr ⟨⟨x, hxσ, rfl⟩, ⟨y, hy, hyx⟩⟩
    have hx'σ : x' ∈ face σ := face_subset_face_of_subset Finset.inter_subset_left hx'
    have := h.inv.2.1 σ hσK hx'σ hxσ hx'x
    subst this
    have hsub : σ ⊆ η := by
      rw [← hxo.2]
      exact hx'.2.trans Finset.inter_subset_right
    exact h.notMem (h.down η hηS σ hsub (K.nonempty_of_mem σ hσK))
  · -- a face of a coface of `σ` not containing `σ`
    have := h.inv.2.1 η' hη'K (face_subset_face_of_subset hηη' hy)
      (face_subset_face_of_subset hση' hxσ) hyx
    subst this
    exact hση (hxo.2 ▸ hy.2)

/-- **`Z ∩ X = ∅`**: the double points of the bad pair off `R = f(σ ∩ τ)` miss `X`. -/
theorem disjoint_protSet_double (h : Prop7Sit n d K S σ τ rank f) :
    Disjoint (protSet K S σ τ rank f) ((f '' face σ ∩ f '' face τ) \ f '' face (σ ∩ τ)) := by
  refine (disjoint_protSet_openFace h).mono_right ?_
  rintro _ ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩, hR⟩
  have hne : x ≠ y := fun hxy => hR ⟨x, by rw [face_inter]; exact ⟨hx, hxy ▸ hy⟩, rfl⟩
  exact ⟨x, (h.mem_openFace hx hy hyx.symm hne).1, rfl⟩

/-- **No protected face contains `τ`.** -/
theorem not_subset_of_mem_protFaces (h : Prop7Sit n d K S σ τ rank f) {η : Finset (Fin (N + 1))}
    (hη : η ∈ protFaces K S σ τ rank) : ¬ τ ⊆ η := by
  intro hτη
  obtain ⟨⟨v, hv⟩, -, -, hcof⟩ := h.shape
  rcases hη.2 with hdis | ⟨hηS, hr⟩ | ⟨-, η', hη'K, hση', hηη'⟩
  · exact Finset.disjoint_left.1 hdis (hτη (Finset.mem_inter.1 hv).2) (Finset.mem_inter.1 hv).1
  · rcases eq_or_ne τ η with rfl | hne
    · exact lt_irrefl _ hr
    · exact lt_asymm hr (h.rank_mono η hηS τ h.memτ (Finset.ssubset_iff_subset_ne.2 ⟨hτη, hne⟩))
  · exact hcof η' hη'K ⟨hση', hτη.trans hηη'⟩

/-- **Estimate (2)**: `dim (f(τ̊) ∩ X) ≤ dim τ + n - d`, by general position on the pairs
`(η, τ)` with `η` protected (so `τ ⊄ η`). -/
theorem dimLE_openFace_inter_protSet (h : Prop7Sit n d K S σ τ rank f) :
    DimLE (f '' openFace τ ∩ protSet K S σ τ rank f) ((#τ : ℤ) - 1 + n - d) := by
  classical
  have hτK := h.memτK
  have hgp : ∀ η ∈ protFaces K S σ τ rank, GenPos f η τ := fun η hη =>
    h.gp η hη.1 τ hτK (not_subset_of_mem_protFaces h hη)
  choose! Zf hZf hZsub using hgp
  refine (DimLE.biUnion (Set.toFinite (protFaces K S σ τ rank)) fun η hη =>
    (hZf η hη).mono subset_rfl ?_).mono ?_ le_rfl
  · have := h.card_le η hη.1
    omega
  · rintro z ⟨⟨y, hyo, rfl⟩, hz⟩
    obtain ⟨η, hη, hzη⟩ := mem_iUnion₂.1 hz
    refine mem_iUnion₂.2 ⟨η, hη, ?_⟩
    rcases hZsub η hη ⟨hzη, ⟨y, ⟨hyo.1, hyo.2.le⟩, rfl⟩⟩ with hfac | hZ
    · exact absurd hfac (h.not_mem_facet_image hyo)
    · exact hZ

/-- **`X` is a compact polyhedron** (for any PL map on `|K|`). -/
theorem isCompactPolyhedron_protSet (hf : IsPLOn K f) :
    IsCompactPolyhedron (protSet K S σ τ rank f) := by
  obtain ⟨L, hL, hfL⟩ := exists_subdiv_affOn hf
  have : Finite (protFaces K S σ τ rank) := (Set.toFinite _).to_subtype
  rw [protSet, biUnion_eq_iUnion]
  exact IsCompactPolyhedron.iUnion fun η => isCompactPolyhedron_image_of_isSubOf hL.finite hfL
    (hL.isSubOf _ η.2.1) (hL.space_eq ▸ face_subset_space η.2.1)

end TopComb.HW
