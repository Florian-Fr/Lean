module

public import TopComb.PersistentCech.Contiguity

/-!
# A bound via the image of a simplicial map

For a vertex map `q`, the snap complex has the faces `q(σ)` for `σ ∈ K`. This is
`PreAbstractSimplicialComplex.map` with the representatives themselves as vertices.
If `σ ∪ q(σ)` belongs to `L` for every `σ ∈ K`, the inclusion `K ≤ L` and the composite
`K → K.map q → L` induce the same map on reduced homology. This gives the rank inequality
of Corollary 5 of arXiv:2409.05241.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain Module

namespace TopComb.PersistentCech

variable {α : Type*} [LinearOrder α] {K L : PreAbstractSimplicialComplex α}
  (R : Type*) [CommRing R] {q : α → α}

theorem image_id_mem (h : K ≤ L) : ∀ s ∈ augFaces K, s.image id ∈ augFaces L := by
  intro s hs
  rw [image_id]
  exact augFaces_mono h hs

/-- The homomorphism on reduced simplicial homology induced by the inclusion `K ≤ L`. -/
def inclusion (h : K ≤ L) (p : ℕ) : RedHom R (augFaces K) p →ₗ[R] RedHom R (augFaces L) p :=
  RedHom.simplicialMap R (image_id_mem h) p

theorem image_snap_mem (K : PreAbstractSimplicialComplex α) (q : α → α) :
    ∀ s ∈ augFaces K, s.image q ∈ augFaces (K.map q) := by
  rintro s (rfl | hs)
  · exact .inl (image_empty _)
  · exact .inr ⟨s, hs, rfl⟩

/-- The homomorphism induced by sending each vertex to its representative. -/
def snapMap (K : PreAbstractSimplicialComplex α) (q : α → α) (p : ℕ) :
    RedHom R (augFaces K) p →ₗ[R] RedHom R (augFaces (K.map q)) p :=
  RedHom.simplicialMap R (image_snap_mem K q) p

/-- The union condition places the image complex inside the larger complex. -/
theorem snap_le (hq : ∀ s ∈ K, s ∪ s.image q ∈ L) : K.map q ≤ L := by
  rintro _ ⟨s, hs, rfl⟩
  exact (L.isRelLowerSet_faces (hq s hs)).2 subset_union_right
    ((K.isRelLowerSet_faces hs).1.image q)

/-- The commuting triangle in the remark after Corollary 5 of arXiv:2409.05241. -/
theorem inclusion_eq_comp_snap [Finite α] (h : K ≤ L) (hq : ∀ s ∈ K, s ∪ s.image q ∈ L)
    (p : ℕ) : inclusion R h p = (inclusion R (snap_le hq) p).comp (snapMap R K q p) := by
  have hq' : ∀ s ∈ augFaces K, s.image q ∈ augFaces L :=
    fun s hs => augFaces_mono (snap_le hq) (image_snap_mem K q s hs)
  have hu : ∀ s ∈ augFaces K, ∀ t ⊆ s.image id ∪ s.image q, t ∈ augFaces L := by
    intro s hs
    rw [image_id]
    refine augFaces_down _ ?_
    rcases hs with rfl | hs
    · simp only [image_empty, union_empty, empty_mem_augFaces]
    · exact .inr (hq s hs)
  refine (RedHom.simplicialMap_eq_of_contiguous R (image_id_mem h) hq' hu p).trans ?_
  refine LinearMap.ext fun a => ?_
  obtain ⟨z, rfl⟩ := homClass_surjective p a
  simp only [LinearMap.comp_apply, snapMap, inclusion, RedHom.simplicialMap_homClass,
    chainMap_id]

variable (k : Type*) [Field k] [Finite α]

/-- The persistent Betti number of an inclusion is the dimension of the image on reduced
homology, as in Section 3 of arXiv:2409.05241. -/
def persistentBetti (h : K ≤ L) (p : ℕ) : ℕ :=
  finrank k (LinearMap.range (inclusion k h p))

/-- **Corollary 5 of arXiv:2409.05241** under its simplicial contiguity condition. -/
theorem persistentBetti_le_snap (h : K ≤ L) (hq : ∀ s ∈ K, s ∪ s.image q ∈ L) (p : ℕ) :
    persistentBetti k h p ≤ finrank k (RedHom k (augFaces (K.map q)) p) := by
  rw [persistentBetti, inclusion_eq_comp_snap k h hq]
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
    (LinearMap.finrank_range_le _)

/-- Reduced homology in a nonnegative degree has dimension at most the number of nonempty
faces. The empty face occurs only in the augmentation. -/
theorem finrank_redHom_le_faces (K : PreAbstractSimplicialComplex α) (p : ℕ) :
    finrank k (RedHom k (augFaces K) p) ≤ K.faces.ncard := by
  have hle : cycles k (augFaces K) p ≤ supported k k K.faces := by
    intro z hz
    rw [mem_supported]
    intro s hs
    obtain ⟨h, he⟩ := (supp_iff k).1 hz.1 s (mem_support_iff.1 hs)
    exact (mem_augFaces_of_nonempty (card_pos.1 (by omega))).1 h
  refine (Submodule.finrank_map_le (boundaries k (augFaces K) p).mkQ _).trans
    ((Submodule.finrank_mono hle).trans ?_)
  exact ((finrank_eq_nat_card_basis ⟨supportedEquivFinsupp _⟩).trans (Nat.card_coe_set_eq _)).le

end TopComb.PersistentCech
