module

public import TopComb.SphereReconstruction.Facets
public import TopComb.Rigidity.Pseudomanifold

/-!
# Facet-ridge graphs of triangulated spheres

The complex is a finite precomplex. Its vertices are those occurring in a face. The
Eulerian property of a topological sphere supplies the ridge condition, including at
the empty ridge of a zero-dimensional sphere. See Section 2 of arXiv:2401.04220.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti Metric

namespace TopComb.SphereReconstruction

variable {ι V : Type*} {K : PreAbstractSimplicialComplex ι} {n : ℕ} {G : SimpleGraph V}

/-- The facets of a pure complex of dimension `n`. -/
abbrev Facet (K : PreAbstractSimplicialComplex ι) (n : ℕ) :=
  {s : Finset ι // s ∈ K ∧ s.card = n + 1}

/-- Two distinct facets are adjacent when their intersection has `n` vertices. -/
def facetRidgeGraph (K : PreAbstractSimplicialComplex ι) (n : ℕ) : SimpleGraph (Facet K n) where
  Adj v w := RidgeAdjacent n v.val w.val
  symm := by
    refine ⟨fun v w h => ?_⟩
    obtain ⟨hne, hc⟩ := (ridgeAdjacent_def _ _ _).mp h
    exact (ridgeAdjacent_def _ _ _).mpr ⟨hne.symm, by rw [Set.inter_comm, hc]⟩
  loopless := ⟨fun v h => ((ridgeAdjacent_def _ _ _).mp h).1 rfl⟩

/-- The condition on ridges includes the empty ridge in dimension zero. -/
def TwoFacets (K : PreAbstractSimplicialComplex ι) (n : ℕ) : Prop :=
  ∀ v : Facet K n, ∀ ρ ⊆ v.val, ρ.card = n → (K.incidentFacets n ρ).encard = 2

/-- The ridge condition for a triangulated sphere, Section 2 of arXiv:2401.04220. -/
theorem twoFacets_of_homeomorph_sphere (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : TwoFacets K n := by
  classical
  have he := FaceNumbers.isEulerianSphere_of_homeomorph_sphere hK e
  intro v ρ hρ hc
  by_cases hn : n = 0
  · subst hn
    obtain ⟨_, hsize, hχ, -⟩ := (isEulerianSphere_def _ _).mp he
    have hs : ∀ s ∈ K, s.card = 1 := fun s h =>
      (hsize h).antisymm (card_pos.mpr (K.isRelLowerSet_faces h).1)
    have hi : K.incidentFacets 0 ρ = K.faces := by
      rw [card_eq_zero.mp hc]
      ext s
      exact ⟨fun h => (mem_incidentFacets_iff.mp h).1,
        fun h => mem_incidentFacets_iff.mpr ⟨h, empty_subset _, hs s h⟩⟩
    rw [hi, hK.encard_eq_coe_toFinset_card]
    rw [eulerChar_eq_sum_toFinset hK, sum_congr rfl fun s h =>
      by rw [hs s (hK.mem_toFinset.mp h)]] at hχ
    norm_num at hχ
    exact_mod_cast (show hK.toFinset.card = 2 by omega)
  · have hp : ρ.Nonempty := card_pos.mp (by omega)
    exact Rigidity.encard_incidentFacets_of_isEulerianSphere he
      ((K.isRelLowerSet_faces v.property.1).2 hρ hp) hc

private theorem other_of_two {α : Type*} {s : Set α} {x : α} (hs : s.encard = 2) (hx : x ∈ s) :
    ∃! y, y ∈ s ∧ y ≠ x := by
  obtain ⟨a, b, hne, rfl⟩ := Set.encard_eq_two.mp hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl
  · exact ⟨b, ⟨.inr rfl, hne.symm⟩, fun _ h => h.1.resolve_left h.2⟩
  · exact ⟨a, ⟨.inl rfl, hne⟩, fun _ h => h.1.resolve_right h.2⟩

/-- The facets indexed by the vertices of an isomorphic graph. -/
def facetMap (e : G ≃g facetRidgeGraph K n) (v : V) : Finset ι := (e v).val

theorem TwoFacets.isFacetGraph (h : TwoFacets K n) (e : G ≃g facetRidgeGraph K n) :
    IsFacetGraph G (facetMap e) (n + 1) := by
  classical
  have hc : ∀ v, (facetMap e v).card = n + 1 := fun v => (e v).property.2
  have ha : ∀ v w, G.Adj v w ↔ facetMap e v ≠ facetMap e w ∧
      (facetMap e v ∩ facetMap e w).card = n := fun v w =>
    e.map_adj_iff.symm.trans ridgeAdjacent_iff_card_inter
  refine ⟨hc, fun v x hx => ?_, fun v w hadj => ?_⟩
  · let r := (facetMap e v).erase x
    have hrv : r ⊆ facetMap e v := erase_subset _ _
    have hrc : r.card = n := by rw [show r = _ from rfl, card_erase_of_mem hx, hc]; omega
    obtain ⟨s, ⟨hs, hne⟩, hu⟩ := other_of_two (h (e v) r hrv hrc)
      (mem_incidentFacets_iff.mpr ⟨(e v).property.1, hrv, hc v⟩)
    obtain ⟨hK, hrs, hsc⟩ := mem_incidentFacets_iff.mp hs
    obtain ⟨w, hw⟩ := e.surjective ⟨s, hK, hsc⟩
    have he : facetMap e w = s := congrArg Subtype.val hw
    have hx' : x ∉ facetMap e w := by
      rw [he]
      intro hxs
      have hsub := (erase_subset_iff_of_mem hxs).mp hrs
      exact hne (eq_of_subset_of_card_le hsub (by rw [hc, hsc])).symm
    have hrw : r ⊆ facetMap e w := he.symm ▸ hrs
    have hI : facetMap e v ∩ facetMap e w = r :=
      Finset.Subset.antisymm (subset_erase.mpr ⟨inter_subset_left, fun h' =>
        hx' (mem_inter.mp h').2⟩) (subset_inter hrv hrw)
    refine ⟨w, ⟨(ha _ _).mpr ⟨fun h' => hx' (h' ▸ hx), hI ▸ hrc⟩, hx',
      fun y hy hne' => hrw (mem_erase.mpr ⟨hne', hy⟩)⟩, fun u hu' => ?_⟩
    apply e.injective
    apply Subtype.ext
    change facetMap e u = facetMap e w
    rw [he]
    refine hu _ ⟨mem_incidentFacets_iff.mpr ⟨(e u).property.1, ?_, hc u⟩, ?_⟩
    · intro y hy
      exact hu'.2.2 y (mem_erase.mp hy).2 (mem_erase.mp hy).1
    · exact ((ha v u).mp hu'.1).1.symm
  · obtain ⟨-, hi⟩ := (ha v w).mp hadj
    have hd : (facetMap e v \ (facetMap e v ∩ facetMap e w)).card = 1 := by
      rw [card_sdiff_of_subset inter_subset_left, hc, hi]; omega
    obtain ⟨x, hx⟩ := card_eq_one.mp hd
    have hxx : x ∈ facetMap e v \ (facetMap e v ∩ facetMap e w) :=
      hx ▸ mem_singleton_self x
    obtain ⟨hv, hn⟩ := mem_sdiff.mp hxx
    refine ⟨x, hv, hadj, fun h' => hn (mem_inter.mpr ⟨hv, h'⟩), fun y hy hyx => ?_⟩
    by_contra hn'
    have : y ∈ facetMap e v \ (facetMap e v ∩ facetMap e w) :=
      mem_sdiff.mpr ⟨hy, fun h' => hn' (mem_inter.mp h').2⟩
    exact hyx (mem_singleton.mp (hx ▸ this))

/-- Shelling orders of simplicial complexes give orders satisfying `Shells`. -/
theorem exists_shells (h : K.IsShellable n) (e : G ≃g facetRidgeGraph K n) :
    ∃ r, Shells G (stars (facetMap e)) r := by
  classical
  obtain ⟨m, F, hF, hK⟩ := isShellable_iff.mp h
  have hcard := (isShellingOrder_iff_finset.mp hF).1
  have he : ∀ v, ∃ i, F i = facetMap e v := by
    intro v
    have hv : facetMap e v ∈ ofFacets F := hK ▸ (e v).property.1
    obtain ⟨-, i, hi⟩ := mem_ofFacets_iff.mp hv
    exact ⟨i, (eq_of_subset_of_card_le hi (by rw [hcard i]; exact (e v).property.2.ge)).symm⟩
  choose f hf using he
  refine ⟨fun v => (f v).val, fun v w hvw => e.injective (Subtype.ext ?_), ?_⟩
  · exact (hf v).symm.trans ((congrArg F (Fin.ext hvw)).trans (hf w))
  rintro _ ⟨-, σ, rfl⟩ v hv w hw hwv
  obtain ⟨j, x, hj, hx, hsub, hr⟩ := (isShellingOrder_iff_finset.mp hF).2 (f w) (f v) hwv
  have hjK : F j ∈ K := by
    rw [hK]
    exact mem_ofFacets_iff.mpr
      ⟨card_pos.mp (by rw [hcard j]; omega), j, Finset.Subset.rfl⟩
  obtain ⟨u, hu⟩ := e.surjective ⟨F j, hjK, hcard j⟩
  have heu : facetMap e u = F j := congrArg Subtype.val hu
  have hj' : f u = j := hF.injective ((hf u).trans heu)
  refine ⟨u, ?_, e.map_adj_iff.mp ?_, (show f u < f v by rwa [hj'])⟩
  · rw [mem_star, heu]
    rw [hf w, hf v] at hsub
    exact (subset_inter (mem_star.mp hw) (mem_star.mp hv)).trans (hsub.trans inter_subset_left)
  · change RidgeAdjacent n (facetMap e v) (facetMap e u)
    rw [ridgeAdjacent_iff_card_inter, heu, ← hf v, inter_comm, hr, card_erase_of_mem hx, hcard]
    exact ⟨hF.injective.ne hj.ne.symm, by omega⟩

theorem faces_eq_augFaces (h : K.IsShellable n) (hne : K ≠ ⊥) (e : G ≃g facetRidgeGraph K n) :
    {σ : Finset ι | (star (facetMap e) σ).Nonempty} = augFaces K := by
  ext σ
  constructor
  · rintro ⟨v, hv⟩
    rcases σ.eq_empty_or_nonempty with rfl | hs
    · exact empty_mem_augFaces
    exact .inr ((K.isRelLowerSet_faces (e v).property.1).2 (mem_star.mp hv) hs)
  · intro hσ
    obtain ⟨τ, hτ, hsub⟩ : ∃ τ ∈ K, σ ⊆ τ := by
      rcases hσ with hσ | hσ
      · obtain ⟨τ, hτ⟩ := exists_mem_of_ne_bot hne
        rw [hσ]
        exact ⟨τ, hτ, empty_subset _⟩
      exact ⟨σ, hσ, Finset.Subset.rfl⟩
    obtain ⟨s, hs, hτs, hc⟩ := h.isPure.exists_coface hτ
    obtain ⟨v, hv⟩ := e.surjective ⟨s, hs, hc⟩
    exact ⟨v, mem_star.mpr (by rw [facetMap, hv]; exact hsub.trans hτs)⟩

end TopComb.SphereReconstruction
