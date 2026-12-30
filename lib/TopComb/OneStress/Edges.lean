module

public import TopComb.OneStress.Ridges

/-!
# Edges outside the universal set

With more than three vertices left, no three of them span a clique.
Each edge there extends to precisely the facets obtained by deleting
one of the universal vertices from the union.
-/

@[expose] public section

noncomputable section

open TopComb.FaceRing TopComb.GTheorem TopComb.GNumbers TopComb.TriangulatedSurfaces
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex Finset Module
open scoped Classical

namespace TopComb.OneStress

variable {ι k : Type*} [Field k] [CharP k 2] [DecidableEq ι] [Fintype ι]
  {K L : PreAbstractSimplicialComplex ι} {n : ℕ}

variable {U E T : Finset ι} {x y z : ι}

theorem outside : x ∈ rest K U ↔ {x} ∈ K ∧ x ∉ U := by simp [rest]

namespace Prime

variable (H : Prime k K n) (hu : Core K n U) (hm : n + 3 < (verts K).card)
include H hu hm

theorem no_triangle (hx : x ∈ rest K U) (hy : y ∈ rest K U) (hz : z ∈ rest K U)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h₁ : {x,y} ∈ K) (h₂ : {x,z} ∈ K) (h₃ : {y,z} ∈ K) : False := by
  let F : Finset ι := {x,y,z}
  have hf : F ⊆ rest K U := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have hd : Disjoint U F :=
    disjoint_left.mpr fun _ hv hf' => (outside.mp (hf hf')).2 hv
  have hv : U ∪ F ⊆ verts K := union_subset hu.sub (hf.trans sdiff_subset)
  have hc : (U ∪ F).card = n + 3 := by
    rw [card_union_of_disjoint hd, hu.size, show F.card = 3 from
      card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩]
  have he : U ∪ F = verts K := by
    apply H.clique_spans hv hc
    intro a ha b hb
    rcases mem_union.mp ha with ha' | ha'
    · rw [pair_comm]
      exact hu.joined a ha' b (hv hb)
    rcases mem_union.mp hb with hb' | hb'
    · exact hu.joined b hb' a (hv ha)
    by_cases hab : a = b
    · subst b
      simpa using (vertex.mp (hv ha))
    simp only [F, mem_insert, mem_singleton] at ha' hb'
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
      first | contradiction | assumption | rwa [pair_comm]
  exact hm.ne (hc.symm.trans (congrArg card he))

theorem edge_size (he : E ⊆ rest K U) (hc : E.card = 2)
    (ht : T ∈ K) (het : E ⊆ T) : T ⊆ U ∪ E := by
  obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp hc
  have hx := he (mem_insert_self _ _)
  have hy := he (show y ∈ ({x,y} : Finset ι) by simp)
  have hxT := het (mem_insert_self _ _)
  have hyT := het (show y ∈ ({x,y} : Finset ι) by simp)
  intro z hz
  by_contra h
  rw [mem_union, mem_insert, mem_singleton, not_or, not_or] at h
  exact H.no_triangle hu hm hx hy (mem_sdiff.mpr ⟨subverts ht hz,h.1⟩) hne
    (Ne.symm h.2.1) (Ne.symm h.2.2) (common ht hxT hyT) (common ht hxT hz) (common ht hyT hz)

theorem edge_facet (he : E ⊆ rest K U) (hc : E.card = 2) (hk : E ∈ K) (hx : x ∈ U) :
    U.erase x ∪ E ∈ K := by
  have hd : Disjoint U E := disjoint_left.mpr fun _ h h' => (outside.mp (he h')).2 h
  have hs : (U ∪ E).card = n+2 := by rw [card_union_of_disjoint hd, hu.size, hc]
  have hr := H.fill hk hs (fun _ => H.edge_size hu hm he hc)
    (mem_union_left E hx) (disjoint_left.mp hd hx)
  rwa [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hd hx)] at hr

omit hm in
theorem pair_outside (hx : x ∈ rest K U) :
    ∃ a b, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ a ∈ rest K U ∧ b ∈ rest K U ∧
      {x,a} ∈ K ∧ {x,b} ∈ K := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (H.two_neighbors hu hx)
  have aux (w) (hw : w ∈ ({a,b} : Finset ι)) :
      w ≠ x ∧ w ∈ rest K U ∧ {x,w} ∈ K := by
    rw [← he, mem_sdiff, at_link] at hw
    exact ⟨hw.1.2.1, mem_sdiff.mpr ⟨hw.1.1,hw.2⟩, by rw [pair_comm]; exact hw.1.2.2⟩
  obtain ⟨ha,ha',ha''⟩ := aux a (by simp)
  obtain ⟨hb,hb',hb''⟩ := aux b (by simp)
  exact ⟨a,b,hab,ha,hb,ha',hb',ha'',hb''⟩

end Prime

end TopComb.OneStress
