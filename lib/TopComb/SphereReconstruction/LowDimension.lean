module

public import TopComb.SphereReconstruction.Nonseparating
public import TopComb.SphereReconstruction.Coloring

/-!
# Reconstruction in dimensions at most two

In a shellable triangulated surface, the triangles outside any nonseparating induced cycle
of the dual graph have the same color in the coloring prescribed by the cycle. A vertex
of the other color determines the cycle. This gives a proof for the dimension of Example 5.3
of arXiv:2401.04220 using only shellability and the ridge condition.
-/

@[expose] public section

open Set TopComb.Polytopes

namespace TopComb.SphereReconstruction

variable {V ι κ : Type*} {G : SimpleGraph V} {F : V → Finset ι} {E : V → Finset κ}
  {S : Set V} {r : V → ℕ} {d e : ℕ}

theorem univ_mem_stars [Nonempty V] (F : V → Finset ι) : univ ∈ stars F :=
  ⟨univ_nonempty, ∅, (eq_univ_of_forall (fun _ => Finset.empty_subset _)).symm⟩

theorem IsFacetGraph.card_eq [Nonempty V] (h : IsFacetGraph G F d) (g : IsFacetGraph G E e) :
    d = e := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (h.ncard_neighborSet v).symm.trans (g.ncard_neighborSet v)

variable [Finite V]

theorem IsFacetGraph.cycle_mem_stars (h : IsFacetGraph G F 3) (g : IsFacetGraph G E e)
    (hs : Shells G (stars F) r) (ht : Shells G (stars E) r)
    (hS : S ∈ regularPart G (stars E) 2) : S ∈ stars F := by
  classical
  obtain ⟨v, hv⟩ := hS.2.1
  have : Nonempty V := ⟨v⟩
  obtain ⟨c, hc⟩ := h.cycle_colors hs hS.2.2
  obtain ⟨w, _, hw⟩ : ∃ w ∈ G.neighborSet v, w ∉ S := by
    by_contra! hsub
    have he : G.neighborSet v ∩ S = G.neighborSet v :=
      inter_eq_self_of_subset_left hsub
    have hn := hS.2.2 v hv
    rw [he, h.ncard_neighborSet] at hn
    contradiction
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (F w).card by rw [h.card]; decide)
  let P := fun u => ∀ x ∈ F u, c x = c p
  have hmono : ∀ u ∉ S, ∀ x ∈ F u, ∀ y ∈ F u, c x = c y := by
    intro u hu x hx y hy
    by_contra hne
    exact hu ((hc u).mpr ⟨x, hx, y, hy, hne⟩)
  have hstep : ∀ u ∉ S, ∀ z ∉ S, G.Adj u z → P u → P z := by
    intro u _ z hz huz hu x hx
    obtain ⟨a, ha, ha', -⟩ := h.common_vertex le_rfl huz huz
    exact (hmono z hz x hx a ha').trans (hu a ha)
  have hconst : ∀ z ∉ S, P z := fun _ hz =>
    g.isStarSystem.constant_off_cycle ht (univ_mem_stars E) h.ncard_neighborSet
      hS P hstep hw hz (fun x hx => hmono _ hw x hx p hp)
  obtain ⟨x, hx, y, hy, hxy⟩ := (hc v).mp hv
  obtain ⟨a, ha, hne⟩ : ∃ a ∈ F v, c a ≠ c p := by
    by_contra! hn
    exact hxy ((hn x hx).trans (hn y hy).symm)
  have hva : v ∈ star F {a} := Finset.singleton_subset_iff.mpr ha
  have hsub : star F {a} ⊆ S := by
    intro z hz
    by_contra hn
    exact hne (hconst _ hn a (Finset.singleton_subset_iff.mp hz))
  have he : star F {a} = S := by
    refine hsub.antisymm (fun z hz => ht.constant_on hS.1 (· ∈ star F {a}) ?_ hv hz hva)
    intro u hu z hz huz hu'
    have hN : G.neighborSet u ∩ star F {a} = G.neighborSet u ∩ S := by
      refine eq_of_subset_of_ncard_le (inter_subset_inter_right _ hsub) ?_
      rw [h.ncard_neighbors hu', hS.2.2 _ hu, Finset.card_singleton]
    exact ((Set.ext_iff.mp hN z).mpr ⟨huz, hz⟩).2
  exact he ▸ mem_stars hva

private theorem cycle_mem_stars_low [Nonempty V] (h : IsFacetGraph G F d)
    (g : IsFacetGraph G E d) (hd : d ≤ 3)
    (hs : Shells G (stars F) r) (ht : Shells G (stars E) r)
    (hS : S ∈ regularPart G (stars E) 2) : S ∈ stars F := by
  by_cases h3 : d = 3
  · subst d
    exact h.cycle_mem_stars g hs ht hS
  obtain ⟨v, hv⟩ := hS.2.1
  have he : S = univ := by
    apply eq_univ_of_forall
    intro z
    refine hs.constant_on (univ_mem_stars F) (· ∈ S) ?_ (mem_univ v) (mem_univ z) hv
    intro u _ x _ hux hu
    have hN : G.neighborSet u ∩ S = G.neighborSet u := by
      refine eq_of_subset_of_ncard_le inter_subset_left ?_
      rw [h.ncard_neighborSet, hS.2.2 _ hu]
      omega
    exact ((Set.ext_iff.mp hN x).mpr hux).2
  exact he.symm ▸ univ_mem_stars F

private theorem stars_subset_low [Nonempty V] (h : IsFacetGraph G F d)
    (g : IsFacetGraph G E d) (hd : d ≤ 3)
    (hs : Shells G (stars F) r) (ht : Shells G (stars E) r) : stars E ⊆ stars F := by
  intro S hS
  obtain ⟨v, hv, hm⟩ := S.toFinite.exists_minimalFor r _ hS.1
  exact g.isStarSystem.of_common_two h.isStarSystem ht hs hS hv
    (fun _ hx => (le_total _ _).elim id (hm hx))
    fun _ hU _ => cycle_mem_stars_low h g hd hs ht hU

/-- Examples 2.5 and 5.3 of arXiv:2401.04220. Two shellable triangulations of dimension
at most two with a common facet-ridge graph have the same stars. -/
theorem IsFacetGraph.eq_stars_low [Nonempty V] (h : IsFacetGraph G F d)
    (g : IsFacetGraph G E e) (hd : d ≤ 3)
    (hs : Shells G (stars F) r) {q : V → ℕ} (ht : Shells G (stars E) q) :
    stars F = stars E := by
  obtain rfl := h.card_eq g
  have hq := hs.transfer h.isStarSystem g.isStarSystem ht
  exact (stars_subset_low g h hd hq hs).antisymm (stars_subset_low h g hd hs hq)

end TopComb.SphereReconstruction
