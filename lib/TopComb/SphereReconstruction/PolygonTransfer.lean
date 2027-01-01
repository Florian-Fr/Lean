module

public import TopComb.SphereReconstruction.PairedLabels

/-!
# Comparing polygons through a new vertex

For a pair of polygons with the same frame at the new vertex, use labels
in the defining face of the second polygon. There are no marks on the
second polygon for these labels. Thus a coloring on the old vertices
extends across the new vertex on the first polygon. Divergence would
create a single marked edge, contradicting the existence of that cut.
-/

@[expose] public section

open Set TopComb.Polytopes

namespace TopComb.SphereReconstruction

variable {V ι κ : Type*} [Finite V] {G : SimpleGraph V} {F : V → Finset ι}
  {J : V → Finset κ} {d : ℕ} {r : V → ℕ} {U T S : Set V} {t u v : V}
  {τ : Finset κ}

/-- A turn in the first polygon cannot leave the second star when all
the marks from its defining vertices give cuts on the first polygon. -/
theorem IsFacetGraph.follow_turn (a : IsFacetGraph G F d) (hs : Shells G (stars F) r)
    (hU : U ∈ regularPart G (stars F) 2)
    (hc : ∀ x, ∀ y ∈ τ, IsCut G U (Mark F J x y))
    (hu : u ∈ U) (hv : v ∈ U) (huv : G.Adj u v)
    (huT : u ∈ star J τ) (hN : G.neighborSet u ∩ U ⊆ star J τ) :
    G.neighborSet v ∩ U ⊆ star J τ := by
  rintro w ⟨hvw,hw⟩
  have hvT := hN ⟨huv,hv⟩
  by_contra hn
  obtain ⟨y,hy,hyw⟩ := Finset.not_subset.mp hn
  obtain ⟨x,hx,hxw⟩ := a.adj v w hvw
  have hdx : Drops F x v w := ⟨hx,hxw.2.1⟩
  have hdy : Drops J y v w := ⟨hvT hy,hyw⟩
  have hne : w ≠ u := fun he => hn (he.symm ▸ huT)
  have hp := a.drops_pair hs hU hv hw hu hvw huv.symm hne hdx
  have hdir (i : V) (hi : i ∈ U) (j : V) (hj : j ∈ U) (hij : G.Adj i j)
      (hd : Drops F x i j ∧ Drops J y i j) : i = v ∧ j = w := by
    rcases (hp i hi).mp hd.1.1 with rfl | rfl
    · exact ⟨rfl,a.drops_unique hij hd.1 hvw hdx⟩
    · exact (hd.2.2 (hN ⟨hij,hj⟩ hy)).elim
  have hpoly : Polygon G U := hU.2.2
  apply hpoly.not_single (hc x y hy) hv hw hvw (.inl ⟨hdx,hdy⟩)
  intro i hi j hj hij hm
  rcases hm with hm | hm
  · exact .inl (hdir i hi j hj hij hm)
  · exact .inr (hdir j hj i hi hij.symm hm).symm

/-- When only the vertex `t` is new, cuts transfer between two polygons
through the same frame at `t`. -/
theorem transfer_cut {m : V → V → Prop} (hs : ∀ a b, m a b ↔ m b a)
    (hc : IsCut G S m) (hp : Polygon G T) (ht : t ∈ U) (ht' : t ∈ T)
    (hu : U ⊆ insert t S) (hk : T ⊆ insert t S)
    (hframe : G.neighborSet t ∩ U = G.neighborSet t ∩ T) (htc : IsCut G T m) :
    IsCut G U m := by
  obtain ⟨p,hp'⟩ := hc
  have hold (i : V) (hi : i ∈ U \ {t}) : i ∈ S :=
    (mem_insert_iff.mp (hu hi.1)).resolve_left hi.2
  have hsmall : Colors G (U \ {t}) m p :=
    fun i hi j hj => hp' i (hold i hi) j (hold j hj)
  have he : U = insert t (U \ {t}) := by ext i; simp; grind
  rw [he]
  apply hsmall.extend hs (by simp)
  intro i hi j hj
  have hf : G.neighborSet t ∩ (U \ {t}) ⊆ G.neighborSet t ∩ T := by
    rw [← hframe]
    exact inter_subset_inter_right _ sdiff_subset
  exact hp'.agree hp ht' hk htc (hf hi) (hf hj)

/-- At the first vertex of a polygon, cuts on the old subgraph force its
entire vertex set. Both polygons must use the specified two edges there. -/
theorem IsFacetGraph.polygon_eq (a : IsFacetGraph G F d) (hs : Shells G (stars F) r)
    (ht : Shells G (stars J) r) (hc : ∀ x y, IsCut G S (Mark F J x y))
    (hU : U ∈ regularPart G (stars F) 2) (hT : T ∈ regularPart G (stars J) 2)
    (hu : t ∈ U) (hk : t ∈ T) (hm : ∀ i ∈ U, r t ≤ r i) (hm' : ∀ i ∈ T, r t ≤ r i)
    (hsub : U ⊆ insert t S) (hsub' : T ⊆ insert t S)
    (hf : G.neighborSet t ∩ U = G.neighborSet t ∩ T) : U = T := by
  obtain ⟨τ,hτ⟩ := hT.1.2
  subst T
  have hcut (x : ι) (y : κ) (hy : y ∈ τ) : IsCut G U (Mark F J x y) := by
    apply transfer_cut mark_symm (hc x y) hT.2.2 hu hk hsub hsub' hf
    refine ⟨fun _ => True,?_⟩
    intro i hi j hj _
    exact ⟨fun _ h => h.elim (fun h' => h'.2.2 (hj hy)) (fun h' => h'.2.2 (hi hy)),
      fun _ => Iff.rfl⟩
  let C := {i ∈ star J τ | G.neighborSet i ∩ U ⊆ star J τ}
  have hC : U ⊆ C := by
    apply hs.closed hU.1 hu hm (show t ∈ C from ⟨hk,hf.trans_subset inter_subset_right⟩)
    rintro u ⟨hu',huc⟩ v ⟨huv,hv⟩
    exact ⟨huc.2 ⟨huv,hv⟩,a.follow_turn hs hU hcut hu' hv huv huc.1 huc.2⟩
  have hUT : U ⊆ star J τ := fun i hi => (hC hi).1
  refine hUT.antisymm (ht.closed hT.1 hk hm' hu ?_)
  rintro v ⟨hv,hv'⟩
  have he : G.neighborSet v ∩ U = G.neighborSet v ∩ star J τ :=
    eq_of_subset_of_ncard_le (inter_subset_inter_right _ hUT)
      (by rw [hU.2.2 v hv',hT.2.2 v hv])
  exact he.symm.trans_subset inter_subset_right

end TopComb.SphereReconstruction
