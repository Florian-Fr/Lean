module

public import TopComb.SphereReconstruction.PolygonTransfer

/-!
# Extending all paired cuts by backward induction

Start with no vertices. At each step all marks are cuts on the later
vertices. This determines the polygons with the new vertex as minimum.
Each such polygon is common to the two realizations, hence all paired
markings on it are cuts. The old colorings therefore extend to the new
vertex, closing the induction.
-/

@[expose] public section

open Set TopComb.Polytopes

namespace TopComb.SphereReconstruction

variable {V ι κ : Type*} [Finite V] {G : SimpleGraph V} {F : V → Finset ι}
  {J : V → Finset κ} {d e : ℕ} {r : V → ℕ} {U S : Set V} {t v w : V}

/-- Every polygon whose minimum is `t` agrees as soon as the paired cuts
are known on a set containing every later vertex. -/
theorem IsFacetGraph.match_polygon (a : IsFacetGraph G F d) (b : IsFacetGraph G J e)
    (hs : Shells G (stars F) r) (ht : Shells G (stars J) r)
    (hc : ∀ x y, IsCut G S (Mark F J x y)) (hS : ∀ i, r t < r i → i ∈ S)
    (hU : U ∈ regularPart G (stars F) 2) (hu : t ∈ U)
    (hm : ∀ i ∈ U, r t ≤ r i) : U ∈ regularPart G (stars J) 2 := by
  obtain ⟨T,hT,hk,hf⟩ := b.isStarSystem.frame t (G.neighborSet t ∩ U) inter_subset_left
  have hT' : T ∈ regularPart G (stars J) 2 := by
    refine ⟨hT,⟨t,hk⟩,fun i hi => ?_⟩
    rw [b.isStarSystem.regular T hT i hi t hk,hf,hU.2.2 _ hu]
  have hm' (i) (hi : i ∈ T) : r t ≤ r i := by
    apply ht.le_of_sink hT _ hi
    refine ⟨hk,fun j hj hjt => ?_⟩
    have hj' : j ∈ G.neighborSet t ∩ T := ⟨hjt.1,hj⟩
    rw [hf] at hj'
    exact hjt.2.not_ge (hm j hj'.2)
  have hsub (i) (hi : r t ≤ r i) : i ∈ insert t S := by
    rcases hi.eq_or_lt with h | h
    · exact .inl (hs.1 h).symm
    · exact .inr (hS i h)
  have he := a.polygon_eq hs ht hc hU hT' hu hk hm hm'
    (fun i hi => hsub i (hm i hi)) (fun i hi => hsub i (hm' i hi)) hf.symm
  exact he.symm ▸ hT'

omit [Finite V] in
/-- The two later neighbors of `t` specify a polygon with minimum `t`. -/
theorem IsStarSystem.polygon_of_pair {𝒮 : Set (Set V)} (a : IsStarSystem G 𝒮)
    (hs : Shells G 𝒮 r) (hv : G.Adj t v) (hw : G.Adj t w)
    (hv' : r t < r v) (hw' : r t < r w) (hne : v ≠ w) :
    ∃ U ∈ regularPart G 𝒮 2, t ∈ U ∧ v ∈ U ∧ w ∈ U ∧ ∀ i ∈ U, r t ≤ r i := by
  have hsub : ({v,w} : Set V) ⊆ G.neighborSet t :=
    insert_subset hv (singleton_subset_iff.mpr hw)
  obtain ⟨U,hU,ht,hf⟩ := a.frame _ _ hsub
  refine ⟨U,⟨hU,⟨t,ht⟩,fun i hi => ?_⟩,ht,?_,?_,fun i hi => ?_⟩
  · rw [a.regular U hU i hi t ht,hf,ncard_pair hne]
  · exact (hf.symm.trans_subset inter_subset_right) (mem_insert v _)
  · exact (hf.symm.trans_subset inter_subset_right) (.inr rfl)
  · apply hs.le_of_sink hU _ hi
    refine ⟨ht,fun j hj hjt => ?_⟩
    have hj' : j ∈ G.neighborSet t ∩ U := ⟨hjt.1,hj⟩
    rw [hf] at hj'
    rcases hj' with rfl | rfl
    · exact hv'.asymm hjt.2
    · exact hw'.asymm hjt.2

/-- All pairs give cuts on every final segment of the common shelling. -/
theorem IsFacetGraph.mark_cut_tail (a : IsFacetGraph G F d) (b : IsFacetGraph G J e)
    (hs : Shells G (stars F) r) (ht : Shells G (stars J) r)
    (S : Set V) (hS : ∀ i ∈ S, ∀ j, r i < r j → j ∈ S) :
    ∀ x y, IsCut G S (Mark F J x y) := by
  induction S using WellFounded.induction (measure Set.ncard).wf with
  | h S ih =>
    rcases S.eq_empty_or_nonempty with he | hne
    · subst S
      exact fun x y => ⟨fun _ => False,fun _ h => h.elim⟩
    obtain ⟨t,htS,hmin⟩ := S.toFinite.exists_minimalFor r _ hne
    let D := S \ {t}
    have hm (i) (hi : i ∈ D) : r t < r i :=
      ((le_total _ _).elim id (hmin hi.1)).lt_of_ne (hs.1.ne (Ne.symm hi.2))
    have hu (i) (hi : r t < r i) : i ∈ D :=
      ⟨hS _ htS i hi,fun he => hi.ne (congrArg r (show i = t from he).symm)⟩
    have hc : ∀ x y, IsCut G D (Mark F J x y) :=
      ih D (ncard_sdiff_singleton_lt_of_mem htS) fun i hi j hij => hu j ((hm i hi).trans hij)
    intro x y
    obtain ⟨p,hp⟩ := hc x y
    have he : S = insert t D := by ext i; simp [D]; grind
    rw [he]
    apply hp.extend mark_symm (by simp [D])
    intro v hv w hw
    by_cases h : v = w
    · rw [h]
    obtain ⟨U,hU,hut,huv,huw,hr⟩ := a.isStarSystem.polygon_of_pair hs hv.1 hw.1
      (hm v hv.2) (hm w hw.2) h
    have hU' := a.match_polygon b hs ht hc hu hU hut hr
    have hsub : U ⊆ insert t D := by
      intro i hi
      rcases (hr i hi).eq_or_lt with heq | hlt
      · exact .inl (hs.1 heq).symm
      · exact .inr (hu i hlt)
    exact hp.agree hU.2.2 hut hsub (mark_cut_common a b hs ht hU hU' x y)
      ⟨hv.1,huv⟩ ⟨hw.1,huw⟩

/-- All dual polygons are common. -/
theorem IsFacetGraph.common_polygons (a : IsFacetGraph G F d) (b : IsFacetGraph G J e)
    (hs : Shells G (stars F) r) (ht : Shells G (stars J) r) :
    regularPart G (stars F) 2 ⊆ regularPart G (stars J) 2 := by
  intro U hU
  obtain ⟨t,htU,hm⟩ := U.toFinite.exists_minimalFor r _ hU.2.1
  have hc := a.mark_cut_tail b hs ht univ (by simp)
  exact a.match_polygon b hs ht hc (t := t) (by simp) hU htU
    fun i hi => (le_total _ _).elim id (hm hi)

/-- Once all dual polygons agree, the local frames determine every star.
Shellings may be given separately for the two facet realizations. -/
theorem IsFacetGraph.eq_stars (a : IsFacetGraph G F d) (b : IsFacetGraph G J e)
    (hs : Shells G (stars F) r) {q : V → ℕ} (ht : Shells G (stars J) q) :
    stars F = stars J := by
  have ht' := hs.transfer a.isStarSystem b.isStarSystem ht
  have sub : stars F ⊆ stars J := by
    intro U hU
    obtain ⟨t,htU,hm⟩ := U.toFinite.exists_minimalFor r _ hU.1
    exact a.isStarSystem.of_common_two b.isStarSystem hs ht' hU htU
      (fun i hi => (le_total _ _).elim id (hm hi))
      (fun _ h _ => ((a.common_polygons b hs ht') h).1)
  refine sub.antisymm ?_
  intro T hT
  obtain ⟨v,hv⟩ := hT.1
  obtain ⟨U,hU,hvU,heq⟩ := a.isStarSystem.frame v (G.neighborSet v ∩ T) inter_subset_left
  exact b.isStarSystem.eq_of_frame (sub hU) hT ⟨hvU,hv⟩ heq ▸ hU

end TopComb.SphereReconstruction
