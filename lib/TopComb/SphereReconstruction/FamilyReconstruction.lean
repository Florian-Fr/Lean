module

public import TopComb.SphereReconstruction.FrameCuts
public import TopComb.SphereReconstruction.Restrictions
public import TopComb.SphereReconstruction.Counts

/-!
# Recognition of all compatible star-like systems

Section 5 of arXiv:2401.04220v2. The paired cuts recover every member
of each rank from 2 to d−1, in particular the member representing a
restriction face in Lemma 5.1. It suffices to have a unique sink on
each member for just one good orientation.
-/

@[expose] public section

open Set TopComb.Polytopes

namespace TopComb.SphereReconstruction

variable {V ι : Type*} [Finite V] {G : SimpleGraph V} {F : V → Finset ι}
  {P : ℕ → Set (Set V)} {d k : ℕ} {r : V → ℕ} {U T : Set V} {t : V}

/-- Lemma 4.5. The principal frames of a fixed good orientation
exhaust the members, each member having one such frame. -/
theorem StarLike.principal_frames (h : StarLike G F d P) (b : Compatible G d P)
    {O : V → V → Prop} (ho : Good G (stars F) O) (hk : 2 ≤ k) (hk' : k < d)
    (U : Set V) : U ∈ P k ↔ ∃! p ∈ principalFrames O k,
      U ∈ P k ∧ insert p.1 p.2 ⊆ U := by
  have hsys := b.system k hk hk'
  constructor
  · intro hu
    obtain ⟨v,hv,huniq⟩ := h O ho _ hk hk' U hu
    refine ⟨(v,G.neighborSet v ∩ U),⟨⟨ho.1.neighborSet_inter_subset hv,
      hsys.regular U hu v hv.1⟩,hu,insert_subset hv.1 inter_subset_right⟩,?_⟩
    rintro ⟨w,R⟩ ⟨⟨hw,hr⟩,_,hsub⟩
    change R ⊆ inNeighbors O w at hw
    change R.ncard = k at hr
    change insert w R ⊆ U at hsub
    have hwU := hsub (mem_insert w R)
    have he : R = G.neighborSet w ∩ U :=
      eq_of_subset_of_ncard_le (subset_inter (hw.trans (ho.1.inNeighbors_subset w))
        ((subset_insert _ _).trans hsub)) (by rw [hr,hsys.regular U hu w hwU])
    have hs : IsSink O U w := by
      refine ⟨hwU,fun z hz hwz => ho.1.asymm hwz (hw ?_)⟩
      exact he.symm.trans_subset (Set.Subset.refl _) ⟨(ho.1.adj_iff w z).mpr (.inl hwz),hz⟩
    exact Prod.ext (huniq _ hs) (he.trans
      (congrArg (fun q => G.neighborSet q ∩ U) (huniq _ hs)))
  · rintro ⟨p,⟨_,hu,_⟩,_⟩
    exact hu

theorem Compatible.cut_tail (b : Compatible G d P) (a : IsFacetGraph G F d)
    (hs : Shells G (stars F) r) (ht : Shells G (members d P) r) (hd : 3 ≤ d)
    (S : Set V) (hS : ∀ i ∈ S, ∀ j, r i < r j → j ∈ S) :
    ∀ Y ∈ P (d-1), ∀ x, IsCut G S (Mark F (label Y) x ()) := by
  induction S using WellFounded.induction (measure Set.ncard).wf with
  | h S ih =>
    rcases S.eq_empty_or_nonempty with he | hne
    · subst S
      exact fun _ _ _ => ⟨fun _ => False,fun _ h => h.elim⟩
    obtain ⟨t,htS,hmin⟩ := S.toFinite.exists_minimalFor r _ hne
    let D := S \ {t}
    have hm (i) (hi : i ∈ D) : r t < r i :=
      ((le_total _ _).elim id (hmin hi.1)).lt_of_ne (hs.1.ne (Ne.symm hi.2))
    have hu (i) (hi : r t < r i) : i ∈ D :=
      ⟨hS _ htS i hi,fun he => hi.ne (congrArg r (show i = t from he).symm)⟩
    have hc : ∀ Y ∈ P (d-1), ∀ x, IsCut G D (Mark F (label Y) x ()) :=
      ih D (ncard_sdiff_singleton_lt_of_mem htS) fun i hi j hij => hu j ((hm i hi).trans hij)
    intro Y hY x
    obtain ⟨p,hp⟩ := hc Y hY x
    have he : S = insert t D := by ext i; simp [D]; grind
    rw [he]
    apply hp.extend mark_symm (by simp [D])
    intro v hv w hw
    by_cases h : v = w
    · rw [h]
    obtain ⟨U,hU,hut,huv,huw,hr⟩ := a.isStarSystem.polygon_of_pair hs hv.1 hw.1
      (hm v hv.2) (hm w hw.2) h
    have hU' := b.match_polygon a hs ht hd hc hu hU hut hr
    have hsub : U ⊆ insert t D := by
      intro i hi
      rcases (hr i hi).eq_or_lt with heq | hlt
      · exact .inl (hs.1 heq).symm
      · exact .inr (hu i hlt)
    exact hp.agree hU.2.2 hut hsub (b.cut a hs hd hU hU' hY x)
      ⟨hv.1,huv⟩ ⟨hw.1,huw⟩

theorem Compatible.polygons (b : Compatible G d P) (a : IsFacetGraph G F d)
    (hs : Shells G (stars F) r) (ht : Shells G (members d P) r) (hd : 3 ≤ d) :
    regularPart G (stars F) 2 ⊆ P 2 := by
  intro U hU
  obtain ⟨t,htU,hm⟩ := U.toFinite.exists_minimalFor r _ hU.2.1
  have hc := b.cut_tail a hs ht hd univ (by simp)
  exact b.match_polygon a hs ht hd hc (t := t) (by simp) hU htU
    fun i hi => (le_total _ _).elim id (hm hi)

/-- The local frames propagate across edges using the common polygons. -/
theorem Compatible.recover (b : Compatible G d P) (a : IsFacetGraph G F d)
    (hs : Shells G (stars F) r) (ht : Shells G (members d P) r)
    (hk : 2 ≤ k) (hk' : k < d) (hU : U ∈ regularPart G (stars F) k) : U ∈ P k := by
  have hc := b.polygons a hs ht (by omega)
  obtain ⟨t,htu,hm⟩ := U.toFinite.exists_minimalFor r _ hU.2.1
  have hmin (i) (hi : i ∈ U) : r t ≤ r i := (le_total _ _).elim id (hm hi)
  obtain ⟨T,hT,htt,hf⟩ := b.frame hk hk' t _ inter_subset_left (hU.2.2 t htu)
  have hT' : T ∈ members d P := ⟨k,hk,hk',hT⟩
  have hm' (i) (hi : i ∈ T) : r t ≤ r i := by
    apply ht.le_of_sink hT' _ hi
    refine ⟨htt,fun j hj hjt => ?_⟩
    have hj' : j ∈ G.neighborSet t ∩ T := ⟨hjt.1,hj⟩
    rw [hf] at hj'
    exact hjt.2.not_ge (hmin j hj'.2)
  let C := {i ∈ T | G.neighborSet i ∩ U ⊆ T}
  have hC : U ⊆ C := by
    apply hs.closed hU.1 htu hmin (show t ∈ C from ⟨htt,hf.symm.trans_subset inter_subset_right⟩)
    rintro i ⟨hi,hiC⟩ j ⟨hij,hj⟩
    refine ⟨hiC.2 ⟨hij,hj⟩,?_⟩
    rintro z ⟨hjz,hz⟩
    by_cases hzi : z = i
    · exact hzi.symm ▸ hiC.1
    have hsub : ({z,i} : Set V) ⊆ G.neighborSet j :=
      insert_subset hjz (singleton_subset_iff.mpr (show G.Adj i j from hij).symm)
    obtain ⟨R,⟨hR,hr⟩,_⟩ := (a.isStarSystem.isFrameSystem 2).existsUnique j _
      hsub (ncard_pair hzi)
    have hjR := hr (mem_insert j _)
    have his : G.neighborSet j ∩ R ⊆ U := by
      have he := eq_of_subset_of_ncard_le (subset_inter hsub ((subset_insert _ _).trans hr))
        (by rw [ncard_pair hzi,hR.2.2 j hjR])
      exact he.symm.trans_subset (insert_subset hz (singleton_subset_iff.mpr hi))
    have hRU := a.isStarSystem.mono _ hR.1 _ hU.1 j ⟨hjR,hj⟩ his
    exact b.nested le_rfl hk hk' (hc hR) hT (v := i) ⟨hr (.inr (.inr rfl)),hiC.1⟩
      ((inter_subset_inter_right _ hRU).trans hiC.2) (hr (.inr (.inl rfl)))
  have hUT : U ⊆ T := fun i hi => (hC hi).1
  have hTU : T ⊆ U := by
    apply ht.closed hT' htt hm' htu
    rintro i ⟨hi,hi'⟩
    have he := eq_of_subset_of_ncard_le (inter_subset_inter_right (G.neighborSet i) hUT)
      (by rw [hU.2.2 i hi',(b.system k hk hk').regular T hT i hi])
    exact he.symm.trans_subset inter_subset_right
  exact hTU.antisymm hUT ▸ hT

/-- Every compatible star-like family agrees with the geometric family. -/
theorem Compatible.unique (b : Compatible G d P) (a : IsFacetGraph G F d)
    (hs : Shells G (stars F) r) (ht : StarLike G F d P)
    (hk : 2 ≤ k) (hk' : k < d) : P k = regularPart G (stars F) k := by
  have hsub : regularPart G (stars F) k ⊆ P k :=
    fun _ hU => b.recover a hs (ht.shells a hs) hk hk' hU
  refine Set.Subset.antisymm ?_ hsub
  intro T hT
  have s := b.system k hk hk'
  obtain ⟨v,hv⟩ := s.nonempty T hT
  have hr := s.regular T hT v hv
  obtain ⟨U,⟨hU,hu⟩,_⟩ := (a.isStarSystem.isFrameSystem k).existsUnique v _
    inter_subset_left hr
  have he := (s.existsUnique v _ inter_subset_left hr).unique
    ⟨hsub hU,hu⟩ ⟨hT,insert_subset hv inter_subset_right⟩
  exact he ▸ hU

/-- Lemma 5.1 of arXiv:2401.04220v2. In the ranks of Definition 4.6 the
candidate and true restriction stars agree at every shelling position. -/
theorem Compatible.eq_restriction (b : Compatible G d P) (a : IsFacetGraph G F d)
    (hs : Shells G (stars F) r) (ht : StarLike G F d P)
    (hk : 2 ≤ k) (hk' : k < d) (hU : U ∈ stars F) (hT : T ∈ P k)
    (hu : Restriction G r t U) (hv : Restriction G r t T) : U = T := by
  rw [b.unique a hs ht hk hk'] at hT
  exact a.isStarSystem.eq_of_frame hU hT.1 ⟨hu.1,hv.1⟩ (hu.2.trans hv.2.symm)

end TopComb.SphereReconstruction
