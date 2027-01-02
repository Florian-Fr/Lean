module

public import TopComb.BoundedIndependence.Chordal
public import TopComb.Leray.LewNumber
public import TopComb.Leray.ThetaIntersection

/-!
# Covers of a graph by co-chordal graphs

A graph is co-chordal if its complement is chordal. The co-chordal cover number of a graph `G` is
the least number of co-chordal subgraphs of `G` that contain all edges of `G`.

* `TopComb.isChordal_iff_forall_exists`: a graph is chordal if and only if every nonempty finite set
  `W` of vertices has an element whose neighbours in `W` form a clique;
* `TopComb.IsCochordal`, `TopComb.cochordalCoverNumber`;
* `TopComb.IsCochordal.thetaLE_one`: the theta-number of the independence complex of a co-chordal
  graph is at most `1`;
* `TopComb.thetaNumber_le_cochordalCoverNumber`: **the theta-number of the independence complex of
  `G` is at most the co-chordal cover number of `G`**;
* `TopComb.isCochordal_sup_of_isClique`: a criterion for co-chordality.

The subgraphs of a cover are taken on the vertex set of `G`; additional isolated vertices do not
change co-chordality.

## References

* G. Dirac, *On rigid circuit graphs*, Abh. Math. Sem. Univ. Hamburg 25 (1961), 71–76.
* D. Fulkerson, O. Gross, *Incidence matrices and interval graphs*, Pacific J. Math. 15 (1965),
  835–855.
* R. Woodroofe, *Matchings, coverings, and Castelnuovo–Mumford regularity*, J. Commut. Algebra 6
  (2014), 287–304.
* S. Selvaraja, *Collapsibility of Vietoris–Rips complexes of hypercube graphs in codimension two*,
  arXiv:2611.20820, Theorem 2.8 and Lemma 4.5.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain TopComb.Leray TopComb.MonomialIdeals

namespace TopComb

variable {V W : Type*} {G H : SimpleGraph V}

/-- **Simplicial vertices characterize chordal graphs** (Dirac; Fulkerson and Gross): `G` is chordal
if and only if every nonempty finite set `W` of vertices has an element whose neighbours in `W` form
a clique. -/
theorem isChordal_iff_forall_exists :
    IsChordal G ↔ ∀ W : Finset V, W.Nonempty → ∃ z ∈ W, G.IsClique {x | x ∈ W ∧ G.Adj z x} := by
  classical
  refine ⟨fun h W hW => BoundedIndependence.exists_isClique_filter_adj h hW, fun h n hn => ⟨fun e =>
    ?_⟩⟩
  have hn0 : 0 < n := by omega
  obtain ⟨z, hz, hc⟩ := h (univ.image e) ⟨e ⟨0, hn0⟩, mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 hz
  let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ hn0⟩
  let k : Fin n := ⟨(i.1 + (n - 1)) % n, Nat.mod_lt _ hn0⟩
  have hi := i.2
  have hj : i.1 + 1 = n ∧ j.1 = 0 ∨ i.1 + 1 < n ∧ j.1 = i.1 + 1 := by
    by_cases h : i.1 + 1 = n
    · exact .inl ⟨h, by simp [j, h]⟩
    · exact .inr ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩
  have hk : i.1 = 0 ∧ k.1 = n - 1 ∨ 0 < i.1 ∧ k.1 = i.1 - 1 := by
    by_cases h : i.1 = 0
    · refine .inl ⟨h, ?_⟩
      simp only [k, h, zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · have : i.1 + (n - 1) = i.1 - 1 + n := by omega
      refine .inr ⟨by omega, ?_⟩
      simp only [k, this, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have h1 : (SimpleGraph.cycleGraph n).Adj i j := by
    rw [cycleGraph_adj_iff_val (by omega)]
    omega
  have h2 : (SimpleGraph.cycleGraph n).Adj i k := by
    rw [cycleGraph_adj_iff_val (by omega)]
    omega
  have hjk : j ≠ k := fun he => by
    have := congrArg Fin.val he
    omega
  have h3 := hc ⟨mem_image_of_mem _ (mem_univ _), e.map_adj_iff.2 h1⟩
    ⟨mem_image_of_mem _ (mem_univ _), e.map_adj_iff.2 h2⟩ (e.injective.ne hjk)
  have h4 := (cycleGraph_adj_iff_val (by omega) _ _).1 (e.map_adj_iff.1 h3)
  omega

/-- A graph is **co-chordal** if its complement is chordal. -/
def IsCochordal (G : SimpleGraph V) : Prop := IsChordal Gᶜ

/-- Co-chordal graphs: every nonempty finite set `W` of vertices has an element `z` such that the
elements of `W` that are not adjacent to `z` form an independent set. -/
theorem isCochordal_iff : IsCochordal G ↔ ∀ W : Finset V, W.Nonempty →
    ∃ z ∈ W, ∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj z x → ¬ G.Adj z y → ¬ G.Adj x y := by
  rw [IsCochordal, isChordal_iff_forall_exists]
  refine forall₂_congr fun W _ => exists_congr fun z => and_congr_right fun _ =>
    ⟨fun h x hx y hy h1 h2 hxy => ?_, fun h x hx y hy hxy => ?_⟩
  · have hzx : z ≠ x := fun he => h2 (he ▸ hxy)
    have hzy : z ≠ y := fun he => h1 (he ▸ hxy.symm)
    exact (h ⟨hx, hzx, h1⟩ ⟨hy, hzy, h2⟩ hxy.ne).2 hxy
  · exact ⟨hxy, h x hx.1 y hy.1 hx.2.2 hy.2.2⟩

/-- Induced subgraphs, and more generally pullbacks, of co-chordal graphs are co-chordal. -/
theorem IsCochordal.comap (h : IsCochordal G) (f : W → V) : IsCochordal (G.comap f) := by
  classical
  refine isCochordal_iff.2 fun U hU => ?_
  obtain ⟨z, hz, h1⟩ := isCochordal_iff.1 h (U.image f) (hU.image f)
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
  exact ⟨w, hw, fun x hx y hy => h1 _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy)⟩

/-- A graph with at most the edge `{u, v}` is co-chordal. -/
theorem isCochordal_of_forall_adj_eq {u v : V} (h : ∀ x y, G.Adj x y → s(x, y) = s(u, v)) :
    IsCochordal G := by
  refine isCochordal_iff.2 fun U hU => ?_
  by_cases hu : u ∈ U
  · refine ⟨u, hu, fun x _ y _ h1 h2 hxy => ?_⟩
    rcases Sym2.eq_iff.1 (h x y hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2 hxy
    · exact h1 hxy.symm
  · obtain ⟨z, hz⟩ := hU
    refine ⟨z, hz, fun x hx y hy _ _ hxy => ?_⟩
    rcases Sym2.eq_iff.1 (h x y hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hu hx
    · exact hu hy

/-- A graph whose edges all meet a clique `A` is co-chordal: its complement is a split graph. -/
theorem isCochordal_of_forall_adj_mem {A : Set V} (hA : G.IsClique A)
    (h : ∀ x y, G.Adj x y → x ∈ A ∨ y ∈ A) : IsCochordal G := by
  refine isCochordal_iff.2 fun W hW => ?_
  by_cases hz : ∃ z ∈ W, z ∈ A
  · obtain ⟨z, hzW, hz⟩ := hz
    refine ⟨z, hzW, fun x _ y _ hx hy hxy => ?_⟩
    rcases h x y hxy with hxA | hyA
    · exact hx (hA hz hxA fun e => hy (e ▸ hxy))
    · exact hy (hA hz hyA fun e => hx (e ▸ hxy.symm))
  · push Not at hz
    obtain ⟨z, hzW⟩ := hW
    exact ⟨z, hzW, fun x hx y hy _ _ hxy => (h x y hxy).elim (hz x hx) (hz y hy)⟩

/-- If `G` is co-chordal, the graph of the edges of `G` with both ends in the set `Y` is co-chordal.
-/
theorem IsCochordal.restrict (h : IsCochordal G) {Y : Set V}
    (hH : ∀ x y, H.Adj x y ↔ G.Adj x y ∧ x ∈ Y ∧ y ∈ Y) : IsCochordal H := by
  classical
  refine isCochordal_iff.2 fun W hW => ?_
  by_cases hY : (W.filter (· ∈ Y)).Nonempty
  · obtain ⟨z, hz, h1⟩ := isCochordal_iff.1 h _ hY
    rw [mem_filter] at hz
    refine ⟨z, hz.1, fun x hx y hy hzx hzy hxy => ?_⟩
    obtain ⟨h2, h3, h4⟩ := (hH x y).1 hxy
    exact h1 x (mem_filter.2 ⟨hx, h3⟩) y (mem_filter.2 ⟨hy, h4⟩)
      (fun h5 => hzx ((hH z x).2 ⟨h5, hz.2, h3⟩)) (fun h5 => hzy ((hH z y).2 ⟨h5, hz.2, h4⟩)) h2
  · obtain ⟨z, hzW⟩ := hW
    refine ⟨z, hzW, fun x hx y _ _ _ hxy => hY ⟨x, mem_filter.2 ⟨hx, ((hH x y).1 hxy).2.1⟩⟩⟩

/-- **A criterion for co-chordality** (Lemma 4.5 of arXiv:2611.20820). Let `K` be a clique of `G`,
and let `F` be a graph that is co-chordal on the vertices outside `K`. If for all `c ∈ K` and every
edge `xy` of `F` the vertex `c` is adjacent in `G` to `x` or to `y`, then the graph with the edges
of `F` and all edges of `G` that meet `K` is co-chordal. -/
theorem isCochordal_sup_of_isClique {K : Set V} (hK : G.IsClique K) {F P : SimpleGraph V}
    (hF : IsCochordal (F.induce Kᶜ))
    (h : ∀ c ∈ K, ∀ x y, F.Adj x y → G.Adj c x ∨ G.Adj c y)
    (hP : ∀ x y, P.Adj x y ↔ F.Adj x y ∨ G.Adj x y ∧ (x ∈ K ∨ y ∈ K)) : IsCochordal P := by
  classical
  refine isCochordal_iff.2 fun U hU => ?_
  by_cases hUK : ∃ c ∈ U, c ∈ K
  · obtain ⟨c, hcU, hcK⟩ := hUK
    refine ⟨c, hcU, fun x _ y _ h1 h2 hxy => ?_⟩
    rw [hP] at h1 h2
    push Not at h1 h2
    have h1' : ¬ G.Adj c x := fun hc => (h1.2 hc).1 hcK
    have h2' : ¬ G.Adj c y := fun hc => (h2.2 hc).1 hcK
    rcases (hP x y).1 hxy with hF | ⟨hG, hx | hy⟩
    · exact (h c hcK x y hF).elim h1' h2'
    · rcases eq_or_ne c x with rfl | hne
      · exact h2' hG
      · exact h1' (hK hcK hx hne)
    · rcases eq_or_ne c y with rfl | hne
      · exact h1' hG.symm
      · exact h2' (hK hcK hy hne)
  · push Not at hUK
    obtain ⟨u, hu⟩ := hU
    obtain ⟨z, hz, h1⟩ := isCochordal_iff.1 hF (U.subtype (· ∈ Kᶜ))
      ⟨⟨u, hUK u hu⟩, mem_subtype.2 hu⟩
    refine ⟨z.1, mem_subtype.1 hz, fun x hx y hy h2 h3 hxy => ?_⟩
    have h4 : ∀ x ∈ U, ∀ y ∈ U, P.Adj x y → F.Adj x y := fun x hx y hy hxy =>
      ((hP x y).1 hxy).resolve_right fun hc => hc.2.elim (hUK x hx) (hUK y hy)
    exact h1 ⟨x, hUK x hx⟩ (mem_subtype.2 hx) ⟨y, hUK y hy⟩ (mem_subtype.2 hy)
      (fun hc => h2 ((hP _ _).2 (.inl hc))) (fun hc => h3 ((hP _ _).2 (.inl hc))) (h4 x hx y hy hxy)

/-! ### The independence complex of a co-chordal graph -/

/-- **Co-chordal graphs** have independence complexes with theta-number at most `1`
(Bıyıkoğlu–Civan). -/
theorem IsCochordal.thetaLE_one [DecidableEq V] [Finite V] (h : IsCochordal G) :
    ThetaLE 1 (independentFaces G) := by
  have := Fintype.ofFinite V
  suffices key : ∀ W : Finset V, ThetaLE 1 (induced (independentFaces G) W) by
    convert key univ using 1
    ext s
    simp [mem_induced]
  intro W
  induction W using Finset.strongInduction with
  | H W ih =>
  have hlow : IsLowerSet (induced (independentFaces G) W) :=
    fun _ _ hba ha => ⟨isLowerSet_independentFaces G hba ha.1, hba.trans ha.2⟩
  rcases W.eq_empty_or_nonempty with rfl | hW
  · convert ThetaLE.simplex 1 (∅ : Finset V) using 1
    ext s
    rw [mem_induced]
    exact ⟨fun h => h.2, fun h => ⟨subset_empty.1 h ▸ empty_mem_independentFaces G, h⟩⟩
  obtain ⟨z, hz, hz'⟩ := isCochordal_iff.1 h W hW
  refine .of_vertex hlow (v := z) ⟨?_, singleton_subset_iff.2 hz⟩ le_rfl ?_
    (k := 0) ?_
  · exact (mem_independentFaces G).2 (by simp)
  · convert ih (W.erase z) (erase_ssubset hz) using 1
    ext s
    simp only [mem_vertexDeletion, mem_induced, subset_erase, and_assoc]
  · classical
    convert ThetaLE.simplex 0 (W.filter fun x => x ≠ z ∧ ¬ G.Adj z x) using 1
    ext s
    simp only [mem_link, mem_induced, disjoint_singleton_right, Set.mem_ofPred_eq, union_subset_iff,
      singleton_subset_iff, hz, and_true, mem_independentFaces, mem_union, mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩ x hx
      exact mem_filter.2 ⟨h3 hx, fun he => h1 (he ▸ hx), h2 z (.inr rfl) x (.inl hx)⟩
    · intro hs
      refine ⟨fun hzs => (mem_filter.1 (hs hzs)).2.1 rfl, ?_, fun x hx => (mem_filter.1 (hs hx)).1⟩
      rintro x (hx | rfl) y (hy | rfl)
      · have h1 := mem_filter.1 (hs hx)
        have h2 := mem_filter.1 (hs hy)
        exact hz' x h1.1 y h2.1 h1.2.2 h2.2.2
      · exact fun hc => (mem_filter.1 (hs hx)).2.2 hc.symm
      · exact (mem_filter.1 (hs hy)).2.2
      · exact G.irrefl

/-! ### The co-chordal cover number -/

/-- The family `H` consists of co-chordal subgraphs of `G` that contain all edges of `G`. -/
structure IsCochordalCover {ι : Type*} (G : SimpleGraph V) (H : ι → SimpleGraph V) : Prop where
  /-- The members are subgraphs. -/
  le : ∀ i, H i ≤ G
  /-- The members are co-chordal. -/
  cochordal : ∀ i, IsCochordal (H i)
  /-- Every edge belongs to a member. -/
  cover : ∀ x y, G.Adj x y → ∃ i, (H i).Adj x y

/-- The **co-chordal cover number** of `G`: the least number of co-chordal subgraphs of `G` that
contain all edges of `G`. -/
def cochordalCoverNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (c : ℕ) (_ : ∃ H : Fin c → SimpleGraph V, IsCochordalCover G H), (c : ℕ∞)

theorem IsCochordalCover.cochordalCoverNumber_le {ι : Type*} [Fintype ι] {H : ι → SimpleGraph V}
    (h : IsCochordalCover G H) : cochordalCoverNumber G ≤ Fintype.card ι := by
  refine iInf₂_le (Fintype.card ι) ⟨H ∘ (Fintype.equivFin ι).symm, fun i => h.le _,
    fun i => h.cochordal _, fun x y hxy => ?_⟩
  obtain ⟨i, hi⟩ := h.cover x y hxy
  exact ⟨Fintype.equivFin ι i, by simpa using hi⟩

/-- The restriction of a cover to an induced subgraph. -/
theorem IsCochordalCover.comap {ι : Type*} {H : ι → SimpleGraph V} (h : IsCochordalCover G H)
    (f : W → V) :
    IsCochordalCover (G.comap f) fun i => (H i).comap f :=
  ⟨fun i _ _ hxy => h.le i hxy, fun i => (h.cochordal i).comap f,
    fun _ _ hxy => h.cover _ _ hxy⟩

/-- An induced subgraph does not have a larger co-chordal cover number. -/
theorem cochordalCoverNumber_comap_le (G : SimpleGraph V) (f : W → V) :
    cochordalCoverNumber (G.comap f) ≤ cochordalCoverNumber G :=
  le_iInf₂ fun _ ⟨_, hH⟩ => iInf₂_le _ ⟨_, hH.comap f⟩

/-- A subset is independent in `G` if and only if it is independent in all members of a cover. -/
theorem IsCochordalCover.independentFaces_eq {ι : Type*} {H : ι → SimpleGraph V}
    (h : IsCochordalCover G H) : independentFaces G = ⋂ i, independentFaces (H i) := by
  ext s
  simp only [Set.mem_iInter, mem_independentFaces]
  refine ⟨fun hs i x hx y hy hxy => hs x hx y hy (h.le i hxy), fun hs x hx y hy hxy => ?_⟩
  obtain ⟨i, hi⟩ := h.cover x y hxy
  exact hs i x hx y hy hi

/-- **The theta-number and co-chordal covers** (Theorem 2.8 of arXiv:2611.20820): the theta-number
of the independence complex of a finite graph `G` is at most the co-chordal cover number of `G`. -/
theorem thetaNumber_le_cochordalCoverNumber [DecidableEq V] [Finite V] (G : SimpleGraph V) :
    thetaNumber (independentFaces G) ≤ cochordalCoverNumber G := by
  have := Fintype.ofFinite V
  refine le_iInf₂ fun c ⟨H, hH⟩ => ?_
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have h1 : independentFaces G = {ρ | ρ ⊆ univ} := by
      ext s
      refine ⟨fun _ => subset_univ s, fun _ => (mem_independentFaces G).2 fun _ _ _ _ hxy => ?_⟩
      exact (hH.cover _ _ hxy).choose.elim0
    rw [h1, thetaNumber_simplex]
    exact bot_le
  · have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
    rw [hH.independentFaces_eq]
    refine (thetaNumber_iInter_le_sum _ fun i => isLowerSet_independentFaces _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (thetaNumber_le_iff (d := 1)).2
      (hH.cochordal i).thetaLE_one).trans ?_
    simp

end TopComb
