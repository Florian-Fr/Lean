module

public import TopComb.GrunbaumColoring.JoinedRotationSystems

/-!
# The genus and the faces of a join

* `TopComb.GrunbaumColoring.IsVertexJoin.hasGenus`: if `K` and `L` are embedded in the orientable
  surfaces of genera `g` and `g'`, then the join is embedded in the surface of genus `g + g'`.
* `TopComb.GrunbaumColoring.IsVertexJoin.facesAreCycles`,
  `TopComb.GrunbaumColoring.IsVertexJoin.facesShareAtMostOneEdge`: each face of the join is bounded
  by a cycle, and two faces have at most one common edge, if this holds for `K` and `L` and if two
  faces of `L` at `z'` with no common edge at `z'` have no common edge.

The statements for cyclic orders and for star products are in
`TopComb.GrunbaumColoring.PolyhedralJoins`.

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Lemma 1.
-/

@[expose] public section

open Equiv.Perm

namespace TopComb.GrunbaumColoring

variable {V W U : Type*}

/-- Two different faces at the vertex `z` that have no common edge at `z` have no common edge. -/
def RotationSystem.FacesMeetOnlyAt {L : SimpleGraph W} (S : RotationSystem L) (z : W) : Prop :=
  ∀ F F' : S.Face, F ≠ F' → z ∈ S.faceVertices F → z ∈ S.faceVertices F' →
    (∀ e ∈ S.faceEdges F ∩ S.faceEdges F', z ∉ e) → S.faceEdges F ∩ S.faceEdges F' = ∅

/-- In a cubic graph two different faces at a vertex have a common edge at this vertex. -/
theorem RotationSystem.facesMeetOnlyAt_of_isCubic [Finite W] {L : SimpleGraph W}
    (hL : IsCubic L) (S : RotationSystem L) (z : W) : S.FacesMeetOnlyAt z := by
  intro F F' hF hz hz' h
  obtain ⟨e, he, hze⟩ := exists_common_edge hL hF ⟨hz, hz'⟩
  exact absurd hze (h e he)

/-- Each face has a dart that does not start at a given vertex. -/
theorem RotationSystem.exists_fst_ne {G : SimpleGraph V} (Q : RotationSystem G) (x : V)
    (F : Q.Face) : ∃ d : G.Dart, d.fst ≠ x ∧ Q.face d = F := by
  obtain ⟨d, rfl⟩ := exists_face_eq F
  by_cases h1 : d.fst = x
  · refine ⟨Q.facePerm d, ?_, face_facePerm d⟩
    rw [Q.fst_facePerm, ← h1]
    exact d.snd_ne_fst
  · exact ⟨d, h1, rfl⟩

/-- The darts that start at a given vertex correspond to its neighbours. -/
theorem card_dart_eq_add [Finite V] (G : SimpleGraph V) (x : V) :
    Nat.card G.Dart = Nat.card {d : G.Dart // d.fst ≠ x} + (G.neighborSet x).ncard := by
  classical
  have e : {d : G.Dart // d.fst = x} ≃ G.neighborSet x :=
    { toFun := fun d => ⟨d.1.snd, by have := d.1.adj; rwa [d.2] at this⟩
      invFun := fun w => ⟨⟨(x, w), w.2⟩, rfl⟩
      left_inv := by rintro ⟨⟨⟨y, w⟩, hw⟩, rfl⟩; rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr (Equiv.sumCompl fun d : G.Dart => d.fst = x), Nat.card_sum,
    Nat.card_congr e, Nat.card_coe_set_eq, add_comm]

namespace IsVertexJoin

variable {K : SimpleGraph V} {z : V} {L : SimpleGraph W} {z' : W} {p : V → W} {q : W → V}
  {D : SimpleGraph U} {i : V → U} {j : W → U} {h : IsVertexJoin K z L z' p q D i j}
  {R : RotationSystem K} {S : RotationSystem L} [Finite W]
  (hr : h.ReversesOrder R S) (hR : R.FacesAreCycles) (hS : S.FacesAreCycles)

include hr hS

/-- The face on the other side of a dart of the join. -/
theorem exists_dartI_symm (d : K.Dart) (hd : d.fst ≠ z) : ∃ d', ∃ hd' : d'.fst ≠ z,
    (h.rotationSystem R S).SameFace (h.dartI d hd).symm (h.dartI d' hd') ∧
      R.SameFace d.symm d' := by
  by_cases h1 : d.snd = z
  · obtain ⟨x, hx, rfl⟩ := eq_dartTo h1
    obtain ⟨x', hx', h2⟩ := exists_dartTo_facePerm R hx
    refine ⟨dartTo hx', hx'.ne', ?_, ?_⟩
    · rw [h.symm_dartI_dartTo]
      exact (hr.sameFace_dartTo_next hS hx' hx h2).1.symm
    · rw [← h2]
      exact (SameCycle.refl _ _).apply_left
  · refine ⟨d.symm, h1, ?_, SameCycle.refl _ _⟩
    rw [h.symm_dartI_of_ne d hd h1]
    exact SameCycle.refl _ _

variable [Finite V]

theorem sameFace_symm_symm_iff {d d' : K.Dart} (hd : d.fst ≠ z) (hd' : d'.fst ≠ z) :
    (h.rotationSystem R S).SameFace (h.dartI d hd).symm (h.dartI d' hd').symm ↔
      R.SameFace d.symm d'.symm := by
  obtain ⟨e, he, h1, h2⟩ := exists_dartI_symm hr hS d hd
  obtain ⟨e', he', h1', h2'⟩ := exists_dartI_symm hr hS d' hd'
  have h3 := hr.sameFace_dartI_iff hS he he'
  exact ⟨fun h4 => (h2.trans (h3.1 ((h1.symm.trans h4).trans h1'))).trans h2'.symm,
    fun h4 => (h1.trans (h3.2 ((h2.symm.trans h4).trans h2'))).trans h1'.symm⟩

theorem sameFace_symm_iff {d d' : K.Dart} (hd : d.fst ≠ z) (hd' : d'.fst ≠ z) :
    (h.rotationSystem R S).SameFace (h.dartI d hd) (h.dartI d' hd').symm ↔
      R.SameFace d d'.symm := by
  obtain ⟨e', he', h1', h2'⟩ := exists_dartI_symm hr hS d' hd'
  have h3 := hr.sameFace_dartI_iff hS hd he'
  exact ⟨fun h4 => (h3.1 (h4.trans h1')).trans h2'.symm,
    fun h4 => (h3.2 (h4.trans h2')).trans h1'.symm⟩

include hR

/-- Each face of the join is bounded by a cycle. -/
theorem facesAreCycles : (h.rotationSystem R S).FacesAreCycles := by
  constructor
  · intro g g' h1 h2
    rcases h.dart_cases g with ⟨d, hd, rfl⟩ | ⟨e, he, rfl⟩ <;>
      rcases h.dart_cases g' with ⟨d', hd', rfl⟩ | ⟨e', he', rfl⟩
    · obtain rfl := hR.1 d d' ((hr.sameFace_dartI_iff hS hd hd').1 h1) (h.inj_i _ _ hd hd' h2)
      rfl
    · exact absurd h2 (h.disjoint _ _ hd he')
    · exact absurd h2.symm (h.disjoint _ _ hd' he)
    · obtain rfl := hS.1 e e' ((hr.sameFace_dartJ_iff hR he he').1 h1) (h.inj_j _ _ he he' h2)
      rfl
  · intro g h1
    rcases h.dart_cases g with ⟨d, hd, rfl⟩ | ⟨e, he, rfl⟩
    · exact hR.2 d ((sameFace_symm_iff hr hS hd hd).1 h1)
    · rw [← h.rotationSystem_symm] at h1
      exact hS.2 e ((sameFace_symm_iff hr.symm hR he he).1 h1)

private theorem share_dartI (hR' : R.FacesShareAtMostOneEdge) {d d' : K.Dart} (hd : d.fst ≠ z)
    (hd' : d'.fst ≠ z)
    (h1 : (h.rotationSystem R S).SameFace (h.dartI d hd) (h.dartI d' hd'))
    (h2 : (h.rotationSystem R S).SameFace (h.dartI d hd).symm (h.dartI d' hd').symm) :
    h.dartI d hd = h.dartI d' hd' := by
  rw [hR.shareAtMostOneEdge_iff] at hR'
  obtain rfl := hR' d d' ((hr.sameFace_dartI_iff hS hd hd').1 h1)
    ((sameFace_symm_symm_iff hr hS hd hd').1 h2)
  rfl

/-- A dart of `K` and a dart of `L` do not separate the same pair of faces of the join, unless they
belong to the same edge between the two sides. -/
private theorem share_mixed (hR' : R.FacesShareAtMostOneEdge) (hS' : S.FacesShareAtMostOneEdge)
    (hz : S.FacesMeetOnlyAt z') {d : K.Dart} {e : L.Dart} (hd : d.fst ≠ z) (he : e.fst ≠ z')
    (h1 : (h.rotationSystem R S).SameFace (h.dartI d hd) (h.dartJ e he))
    (h2 : (h.rotationSystem R S).SameFace (h.dartI d hd).symm (h.dartJ e he).symm) : False := by
  -- an edge between the two sides, as a dart of the other graph
  have key : ∀ e he, e.snd = z' → ∃ d', ∃ hd' : d'.fst ≠ z, d'.snd = z ∧
      (h.dartJ e he) = (h.dartI d' hd').symm := by
    intro e he h3
    obtain ⟨y, hy, rfl⟩ := eq_dartTo h3
    exact ⟨dartTo (h.map_q y hy).1, (h.map_q y hy).1.ne', rfl, by
      have h4 := congrArg SimpleGraph.Dart.symm (h.symm.symm_dartI_dartTo hy)
      rw [SimpleGraph.Dart.symm_symm] at h4
      exact h4⟩
  by_cases h3 : e.snd = z'
  · obtain ⟨d', hd', h4, h5⟩ := key e he h3
    rw [h5] at h1 h2
    rw [SimpleGraph.Dart.symm_symm] at h2
    have h6 := (sameFace_symm_iff hr hS hd hd').1 h1
    have h7 := (sameFace_symm_iff hr hS hd' hd).1 h2.symm
    have h8 := hR.shareAtMostOneEdge_iff.1 hR' d d'.symm h6 (by
      rw [SimpleGraph.Dart.symm_symm]; exact h7.symm)
    rw [h8] at hd
    exact hd h4
  by_cases h4 : d.snd = z
  · obtain ⟨x, hx, rfl⟩ := eq_dartTo h4
    have h5 := h.symm_dartI_of_ne (d := dartTo hx) hx.ne'
    rw [h.symm_dartI_dartTo] at h2
    have h6 := h.symm.symm_dartI_of_ne e he h3
    have h7 : (h.dartJ e he).symm = h.dartJ e.symm h3 := h6
    rw [h7] at h2
    have h8 := (hr.sameFace_dartJ_iff hR _ _).1 h2
    have h9 : h.dartI (dartTo hx) hx.ne' =
        (h.dartJ (dartTo (h.map_p x hx).1) (h.map_p x hx).1.ne').symm := by
      rw [← h.symm_dartI_dartTo, SimpleGraph.Dart.symm_symm]
    rw [h9, ← h.rotationSystem_symm] at h1
    have h10 := (sameFace_symm_iff hr.symm hR he (h.map_p x hx).1.ne').1 h1.symm
    have h11 := hS.shareAtMostOneEdge_iff.1 hS' _ _ h8 (by
      rw [SimpleGraph.Dart.symm_symm]; exact h10.symm)
    have h12 : z' = e.fst := congrArg (fun d => d.snd) h11
    exact he h12.symm
  -- both edges are inside their sides
  obtain ⟨x, hx, -, h5⟩ := (hr.sameFace_dartI_dartJ_iff hS hR hd he).1 h1
  have h6 : (h.dartJ e he).symm = h.dartJ e.symm h3 := h.symm.symm_dartI_of_ne e he h3
  rw [h6, h.symm_dartI_of_ne d hd h4] at h2
  obtain ⟨x', hx', -, h7⟩ := (hr.sameFace_dartI_dartJ_iff hS hR _ _).1 h2
  have h8 : S.face e ≠ S.face e.symm := fun h8 => hS.2 e (RotationSystem.face_eq_iff.1 h8)
  have h9 : e.edge ∈ S.faceEdges (S.face e) ∩ S.faceEdges (S.face e.symm) :=
    ⟨RotationSystem.mem_faceEdges.2 (.inl rfl), RotationSystem.mem_faceEdges.2 (.inr rfl)⟩
  have h10 := hz _ _ h8 ⟨_, RotationSystem.face_eq_iff.2 h5.symm, rfl⟩
    ⟨_, RotationSystem.face_eq_iff.2 h7.symm, rfl⟩ fun e' he' hze => by
      rw [hS' _ _ h8 he' h9] at hze
      rcases Sym2.mem_iff.1 hze with h10 | h10
      · exact he h10.symm
      · exact h3 h10.symm
  rw [h10] at h9
  exact h9

/-- Two faces of the join have at most one common edge. -/
theorem facesShareAtMostOneEdge (hR' : R.FacesShareAtMostOneEdge)
    (hS' : S.FacesShareAtMostOneEdge) (hz : S.FacesMeetOnlyAt z') :
    (h.rotationSystem R S).FacesShareAtMostOneEdge := by
  rw [(facesAreCycles hr hR hS).shareAtMostOneEdge_iff]
  intro g g' h1 h2
  rcases h.dart_cases g with ⟨d, hd, rfl⟩ | ⟨e, he, rfl⟩ <;>
    rcases h.dart_cases g' with ⟨d', hd', rfl⟩ | ⟨e', he', rfl⟩
  · exact share_dartI hr hR hS hR' hd hd' h1 h2
  · exact (share_mixed hr hR hS hR' hS' hz hd he' h1 h2).elim
  · exact (share_mixed hr hR hS hR' hS' hz hd' he h1.symm h2.symm).elim
  · rw [← h.rotationSystem_symm] at h1 h2
    exact share_dartI hr.symm hS hR hS' he he' h1 h2

/-! ### The genus -/

omit hR hS hr [Finite V] in
/-- The numbers of darts. -/
theorem card_dart (h : IsVertexJoin K z L z' p q D i j) [Finite V] :
    Nat.card D.Dart + 2 * (K.neighborSet z).ncard = Nat.card K.Dart + Nat.card L.Dart := by
  classical
  have h1 : (K.neighborSet z).ncard = (L.neighborSet z').ncard := by
    have h2 : L.neighborSet z' = p '' K.neighborSet z := by
      ext y
      exact ⟨fun hy => ⟨q y, (h.map_q y hy).1, (h.map_q y hy).2⟩, by
        rintro ⟨x, hx, rfl⟩; exact (h.map_p x hx).1⟩
    rw [h2, Set.InjOn.ncard_image fun x hx x' hx' he => by
      rw [← (h.map_p x hx).2, he, (h.map_p x' hx').2]]
  rw [← Nat.card_congr h.dartSumEquiv, Nat.card_sum, card_dart_eq_add K z,
    card_dart_eq_add L z', ← h1]
  omega

/-- The faces at `z` merge in pairs with the faces at `z'`. -/
theorem card_face : Nat.card (h.rotationSystem R S).Face + (K.neighborSet z).ncard =
    Nat.card R.Face + Nat.card S.Face := by
  classical
  have := h.finite
  let T := h.rotationSystem R S
  have : Finite T.Face := Quotient.finite _
  choose a ha ha' using R.exists_fst_ne z
  choose b hb hb' using S.exists_fst_ne z'
  let α : R.Face → T.Face := fun F => T.face (h.dartI (a F) (ha F))
  let β : S.Face → T.Face := fun F => T.face (h.dartJ (b F) (hb F))
  have hα : Function.Injective α := fun F F' h1 => by
    rw [← ha' F, ← ha' F', RotationSystem.face_eq_iff]
    exact (hr.sameFace_dartI_iff hS _ _).1 (RotationSystem.face_eq_iff.1 h1)
  have hβ : Function.Injective β := fun F F' h1 => by
    rw [← hb' F, ← hb' F', RotationSystem.face_eq_iff]
    exact (hr.sameFace_dartJ_iff hR _ _).1 (RotationSystem.face_eq_iff.1 h1)
  have hα' : ∀ d hd, T.face (h.dartI d hd) = α (R.face d) := fun d hd =>
    RotationSystem.face_eq_iff.2 ((hr.sameFace_dartI_iff hS _ _).2
      (RotationSystem.face_eq_iff.1 (ha' _).symm))
  have hβ' : ∀ d hd, T.face (h.dartJ d hd) = β (S.face d) := fun d hd =>
    RotationSystem.face_eq_iff.2 ((hr.sameFace_dartJ_iff hR _ _).2
      (RotationSystem.face_eq_iff.1 (hb' _).symm))
  let γ : K.neighborSet z → T.Face := fun x =>
    T.face (h.dartI (dartTo x.2) (SimpleGraph.Adj.ne' x.2))
  have hγ : Function.Injective γ := by
    intro x x' h1
    have h2 := (hr.sameFace_dartI_iff hS _ _).1 (RotationSystem.face_eq_iff.1 h1)
    have h3 := R.facePerm.injective (hR.1 (R.facePerm (dartTo x.2)) (R.facePerm (dartTo x'.2))
      (h2.apply_left.apply_right) (by rw [R.fst_facePerm, R.fst_facePerm]; rfl))
    exact Subtype.ext (congrArg (fun d => d.fst) h3)
  have h1 : Set.range α ∪ Set.range β = Set.univ := Set.eq_univ_of_forall fun F => by
    obtain ⟨g, rfl⟩ := RotationSystem.exists_face_eq F
    rcases h.dart_cases g with ⟨d, hd, rfl⟩ | ⟨e, he, rfl⟩
    · exact .inl ⟨_, (hα' d hd).symm⟩
    · exact .inr ⟨_, (hβ' e he).symm⟩
  have h2 : Set.range α ∩ Set.range β = Set.range γ := by
    ext F
    constructor
    · rintro ⟨⟨F₁, rfl⟩, F₂, h3⟩
      obtain ⟨x, hx, h4, -⟩ := (hr.sameFace_dartI_dartJ_iff hS hR _ _).1
        (RotationSystem.face_eq_iff.1 h3.symm)
      exact ⟨⟨x, hx⟩, RotationSystem.face_eq_iff.2 ((hr.sameFace_dartI_iff hS _ _).2 h4.symm)⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      refine ⟨⟨_, (hα' _ _).symm⟩, ?_⟩
      obtain ⟨x', hx', h3⟩ := exists_facePerm_dartTo R hx
      exact ⟨_, (hβ' _ _).symm.trans
        (RotationSystem.face_eq_iff.2 (hr.sameFace_dartTo_next hS hx hx' h3).1.symm)⟩
  have h3 := Set.ncard_union_add_ncard_inter (Set.range α) (Set.range β)
  rw [h1, h2, Set.ncard_univ, ← Set.image_univ, ← Set.image_univ, ← Set.image_univ,
    Set.ncard_image_of_injective _ hα, Set.ncard_image_of_injective _ hβ,
    Set.ncard_image_of_injective _ hγ, Set.ncard_univ, Set.ncard_univ, Set.ncard_univ,
    Nat.card_coe_set_eq] at h3
  exact h3

/-- **The Euler characteristic of the join.** -/
theorem eulerChar_rotationSystem :
    (h.rotationSystem R S).eulerChar = R.eulerChar + S.eulerChar - 2 := by
  have h1 := h.card_eq
  have h2 := h.card_dart
  have h3 := card_face hr hR hS
  have := h.finite
  have h4 := two_mul_card_edgeSet D
  have h5 := two_mul_card_edgeSet K
  have h6 := two_mul_card_edgeSet L
  simp only [RotationSystem.eulerChar]
  omega

omit hR in
/-- The copy of `K - z` lies in one component of the join. -/
theorem reachable_i (hK : K.Connected) {x x' : V} (hx : x ≠ z) (hx' : x' ≠ z) :
    D.Reachable (i x) (i x') := by
  have := h.finite
  -- vertices on the boundary of a face can be joined
  have h1 : ∀ g g' : D.Dart, (h.rotationSystem R S).SameFace g g' → D.Reachable g.fst g'.fst :=
    fun g g' hg => sameCycle_induction (P := fun g' => D.Reachable g.fst g'.fst)
      (fun g₁ hg₁ => hg₁.trans (by rw [RotationSystem.fst_facePerm]; exact g₁.adj.reachable))
      hg (.refl _)
  -- the neighbours of `z` can be joined
  have h2 : ∀ x x', K.Adj z x → K.Adj z x' → D.Reachable (i x) (i x') := by
    have h3 : ∀ d d' : K.Dart, R.next.SameCycle d d' → d.fst = z →
        d'.fst = z ∧ D.Reachable (i d.snd) (i d'.snd) := by
      intro d d' hd hdz
      refine sameCycle_induction (P := fun d' => d'.fst = z ∧ D.Reachable (i d.snd) (i d'.snd))
        (fun d₁ hd₁ => ⟨(R.fst_next _).trans hd₁.1, hd₁.2.trans ?_⟩) hd ⟨hdz, .refl _⟩
      have h4 : K.Adj z d₁.snd := by rw [← hd₁.1]; exact d₁.adj
      have h5 : K.Adj z (R.next d₁).snd := by
        have := (R.next d₁).adj
        rwa [R.fst_next, hd₁.1] at this
      have h6 : R.facePerm (dartTo h4) = (dartTo h5).symm := by
        have h7 : (dartTo h4).symm = d₁ :=
          SimpleGraph.Dart.ext _ _ (Prod.ext hd₁.1.symm rfl)
        rw [RotationSystem.facePerm_apply, h7]
        exact SimpleGraph.Dart.ext _ _ (Prod.ext ((R.fst_next _).trans hd₁.1) rfl)
      have h8 : D.Reachable (i d₁.snd) (i (R.next (dartTo h5)).fst) :=
        h1 _ _ (hr.sameFace_dartTo_next hS h4 h5 h6).2
      rw [R.fst_next] at h8
      exact h8
    exact fun x x' hx hx' => (h3 ⟨(z, x), hx⟩ ⟨(z, x'), hx'⟩ (R.sameCycle _ _ rfl) rfl).2
  obtain ⟨w⟩ := hK.preconnected x x'
  suffices h3 : ∀ x y (w : K.Walk x y), y ≠ z → (x ≠ z → D.Reachable (i x) (i y)) ∧
      (x = z → ∀ u, K.Adj z u → D.Reachable (i u) (i y)) from (h3 _ _ w hx').1 hx
  intro x y w hy
  induction w with
  | nil => exact ⟨fun _ => .refl _, fun h3 => absurd h3 hy⟩
  | @cons a b c hab w ih =>
    obtain ⟨ih1, ih2⟩ := ih hy
    refine ⟨fun ha => ?_, ?_⟩
    · by_cases hb : b = z
      · subst hb
        exact ih2 rfl a hab.symm
      · exact ((h.adj_i _ _ ha hb).2 hab).reachable.trans (ih1 hb)
    · rintro rfl u hu
      exact (h2 u b hu hab).trans (ih1 hab.ne')

/-- **The genus of a join** is the sum of the genera. -/
theorem hasGenus {g g' : ℕ} (hz : (K.neighborSet z).Nonempty) (hg : R.HasGenus g)
    (hg' : S.HasGenus g') : (h.rotationSystem R S).HasGenus (g + g') := by
  obtain ⟨x, hx⟩ := hz
  have hx' : K.Adj z x := hx
  have h1 : ∀ u, D.Reachable (i x) u := by
    intro u
    rcases h.cover u with ⟨x', hx', rfl⟩ | ⟨y, hy, rfl⟩
    · exact reachable_i hr hS hg.1 hx.ne' hx'
    · have h2 : D.Adj (i x) (j (p x)) :=
        (h.adj_ij _ _ hx.ne' (h.map_p x hx).1.ne').2 ⟨hx, rfl⟩
      exact h2.reachable.trans (reachable_i hr.symm hR hg'.1 (h.map_p x hx).1.ne' hy)
  have : Nonempty U := ⟨i x⟩
  refine ⟨⟨fun u u' => (h1 u).symm.trans (h1 u')⟩, ?_⟩
  rw [eulerChar_rotationSystem hr hR hS, hg.2, hg'.2]
  push_cast
  ring

end IsVertexJoin

end TopComb.GrunbaumColoring
