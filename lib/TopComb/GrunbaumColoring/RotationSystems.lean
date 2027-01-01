module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TopComb.GrunbaumColoring.TaitColorings

/-!
# Graphs in closed orientable surfaces

A cellular embedding of a connected finite graph in a closed oriented surface is described, up to
homeomorphism, by the cyclic order of the edges at each vertex, its rotation system. The faces of
the embedding are the orbits of a permutation of the darts, and the genus `g` is determined by
`V - E + F = 2 - 2 g`.

* `TopComb.GrunbaumColoring.RotationSystem`: rotation systems, as permutations of the darts whose
  cycles are the sets of darts with a common first vertex.
* `TopComb.GrunbaumColoring.RotationSystem.facePerm`,
  `TopComb.GrunbaumColoring.RotationSystem.Face`: the faces.
* `TopComb.GrunbaumColoring.RotationSystem.HasGenus`: embeddings in the orientable surface of
  genus `g`.
* `TopComb.GrunbaumColoring.RotationSystem.FacesAreCycles`: every face is bounded by a cycle.
* `TopComb.GrunbaumColoring.RotationSystem.IsPolyhedral`: **polyhedral embeddings**: every face is
  bounded by a cycle, and the boundaries of two different faces are disjoint or intersect in a
  single vertex or in a single edge.
* `TopComb.GrunbaumColoring.RotationSystem.isPolyhedral_iff_of_isCubic`: an embedding of a cubic
  graph in which each face is bounded by a cycle is polyhedral if and only if any two faces have
  at most one common edge.

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Section 1 and the proof of Lemma 2.
* B. Mohar, C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001.
-/

@[expose] public section

open Equiv.Perm

namespace TopComb.GrunbaumColoring

variable {V W : Type*}

/-- A **rotation system** of a graph: a permutation of the darts (the edges with a direction) that
permutes the darts with a given first vertex cyclically. The dart `next d` follows the dart `d` in
the cyclic order at the vertex `d.fst`. -/
@[ext]
structure RotationSystem (G : SimpleGraph V) where
  /-- The next dart in the cyclic order at the first vertex. -/
  next : Equiv.Perm G.Dart
  /-- The next dart has the same first vertex. -/
  fst_next : ∀ d, (next d).fst = d.fst
  /-- The darts with the same first vertex form one cycle. -/
  sameCycle : ∀ d d' : G.Dart, d.fst = d'.fst → next.SameCycle d d'

namespace RotationSystem

variable {G : SimpleGraph V} (R : RotationSystem G)

/-- The **face permutation**: the boundary of a face passes along the dart `d` to its end, and
leaves along the dart that follows the reversed dart in the cyclic order at this vertex. -/
def facePerm : Equiv.Perm G.Dart :=
  (SimpleGraph.Dart.symm_involutive.toPerm _).trans R.next

theorem facePerm_apply (d : G.Dart) : R.facePerm d = R.next d.symm := rfl

@[simp]
theorem fst_facePerm (d : G.Dart) : (R.facePerm d).fst = d.snd := R.fst_next _

/-- Two darts are on the boundary of the same face. -/
def SameFace (d d' : G.Dart) : Prop := R.facePerm.SameCycle d d'

/-- The **faces** of a rotation system are the orbits of the face permutation. -/
def Face : Type _ := Quotient (SameCycle.setoid R.facePerm)

/-- The face with the given dart on its boundary; it lies on a fixed side of the dart. -/
def face (d : G.Dart) : R.Face := Quotient.mk (SameCycle.setoid R.facePerm) d

/-- The vertices on the boundary of a face. -/
def faceVertices (F : R.Face) : Set V := {v | ∃ d, R.face d = F ∧ d.fst = v}

/-- The edges on the boundary of a face. -/
def faceEdges (F : R.Face) : Set (Sym2 V) := {e | ∃ d, R.face d = F ∧ d.edge = e}

/-- The **Euler characteristic** `V - E + F` of a rotation system. -/
noncomputable def eulerChar : ℤ := Nat.card V - Nat.card G.edgeSet + Nat.card R.Face

/-- The rotation system describes a cellular embedding in the closed orientable surface of genus
`g`: the graph is connected, and `V - E + F = 2 - 2 g`. -/
def HasGenus (g : ℕ) : Prop := G.Connected ∧ R.eulerChar = 2 - 2 * g

/-- **Every face is bounded by a cycle.** The boundary of a face passes through each vertex at most
once, and it does not pass along an edge in both directions. By
`TopComb.GrunbaumColoring.RotationSystem.facesAreCycles_iff` this means that the darts of each face
are the darts of a cycle of the graph. -/
def FacesAreCycles : Prop :=
  (∀ d d', R.SameFace d d' → d.fst = d'.fst → d = d') ∧ ∀ d, ¬ R.SameFace d d.symm

/-- **Two faces have at most one common edge.** -/
def FacesShareAtMostOneEdge : Prop :=
  ∀ F F' : R.Face, F ≠ F' → (R.faceEdges F ∩ R.faceEdges F').Subsingleton

/-- A **polyhedral embedding**: the boundary of each face is a cycle, and the boundaries of two
different faces are disjoint, or intersect in a single vertex, or in a single edge with its two
ends. -/
def IsPolyhedral : Prop :=
  R.FacesAreCycles ∧ ∀ F F' : R.Face, F ≠ F' →
    R.faceVertices F ∩ R.faceVertices F' = ∅ ∨
    (∃ v, R.faceVertices F ∩ R.faceVertices F' = {v}) ∨
    ∃ e, R.faceEdges F ∩ R.faceEdges F' = {e} ∧
      R.faceVertices F ∩ R.faceVertices F' = {v | v ∈ e}

variable {R}

theorem face_eq_iff {d d' : G.Dart} : R.face d = R.face d' ↔ R.SameFace d d' := Quotient.eq

theorem exists_face_eq (F : R.Face) : ∃ d, R.face d = F := Quotient.exists_rep F

theorem face_facePerm (d : G.Dart) : R.face (R.facePerm d) = R.face d :=
  face_eq_iff.2 (sameCycle_apply_left.2 (SameCycle.refl _ _))

theorem face_next (d : G.Dart) : R.face (R.next d) = R.face d.symm := by
  have := R.face_facePerm d.symm
  rwa [facePerm_apply, d.symm_symm] at this

theorem mem_faceEdges {F : R.Face} {d : G.Dart} :
    d.edge ∈ R.faceEdges F ↔ R.face d = F ∨ R.face d.symm = F := by
  constructor
  · rintro ⟨d', h1, h2⟩
    rcases (SimpleGraph.dart_edge_eq_iff _ _).1 h2 with rfl | rfl
    · exact .inl h1
    · exact .inr h1
  · rintro (h | h)
    · exact ⟨d, h, rfl⟩
    · exact ⟨d.symm, h, d.edge_symm⟩

theorem exists_dart_of_mem_faceEdges {F : R.Face} {e : Sym2 V} (h : e ∈ R.faceEdges F) :
    ∃ d : G.Dart, R.face d = F ∧ d.edge = e := h

/-- Two faces have at most one common edge if and only if a dart is determined by its face and the
face of the reversed dart. -/
theorem FacesAreCycles.shareAtMostOneEdge_iff (hR : R.FacesAreCycles) :
    R.FacesShareAtMostOneEdge ↔
      ∀ d d' : G.Dart, R.SameFace d d' → R.SameFace d.symm d'.symm → d = d' := by
  constructor
  · intro h d d' h1 h2
    have h3 : R.face d ≠ R.face d.symm := fun h3 => hR.2 d (face_eq_iff.1 h3)
    have h4 := h _ _ h3 (x := d.edge) ⟨mem_faceEdges.2 (.inl rfl), mem_faceEdges.2 (.inr rfl)⟩
      (y := d'.edge) ⟨mem_faceEdges.2 (.inl (face_eq_iff.2 h1.symm)),
        mem_faceEdges.2 (.inr (face_eq_iff.2 h2.symm))⟩
    rcases (SimpleGraph.dart_edge_eq_iff _ _).1 h4 with h5 | h5
    · exact h5
    · rw [h5] at h1
      exact absurd h1.symm (hR.2 d')
  · rintro h F F' hF e ⟨h1, h1'⟩ e' ⟨h2, h2'⟩
    obtain ⟨d, hd, rfl⟩ := h1
    obtain ⟨d', hd', rfl⟩ := h2
    have h3 := (mem_faceEdges.1 h1').resolve_left (hd ▸ hF)
    have h4 := (mem_faceEdges.1 h2').resolve_left (hd' ▸ hF)
    rw [h d d' (face_eq_iff.1 (hd.trans hd'.symm)) (face_eq_iff.1 (h3.trans h4.symm))]

theorem mem_faceVertices_of_edge {F : R.Face} {e : Sym2 V} (he : e ∈ R.faceEdges F) {v : V}
    (hv : v ∈ e) : v ∈ R.faceVertices F := by
  obtain ⟨d, h1, rfl⟩ := he
  rcases Sym2.mem_iff.1 hv with rfl | rfl
  · exact ⟨d, h1, rfl⟩
  · exact ⟨R.facePerm d, by rw [face_facePerm, h1], R.fst_facePerm d⟩

/-- In a polyhedral embedding two faces have at most one common edge. -/
theorem IsPolyhedral.shareAtMostOneEdge (hR : R.IsPolyhedral) : R.FacesShareAtMostOneEdge := by
  intro F F' hF e he e' he'
  have key : ∀ e ∈ R.faceEdges F ∩ R.faceEdges F', ∀ v ∈ e,
      v ∈ R.faceVertices F ∩ R.faceVertices F' := fun e he v hv =>
    ⟨mem_faceVertices_of_edge he.1 hv, mem_faceVertices_of_edge he.2 hv⟩
  have h2 : ∀ e ∈ R.faceEdges F ∩ R.faceEdges F', ∃ v w, v ≠ w ∧
      v ∈ R.faceVertices F ∩ R.faceVertices F' ∧ w ∈ R.faceVertices F ∩ R.faceVertices F' := by
    intro e he
    obtain ⟨d, -, rfl⟩ := he.1
    exact ⟨d.fst, d.snd, d.fst_ne_snd, key _ he _ (Sym2.mem_mk_left _ _),
      key _ he _ (Sym2.mem_mk_right _ _)⟩
  rcases hR.2 F F' hF with h | ⟨v, h⟩ | ⟨e₀, h, -⟩
  · obtain ⟨v, -, -, hv, -⟩ := h2 e he
    rw [h] at hv
    exact hv.elim
  · obtain ⟨v, w, hvw, hv, hw⟩ := h2 e he
    rw [h] at hv hw
    exact absurd (hv.trans hw.symm) hvw
  · rw [h] at he he'
    exact he.trans he'.symm

/-! ### Cubic graphs -/

/-- The darts of a finite graph form a finite set. -/
instance finite_dart [Finite V] : Finite G.Dart :=
  Finite.of_injective _ SimpleGraph.Dart.toProd_injective

/-- Induction along a cycle of a permutation of a finite set. -/
theorem _root_.TopComb.GrunbaumColoring.sameCycle_induction {α : Type*} [Finite α]
    {f : Equiv.Perm α} {P : α → Prop} (hP : ∀ x, P x → P (f x)) {x y : α} (h : f.SameCycle x y)
    (hx : P x) : P y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact hx
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hP _ ih

section Cubic

variable [Finite V]

variable (R) in
/-- In a cubic graph the three darts at a vertex are `d`, `next d` and `next (next d)`. -/
theorem cubic_darts (hG : IsCubic G) (d : G.Dart) :
    R.next d ≠ d ∧ R.next (R.next d) ≠ d ∧ R.next (R.next (R.next d)) = d ∧
      ∀ d' : G.Dart, d'.fst = d.fst → d' = d ∨ d' = R.next d ∨ d' = R.next (R.next d) := by
  let A : Set G.Dart := {d' | d'.fst = d.fst}
  have hA : A.ncard = 3 := by
    have h1 : Set.InjOn (fun d' : G.Dart => d'.snd) A := fun d₁ h₁ d₂ h₂ h =>
      SimpleGraph.Dart.ext _ _ (Prod.ext (h₁.trans (Eq.symm h₂)) h)
    rw [← hG d.fst, ← h1.ncard_image]
    congr 1
    ext w
    constructor
    · rintro ⟨d', h, rfl⟩
      change G.Adj d.fst d'.snd
      rw [← h]
      exact d'.adj
    · exact fun h => ⟨⟨(d.fst, w), h⟩, rfl, rfl⟩
  have hsub : ∀ S : Set G.Dart, d ∈ S → (∀ x ∈ S, R.next x ∈ S) → A ⊆ S := fun S hd hS x hx =>
    sameCycle_induction hS (R.sameCycle d x (Eq.symm hx)) hd
  have hcard : ∀ S : Set G.Dart, A ⊆ S → 3 ≤ S.ncard := fun S hS =>
    hA ▸ Set.ncard_le_ncard hS (Set.toFinite _)
  have h1 : R.next d ≠ d := fun h => by
    have := hcard {d} (hsub _ rfl (by rintro x rfl; exact h))
    rw [Set.ncard_singleton] at this
    omega
  have h2 : R.next (R.next d) ≠ d := fun h => by
    have := hcard {d, R.next d} (hsub _ (.inl rfl) (by
      rintro x (rfl | rfl)
      · exact .inr rfl
      · exact .inl h))
    rw [Set.ncard_pair h1.symm] at this
    omega
  have h3 : ({d, R.next d, R.next (R.next d)} : Set G.Dart) = A := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro x (rfl | rfl | rfl)
      · rfl
      · exact R.fst_next _
      · exact (R.fst_next _).trans (R.fst_next _)
    · rw [hA, Set.ncard_eq_three.2 ⟨_, _, _, h1.symm, h2.symm, fun h => h1 ?_, rfl⟩]
      exact (R.next.injective h).symm
  refine ⟨h1, h2, ?_, fun d' hd' => ?_⟩
  · have h4 : R.next (R.next (R.next d)) ∈ A :=
      (R.fst_next _).trans ((R.fst_next _).trans (R.fst_next _))
    rw [← h3] at h4
    rcases h4 with h4 | h4 | h4
    · exact h4
    · exact absurd (R.next.injective h4) h2
    · exact absurd (R.next.injective (R.next.injective h4)) h1
  · have h4 : d' ∈ A := hd'
    rwa [← h3] at h4

/-- In an embedded cubic graph two different faces with a common vertex have a common edge at this
vertex. -/
theorem exists_common_edge (hG : IsCubic G) {F F' : R.Face} (hF : F ≠ F') {v : V}
    (hv : v ∈ R.faceVertices F ∩ R.faceVertices F') :
    ∃ e ∈ R.faceEdges F ∩ R.faceEdges F', v ∈ e := by
  obtain ⟨⟨d, hd, rfl⟩, d', hd', hv⟩ := hv
  obtain ⟨-, -, h3, h4⟩ := R.cubic_darts hG d
  rcases h4 d' hv with rfl | rfl | rfl
  · exact absurd (hd.symm.trans hd') hF
  · rw [face_next] at hd'
    exact ⟨d.edge, ⟨mem_faceEdges.2 (.inl hd), mem_faceEdges.2 (.inr hd')⟩, Sym2.mem_mk_left _ _⟩
  · refine ⟨_, ⟨mem_faceEdges.2 (.inr ?_), mem_faceEdges.2 (.inl hd')⟩, ?_⟩
    · rw [← face_next, h3, hd]
    · rw [← hv]; exact Sym2.mem_mk_left _ _

/-- An embedding of a cubic graph in which each face is bounded by a cycle and two faces have at
most one common edge is polyhedral: two faces with a common vertex have a common edge at this
vertex. -/
theorem isPolyhedral_of_isCubic (hG : IsCubic G) (h1 : R.FacesAreCycles)
    (h2 : R.FacesShareAtMostOneEdge) : R.IsPolyhedral := by
  refine ⟨h1, fun F F' hF => ?_⟩
  have key := fun v => exists_common_edge hG hF (v := v)
  by_cases h0 : R.faceVertices F ∩ R.faceVertices F' = ∅
  · exact .inl h0
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.2 h0
  obtain ⟨e, he, -⟩ := key v hv
  refine .inr (.inr ⟨e, Set.eq_singleton_iff_unique_mem.2 ⟨he, fun e' he' => h2 _ _ hF he' he⟩,
    Set.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩)
  · obtain ⟨e', he', hw'⟩ := key w hw
    rwa [h2 _ _ hF he' he] at hw'
  · exact ⟨mem_faceVertices_of_edge he.1 hw, mem_faceVertices_of_edge he.2 hw⟩

/-- An embedding of a cubic graph is polyhedral if and only if each face is bounded by a cycle and
two faces have at most one common edge. -/
theorem isPolyhedral_iff_of_isCubic (hG : IsCubic G) :
    R.IsPolyhedral ↔ R.FacesAreCycles ∧ R.FacesShareAtMostOneEdge :=
  ⟨fun h => ⟨h.1, h.shareAtMostOneEdge⟩, fun h => isPolyhedral_of_isCubic hG h.1 h.2⟩

end Cubic

/-! ### Isomorphic graphs and mirror images -/

/-- Conjugate permutations have corresponding cycles. -/
theorem _root_.TopComb.GrunbaumColoring.sameCycle_congr {α β : Type*} (e : α ≃ β)
    {f : Equiv.Perm α} {g : Equiv.Perm β} (h : ∀ x, g (e x) = e (f x)) {x y : α} :
    g.SameCycle (e x) (e y) ↔ f.SameCycle x y := by
  have h1 : g = e.permCongrHom f := Equiv.ext fun b => by
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [h]
    exact congrArg (fun a => e (f a)) (e.symm_apply_apply a).symm
  refine exists_congr fun n => ?_
  rw [h1, ← map_zpow]
  change e ((f ^ n) (e.symm (e x))) = e y ↔ _
  rw [e.symm_apply_apply, e.apply_eq_iff_eq]

section Transport

variable {H : SimpleGraph W}

/-- The darts of isomorphic graphs. -/
def _root_.TopComb.GrunbaumColoring.dartEquiv (e : G ≃g H) : G.Dart ≃ H.Dart where
  toFun d := ⟨(e d.fst, e d.snd), e.map_adj_iff.2 d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_adj_iff.2 d.adj⟩
  left_inv d := by ext <;> simp
  right_inv d := by ext <;> simp

variable (R) in
/-- The image of a rotation system under an isomorphism of graphs. -/
def map (e : G ≃g H) : RotationSystem H where
  next := (dartEquiv e).permCongr R.next
  fst_next d := by
    change e (R.next ((dartEquiv e).symm d)).fst = _
    rw [R.fst_next]
    exact e.apply_symm_apply _
  sameCycle d d' h := by
    obtain ⟨d, rfl⟩ := (dartEquiv e).surjective d
    obtain ⟨d', rfl⟩ := (dartEquiv e).surjective d'
    refine (sameCycle_congr (dartEquiv e) (f := R.next) fun x => ?_).2
      (R.sameCycle _ _ (e.injective h))
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]

theorem sameFace_map (e : G ≃g H) {d d' : G.Dart} :
    (R.map e).SameFace (dartEquiv e d) (dartEquiv e d') ↔ R.SameFace d d' :=
  sameCycle_congr (dartEquiv e) fun x => by
    change dartEquiv e (R.next ((dartEquiv e).symm (dartEquiv e x.symm))) = _
    rw [Equiv.symm_apply_apply]
    rfl

theorem FacesAreCycles.map (h : R.FacesAreCycles) (e : G ≃g H) : (R.map e).FacesAreCycles := by
  refine ⟨fun d d' h1 h2 => ?_, fun d => ?_⟩ <;>
    obtain ⟨d, rfl⟩ := (dartEquiv e).surjective d
  · obtain ⟨d', rfl⟩ := (dartEquiv e).surjective d'
    rw [h.1 d d' ((sameFace_map e).1 h1) (e.injective h2)]
  · exact fun h1 => h.2 d ((sameFace_map e (d' := d.symm)).1 h1)

theorem FacesShareAtMostOneEdge.map (hR : R.FacesAreCycles) (h : R.FacesShareAtMostOneEdge)
    (e : G ≃g H) : (R.map e).FacesShareAtMostOneEdge := by
  rw [(hR.map e).shareAtMostOneEdge_iff]
  rw [hR.shareAtMostOneEdge_iff] at h
  intro d d' h1 h2
  obtain ⟨d, rfl⟩ := (dartEquiv e).surjective d
  obtain ⟨d', rfl⟩ := (dartEquiv e).surjective d'
  rw [h d d' ((sameFace_map e).1 h1) ((sameFace_map e (d := d.symm) (d' := d'.symm)).1 h2)]

/-- A bijection of the darts that preserves the faces gives a bijection of the faces. -/
theorem card_face_eq {R' : RotationSystem H} (e : G.Dart ≃ H.Dart)
    (h : ∀ d d', R'.SameFace (e d) (e d') ↔ R.SameFace d d') :
    Nat.card R'.Face = Nat.card R.Face :=
  Nat.card_congr (Quotient.congr e fun d d' => (h d d').symm).symm

theorem HasGenus.map {g : ℕ} (h : R.HasGenus g) (e : G ≃g H) : (R.map e).HasGenus g := by
  refine ⟨e.connected_iff.1 h.1, ?_⟩
  rw [← h.2, eulerChar, eulerChar, card_face_eq (dartEquiv e) fun d d' => sameFace_map e,
    Nat.card_congr e.toEquiv, Nat.card_congr e.mapEdgeSet]

end Transport

variable (R) in
/-- The **mirror image** of a rotation system: the cyclic order at each vertex is reversed. This
describes the same embedding with the opposite orientation of the surface. -/
def mirror : RotationSystem G where
  next := R.next.symm
  fst_next d := by rw [← R.fst_next, Equiv.apply_symm_apply]
  sameCycle d d' h := sameCycle_inv.2 (R.sameCycle d d' h)

theorem mirror_next (d : G.Dart) : R.mirror.next d = R.next.symm d := rfl

theorem sameFace_mirror {d d' : G.Dart} :
    R.mirror.SameFace d d' ↔ R.SameFace d.symm d'.symm := by
  have h := sameCycle_congr (f := R.mirror.facePerm) (g := R.facePerm⁻¹)
    (SimpleGraph.Dart.symm_involutive.toPerm _) (x := d) (y := d') fun x => by
      rw [Equiv.Perm.inv_eq_iff_eq]
      change _ = R.next (SimpleGraph.Dart.symm (R.next.symm x.symm)).symm
      rw [SimpleGraph.Dart.symm_symm, Equiv.apply_symm_apply]
      rfl
  exact h.symm.trans sameCycle_inv

theorem FacesAreCycles.mirror (h : R.FacesAreCycles) : R.mirror.FacesAreCycles := by
  refine ⟨fun d d' h1 h2 => ?_, fun d h1 => h.2 d.symm (sameFace_mirror.1 h1)⟩
  -- the darts that precede `d.symm` and `d'.symm` have the same first vertex
  have h3 := sameFace_mirror.1 h1
  have h4 : R.facePerm d.symm = R.facePerm d'.symm :=
    h.1 _ _ ((sameCycle_apply_left.trans sameCycle_apply_right).2 h3) (by simpa using h2)
  have h5 := congrArg SimpleGraph.Dart.symm (R.facePerm.injective h4)
  simpa using h5

theorem FacesShareAtMostOneEdge.mirror (hR : R.FacesAreCycles)
    (h : R.FacesShareAtMostOneEdge) : R.mirror.FacesShareAtMostOneEdge := by
  rw [hR.mirror.shareAtMostOneEdge_iff]
  rw [hR.shareAtMostOneEdge_iff] at h
  intro d d' h1 h2
  have h3 := h _ _ (sameFace_mirror.1 h1) (sameFace_mirror.1 h2)
  simpa using congrArg SimpleGraph.Dart.symm h3

theorem HasGenus.mirror {g : ℕ} (h : R.HasGenus g) : R.mirror.HasGenus g := by
  refine ⟨h.1, ?_⟩
  rw [← h.2, eulerChar, eulerChar, card_face_eq (R := R) (R' := R.mirror)
    (SimpleGraph.Dart.symm_involutive.toPerm _) fun d d' => ?_]
  refine sameFace_mirror.trans ?_
  change R.SameFace d.symm.symm d'.symm.symm ↔ _
  rw [d.symm_symm, d'.symm_symm]

end RotationSystem

/-- The graph `G` has a **polyhedral embedding in the closed orientable surface of genus `g`**. -/
def HasPolyhedralEmbedding (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∃ R : RotationSystem G, R.HasGenus g ∧ R.IsPolyhedral

theorem HasPolyhedralEmbedding.of_iso [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} {g : ℕ}
    (hG : IsCubic G) (h : HasPolyhedralEmbedding G g) (e : G ≃g H) :
    HasPolyhedralEmbedding H g := by
  obtain ⟨R, h1, h2⟩ := h
  have := Finite.of_equiv V e.toEquiv
  exact ⟨R.map e, h1.map e, RotationSystem.isPolyhedral_of_isCubic (hG.of_iso e) (h2.1.map e)
    (h2.shareAtMostOneEdge.map h2.1 e)⟩

end TopComb.GrunbaumColoring
