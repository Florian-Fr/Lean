import RandomThresholds.Pruning
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! Concrete simultaneous free-edge/triangle collapses on finite edge and
face sets. All vertices are retained. In reverse, every removed edge is
a two-edge shortcut in the reduced graph. -/
namespace RandomThresholds.Pruning

variable {V E F : Type*} [DecidableEq E] [DecidableEq F]

/-- A finite-edge/face state is closed under the incident edges of its
retained faces. The vertex set is never changed. -/
structure FaceState (inc : E → F → Prop) where
  edges : Finset E
  faces : Finset F
  closed : ∀ f ∈ faces, ∀ e, inc e f → e ∈ edges

variable {inc : E → F → Prop} (S : FaceState inc)

/-- A simultaneous collapse chooses at most one pivot edge per
removed triangle; each chosen edge is incident to no other current face. -/
structure FreeStep where
  remove : Finset F
  pivot : F → E
  sub : remove ⊆ S.faces
  incident : ∀ f ∈ remove, inc (pivot f) f
  unique : ∀ f ∈ remove, ∀ g ∈ S.faces, inc (pivot f) g → g = f

variable {S}

omit [DecidableEq E] [DecidableEq F] in
theorem FreeStep.pivot_mem (P : FreeStep S) (f : F) (hf : f ∈ P.remove) :
    P.pivot f ∈ S.edges := S.closed f (P.sub hf) _ (P.incident f hf)

omit [DecidableEq E] [DecidableEq F] in
theorem FreeStep.pivot_injOn (P : FreeStep S) :
    Set.InjOn P.pivot (P.remove : Set F) := by
  intro f hf g hg hfg
  exact (P.unique f hf g (P.sub hg) (hfg ▸ P.incident g hg)).symm

/-- Remove the pivot edges and their corresponding free triangles. -/
def FreeStep.reduced (P : FreeStep S) : FaceState inc where
  edges := S.edges \ P.remove.image P.pivot
  faces := S.faces \ P.remove
  closed := by
    intro f hf e he
    obtain ⟨hfm,hfn⟩ := Finset.mem_sdiff.mp hf
    refine Finset.mem_sdiff.mpr ⟨S.closed f hfm e he,?_⟩
    intro hi
    obtain ⟨g,hg,hge⟩ := Finset.mem_image.mp hi
    have h := P.unique g hg f hfm (hge ▸ he)
    exact hfn (h ▸ hg)

/-- Every nonpivot edge of a removed triangle survives the entire round,
including all other simultaneous collapses. -/
theorem FreeStep.other_edge_retained (P : FreeStep S) {f : F} (hf : f ∈ P.remove)
    {e : E} (he : inc e f) (hne : e ≠ P.pivot f) : e ∈ P.reduced.edges := by
  refine Finset.mem_sdiff.mpr ⟨S.closed f (P.sub hf) e he,?_⟩
  intro hi
  obtain ⟨g,hg,hge⟩ := Finset.mem_image.mp hi
  have heq := P.unique g hg f (P.sub hf) (hge ▸ he)
  subst g
  exact hne hge.symm

theorem FreeStep.reduced_faces_card (P : FreeStep S) :
    P.reduced.faces.card + P.remove.card = S.faces.card :=
  Finset.card_sdiff_add_card_eq_card P.sub

theorem FreeStep.reduced_edges_card (P : FreeStep S) :
    P.reduced.edges.card + P.remove.card = S.edges.card := by
  have hsub : P.remove.image P.pivot ⊆ S.edges := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact P.pivot_mem f hf
  have h := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_image_of_injOn P.pivot_injOn] at h
  exact h

section AllFree

/-- A current edge is free for a face precisely when that face is its
only remaining incident face. -/
def FreeFor (S : FaceState inc) (f : F) (e : E) : Prop :=
  f ∈ S.faces ∧ inc e f ∧ ∀ g ∈ S.faces, inc e g → g = f

noncomputable def freeEdges (S : FaceState inc) : Finset E := by
  classical
  exact S.edges.filter fun e => ∃ f, FreeFor S f e

noncomputable def freeFaces (S : FaceState inc) : Finset F := by
  classical
  exact S.faces.filter fun f => ∃ e, FreeFor S f e

/-- Simultaneously collapse every current triangle admitting a free edge. -/
noncomputable def allFreeStep (S : FaceState inc) [Nonempty E] : FreeStep S := by
  classical
  let piv (f : F) : E := if h : ∃ e, FreeFor S f e then h.choose else Classical.choice inferInstance
  have hp (f : F) (hf : f ∈ freeFaces S) : FreeFor S f (piv f) := by
    have he : ∃ e, FreeFor S f e := (Finset.mem_filter.mp hf).2
    dsimp [piv]
    rw [dite_eq_left he]
    exact he.choose_spec
  exact {
    remove := freeFaces S
    pivot := piv
    sub := Finset.filter_subset _ _
    incident := fun f hf => (hp f hf).2.1
    unique := fun f hf => (hp f hf).2.2
  }

omit [DecidableEq E] [DecidableEq F] in
theorem allFreeStep_remove (S : FaceState inc) [Nonempty E] :
    (allFreeStep S).remove = freeFaces S := rfl

omit [DecidableEq F] in
/-- Every free edge is incident to at least one removed face. The exact
finite union bound needs no assumption that free edges select different
faces. -/
theorem freeEdges_card_le (S : FaceState inc)
    [DecidableRel inc]
    (hthree : ∀ f ∈ S.faces, (S.edges.filter fun e => inc e f).card ≤ 3) :
    (freeEdges S).card ≤ 3*(freeFaces S).card := by
  classical
  have hsub : freeEdges S ⊆ (freeFaces S).biUnion (fun f => S.edges.filter fun e => inc e f) := by
    intro e he
    obtain ⟨hem,f,hf⟩ := Finset.mem_filter.mp he
    have hfm : f ∈ freeFaces S := Finset.mem_filter.mpr ⟨hf.1,e,hf⟩
    exact Finset.mem_biUnion.mpr ⟨f,hfm,Finset.mem_filter.mpr ⟨hem,hf.2.1⟩⟩
  calc
    _ ≤ ((freeFaces S).biUnion (fun f => S.edges.filter fun e => inc e f)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ f ∈ freeFaces S, (S.edges.filter fun e => inc e f).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ f ∈ freeFaces S, (3:ℕ) := by
      apply Finset.sum_le_sum
      intro f hf
      exact hthree f (Finset.mem_filter.mp hf).1
    _ = _ := by simp [Nat.mul_comm]

end AllFree

section TriangleGeometry

/-- Genuine oriented triangular incidence: the three edges have
the three cyclic pairs of corners as their unordered endpoints. -/
structure TriangleGeometry (V E F : Type*) where
  endpoint : E → Bool → V
  endpoint_ne : ∀ e, endpoint e false ≠ endpoint e true
  edge : F → Fin 3 → E
  edge_inj : ∀ f, Function.Injective (edge f)
  corner : F → Fin 3 → V
  corner_inj : ∀ f, Function.Injective (corner f)
  cyclic : ∀ f i,
    (endpoint (edge f i) false = corner f i ∧
      endpoint (edge f i) true = corner f (i+1)) ∨
    (endpoint (edge f i) true = corner f i ∧
      endpoint (edge f i) false = corner f (i+1))

variable (T : TriangleGeometry V E F)

def TriangleGeometry.incident (e : E) (f : F) : Prop := ∃ i, T.edge f i = e

/-- The actual graph obtained by retaining exactly the given edge labels. -/
def TriangleGeometry.graph (A : Finset E) : SimpleGraph V where
  Adj x y := ∃ e ∈ A,
    (T.endpoint e false = x ∧ T.endpoint e true = y) ∨
    (T.endpoint e true = x ∧ T.endpoint e false = y)
  symm := ⟨fun {_x _y} h => by
    obtain ⟨e,he,hh⟩ := h
    exact ⟨e,he,hh.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩)⟩⟩
  loopless := ⟨fun _ h => by
    obtain ⟨e,_,hh⟩ := h
    exact T.endpoint_ne e (hh.elim (fun h => h.1.trans h.2.symm)
      (fun h => h.2.trans h.1.symm))⟩

omit [DecidableEq E] [DecidableEq F] in
theorem TriangleGeometry.graph_adj_corners (A : Finset E) (f : F) (i : Fin 3)
    (he : T.edge f i ∈ A) :
    (T.graph A).Adj (T.corner f i) (T.corner f (i+1)) :=
  ⟨T.edge f i, he, T.cyclic f i⟩

omit [DecidableEq E] [DecidableEq F] in
theorem TriangleGeometry.graph_adj_ends (A : Finset E) (e : E) (he : e ∈ A) :
    (T.graph A).Adj (T.endpoint e false) (T.endpoint e true) :=
  ⟨e,he,.inl ⟨rfl,rfl⟩⟩

/-- Each removed pivot becomes a length-two shortcut in the reduced graph,
with both remaining edges of the triangle still present after the entire
simultaneous collapse round. -/
theorem FreeStep.shortcut_of_removed_edge {S : FaceState T.incident} (P : FreeStep S)
    {e : E} (he : e ∈ P.remove.image P.pivot) :
    ∃ v : V, (T.graph P.reduced.edges).Adj (T.endpoint e false) v ∧
      (T.graph P.reduced.edges).Adj v (T.endpoint e true) := by
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i,hi⟩ := P.incident f hf
  have h₁ : i+1 ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    fin_cases i <;> contradiction
  have h₂ : i+2 ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    fin_cases i <;> contradiction
  have hA : T.edge f (i+1) ∈ P.reduced.edges :=
    P.other_edge_retained hf ⟨i+1,rfl⟩ (fun he => h₁ (T.edge_inj f (he.trans hi.symm)))
  have hB : T.edge f (i+2) ∈ P.reduced.edges :=
    P.other_edge_retained hf ⟨i+2,rfl⟩ (fun he => h₂ (T.edge_inj f (he.trans hi.symm)))
  have ha := T.graph_adj_corners P.reduced.edges f (i+1) hA
  have hb := T.graph_adj_corners P.reduced.edges f (i+2) hB
  have heq1 : i+1+1 = i+2 := by rw [add_assoc]; rfl
  have heq2 : i+2+1 = i := by fin_cases i <;> decide
  rw [heq1] at ha
  rw [heq2] at hb
  have hc := T.cyclic f i
  rw [hi] at hc
  refine ⟨T.corner f (i+2),?_⟩
  rcases hc with hc|hc
  · rw [hc.1,hc.2]
    exact ⟨hb.symm,ha.symm⟩
  · rw [hc.1,hc.2]
    exact ⟨ha,hb⟩

/-- Every edge in the pre-collapse graph is either still present or has
a two-edge replacement in the reduced graph. -/
theorem FreeStep.graph_shortcut {S : FaceState T.incident} (P : FreeStep S) {u v : V}
    (h : (T.graph S.edges).Adj u v) :
    (T.graph P.reduced.edges).Adj u v ∨
      ∃ w : V, (T.graph P.reduced.edges).Adj u w ∧ (T.graph P.reduced.edges).Adj w v := by
  obtain ⟨e,he,hd⟩ := h
  by_cases hr : e ∈ P.remove.image P.pivot
  · right
    obtain ⟨w,hw₁,hw₂⟩ := P.shortcut_of_removed_edge T hr
    refine ⟨w,?_⟩
    rcases hd with hd|hd
    · rw [hd.1] at hw₁
      rw [hd.2] at hw₂
      exact ⟨hw₁,hw₂⟩
    · rw [hd.2] at hw₁
      rw [hd.1] at hw₂
      exact ⟨hw₂.symm,hw₁.symm⟩
  · left
    exact ⟨e,Finset.mem_sdiff.mpr ⟨he,hr⟩,hd⟩

omit [DecidableEq F] in
/-- Exactly three edges belong to every genuine triangle, because its
boundary labels are distinct and all are present in the state. -/
theorem TriangleGeometry.incident_card (S : FaceState T.incident)
    (f : F) (hf : f ∈ S.faces) [DecidableRel T.incident] :
    (S.edges.filter fun e => T.incident e f).card = 3 := by
  classical
  have heq : S.edges.filter (fun e => T.incident e f) =
      Finset.univ.image (T.edge f) := by
    ext e
    constructor
    · intro he
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp he).2
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi⟩
    · intro he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨S.closed f hf _ ⟨i,rfl⟩,i,rfl⟩
  rw [heq, Finset.card_image_of_injective _ (T.edge_inj f)]
  rfl

/-- A genuine simultaneous free-triangle round removes at least one
triangle per three currently free edges. -/
theorem TriangleGeometry.allFreeStep_drop (S : FaceState T.incident)
    [Nonempty E] [DecidableRel T.incident] :
    (freeEdges S).card + 3*(allFreeStep S).reduced.faces.card ≤ 3*S.faces.card := by
  have h := freeEdges_card_le S (fun f hf => (T.incident_card S f hf).le)
  have hc := (allFreeStep S).reduced_faces_card
  rw [allFreeStep_remove] at hc
  omega

end TriangleGeometry

#print axioms FreeStep.reduced
#print axioms FreeStep.other_edge_retained
#print axioms FreeStep.reduced_edges_card
#print axioms FreeStep.shortcut_of_removed_edge
#print axioms FreeStep.graph_shortcut
#print axioms allFreeStep
#print axioms TriangleGeometry.allFreeStep_drop

end RandomThresholds.Pruning
