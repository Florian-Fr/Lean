import HananiTutteGenusThree.CorollaryDefs
import HananiTutteGenusThree.HananiTutteMain

/-!
# Rotation systems of disjoint unions

A rotation system of a graph whose darts, vertices and edges are `ι × D`, `ι × V`, `ι × E`, with
incidences given componentwise, splits into one rotation system per index `i : ι`: rotations
and reversal preserve the index, hence so does every face walk. The capped ribbon surface then
has Euler characteristic equal to the sum of those of the pieces. Conversely, `|ι|` copies of a
rotation system form a rotation system of the disjoint union.
-/

namespace HananiTutteGenusThree.Corollary

set_option linter.unusedSectionVars false

open HananiTutteGenusThree.Ribbon

section Copies

variable {ι D V E F : Type} [DecidableEq ι] [DecidableEq D] [DecidableEq V] [DecidableEq E]
  [DecidableEq F]

/-- Cyclic coordinates of a cycle, copied into the layer `i`. -/
def cycleCopy {U : Type} {p : Equiv.Perm D} {u : D → U} {x : U} (c : CycleCoordinates p u x)
    (P : Equiv.Perm (ι × D)) (hP : ∀ y, P y = (y.1, p y.2)) (u' : ι × D → ι × U)
    (hu : ∀ y, u' y = (y.1, u y.2)) (i : ι) : CycleCoordinates P u' (i, x) where
  n := c.n
  pos j := (i, c.pos j)
  inj j j' h := c.inj (congrArg Prod.snd h)
  cover y := by
    rw [hu]
    constructor
    · intro h
      obtain ⟨j, hj⟩ := (c.cover y.2).1 (congrArg Prod.snd h)
      exact ⟨j, Prod.ext (congrArg Prod.fst h).symm hj⟩
    · rintro ⟨j, rfl⟩
      exact Prod.ext rfl ((c.cover _).2 ⟨j, rfl⟩)
  succ j := by rw [hP, c.succ]

/-- `|ι|` copies of a rotation system form a rotation system of the disjoint union. -/
def copies (ι : Type) [DecidableEq ι] (R : RibbonData D V E F) :
    RibbonData (ι × D) (ι × V) (ι × E) (ι × F) where
  next := Equiv.prodCongr (Equiv.refl ι) R.next
  rev := Equiv.prodCongr (Equiv.refl ι) R.rev
  vertex x := (x.1, R.vertex x.2)
  edge x := (x.1, R.edge x.2)
  face x := (x.1, R.face x.2)
  rev_rev x := Prod.ext rfl (R.rev_rev x.2)
  vertex_next x := by simp [R.vertex_next]
  vertex_rev_ne x h := R.vertex_rev_ne x.2 (congrArg Prod.snd h)
  edge_fibre x a := by
    obtain ⟨i, d⟩ := x
    obtain ⟨j, a⟩ := a
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, Prod.mk.injEq,
      R.edge_fibre]
    tauto
  edge_surj y := by
    obtain ⟨d, hd⟩ := R.edge_surj y.2
    exact ⟨(y.1, d), by simp [hd]⟩
  face_next_rev x := by simp [R.face_next_rev]
  vertex_cycle v := cycleCopy (R.vertex_cycle v.2) _ (fun _ => rfl) _ (fun _ => rfl) v.1
  face_cycle f := cycleCopy (R.face_cycle f.2) _ (fun _ => rfl) _ (fun _ => rfl) f.1

theorem copies_eulerChar [Fintype ι] [Fintype D] [Fintype V] [Fintype E] [Fintype F]
    (R : RibbonData D V E F) :
    (copies ι R).surface.eulerChar = Fintype.card ι * R.surface.eulerChar := by
  rw [RibbonData.eulerChar_ribbon, RibbonData.eulerChar_ribbon]
  simp only [Fintype.card_prod]
  push_cast
  ring

end Copies

section Restrict

variable {ι D V E F : Type} [DecidableEq ι] [DecidableEq D] [DecidableEq V] [DecidableEq E]
  [DecidableEq F]

/-- The restriction to the layer `i` of a permutation preserving layers. -/
def restrictPerm (P : Equiv.Perm (ι × D)) (hP : ∀ y, (P y).1 = y.1) (i : ι) : Equiv.Perm D where
  toFun d := (P (i, d)).2
  invFun d := (P.symm (i, d)).2
  left_inv d := by
    have h : (i, (P (i, d)).2) = P (i, d) := Prod.ext (hP (i, d)).symm rfl
    simp only [h, Equiv.symm_apply_apply]
  right_inv d := by
    have h1 : (P.symm (i, d)).1 = i := by
      have := hP (P.symm (i, d))
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    have h : (i, (P.symm (i, d)).2) = P.symm (i, d) := Prod.ext h1.symm rfl
    simp only [h, Equiv.apply_symm_apply]

theorem restrictPerm_apply (P : Equiv.Perm (ι × D)) (hP : ∀ y, (P y).1 = y.1) (i : ι) (d : D) :
    P (i, d) = (i, restrictPerm P hP i d) :=
  Prod.ext (hP _) rfl

/-- All positions of a cycle of a layer-preserving permutation lie in one layer. -/
theorem cycle_layer {U : Type} {P : Equiv.Perm (ι × D)} (hP : ∀ y, (P y).1 = y.1)
    {u : ι × D → U} {x : U} (c : CycleCoordinates P u x) (j : Fin (c.n + 2)) :
    (c.pos j).1 = (c.pos 0).1 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih => rw [← Fin.coeSucc_eq_succ, ← c.succ, hP, ih]

/-- The restriction of a cycle lying in the layer `i`. -/
def cycleRestrict {U U' : Type} {P : Equiv.Perm (ι × D)} {u' : ι × D → U'} {x' : U'}
    (c : CycleCoordinates P u' x') (i : ι) (hi : ∀ j, (c.pos j).1 = i) (q : Equiv.Perm D)
    (hq : ∀ d, P (i, d) = (i, q d)) (u : D → U) (x : U) (hu : ∀ d, u d = x ↔ u' (i, d) = x') :
    CycleCoordinates q u x where
  n := c.n
  pos j := (c.pos j).2
  inj j j' h := c.inj (Prod.ext ((hi j).trans (hi j').symm) h)
  cover d := by
    rw [hu, c.cover]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, by rw [hj]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, Prod.ext (hi j) rfl⟩
  succ j := by
    have h : c.pos j = (i, (c.pos j).2) := Prod.ext (hi j) rfl
    have := c.succ j
    rw [h, hq] at this
    rw [← this]

variable (R : RibbonData (ι × D) (ι × V) (ι × E) F) (rev : D → D) (vertex : D → V)
  (edge : D → E) (hrev : ∀ x, R.rev x = (x.1, rev x.2))
  (hvertex : ∀ x, R.vertex x = (x.1, vertex x.2)) (hedge : ∀ x, R.edge x = (x.1, edge x.2))

include hvertex in
theorem next_layer (x : ι × D) : (R.next x).1 = x.1 := by
  have := congrArg Prod.fst (R.vertex_next x)
  rwa [hvertex, hvertex] at this

include hrev in
theorem rev_layer (x : ι × D) : (R.rev x).1 = x.1 := by rw [hrev]

include hrev hvertex in
theorem face_layer (x : ι × D) : ((R.rev.trans R.next) x).1 = x.1 := by
  rw [Equiv.trans_apply, next_layer R vertex hvertex, rev_layer R rev hrev]

/-- The layer of a face. -/
def faceLayer (f : F) : ι := ((R.face_cycle f).pos 0).1

include hrev hvertex in
theorem face_layer_eq {x : ι × D} {f : F} (h : R.face x = f) : x.1 = faceLayer R f := by
  obtain ⟨j, rfl⟩ := ((R.face_cycle f).cover x).1 h
  exact cycle_layer (face_layer R rev vertex hrev hvertex) _ j

/-- The restriction of the rotation system to the layer `i`; its faces are the faces of the
layer `i`. -/
def restrict (i : ι) : RibbonData D V E {f : F // faceLayer R f = i} where
  next := restrictPerm R.next (next_layer R vertex hvertex) i
  rev := restrictPerm R.rev (rev_layer R rev hrev) i
  vertex := vertex
  edge := edge
  face d := ⟨R.face (i, d), (face_layer_eq R rev vertex hrev hvertex rfl).symm⟩
  rev_rev d := by
    have h := R.rev_rev (i, d)
    rw [restrictPerm_apply R.rev (rev_layer R rev hrev) i d,
      restrictPerm_apply R.rev (rev_layer R rev hrev) i] at h
    exact congrArg Prod.snd h
  vertex_next d := by
    have h := R.vertex_next (i, d)
    rw [restrictPerm_apply R.next (next_layer R vertex hvertex) i d, hvertex, hvertex] at h
    exact congrArg Prod.snd h
  vertex_rev_ne d h := by
    apply R.vertex_rev_ne (i, d)
    rw [restrictPerm_apply R.rev (rev_layer R rev hrev) i d, hvertex, hvertex, h]
  edge_fibre d a := by
    have h := R.edge_fibre (i, d) (i, a)
    rw [restrictPerm_apply R.rev (rev_layer R rev hrev) i d, hedge, hedge] at h
    simpa using h
  edge_surj y := by
    obtain ⟨x, hx⟩ := R.edge_surj (i, y)
    rw [hedge] at hx
    refine ⟨x.2, ?_⟩
    exact congrArg Prod.snd hx
  face_next_rev d := by
    apply Subtype.ext
    change R.face (i, _) = R.face (i, d)
    rw [← restrictPerm_apply, ← restrictPerm_apply, R.face_next_rev]
  vertex_cycle v := cycleRestrict (R.vertex_cycle (i, v)) i
    (fun j => by
      have := ((R.vertex_cycle (i, v)).cover _).2 ⟨j, rfl⟩
      rw [hvertex] at this
      exact congrArg Prod.fst this)
    _ (fun d => restrictPerm_apply _ _ i d) vertex v
    (fun d => by rw [hvertex]; simp)
  face_cycle f := cycleRestrict (R.face_cycle f.1) i
    (fun j => (face_layer_eq R rev vertex hrev hvertex
      (((R.face_cycle f.1).cover _).2 ⟨j, rfl⟩)).trans f.2)
    _ (fun d => by
      rw [Equiv.trans_apply, restrictPerm_apply R.rev (rev_layer R rev hrev) i d,
        restrictPerm_apply R.next (next_layer R vertex hvertex) i]
      rfl)
    _ f (fun d => Subtype.ext_iff)

theorem restrict_vertex (i : ι) (d : D) :
    (restrict R rev vertex edge hrev hvertex hedge i).vertex d = vertex d := rfl

theorem restrict_edge (i : ι) (d : D) :
    (restrict R rev vertex edge hrev hvertex hedge i).edge d = edge d := rfl

theorem restrict_rev (i : ι) (d : D) :
    (restrict R rev vertex edge hrev hvertex hedge i).rev d = rev d := by
  have h := restrictPerm_apply R.rev (rev_layer R rev hrev) i d
  rw [hrev] at h
  exact (congrArg Prod.snd h).symm

/-- The Euler characteristic of the capped ribbon surface of a rotation system of a disjoint
union is the sum of those of its layers. -/
theorem eulerChar_eq_sum [Fintype ι] [Fintype D] [Fintype V] [Fintype E] [Fintype F] :
    R.surface.eulerChar =
      ∑ i, (restrict R rev vertex edge hrev hvertex hedge i).surface.eulerChar := by
  simp only [RibbonData.eulerChar_ribbon]
  have hF : Fintype.card F = ∑ i, Fintype.card {f : F // faceLayer R f = i} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (faceLayer R)).symm
  simp only [Fintype.card_prod, hF, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring

end Restrict

end HananiTutteGenusThree.Corollary
