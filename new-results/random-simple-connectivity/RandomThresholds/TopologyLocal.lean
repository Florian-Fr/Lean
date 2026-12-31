import RandomThresholds.TopologyGroupoid

/-! Local actual edge-word classes of an edge or a triangular cell. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F)

def corner (f : F) (i : Fin 3) : V := X.start (X.boundary f i)

theorem corner_injective (f : F) : Function.Injective (X.corner f) := X.corner_inj f

theorem corner_finish (f : F) (i : Fin 3) :
    X.finish (X.boundary f i) = X.corner f (i+1) := X.finish_boundary_cycle f i

/-- The canonical side class, with its endpoint written as the next corner. -/
def sideClass (f : F) (i : Fin 3) : X.WordClass (X.corner f i) (X.corner f (i+1)) :=
  WordClass.mk (X.corner_finish f i ▸ Walk.single (X := X) (X.boundary f i))

/-- Three consecutive canonical side classes multiply to the identity,
by the actual triangular relator. -/
theorem sideClass_cycle (f : F) :
    ((X.sideClass f 0).comp (X.sideClass f 1)).comp (X.sideClass f 2) =
      WordClass.id (X.corner f 0) := by
  exact WordClass.sound (PathRel.triangle (X := X) f)

/-- Canonical corner potential from corner zero; the third corner is reached
by the inverse of the last actual side. -/
def cornerPotential (f : F) (i : Fin 3) : X.WordClass (X.corner f 0) (X.corner f i) :=
  Fin.cases (motive := fun j => X.WordClass (X.corner f 0) (X.corner f j))
    (WordClass.id _) (fun j => Fin.cases (motive := fun k =>
      X.WordClass (X.corner f 0) (X.corner f k.succ))
      (X.sideClass f 0) (fun k => Fin.cases (motive := fun l =>
        X.WordClass (X.corner f 0) (X.corner f l.succ.succ))
        ((X.sideClass f 2).inv) (fun l => (Fin.elim0 (α := False) l).elim) k) j) i

@[simp] theorem cornerPotential_zero (f : F) : X.cornerPotential f 0 = WordClass.id _ := rfl
@[simp] theorem cornerPotential_one (f : F) : X.cornerPotential f 1 = X.sideClass f 0 := rfl
@[simp] theorem cornerPotential_two (f : F) : X.cornerPotential f 2 = (X.sideClass f 2).inv := rfl

theorem cornerPotential_step (f : F) (i : Fin 3) :
    (X.cornerPotential f i).comp (X.sideClass f i) = X.cornerPotential f (i+1) := by
  fin_cases i
  · change (WordClass.id _).comp (X.sideClass f 0) = X.sideClass f 0
    exact WordClass.id_comp _
  · change (X.sideClass f 0).comp (X.sideClass f 1) = (X.sideClass f 2).inv
    have h := X.sideClass_cycle f
    have hh := congrArg (fun u => WordClass.comp u (X.sideClass f 2).inv) h
    rw [WordClass.comp_assoc, WordClass.comp_inv, WordClass.comp_id, WordClass.id_comp] at hh
    exact hh
  · change (X.sideClass f 2).inv.comp (X.sideClass f 2) = WordClass.id _
    exact WordClass.inv_comp _

/-- A side class is the difference of its two corner potentials. -/
theorem sideClass_potential (f : F) (i : Fin 3) :
    X.sideClass f i = (X.cornerPotential f i).inv.comp (X.cornerPotential f (i+1)) := by
  rw [← X.cornerPotential_step f i, ← WordClass.comp_assoc, WordClass.inv_comp, WordClass.id_comp]

/-- The reversed side has the reversed potential difference. -/
theorem sideClass_inv_potential (f : F) (i : Fin 3) :
    (X.sideClass f i).inv = (X.cornerPotential f (i+1)).inv.comp (X.cornerPotential f i) := by
  rw [X.sideClass_potential, WordClass.inv_comp_distrib, WordClass.inv_inv]


def IsCorner (f : F) (v : V) : Prop := ∃ i, v = X.corner f i

noncomputable def potentialAt (f : F) (v : V) (h : X.IsCorner f v) :
    X.WordClass (X.corner f 0) v :=
  (Classical.choose_spec h).symm ▸ X.cornerPotential f (Classical.choose h)

theorem potentialAt_corner (f : F) (i : Fin 3) (h : X.IsCorner f (X.corner f i)) :
    X.potentialAt f (X.corner f i) h = X.cornerPotential f i := by
  have haux (j : Fin 3) (hj : X.corner f i = X.corner f j) :
      (hj.symm ▸ X.cornerPotential f j) = X.cornerPotential f i := by
    have he := X.corner_injective f hj
    subst j
    rfl
  exact haux (Classical.choose h) (Classical.choose_spec h)

theorem corners_of_dart (f : F) (d : Dart E)
    (h : ∃ i, d.1 = (X.boundary f i).1) :
    X.IsCorner f (X.start d) ∧ X.IsCorner f (X.finish d) := by
  obtain ⟨i,hi⟩ := h
  have hd : d = X.boundary f i ∨ d = (X.boundary f i).rev := by
    rcases d with ⟨e,b⟩
    change e = (X.boundary f i).1 at hi
    subst e
    cases b <;> cases hb : (X.boundary f i).2 <;> simp [Dart.rev,hb] <;>
      (apply Prod.ext <;> simp [hb])
  rcases hd with rfl | rfl
  · exact ⟨⟨i,rfl⟩, ⟨i+1,X.corner_finish f i⟩⟩
  · exact ⟨⟨i+1, X.corner_finish f i⟩,⟨i,X.finish_rev _⟩⟩

theorem potentialAt_transport (f : F) (i j : Fin 3)
    (a b : V) (ha : a = X.corner f i) (hb : b = X.corner f j)
    (hs : X.IsCorner f a) (ht : X.IsCorner f b)
    {w : List (Dart E)} (hw : X.Walk a b w)
    (he : WordClass.mk (ha ▸ hb ▸ hw) =
      (X.cornerPotential f i).inv.comp (X.cornerPotential f j)) :
    WordClass.mk hw = (X.potentialAt f a hs).inv.comp (X.potentialAt f b ht) := by
  subst a
  subst b
  rw [X.potentialAt_corner, X.potentialAt_corner]
  exact he

theorem potentialAt_dart (f : F) (d : Dart E)
    (h : ∃ i, d.1 = (X.boundary f i).1)
    (hs : X.IsCorner f (X.start d)) (ht : X.IsCorner f (X.finish d)) :
    WordClass.ofDart (X := X) d =
      (X.potentialAt f _ hs).inv.comp (X.potentialAt f _ ht) := by
  obtain ⟨i,hi⟩ := h
  have hd : d = X.boundary f i ∨ d = (X.boundary f i).rev := by
    rcases d with ⟨e,b⟩
    change e = (X.boundary f i).1 at hi
    subst e
    cases b <;> cases hb : (X.boundary f i).2 <;> simp [Dart.rev,hb] <;>
      (apply Prod.ext <;> simp [hb])
  rcases hd with rfl | rfl
  · exact X.potentialAt_transport f i (i+1) _ _ rfl (X.corner_finish f i) hs ht
      (Walk.single _) (X.sideClass_potential f i)
  · apply X.potentialAt_transport f (i+1) i _ _ (X.corner_finish f i) (X.finish_rev _) hs ht
    have hp := X.sideClass_inv_potential f i
    exact hp


/-- Every actual edge walk staying in a single genuine triangular cell
has its class determined solely by its endpoints. -/
theorem face_walk_class (f : F) {a b : V} {w : List (Dart E)} (hw : X.Walk a b w)
    (hc : ∀ d ∈ w, ∃ i : Fin 3, d.1 = (X.boundary f i).1)
    (ha : X.IsCorner f a) (hb : X.IsCorner f b) :
    WordClass.mk hw = (X.potentialAt f a ha).inv.comp (X.potentialAt f b hb) := by
  induction hw with
  | nil => exact (WordClass.inv_comp _).symm
  | @cons d b w hp ih =>
    have hd := hc d (List.mem_cons_self ..)
    have hf := (X.corners_of_dart f d hd).2
    have hrest : ∀ e ∈ w, ∃ i : Fin 3, e.1 = (X.boundary f i).1 := fun e he =>
      hc e (List.mem_cons_of_mem _ he)
    change (WordClass.ofDart (X := X) d).comp (WordClass.mk hp) = _
    rw [X.potentialAt_dart f d hd ha hf, ih hrest hf hb,
      WordClass.comp_assoc, ← WordClass.comp_assoc (X.potentialAt f _ hf),
      WordClass.comp_inv, WordClass.id_comp]

/-- The potential on an actual edge with its false endpoint as base. -/
def edgePotential (e : E) (b : Bool) : X.WordClass (X.endpoint e false) (X.endpoint e b) :=
  match b with
  | false => WordClass.id _
  | true => WordClass.ofDart (X := X) (e,false)

def IsEndpoint (e : E) (v : V) : Prop := ∃ b, v = X.endpoint e b

noncomputable def edgePotentialAt (e : E) (v : V) (h : X.IsEndpoint e v) :
    X.WordClass (X.endpoint e false) v :=
  (Classical.choose_spec h).symm ▸ X.edgePotential e (Classical.choose h)

theorem endpoint_injective (e : E) : Function.Injective (X.endpoint e) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact (X.endpoint_ne e h).elim |
    exact (X.endpoint_ne e h.symm).elim

theorem edgePotentialAt_endpoint (e : E) (b : Bool) (h : X.IsEndpoint e (X.endpoint e b)) :
    X.edgePotentialAt e (X.endpoint e b) h = X.edgePotential e b := by
  have haux (c : Bool) (hc : X.endpoint e b = X.endpoint e c) :
      (hc.symm ▸ X.edgePotential e c) = X.edgePotential e b := by
    have he := X.endpoint_injective e hc
    subst c
    rfl
  exact haux (Classical.choose h) (Classical.choose_spec h)

theorem edgePotentialAt_dart (e : E) (d : Dart E) (he : d.1 = e)
    (ha : X.IsEndpoint e (X.start d)) (hb : X.IsEndpoint e (X.finish d)) :
    WordClass.ofDart (X := X) d =
      (X.edgePotentialAt e _ ha).inv.comp (X.edgePotentialAt e _ hb) := by
  rcases d with ⟨k,b⟩
  change k = e at he
  subst k
  cases b
  · change X.IsEndpoint e (X.endpoint e false) at ha
    change X.IsEndpoint e (X.endpoint e true) at hb
    change WordClass.ofDart (X := X) (e,false) =
      (X.edgePotentialAt e (X.endpoint e false) ha).inv.comp
        (X.edgePotentialAt e (X.endpoint e true) hb)
    rw [X.edgePotentialAt_endpoint, X.edgePotentialAt_endpoint]
    change WordClass.ofDart (X := X) (e,false) =
      (WordClass.id _).inv.comp (WordClass.ofDart (X := X) (e,false))
    rw [WordClass.inv_id, WordClass.id_comp]
  · change X.IsEndpoint e (X.endpoint e true) at ha
    change X.IsEndpoint e (X.endpoint e false) at hb
    change WordClass.ofDart (X := X) (e,true) =
      (X.edgePotentialAt e (X.endpoint e true) ha).inv.comp
        (X.edgePotentialAt e (X.endpoint e false) hb)
    rw [X.edgePotentialAt_endpoint, X.edgePotentialAt_endpoint]
    change WordClass.ofDart (X := X) (e,true) =
      (WordClass.ofDart (X := X) (e,false)).inv.comp (WordClass.id _)
    rw [WordClass.comp_id]
    rfl

theorem edge_walk_class (e : E) {a b : V} {w : List (Dart E)} (hw : X.Walk a b w)
    (hc : ∀ d ∈ w, d.1 = e)
    (ha : X.IsEndpoint e a) (hb : X.IsEndpoint e b) :
    WordClass.mk hw = (X.edgePotentialAt e a ha).inv.comp (X.edgePotentialAt e b hb) := by
  induction hw with
  | nil => exact (WordClass.inv_comp _).symm
  | @cons d b w hp ih =>
    have hd := hc d (List.mem_cons_self ..)
    have hf : X.IsEndpoint e (X.finish d) := ⟨!d.2, by simp [finish,start,Dart.rev,hd]⟩
    have hrest : ∀ k ∈ w, k.1 = e := fun k hk => hc k (List.mem_cons_of_mem _ hk)
    change (WordClass.ofDart (X := X) d).comp (WordClass.mk hp) = _
    rw [X.edgePotentialAt_dart e d hd ha hf, ih hrest hf hb,
      WordClass.comp_assoc, ← WordClass.comp_assoc (X.edgePotentialAt e _ hf),
      WordClass.comp_inv, WordClass.id_comp]

end TriComplex
end RandomThresholds
