import RandomThresholds.TopologyPaths

/-! Actual triangular edge-homotopy groups and elementary relator removal. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F)

/-- Restrict the face set while retaining the genuine edges and vertices. -/
def restrictFaces (P : Set F) : TriComplex V E P where
  endpoint := X.endpoint
  endpoint_ne := X.endpoint_ne
  boundary f := X.boundary f.1
  cyclic f := X.cyclic f.1
  edge_inj f := X.edge_inj f.1
  corner_inj f := X.corner_inj f.1

variable {X}

/-- Walks depend only on the oriented endpoint maps and not on the faces. -/
theorem walk_transport {G : Type*} (Y : TriComplex V E G)
    (he : X.endpoint = Y.endpoint)
    {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) :
    Y.Walk a b w := by
  induction hw with
  | nil => exact .nil _
  | cons d hp ih =>
    have hs : X.start d = Y.start d := by simp [start, he]
    have hf : X.finish d = Y.finish d := by simp [finish, start, he]
    rw [hf] at ih
    rw [hs]
    exact .cons d ih

variable (X)

theorem restrict_walk_iff (P : Set F) {a b : V} {w : List (Dart E)} :
    (X.restrictFaces P).Walk a b w ↔ X.Walk a b w :=
  ⟨walk_transport (X := X.restrictFaces P) X rfl, walk_transport (X := X) (X.restrictFaces P) rfl⟩

theorem restrict_pathRel (P : Set F) {a b : V} {u v : List (Dart E)}
    (h : (X.restrictFaces P).PathRel a b u v) : X.PathRel a b u v := by
  induction h with
  | refl h => exact .refl ((X.restrict_walk_iff P).mp h)
  | spur d => exact .spur d
  | triangle f => exact .triangle f.1
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | append _ _ ih₁ ih₂ => exact .append ih₁ ih₂

/-- The exact relator redundancy criterion: a face restriction whose removed
boundary words already contract has exactly the original path relation. -/
theorem pathRel_restrict_iff (P : Set F)
    (hrem : ∀ f : F, f ∉ P →
      (X.restrictFaces P).PathRel (X.start (X.boundary f 0))
        (X.start (X.boundary f 0)) (X.faceWord f) [])
    {a b : V} {u v : List (Dart E)} :
    (X.restrictFaces P).PathRel a b u v ↔ X.PathRel a b u v := by
  refine ⟨X.restrict_pathRel P, ?_⟩
  intro h
  induction h with
  | refl h => exact .refl ((X.restrict_walk_iff P).mpr h)
  | spur d => exact .spur d
  | triangle f =>
    by_cases hf : f ∈ P
    · exact PathRel.triangle (X := X.restrictFaces P) ⟨f, hf⟩
    · exact hrem f hf
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | append _ _ ih₁ ih₂ => exact .append ih₁ ih₂

/-- Removing a face whose boundary is already null does not merely preserve
rational homology; it preserves every edge-homotopy class. -/
theorem delete_one_face_pathRel (f : F)
    (h : (X.restrictFaces {g | g ≠ f}).PathRel
      (X.start (X.boundary f 0)) (X.start (X.boundary f 0)) (X.faceWord f) [])
    {a b : V} {u v : List (Dart E)} :
    (X.restrictFaces {g | g ≠ f}).PathRel a b u v ↔ X.PathRel a b u v := by
  apply X.pathRel_restrict_iff
  intro g hg
  have hg' : g = f := not_ne_iff.mp hg
  subst g
  exact h

/-- The group inversion word reverses order and directions. -/
def reverseWord (w : List (Dart E)) : List (Dart E) := w.reverse.map Dart.rev

@[simp] theorem reverseWord_nil : reverseWord ([] : List (Dart E)) = [] := rfl

@[simp] theorem reverseWord_cons (d : Dart E) (w : List (Dart E)) :
    reverseWord (d :: w) = reverseWord w ++ [d.rev] := by
  simp [reverseWord]

@[simp] theorem reverseWord_append (w z : List (Dart E)) :
    reverseWord (w ++ z) = reverseWord z ++ reverseWord w := by
  simp [reverseWord]

@[simp] theorem reverseWord_reverseWord (w : List (Dart E)) :
    reverseWord (reverseWord w) = w := by
  induction w with
  | nil => rfl
  | cons d w ih => simp [ih]

theorem Walk.reverse {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) :
    X.Walk b a (reverseWord w) := by
  induction hw with
  | nil => exact .nil _
  | cons d hp ih =>
    rw [reverseWord_cons]
    have hd := Walk.single (X := X) d.rev
    rw [X.start_rev, X.finish_rev] at hd
    exact ih.append hd

theorem Walk.reverse_cancel_left {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) :
    X.PathRel b b (reverseWord w ++ w) [] := by
  induction hw with
  | nil => exact .refl (.nil _)
  | cons d hp ih =>
    rw [reverseWord_cons]
    have hs : X.PathRel (X.finish d) (X.finish d) [d.rev, d] [] := by
      simpa using PathRel.spur (X := X) d.rev
    have ht := PathRel.append (.refl (Walk.reverse X hp)) (PathRel.append hs (.refl hp))
    exact .trans (by simpa [List.append_assoc] using ht) ih

theorem Walk.reverse_cancel_right {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) :
    X.PathRel a a (w ++ reverseWord w) [] := by
  simpa using Walk.reverse_cancel_left X (Walk.reverse X hw)

/-- Inversion respects triangular edge-homotopy. This argument derives
cancellation from the spur relations rather than introducing independent
relations for reverse orientations. -/
theorem PathRel.reverse {a b : V} {u v : List (Dart E)} (h : X.PathRel a b u v) :
    X.PathRel b a (reverseWord u) (reverseWord v) := by
  obtain ⟨hu, hv⟩ := h.valid
  have hr := PathRel.append (.refl (Walk.reverse X hu)) (PathRel.append h (.refl (Walk.reverse X hv)))
  have h1 : X.PathRel b a (reverseWord u ++ (u ++ reverseWord v)) (reverseWord v) := by
    simpa [List.append_assoc] using PathRel.append (Walk.reverse_cancel_left X hu) (.refl (Walk.reverse X hv))
  have h2 : X.PathRel b a (reverseWord u ++ (v ++ reverseWord v)) (reverseWord u) := by
    simpa using PathRel.append (.refl (Walk.reverse X hu)) (Walk.reverse_cancel_right X hv)
  exact .trans (.symm h2) (.trans (.symm hr) h1)

/-- Concatenation and inversion on the actual based edge-loop group. -/
def loopMul (a : V) : X.EdgeLoopClass a → X.EdgeLoopClass a → X.EdgeLoopClass a :=
  Quotient.map₂ (fun u v => ⟨u.1 ++ v.1, u.2.append v.2⟩)
    (fun _ _ hu _ _ hv => PathRel.append hu hv)

def loopOne (a : V) : X.EdgeLoopClass a :=
  Quotient.mk _ ⟨[], .nil a⟩

def loopInv (a : V) : X.EdgeLoopClass a → X.EdgeLoopClass a :=
  Quotient.map (fun u => ⟨reverseWord u.1, Walk.reverse X u.2⟩)
    (fun _ _ h => PathRel.reverse X h)

instance loopGroup (a : V) : Group (X.EdgeLoopClass a) where
  mul := X.loopMul a
  one := X.loopOne a
  inv := X.loopInv a
  mul_assoc := by
    intro u v w
    induction u using Quotient.inductionOn with
    | _ u =>
      induction v using Quotient.inductionOn with
      | _ v =>
        induction w using Quotient.inductionOn with
        | _ w =>
          change Quotient.mk (X.edgeLoopSetoid a) ⟨(u.1 ++ v.1) ++ w.1, _⟩ =
            Quotient.mk (X.edgeLoopSetoid a) ⟨u.1 ++ (v.1 ++ w.1), _⟩
          congr 1
          exact Subtype.ext (List.append_assoc _ _ _)
  one_mul := by
    intro u
    induction u using Quotient.inductionOn with
    | _ u => rfl
  mul_one := by
    intro u
    induction u using Quotient.inductionOn with
    | _ u =>
      change Quotient.mk _ ⟨u.1 ++ [], _⟩ = Quotient.mk _ u
      congr 1
      exact Subtype.ext (List.append_nil _)
  inv_mul_cancel := by
    intro u
    induction u using Quotient.inductionOn with
    | _ u =>
      apply Quotient.sound
      exact Walk.reverse_cancel_left X u.2

variable {C : Type*} (cls : V → C) [LinearOrder C]

/-- The faithful digon quotient induces a genuine group homomorphism on the
triangular multigraph's based edge-loop groups. -/
def projectLoopHom (a : V) :
    X.EdgeLoopClass a →* (X.digonQuotient cls).EdgeLoopClass (cls a) where
  toFun := X.projectLoopClass cls a
  map_one' := rfl
  map_mul' u v := by
    induction u using Quotient.inductionOn with
    | _ u =>
      induction v using Quotient.inductionOn with
      | _ v =>
        change Quotient.mk ((X.digonQuotient cls).edgeLoopSetoid (cls a)) ⟨X.projectWord cls (u.1 ++ v.1), _⟩ =
          Quotient.mk ((X.digonQuotient cls).edgeLoopSetoid (cls a)) ⟨X.projectWord cls u.1 ++ X.projectWord cls v.1, _⟩
        congr 1
        exact Subtype.ext (X.projectWord_append cls u.1 v.1)

theorem projectLoopHom_surjective (hc : X.ConnectedFibers cls) (a : V) :
    Function.Surjective (X.projectLoopHom cls a) :=
  X.projectLoopClass_surjective cls hc a

theorem quotient_trivial_of_trivial (hc : X.ConnectedFibers cls) (a : V)
    [Subsingleton (X.EdgeLoopClass a)] :
    Subsingleton ((X.digonQuotient cls).EdgeLoopClass (cls a)) :=
  (X.projectLoopHom_surjective cls hc a).subsingleton

end TriComplex
end RandomThresholds
