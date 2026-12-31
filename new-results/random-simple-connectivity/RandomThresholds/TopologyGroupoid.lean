import RandomThresholds.TopologyReduction

/-! A concrete groupoid of actual edge-word classes. -/

set_option linter.unusedSectionVars false

namespace RandomThresholds
namespace TriComplex

variable {V E F : Type*} (X : TriComplex V E F)

abbrev EdgeWord (a b : V) := {w : List (Dart E) // X.Walk a b w}

def edgeWordSetoid (a b : V) : Setoid (X.EdgeWord a b) where
  r u v := X.PathRel a b u.1 v.1
  iseqv := ⟨fun u => .refl u.2, fun h => .symm h, fun h₁ h₂ => .trans h₁ h₂⟩

def WordClass (a b : V) := Quotient (X.edgeWordSetoid a b)

namespace WordClass

variable {X}

def mk {a b : V} {w : List (Dart E)} (h : X.Walk a b w) : X.WordClass a b :=
  Quotient.mk _ ⟨w,h⟩

def id (a : V) : X.WordClass a a := mk (.nil a)

def comp {a b c : V} : X.WordClass a b → X.WordClass b c → X.WordClass a c :=
  Quotient.map₂ (fun u v => ⟨u.1 ++ v.1, u.2.append v.2⟩)
    (fun _ _ hu _ _ hv => PathRel.append hu hv)

def inv {a b : V} : X.WordClass a b → X.WordClass b a :=
  Quotient.map (fun u => ⟨reverseWord u.1, Walk.reverse X u.2⟩) (fun _ _ h => PathRel.reverse X h)

theorem sound {a b : V} {u v : List (Dart E)} (h : X.PathRel a b u v) :
    mk h.valid.1 = mk h.valid.2 := Quotient.sound h

@[simp] theorem comp_mk {a b c : V} {u v : List (Dart E)}
    (hu : X.Walk a b u) (hv : X.Walk b c v) :
    comp (mk hu) (mk hv) = mk (hu.append hv) := rfl

@[simp] theorem inv_mk {a b : V} {u : List (Dart E)} (hu : X.Walk a b u) :
    inv (mk hu) = mk (Walk.reverse X hu) := rfl

@[simp] theorem id_comp {a b : V} (u : X.WordClass a b) : comp (id a) u = u := by
  induction u using Quotient.inductionOn with
  | _ u => rfl

@[simp] theorem comp_id {a b : V} (u : X.WordClass a b) : comp u (id b) = u := by
  induction u using Quotient.inductionOn with
  | _ u =>
    change Quotient.mk (X.edgeWordSetoid a b) ⟨u.1 ++ [],_⟩ = Quotient.mk _ u
    congr 1
    exact Subtype.ext (List.append_nil _)

theorem comp_assoc {a b c d : V} (u : X.WordClass a b) (v : X.WordClass b c)
    (w : X.WordClass c d) : comp (comp u v) w = comp u (comp v w) := by
  induction u using Quotient.inductionOn with
  | _ u =>
    induction v using Quotient.inductionOn with
    | _ v =>
      induction w using Quotient.inductionOn with
      | _ w =>
        change Quotient.mk (X.edgeWordSetoid a d) ⟨(u.1 ++ v.1) ++ w.1,_⟩ =
          Quotient.mk (X.edgeWordSetoid a d) ⟨u.1 ++ (v.1 ++ w.1),_⟩
        congr 1
        exact Subtype.ext (List.append_assoc _ _ _)

@[simp] theorem comp_inv {a b : V} (u : X.WordClass a b) : comp u (inv u) = id a := by
  induction u using Quotient.inductionOn with
  | _ u => exact sound (Walk.reverse_cancel_right X u.2)

@[simp] theorem inv_comp {a b : V} (u : X.WordClass a b) : comp (inv u) u = id b := by
  induction u using Quotient.inductionOn with
  | _ u => exact sound (Walk.reverse_cancel_left X u.2)

@[simp] theorem inv_inv {a b : V} (u : X.WordClass a b) : inv (inv u) = u := by
  induction u using Quotient.inductionOn with
  | _ u =>
    change Quotient.mk (X.edgeWordSetoid a b) ⟨reverseWord (reverseWord u.1),_⟩ = Quotient.mk _ u
    congr 1
    exact Subtype.ext (reverseWord_reverseWord _)

theorem inv_comp_distrib {a b c : V} (u : X.WordClass a b) (v : X.WordClass b c) :
    inv (comp u v) = comp (inv v) (inv u) := by
  induction u using Quotient.inductionOn with
  | _ u =>
    induction v using Quotient.inductionOn with
    | _ v =>
      change Quotient.mk (X.edgeWordSetoid c a) ⟨reverseWord (u.1 ++ v.1),_⟩ =
        Quotient.mk (X.edgeWordSetoid c a) ⟨reverseWord v.1 ++ reverseWord u.1,_⟩
      congr 1
      exact Subtype.ext (reverseWord_append _ _)

@[simp] theorem inv_id (a : V) : inv (id (X := X) a) = id a := rfl

theorem eq_of_mk {a b : V} {u v : List (Dart E)} (hu : X.Walk a b u)
    (hv : X.Walk a b v) (h : mk hu = mk hv) : X.PathRel a b u v :=
  Quotient.exact h

/-- Each actual dart denotes its length-one path class. -/
def ofDart (d : Dart E) : X.WordClass (X.start d) (X.finish d) :=
  mk (Walk.single d)

@[simp] theorem inv_ofDart (d : Dart E) :
    HEq (inv (ofDart (X := X) d)) (ofDart (X := X) d.rev) := by
  rcases d with ⟨e,b⟩
  cases b <;> rfl

end WordClass

/-- Any loop-class equality is the same word relation as the new groupoid. -/
def loopWordEquiv (a : V) : X.EdgeLoopClass a ≃ X.WordClass a a where
  toFun := Quotient.map (fun w => w) (fun _ _ h => h)
  invFun := Quotient.map (fun w => w) (fun _ _ h => h)
  left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
  right_inv := fun q => Quotient.inductionOn q (fun _ => rfl)

end TriComplex
end RandomThresholds
