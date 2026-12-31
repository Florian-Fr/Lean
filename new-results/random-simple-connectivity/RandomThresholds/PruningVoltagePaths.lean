import RandomThresholds.PruningVoltageCover

/-! Actual word lifting is unique and lifts all elementary homotopies. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex

variable {V E F G : Type*} [Group G]
variable (X : TriComplex V E F) (φ : E → G)
variable (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1)

theorem project_cover_walk {a b : G × V} {w : List (Dart (G × E))}
    (hw : (X.voltageCover φ hφ).Walk a b w) :
    X.Walk a.2 b.2 (w.map projectCoverDart) := by
  induction hw with
  | nil => exact .nil _
  | cons d h ih =>
    exact .cons (projectCoverDart d) ih

/-- The projected walk and initial lifted vertex determine every lifted
edge and the terminal fiber coordinate. -/
theorem cover_walk_eq_lift {a b : G × V} {w : List (Dart (G × E))}
    (hw : (X.voltageCover φ hφ).Walk a b w) :
    w = liftWord φ a.1 (w.map projectCoverDart) ∧
      b.1 = a.1 * wordValue φ (w.map projectCoverDart) := by
  induction hw with
  | nil => simp
  | cons d h ih =>
    have he := X.liftDart_unique φ hφ
      ((X.voltageCover φ hφ).start d).1 (projectCoverDart d) d rfl (by
        rcases d with ⟨⟨g,e⟩,c⟩
        cases c <;> rfl)
    have hf : ((X.voltageCover φ hφ).finish d).1 =
        ((X.voltageCover φ hφ).start d).1 * dartValue φ (projectCoverDart d) := by
      have hh := X.cover_finish φ hφ ((X.voltageCover φ hφ).start d).1 (projectCoverDart d)
      rw [← he] at hh
      exact congrArg Prod.fst hh
    constructor
    · simp only [List.map_cons, liftWord, List.cons.injEq]
      exact ⟨he,by rw [← hf]; exact ih.1⟩
    · simp only [List.map_cons, wordValue_cons]
      rw [ih.2,hf,mul_assoc]

/-- A spur lifts to an actual spur based at the chosen lifted vertex. -/
theorem liftWord_spur (g : G) (d : Dart E) :
    liftWord φ g [d,d.rev] = [liftDart φ g d,(liftDart φ g d).rev] := by
  simp only [liftWord, liftDart_rev]

/-- Every elementary edge-word homotopy lifts to the actual triangular
cover, including arbitrary concatenations and inverse moves. -/
theorem lift_pathRel {a b : V} {u v : List (Dart E)}
    (h : X.PathRel a b u v) (g : G) :
    (X.voltageCover φ hφ).PathRel (g,a) (g * wordValue φ u,b)
      (liftWord φ g u) (liftWord φ g v) := by
  induction h generalizing g with
  | refl h => exact .refl (X.liftWalk φ hφ h g)
  | spur d =>
    rw [liftWord_spur]
    have hs := PathRel.spur (X := X.voltageCover φ hφ) (liftDart φ g d)
    simpa [wordValue_cons,mul_assoc] using hs
  | triangle f =>
    rw [X.liftWord_face φ hφ, hφ, mul_one]
    have ht := PathRel.triangle (X := X.voltageCover φ hφ) (g,f)
    have hs : (X.voltageCover φ hφ).start ((X.voltageCover φ hφ).boundary (g,f) 0) =
        (g,X.start (X.boundary f 0)) := by
      change (X.voltageCover φ hφ).start (liftDart φ (g * X.faceVoltage φ f 0) _) = _
      simp [faceVoltage]
    rw [hs] at ht
    exact ht
  | symm h ih =>
    rw [← X.wordValue_pathRel φ hφ h]
    exact .symm (ih g)
  | trans h₁ h₂ ih₁ ih₂ =>
    have hh := ih₂ g
    rw [← X.wordValue_pathRel φ hφ h₁] at hh
    exact .trans (ih₁ g) hh
  | append h₁ h₂ ih₁ ih₂ =>
    rw [liftWord_append, liftWord_append, ← X.wordValue_pathRel φ hφ h₁,
      wordValue_append, ← mul_assoc]
    exact .append (ih₁ g) (ih₂ (g * wordValue φ _))

theorem project_cover_pathRel {a b : G × V} {u v : List (Dart (G × E))}
    (h : (X.voltageCover φ hφ).PathRel a b u v) :
    X.PathRel a.2 b.2 (u.map projectCoverDart) (v.map projectCoverDart) := by
  induction h with
  | refl h => exact .refl (X.project_cover_walk φ hφ h)
  | spur d => exact .spur (projectCoverDart d)
  | triangle f => exact .triangle f.2
  | symm h ih => exact .symm ih
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | append h₁ h₂ ih₁ ih₂ => simpa only [List.map_append] using PathRel.append ih₁ ih₂

#print axioms cover_walk_eq_lift
#print axioms lift_pathRel
#print axioms project_cover_pathRel

end RandomThresholds.TriComplex
