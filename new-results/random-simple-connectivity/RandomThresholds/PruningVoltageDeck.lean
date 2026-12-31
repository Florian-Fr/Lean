import RandomThresholds.PruningUniversalWordCover

/-! Genuine deck permutations on all lifted vertices, edges and faces;
the fiberwise action is regular, and the full incidence flags lift uniquely. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex

variable {V E F G : Type*} [Group G]
variable (X : TriComplex V E F) (φ : E → G)
variable (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1)

def deckPerm (g : G) (T : Type*) : Equiv.Perm (G × T) where
  toFun x := (g*x.1,x.2)
  invFun x := (g⁻¹*x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem deckPerm_one (T : Type*) (x : G × T) : deckPerm 1 T x = x := by
  rcases x with ⟨a,b⟩
  simp [deckPerm]

theorem deckPerm_mul (g h : G) (T : Type*) (x : G × T) :
    deckPerm (g*h) T x = deckPerm g T (deckPerm h T x) := by
  rcases x with ⟨a,b⟩
  simp [deckPerm,mul_assoc]

theorem deckPerm_regular (T : Type*) {x y : G × T} (h : x.2 = y.2) :
    ∃! g : G, deckPerm g T x = y := by
  refine ⟨y.1*x.1⁻¹,?_,?_⟩
  · exact Prod.ext (by change (y.1*x.1⁻¹)*x.1 = y.1; group) h
  · intro g hg
    have hh := congrArg Prod.fst hg
    change g*x.1 = y.1 at hh
    calc
      g = (g*x.1)*x.1⁻¹ := by group
      _ = y.1*x.1⁻¹ := by rw [hh]

theorem deck_endpoint (g : G) (e : G × E) (b : Bool) :
    (X.voltageCover φ hφ).endpoint (deckPerm g E e) b =
      deckPerm g V ((X.voltageCover φ hφ).endpoint e b) := by
  cases b <;> simp [voltageCover,voltageEndpoint,deckPerm,mul_assoc]

def deckDart (g : G) (d : Dart (G × E)) : Dart (G × E) :=
  (deckPerm g E d.1,d.2)

theorem deck_boundary (g : G) (f : G × F) (i : Fin 3) :
    (X.voltageCover φ hφ).boundary (deckPerm g F f) i =
      deckDart g ((X.voltageCover φ hφ).boundary f i) := by
  have h (a : G) (d : Dart E) : liftDart φ (g*a) d = deckDart g (liftDart φ a d) := by
    rcases d with ⟨e,b⟩
    cases b <;> simp [liftDart, deckDart,deckPerm,mul_assoc]
  change liftDart φ ((g * f.1) * X.faceVoltage φ f.2 i) (X.boundary f.2 i) = _
  rw [mul_assoc,h]
  rfl

/-- Given a lifted corner over a specified base corner, exactly one
actual face lift has that corner. -/
theorem face_lift_unique_corner (f : F) (i : Fin 3) (g : G) :
    ∃! t : G, (X.voltageCover φ hφ).start ((X.voltageCover φ hφ).boundary (t,f) i) =
      (g,X.start (X.boundary f i)) := by
  have h (t : G) : (X.voltageCover φ hφ).start ((X.voltageCover φ hφ).boundary (t,f) i) =
      (t * X.faceVoltage φ f i,X.start (X.boundary f i)) :=
    X.cover_start φ hφ _ _
  refine ⟨g * (X.faceVoltage φ f i)⁻¹,?_,?_⟩
  · change (X.voltageCover φ hφ).start ((X.voltageCover φ hφ).boundary (_,f) i) = _
    rw [h]
    simp [mul_assoc]
  · intro t ht
    rw [h] at ht
    have he := congrArg Prod.fst ht
    change t * X.faceVoltage φ f i = g at he
    calc
      t = (t * X.faceVoltage φ f i) * (X.faceVoltage φ f i)⁻¹ := by group
      _ = _ := by rw [he]

/-- Given a lifted edge and a base face containing that specified edge,
exactly one lifted face has the specified lifted side. -/
theorem face_lift_unique_side (f : F) (i : Fin 3) (g : G) :
    ∃! t : G, (X.voltageCover φ hφ).boundary (t,f) i =
      ((g,(X.boundary f i).1),(X.boundary f i).2) := by
  let d := ((g,(X.boundary f i).1),(X.boundary f i).2)
  let a := ((X.voltageCover φ hφ).start d).1
  have hbase : projectCoverDart d = X.boundary f i := rfl
  have hs : (X.voltageCover φ hφ).start d = (a,X.start (X.boundary f i)) := rfl
  obtain ⟨t,ht,hu⟩ := X.face_lift_unique_corner φ hφ f i a
  refine ⟨t,?_,?_⟩
  · have h₁ := X.liftDart_unique φ hφ a (X.boundary f i) d hbase hs
    have h₂ := X.liftDart_unique φ hφ a (X.boundary f i)
      ((X.voltageCover φ hφ).boundary (t,f) i) rfl ht
    exact h₂.trans h₁.symm
  · intro k hk
    apply hu
    rw [hk]
    exact hs

#print axioms deckPerm_regular
#print axioms deck_boundary
#print axioms face_lift_unique_corner
#print axioms face_lift_unique_side

end RandomThresholds.TriComplex
