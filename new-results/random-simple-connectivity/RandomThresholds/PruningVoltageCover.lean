import RandomThresholds.TopologyPresentation

/-! The actual triangular voltage cover, retaining every base edge/face label.
For root-path voltages the fiber group is the actual based word group. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace RandomThresholds.TriComplex

variable {V E F G : Type*} [Group G]
variable (X : TriComplex V E F) (φ : E → G)

def voltageEndpoint (e : G × E) (b : Bool) : G × V :=
  (if b then e.1 * φ e.2 else e.1, X.endpoint e.2 b)

def liftDart (g : G) (d : Dart E) : Dart (G × E) :=
  ((if d.2 then g * (φ d.1)⁻¹ else g, d.1), d.2)

def liftWord : G → List (Dart E) → List (Dart (G × E))
  | _, [] => []
  | g,d::w => liftDart φ g d :: liftWord (g * dartValue φ d) w

@[simp] theorem liftDart_start (g : G) (d : Dart E) :
    X.voltageEndpoint φ (liftDart φ g d).1 d.2 = (g, X.start d) := by
  rcases d with ⟨e,b⟩
  cases b <;> simp [voltageEndpoint,liftDart,start,mul_assoc]

@[simp] theorem liftDart_finish (g : G) (d : Dart E) :
    X.voltageEndpoint φ (liftDart φ g d).1 (!d.2) =
      (g * dartValue φ d, X.finish d) := by
  rcases d with ⟨e,b⟩
  cases b <;> rfl

theorem liftDart_rev (g : G) (d : Dart E) :
    liftDart φ (g * dartValue φ d) d.rev = (liftDart φ g d).rev := by
  rcases d with ⟨e,b⟩
  cases b <;> simp [liftDart,dartValue,Dart.rev,mul_assoc]

def faceVoltage (f : F) (i : Fin 3) : G :=
  if i = 0 then 1 else if i = 1 then dartValue φ (X.boundary f 0)
    else dartValue φ (X.boundary f 0) * dartValue φ (X.boundary f 1)

def voltageBoundary (f : G × F) (i : Fin 3) : Dart (G × E) :=
  liftDart φ (f.1 * X.faceVoltage φ f.2 i) (X.boundary f.2 i)

variable (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1)

include hφ in
theorem voltage_cyclic (f : G × F) (i : Fin 3) :
    X.voltageEndpoint φ (X.voltageBoundary φ f i).1 (!(X.voltageBoundary φ f i).2) =
      X.voltageEndpoint φ (X.voltageBoundary φ f (i+1)).1 (X.voltageBoundary φ f (i+1)).2 := by
  change X.voltageEndpoint φ (liftDart φ _ (X.boundary f.2 i)).1
    (!(X.boundary f.2 i).2) =
      X.voltageEndpoint φ (liftDart φ _ (X.boundary f.2 (i+1))).1
      (X.boundary f.2 (i+1)).2
  rw [liftDart_finish, liftDart_start]
  apply Prod.ext
  · have hf := hφ f.2
    change dartValue φ (X.boundary f.2 0) *
      (dartValue φ (X.boundary f.2 1) * (dartValue φ (X.boundary f.2 2) * 1)) = 1 at hf
    simp only [mul_one] at hf
    fin_cases i <;> simp [faceVoltage, mul_assoc, hf]
  · exact X.cyclic f.2 i

/-- The actual regular triangular cover using group coordinates. -/
def voltageCover : TriComplex (G × V) (G × E) (G × F) where
  endpoint := X.voltageEndpoint φ
  endpoint_ne e h := X.endpoint_ne e.2 (congrArg Prod.snd h)
  boundary := X.voltageBoundary φ
  cyclic := X.voltage_cyclic φ hφ
  edge_inj f _i _j h := X.edge_inj f.2 (congrArg Prod.snd h)
  corner_inj f _i _j h := X.corner_inj f.2 (congrArg Prod.snd h)

@[simp] theorem cover_start (g : G) (d : Dart E) :
    (X.voltageCover φ hφ).start (liftDart φ g d) = (g,X.start d) :=
  X.liftDart_start φ g d

@[simp] theorem cover_finish (g : G) (d : Dart E) :
    (X.voltageCover φ hφ).finish (liftDart φ g d) =
      (g * dartValue φ d,X.finish d) :=
  X.liftDart_finish φ g d

def projectCoverDart (d : Dart (G × E)) : Dart E := (d.1.2,d.2)

@[simp] theorem project_liftDart (g : G) (d : Dart E) :
    projectCoverDart (liftDart φ g d) = d := rfl

/-- Each base dart has exactly one lift beginning at a specified fiber point. -/
theorem liftDart_unique (g : G) (d : Dart E) (e : Dart (G × E))
    (hp : projectCoverDart e = d)
    (hs : (X.voltageCover φ hφ).start e = (g,X.start d)) :
    e = liftDart φ g d := by
  rcases e with ⟨⟨a,b⟩,c⟩
  rcases d with ⟨d,t⟩
  change (b,c) = (d,t) at hp
  cases hp
  have he := congrArg Prod.fst hs
  cases c
  · change a = g at he
    subst a
    rfl
  · change a * φ b = g at he
    subst g
    simp [liftDart, mul_assoc]

@[simp] theorem liftWord_nil (g : G) : liftWord φ g [] = [] := rfl

theorem liftWord_append (g : G) (u v : List (Dart E)) :
    liftWord φ g (u++v) =
      liftWord φ g u ++ liftWord φ (g * wordValue φ u) v := by
  induction u generalizing g with
  | nil => simp
  | cons d u ih =>
    simp only [List.cons_append, liftWord, List.cons.injEq, true_and, wordValue_cons]
    rw [ih, mul_assoc]

/-- Lifting an actual walk produces its actual ending voltage coordinate. -/
theorem liftWalk {a b : V} {w : List (Dart E)} (h : X.Walk a b w) (g : G) :
    (X.voltageCover φ hφ).Walk (g,a) (g * wordValue φ w,b) (liftWord φ g w) := by
  induction h generalizing g with
  | nil => simpa using (Walk.nil (X := X.voltageCover φ hφ) (g,_))
  | cons d h ih =>
    have hc := Walk.cons (X := X.voltageCover φ hφ) (liftDart φ g d) (by
      rw [cover_finish]
      exact ih (g * dartValue φ d))
    simpa only [cover_start, liftWord, wordValue_cons, mul_assoc] using hc

/-- A lifted triangle is precisely one of the actual cover cells. -/
theorem liftWord_face (g : G) (f : F) :
    liftWord φ g (X.faceWord f) = (X.voltageCover φ hφ).faceWord (g,f) := by
  simp [faceWord, liftWord, voltageCover, voltageBoundary, faceVoltage,mul_assoc]

#print axioms voltageCover
#print axioms liftDart_unique
#print axioms liftWalk
#print axioms liftWord_face

end RandomThresholds.TriComplex
