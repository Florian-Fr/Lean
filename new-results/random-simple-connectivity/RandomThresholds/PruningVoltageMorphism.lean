import RandomThresholds.PruningTerminalMetric
import RandomThresholds.TopologyMorphism

/-! Transport an actual group voltage along a genuine triangular
word morphism. This provides coherent voltages on all older pruning
states without choosing new arbitrary deck coordinates. -/
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
namespace RandomThresholds.TriComplex

variable {V E F D H G : Type*} [Group G]
variable {X : TriComplex V E F} {Y : TriComplex V D H}
variable (m : X.WordMorphism Y) (ψ : D → G)
variable (hψ : ∀ f : H, wordValue ψ (Y.faceWord f) = 1)

def WordMorphism.pullVoltage (e : E) : G :=
  Y.evalClass ψ hψ (m.dart (e,false))

theorem WordMorphism.pullVoltage_dart (d : Dart E) :
    dartValue (m.pullVoltage ψ hψ) d = Y.evalClass ψ hψ (m.dart d) := by
  rcases d with ⟨e,b⟩
  cases b
  · rfl
  · change (Y.evalClass ψ hψ (m.dart (e,false)))⁻¹ = _
    have h := m.spur (e,false)
    change (m.dart (e,false)).comp ((m.dart (e,true)).comp (WordClass.id _)) = _ at h
    rw [WordClass.comp_id] at h
    have hh := congrArg (Y.evalClass ψ hψ) h
    rw [Y.evalClass_comp] at hh
    change _ * _ = 1 at hh
    exact inv_eq_of_mul_eq_one_right hh

/-- The transport evaluates every actual original path through the
actual morphism, not merely its vertex projection. -/
theorem WordMorphism.pullVoltage_word {a b : V} {w : List (Dart E)} (hw : X.Walk a b w) :
    wordValue (m.pullVoltage ψ hψ) w =
      Y.evalClass ψ hψ (m.mapClass (WordClass.mk hw)) := by
  induction hw with
  | nil => rfl
  | cons d h ih =>
    rw [wordValue_cons,m.pullVoltage_dart,ih]
    change _ = Y.evalClass ψ hψ (m.mapClass ((WordClass.ofDart d).comp (WordClass.mk h)))
    rw [m.mapClass_comp,Y.evalClass_comp,m.mapClass_ofDart]

theorem WordMorphism.pullVoltage_face (f : F) :
    wordValue (m.pullVoltage ψ hψ) (X.faceWord f) = 1 := by
  rw [m.pullVoltage_word ψ hψ (X.faceWord_walk f)]
  have he : WordClass.mk (X.faceWord_walk f) = WordClass.id (X.start (X.boundary f 0)) :=
    WordClass.sound (PathRel.triangle (X := X) f)
  rw [he,m.mapClass_id]
  rfl

/-- Evaluating a transported path depends only on the represented word. -/
theorem evalClass_transport_both {a b c d : V}
    (ha : a = c) (hb : b = d) (q : Y.WordClass a b) :
    Y.evalClass ψ hψ (cast (by rw [ha,hb]) q : Y.WordClass c d) =
      Y.evalClass ψ hψ q := by subst c; subst d; rfl

/-- A retained edge's voltage is unchanged by transport if the actual
morphism maps it to the retained dart with matching endpoints. -/
theorem WordMorphism.pullVoltage_kept {e : E} {d : D}
    (hs : X.start (e,false) = Y.start (d,false))
    (ht : X.finish (e,false) = Y.finish (d,false))
    (hm : cast (by rw [hs,ht]) (m.dart (e,false)) =
      WordClass.ofDart (X := Y) (d,false)) :
    m.pullVoltage ψ hψ e = ψ d := by
  unfold WordMorphism.pullVoltage
  have he := evalClass_transport_both ψ hψ hs ht (m.dart (e,false))
  rw [hm] at he
  rw [← he]
  change wordValue ψ [(d,false)] = _
  simp [dartValue]

/-- The concrete voltage evaluation on loops is preserved by the
morphism. -/
theorem WordMorphism.pullVoltage_eval {a b : V} (q : X.WordClass a b) :
    X.evalClass (m.pullVoltage ψ hψ) (m.pullVoltage_face ψ hψ) q =
      Y.evalClass ψ hψ (m.mapClass q) := by
  induction q using Quotient.inductionOn with
  | _ q => exact m.pullVoltage_word ψ hψ q.2

/-- If the morphism actually induces an isomorphism of based word groups
and terminal voltage is faithful/surjective, the transported voltage
is faithful/surjective too. -/
theorem WordMorphism.pullVoltage_eval_bijective (b : V)
    (hm : Function.Bijective (m.mapClass (a := b) (b := b)))
    (h : Function.Bijective (Y.evalClass ψ hψ (a := b) (b := b))) :
    Function.Bijective (X.evalClass (m.pullVoltage ψ hψ) (m.pullVoltage_face ψ hψ) (a := b) (b := b)) := by
  have he : X.evalClass (m.pullVoltage ψ hψ) (m.pullVoltage_face ψ hψ) (a := b) (b := b) =
      Y.evalClass ψ hψ ∘ m.mapClass := funext (m.pullVoltage_eval ψ hψ)
  rw [he]
  exact h.comp hm

#print axioms WordMorphism.pullVoltage_face
#print axioms WordMorphism.pullVoltage_kept
#print axioms WordMorphism.pullVoltage_eval_bijective

end RandomThresholds.TriComplex
