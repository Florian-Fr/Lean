import RandomThresholds.PruningStateSwap

/-! Genuine finite mixed cap-swap/parallel-collapse histories. Face swaps
cost no metric depth, while every parallel free round costs one.
A faithful terminal deck voltage and its spanning tree propagate back
to the original actual complex. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F : Type*} [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)

inductive StateHistory : FaceState X.incident → FaceState X.incident → ℕ → Type _
  | nil (S : FaceState X.incident) : StateHistory S S 0
  | free {S T : FaceState X.incident} {d : ℕ} (P : FreeStep S)
      (rest : StateHistory P.reduced T d) : StateHistory S T (d+1)
  | swap {S U T : FaceState X.incident} {d : ℕ} (R : StateSwap X S U)
      (rest : StateHistory U T d) : StateHistory S T d

variable {S U T : FaceState X.incident} {d e : ℕ}

noncomputable def StateHistory.append (H : StateHistory X S U d) (J : StateHistory X U T e) :
    StateHistory X S T (e+d) := by
  induction H with
  | nil S => simpa using J
  | free P _ ih => exact .free P (ih J)
  | swap R _ ih => exact .swap R (ih J)

theorem StateHistory.edges_subset (H : StateHistory X S T d) :
    T.edges ⊆ S.edges := by
  induction H with
  | nil _ => exact Finset.Subset.refl _
  | free P _ ih => exact ih.trans (P.edgeSubset X)
  | swap R _ ih => exact fun e he => R.sameEdges.symm ▸ ih he

variable {G : Type*} [Group G]

/-- Actual inverse propagation, with the same deck group and spanning
tree at every stage. The only metric loss is one per parallel round,
regardless of the number of faces collapsed in that round. -/
theorem StateHistory.extend_metric (H : StateHistory X S T d)
    (ψ : StateVoltage (G := G) X T)
    (A : SimpleGraph (G × V)) (hA : A.IsTree) (hle : A ≤ ψ.graph X)
    (K : ℕ) (hcov : CoversIntervals hA id id (ψ.graph X) K) :
    ∃ φ : StateVoltage (G := G) X S, A ≤ φ.graph X ∧
      CoversIntervals hA id id (φ.graph X) (K+d) := by
  induction H with
  | nil S => exact ⟨ψ,hle,by simpa using hcov⟩
  | @free S T d P rest ih =>
    obtain ⟨θ,ht,hθ⟩ := ih ψ hle hcov
    obtain ⟨φ,hφ⟩ := P.extendRound X θ
    have ha : StateVoltage.agrees X φ θ (P.edgeSubset X) := hφ
    have hmono := StateVoltage.graph_mono X φ θ (P.edgeSubset X) ha
    have hconn := hA.connected.mono ht
    have hcov' := coversIntervals_shortcut hA id id hconn (hconn.mono hmono) hmono
      (fun {_ _} h => P.state_inverse X φ θ ha h) hθ
    exact ⟨φ,ht.trans hmono,by simpa [Nat.add_assoc] using hcov'⟩
  | @swap S U T d R rest ih =>
    obtain ⟨θ,ht,hθ⟩ := ih ψ hle hcov
    let φ := R.extend X θ
    have hg : φ.graph X = θ.graph X := R.extend_graph X θ
    exact ⟨φ,hg.symm ▸ ht,hg.symm ▸ hθ⟩

/-- The actual original faithful lift has a uniformly thin geodesic
triangle bound after any genuine finite history. -/
theorem StateHistory.extend_thin (H : StateHistory X S T d)
    (ψ : StateVoltage (G := G) X T)
    (A : SimpleGraph (G × V)) (hA : A.IsTree) (hle : A ≤ ψ.graph X)
    (K : ℕ) (hcov : CoversIntervals hA id id (ψ.graph X) K) :
    ∃ φ : StateVoltage (G := G) X S, ∀ {x y z : G × V}
      (p : (φ.graph X).Walk x y), p.length = (φ.graph X).dist x y →
      ∀ (q : (φ.graph X).Walk x z) (r : (φ.graph X).Walk z y) {a : G × V},
        a ∈ p.support → ∃ b, (b ∈ q.support ∨ b ∈ r.support) ∧
          (φ.graph X).dist a b ≤ 3*(K+d) := by
  obtain ⟨φ,ht,hθ⟩ := H.extend_metric X ψ A hA hle K hcov
  refine ⟨φ,?_⟩
  intro x y z p hp q r a ha
  exact shortcut_thin_triangle hA id id _ (hA.connected.mono ht) (fun _ => rfl) hθ p hp q r ha

#print axioms StateHistory.extend_metric
#print axioms StateHistory.extend_thin
end RandomThresholds.Pruning
