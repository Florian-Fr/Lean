import RandomThresholds.PruningStateConnected

/-! End-to-end deterministic phase budget to an actual universal cover
of the original retained state. The remaining random-geometric input
is precisely the three-way near-surface alternative supplier. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F : Type} [DecidableEq E] [DecidableEq F] [DecidableEq V]
variable (X : TriComplex V E F) (S : FaceState X.incident)

/-- Actual faithful voltage cover, with a spanning tree on all its
lifted vertices and controlled interval coverage. -/
structure ThinVoltageCertificate (m : ℕ) where
  G : Type
  [groupG : Group G]
  [decG : DecidableEq G]
  voltage : StateVoltage (G := G) X S
  tree : SimpleGraph (G × V)
  isTree : tree.IsTree
  tree_le : tree ≤ voltage.graph X
  intervals : CoversIntervals isTree id id (voltage.graph X) m

attribute [instance] ThinVoltageCertificate.groupG ThinVoltageCertificate.decG

variable {S} {m : ℕ} (Q : ThinVoltageCertificate X S m)

theorem ThinVoltageCertificate.null {b : Q.G × V}
    {w : List (Dart (Q.G × StateEdge X S))} (hw : (Q.voltage.cover X).Walk b b w) :
    (Q.voltage.cover X).PathRel b b w [] := by
  let Y := stateComplex X S
  let φ := Q.voltage.val
  let hφ := Q.voltage.faces
  have hq := Y.cover_walk_eq_lift φ hφ hw
  have hv := Y.project_cover_walk φ hφ hw
  have hval : wordValue φ (w.map projectCoverDart) = 1 :=
    mul_left_cancel (hq.2.symm.trans (mul_one b.1).symm)
  have he : WordClass.mk hv = WordClass.id b.2 := (Q.voltage.faithful b.2).1 hval
  have hp := Y.lift_pathRel φ hφ (WordClass.eq_of_mk hv (.nil _) he) b.1
  rw [← hq.1,← hq.2] at hp
  exact hp

/-- The faithful metric cover produced by the phase algorithm is
actually the simply connected geometric covering space, not merely
an abstract graph. -/
theorem ThinVoltageCertificate.realization (b : V) :
    SimplyConnectedSpace (Q.voltage.cover X).barycentric.Realization :=
  (Q.voltage.cover X).realization_simplyConnected_of_words (1,b)
    (fun _v => (Q.voltage.cover X).reachable_dartWalk ((Q.isTree.connected.mono Q.tree_le) _ _))
    (fun _ h => Q.null X h)

theorem ThinVoltageCertificate.covering :
    IsCoveringMap ((stateComplex X S).voltageRealizationCover Q.voltage.val Q.voltage.faces) :=
  (stateComplex X S).voltageRealization_isCoveringMap _ _

theorem ThinVoltageCertificate.thin {x y z : Q.G × V}
    (p : (Q.voltage.graph X).Walk x y) (hp : p.length = (Q.voltage.graph X).dist x y)
    (q : (Q.voltage.graph X).Walk x z) (r : (Q.voltage.graph X).Walk z y)
    {a : Q.G × V} (ha : a ∈ p.support) :
    ∃ b, (b ∈ q.support ∨ b ∈ r.support) ∧ (Q.voltage.graph X).dist a b ≤ 3*m :=
  shortcut_thin_triangle Q.isTree id id _ (Q.isTree.connected.mono Q.tree_le)
    (fun _ => rfl) Q.intervals p hp q r ha

variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V]
variable {M : ℕ} (A : ActiveConfig X M)
variable (L K : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L)
variable (alternatives : ∀ A : ActiveConfig X M, 0 < A.active X →
  Nonempty (PhaseAlternative X A L K))

include hK hL alternatives
/-- Actual deterministic global hyperbolicity bound, using all three
verified phase constructors, exact selective density, actual rational
H2 condition and closed normalized block topology. The bound is
3(2 max(2,3M)+L n) for n>K log(initial active mass). -/
theorem phase_actual_cover (flag : Bool) (hd : X.SelectiveDensity flag)
    (hc : (stateComplex X A.state).GraphConnected)
    (n : ℕ) (hpos : 0 < A.active X)
    (hn : (K:ℝ)*Real.log (A.active X:ℝ) < (n:ℝ)) :
    ∃ m ≤ 2*max 2 (3*M)+L*n, Nonempty (ThinVoltageCertificate X A.state m) := by
  classical
  obtain ⟨T,d,hd',⟨H⟩,hz,hv⟩ := phase_terminal X A L K hK hL alternatives n hpos hn
  let Y := stateComplex X T.state
  have hYconn : Y.GraphConnected := H.connected_forward X hc
  have hh : Y.terminalIncidence.Connected := Y.terminalIncidence_connected hYconn
  obtain ⟨B,hB,hTree⟩ := hh.exists_isTree_le
  have : Finite Y.NormalVertex := Finite.of_surjective (Quotient.mk Y.linkSetoid) Quotient.mk_surjective
  have : Finite Y.normalize.GraphComponent := Finite.of_surjective Y.normalize.componentVertex (by
    intro c
    obtain ⟨v⟩ := Y.normalize.component_nonempty c
    exact ⟨v.1,v.2⟩)
  let : Fintype Y.normalize.GraphComponent := Fintype.ofFinite _
  let : LinearOrder Y.normalize.GraphComponent := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hD : Y.SelectiveDensity flag := state_selective_density X T.state flag hd
  have hfree : (Y.boundary2 (K := ℚ)).ker = ⊥ := state_rational_free X T.state T.independent
  have hclosed : ∀ e, Y.degree e ≠ 1 := T.frozen.state_no_degree_one X T.state hz
  let N := max 2 (3*M)
  have hN : 2 ≤ N := le_max_left _ _
  have hsize : ∀ c : Y.normalize.GraphComponent, Nonempty (Y.normalize.ComponentF c) →
      Nat.card (Y.normalize.ComponentV c) ≤ N := fun c h => (hv c h).trans (le_max_right _ _)
  obtain ⟨φ,U,hU,hUL,hcov⟩ := H.selective_metric X B hB hTree flag hD hfree hclosed N hN hsize
  exact ⟨2*N+d,Nat.add_le_add_left hd' _,
    ⟨{G := Y.TerminalDeckGroup B hB, voltage := φ, tree := U, isTree := hU,
       tree_le := hUL, intervals := hcov}⟩⟩

#print axioms ThinVoltageCertificate.realization
#print axioms ThinVoltageCertificate.covering
#print axioms phase_actual_cover
end RandomThresholds.Pruning
