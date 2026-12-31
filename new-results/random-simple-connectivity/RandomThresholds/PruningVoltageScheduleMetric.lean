import RandomThresholds.PruningVoltageParallel

/-! Quantitative reverse pruning schedule in the actual lifted graph.
No abstract per-round metric condition is left: all required
monotonicity and inverse shortcuts follow from actual retained faces. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph

variable {V E F G : Type*} [DecidableEq E] [DecidableEq F] [Group G]
variable (X : TriComplex V E F) (φ : E → G)
variable (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1)
variable {S : FaceState X.incident} (Q : PruningSchedule S)

def voltageReverseSchedule (D n : ℕ) : SimpleGraph (G × V) :=
  voltageEdgeGraph X φ hφ (Q.state (D-n)).edges

theorem voltageReverse_mono (D n : ℕ) :
    voltageReverseSchedule X φ hφ Q D n ≤ voltageReverseSchedule X φ hφ Q D (n+1) :=
  voltageEdgeGraph_mono X φ hφ (Q.edges_anti (by omega))

theorem voltageReverse_shortcut (D n : ℕ) {x y : G × V}
    (hxy : (voltageReverseSchedule X φ hφ Q D (n+1)).Adj x y) :
    (voltageReverseSchedule X φ hφ Q D n).Adj x y ∨
      ∃ z, (voltageReverseSchedule X φ hφ Q D n).Adj x z ∧
        (voltageReverseSchedule X φ hφ Q D n).Adj z y := by
  by_cases h : n < D
  · have he : D-(n+1)+1 = D-n := by omega
    have h := voltage_schedule_inverse X φ hφ Q (D-(n+1)) hxy
    rwa [he] at h
  · have he : D-(n+1) = D-n := by omega
    left
    simpa only [voltageReverseSchedule,he] using hxy

theorem voltageReverse_connected (D : ℕ)
    (hc : (voltageEdgeGraph X φ hφ (Q.state D).edges).Connected) (n : ℕ) :
    (voltageReverseSchedule X φ hφ Q D n).Connected :=
  hc.mono (voltageEdgeGraph_mono X φ hφ (Q.edges_anti (Nat.sub_le _ _)))

/-- A verified terminal spanning-tree coverage bound propagates to the
original lifted graph after the actual reverse layers, with additive
layer count. -/
theorem voltageSchedule_thin (D K : ℕ) {T : SimpleGraph (G × V)} (hT : T.IsTree)
    (hc : (voltageEdgeGraph X φ hφ (Q.state D).edges).Connected)
    (hcov : CoversIntervals hT id id (voltageEdgeGraph X φ hφ (Q.state D).edges) K)
    {x y z : G × V}
    (q : (voltageEdgeGraph X φ hφ S.edges).Walk x y)
    (hq : q.length = (voltageEdgeGraph X φ hφ S.edges).dist x y)
    (r : (voltageEdgeGraph X φ hφ S.edges).Walk x z)
    (t : (voltageEdgeGraph X φ hφ S.edges).Walk z y)
    {b : G × V} (hb : b ∈ q.support) :
    ∃ c, (c ∈ r.support ∨ c ∈ t.support) ∧ (voltageEdgeGraph X φ hφ S.edges).dist b c ≤ 3*(K+D) := by
  let H := voltageReverseSchedule X φ hφ Q D
  have hbase : H 0 = voltageEdgeGraph X φ hφ (Q.state D).edges := by simp [H,voltageReverseSchedule]
  have hend : H D = voltageEdgeGraph X φ hφ S.edges := by simp [H,voltageReverseSchedule,Q.state_zero]
  have hc' : CoversIntervals hT id id (H 0) K := hbase ▸ hcov
  have hp := coversIntervals_iterate hT id id H (voltageReverse_connected X φ hφ Q D hc)
    (voltageReverse_mono X φ hφ Q D) (fun n {_ _} h => voltageReverse_shortcut X φ hφ Q D n h) hc' D
  have hconn := voltageReverse_connected X φ hφ Q D hc D
  change (H D).Connected at hconn
  rw [hend] at hp hconn
  exact shortcut_thin_triangle hT id id (voltageEdgeGraph X φ hφ S.edges) hconn (fun _ => rfl) hp q hq r t hb

#print axioms voltageSchedule_thin
end RandomThresholds.Pruning
