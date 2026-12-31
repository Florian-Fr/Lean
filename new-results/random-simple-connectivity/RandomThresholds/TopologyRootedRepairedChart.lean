import RandomThresholds.TopologyRepairSphere

/-! Generic rooted simple spherical chart selection. Packaging the
Euler witness before instantiation keeps the literal cap face instance
fixed through the proof. -/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]

theorem exists_rooted_repaired_chart
    (R : Finset V) (L : ℕ) (H : X.RootDistanceHyp R L)
    (hE : X.SimpleEdges) (hF : X.SimpleFaces)
    (hd : ∀ e : E, X.degree e=2)
    (hc : X.GraphConnected) (hf : X.DualConnected)
    (he : ∀ e : E, ∃ f : F, X.incident e f)
    (hv : ∀ v : V, ∃ d : Dart E, X.start d=v)
    (hconn : ∀ d e : Dart E, X.start d=X.start e → X.linkSetoid.r d e) :
    ∃ P : Finset E,
      P.card ≤ (2*L+1)*((2-X.chi).toNat+(R.card-1)) ∧
      Nat.card ((X.seamCapped (P : Set _)).FanVertex (X.capRepairEdges (P : Set _)) (X.capRepairFaces (P : Set _))) ≤
        Nat.card V+24*P.card ∧
      Nat.card ((X.seamCapped (P : Set _)).FanFace (X.capRepairEdges (P : Set _)) (X.capRepairFaces (P : Set _))) ≤
        Nat.card F+86*P.card ∧
      Nat.card (X.capRepairLost (P : Set _)) ≤ 2*P.card ∧
      (let U := X.repairedCap (P : Set _)
       letI : DecidableEq ((X.seamCapped (P : Set _)).FanVertex (X.capRepairEdges (P : Set _)) (X.capRepairFaces (P : Set _))) :=
         Classical.decEq _
       U.SimpleEdges ∧ U.SimpleFaces ∧ U.simplePrecomplex.IsCombinatorialSphere 2) := by
  classical
  obtain ⟨P,hP,hD,hEuler⟩ := X.exists_rooted_short_euler_cut R L H hd hc hf he hv hconn
  have hB := X.repairedCap_role_budget (P : Set _) hd he hv hconn
  have hh : Nat.card (↑P : Set E)=P.card := by simp
  rw [hh] at hB
  have hsimple := X.cap_repair_simple (P : Set _) hE hF
  have hSphere := X.repairedCap_sphere (P : Set _) hE hF hd hD
  refine ⟨P,hP,hB.1,hB.2.1,hB.2.2,hsimple.1,hsimple.2,?_⟩
  exact hSphere hEuler

end TriComplex
end RandomThresholds
