module

public import TopComb.Cohomology.LieGroups.SpecialUnitaryBlocks
public import TopComb.Cohomology.LieGroups.UnitaryRankDetection
public import TopologicalFLM.Detection
public import TopologicalFLM.CohomologyFactor
public import TopComb.Cohomology.SphereProducts

/-! The unitary bounds only need one operation on a degree-three class
at each rank `2^a+1`. Block restriction detects the same operation in
larger ranks, and the determinant retraction compares both groups. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry
open CategoryTheory TauCeti ContinuousMap Postnikov
attribute [local instance 1500] ModuleCat.instLinear

namespace DegreeThreeOperation
open TopComb.Geometry.DegreeThreeOperation
variable {d : ℕ} (θ : DegreeThreeOperation d)

private theorem vertices {V X : Type} [Fintype V] [TopologicalSpace X] (K : AbstractSimplicialComplex V)
    (hd : 0<d) (h : θ.Detected X) (e : HomotopyEquiv K.Realization X) : Estimates 3 d (Fintype.card V) := by
  obtain ⟨a,ha⟩ := h
  have he := pull_ne e ha
  have hN := nodes K hd he
  rw [θ.natural] at he
  exact natural_operation K hN (fun _ : Unit => co (ZMod 2)) (co (ZMod 2)) (fun _ => 3) (fun _ => le_rfl)
    (fun Z _ _ v => θ.eval Z (v ())) (fun _ _ _ _ _ _ f v => θ.natural f (v ())) (fun _ => pull e.toFun _ _ a) he

/-- For rank $n$, it suffices to test a single operation on $SU(2^a+1)$
with $a=⌊\log_2(n-1)⌋$. Both groups then have the stronger degree
$2^{a+1}+1$ estimate, and hence the rank-dependent estimate of the paper. -/
theorem dyadic_unitary_vertices {n : ℕ} (hn : 2≤n)
    (θ : DegreeThreeOperation (degree (seq (Nat.log 2 (n-1)))))
    (test : θ.Detected (SU (seq (Nat.log 2 (n-1)))))
    {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) :
    let bounds := Estimates 3 (degree (seq (Nat.log 2 (n-1)))) (Fintype.card V) ∧ Estimates 3 n (Fintype.card V)
    (HomotopyEquiv K.Realization (SU n) → bounds) ∧ (HomotopyEquiv K.Realization (Unitary n) → bounds) := by
  let m := seq (Nat.log 2 (n-1))
  have hm : 2≤m := seq_ge _
  have hsu : θ.Detected (SU n) := (θ.special_unitary_block_test hm (seq_log_le hn) (Nat.sub_le ..)).mp test
  have hu := (θ.unitary_iff_special (n := n) (by omega)).mpr hsu
  have hnd : n ≤ degree m := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1<2) (n-1)
    rw [pow_succ] at h
    dsimp [degree,m,seq]; omega
  have both {X : Type} [TopologicalSpace X] (h : θ.Detected X) (e : HomotopyEquiv K.Realization X) :
      Estimates 3 (degree m) (Fintype.card V) ∧ Estimates 3 n (Fintype.card V) := by
    have b := vertices θ K (show 0<degree m by omega) h e
    have hd : (n : ℝ) ≤ (degree m : ℕ) := by exact_mod_cast hnd
    exact And.intro b (show Estimates 3 n (Fintype.card V) from ⟨hd.trans b.1,
      (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hd (constant_pos 3).le))).trans b.2⟩)
  exact ⟨both hsu,both hu⟩

end DegreeThreeOperation

end TopologicalFLM.Geometry
