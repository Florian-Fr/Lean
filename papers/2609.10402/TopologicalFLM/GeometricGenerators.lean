module

public import TopologicalFLM.ChernSuspension
public import TopologicalFLM.GrassmannWhitney

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

namespace Borel
variable {a b s t} {c : Class X ℚ s} {p : Class Y ℚ t}
variable (C : Chart X a b s c) (P : Chart Y a b t p)
/-- A consequence for every universal and complementary generator,
including generators of weight higher than one. -/
theorem iso_generators (i : Vars a b) (u : Class X ℚ (s*wt i)) (v : Class Y ℚ (t*wt i))
    (hc : C.coord _ u = proj a b (MvPolynomial.X i)) (hp : P.coord _ v = proj a b (MvPolynomial.X i)) :
    iso C P (wt i) u = v := P.inj _ ((iso_coord ..).trans (hc.trans hp.symm))
theorem iso_unit (u : Class X ℚ (s*0)) (v : Class Y ℚ (t*0)) (hc : C.coord _ u = 1) (hp : P.coord _ v = 1) :
    iso C P 0 u = v := P.inj _ ((iso_coord ..).trans (hc.trans hp.symm))
end Borel

/-- The full range of (31). For j=1 the only operation is Sq^0. -/
theorem SuspensionData.wu_all {n} (s : SuspensionData X n) (sq₀ : ∀ z,s.sq 1 1 X z = z)
    (j i : ℕ) (hj : 1 ≤ j) (hi : i ≤ j-1) (hn : j+i ≤ n) :
    s.sq j (j+i) X (s.σ j (s.c j)) = parity ((j-1).choose i) (s.σ (j+i) (s.c (j+i))) := by
  by_cases h : 2 ≤ j
  · simpa using s.suspended h (Nat.le_add_right j i) hn (by omega)
  have : j=1 := by omega
  have : i=0 := by omega
  subst j;subst i
  simpa [parity] using sq₀ (s.σ 1 (s.c 1))
theorem SuspensionData.restricted {n} (s : SuspensionData (Unitary n) n)
    (j i : ℕ) (hj : 2 ≤ j) (hi : i ≤ j-1) (hn : j+i ≤ n) :
    let x d := pull (suInclusion n) _ _ (s.σ d (s.c d))
    s.sq j (j+i) (SU n) (x j) = parity ((j-1).choose i) (x (j+i)) := by
  dsimp only;rw [←s.nat,s.suspended hj (Nat.le_add_right _ _) hn (by omega)]
  simp only [Nat.add_sub_cancel_left,parity]
  split_ifs <;> simp
end TopologicalFLM.Geometry
