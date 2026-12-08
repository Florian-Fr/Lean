module

public import TopologicalFLM.FlagTopPower
public import TopologicalFLM.Grassmannians
public import TauCeti.LinearAlgebra.Basis.Flag
public import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-! Transfer of the rational coinvariant-ring calculation to full flag
manifolds equipped with the classical Borel cohomology presentation. -/

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open TauCeti Postnikov ContinuousMap MvPolynomial

/-- The coordinate subspaces give a full complex flag for every `n`. -/
theorem flags_nonempty (n : ℕ) : Nonempty (Flags n) := by
  let basis := Pi.basisFun ℂ (Fin n)
  exact ⟨⟨fun i => ⟨basis.flag i.castSucc, basis.finrank_flag i.castSucc⟩,
    fun _ _ hij => basis.flag_mono (Fin.castSucc_le_castSucc_iff.mpr hij)⟩⟩

namespace FlagBorel

/-- A graded rational cohomology presentation by the coinvariant ring.
The degree-`2l` classes correspond to images of homogeneous degree-`l` polynomials. -/
structure Chart (n : ℕ) where
  coord (l : ℕ) : Class (Flags n) ℚ (2*l) →+ Coinvariant n
  inj (l : ℕ) : Function.Injective (coord l)
  range_eq (l : ℕ) (z : Coinvariant n) :
    (∃ x, coord l x = z) ↔ ∃ p ∈ homogeneousSubmodule (Fin n) ℚ l, proj n p = z
  mul (i j : ℕ) (x : Class (Flags n) ℚ (2*i)) (y : Class (Flags n) ℚ (2*j)) :
    coord (i+j) (cup (multiplication ℚ) (Nat.mul_add ..).symm x y) = coord i x * coord j y

private theorem Chart.coord_power {n : ℕ} (C : Chart n) (x : Class (Flags n) ℚ 2) (l : ℕ) :
    C.coord (l+1) (posPower x l) = C.coord 1 x ^ (l+1) := by
  induction l with
  | zero => simp [posPower]
  | succ l ih =>
    rw [posPower, pow_succ, ← ih]
    exact C.mul (l+1) 1 _ x

/-- The Borel presentation supplies a degree-two class of maximal cup length. -/
theorem Chart.top_power {n : ℕ} (C : Chart n) : HasPower (Flags n) ℚ 2 (n*(n-1)/2) := by
  intro l hl
  obtain ⟨c, hc⟩ := exists_linear_top_power n
  obtain ⟨x, hx⟩ := (C.range_eq 1 _).mpr ⟨_, by simpa using sum_smul_X_pow_mem_homogeneousSubmodule c 1, rfl⟩
  refine ⟨x, fun hz => hc ?_⟩
  rw [hl, ← hx, ← C.coord_power, hz, map_zero]

end FlagBorel

/-- The full-flag vertex estimate from its rational Borel presentation. -/
theorem flags_of_chart {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) (n : ℕ)
    (C : FlagBorel.Chart n) (e : HomotopyEquiv K.Realization (Flags n)) :
    Estimates 2 (2*(n*(n-1)/2)) (Fintype.card V) := by
  have := flags_nonempty n
  exact power_bound K e (by decide) C.top_power

end TopologicalFLM.Geometry
