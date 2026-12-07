module

public import TopologicalFLM.EulerPeriodicity
public import TopologicalFLM.ProjectiveRepresentatives
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
public import TauCeti.Topology.QuaternionicProjectiveSpace.Hopf.Exact
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace
public import TauCeti.Geometry.Manifold.Instances.QuaternionicProjectiveSpace

public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory CategoryTheory.Limits Set Module Bundle TauCeti Postnikov ProjectiveLines
open scoped LinearAlgebra.Projectivization Quaternion
attribute [local instance 1500] ModuleCat.instLinear

/-- The punctured tautological bundle of a projectivization is the punctured ambient
vector space. Thom periodicity therefore gives integral generators through degree `r*n`,
where `r` is the real dimension of a line and `r*(n+1)` that of the ambient space. -/
theorem projective_line_cohomology {B D W : Type} [TopologicalSpace B] [CompactSpace B]
    [SimplyConnectedSpace B] [LocallyPathConnectedSpace B] [DivisionRing D] [Algebra ℝ D]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Module D W] [IsScalarTower ℝ D W] [ContinuousConstSMul D W]
    (lines : B ≃ₜ ℙ D W) (hl : HasLocalRepresentatives lines) {r n : ℕ}
    (basis : Basis (Fin r) ℝ D) (hr : 2 ≤ r) (hd : finrank ℝ W = r*(n+1)) :
    IntegralPowerGenerators B r n ∧ ∀ m, m ≤ r*n → ¬r ∣ m → IsZero (Class B ℤ m) := by
  let F := Fin r → ℝ
  let E := fun b => ↥(fiber lines b)
  have hframes := local_frames lines basis hl
  let := subbundleTopology W (F' := F) (fiber lines)
  let : FiberBundle F E := hframes.fiberBundle
  let : VectorBundle ℝ F E := hframes.vectorBundle
  have hF : finrank ℝ F = r := by simp [F]
  obtain ⟨o⟩ := VectorBundleOrientation.nonempty_of_simplyConnectedSpace
    (F := F) (E := E) (ι := Fin r) (by simpa using hF.symm)
  obtain ⟨u,hu⟩ := o.exists_isThomClass (by simpa using hF.symm) ℤ
  let x : Class B ℤ (finrank ℝ F) := eulerClass integers ℤ integers F E _ u
  have hvan (k : ℕ) (hk : 0 < k) (hk' : k+1 < r*(n+1)) : IsZero (Class (zeroSectionCompl F E) ℤ k) := by
    let e := puncturedHomeomorph lines F
    have zero := punctured_cohomology_vanishes W k hk.ne' (by omega)
    let iso := TopCat.isoOfHomeo (X := TopCat.of (zeroSectionCompl F E))
      (Y := TopCat.of {v : W // v ≠ 0}) e
    exact zero.of_iso ((singularCohomologyFunctor integers ℤ integers k).mapIso iso.op).symm
  have step {p m : ℕ} (hm : p + finrank ℝ F = m) (hmn : m ≤ r*n) := by
    have hm' : 2 ≤ m := by omega
    have H : m+1 < r*(n+1) := by rw [Nat.mul_succ]; omega
    exact euler_cup_bijective (by omega) hu hm (show m-1+1=m by omega)
      (hvan (m-1) (by omega) (by omega)) (hvan m (by omega) H)
  constructor
  · have hg := generators_of_cup_periodicity (n := n) x (fun h hm => step h (by simpa [hF] using hm))
    simpa only [hF] using hg
  · intro m hm hdiv
    apply vanishing_of_cup_periodicity (N := r*n) (by omega) x _ (fun h hmn => step h hmn) m hm
      (by simpa [hF] using hdiv)
    intro k hk hk' hkn
    exact base_vanishes_below_rank hk' (hvan k hk (by rw [Nat.mul_succ]; omega))

/-- There is a single integral degree-two class whose powers generate `H²,…,H²ⁿ` of `CPⁿ`. -/
theorem complex_power_generators (n : ℕ) : IntegralPowerGenerators (ComplexProjectiveSpace n) 2 n := by
  let := ChartedSpace.locallyPathConnectedSpace (Fin n → ℂ) (ComplexProjectiveSpace n)
  exact (projective_line_cohomology _ (complex_representatives n) Complex.basisOneI le_rfl
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm])).1

/-- The integral cohomology of `HPⁿ` through its top dimension. -/
theorem quaternion_cohomology_through_top (n : ℕ) :
    IntegralPowerGenerators (QuaternionicProjectiveSpace n) 4 n ∧
    ∀ m, m ≤ 4*n → ¬4 ∣ m → IsZero (Class (QuaternionicProjectiveSpace n) ℤ m) := by
  let := ChartedSpace.locallyPathConnectedSpace (Fin n → ℍ) (QuaternionicProjectiveSpace n)
  let b := (Module.finBasisOfFinrankEq ℝ ℍ (Quaternion.finrank_eq_four (R := ℝ))).map
    (MulOpposite.opLinearEquiv ℝ)
  exact projective_line_cohomology _ (quaternion_representatives n) b (by decide)
    (by simp [Module.finrank_pi_fintype, Quaternion.finrank_eq_four, Nat.mul_comm])

/-- A single integral degree-four class has a generating power in each degree `4k`, `1 ≤ k ≤ n`. -/
theorem quaternion_power_generators (n : ℕ) : IntegralPowerGenerators (QuaternionicProjectiveSpace n) 4 n :=
  (quaternion_cohomology_through_top n).1

theorem complex_integral_powers : ComplexInput := fun n => (complex_power_generators n).hasPower

theorem quaternion_integral_powers : QuaternionInput := fun n => (quaternion_power_generators n).hasPower

/-- Corollary 26 for finite complexes homotopy equivalent to quaternionic projective space. -/
theorem quaternion_projective_unconditional {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (e : ContinuousMap.HomotopyEquiv K.Realization (QuaternionicProjectiveSpace n)) :
    Estimates 4 (4*n) (Fintype.card V) := quaternion_projective K quaternion_integral_powers n e

end TopologicalFLM.Geometry
