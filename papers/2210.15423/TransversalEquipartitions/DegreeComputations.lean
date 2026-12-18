module

public import TransversalEquipartitions.DegreeCongruence
public import TransversalEquipartitions.DegreeLiftDegree
public import TransversalEquipartitions.DegreeLiftEquivariance

@[expose] public section

/-! # The three degree computations of Section 5 -/

noncomputable section

open Metric Module TauCeti TopComb TopComb.Dihedral TopComb.MassPartition TopComb.SphereDegree

namespace TransversalEquipartitions

variable {s a e : ℕ}

/-- Equation (5.2) for the moment-curve reference. The degree after adding the normal
coordinate blocks is `4` modulo `8` for either choice of each orientation. -/
theorem degree_lifted_reference_modEq_four (hs : 2 ≤ s) (he : 1 ≤ e)
    (hdim : 2 * (a + 1) = 3 * (2 ^ s + 1) + 1)
    [Fact (finrank ℝ (testSpace (2 ^ s + 1) 2) = 2 * a + 1)]
    [Fact (finrank ℝ (DegreeTarget (2 ^ s + 1) e) = 2 * (a + e) + 1)]
    (o : HomologicalOrientation (Pt a) (Fin 2 → EuclideanSpace ℝ (Fin a)) (2 * a))
    (p : HomologicalOrientation (testSphere (2 ^ s + 1) 2)
      (EuclideanSpace ℝ (Fin (2 * a))) (2 * a))
    (o' : HomologicalOrientation (Pt (a + e)) (Fin 2 → EuclideanSpace ℝ (Fin (a + e)))
      (2 * (a + e)))
    (p' : HomologicalOrientation (sphere (0 : DegreeTarget (2 ^ s + 1) e) 1)
      (EuclideanSpace ℝ (Fin (2 * (a + e)))) (2 * (a + e))) :
    o'.degree p' (finrank_spherePowModel 2 (a + e))
      (degreeNormalize (degreeLift (degreeReference hdim))
        (degreeLift_ne_zero _ (degreeReference_ne_zero hdim))) ≡ 4 [ZMOD 8] := by
  have hpow : 2 ≤ 2 ^ s := le_self_pow₀ (by decide : 1 ≤ (2 : ℕ)) (by omega)
  obtain ⟨ε, hε, hdegree⟩ := equation_5_2 (by omega : 2 ≤ a) he o p o' p'
    (degreeReference hdim) (degreeReference_ne_zero hdim)
  rw [degreeNormalize_reference] at hdegree
  have hbase := degree_restrictedTestMap_two_pow_add_one hs hdim o p
  rw [hdegree]
  rcases hε with rfl | rfl
  · simpa using hbase
  · simpa [neg_one_mul] using hbase.neg.trans (by decide : (-4 : ℤ) ≡ 4 [ZMOD 8])

/-- The contradiction in the degree proof of Theorem 5.1. A dihedral-equivariant map on
the larger product has a zero, since the three equations would give `0 ≡ 4` modulo eight. -/
theorem exists_zero_of_degree_computations (hs : 2 ≤ s) (he : 1 ≤ e)
    (hdim : 2 * (a + 1) = 3 * (2 ^ s + 1) + 1)
    (F : C(Pt (a + e + 1), DegreeTarget (2 ^ s + 1) e))
    (hF : ∀ g x, F (wkAct g x) = degreeRep (2 ^ s + 1) e g (F x)) : ∃ x, F x = 0 := by
  by_contra! hzero
  have hpow : 2 ≤ 2 ^ s := le_self_pow₀ (by decide : 1 ≤ (2 : ℕ)) (by omega)
  have ha : 2 ≤ a := by omega
  have hT₀ : finrank ℝ (testSpace (2 ^ s + 1) 2) = 2 * a + 1 := by
    rw [finrank_testSpace]
    change 3 * (2 ^ s + 1) = _
    omega
  have : Fact (finrank ℝ (testSpace (2 ^ s + 1) 2) = 2 * a + 1) := ⟨hT₀⟩
  have : Fact (finrank ℝ (DegreeTarget (2 ^ s + 1) e) = 2 * (a + e) + 1) :=
    ⟨by rw [finrank_degreeTarget]; omega⟩
  obtain ⟨o⟩ := nonempty_orientation_spherePow 2 ha
  obtain ⟨p⟩ := nonempty_orientation_sphere (V := testSpace (2 ^ s + 1) 2) (n := 2 * a) (by omega)
  obtain ⟨o'⟩ := nonempty_orientation_spherePow 2 (n := a + e) (by omega)
  obtain ⟨p'⟩ := nonempty_orientation_sphere (V := DegreeTarget (2 ^ s + 1) e)
    (n := 2 * (a + e)) (by omega)
  let φ := (degreeNormalize F hzero).comp (equatorPow 2 (a + e))
  let ψ := degreeNormalize (degreeLift (e := e) (degreeReference hdim))
    (degreeLift_ne_zero _ (degreeReference_ne_zero hdim))
  have hφ : ∀ g x, (φ (wkAct g x) : DegreeTarget (2 ^ s + 1) e) = degreeRep _ _ g (φ x) := by
    intro g x
    simp only [φ, ContinuousMap.comp_apply]
    rw [equatorPow_wkAct, degreeNormalize_equivariant F hzero hF]
  have hψ : ∀ g x, (ψ (wkAct g x) : DegreeTarget (2 ^ s + 1) e) = degreeRep _ _ g (ψ x) :=
    degreeNormalize_equivariant _ _ (degreeLift_equivariant _ (degreeReference_equivariant hdim))
  have hcongr := equation_5_1 (by omega : 2 ≤ 2 ^ s + 1) (by omega) o' p' φ ψ hφ hψ
  have hdeg := degree_lifted_reference_modEq_four hs he hdim o p o' p'
  have : PreconnectedSpace (sphere (0 : DegreeTarget (2 ^ s + 1) e) 1) :=
    preconnectedSpace_sphere (by
      rw [← Module.finrank_eq_rank, finrank_degreeTarget]
      exact_mod_cast (by omega : 1 < 3 * (2 ^ s + 1) + 2 * e))
  have : Nontrivial (DegreeTarget (2 ^ s + 1) e) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_degreeTarget]; omega)
  have : Nontrivial (sphere (0 : DegreeTarget (2 ^ s + 1) e) 1) := nontrivial_sphere
  have hvanish := equation_5_3 o' p' finrank_euclideanSpace_fin (degreeNormalize F hzero)
  change o'.degree p' (finrank_spherePowModel 2 (a + e)) φ = 0 at hvanish
  rw [hvanish] at hcongr
  exact (by decide : ¬ (0 : ℤ) ≡ 4 [ZMOD 8]) (hcongr.trans hdeg)

end TransversalEquipartitions
