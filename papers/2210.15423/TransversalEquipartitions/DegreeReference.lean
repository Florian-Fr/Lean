module

public import TopComb.MassPartition.MomentCurve.StandardDegree
public import TopComb.MassPartition.WkDegree

@[expose] public section

/-!
# The reference map of Lemma 5.2

The standard moment-curve configuration gives an equivariant map on the product of
equators with values in `U₂^{⊕m}`. For `m = 2^s + 1` with `s ≥ 2`, the degree of its
normalization is `4` modulo `8`, independently of the two orientations.
-/

noncomputable section

open TauCeti TopComb TopComb.MassPartition TopComb.SphereDegree

namespace TransversalEquipartitions

private theorem equator_neg {n : ℕ} (x : Examples.Sphere n) :
    equator n (-x) = -equator n x := by
  apply Subtype.ext
  simp only [coe_equator, coe_neg_sphere]
  ext i
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp [equatorVec_apply_last]
  · simp [equatorVec_apply_castSucc]

/-- The inclusion of products of equators commutes with signed permutations. -/
theorem equatorPow_wkAct {k n : ℕ} (g : Wk k) (x : Fin k → Examples.Sphere n) :
    equatorPow k n (wkAct g x) = wkAct g (equatorPow k n x) := by
  funext i
  rw [equatorPow_apply]
  simp only [wkAct, equatorPow_apply]
  rcases zmod2_cases (Multiplicative.toAdd g.left i) with h | h
  · simp [h]
  · simp [h, equator_neg]

/-- Restricting the standard mass test map to linear hyperplanes preserves equivariance. -/
theorem linTestMap_equivariant {n j : ℕ} (g : Wk 2) (x : Fin 2 → Examples.Sphere n) :
    linTestMap n j (wkAct g x) = wkTest j 2 g (linTestMap n j x) := by
  refine Subtype.ext (PiLp.ext fun ⟨l, β⟩ => ?_)
  rw [coe_wkTest_apply, tgtLin_apply]
  change testMap (stdMass (n + 1) j) (equatorPow 2 n (wkAct g x)) l β =
    tgtAct g (testMap (stdMass (n + 1) j) (equatorPow 2 n x)) l β
  rw [equatorPow_wkAct, (isWkMapOn_testMap isMass_stdMass).equivariant g _ (Set.mem_univ _)]

/-- The moment-curve map remains equivariant after radial normalization. -/
theorem restrictedTestMap_equivariant {n j : ℕ} (hdim : 2 * (n + 1) = 3 * j + 1)
    (g : Wk 2) (x : Fin 2 → Examples.Sphere n) :
    (restrictedTestMap hdim (wkAct g x) : testSpace j 2) =
      wkTest j 2 g (restrictedTestMap hdim x) := by
  rw [coe_restrictedTestMap_apply, coe_restrictedTestMap_apply, linTestMap_equivariant,
    show ‖wkTest j 2 g (linTestMap n j x)‖ = ‖linTestMap n j x‖ from
      (wkSphAct j 2 n).norm_rep g _, map_smul]

/-- The moment-curve reference of Lemma 5.2 has degree `4` modulo `8`. -/
theorem lemma_5_2 {s n : ℕ} (hs : 2 ≤ s) (hdim : 2 * (n + 1) = 3 * (2 ^ s + 1) + 1)
    (o : HomologicalOrientation (Fin 2 → Examples.Sphere n) (Fin 2 → EuclideanSpace ℝ (Fin n))
      (2 * n))
    (o' : HomologicalOrientation (testSphere (2 ^ s + 1) 2)
      (EuclideanSpace ℝ (Fin ((2 ^ 2 - 1) * (2 ^ s + 1) - 1))) (2 * n)) :
    o.degree o' (finrank_spherePowModel 2 n) (restrictedTestMap hdim) ≡ 4 [ZMOD 8] :=
  degree_restrictedTestMap_two_pow_add_one hs hdim o o'

/-- Lemma 5.2 in its existential form. The reference is a nowhere-zero equivariant map
whose radial normalization has nonzero degree modulo eight. -/
theorem exists_lemma_5_2_map {s n : ℕ} (hs : 2 ≤ s) (hdim : 2 * (n + 1) = 3 * (2 ^ s + 1) + 1)
    (o : HomologicalOrientation (Fin 2 → Examples.Sphere n) (Fin 2 → EuclideanSpace ℝ (Fin n))
      (2 * n))
    (o' : HomologicalOrientation (testSphere (2 ^ s + 1) 2)
      (EuclideanSpace ℝ (Fin ((2 ^ 2 - 1) * (2 ^ s + 1) - 1))) (2 * n)) :
    ∃ (G : C(Fin 2 → Examples.Sphere n, testSpace (2 ^ s + 1) 2)) (hne : ∀ x, G x ≠ 0),
      (∀ g x, G (wkAct g x) = wkTest (2 ^ s + 1) 2 g (G x)) ∧
      ¬ (8 : ℤ) ∣ o.degree o' (finrank_spherePowModel 2 n)
        ((BoundaryDegree.radial (testSpace (2 ^ s + 1) 2)).comp
          ⟨fun x => ⟨G x, hne x⟩, G.continuous.subtype_mk _⟩) := by
  refine ⟨linTestMap n (2 ^ s + 1), linTestMap_ne_zero hdim, linTestMap_equivariant, ?_⟩
  change ¬ (8 : ℤ) ∣ o.degree o' (finrank_spherePowModel 2 n) (restrictedTestMap hdim)
  intro h
  have h0 : (0 : ℤ) ≡ 4 [ZMOD 8] :=
    (Int.modEq_zero_iff_dvd.mpr h).symm.trans (lemma_5_2 hs hdim o o')
  norm_num [Int.ModEq] at h0

end TransversalEquipartitions
