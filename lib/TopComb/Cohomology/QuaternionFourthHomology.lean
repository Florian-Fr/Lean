module

public import TopComb.Cohomology.FiniteSubgroupCoset
public import TopComb.Cohomology.QuaternionSphere
public import TopComb.MetricThickening.CriticalSphere.TetrahedralHomology

/-!
# The fourth homology of the generalised quaternion groups

`H_4(Q; ℤ) = 0` for every finite subgroup `Q` of the group `S³` of unit quaternions
(`UnitQuaternion.groupHomology_four_eq_zero`), in particular for the generalised quaternion groups
of order `4 n` (`UnitQuaternion.groupHomology_quaternionGroup_four_eq_zero`). By transfer, `k`
annihilates `H_4(G; ℤ)` for a group `G` of order `4 n k` that contains such a quaternion group
(`UnitQuaternion.nsmul_groupHomology_four_eq_zero`).

## References

* H. Cartan, S. Eilenberg, *Homological Algebra*, Princeton University Press (1956), Chapter XII,
  Section 7.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits groupHomology TauCeti AlgebraicTopology Module Metric
open _root_.Quaternion
open scoped Quaternion

namespace TopComb.UnitQuaternion

open RegularCover

instance pathConnectedSpace : PathConnectedSpace (unitary ℍ) := by
  have : PathConnectedSpace (sphere (0 : ℍ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
      (by rw [← finrank_eq_rank, Quaternion.finrank_eq_four]; norm_num) 0 zero_le_one)
  exact unitaryHomeomorphSphere.symm.surjective.pathConnectedSpace
    unitaryHomeomorphSphere.symm.continuous

/-- The homology of the group of unit quaternions is the homology of `S³`. -/
def homologyIso (i : ℕ) : intHomology (unitary ℍ) i ≅ intHomology (sphere (0 : ℍ) 1) i :=
  (HomologicalComplex.homologyFunctor _ _ i).mapIso
    ((singularChains ℤ).mapIso (TopCat.isoOfHomeo unitaryHomeomorphSphere))

theorem isZero_homology {i : ℕ} (hi : 0 < i) (h3 : i ≠ 3) : IsZero (intHomology (unitary ℍ) i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  let R := ModuleCat.of ℤ ℤ
  exact (isZero_reducedSingularHomologyFunctor_sphere_of_ne R
    (show finrank ℝ ℍ = 3 + 1 from Quaternion.finrank_eq_four) (by omega)).of_iso
      (homologyIso (j + 1) ≪≫
        ((reducedSingularHomologySuccIso R j).app (TopCat.of (sphere (0 : ℍ) 1))).symm)

/-- The third homology of the group of unit quaternions is infinite cyclic. -/
def homologyThreeIso : intHomology (unitary ℍ) 3 ≅ ModuleCat.of ℤ ℤ :=
  homologyIso 3 ≪≫ ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 2).app
    (TopCat.of (sphere (0 : ℍ) 1))).symm ≪≫
      reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
        ((stdOrthonormalBasis ℝ ℍ).reindex (finCongr Quaternion.finrank_eq_four) :
          OrthonormalBasis (Fin (3 + 1)) ℝ ℍ)

/-- `H_4(Q; ℤ) = 0` for a finite group `Q` of unit quaternions. -/
theorem groupHomology_four_eq_zero (Q : Subgroup (unitary ℍ)) [Finite Q]
    (x : groupHomology (Rep.trivial ℤ Q ℤ) 4) : x = 0 := by
  let : Fact (finrank ℝ ℍ = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (unitary ℍ) :=
    unitaryHomeomorphSphere.symm.chartedSpace
  refine FiniteSubgroup.groupHomology_eq_zero Q (V := EuclideanSpace ℝ (Fin 3)) (n := 2)
    (by simp) (fun i h h' => isZero_homology h (by omega)) (fun r y hr hy => ?_) x
  apply homologyThreeIso.toLinearEquiv.injective
  have h := congrArg homologyThreeIso.toLinearEquiv hy
  rw [map_nsmul, map_zero] at h
  rw [map_zero]
  exact (smul_eq_zero.mp h).resolve_left hr

/-- **The fourth integral homology of a generalised quaternion group is zero.** -/
theorem groupHomology_quaternionGroup_four_eq_zero (n : ℕ) [NeZero n]
    (x : groupHomology (Rep.trivial ℤ (QuaternionGroup n) ℤ) 4) : x = 0 := by
  let e := MonoidHom.ofInjective (QuaternionSphere.toUnitary_injective n)
  have : Finite (QuaternionSphere.toUnitary n).range := Finite.of_equiv _ e.toEquiv
  apply (groupHomologyTrivialCongr e 4).toLinearEquiv.injective
  rw [map_zero]
  exact groupHomology_four_eq_zero _ _

/-- If a finite group `G` of order `4 n k` contains a generalised quaternion group of order `4 n`,
then `k` annihilates `H_4(G; ℤ)`. -/
theorem nsmul_groupHomology_four_eq_zero {G : Type} [Group G] [Finite G] {n k : ℕ} [NeZero n]
    {f : QuaternionGroup n →* G} (hf : Function.Injective f) (hG : Nat.card G = 4 * n * k)
    (x : groupHomology (Rep.trivial ℤ G ℤ) 4) : k • x = 0 := by
  let S := f.range
  let e : QuaternionGroup n ≃* S := MonoidHom.ofInjective hf
  have hS : Nat.card S = 4 * n := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hi : S.index = k := by
    have h := S.card_mul_index
    rw [hS, hG] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by norm_num) (NeZero.pos n)) h
  rw [← hi]
  have h0 (y : groupHomology (Rep.trivial ℤ S ℤ) 4) : y = 0 := by
    apply (groupHomologyTrivialCongr e 4).symm.toLinearEquiv.injective
    rw [map_zero]
    exact groupHomology_quaternionGroup_four_eq_zero n _
  exact TauCeti.groupHomology.index_nsmul_eq_zero_of_transfer_eq_zero (h0 _)

end TopComb.UnitQuaternion
