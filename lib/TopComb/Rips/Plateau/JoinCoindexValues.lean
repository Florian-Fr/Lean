module

public import TopComb.Index.HomologicalCoindex
public import TopComb.MetricThickening.CriticalSphere.TetrahedralHomology
public import TopComb.Rips.Plateau.JoinHeight
public import TopComb.Rips.Plateau.PointedSimplices
public import TopComb.Rips.Plateau.SimplexCoindex
public import TopComb.Volovikov.FieldAcyclic
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo

/-!
# The coindex of the join `S^m ∗ F_m` for `m = 1, 2, 3, 7`

Let `F_m` be the space of regular `(m+1)`-simplices inscribed in `S^m`, and `J_m = S^m ∗ F_m`. Then

* `coind_simplexJoin_one`: `coind J_1 = 3`;
* `coind_simplexJoin_two`: `coind J_2 = 6`;
* `coind_simplexJoin_three`: `coind J_3 = 7`;
* `coind_simplexJoin_seven`: `coind J_7 = 15`;
* `coind_eq_ht_of_odd`: for `m = 1, 3, 7` the coindex and the Stiefel–Whitney height agree, for
  `F_m` and for `J_m`;
* `ht_simplexSpace_two`, `ht_simplexJoin_two`: `ht F_2 = 3` and `ht J_2 = 6`;
* `coindexGE_simplexJoin_add_four`: `coind J_m ≥ m + 4` for `m ≥ 2`.

The upper bounds are the inequality `coind J_m ≤ m + 1 + ht F_m` together with `ht F_m ≤ m` for odd
`m` and `ht F_2 ≤ 3`; the last bound holds since the orbit space of `F_2` is a closed manifold of
dimension three. For `m = 1, 3, 7` the lower bound `m + R_m` comes from Clifford modules. For
`m = 2` the space `J_2` is simply connected, and `H_i(J_2; 𝔽₂) = 0` for `0 < i < 6`, since the
integral homology of `J_2` in these degrees is `ℤ/3` for `i = 4` and zero otherwise.

These are the statements on `J_m` in the proof of Theorem D of S. Lim, F. Mémoli, Q. Wang, *The
First Plateau for the Vietoris–Rips Coindex of Spheres*, arXiv:2612.10355.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti Real Topology
open TopComb.Discontinuity TopComb.AlexandrovSpaces TauCeti.SU2 Quaternion

namespace TopComb

/-! ### Homology modulo two -/

/-- If multiplication by two is onto on `H_{n+1}(X; ℤ)` and injective on `H_n(X; ℤ)`, then
`H_{n+1}(X; 𝔽₂) = 0`. -/
theorem subsingleton_modTwo_homology_succ (X : TopCat.{0}) (n : ℕ)
    (hs : ∀ x : ((singularChains ℤ).obj X).homology (n + 1), ∃ y, (2 : ℤ) • y = x)
    (hi : ∀ x : ((singularChains ℤ).obj X).homology n, (2 : ℤ) • x = 0 → x = 0) :
    Subsingleton (((singularChains (ZMod 2)).obj X).homology (n + 1)) := by
  let e (k : ℕ) : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) ≃ₗ[ℤ] ((singularChains ℤ).obj X).homology k :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso
      (ULift.moduleEquiv : ULift ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app X).toLinearEquiv
  have h1 : Function.Surjective (X.singularHomologyReductionModTwo (n + 1)) :=
    (X.surjective_singularHomologyReductionModTwo_succ_iff n).2 <|
      (injective_iff_map_eq_zero _).2 fun x hx => by
        have h2 : (2 : ℤ) • e n x = 0 := by
          refine Eq.trans ?_ ((congrArg (e n) hx).trans (map_zero _))
          refine Eq.trans ?_ (congrArg (e n) (int_smul_eq_zsmul _ 2 x).symm)
          exact (map_zsmul (e n).toAddMonoidHom 2 x).symm
        exact (e n).injective ((hi _ h2).trans (map_zero _).symm)
  have h2 : LinearMap.ker (X.singularHomologyReductionModTwo (n + 1)).hom = ⊤ := by
    rw [X.ker_singularHomologyReductionModTwo (n + 1)]
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨y, hy⟩ := hs (e (n + 1) x)
    refine ⟨(e (n + 1)).symm y, (int_smul_eq_zsmul _ 2 _).trans ((e (n + 1)).injective ?_)⟩
    refine ((map_zsmul (e (n + 1)).toAddMonoidHom 2 _).trans ?_).trans hy
    exact congrArg ((2 : ℤ) • ·) ((e (n + 1)).apply_symm_apply y)
  have h3 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} (ZMod 2)))).obj X) := by
    refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun z => ?_)
    obtain ⟨x, rfl⟩ := h1 z
    exact LinearMap.mem_ker.1 (h2 ▸ Submodule.mem_top :
      x ∈ LinearMap.ker (X.singularHomologyReductionModTwo (n + 1)).hom)
  have h4 := (X.isZero_singularHomology_modTwo_iff' (n + 1)).1 (h3.of_iso
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).mapIso
      (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ℤ] ZMod 2).toModuleIso.symm).app X))
  exact ModuleCat.isZero_iff_subsingleton.1 h4

namespace Z2

open Height.DoubleCover

/-- **The height is at most the dimension**: if the orbit space of a free `ℤ/2`-space is a Hausdorff
manifold of dimension `d`, then `ω^{d+1} = 0`. -/
theorem heightLE_of_chartedSpace {X : Type} [TopologicalSpace X] [MulAction ℤˣ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E (Orbits X)] [T2Space (Orbits X)] {d : ℕ} (hd : Module.finrank ℝ E = d) :
    HeightLE X d := fun hX => by
  have h := (Volovikov.isZero_singularHomology_iff_subsingleton_singularCohomology (ZMod 2)
    (TopCat.of (Orbits X)) (d + 1)).1
      (isZero_singularHomology_of_lt (E := E) (ModuleCat.of (ZMod 2) (ZMod 2)) hd
        (Nat.lt_succ_self d))
  exact h.elim _ _

end Z2

namespace Rips.Plateau

open Examples CriticalSphere CriticalSphere.RegularFrame

/-! ### The case `m = 2` -/

/-- The orbit space of `F_2` is a manifold of dimension three. -/
theorem nonempty_chartedSpace_orbits_simplexSpace_two :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Z2.Orbits (SimplexSpace 2))) := by
  have := isCancelSMul_simplexSpace (m := 2) one_le_two
  have : Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
  let e : Metric.sphere (0 : ℍ[ℝ]) 1 ≃ₜ SU2 :=
    unitaryHomeomorphSphere.symm.trans unitaryContinuousMulEquivSpecialUnitaryGroup.toHomeomorph
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) SU2 := e.chartedSpace
  have hf : Finite binaryTetrahedralSubgroup := inferInstance
  have h1 := binaryTetrahedralSubgroup.isQuotientCoveringMap (Set.toFinite _).isDiscrete
  have h2 := Z2.isQuotientCoveringMap_orbitMap (X := SimplexSpace 2)
  let c := tetrahedralSpaceHomeomorph.trans (simplexModuliHomeomorph 2)
  exact ⟨((h2.isCoveringMap.isLocalHomeomorph.comp c.isLocalHomeomorph).comp
    h1.isCoveringMap.isLocalHomeomorph).chartedSpace
      ((h2.surjective.comp c.surjective).comp h1.surjective)⟩

/-- **The Stiefel–Whitney height of `F_2` is at most three.** -/
theorem heightLE_simplexSpace_two : Z2.HeightLE (SimplexSpace 2) 3 := by
  have := isCancelSMul_simplexSpace (m := 2) one_le_two
  obtain ⟨_⟩ := nonempty_chartedSpace_orbits_simplexSpace_two
  exact Z2.heightLE_of_chartedSpace (E := EuclideanSpace ℝ (Fin 3)) (by simp)

/-- The critical metric thickening of the two-sphere is homotopy equivalent to `J_2`. -/
def criticalTwoSphereEquiv : ContinuousMap.HomotopyEquiv
    (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 2)) (arccos (-1 / 3))))
    (SimplexJoin 2) := by
  have hr : arccos (-1 / 3) = regularSimplexAngle (SphereAmbient 2) := by
    rw [regularSimplexAngle_eq, simplexAngle]
    norm_num
  rw [hr]
  exact theorem_5_4_geodesic_moduli 2

instance : SimplyConnectedSpace (SimplexJoin 2) :=
  have : PathConnectedSpace (AngSphere (SphereAmbient 2)) := by
    have : PathConnectedSpace (Metric.sphere (0 : SphereAmbient 2) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
        (Module.lt_rank_of_lt_finrank (by simp)) _ zero_le_one)
    exact AngSphere.homeomorph.symm.surjective.pathConnectedSpace
      AngSphere.homeomorph.symm.continuous
  QuotientJoin.simplyConnectedSpace_of_left

/-- The integral homology of the critical metric thickening of the two-sphere in degrees `1, …, 5`
is finitely generated, and multiplication by two is bijective on it. -/
theorem criticalTwoSphere_homology (i : ℕ) (h0 : 0 < i) (h6 : i < 6) :
    Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient 2)) (arccos (-1 / 3)))))).homology i) ∧
    Function.Bijective fun x : ((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient 2)) (arccos (-1 / 3)))))).homology i =>
        (2 : ℤ) • x := by
  let X := TopCat.of (ComplexThickening
    (vietorisRipsLe (AngSphere (SphereAmbient 2)) (arccos (-1 / 3))))
  have hz : ∀ {H : ModuleCat.{0} ℤ}, IsZero H →
      Module.Finite ℤ H ∧ Function.Bijective fun x : H => (2 : ℤ) • x := fun hH => by
    have := ModuleCat.isZero_iff_subsingleton.1 hH
    exact ⟨inferInstance, fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩
  have hred : ∀ k, k + 1 ≤ 3 → IsZero (((singularChains ℤ).obj X).homology (k + 1)) := by
    intro k hk
    have h := isZero_criticalGeodesicSphereReducedHomology 2 (k + 1) hk
    rw [show arccos (-1 / (((2 : ℕ) : ℝ) + 1)) = arccos (-1 / 3) by norm_num] at h
    exact h.of_iso ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) k).app X).symm
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rcases (by omega : k + 1 ≤ 3 ∨ k = 3 ∨ k = 4) with hk | rfl | rfl
  · exact hz (hred k hk)
  · let e := criticalGeodesicTwoSphereFourthHomologyAddEquiv
    refine ⟨?_, ?_⟩
    · have : Module.Finite ℤ (ZMod 3) := inferInstance
      exact Module.Finite.equiv e.symm.toIntLinearEquiv
    · have h3 : Function.Bijective fun x : ZMod 3 => (2 : ℤ) • x := by decide
      have h : (fun x => (2 : ℤ) • x) = e.symm ∘ (fun x : ZMod 3 => (2 : ℤ) • x) ∘ e := by
        funext x
        exact ((congrArg e.symm (map_zsmul e 2 x).symm).trans (e.symm_apply_apply _)).symm
      exact h ▸ (e.symm.bijective.comp h3).comp e.bijective
  · exact hz isZero_criticalGeodesicTwoSphereFifthHomology

/-- **`coind J_2 ≥ 6`.** -/
theorem coindexGE_simplexJoin_two : Z2.CoindexGE (SimplexJoin 2) 6 := by
  let e := criticalTwoSphereEquiv
  have : SimplyConnectedSpace (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient 2)) (arccos (-1 / 3)))) :=
    e.simplyConnectedSpace_iff.2 inferInstance
  let X := TopCat.of (ComplexThickening
    (vietorisRipsLe (AngSphere (SphereAmbient 2)) (arccos (-1 / 3))))
  let e0 : ((singularChains ℤ).obj X).homology 0 ≃ₗ[ℤ] ℤ :=
    (asIso (X.singularHomology₀ε (ModuleCat.of ℤ ℤ))).toLinearEquiv
  refine Z2.coindexGE_of_modTwo_homology (fun i hi => ?_) fun i h0 hi => ?_
  · let c := (e.singularHomologyIso (ModuleCat.of ℤ ℤ) i).toLinearEquiv
    have hX : Module.Finite ℤ (((singularChains ℤ).obj X).homology i) := by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact Module.Finite.equiv e0.symm
      · exact (criticalTwoSphere_homology i h0 hi).1
    exact @Module.Finite.equiv _ _ _ _ _ _ _ _ hX c
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    let c := (e.singularHomologyIso (ModuleCat.of (ZMod 2) (ZMod 2)) (k + 1)).toLinearEquiv
    have h := subsingleton_modTwo_homology_succ X k
      (criticalTwoSphere_homology (k + 1) h0 hi).2.surjective fun x hx => by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · have h2 : (2 : ℤ) • e0 x = 0 := by
            refine Eq.trans ?_ ((congrArg e0 hx).trans (map_zero _))
            exact (map_zsmul e0.toAddMonoidHom 2 x).symm
          exact e0.injective
            (((smul_eq_zero.1 h2).resolve_left two_ne_zero).trans (map_zero _).symm)
        · exact (criticalTwoSphere_homology k hk (by omega)).2.injective
            (hx.trans (zsmul_zero 2).symm)
    exact @Equiv.subsingleton _ _ c.symm.toEquiv h

/-! ### The values -/

theorem radonNumber_one : radonNumber 1 = 2 :=
  radonNumber_eq (u := 0) (v := 1) (by norm_num) (by decide)

theorem radonNumber_two : radonNumber 2 = 2 :=
  radonNumber_eq (u := 0) (v := 1) (by norm_num) (by decide)

theorem radonNumber_three : radonNumber 3 = 4 :=
  radonNumber_eq (u := 0) (v := 2) (by norm_num) (by decide)

theorem radonNumber_seven : radonNumber 7 = 8 :=
  radonNumber_eq (u := 0) (v := 3) (by norm_num) (by decide)

/-- For odd `m` with `R_m = m + 1` the coindex and the height of `F_m` are both equal to `m`, and
the coindex and the height of `J_m` are both equal to `2m + 1`. -/
theorem coind_eq_ht_of_odd {m : ℕ} (hm : Odd m) (h : radonNumber m = m + 1) :
    Z2.coind (SimplexSpace m) = (m : WithBot ℕ∞) ∧ Z2.ht (SimplexSpace m) = (m : WithBot ℕ∞) ∧
      Z2.coind (SimplexJoin m) = ((2 * m + 1 : ℕ) : WithBot ℕ∞) ∧
        Z2.ht (SimplexJoin m) = ((2 * m + 1 : ℕ) : WithBot ℕ∞) := by
  have := isCancelSMul_simplexSpace (m := m) hm.pos
  have := isCancelSMul_simplexJoin (m := m) hm.pos
  have h1 : Z2.ht (SimplexSpace m) ≤ (m : WithBot ℕ∞) :=
    Z2.ht_le_iff.2 (heightLE_simplexSpace_of_odd hm)
  have h2 : (m : WithBot ℕ∞) ≤ Z2.coind (SimplexSpace m) :=
    Z2.le_coind_iff.2 (by simpa [h] using coindexGE_simplexSpace (m := m) hm.pos)
  have h3 : Z2.ht (SimplexSpace m) = (m : WithBot ℕ∞) :=
    le_antisymm h1 (h2.trans Z2.coind_le_ht)
  have h4 : Z2.ht (SimplexJoin m) = ((2 * m + 1 : ℕ) : WithBot ℕ∞) := by
    rw [ht_simplexJoin hm.pos, h3, ← Nat.cast_add]
    congr 1
    omega
  have h5 : ((2 * m + 1 : ℕ) : WithBot ℕ∞) ≤ Z2.coind (SimplexJoin m) :=
    Z2.le_coind_iff.2 (by
      simpa [h, two_mul, add_assoc] using coindexGE_simplexJoin (m := m) hm.pos)
  exact ⟨le_antisymm (Z2.coind_le_ht.trans h1) h2, h3, le_antisymm (Z2.coind_le_ht.trans h4.le) h5,
    h4⟩

/-- **`coind J_1 = 3`.** -/
theorem coind_simplexJoin_one : Z2.coind (SimplexJoin 1) = ((3 : ℕ) : WithBot ℕ∞) :=
  (coind_eq_ht_of_odd (by decide) radonNumber_one).2.2.1

/-- **`coind J_2 = 6`.** -/
theorem coind_simplexJoin_two : Z2.coind (SimplexJoin 2) = ((6 : ℕ) : WithBot ℕ∞) := by
  have := isCancelSMul_simplexJoin (m := 2) one_le_two
  exact le_antisymm (Z2.coind_le_ht.trans (Z2.ht_le_iff.2
    (heightLE_simplexJoin one_le_two heightLE_simplexSpace_two)))
    (Z2.le_coind_iff.2 coindexGE_simplexJoin_two)

/-- **`coind J_3 = 7`.** -/
theorem coind_simplexJoin_three : Z2.coind (SimplexJoin 3) = ((7 : ℕ) : WithBot ℕ∞) :=
  (coind_eq_ht_of_odd (by decide) radonNumber_three).2.2.1

/-- **`coind J_7 = 15`.** -/
theorem coind_simplexJoin_seven : Z2.coind (SimplexJoin 7) = ((15 : ℕ) : WithBot ℕ∞) :=
  (coind_eq_ht_of_odd (by decide) radonNumber_seven).2.2.1

/-- The Stiefel–Whitney height of `J_2` is six. -/
theorem ht_simplexJoin_two : Z2.ht (SimplexJoin 2) = ((6 : ℕ) : WithBot ℕ∞) := by
  have := isCancelSMul_simplexJoin (m := 2) one_le_two
  exact le_antisymm (Z2.ht_le_iff.2 (heightLE_simplexJoin one_le_two heightLE_simplexSpace_two))
    (coind_simplexJoin_two.ge.trans Z2.coind_le_ht)

/-- The Stiefel–Whitney height of `F_2` is three. -/
theorem ht_simplexSpace_two : Z2.ht (SimplexSpace 2) = ((3 : ℕ) : WithBot ℕ∞) := by
  have := isCancelSMul_simplexSpace (m := 2) one_le_two
  refine le_antisymm (Z2.ht_le_iff.2 heightLE_simplexSpace_two) ?_
  by_contra! h
  have h1 : Z2.HeightLE (SimplexSpace 2) 2 := by
    by_contra h2
    exact h.not_ge (Z2.le_ht_iff.2 (not_not.1 fun h3 => h2 (Z2.heightLE_iff_not_heightGE.2 h3)))
  have h2 := ht_simplexJoin_two.symm.le.trans (Z2.ht_le_iff.2 (heightLE_simplexJoin one_le_two h1))
  exact absurd (WithBot.coe_le_coe.1 h2) (by decide)

/-- `R_m ≥ 4` for `m ≥ 3`. -/
theorem four_le_radonNumber {m : ℕ} (hm : 3 ≤ m) : 4 ≤ radonNumber m := by
  have h : 2 ≤ Nat.log 2 (m + 1) := Nat.le_log_of_pow_le one_lt_two (by omega)
  have := two_mul_log_le_radonNumber m
  omega

/-- `coind J_m ≥ m + 4` for `m ≥ 2` (Section 4 of arXiv:2612.10355, the
homological lower bound on the plateau width). -/
theorem coindexGE_simplexJoin_add_four {m : ℕ} (hm : 2 ≤ m) :
    Z2.CoindexGE (SimplexJoin m) (m + 4) := by
  rcases hm.eq_or_lt with rfl | h
  · exact coindexGE_simplexJoin_two
  · exact (coindexGE_simplexJoin (by omega)).mono (Nat.add_le_add_left (four_le_radonNumber h) m)

end Rips.Plateau

end TopComb
