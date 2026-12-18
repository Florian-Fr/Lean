module

public import TopComb.MassPartition.MomentCurve.Standard

@[expose] public section

/-!
# The degree of the restricted test map of the standard configuration

For `2(n + 1) = 3j + 1` (`d = n + 1`), the test map of the standard configuration of `j` masses
along the moment curve in `ℝᵈ`, restricted to pairs of linear hyperplanes and normalized, is a map
`φ̃ : (Sⁿ)² → S(U₂^{⊕j})` between manifolds of dimension `2n` (`restrictedTestMap`). Its degree is
`κ (1 − (−1)ⁿ) [j, (j + 1)/2]_{q=−1}` for a sign `κ = ±1` (`degree_restrictedTestMap`), that is,
`±2 C((j − 1)/2, (j − 1)/4)` for `d` even and `0` for `d` odd (arXiv:1502.02975, Lemma 5.6).

The proof follows the outline of the proof of Lemma 5.6 of arXiv:1502.02975 and computes each
local degree. On `W = Bᵈ × S^{d−1}`, the pairs of an affine hyperplane with the origin on its
positive side and a linear hyperplane, the test map `stdMap` has no zeros on the boundary
`(S^{d−1})²`, so the degree of `φ̃` is `± ` the local degree of `stdMap` at `0` on the
interior (`TopComb.BallSphereDegree.degree_ballSphere_eq`). The zeros have `q₀ ≠ 0`, where `q` is
the normal of the linear hyperplane, so the local degree is the sum of the local degrees over the
hemispheres `q₀ > 0` and `q₀ < 0` (`TopComb.HomologicalOrientation.localDegree_eq_add`).

* Over `q₀ > 0`, in the hemisphere chart `(x, q) ↦ (x/√(1 + |x|²), q without q₀)`, the test map
  is the reference map in the graph chart of the cell `θ₁` (`sliceRef`, `testEquiv_stdMap_pos`),
  whose Brouwer degree is `κ [j, (j + 1)/2]_{q=−1}` (`brouwerDegree_sliceRef_eq`).
* Over `q₀ < 0`, reversing the linear hyperplane (`ε₂`) changes the test map by a linear map of
  determinant `1` (`det_modelSign`) and the chart by `w ↦ −w` on `ℝⁿ`, of determinant `(−1)ⁿ`
  (`testEquiv_stdMap_neg`); the two hemisphere charts induce opposite orientations
  (`TopComb.BallSphereDegree.comap_hemi_neg`).

The local degree on the interior is therefore `ρ B − ρ (−1)ⁿ B` with `B` the Brouwer degree of the
reference map (`localDegree_testEquiv_stdMap`).
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric Module
open TauCeti TauCeti.HomologicalOrientation
open TopComb.Dihedral TopComb.Products TopComb.SphereDegree TopComb.BallSphereDegree
open TopComb.BoundaryDegree

namespace TopComb.MassPartition

variable {n j : ℕ}

/-! ### The test maps into `U₂^{⊕j}` -/

/-- A family of `j` vectors of `ℝ^{(ℤ/2)²}` with zero sums, as a vector of `U₂^{⊕j}`. -/
def toTestSpace (w : Fin j → (Fin 2 → ZMod 2) → ℝ) (hw : ∀ l, ∑ β, w l β = 0) :
    testSpace j 2 :=
  ⟨WithLp.toLp 2 fun p => w p.1 p.2, mem_testSpace.2 hw⟩

theorem toTestSpace_apply (w : Fin j → (Fin 2 → ZMod 2) → ℝ) (hw : ∀ l, ∑ β, w l β = 0)
    (l : Fin j) (β : Fin 2 → ZMod 2) :
    (toTestSpace w hw : EuclideanSpace ℝ (Fin j × (Fin 2 → ZMod 2))) (l, β) = w l β := rfl

theorem toTestSpace_eq_zero {w : Fin j → (Fin 2 → ZMod 2) → ℝ} {hw : ∀ l, ∑ β, w l β = 0}
    (h : toTestSpace w hw = 0) : w = 0 := by
  funext l β
  calc w l β = (toTestSpace w hw : EuclideanSpace ℝ (Fin j × (Fin 2 → ZMod 2))) (l, β) := rfl
    _ = 0 := by rw [h]; rfl

/-- **The test map on `W`** of the standard configuration, `Bⁿ⁺¹ × Sⁿ → U₂^{⊕j}`. -/
def stdMap (n j : ℕ) : C(BallSphere n, testSpace j 2) :=
  ⟨fun p => toTestSpace (stdVal j p) (sum_testMap_stdMass (stdPair p)), by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun q => ?_)) _
    exact continuous_stdVal q.1 q.2⟩

/-- **The test map of the standard configuration on pairs of linear hyperplanes**,
`Y_{d−1,2} = (Sⁿ)² → U₂^{⊕j}`: the test map composed with the inclusion of the equators. -/
def linTestMap (n j : ℕ) : C(Fin 2 → Examples.Sphere n, testSpace j 2) :=
  ⟨fun y => toTestSpace (testMap (stdMass (n + 1) j) (equatorPow 2 n y))
      (sum_testMap_stdMass (equatorPow 2 n y)), by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun q => ?_)) _
    exact (continuous_testMap_stdMass q.1 q.2).comp (equatorPow 2 n).continuous⟩

theorem stdPair_bdryIncl (y : Fin 2 → Examples.Sphere n) :
    stdPair (bdryIncl n y) = equatorPow 2 n y := by
  funext i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact affSphere_of_norm_eq_one (norm_bdryIncl n y)
  · rfl

theorem stdMap_bdryIncl (y : Fin 2 → Examples.Sphere n) :
    stdMap n j (bdryIncl n y) = linTestMap n j y := by
  refine Subtype.ext (PiLp.ext fun q => ?_)
  change stdVal j (bdryIncl n y) q.1 q.2 = testMap (stdMass (n + 1) j) (equatorPow 2 n y) q.1 q.2
  rw [stdVal, stdPair_bdryIncl]

theorem stdMap_ne_zero (hdim : 2 * (n + 1) = 3 * j + 1) (p : BallSphere n)
    (h : ‖(p.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 ∨
      (p.2 : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0) : stdMap n j p ≠ 0 :=
  fun h0 => stdVal_ne_zero hdim p h
    (toTestSpace_eq_zero (hw := sum_testMap_stdMass (stdPair p)) h0)

/-- No pair of linear hyperplanes is an equipartition of the standard configuration. -/
theorem linTestMap_ne_zero (hdim : 2 * (n + 1) = 3 * j + 1) (y : Fin 2 → Examples.Sphere n) :
    linTestMap n j y ≠ 0 := by
  rw [← stdMap_bdryIncl]
  exact stdMap_ne_zero hdim _ (Or.inl (norm_bdryIncl n y))

/-- **The normalized restriction `φ̃ : (Sⁿ)² → S(U₂^{⊕j})`** of the test map of the standard
configuration to pairs of linear hyperplanes. -/
def restrictedTestMap (hdim : 2 * (n + 1) = 3 * j + 1) :
    C(Fin 2 → Examples.Sphere n, testSphere j 2) :=
  (radial (testSpace j 2)).comp
    ⟨fun y => ⟨linTestMap n j y, linTestMap_ne_zero hdim y⟩, by fun_prop⟩

theorem coe_restrictedTestMap_apply (hdim : 2 * (n + 1) = 3 * j + 1)
    (y : Fin 2 → Examples.Sphere n) :
    (restrictedTestMap hdim y : testSpace j 2) = ‖linTestMap n j y‖⁻¹ • linTestMap n j y :=
  coe_radial_apply _

/-! ### Coordinates -/

/-- The Walsh coordinates of `U₂^{⊕j}`, with the two factors of `(ℤ/2)²` exchanged. -/
def testCoord (j : ℕ) : testSpace j 2 →ₗ[ℝ] Crd j 0 where
  toFun v := (fun l k => walsh (fun β => (v : EuclideanSpace ℝ (Fin j × (Fin 2 → ZMod 2)))
    (l, swapLabel β)) (walshSet k), 0)
  map_add' v w := by
    refine Prod.ext (funext fun l => funext fun k => ?_) (by simp)
    simp [walsh, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    refine Prod.ext (funext fun l => funext fun k => ?_) (by simp)
    simp [walsh, Finset.mul_sum, mul_left_comm]

theorem testCoord_fst (v : testSpace j 2) (l : Fin j) (k : Fin 3) :
    (testCoord j v).1 l k = walsh (fun β => (v : EuclideanSpace ℝ (Fin j × (Fin 2 → ZMod 2)))
      (l, swapLabel β)) (walshSet k) := rfl

theorem testCoord_injective : Function.Injective (testCoord j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h1 := congrArg Prod.fst hv
  have hl : ∀ l, (fun β => (v : EuclideanSpace ℝ (Fin j × (Fin 2 → ZMod 2)))
      (l, swapLabel β)) = 0 := fun l => by
    refine eq_zero_of_walsh ?_ fun S hS => ?_
    · rw [← mem_testSpace.1 v.2 l]
      exact Equiv.sum_comp swapLabelPerm
        (fun β => (v : EuclideanSpace ℝ (Fin j × (Fin 2 → ZMod 2))) (l, β))
    · have hS' : S = {0} ∨ S = {1} ∨ S = Finset.univ := by
        revert hS; revert S; decide
      rcases hS' with rfl | rfl | rfl
      · exact congrFun (congrFun h1 l) 0
      · exact congrFun (congrFun h1 l) 1
      · exact congrFun (congrFun h1 l) 2
  refine Subtype.ext ?_
  ext ⟨l, β⟩
  have := congrFun (hl l) (swapLabel β)
  simp only [swapLabel_swapLabel, Pi.zero_apply] at this
  exact this

theorem finrank_testSpace_eq [NeZero j] :
    finrank ℝ (testSpace j 2) = finrank ℝ (Crd j 0) := by
  rw [(fact_finrank_testSpace j 2).out]
  have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.2 (NeZero.ne j)
  simp [Crd, Module.finrank_prod, Module.finrank_pi_fintype]
  omega

/-- The Walsh coordinates as a linear isomorphism `U₂^{⊕j} ≅ ℝ^{j × 3}`. -/
def testCoordEquiv (j : ℕ) [NeZero j] : testSpace j 2 ≃L[ℝ] Crd j 0 :=
  (LinearMap.linearEquivOfInjective (testCoord j) testCoord_injective
    finrank_testSpace_eq).toContinuousLinearEquiv

theorem testCoordEquiv_apply [NeZero j] (v : testSpace j 2) :
    testCoordEquiv j v = testCoord j v := rfl

/-- The model `ℝⁿ⁺¹ × ℝⁿ` of `ℝⁿ⁺¹ × Sⁿ` as the coordinates `Sl n` of the graph chart. -/
def slModel (n : ℕ) : BallSphereModel n ≃L[ℝ] Sl n :=
  (ContinuousLinearEquiv.prodComm ℝ _ _).trans
    ((EuclideanSpace.equiv (Fin n) ℝ).prodCongr (EuclideanSpace.equiv (Fin (n + 1)) ℝ))

theorem slModel_apply (w : BallSphereModel n) :
    slModel n w = (WithLp.ofLp w.2, WithLp.ofLp w.1) := rfl

/-- The coordinates of `U₂^{⊕j}` carried to the model `ℝⁿ⁺¹ × ℝⁿ`. -/
def crdModel (hdim : 2 * (n + 1) = 3 * j + 1) : Crd j 0 ≃L[ℝ] BallSphereModel n :=
  (crdSl (n := n) (m := j) (e := 0) (by omega)).trans (slModel n).symm

/-- **The linear isomorphism `U₂^{⊕j} ≅ ℝⁿ⁺¹ × ℝⁿ`** in which the test map is the reference map. -/
def testEquiv (hdim : 2 * (n + 1) = 3 * j + 1) [NeZero j] :
    testSpace j 2 ≃L[ℝ] BallSphereModel n :=
  (testCoordEquiv j).trans (crdModel hdim)

theorem testEquiv_apply (hdim : 2 * (n + 1) = 3 * j + 1) [NeZero j] (v : testSpace j 2) :
    testEquiv hdim v = crdModel hdim (testCoord j v) := rfl

/-- The reference map of the standard intervals in the graph chart of `θ₁`. -/
def stdRef (hdim : 2 * (n + 1) = 3 * j + 1) : Sl (n + 0) → Sl (n + 0) :=
  sliceRef n 0 (stdLo j) (stdHi j) (by omega)

/-- The reference map in the coordinates of the model `ℝⁿ⁺¹ × ℝⁿ`. -/
def modelRef (hdim : 2 * (n + 1) = 3 * j + 1) (w : BallSphereModel n) : BallSphereModel n :=
  (slModel n).symm (stdRef hdim (slModel n w))

theorem modelRef_eq (hdim : 2 * (n + 1) = 3 * j + 1) (w : BallSphereModel n) :
    modelRef hdim w = crdModel hdim (coordMap (refF (n + 1) 0 (stdLo j) (stdHi j))
      (refG (n + 1) 0) (slicePt n 0 (slModel n w))) := rfl

/-! ### The reference map of the standard intervals -/

section Reference

variable (hdim : 2 * (n + 1) = 3 * j + 1)

include hdim in
theorem continuous_stdRef : Continuous (stdRef hdim) :=
  continuous_sliceRef (intervals_std j).lt

include hdim in
/-- The zeros of the reference map in the graph chart are regular. -/
theorem stdRef_regular (hj : 0 < j) (v : Sl (n + 0)) (hv : v ∈ sliceDom₁ (n + 0))
    (h0 : stdRef hdim v = 0) :
    HasFDerivAt (stdRef hdim) (fderiv ℝ (stdRef hdim) v) v ∧
      (fderiv ℝ (stdRef hdim) v).det ≠ 0 := by
  have hI := intervals_std j
  have hx := (sliceRef_eq_zero_iff hI.lt).1 h0
  have hS := (slicePt_mem_chartSrc hI (stdLo_nonneg j) hdim hv hx).1
  obtain ⟨hk, hk', hN⟩ := hI.ownLex_cards hdim hS
  obtain ⟨L, hL, hdet, -⟩ := hasFDerivAt_sliceRef hI hj (stdLo_nonneg j) hdim (by omega)
    (by omega) hv hx rfl hk hk' hN
  have hf : fderiv ℝ (stdRef hdim) v = L := hL.fderiv
  rw [hf]
  exact ⟨hL, hdet⟩

include hdim in
/-- The reference map in the graph chart has no zeros on the boundary of the chart domain. -/
theorem stdRef_frontier : (0 : Sl (n + 0)) ∉ stdRef hdim '' frontier (sliceDom₁ (n + 0)) := by
  have hI := intervals_std j
  rintro ⟨v, hv, hF⟩
  obtain ⟨h1, h2, h12⟩ := frontier_sliceDom₁ hv
  obtain ⟨c0, c1, c2, -, -⟩ := slicePt_coords (c := n) (e := 0) h1 h2
  refine ref_not_mem_zeroSet_wall₁ hI (stdLo_nonneg j) hdim _ c0 ?_
    ((sliceRef_eq_zero_iff hI.lt).1 hF)
  rcases h12 with h | h
  · left; rw [c1, h, sub_self, Real.sqrt_zero]
  · right; rw [c2, h, sub_self, Real.sqrt_zero]

include hdim in
theorem finite_zeros_stdRef (hj : 0 < j) :
    {v ∈ sliceDom₁ (n + 0) | stdRef hdim v = 0}.Finite :=
  finite_zeros_of_hasFDerivAt isOpen_sliceDom₁ isBounded_sliceDom₁
    (continuous_stdRef hdim).continuousOn (stdRef_frontier hdim)
    (fun v hv h => (stdRef_regular hdim hj v hv h).1)
    (fun v hv h => (stdRef_regular hdim hj v hv h).2)

include hdim in
/-- **The Brouwer degree of the reference map in the graph chart** is
`κ [j, (j + 1)/2]_{q=−1}`. -/
theorem brouwerDegree_stdRef (hj : 0 < j) :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧
      brouwerDegree (stdRef hdim) (sliceDom₁ (n + 0)) 0 = κ * signedCount j ((j + 1) / 2) :=
  brouwerDegree_sliceRef_eq (intervals_std j) hj (stdLo_nonneg j) hdim (by omega)

end Reference

/-! ### The test map in the hemisphere charts -/

theorem testCoord_stdMap_of_pos (p : BallSphere n)
    (hq : 0 < (p.2 : EuclideanSpace ℝ (Fin (n + 1))) 0) :
    testCoord j (stdMap n j p) = coordMap (refF (n + 1) 0 (stdLo j) (stdHi j)) (refG (n + 1) 0)
      (slicePt n 0 (WithLp.ofLp (dropE 0 (p.2 : EuclideanSpace ℝ (Fin (n + 1)))),
        WithLp.ofLp (p.1 : EuclideanSpace ℝ (Fin (n + 1))))) := by
  rw [← libPair_stdPair_eq_slicePt p hq]
  refine Prod.ext (funext fun l => funext fun k => ?_) (funext fun i => funext fun k => k.elim0)
  rw [testCoord_fst]
  change walsh (fun β => stdVal j p l (swapLabel β)) (walshSet k) = walsh _ (walshSet k)
  congr 1
  funext β
  rw [stdVal, testMap_stdMass, swapLabel_swapLabel]

/-- The signs `(−1, 1, −1)` of the Walsh coordinates under `ε₂`. -/
def crdSign : Fin 3 → ℝ := ![-1, 1, -1]

/-- The action of `ε₂` (with the factors exchanged, of `ε₁`) on the coordinates. -/
def signCrd (j : ℕ) : Crd j 0 →L[ℝ] Crd j 0 :=
  (ContinuousLinearMap.pi fun l => (LinearMap.toContinuousLinearMap
    (Matrix.toLin' (Matrix.diagonal crdSign))).comp (ContinuousLinearMap.proj l)).prodMap
    (ContinuousLinearMap.id ℝ _)

theorem signCrd_fst (x : Crd j 0) (l : Fin j) (k : Fin 3) :
    (signCrd j x).1 l k = crdSign k * x.1 l k := by
  simp [signCrd, Matrix.mulVec_diagonal]

theorem signCrd_snd (x : Crd j 0) : (signCrd j x).2 = x.2 := rfl

theorem det_signCrd : (signCrd j).det = 1 := by
  have h : (signCrd j : Crd j 0 →ₗ[ℝ] Crd j 0) =
      (LinearMap.pi fun l : Fin j => (Matrix.toLin' (Matrix.diagonal crdSign)).comp
        (LinearMap.proj l)).prodMap LinearMap.id := rfl
  rw [ContinuousLinearMap.det, h, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_id,
    mul_one]
  simp [LinearMap.det_toLin', Matrix.det_diagonal, crdSign, Fin.prod_univ_three]

theorem walsh_swapLabel_translate (y : (Fin 2 → ZMod 2) → ℝ) (S : Finset (Fin 2)) :
    walsh (fun β => y (swapLabel β + Pi.single 1 1)) S =
      (if (0 : Fin 2) ∈ S then -1 else 1) * walsh (fun β => y (swapLabel β)) S := by
  rw [← walsh_translate (fun β => y (swapLabel β)) 0 S]
  congr 1
  funext β
  congr 1
  funext i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · simp [swapLabel]
  · simp [swapLabel]

/-- Reversing the linear hyperplane acts on the coordinates of the test map by `signCrd`. -/
theorem testCoord_stdMap_neg (p : BallSphere n) :
    testCoord j (stdMap n j ((p.1, -p.2) : BallSphere n)) =
      signCrd j (testCoord j (stdMap n j p)) := by
  refine Prod.ext (funext fun l => funext fun k => ?_) (funext fun i => funext fun k => k.elim0)
  rw [signCrd_fst, testCoord_fst, testCoord_fst]
  change walsh (fun β => stdVal j ((p.1, -p.2) : BallSphere n) l (swapLabel β)) (walshSet k) =
    crdSign k * walsh (fun β => stdVal j p l (swapLabel β)) (walshSet k)
  simp only [stdVal_neg]
  rw [walsh_swapLabel_translate (fun β => stdVal j p l β)]
  congr 1
  fin_cases k <;> simp [walshSet, crdSign]

/-- The action of `ε₂` in the model `ℝⁿ⁺¹ × ℝⁿ`. -/
def modelSign (hdim : 2 * (n + 1) = 3 * j + 1) : BallSphereModel n →L[ℝ] BallSphereModel n :=
  (crdModel hdim : Crd j 0 →L[ℝ] BallSphereModel n) ∘L signCrd j ∘L
    ((crdModel hdim).symm : BallSphereModel n →L[ℝ] Crd j 0)

theorem modelSign_crdModel (hdim : 2 * (n + 1) = 3 * j + 1) (x : Crd j 0) :
    modelSign hdim (crdModel hdim x) = crdModel hdim (signCrd j x) := by
  simp [modelSign]

theorem det_modelSign (hdim : 2 * (n + 1) = 3 * j + 1) : (modelSign hdim).det = 1 := by
  rw [← det_signCrd (j := j), ContinuousLinearMap.det, ContinuousLinearMap.det,
    ← LinearMap.det_conj (signCrd j : Crd j 0 →ₗ[ℝ] Crd j 0) (crdModel hdim).toLinearEquiv]
  rfl

/-- The reflection `(w₁, w₂) ↦ (w₁, −w₂)` of the model. -/
def negModel (n : ℕ) : BallSphereModel n ≃L[ℝ] BallSphereModel n :=
  (ContinuousLinearEquiv.refl ℝ _).prodCongr (ContinuousLinearEquiv.neg ℝ)

theorem negModel_apply (w : BallSphereModel n) : negModel n w = (w.1, -w.2) := rfl

theorem det_negModel : ((negModel n : BallSphereModel n →L[ℝ] BallSphereModel n)).det =
    (-1) ^ n := by
  have h : ((negModel n : BallSphereModel n →L[ℝ] BallSphereModel n) :
      BallSphereModel n →ₗ[ℝ] BallSphereModel n) =
      LinearMap.prodMap LinearMap.id ((-1 : ℝ) • LinearMap.id) := by
    refine LinearMap.ext fun w => ?_
    simp [negModel_apply]
  rw [ContinuousLinearMap.det, h, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul,
    LinearMap.det_id, finrank_euclideanSpace_fin]
  ring

theorem dropE_neg (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin (n + 1))) :
    dropE i (-q) = -dropE i q := by
  ext k
  simp [dropE_apply]

/-- The hemisphere chart `(x, q) ↦ (x/√(1 + |x|²), q without q₀)` of `{σ q₀ > 0}`. -/
def hemiChart {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (z : hemi (0 : Fin (n + 1)) σ) :
    BallSphereModel n :=
  ((hemiHomeo 0 hσ z : modelBall n) : BallSphereModel n)

theorem hemiChart_apply {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (z : hemi (0 : Fin (n + 1)) σ) :
    hemiChart hσ z = ((Homeomorph.unitBall z.1.1 : EuclideanSpace ℝ (Fin (n + 1))),
      dropE 0 (z.1.2 : EuclideanSpace ℝ (Fin (n + 1)))) := rfl

/-- The continuous map `ℝⁿ⁺¹ × Sⁿ → W` of the interior. -/
def ballSphereιC (n : ℕ) : C(BallSphereInt n, BallSphere n) :=
  ⟨ballSphereι n, (isOpenEmbedding_ballSphereι n).continuous⟩

/-- **The test map over `q₀ > 0`** is the reference map in the hemisphere chart. -/
theorem testEquiv_stdMap_pos (hdim : 2 * (n + 1) = 3 * j + 1) [NeZero j]
    (z : hemi (0 : Fin (n + 1)) (1 : ℝ)) :
    testEquiv hdim (stdMap n j (ballSphereι n z)) = modelRef hdim (hemiChart (Or.inl rfl) z) := by
  rw [testEquiv_apply, modelRef_eq, testCoord_stdMap_of_pos]
  · rfl
  · have := z.2
    rw [mem_hemi, one_mul] at this
    exact this

/-- **The test map over `q₀ < 0`**: reversing the linear hyperplane carries it to the reference map
in the hemisphere chart over `q₀ > 0`, composed with `w ↦ −w` on `ℝⁿ` and with `modelSign`. -/
theorem testEquiv_stdMap_neg (hdim : 2 * (n + 1) = 3 * j + 1) [NeZero j]
    (z : hemi (0 : Fin (n + 1)) (-1 : ℝ)) :
    testEquiv hdim (stdMap n j (ballSphereι n z)) =
      modelSign hdim (modelRef hdim (negModel n (hemiChart (Or.inr rfl) z))) := by
  set p : BallSphere n := ballSphereι n (z.1.1, -z.1.2)
  have hp : ballSphereι n z = ((p.1, -p.2) : BallSphere n) :=
    Prod.ext rfl (by simp [p, ballSphereι])
  have hq : 0 < (p.2 : EuclideanSpace ℝ (Fin (n + 1))) 0 := by
    have := z.2
    rw [mem_hemi] at this
    change 0 < ((-z.1.2 : Examples.Sphere n) : EuclideanSpace ℝ (Fin (n + 1))) 0
    rw [coe_neg_sphere, PiLp.neg_apply]
    linarith
  rw [testEquiv_apply, hp, testCoord_stdMap_neg, testCoord_stdMap_of_pos p hq, ← modelSign_crdModel,
    modelRef_eq]
  congr 3

/-! ### The local degree in a chart -/

/-- **The local degree in a chart onto the unit ball.** If, in an open embedding `c` of a manifold
`U` onto the unit ball of `ℝⁿ⁺¹ × ℝⁿ`, a map `f` is `A ∘ modelRef` with `det A > 0`, then its
local degree at `0` is the Brouwer degree of the reference map in the graph chart. -/
theorem localDegree_chart_eq (hdim : 2 * (n + 1) = 3 * j + 1) (hj : 0 < j)
    {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace (BallSphereModel n) U] {N : ℕ}
    (O : HomologicalOrientation (BallSphereModel n) (BallSphereModel n) N)
    (hN : finrank ℝ (BallSphereModel n) = N)
    {c : U → BallSphereModel n} (hc : IsOpenEmbedding c) (hcm : ∀ z, c z ∈ modelBall n)
    (hcs : ∀ w ∈ modelBall n, ∃ z, c z = w)
    (A : BallSphereModel n →L[ℝ] BallSphereModel n) (hA : 0 < A.det)
    (f : C(U, BallSphereModel n)) (hf : ∀ z, f z = A (modelRef hdim (c z))) :
    (O.comap hc).localDegree O hN f 0 = brouwerDegree (stdRef hdim) (sliceDom₁ (n + 0)) 0 := by
  set Fs := stdRef hdim
  have hreg := stdRef_regular hdim hj
  have hZ := finite_zeros_stdRef hdim hj
  rw [brouwerDegree_eq_sum_sign_det isOpen_sliceDom₁ isBounded_sliceDom₁
    (continuous_stdRef hdim).continuousOn (stdRef_frontier hdim)
    (fun v hv h => (hreg v hv h).1) (fun v hv h => (hreg v hv h).2)]
  have hAinj : Function.Injective A :=
    (A.toContinuousLinearEquivOfDetNeZero hA.ne').injective
  have hzero : ∀ z, f z = 0 ↔ Fs (slModel n (c z)) = 0 := by
    intro z
    rw [hf, modelRef]
    constructor
    · intro h
      have h' := hAinj (h.trans A.map_zero.symm)
      exact (slModel n).symm.map_eq_zero_iff.1 h'
    · intro h
      change A ((slModel n).symm (Fs (slModel n (c z)))) = 0
      rw [h, map_zero, map_zero]
  have hdom : ∀ z, slModel n (c z) ∈ sliceDom₁ (n + 0) := by
    intro z
    obtain ⟨h1, h2⟩ := mem_modelBall.1 (hcm z)
    refine ⟨?_, ?_⟩
    · change sqv (WithLp.ofLp (c z).2) < 1
      rw [sqv_ofLp]
      nlinarith [norm_nonneg (c z).2]
    · change sqv (WithLp.ofLp (c z).1) < 1
      rw [sqv_ofLp]
      nlinarith [norm_nonneg (c z).1]
  have hginj : Function.Injective fun z => slModel n (c z) :=
    (slModel n).injective.comp hc.injective
  have hfin : (f ⁻¹' {0}).Finite :=
    (hZ.preimage hginj.injOn).subset fun z hz => ⟨hdom z, (hzero z).1 hz⟩
  rw [localDegree_eq_sum_localIndex (O.comap hc) O hN hN f hfin]
  refine Finset.sum_nbij (fun z => slModel n (c z)) ?_ hginj.injOn ?_ ?_
  · intro z hz
    rw [Set.Finite.mem_toFinset] at hz ⊢
    exact ⟨hdom z, (hzero z).1 hz⟩
  · intro v hv
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hv
    have hw : (slModel n).symm v ∈ modelBall n := by
      refine mem_modelBall.2 ⟨?_, ?_⟩
      · have h := hv.1.2
        change sqv (WithLp.ofLp ((slModel n).symm v).1) < 1 at h
        rw [sqv_ofLp] at h
        nlinarith [norm_nonneg ((slModel n).symm v).1]
      · have h := hv.1.1
        change sqv (WithLp.ofLp ((slModel n).symm v).2) < 1 at h
        rw [sqv_ofLp] at h
        nlinarith [norm_nonneg ((slModel n).symm v).2]
    obtain ⟨z, hz⟩ := hcs _ hw
    have hgz : slModel n (c z) = v := by rw [hz, ContinuousLinearEquiv.apply_symm_apply]
    refine ⟨z, ?_, hgz⟩
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact (hzero z).2 (by rw [hgz]; exact hv.2)
  · intro z hz
    rw [Set.Finite.mem_toFinset] at hz
    obtain ⟨hD, hdet⟩ := hreg _ (hdom z) ((hzero z).1 hz)
    set D := fderiv ℝ Fs (slModel n (c z))
    have hφ : HasFDerivAt (fun w => A (modelRef hdim w))
        (A ∘L (((slModel n).symm : Sl n →L[ℝ] BallSphereModel n) ∘L D ∘L
          (slModel n : BallSphereModel n →L[ℝ] Sl n))) (c z) :=
      A.hasFDerivAt.comp (c z) ((slModel n).symm.hasFDerivAt.comp (c z)
        (hD.comp (c z) (slModel n).hasFDerivAt))
    have hdet' : (A ∘L (((slModel n).symm : Sl n →L[ℝ] BallSphereModel n) ∘L D ∘L
        (slModel n : BallSphereModel n →L[ℝ] Sl n))).det = A.det * D.det := by
      have hlin : ((A ∘L (((slModel n).symm : Sl n →L[ℝ] BallSphereModel n) ∘L D ∘L
          (slModel n : BallSphereModel n →L[ℝ] Sl n))) :
            BallSphereModel n →ₗ[ℝ] BallSphereModel n) =
          (A : BallSphereModel n →ₗ[ℝ] BallSphereModel n) ∘ₗ
            (((slModel n).symm.toLinearEquiv : Sl n →ₗ[ℝ] BallSphereModel n) ∘ₗ
              (D : Sl n →ₗ[ℝ] Sl n) ∘ₗ
              ((slModel n).symm.toLinearEquiv.symm : BallSphereModel n →ₗ[ℝ] Sl n)) := rfl
      rw [ContinuousLinearMap.det, hlin, LinearMap.det_comp, LinearMap.det_conj]
    have key := O.localIndex_comap_eq_sign_det hN hc IsOpenEmbedding.id (f := f)
      (φ := fun w => A (modelRef hdim w)) (x := z)
      (Eventually.of_forall fun w => (hf w).symm) hφ
      (by rw [hdet']; exact mul_ne_zero hA.ne' hdet)
    rw [HomologicalOrientation.comap_id] at key
    rw [key, hdet', sign_mul, sign_pos hA, one_mul]

/-! ### The local degree on the interior -/

/-- The two hemisphere charts as open embeddings. -/
theorem isOpenEmbedding_hemiChart_pos :
    IsOpenEmbedding (hemiChart (n := n) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)) :=
  isOpenEmbedding_hemiChart 0 _

theorem isOpenEmbedding_negChart :
    IsOpenEmbedding fun z : hemi (0 : Fin (n + 1)) (-1 : ℝ) =>
      negModel n (hemiChart (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) z) :=
  (negModel n).toHomeomorph.isOpenEmbedding.comp (isOpenEmbedding_hemiChart 0 _)

theorem negModel_mem_modelBall {w : BallSphereModel n} (hw : w ∈ modelBall n) :
    negModel n w ∈ modelBall n := by
  rw [mem_modelBall] at hw ⊢
  rw [negModel_apply]
  simpa using hw

/-- The test map on the interior, in the model `ℝⁿ⁺¹ × ℝⁿ`. -/
def stdMapModel (hdim : 2 * (n + 1) = 3 * j + 1) [NeZero j] :
    C(BallSphereInt n, BallSphereModel n) :=
  ((testEquiv hdim).toHomeomorph : C(testSpace j 2, BallSphereModel n)).comp
    ((stdMap n j).comp (ballSphereιC n))

theorem stdMapModel_apply (hdim : 2 * (n + 1) = 3 * j + 1) [NeZero j] (z : BallSphereInt n) :
    stdMapModel hdim z = testEquiv hdim (stdMap n j (ballSphereι n z)) := rfl

section Interior

variable (hdim : 2 * (n + 1) = 3 * j + 1) [NeZero j] {N : ℕ}
  (O : HomologicalOrientation (BallSphereModel n) (BallSphereModel n) N)
  (hN : finrank ℝ (BallSphereModel n) = N)

include hdim in
theorem localDegree_hemi_pos :
    (O.comap (isOpenEmbedding_hemiChart_pos (n := n))).localDegree O hN
      ((stdMapModel hdim).comp ⟨Subtype.val, continuous_subtype_val⟩ :
        C(hemi (0 : Fin (n + 1)) (1 : ℝ), BallSphereModel n)) 0 =
      brouwerDegree (stdRef hdim) (sliceDom₁ (n + 0)) 0 := by
  refine localDegree_chart_eq hdim (Nat.pos_of_ne_zero (NeZero.ne j)) O hN
    isOpenEmbedding_hemiChart_pos (fun z => (hemiHomeo 0 _ z).2)
    (fun w hw => ⟨(hemiHomeo 0 (Or.inl rfl)).symm ⟨w, hw⟩, ?_⟩)
    (ContinuousLinearMap.id ℝ _)
    (by rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]; exact one_pos)
    _ fun z => ?_
  · change ((hemiHomeo 0 _ ((hemiHomeo 0 _).symm ⟨w, hw⟩) : modelBall n) : BallSphereModel n) = w
    rw [Homeomorph.apply_symm_apply]
  · exact testEquiv_stdMap_pos hdim z

include hdim in
theorem localDegree_hemi_neg :
    (O.comap (isOpenEmbedding_hemiChart 0 (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1))).localDegree
      O hN ((stdMapModel hdim).comp ⟨Subtype.val, continuous_subtype_val⟩ :
        C(hemi (0 : Fin (n + 1)) (-1 : ℝ), BallSphereModel n)) 0 =
      (-1) ^ n * brouwerDegree (stdRef hdim) (sliceDom₁ (n + 0)) 0 := by
  have hmain := localDegree_chart_eq hdim (Nat.pos_of_ne_zero (NeZero.ne j)) O hN
    isOpenEmbedding_negChart
    (fun z => negModel_mem_modelBall (hemiHomeo 0 _ z).2)
    (fun w hw => ⟨(hemiHomeo 0 (Or.inr rfl)).symm ⟨negModel n w, negModel_mem_modelBall hw⟩, by
      change negModel n ((hemiHomeo 0 _ ((hemiHomeo 0 _).symm
        ⟨negModel n w, negModel_mem_modelBall hw⟩) : modelBall n) : BallSphereModel n) = w
      rw [Homeomorph.apply_symm_apply]
      simp [negModel_apply]⟩)
    (modelSign hdim) (by rw [det_modelSign]; exact one_pos)
    ((stdMapModel hdim).comp ⟨Subtype.val, continuous_subtype_val⟩) fun z =>
      testEquiv_stdMap_neg hdim z
  have hcomp : O.comap (isOpenEmbedding_negChart (n := n)) =
      (O.comap (negModel n).toHomeomorph.isOpenEmbedding).comap
        (isOpenEmbedding_hemiChart 0 (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)) :=
    (HomologicalOrientation.comap_comap _ _ _).symm
  rcases Nat.even_or_odd n with he | ho
  · have hpos : 0 < ((negModel n : BallSphereModel n →L[ℝ] BallSphereModel n)).det := by
      rw [det_negModel, he.neg_one_pow]; exact one_pos
    rw [OrientationCalculus.comap_continuousLinearEquiv_of_det_pos O hN _ hpos] at hcomp
    rw [← hcomp, hmain, he.neg_one_pow, one_mul]
  · have hneg : ((negModel n : BallSphereModel n →L[ℝ] BallSphereModel n)).det < 0 := by
      rw [det_negModel, ho.neg_one_pow]; norm_num
    rw [OrientationCalculus.comap_continuousLinearEquiv_of_det_neg O hN _ hneg,
      HomologicalOrientation.comap_neg] at hcomp
    have h2 : O.comap (isOpenEmbedding_hemiChart 0
        (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)) =
      -O.comap (isOpenEmbedding_negChart (n := n)) := by
      rw [hcomp, neg_neg]
    rw [h2, localDegree_neg_left _ _ hN hN, hmain, ho.neg_one_pow, neg_one_mul]

/-- **The local degree of the test map on the interior** `ℝⁿ⁺¹ × Sⁿ` of `W` is
`ρ B − ρ (−1)ⁿ B`, with a sign `ρ = ±1` and `B` the Brouwer degree of the reference map in the
graph chart: the two hemispheres `q₀ > 0` and `q₀ < 0` contribute `ρ B` and `−ρ (−1)ⁿ B`. -/
theorem localDegree_stdMapModel (hn : 1 ≤ n)
    (o : HomologicalOrientation (BallSphereInt n) (BallSphereModel n) N) :
    ∃ ρ : ℤ, (ρ = 1 ∨ ρ = -1) ∧
      o.localDegree O hN (stdMapModel hdim) 0 =
        ρ * brouwerDegree (stdRef hdim) (sliceDom₁ (n + 0)) 0 -
          ρ * (-1) ^ n * brouwerDegree (stdRef hdim) (sliceDom₁ (n + 0)) 0 := by
  set f := stdMapModel hdim
  set B := brouwerDegree (stdRef hdim) (sliceDom₁ (n + 0)) 0
  have hj : 0 < j := Nat.pos_of_ne_zero (NeZero.ne j)
  -- The zeros of `f`.
  have hzero : ∀ z, f z = 0 → stdMap n j (ballSphereι n z) = 0 := fun z h =>
    (testEquiv hdim).map_eq_zero_iff.1 h
  have hK : IsCompact (f ⁻¹' {0}) := by
    set K := (stdMap n j) ⁻¹' {0}
    have hKc : IsCompact K := (isClosed_singleton.preimage (stdMap n j).continuous).isCompact
    have hsub : K ⊆ range (ballSphereι n) := by
      intro x hx
      by_contra hr
      exact stdMap_ne_zero hdim x (Or.inl ((mem_compl_range_ballSphereι n).1 hr)) hx
    have hpre : f ⁻¹' {0} = ballSphereι n ⁻¹' K := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, K]
      exact ⟨hzero z, fun h => by rw [stdMapModel_apply, h, map_zero]⟩
    rw [hpre]
    exact isCompact_preimage_of_isOpenEmbedding_subset_range (isOpenEmbedding_ballSphereι n)
      hKc hsub
  have hq0 : ∀ z ∈ f ⁻¹' {0}, (z.2 : EuclideanSpace ℝ (Fin (n + 1))) 0 ≠ 0 := fun z hz h0 =>
    stdMap_ne_zero hdim (ballSphereι n z) (Or.inr h0) (hzero z hz)
  have hcov : f ⁻¹' {0} ⊆ range (⟨Subtype.val, continuous_subtype_val⟩ :
      C(hemi (0 : Fin (n + 1)) (1 : ℝ), BallSphereInt n)) ∪
      range (⟨Subtype.val, continuous_subtype_val⟩ :
        C(hemi (0 : Fin (n + 1)) (-1 : ℝ), BallSphereInt n)) := by
    intro z hz
    rcases (hq0 z hz).lt_or_gt with h | h
    · right
      exact ⟨⟨z, by rw [mem_hemi]; linarith⟩, rfl⟩
    · left
      exact ⟨⟨z, by rw [mem_hemi]; linarith⟩, rfl⟩
  have hdisj : ∀ z ∈ f ⁻¹' {0}, z ∈ range (⟨Subtype.val, continuous_subtype_val⟩ :
      C(hemi (0 : Fin (n + 1)) (1 : ℝ), BallSphereInt n)) →
      z ∉ range (⟨Subtype.val, continuous_subtype_val⟩ :
        C(hemi (0 : Fin (n + 1)) (-1 : ℝ), BallSphereInt n)) := by
    rintro z - ⟨u, rfl⟩ ⟨v, hv⟩
    have h1 := u.2
    have h2 := v.2
    rw [mem_hemi] at h1 h2
    change v.1 = u.1 at hv
    rw [hv] at h2
    linarith
  rw [TopComb.HomologicalOrientation.localDegree_eq_add o O hN hN f
    (hemi (0 : Fin (n + 1)) (1 : ℝ)).isOpenEmbedding'
    (hemi (0 : Fin (n + 1)) (-1 : ℝ)).isOpenEmbedding' hK hcov hdisj]
  have hconn := connectedSpace_hemi (n := n) 0 (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  rcases eq_or_eq_neg hN (O.comap (isOpenEmbedding_hemiChart_pos (n := n)))
      (o.comap (hemi (0 : Fin (n + 1)) (1 : ℝ)).isOpenEmbedding') with h | h
  · have h' := comap_hemi_neg hn o hN h
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [h, h', localDegree_neg_left _ _ hN hN]
    erw [localDegree_hemi_pos hdim O hN, localDegree_hemi_neg hdim O hN]
    ring
  · have h' := comap_hemi_neg hn o hN (s := -O)
      (by rw [h, HomologicalOrientation.comap_neg]; rfl)
    rw [HomologicalOrientation.comap_neg, neg_neg] at h'
    refine ⟨-1, Or.inr rfl, ?_⟩
    rw [h, h', localDegree_neg_left _ _ hN hN]
    erw [localDegree_hemi_pos hdim O hN, localDegree_hemi_neg hdim O hN]
    ring

end Interior

/-! ### The degree of the restricted test map -/

theorem isUnit_of_eq_one_or {x : ℤ} (h : x = 1 ∨ x = -1) : IsUnit x := Int.isUnit_iff.2 h

/-- **The degree of the restricted test map** (arXiv:1502.02975, Lemma 5.6, in general form).
For `2(n + 1) = 3j + 1` with `n ≥ 2` and every pair of orientations of `(Sⁿ)²` and of
`S(U₂^{⊕j})`, the normalized restriction `φ̃` of the test map of the standard configuration to
pairs of linear hyperplanes has degree `κ (1 − (−1)ⁿ) [j, (j + 1)/2]_{q=−1}` for a sign
`κ = ±1`. -/
theorem degree_restrictedTestMap (hdim : 2 * (n + 1) = 3 * j + 1) (hn : 2 ≤ n) [NeZero j]
    {M N : ℕ} [Fact (finrank ℝ (testSpace j 2) = M + 1)]
    (oY : HomologicalOrientation (Fin 2 → Examples.Sphere n) (Fin 2 → EuclideanSpace ℝ (Fin n)) N)
    (hY : finrank ℝ (Fin 2 → EuclideanSpace ℝ (Fin n)) = N)
    (o' : HomologicalOrientation (testSphere j 2) (EuclideanSpace ℝ (Fin M)) N) :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧
      oY.degree o' hY (restrictedTestMap hdim) =
        κ * (1 - (-1) ^ n) * signedCount j ((j + 1) / 2) := by
  have hM : M + 1 = 3 * j := by
    have h1 := (Fact.out : finrank ℝ (testSpace j 2) = M + 1)
    have h2 := (fact_finrank_testSpace j 2).out
    have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.2 (NeZero.ne j)
    rw [h1] at h2
    norm_num at h2
    omega
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have hY' : N = m + 1 := by
    rw [← hY, finrank_spherePowModel]
    omega
  subst hY'
  have hE : finrank ℝ (BallSphereModel n) = m + 1 + 1 := by
    rw [finrank_ballSphereModel]; omega
  have hV : finrank ℝ (testSpace j 2) = m + 1 + 1 := Fact.out
  have : SimplyConnectedSpace (Examples.Sphere n) := simplyConnectedSpace_examplesSphere hn
  have : SimplyConnectedSpace (BallSphereInt n) := inferInstance
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := BallSphereInt n) hE
  obtain ⟨oV⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := testSpace j 2) hV
  obtain ⟨O⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := BallSphereModel n) hE
  have hΦ : ∀ x : BallSphere n, ‖(x.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 →
      stdMap n j x ≠ 0 := fun x hx => stdMap_ne_zero hdim x (Or.inl hx)
  obtain ⟨ε, hε, H⟩ := degree_ballSphere_eq o hE oY hY oV o'
  have hb : restrictedTestMap hdim = bdryMap (stdMap n j) hΦ := by
    ext y : 1
    refine Subtype.ext ?_
    rw [coe_restrictedTestMap_apply, coe_bdryMap_apply, stdMap_bdryIncl]
  set T := (testEquiv hdim).toHomeomorph
  have hT0 : T 0 = 0 := map_zero (testEquiv hdim)
  have hcomp := OrientationCalculus.localDegree_comp_homeomorph o oV O hE hV hE
    ((stdMap n j).comp (ballSphereιC n)) T 0
  have hu := OrientationCalculus.localDegree_homeomorph_eq_one_or oV O hV hE T 0
  rw [hT0] at hcomp hu
  obtain ⟨ρ, hρ, hloc⟩ := localDegree_stdMapModel hdim O hE (by omega) o
  obtain ⟨κ, hκ, hB⟩ := brouwerDegree_stdRef hdim (Nat.pos_of_ne_zero (NeZero.ne j))
  set u := oV.localDegree O hV (T : C(testSpace j 2, BallSphereModel n)) 0
  have huu : u * u = 1 := by rcases hu with h | h <;> rw [h] <;> norm_num
  have hG : o.localDegree oV hE ((stdMap n j).comp (ballSphereιC n)) 0 =
      o.localDegree O hE (stdMapModel hdim) 0 * u := by
    rw [stdMapModel, hcomp, mul_assoc, huu, mul_one]
  refine ⟨ε * u * ρ * κ, ?_, ?_⟩
  · exact Int.isUnit_iff.1 ((((isUnit_of_eq_one_or hε).mul (Int.isUnit_iff.2 hu)).mul
      (isUnit_of_eq_one_or hρ)).mul (isUnit_of_eq_one_or hκ))
  · rw [hb, H, show ((stdMap n j).comp ⟨ballSphereι n,
        (isOpenEmbedding_ballSphereι n).continuous⟩) = (stdMap n j).comp (ballSphereιC n) from rfl,
      hG, hloc, hB]
    ring

/-- The moment-curve reference map has degree `4` modulo `8` for `j = 2^t + 1` with `t ≥ 2`
and any orientations. -/
theorem degree_restrictedTestMap_two_pow_add_one {t n : ℕ} (ht : 2 ≤ t)
    (hdim : 2 * (n + 1) = 3 * (2 ^ t + 1) + 1)
    {M : ℕ} [Fact (finrank ℝ (testSpace (2 ^ t + 1) 2) = M + 1)]
    (o : HomologicalOrientation (Fin 2 → Examples.Sphere n) (Fin 2 → EuclideanSpace ℝ (Fin n))
      (2 * n))
    (o' : HomologicalOrientation (testSphere (2 ^ t + 1) 2)
      (EuclideanSpace ℝ (Fin M)) (2 * n)) :
    o.degree o' (finrank_spherePowModel 2 n) (restrictedTestMap hdim) ≡ 4 [ZMOD 8] := by
  obtain ⟨a, ha⟩ : ∃ a, 2 ^ t = 4 * a ∧ 2 ^ (t - 1) = 2 * a := by
    refine ⟨2 ^ (t - 2), ?_, ?_⟩
    · rw [show t = t - 2 + 2 by omega, pow_add]
      norm_num [mul_comm]
    · rw [show t - 1 = t - 2 + 1 by omega, pow_succ, mul_comm]
  have ha1 : 1 ≤ a := by
    have := Nat.one_le_two_pow (n := t)
    omega
  obtain ⟨κ, hκ, h⟩ :=
    degree_restrictedTestMap hdim (by omega) o (finrank_spherePowModel 2 n) o'
  have hn : Odd n := ⟨3 * a, by omega⟩
  have hsc : signedCount (2 ^ t + 1) ((2 ^ t + 1 + 1) / 2) ≡ 2 [ZMOD 4] := by
    rw [show (2 ^ t + 1 + 1) / 2 = 2 ^ (t - 1) + 1 by omega]
    exact signedCount_two_pow_add_one ht
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 hsc.symm
  rw [h, hn.neg_one_pow, show signedCount (2 ^ t + 1) ((2 ^ t + 1 + 1) / 2) = 2 + 4 * m by omega]
  refine Int.modEq_iff_dvd.2 ?_
  rcases hκ with rfl | rfl
  · exact ⟨-m, by ring⟩
  · exact ⟨1 + m, by ring⟩
end TopComb.MassPartition
