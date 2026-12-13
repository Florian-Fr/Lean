module

public import TopComb.MassPartition.MomentCurve.SliceReference
public import TopComb.MassPartition.Scheme
public import TopComb.Index.BallSphereCharts

@[expose] public section

/-!
# The standard configuration of masses along the moment curve

The standard configuration of `j` masses in `ℝ^d` (arXiv:1502.02975, Section 5.2): the mass `μ_l`
is the uniform measure in the curve parameter `t ∈ [2l + 2, 2l + 3]` (`l = 0, …, j − 1`), carried
to the moment curve `γ(t) = (t, t², …, t^d)` (`stdMass`). These are masses (`isMass_stdMass`).

The oriented hyperplane `p = (u, a)` of `TestMap.lean`, with value `⟪u, y⟫ − a`, is read as the
vector `libVec p = (−a, u)` of coefficients of the polynomial `t ↦ ⟪u, γ(t)⟫ − a`
(`eval_refPoly_libVec`). In these coordinates, the test map of the standard configuration is the
reference map `refF` of `Measures.lean` for the intervals `[2l + 2, 2l + 3]`, with the two
hyperplanes and the two signs exchanged (`testMap_stdMass`).

On `W = Bᵈ × S^{d−1}`, `d = n + 1`, the point `(b, q)` stands for the affine hyperplane
`affSphere b = (b, −√(1 − |b|²))`, which has the origin on its positive side, and the linear
hyperplane `equator q = (q, 0)`; `stdVal` is the test map there. On the slice chart of
`SliceChart.lean` it is the reference map (`stdPair_eq_slicePt`), and it has no zeros with
`|b| = 1` or `q₀ = 0` (`stdVal_ne_zero`).
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open TopComb.Dihedral TopComb.Products TopComb.SphereDegree TopComb.BallSphereDegree

namespace TopComb.MassPartition

/-! ### The intervals and the masses -/

/-- The left endpoints `2l + 2` of the intervals of the standard configuration. -/
def stdLo (j : ℕ) (l : Fin j) : ℝ := 2 * l + 2

/-- The right endpoints `2l + 3` of the intervals of the standard configuration. -/
def stdHi (j : ℕ) (l : Fin j) : ℝ := 2 * l + 3

theorem stdHi_sub_stdLo (j : ℕ) (l : Fin j) : stdHi j l - stdLo j l = 1 := by
  simp only [stdHi, stdLo]; ring

theorem stdLo_nonneg (j : ℕ) (l : Fin j) : 0 ≤ stdLo j l := by
  simp only [stdLo]; positivity

theorem intervals_std (j : ℕ) : Intervals (stdLo j) (stdHi j) := by
  refine ⟨fun l => by simp only [stdLo, stdHi]; linarith, fun l l' h => ?_⟩
  have : (l : ℝ) + 1 ≤ l' := by exact_mod_cast Nat.succ_le_of_lt h
  simp only [stdLo, stdHi]
  linarith

/-- **The standard configuration** of `j` masses in `ℝ^d`: `μ_l` is the uniform measure in the
curve parameter on `[2l + 2, 2l + 3]`, carried to the moment curve. -/
def stdMass (d j : ℕ) (l : Fin j) : Measure (E d) :=
  (volume.restrict (Icc (stdLo j l) (stdHi j l))).map (momentCurve d)

variable {d j : ℕ}

theorem stdMass_apply (l : Fin j) {A : Set (E d)} (hA : MeasurableSet A) :
    stdMass d j l A = volume (momentCurve d ⁻¹' A ∩ Icc (stdLo j l) (stdHi j l)) := by
  rw [stdMass, Measure.map_apply (continuous_momentCurve d).measurable hA,
    Measure.restrict_apply (hA.preimage (continuous_momentCurve d).measurable)]

instance (l : Fin j) : IsFiniteMeasure (stdMass d j l) := by
  rw [stdMass]
  infer_instance

theorem stdMass_real_univ (l : Fin j) : (stdMass d j l).real univ = 1 := by
  rw [measureReal_def, stdMass_apply l MeasurableSet.univ, preimage_univ, univ_inter,
    Real.volume_Icc, stdHi_sub_stdLo, ENNReal.ofReal_one, ENNReal.toReal_one]

/-- The masses of the standard configuration are masses: finite, and zero on every hyperplane
(a nonzero polynomial has finitely many roots). -/
theorem isMass_stdMass (l : Fin j) : IsMass (stdMass d j l) := by
  refine ⟨inferInstance, fun u hu a => ?_⟩
  have hA : MeasurableSet {y : E d | inner ℝ u y = a} :=
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
  rw [stdMass_apply l hA]
  refine measure_mono_null inter_subset_left ?_
  have hsub : momentCurve d ⁻¹' {y | inner ℝ u y = a} ⊆
      ((curvePoly u a).roots.toFinset : Set ℝ) := by
    intro t ht
    have h0 : (curvePoly u a).eval t = 0 := by
      rw [eval_curvePoly]
      exact sub_eq_zero.2 ht
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots (curvePoly_ne_zero (Or.inl hu))).2 h0
  exact measure_mono_null hsub (Finset.measure_zero _ _)

/-! ### Hyperplanes as coefficient vectors -/

/-- The oriented hyperplane `p = (u, a)` as the coefficient vector `(−a, u)` of the polynomial
`t ↦ ⟪u, γ(t)⟫ − a`. -/
def libVec (d : ℕ) (p : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 0 + 1)) :=
  WithLp.toLp 2 fun k => if (k : ℕ) = 0 then -p (Fin.last d) else p ⟨k - 1, by omega⟩

theorem libVec_apply (p : EuclideanSpace ℝ (Fin (d + 1))) (k : Fin (d + 0 + 1)) :
    libVec d p k = if (k : ℕ) = 0 then -p (Fin.last d) else p ⟨k - 1, by omega⟩ := rfl

theorem libVec_zero (p : EuclideanSpace ℝ (Fin (d + 1))) : libVec d p 0 = -p (Fin.last d) := by
  simp [libVec]

theorem libVec_succ (p : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    libVec d p i.succ = p i.castSucc := by
  rw [libVec_apply]
  simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte]
  exact congrArg _ (Fin.ext (by simp))

theorem libVec_mk (p : EuclideanSpace ℝ (Fin (d + 1))) (k : ℕ) (hk : k + 1 < d + 0 + 1) :
    libVec d p ⟨k + 1, hk⟩ = p ⟨k, by omega⟩ := by
  simp [libVec]

theorem norm_libVec (p : EuclideanSpace ℝ (Fin (d + 1))) : ‖libVec d p‖ = ‖p‖ := by
  have h : ‖libVec d p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_succ (n := d + 0), Fin.sum_univ_castSucc]
    change libVec d p 0 ^ 2 + ∑ i : Fin d, libVec d p i.succ ^ 2 = _
    simp only [libVec_zero, libVec_succ, neg_sq]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem continuous_libVec : Continuous (libVec d) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  by_cases hk : (k : ℕ) = 0
  · simp only [hk, ↓reduceIte]
    exact (PiLp.continuous_apply 2 _ _).neg
  · simp only [hk, ↓reduceIte]
    exact PiLp.continuous_apply 2 _ _

/-- The coefficient vector of an oriented hyperplane is evaluated along the moment curve to the
value of the hyperplane there. -/
theorem eval_refPoly_libVec (p : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    (refPoly d 0 (libVec d p)).eval t = hypValue p (momentCurve d t) := by
  rw [eval_refPoly, hypValue_eq, Fin.sum_univ_succ]
  have h0 : libVec d p (uIdx d 0 0) = -p (Fin.last d) := libVec_zero p
  have hs : ∀ i : Fin d, libVec d p (uIdx d 0 i.succ) = p (Fin.castSucc i) := fun i => by
    rw [show uIdx d 0 i.succ = ⟨(i : ℕ) + 1, by omega⟩ from Fin.ext (by simp), libVec_mk]
    rfl
  simp only [h0, hs, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  simp only [momentCurve, MomentCurve.point, PiLp.toLp_apply]
  ring

/-- The sphere point `libVec p` of an oriented hyperplane `p`. -/
def libPt (d : ℕ) (p : Examples.Sphere d) : Examples.Sphere (d + 0) :=
  ⟨libVec d p, mem_sphere_zero_iff_norm.2 (by
    rw [norm_libVec]; exact mem_sphere_zero_iff_norm.1 p.2)⟩

theorem continuous_libPt : Continuous (libPt d) :=
  (continuous_libVec.comp continuous_subtype_val).subtype_mk _

/-- The pair of coefficient vectors of two hyperplanes, in the opposite order. -/
def libPair (d : ℕ) (y : Fin 2 → Examples.Sphere d) : Pt (d + 0) :=
  fun i => libPt d (y (Equiv.swap 0 1 i))

theorem continuous_libPair : Continuous (libPair d) :=
  continuous_pi fun _ => continuous_libPt.comp (continuous_apply _)

/-- Exchanging the two signs of an orthant label. -/
def swapLabel (β : Fin 2 → ZMod 2) : Fin 2 → ZMod 2 := β ∘ Equiv.swap 0 1

theorem swapLabel_swapLabel (β : Fin 2 → ZMod 2) : swapLabel (swapLabel β) = β := by
  funext i
  simp [swapLabel]

/-- `swapLabel` as a permutation of the orthant labels. -/
def swapLabelPerm : Equiv.Perm (Fin 2 → ZMod 2) :=
  Function.Involutive.toPerm swapLabel swapLabel_swapLabel

/-! ### The test map is the reference map -/

/-- **The test map of the standard configuration is the reference map**: the measure of an
orthant of two hyperplanes is the length of the set of parameters on the interval where the two
polynomials have the prescribed signs. -/
theorem testMap_stdMass (y : Fin 2 → Examples.Sphere d) (l : Fin j) (β : Fin 2 → ZMod 2) :
    testMap (stdMass d j) y l β =
      refF d 0 (stdLo j) (stdHi j) (libPair d y) l (swapLabel β) := by
  have hu : ∀ i, uNorm d 0 (libPair d y i : EuclideanSpace ℝ (Fin (d + 0 + 1))) = 1 := fun i =>
    uNorm_eq_one (mem_sphere_zero_iff_norm.1 (libPair d y i).2) fun k => k.elim0
  have hpre : momentCurve d ⁻¹' orthant (fun i => (y i : EuclideanSpace ℝ (Fin (d + 1)))) β =
      {t | 0 < walshSign (swapLabel β 0) *
          (refPoly d 0 (libPair d y 0 : EuclideanSpace ℝ (Fin (d + 0 + 1)))).eval t ∧
        0 < walshSign (swapLabel β 1) *
          (refPoly d 0 (libPair d y 1 : EuclideanSpace ℝ (Fin (d + 0 + 1)))).eval t} := by
    ext t
    simp only [mem_preimage, orthant, mem_ofPred_eq, Fin.forall_fin_two, libPair, libPt,
      eval_refPoly_libVec, swapLabel, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    exact and_comm
  have hmeas : (stdMass d j l).real (orthant (fun i => (y i : EuclideanSpace ℝ (Fin (d + 1)))) β) =
      volume.real (refRegion (stdLo j) (stdHi j)
        (refPoly d 0 (libPair d y 0 : EuclideanSpace ℝ (Fin (d + 0 + 1))))
        (refPoly d 0 (libPair d y 1 : EuclideanSpace ℝ (Fin (d + 0 + 1)))) l (swapLabel β)) := by
    rw [measureReal_def, measureReal_def, stdMass_apply l (measurableSet_orthant _ β), hpre]
    congr 1
    have h := (Ioo_ae_eq_Icc (a := stdLo j l) (b := stdHi j l) (μ := volume)).symm
    rw [measure_congr (EventuallyEqSet.rfl.inter h)]
    congr 1
    ext t
    simp only [refRegion, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [testMap, refF, hu, hu, hmeas, stdMass_real_univ, stdHi_sub_stdLo]
  norm_num

theorem sum_testMap_stdMass (y : Fin 2 → Examples.Sphere d) (l : Fin j) :
    ∑ β, testMap (stdMass d j) y l β = 0 := by
  simp only [testMap_stdMass]
  rw [show (∑ β, refF d 0 (stdLo j) (stdHi j) (libPair d y) l (swapLabel β)) =
      ∑ β, refF d 0 (stdLo j) (stdHi j) (libPair d y) l (swapLabelPerm β) from rfl,
    Equiv.sum_comp swapLabelPerm (fun β => refF d 0 (stdLo j) (stdHi j) (libPair d y) l β)]
  exact sum_refF _ _ (intervals_std j).lt _ l

theorem continuous_testMap_stdMass (l : Fin j) (β : Fin 2 → ZMod 2) :
    Continuous fun y : Fin 2 → Examples.Sphere d => testMap (stdMass d j) y l β := by
  simp only [testMap_stdMass]
  exact (continuous_refF (c := d) (e := 0) _ _ l _).comp continuous_libPair

/-- The test map of the standard configuration vanishes exactly at the zeros of the reference
map. -/
theorem testMap_stdMass_eq_zero_iff (y : Fin 2 → Examples.Sphere d) :
    testMap (stdMass d j) y = 0 ↔
      libPair d y ∈ zeroSet (refF d 0 (stdLo j) (stdHi j)) (refG d 0) := by
  constructor
  · intro h
    refine ⟨funext fun l => funext fun β => ?_, funext fun i => funext fun k => k.elim0⟩
    have := congrFun (congrFun h l) (swapLabel β)
    rwa [testMap_stdMass, swapLabel_swapLabel] at this
  · intro h
    funext l β
    rw [testMap_stdMass, h.1]
    rfl

/-! ### The test map on `W = Bᵈ × S^{d−1}` -/

variable {n : ℕ}

/-- The vector `(b, −√(1 − |b|²))` of `ℝⁿ⁺²`. -/
def affVec (b : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.snoc (fun i => b i) (-√(1 - ‖b‖ ^ 2)))

theorem affVec_castSucc (b : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    affVec b i.castSucc = b i := by
  simp [affVec]

theorem affVec_last (b : EuclideanSpace ℝ (Fin (n + 1))) :
    affVec b (Fin.last (n + 1)) = -√(1 - ‖b‖ ^ 2) := by
  simp [affVec]

theorem norm_affVec {b : EuclideanSpace ℝ (Fin (n + 1))} (hb : ‖b‖ ≤ 1) : ‖affVec b‖ = 1 := by
  have h1 : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have h : ‖affVec b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [affVec_castSucc, affVec_last, neg_sq, Real.sq_sqrt h1]
    rw [← EuclideanSpace.real_norm_sq_eq]
    ring
  nlinarith [norm_nonneg (affVec b)]

theorem continuous_affVec : Continuous (affVec (n := n)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [Fin.snoc_last]
    exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).neg
  · simp only [Fin.snoc_castSucc]
    exact PiLp.continuous_apply 2 _ _

/-- **The affine hyperplane** `(b, −√(1 − |b|²))` of a point `b` of the closed unit ball: it has
the origin on its positive side, and it is the linear hyperplane `(b, 0)` for `|b| = 1`. -/
def affSphere (b : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : Examples.Sphere (n + 1) :=
  ⟨affVec (b : EuclideanSpace ℝ (Fin (n + 1))),
    mem_sphere_zero_iff_norm.2 (norm_affVec (mem_closedBall_zero_iff.1 b.2))⟩

theorem continuous_affSphere : Continuous (affSphere (n := n)) :=
  (continuous_affVec.comp continuous_subtype_val).subtype_mk _

/-- On the boundary sphere, the affine hyperplane is the linear one. -/
theorem affSphere_of_norm_eq_one {b : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hb : ‖(b : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1) :
    affSphere b = equator n ⟨b, mem_sphere_zero_iff_norm.2 hb⟩ := by
  refine Subtype.ext ?_
  change affVec _ = equatorVec _
  ext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [affVec_last]
    simp [equatorVec, hb]
  · rw [affVec_castSucc, equatorVec_apply_castSucc]

/-- The pair of hyperplanes `(affSphere b, equator q)` of a point `(b, q)` of `W`. -/
def stdPair (p : BallSphere n) : Fin 2 → Examples.Sphere (n + 1) :=
  ![affSphere p.1, equator n p.2]

theorem continuous_stdPair : Continuous (stdPair (n := n)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_affSphere.comp continuous_fst
  · exact (equator n).continuous.comp continuous_snd

/-- **The test map on `W`** of the standard configuration of `j` masses in `ℝⁿ⁺¹`. -/
def stdVal (j : ℕ) (p : BallSphere n) : Fin j → (Fin 2 → ZMod 2) → ℝ :=
  testMap (stdMass (n + 1) j) (stdPair p)

theorem continuous_stdVal (l : Fin j) (β : Fin 2 → ZMod 2) :
    Continuous fun p : BallSphere n => stdVal j p l β :=
  (continuous_testMap_stdMass l β).comp continuous_stdPair

theorem libPair_stdPair_zero (p : BallSphere n) (k : Fin (n + 1 + 0 + 1)) :
    (libPair (n + 1) (stdPair p) 0 : EuclideanSpace ℝ (Fin (n + 1 + 0 + 1))) k =
      libVec (n + 1) (equatorVec (p.2 : EuclideanSpace ℝ (Fin (n + 1)))) k := rfl

theorem libPair_stdPair_one (p : BallSphere n) (k : Fin (n + 1 + 0 + 1)) :
    (libPair (n + 1) (stdPair p) 1 : EuclideanSpace ℝ (Fin (n + 1 + 0 + 1))) k =
      libVec (n + 1) (affVec (p.1 : EuclideanSpace ℝ (Fin (n + 1)))) k := rfl

/-- **No zeros on the walls.** The test map on `W` has no zeros with `|b| = 1` or `q₀ = 0`. -/
theorem stdVal_ne_zero (hdim : 2 * (n + 1) = 3 * j + 1) (p : BallSphere n)
    (h : ‖(p.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 ∨
      (p.2 : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0) : stdVal j p ≠ 0 := by
  intro h0
  have hz := (testMap_stdMass_eq_zero_iff (stdPair p)).1 h0
  refine ref_not_mem_zeroSet_wall₁ (c := n) (e := 0) (intervals_std j) (stdLo_nonneg j) hdim
    (libPair (n + 1) (stdPair p)) ?_ ?_ hz
  · rw [libPair_stdPair_zero, libVec_zero]
    simp [equatorVec]
  · rcases h with h | h
    · right
      rw [libPair_stdPair_one, libVec_zero, affVec_last, h]
      simp
    · left
      rw [libPair_stdPair_zero, show (1 : Fin (n + 1 + 0 + 1)) = (0 : Fin (n + 1)).succ from
        Fin.ext (by simp), libVec_succ, equatorVec_apply_castSucc]
      exact h

/-! ### The slice chart -/

theorem sqv_ofLp {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) : sqv (WithLp.ofLp w) = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- **The test map in the slice chart.** For `q₀ > 0`, the coefficient vectors of the two
hyperplanes of `(b, q)` are the point of the graph chart `slicePt` at `(q without q₀, b)`. -/
theorem libPair_stdPair_eq_slicePt (p : BallSphere n)
    (hq : 0 < (p.2 : EuclideanSpace ℝ (Fin (n + 1))) 0) :
    libPair (n + 1) (stdPair p) =
      slicePt n 0 (WithLp.ofLp (dropE 0 (p.2 : EuclideanSpace ℝ (Fin (n + 1)))),
        WithLp.ofLp (p.1 : EuclideanSpace ℝ (Fin (n + 1)))) := by
  have hqn : ‖(p.2 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2.2
  have hbn : ‖(p.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2
  have h1 : sqv (WithLp.ofLp (dropE 0 (p.2 : EuclideanSpace ℝ (Fin (n + 1))))) ≤ 1 := by
    rw [sqv_ofLp, norm_sq_dropE, hqn]
    nlinarith [sq_nonneg ((p.2 : EuclideanSpace ℝ (Fin (n + 1))) 0)]
  have h2 : sqv (WithLp.ofLp (p.1 : EuclideanSpace ℝ (Fin (n + 1)))) ≤ 1 := by
    rw [sqv_ofLp]; nlinarith [norm_nonneg (p.1 : EuclideanSpace ℝ (Fin (n + 1)))]
  obtain ⟨c0, c1, c2, c3, c4⟩ := slicePt_coords (c := n) (e := 0)
    (v := (WithLp.ofLp (dropE 0 (p.2 : EuclideanSpace ℝ (Fin (n + 1)))),
      WithLp.ofLp (p.1 : EuclideanSpace ℝ (Fin (n + 1))))) h1 h2
  have hidx : ∀ k : Fin (n + 1 + 0 + 1), k = 0 ∨ k = 1 ∨
      ∃ i : Fin (n + 0), k = ⟨(i : ℕ) + 2, by omega⟩ := by
    intro k
    rcases k with ⟨_ | _ | k, hk⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Fin.ext (by simp)))
    · exact Or.inr (Or.inr ⟨⟨k, by omega⟩, rfl⟩)
  have hidx' : ∀ k : Fin (n + 1 + 0 + 1), k = 0 ∨
      ∃ i : Fin (n + 0 + 1), k = ⟨(i : ℕ) + 1, by omega⟩ := by
    intro k
    rcases k with ⟨_ | k, hk⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨k, by omega⟩, rfl⟩
  funext i
  refine Subtype.ext ?_
  ext k
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · -- the linear hyperplane `(q, 0)`
    change libVec (n + 1) (equatorVec (p.2 : EuclideanSpace ℝ (Fin (n + 1)))) k = _
    rcases hidx k with rfl | rfl | ⟨i, rfl⟩
    · rw [c0, libVec_zero]; simp [equatorVec]
    · rw [c1, show (1 : Fin (n + 1 + 0 + 1)) = (0 : Fin (n + 1)).succ from Fin.ext (by simp),
        libVec_succ, equatorVec_apply_castSucc, sqv_ofLp, norm_sq_dropE, hqn, one_pow,
        sub_sub_cancel, Real.sqrt_sq hq.le]
    · rw [c3 i, show (⟨(i : ℕ) + 2, by omega⟩ : Fin (n + 1 + 0 + 1)) =
          (Fin.succ (Fin.succ i : Fin (n + 1)) : Fin (n + 1 + 0 + 1)) from Fin.ext (by simp),
        libVec_succ,
        equatorVec_apply_castSucc]
      rfl
  · -- the affine hyperplane `(b, −√(1 − |b|²))`
    change libVec (n + 1) (affVec (p.1 : EuclideanSpace ℝ (Fin (n + 1)))) k = _
    rcases hidx' k with rfl | ⟨i, rfl⟩
    · rw [c2, sqv_ofLp, libVec_zero, affVec_last, neg_neg]
    · rw [c4 i, show (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1 + 0 + 1)) =
          (i : Fin (n + 1)).succ from Fin.ext (by simp), libVec_succ, affVec_castSucc]

/-- The test map on `W` with the linear hyperplane reversed: the orthant labels are translated by
`e₁`. -/
theorem stdVal_neg (p : BallSphere n) (l : Fin j) (β : Fin 2 → ZMod 2) :
    stdVal j ((p.1, -p.2) : BallSphere n) l β = stdVal j p l (β + Pi.single 1 1) := by
  have h : (fun i => (stdPair ((p.1, -p.2) : BallSphere n) i : EuclideanSpace ℝ (Fin (n + 2)))) =
      Function.update (fun i => (stdPair p i : EuclideanSpace ℝ (Fin (n + 2)))) 1
        (-(stdPair p 1 : EuclideanSpace ℝ (Fin (n + 2)))) := by
    funext i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [Function.update_of_ne (by decide)]
      rfl
    rw [Function.update_self]
    change equatorVec _ = -equatorVec _
    ext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp [equatorVec]
    · rw [PiLp.neg_apply, equatorVec_apply_castSucc, equatorVec_apply_castSucc]
      rfl
  simp only [stdVal, testMap]
  rw [h, orthant_update_neg]

end TopComb.MassPartition
