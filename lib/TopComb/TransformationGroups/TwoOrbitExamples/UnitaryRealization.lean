module

public import TopComb.TransformationGroups.UnitaryOverDiskChernTorus
public import TopComb.TransformationGroups.TwoOrbitExamples.PullbackSpaces
public import TopComb.Homotopy.DiskHomeomorphismCircle

/-!
# Every integer is the class of a `U(n)`-space over `D³`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.5.2
(pp. 251–252): the `U(n)`-spaces over `D³` with orbit type `U(n)/U(n - 1)` over `S²` and
`U(n)/U(n - 2)` over the interior correspond to the elements of `[S², BU(1)] = ℤ`, so every integer
is the class `c₁(σ)` of such a space. Here this is seen from the pull-back of the linear action on
`S^{4n-1}` along the map `(r ζ, t) ↦ (r ζ^k, t)` of `D³`.

* `TopComb.diskThreePower k`: the map `(r ζ, t) ↦ (r ζ^k, t)` of `D³`.
* `TopComb.clutchingDegree_pullback_power`: the pull-back of a space of the class `c` along this
  map has the class `c k`.
* `TopComb.exists_spaceOver_clutchingDegree_eq`: every integer occurs.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix TauCeti

namespace TopComb

/-! ### The maps `r ζ ↦ r ζ^k` -/

/-- The map `r ζ ↦ r ζ^k` of `ℂ`, `r ≥ 0`, `|ζ| = 1`. -/
def circlePower (k : ℤ) (z : ℂ) : ℂ :=
  ‖z‖ * (z / ‖z‖) ^ k

theorem circlePower_zero (k : ℤ) : circlePower k 0 = 0 := by
  simp [circlePower]

theorem norm_circlePower (k : ℤ) (z : ℂ) : ‖circlePower k z‖ = ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [circlePower_zero]
  · have h : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    rw [circlePower, norm_mul, norm_zpow, norm_div, Complex.norm_real, norm_norm, div_self h,
      _root_.one_zpow, mul_one]

theorem continuous_circlePower (k : ℤ) : Continuous (circlePower k) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt, circlePower_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_circlePower]
    exact continuous_norm.tendsto' 0 0 norm_zero
  · have h : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have hn : ContinuousAt (fun z : ℂ => (‖z‖ : ℂ)) z :=
      (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    exact hn.mul ((continuousAt_id.div hn h).zpow₀ k (Or.inl (div_ne_zero hz h)))

theorem circlePower_coe (k : ℤ) (z : Circle) : circlePower k z = ((z ^ k : Circle) : ℂ) := by
  rw [circlePower, Circle.norm_coe, Complex.ofReal_one, one_mul, div_one, Circle.coe_zpow]

/-- **The map `(r ζ, t) ↦ (r ζ^k, t)` of `ℝ³ = ℂ × ℝ`.** -/
def spacePower (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(circlePower k ⟨x 0, x 1⟩).re, (circlePower k ⟨x 0, x 1⟩).im, x 2]

theorem norm_spacePower (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) : ‖spacePower k x‖ = ‖x‖ := by
  have h := congrArg (· ^ 2) (norm_circlePower k ⟨x 0, x 1⟩)
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, spacePower]
  congr 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination h

theorem continuous_spacePower (k : ℤ) : Continuous (spacePower k) := by
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (⟨x 0, x 1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1))
  have h2 := (continuous_circlePower k).comp h1
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.comp h2
  · exact Complex.continuous_im.comp h2
  · exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 2)

theorem spacePower_hemispherePoint (k : ℤ) (ε : ℝ) (z : ℂ) :
    spacePower k (hemispherePoint ε z) = hemispherePoint ε (circlePower k z) := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · simp [spacePower, hemispherePoint, diskHeight, norm_circlePower]

/-- **The map `(r ζ, t) ↦ (r ζ^k, t)` of `D³`.** -/
def diskThreePower (k : ℤ) : C(DiskThree, DiskThree) :=
  ⟨fun x => ⟨spacePower k x.1, by
    rw [mem_closedBall_zero_iff, norm_spacePower]
    exact mem_closedBall_zero_iff.1 x.2⟩,
    ((continuous_spacePower k).comp continuous_subtype_val).subtype_mk _⟩

/-- The map `r ζ ↦ r ζ^k` of `D²`. -/
def diskTwoPower (k : ℤ) : C(DiskTwo, DiskTwo) :=
  ⟨fun z => ⟨circlePower k z.1, by
    rw [mem_closedBall_zero_iff, norm_circlePower]
    exact mem_closedBall_zero_iff.1 z.2⟩,
    ((continuous_circlePower k).comp continuous_subtype_val).subtype_mk _⟩

theorem diskTwoPower_circleToDisk (k : ℤ) (z : Circle) :
    diskTwoPower k (circleToDisk z) = circleToDisk (z ^ k) :=
  Subtype.ext (circlePower_coe k z)

variable {m : ℕ}

theorem diskOrbitType_diskThreePower (k : ℤ) (x : DiskThree) :
    diskOrbitType m x = diskOrbitType m (diskThreePower k x) := by
  have h : ‖(diskThreePower k x).1‖ = ‖x.1‖ := norm_spacePower k x.1
  simp only [diskOrbitType, h]

variable {W : Type} [TopologicalSpace W] [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W]
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W] [T2Space W]

/-- **The pull-back `f_k^* W`** along `f_k : (r ζ, t) ↦ (r ζ^k, t)`. -/
abbrev SpaceOver.pullbackPower (s : SpaceOver (diskOrbitType m) W) (k : ℤ) :
    SpaceOver (diskOrbitType m) (s.PullbackSpace (diskThreePower k)) :=
  s.pullback (diskThreePower k) (diskOrbitType_diskThreePower k)

/-- The point of `f_k^* W` over the hemisphere point of `z` given by a section of `W`. -/
def powerSection (s : SpaceOver (diskOrbitType m) W) (k : ℤ) {ε : ℝ} (hε : ε ^ 2 = 1)
    (a : C(DiskTwo, W))
    (ha : ∀ z, (s.proj (a z) : EuclideanSpace ℝ (Fin 3)) = hemispherePoint ε z) :
    C(DiskTwo, s.PullbackSpace (diskThreePower k)) :=
  ⟨fun z => s.pullbackPoint (diskThreePower k)
      ⟨hemispherePoint ε z, mem_closedBall_zero_iff.2
        (norm_hemispherePoint hε (norm_le_one_diskTwo z)).le⟩ (a (diskTwoPower k z))
      (Subtype.ext ((ha _).trans (spacePower_hemispherePoint k ε z).symm)), by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    exact (continuous_subtype_val.comp (diskHemisphere hε).continuous).subtype_mk _⟩

theorem HemisphereSections.exists_power {s : SpaceOver (diskOrbitType m) W}
    (c : HemisphereSections (s.singularPart diskThreeCollar)) (k : ℤ) :
    ∃ c' : HemisphereSections ((s.pullbackPower k).singularPart diskThreeCollar),
      ∀ z, c'.clutching z = c.clutching (z ^ k) := by
  let a : C(DiskTwo, W) := ⟨fun z => (c.up z : W), continuous_subtype_val.comp c.up.continuous⟩
  let b : C(DiskTwo, W) :=
    ⟨fun z => (c.down z : W), continuous_subtype_val.comp c.down.continuous⟩
  let c' := hemisphereSectionsOf (s := s.pullbackPower k)
    (powerSection s k hemisphereSign_one a c.coe_proj_up)
    (powerSection s k hemisphereSign_neg_one b c.coe_proj_down) (fun _ => rfl) (fun _ => rfl)
    (fun z => (Pullback.stabilizer_eq _).trans (c.stabilizer_coe_up _))
    (fun z => (Pullback.stabilizer_eq _).trans (c.stabilizer_coe_down _))
  refine ⟨c', fun z => (c'.clutching_eq_iff z _).2 (Subtype.ext (Pullback.ext ?_ ?_))⟩
  · have h := congrArg Subtype.val (diskHemisphere_circleToDisk z)
    exact Subtype.ext h
  · change circleU (m := m) (c.clutching (z ^ k)) • (c.up (diskTwoPower k (circleToDisk z)) : W) =
      c.down (diskTwoPower k (circleToDisk z))
    rw [diskTwoPower_circleToDisk]
    exact congrArg Subtype.val (c.clutching_smul (z ^ k))

/-- **The class of the pull-back along `(r ζ, t) ↦ (r ζ^k, t)` is `k` times the class.** -/
theorem clutchingDegree_pullback_power (s : SpaceOver (diskOrbitType m) W) (k : ℤ) :
    clutchingDegree ((s.pullbackPower k).singularPart diskThreeCollar)
        (diskOrbitType_onI_zero m) =
      clutchingDegree (s.singularPart diskThreeCollar) (diskOrbitType_onI_zero m) * k := by
  obtain ⟨c⟩ := nonempty_hemisphereSections (s.singularPart diskThreeCollar)
    (diskOrbitType_onI_zero m)
  obtain ⟨c', hc'⟩ := c.exists_power k
  have h : c'.clutching = c.clutching.comp ⟨fun z => z ^ k, continuous_zpow k⟩ :=
    ContinuousMap.ext hc'
  rw [clutchingDegree_eq _ c, clutchingDegree_eq _ c', h, circleDegree_comp,
    ContinuousMap.circleDegree_zpow]

/-- **Every integer is the class of a `U(n)`-space over `D³`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.5.2 (p. 251)): for `k ∈ ℤ` there is a compact Hausdorff
`U(n)`-space over `D³`, `n = m + 2`, with orbit type `U(n)/U(n - 1)` over `S²` and `U(n)/U(n - 2)`
over the interior, whose class `c₁(σ)` is `k`. -/
theorem exists_spaceOver_clutchingDegree_eq (m : ℕ) (k : ℤ) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W)
      (_ : ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) W) (_ : T2Space W)
      (s : SpaceOver (diskOrbitType m) W),
      clutchingDegree (s.singularPart diskThreeCollar) (diskOrbitType_onI_zero m) = k :=
  ⟨(unitarySphereSpaceOver m).PullbackSpace (diskThreePower k), inferInstance, inferInstance,
    inferInstance, inferInstance, (unitarySphereSpaceOver m).pullbackPower k, by
      rw [clutchingDegree_pullback_power, clutchingDegree_unitarySphere, one_mul]⟩

end TopComb
