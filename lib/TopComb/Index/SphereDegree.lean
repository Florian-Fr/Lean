module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TopComb.Index.Antipodal

@[expose] public section

/-!
# Homological degrees on spheres and products of spheres

TauCeti's homological degree `TauCeti.HomologicalOrientation.degree` needs oriented manifolds of
the same dimension. This file provides them for the spaces of arXiv:1502.02975, Section 5:

* the product `(Sⁿ)ᵏ = Fin k → Examples.Sphere n` is a manifold modelled on
  `Fin k → ℝⁿ` (`SphereDegree.instChartedSpaceSpherePow`, the charts of `piChartedSpace`), simply
  connected for `n ≥ 2` (`simplyConnectedSpace_pi`), hence orientable
  (`nonempty_orientation_spherePow`);
* the unit sphere of a real inner product space of dimension `n + 1 ≥ 3` is orientable
  (`nonempty_orientation_sphere`);
* a map homotopic to a constant has degree `0` (`degree_eq_zero_of_homotopic_const`);
* the inclusion of the equators `equatorPow : (Sⁿ)ᵏ → (Sⁿ⁺¹)ᵏ` (append a last coordinate `0`) is
  homotopic to a constant (`equatorPow_homotopic_const`, push every factor to the pole
  `e_{n+2}`), so `ψ ∘ equatorPow` has degree `0` for every map `ψ` on `(Sⁿ⁺¹)ᵏ`
  (`degree_comp_equatorPow_eq_zero`).

The last statement is Lemma 5.2 of arXiv:1502.02975 without its divisibility hypothesis.
-/

noncomputable section

open Metric Module Set Topology TauCeti

namespace TopComb.SphereDegree

/-! ### Simply connected products -/

/-- **A finite (indeed any) product of simply connected spaces is simply connected**: path classes
in the product are products of path classes in the factors (`Path.Homotopic.pi_proj`). -/
theorem simplyConnectedSpace_pi {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, SimplyConnectedSpace (X i)] : SimplyConnectedSpace (∀ i, X i) := by
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨inferInstance, fun x y => ⟨fun p q => ?_⟩⟩
  rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
  congr 1
  funext i
  exact Subsingleton.elim _ _

/-! ### The product of spheres as a manifold -/

/-- `(Sⁿ)ᵏ` is a manifold modelled on `Fin k → ℝⁿ`, with the product charts (`piChartedSpace`;
its model `ModelPi` is the product `Fin k → ℝⁿ` as a type). -/
instance instChartedSpaceSpherePow (k n : ℕ) :
    ChartedSpace (Fin k → EuclideanSpace ℝ (Fin n)) (Fin k → Examples.Sphere n) :=
  piChartedSpace (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) (fun _ : Fin k => Examples.Sphere n)

theorem finrank_spherePowModel (k n : ℕ) :
    finrank ℝ (Fin k → EuclideanSpace ℝ (Fin n)) = k * n := by
  rw [Module.finrank_pi_fintype]
  simp

theorem simplyConnectedSpace_examplesSphere {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace (Examples.Sphere n) :=
  simplyConnectedSpace_sphere_euclideanSpace hn

/-- **`(Sⁿ)ᵏ` is orientable** for `n ≥ 2`: it is simply connected. -/
theorem nonempty_orientation_spherePow (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (HomologicalOrientation (Fin k → Examples.Sphere n)
      (Fin k → EuclideanSpace ℝ (Fin n)) (k * n)) := by
  have : SimplyConnectedSpace (Examples.Sphere n) := simplyConnectedSpace_examplesSphere hn
  have : SimplyConnectedSpace (Fin k → Examples.Sphere n) := simplyConnectedSpace_pi
  exact HomologicalOrientation.nonempty_of_simplyConnectedSpace (finrank_spherePowModel k n)

/-- **The unit sphere of an inner product space of dimension `n + 1 ≥ 3` is orientable.** -/
theorem nonempty_orientation_sphere {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} [Fact (finrank ℝ V = n + 1)] (hn : 2 ≤ n) :
    Nonempty (HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin n)) n) := by
  have : SimplyConnectedSpace (sphere (0 : V) 1) := by
    refine simplyConnectedSpace_sphere ?_ 0 zero_le_one
    have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
    rw [← Module.finrank_eq_rank, Fact.out (p := finrank ℝ V = n + 1)]
    exact_mod_cast (by omega : 2 < n + 1)
  exact HomologicalOrientation.nonempty_of_simplyConnectedSpace (by simp)

/-! ### Maps homotopic to a constant -/

section Degree

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  {n : ℕ} (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N F n)
  (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)

include hF in
/-- **A map homotopic to a constant has degree `0`**, from a compact manifold to a preconnected
manifold with two points: the homotopy is proper, and the constant map is not surjective
(`HomologicalOrientation.surjective_of_degree_ne_zero`). -/
theorem degree_eq_zero_of_homotopic_const [CompactSpace M] [PreconnectedSpace N] [Nontrivial N]
    {f : C(M, N)} {y : N} (h : f.Homotopic (ContinuousMap.const M y)) :
    o.degree o' hE f = 0 := by
  obtain ⟨H⟩ := h
  rw [o.degree_eq_of_homotopy o' hE hF H H.continuous.isProperMap]
  by_contra hne
  have hs := o.surjective_of_degree_ne_zero o' hE hF
    (ContinuousMap.continuous _).isProperMap hne
  obtain ⟨z, hz⟩ := exists_ne y
  obtain ⟨x, hx⟩ := hs z
  exact hz hx.symm

end Degree

/-! ### The equators -/

/-- The north pole `e_{n+1}` (the last basis vector) of `Sⁿ`. -/
def pole (n : ℕ) : Examples.Sphere n :=
  ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩

/-- The vector `(x, 0)` of `ℝⁿ⁺²` for `x ∈ ℝⁿ⁺¹`. -/
def equatorVec {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.snoc (fun i => x i) 0)

theorem equatorVec_apply_castSucc {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    equatorVec x i.castSucc = x i := by
  simp [equatorVec]

theorem equatorVec_apply_last {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    equatorVec x (Fin.last (n + 1)) = 0 := by
  simp [equatorVec]

theorem norm_equatorVec {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖equatorVec x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp [equatorVec_apply_castSucc, equatorVec_apply_last]

theorem continuous_equatorVec {n : ℕ} : Continuous (equatorVec (n := n)) := by
  unfold equatorVec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]; exact continuous_const
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

/-- **The equator** `Sⁿ ⊂ Sⁿ⁺¹`, `x ↦ (x, 0)`: in arXiv:1502.02975 the oriented linear
hyperplanes among the oriented affine hyperplanes of `ℝⁿ⁺¹`. -/
def equator (n : ℕ) : C(Examples.Sphere n, Examples.Sphere (n + 1)) where
  toFun x := ⟨equatorVec (x : EuclideanSpace ℝ (Fin (n + 1))), by
    simp [norm_equatorVec]⟩
  continuous_toFun := (continuous_equatorVec.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem coe_equator {n : ℕ} (x : Examples.Sphere n) :
    (equator n x : EuclideanSpace ℝ (Fin (n + 2))) =
      equatorVec (x : EuclideanSpace ℝ (Fin (n + 1))) :=
  rfl

/-- The pole is orthogonal to the equator. -/
theorem inner_equatorVec_pole {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ (equatorVec x) (pole (n + 1) : EuclideanSpace ℝ (Fin (n + 2))) = 0 := by
  simp [pole, EuclideanSpace.inner_single_right, equatorVec_apply_last]

/-- The great-circle path `cos(πt/2) (x, 0) + sin(πt/2) e_{n+2}` from `(x, 0)` to the pole. -/
def equatorPath {n : ℕ} (t : ℝ) (x : Examples.Sphere n) : EuclideanSpace ℝ (Fin (n + 2)) :=
  Real.cos (Real.pi / 2 * t) • equatorVec (x : EuclideanSpace ℝ (Fin (n + 1))) +
    Real.sin (Real.pi / 2 * t) • (pole (n + 1) : EuclideanSpace ℝ (Fin (n + 2)))

theorem norm_equatorPath {n : ℕ} (t : ℝ) (x : Examples.Sphere n) : ‖equatorPath t x‖ = 1 := by
  have hx : ‖equatorVec (x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
    simp [norm_equatorVec]
  have hp : ‖(pole (n + 1) : EuclideanSpace ℝ (Fin (n + 2)))‖ = 1 := by simp
  have h2 : ‖equatorPath t x‖ ^ 2 = 1 := by
    rw [equatorPath, norm_add_sq_real, inner_smul_left, inner_smul_right, inner_equatorVec_pole,
      norm_smul, norm_smul, hx, hp]
    simp only [Real.norm_eq_abs, mul_one, mul_zero, RCLike.conj_to_real]
    have := Real.sin_sq_add_cos_sq (Real.pi / 2 * t)
    rw [sq_abs, sq_abs]
    linarith
  have h0 : 0 ≤ ‖equatorPath t x‖ := norm_nonneg _
  nlinarith

/-- **The equator inclusion is homotopic to the constant map to the pole.** -/
def equatorHomotopy (n : ℕ) :
    (equator n).Homotopy (ContinuousMap.const (Examples.Sphere n) (pole (n + 1))) where
  toFun p := ⟨equatorPath (p.1 : ℝ) p.2, by simp [norm_equatorPath]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold equatorPath
    have hI : Continuous fun p : unitInterval × Examples.Sphere n => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hX : Continuous fun p : unitInterval × Examples.Sphere n =>
        equatorVec (p.2 : EuclideanSpace ℝ (Fin (n + 1))) :=
      continuous_equatorVec.comp (continuous_subtype_val.comp continuous_snd)
    exact ((Real.continuous_cos.comp (continuous_const.mul hI)).smul hX).add
      ((Real.continuous_sin.comp (continuous_const.mul hI)).smul continuous_const)
  map_zero_left x := by
    apply Subtype.ext
    simp [equatorPath]
  map_one_left x := by
    apply Subtype.ext
    simp [equatorPath]

/-- The inclusion of the products of equators `(Sⁿ)ᵏ ⊂ (Sⁿ⁺¹)ᵏ`: in arXiv:1502.02975 the
inclusion `Y_{n+1−1,k} ⊂ Y_{n+1,k}` of the `k`-tuples of oriented linear hyperplanes. -/
def equatorPow (k n : ℕ) : C(Fin k → Examples.Sphere n, Fin k → Examples.Sphere (n + 1)) where
  toFun x i := equator n (x i)
  continuous_toFun := continuous_pi fun i => (equator n).continuous.comp (continuous_apply i)

@[simp]
theorem equatorPow_apply {k n : ℕ} (x : Fin k → Examples.Sphere n) (i : Fin k) :
    equatorPow k n x i = equator n (x i) :=
  rfl

/-- **The inclusion of the products of equators is homotopic to a constant**: push every factor
to the pole along great circles (`equatorHomotopy`). -/
def equatorPowHomotopy (k n : ℕ) :
    (equatorPow k n).Homotopy
      (ContinuousMap.const (Fin k → Examples.Sphere n) fun _ => pole (n + 1)) where
  toFun p i := equatorHomotopy n (p.1, p.2 i)
  continuous_toFun := continuous_pi fun i => (equatorHomotopy n).continuous.comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  map_zero_left x := funext fun i => (equatorHomotopy n).apply_zero (x i)
  map_one_left x := funext fun i => (equatorHomotopy n).apply_one (x i)

theorem equatorPow_homotopic_const (k n : ℕ) :
    (equatorPow k n).Homotopic
      (ContinuousMap.const (Fin k → Examples.Sphere n) fun _ => pole (n + 1)) :=
  ⟨equatorPowHomotopy k n⟩

/-- **The restriction of any map on `(Sⁿ⁺¹)ᵏ` to the products of equators has degree `0`**, for
every orientation of `(Sⁿ)ᵏ` and of the target, a preconnected manifold of dimension `k n` with
two points (Lemma 5.2 of arXiv:1502.02975, without its divisibility hypothesis): the restriction
`ψ ∘ equatorPow` is homotopic to the constant map at `ψ (pole, …, pole)`. -/
theorem degree_comp_equatorPow_eq_zero {k n : ℕ} {N F : Type} [TopologicalSpace N] [T2Space N]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    [PreconnectedSpace N] [Nontrivial N]
    (o : HomologicalOrientation (Fin k → Examples.Sphere n) (Fin k → EuclideanSpace ℝ (Fin n))
      (k * n))
    (o' : HomologicalOrientation N F (k * n)) (hF : finrank ℝ F = k * n)
    (ψ : C(Fin k → Examples.Sphere (n + 1), N)) :
    o.degree o' (finrank_spherePowModel k n) (ψ.comp (equatorPow k n)) = 0 := by
  refine degree_eq_zero_of_homotopic_const o o' _ hF (y := ψ fun _ => pole (n + 1)) ?_
  have h := (ContinuousMap.Homotopic.refl ψ).comp (equatorPow_homotopic_const k n)
  rwa [ContinuousMap.comp_const] at h

/-! ### Spheres with two points -/

/-- The unit sphere of a nonzero real normed space has two points, `v` and `-v`. -/
theorem nontrivial_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] :
    Nontrivial (sphere (0 : V) 1) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  let u : V := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hv']
  refine ⟨⟨⟨u, by simpa using hu⟩, ⟨-u, by simpa using hu⟩, fun h => ?_⟩⟩
  have h' : u = -u := congrArg Subtype.val h
  have : u = 0 := by
    have : (2 : ℝ) • u = 0 := by rw [two_smul]; nth_rewrite 2 [h']; exact add_neg_cancel u
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  simp [this] at hu

/-! ### The test sphere `S(U_k^{⊕j})` -/

/-- The block sums `y ↦ (∑_α y (l, α))_l` on `ℝ^{[j] × (ℤ/2)^k}`. -/
def blockSum (j k : ℕ) :
    EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2)) →ₗ[ℝ] (Fin j → ℝ) where
  toFun y l := ∑ α, y (l, α)
  map_add' y z := by ext l; simp [Finset.sum_add_distrib]
  map_smul' c y := by ext l; simp [Finset.mul_sum]

theorem blockSum_surjective (j k : ℕ) : Function.Surjective (blockSum j k) := by
  intro c
  refine ⟨WithLp.toLp 2 fun p => if p.2 = 0 then c p.1 else 0, ?_⟩
  ext l
  simp [blockSum]

/-- **The test space `U_k^{⊕j}`** of arXiv:1502.02975, Section 2.4, with the standard inner product:
the vectors `(y_{l,α})` of `ℝ^{[j] × (ℤ/2)^k}` whose block sums `∑_α y_{l,α}` vanish. -/
def testSpace (j k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2))) :=
  LinearMap.ker (blockSum j k)

theorem mem_testSpace {j k : ℕ} {y : EuclideanSpace ℝ (Fin j × (Fin k → ZMod 2))} :
    y ∈ testSpace j k ↔ ∀ l, ∑ α, y (l, α) = 0 := by
  simp [testSpace, blockSum, funext_iff]

/-- `dim U_k^{⊕j} = (2^k − 1) j`. -/
theorem finrank_testSpace (j k : ℕ) : finrank ℝ (testSpace j k) = (2 ^ k - 1) * j := by
  have h := LinearMap.finrank_range_add_finrank_ker (blockSum j k)
  rw [LinearMap.range_eq_top.2 (blockSum_surjective j k), finrank_top] at h
  simp only [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
    ZMod.card, Finset.prod_const, Finset.card_univ, Module.finrank_fin_fun] at h
  rw [testSpace, Nat.sub_mul, one_mul, mul_comm]
  omega

/-- **The test sphere `S(U_k^{⊕j})`**, the unit sphere of `testSpace j k`. -/
abbrev testSphere (j k : ℕ) := sphere (0 : testSpace j k) 1

/-- For `j, k ≥ 1`, `S(U_k^{⊕j})` is a manifold of dimension `(2^k − 1) j − 1`, modelled on
`ℝ^{(2^k − 1) j − 1}` (`EuclideanSpace.instChartedSpaceSphere`). -/
instance fact_finrank_testSpace (j k : ℕ) [NeZero j] [NeZero k] :
    Fact (finrank ℝ (testSpace j k) = (2 ^ k - 1) * j - 1 + 1) :=
  ⟨by
    rw [finrank_testSpace]
    have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.2 (NeZero.ne j)
    have hk : 2 ≤ 2 ^ k := Nat.le_self_pow (NeZero.ne k) 2
    have : 1 ≤ (2 ^ k - 1) * j := Nat.mul_le_mul (by omega : 1 ≤ 2 ^ k - 1) hj
    omega⟩

/-- `S(U_k^{⊕j})` is orientable when its dimension `(2^k − 1) j − 1` is at least `2`. -/
theorem nonempty_orientation_testSphere (j k : ℕ) [NeZero j] [NeZero k]
    (hn : 2 ≤ (2 ^ k - 1) * j - 1) :
    Nonempty (HomologicalOrientation (testSphere j k)
      (EuclideanSpace ℝ (Fin ((2 ^ k - 1) * j - 1))) ((2 ^ k - 1) * j - 1)) :=
  nonempty_orientation_sphere hn

theorem preconnectedSpace_sphere {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : 1 < Module.rank ℝ V) : PreconnectedSpace (sphere (0 : V) 1) :=
  have : PathConnectedSpace (sphere (0 : V) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere h 0 zero_le_one)
  inferInstance

end TopComb.SphereDegree
