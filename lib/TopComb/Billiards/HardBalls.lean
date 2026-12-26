module

public import TopComb.Billiards.Cylinders
public import TopComb.Billiards.LocalBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Systems of hard balls as billiards

A system of balls with masses `m i > 0` and radii `r i > 0` moves in a Euclidean space `V`. The
balls move freely until two of them collide elastically. The configuration of the balls with centers
`a i` is regarded as the point `configPoint m a` with the coordinates `√(m i) • a i` in the sum of
copies of `V`, so that the scalar product is the kinetic energy: `⟪v, w⟫ = ∑ i, m i * ⟪v i, w i⟫`
(`inner_configPoint`). The configurations for which the balls `i` and `j` meet are a cylinder
`ballWall m r (i, j)`.

* `mem_table_ballWall_iff`: the table consists of the configurations without overlap.
* `reflectsAt_ballWall_iff`: the law of reflection at the wall is the law of elastic collision.
* `isTrajectoryOn_configPoint_iff`: the motions of the system with kinetic energy
  `∑ i, m i * ‖v i‖ ^ 2 = 1` are the billiard trajectories.
* `isNondegenerateWith_ballWall`: the walls satisfy the nondegeneracy condition, for all `ε`, with
  an explicit constant.
* `encard_collisionTimes_two_balls_le_one`, `exists_isTrajectoryOn_two_balls`: two balls collide at
  most once, and one collision is possible.

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 9.4:
p. 342, Exercises 9.4.3 and 9.4.6.
-/

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace TopComb.Billiards

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m r : ι → ℝ} {a v v' : ι → V}

/-! ### The configuration space -/

/-- The point of the configuration space that represents the system of balls with masses `m i` and
centers `a i`. The coordinates are scaled such that the scalar product is the kinetic energy. -/
noncomputable def configPoint (m : ι → ℝ) (a : ι → V) : PiLp 2 fun _ : ι ↦ V :=
  WithLp.toLp 2 fun i ↦ √(m i) • a i

omit [Fintype ι] in
@[simp]
theorem configPoint_apply (m : ι → ℝ) (a : ι → V) (i : ι) :
    configPoint m a i = √(m i) • a i := rfl

/-- The scalar product of the configuration space is the kinetic energy. -/
theorem inner_configPoint (hm : ∀ i, 0 < m i) (v w : ι → V) :
    ⟪configPoint m v, configPoint m w⟫ = ∑ i, m i * ⟪v i, w i⟫ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [configPoint_apply, configPoint_apply, real_inner_smul_left, inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (hm i).le]

theorem norm_sq_configPoint (hm : ∀ i, 0 < m i) (v : ι → V) :
    ‖configPoint m v‖ ^ 2 = ∑ i, m i * ‖v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_configPoint hm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_self_eq_norm_sq]

theorem norm_configPoint_eq_one_iff (hm : ∀ i, 0 < m i) (v : ι → V) :
    ‖configPoint m v‖ = 1 ↔ ∑ i, m i * ‖v i‖ ^ 2 = 1 := by
  rw [← norm_sq_configPoint hm, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

omit [Fintype ι] in
theorem configPoint_add_smul (m : ι → ℝ) (a v : ι → V) (s : ℝ) :
    configPoint m a + s • configPoint m v = configPoint m (a + s • v) := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, configPoint_apply, Pi.add_apply, Pi.smul_apply]
  module

omit [Fintype ι] in
theorem configPoint_injective (hm : ∀ i, 0 < m i) :
    Function.Injective (configPoint m : (ι → V) → _) := fun _ _ h ↦ funext fun i ↦
  smul_right_injective V (Real.sqrt_pos.2 (hm i)).ne' (congrArg (fun x ↦ x.ofLp i) h)

omit [Fintype ι] in
theorem configPoint_surjective (hm : ∀ i, 0 < m i) :
    Function.Surjective (configPoint m : (ι → V) → _) := fun x ↦ by
  refine ⟨fun i ↦ (√(m i))⁻¹ • x i, ?_⟩
  ext i
  rw [configPoint_apply, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (hm i)).ne', one_smul]

omit [Fintype ι] in
theorem configPoint_sub (m : ι → ℝ) (a b : ι → V) :
    configPoint m a - configPoint m b = configPoint m (a - b) := by
  ext i
  simp only [PiLp.sub_apply, configPoint_apply, Pi.sub_apply, smul_sub]

/-- The difference of the centers of two balls, as a linear map of the configuration space. -/
noncomputable def centerDiff (m : ι → ℝ) (i j : ι) : (PiLp 2 fun _ : ι ↦ V) →L[ℝ] V :=
  (√(m i))⁻¹ • PiLp.proj 2 (fun _ ↦ V) i - (√(m j))⁻¹ • PiLp.proj 2 (fun _ ↦ V) j

omit [Fintype ι] in
theorem centerDiff_apply (m : ι → ℝ) (i j : ι) (x : PiLp 2 fun _ : ι ↦ V) :
    centerDiff m i j x = (√(m i))⁻¹ • x i - (√(m j))⁻¹ • x j := rfl

omit [Fintype ι] in
theorem centerDiff_configPoint (hm : ∀ i, 0 < m i) (i j : ι) (a : ι → V) :
    centerDiff m i j (configPoint m a) = a i - a j := by
  simp only [centerDiff_apply, configPoint_apply, smul_smul]
  rw [inv_mul_cancel₀ (Real.sqrt_pos.2 (hm i)).ne', inv_mul_cancel₀ (Real.sqrt_pos.2 (hm j)).ne',
    one_smul, one_smul]

/-! ### The walls -/

section Walls

variable [LinearOrder ι]

/-- The pairs of balls. -/
abbrev BallPair (ι : Type*) [LinearOrder ι] : Type _ := {p : ι × ι // p.1 < p.2}

/-- The **wall** that belongs to a pair of balls: the configurations in which the two balls have a
common point. -/
noncomputable def ballWall (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m r : ι → ℝ)
    (p : BallPair ι) : Set (PiLp 2 fun _ : ι ↦ V) :=
  cylinder (centerDiff m p.1.1 p.1.2) (r p.1.1 + r p.1.2)

theorem configPoint_mem_ballWall_iff (hm : ∀ i, 0 < m i) {p : BallPair ι} :
    configPoint m a ∈ ballWall V m r p ↔ dist (a p.1.1) (a p.1.2) ≤ r p.1.1 + r p.1.2 := by
  rw [ballWall, mem_cylinder, centerDiff_configPoint hm, dist_eq_norm]

theorem convex_ballWall (p : BallPair ι) : Convex ℝ (ballWall V m r p) := convex_cylinder _ _

theorem isClosed_ballWall (p : BallPair ι) : IsClosed (ballWall V m r p) := isClosed_cylinder _ _

theorem nonempty_interior_ballWall (hr : ∀ i, 0 < r i) (p : BallPair ι) :
    (interior (ballWall V m r p)).Nonempty :=
  nonempty_interior_cylinder _ (add_pos (hr _) (hr _))

theorem isSmoothAt_ballWall [CompleteSpace V] (hr : ∀ i, 0 < r i) (p : BallPair ι)
    {w : PiLp 2 fun _ : ι ↦ V} (hw : w ∈ frontier (ballWall V m r p)) :
    IsSmoothAt (ballWall V m r p) w :=
  isSmoothAt_cylinder (add_pos (hr _) (hr _)) hw

/-- **The table** of the billiard: the configurations of balls that do not overlap. -/
theorem mem_table_ballWall_iff (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i) :
    configPoint m a ∈ table (ballWall V m r) ↔ ∀ i j, i < j → r i + r j ≤ dist (a i) (a j) := by
  constructor
  · intro h i j hij
    refine not_lt.1 fun h' ↦ notMem_interior_of_mem_table h ⟨(i, j), hij⟩ (mem_interior_cylinder ?_)
    rwa [centerDiff_configPoint hm, ← dist_eq_norm]
  · intro h
    have h1 : Tendsto (fun s : ℝ ↦ (1 + s) • configPoint m a) (𝓝[>] 0) (𝓝 (configPoint m a)) := by
      have : Continuous fun s : ℝ ↦ (1 + s) • configPoint m a := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : (0 : ℝ) < s := hs
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    rintro ⟨⟨i, j⟩, hij⟩
    rw [ballWall, mem_cylinder, map_smul, centerDiff_configPoint hm, norm_smul, ← dist_eq_norm,
      Real.norm_of_nonneg (by linarith), not_le]
    have h2 := h i j hij
    have h3 := add_pos (hr i) (hr j)
    nlinarith

/-! ### The law of collision -/

/-- **Elastic collision** of the balls `i` and `j` in the configuration `a`: the velocities `v i`
and `v j` before the collision are replaced by `v' i` and `v' j`, and the other velocities do not
change. The balls touch each other and approach each other. The formula is the solution of the
conservation laws for momentum and energy for which the tangential part of `v i - v j` does not
change. -/
structure IsElasticCollision (m r : ι → ℝ) (i j : ι) (a v v' : ι → V) : Prop where
  dist_eq : dist (a i) (a j) = r i + r j
  approach : ⟪v i - v j, a i - a j⟫ < 0
  left_eq : v' i = v i - (2 * m j / (m i + m j) * (⟪v i - v j, a i - a j⟫ / (r i + r j) ^ 2)) •
    (a i - a j)
  right_eq : v' j = v j + (2 * m i / (m i + m j) * (⟪v i - v j, a i - a j⟫ / (r i + r j) ^ 2)) •
    (a i - a j)
  other_eq : ∀ k, k ≠ i → k ≠ j → v' k = v k

theorem adjoint_centerDiff [CompleteSpace V] {i j : ι} (hij : i ≠ j) (y : V) :
    (centerDiff m i j).adjoint y = WithLp.toLp 2 (Pi.single i ((√(m i))⁻¹ • y) +
      Pi.single j (-((√(m j))⁻¹ • y))) := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, centerDiff_apply, PiLp.inner_apply,
    Finset.sum_eq_add i j hij]
  · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm,
      add_zero, zero_add, inner_neg_left, real_inner_smul_left]
    rw [inner_sub_right, inner_smul_right, inner_smul_right, sub_eq_add_neg]
  · intro k _ hk
    simp [hk.1, hk.2]
  · simp
  · simp

theorem norm_sq_adjoint_centerDiff [CompleteSpace V] (hm : ∀ i, 0 < m i) {i j : ι} (hij : i ≠ j)
    (y : V) : ‖(centerDiff m i j).adjoint y‖ ^ 2 = ((m i)⁻¹ + (m j)⁻¹) * ‖y‖ ^ 2 := by
  have hmi := (hm i).le
  have hmj := (hm j).le
  rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left, adjoint_centerDiff hij,
    centerDiff_apply]
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm,
    add_zero, zero_add, smul_neg, sub_neg_eq_add, smul_smul, ← add_smul, inner_smul_right,
    real_inner_self_eq_norm_sq, ← mul_inv, Real.mul_self_sqrt hmi, Real.mul_self_sqrt hmj]

/-- **Reflection at a wall is elastic collision** (p. 342 of the book). -/
theorem reflectsAt_ballWall_iff [CompleteSpace V] (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i)
    (p : BallPair ι) : ReflectsAt (ballWall V m r p) (configPoint m a) (configPoint m v)
      (configPoint m v') ↔ IsElasticCollision m r p.1.1 p.1.2 a v v' := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  have hij' : i < j := hij
  have hji : j ≠ i := hij'.ne'
  have hsi := Real.sqrt_pos.2 (hm i)
  have hsj := Real.sqrt_pos.2 (hm j)
  have hsi2 := Real.mul_self_sqrt (hm i).le
  have hsj2 := Real.mul_self_sqrt (hm j).le
  have hmi := hm i
  have hmj := hm j
  have hS : 0 < r i + r j := add_pos (hr i) (hr j)
  rw [ballWall, reflectsAt_cylinder_iff hS, centerDiff_configPoint hm, centerDiff_configPoint hm,
    norm_sq_adjoint_centerDiff hm hij'.ne, adjoint_centerDiff hij'.ne, real_inner_comm]
  dsimp only
  have key (hd : ‖a i - a j‖ = r i + r j) : configPoint m v -
      (2 * ⟪v i - v j, a i - a j⟫ / (((m i)⁻¹ + (m j)⁻¹) * ‖a i - a j‖ ^ 2)) •
        WithLp.toLp 2 (Pi.single i ((√(m i))⁻¹ • (a i - a j)) +
          Pi.single j (-((√(m j))⁻¹ • (a i - a j)))) =
      configPoint m (Function.update (Function.update v i (v i - (2 * m j / (m i + m j) *
        (⟪v i - v j, a i - a j⟫ / (r i + r j) ^ 2)) • (a i - a j))) j (v j + (2 * m i /
        (m i + m j) * (⟪v i - v j, a i - a j⟫ / (r i + r j) ^ 2)) • (a i - a j))) := by
    rw [hd]
    generalize ⟪v i - v j, a i - a j⟫ = c
    generalize a i - a j = e
    ext k
    simp only [configPoint_apply, PiLp.sub_apply, PiLp.smul_apply, Pi.add_apply]
    by_cases hki : k = i
    · rw [hki, Function.update_of_ne hij'.ne, Function.update_self, Pi.single_eq_same,
        Pi.single_eq_of_ne hij'.ne, add_zero, smul_smul, smul_sub, smul_smul]
      congr 2
      field_simp
      rw [sq, hsi2]
      ring
    · by_cases hkj : k = j
      · rw [hkj, Function.update_self, Pi.single_eq_same, Pi.single_eq_of_ne hji, zero_add,
          smul_neg, smul_smul, smul_add, smul_smul, sub_neg_eq_add]
        congr 2
        field_simp
        rw [sq, hsj2]
        ring
      · rw [Function.update_of_ne hkj, Function.update_of_ne hki, Pi.single_eq_of_ne hki,
          Pi.single_eq_of_ne hkj, add_zero, smul_zero, sub_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [key h1] at h3
    have h4 := configPoint_injective hm h3
    refine ⟨by rwa [dist_eq_norm], h2, ?_, ?_, fun k hki hkj ↦ ?_⟩
    · rw [h4, Function.update_of_ne hij'.ne, Function.update_self]
    · rw [h4, Function.update_self]
    · rw [h4, Function.update_of_ne hkj, Function.update_of_ne hki]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [dist_eq_norm] at h1
    refine ⟨h1, h2, ?_⟩
    rw [key h1]
    congr 1
    ext k
    by_cases hkj : k = j
    · rw [hkj, Function.update_self, h4]
    · by_cases hki : k = i
      · rw [hki, Function.update_of_ne hij'.ne, Function.update_self, h3]
      · rw [Function.update_of_ne hkj, Function.update_of_ne hki, h5 k hki hkj]

/-! ### Motions of the system -/

/-- **Systems of hard balls are billiards** (p. 342 of the book). A motion `a` of the balls at the
times in `I` is a billiard trajectory in the configuration space if and only if the balls do not
overlap and near every time `t` on both sides of `t` the balls have constant velocities `v i` and
`v' i`, with kinetic energy `∑ i, m i * ‖v i‖ ^ 2 = 1`, and `v = v'` or `v'` results from `v` by the
elastic collision of two balls. -/
theorem isTrajectoryOn_configPoint_iff [CompleteSpace V] (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i)
    {a : ℝ → ι → V} {I : Set ℝ} :
    IsTrajectoryOn (ballWall V m r) (fun t ↦ configPoint m (a t)) I ↔
      (∀ t ∈ I, ∀ i j, i < j → r i + r j ≤ dist (a t i) (a t j)) ∧ ∀ t ∈ I, ∃ v v' : ι → V,
        ∑ i, m i * ‖v i‖ ^ 2 = 1 ∧ ∑ i, m i * ‖v' i‖ ^ 2 = 1 ∧
        (∀ i, ∀ᶠ s in 𝓝[I ∩ Iic t] t, a s i = a t i + (s - t) • v i) ∧
        (∀ i, ∀ᶠ s in 𝓝[I ∩ Ici t] t, a s i = a t i + (s - t) • v' i) ∧
        (v = v' ∨ ∃ i j, i < j ∧ IsElasticCollision m r i j (a t) v v') := by
  have hnorm := norm_configPoint_eq_one_iff (V := V) hm
  have hvel (t : ℝ) (v v' : ι → V) :
      HasVelocitiesAt (fun t ↦ configPoint m (a t)) I t (configPoint m v) (configPoint m v') ↔
        (∀ i, ∀ᶠ s in 𝓝[I ∩ Iic t] t, a s i = a t i + (s - t) • v i) ∧
        ∀ i, ∀ᶠ s in 𝓝[I ∩ Ici t] t, a s i = a t i + (s - t) • v' i := by
    simp only [HasVelocitiesAt, configPoint_add_smul, (configPoint_injective hm).eq_iff,
      ← eventually_all, funext_iff, Pi.add_apply, Pi.smul_apply]
  have hcoll (t : ℝ) (v v' : ι → V) : (configPoint m v = configPoint m v' ∨
      ∃ p, ReflectsAt (ballWall V m r p) (configPoint m (a t)) (configPoint m v)
        (configPoint m v')) ↔ (v = v' ∨ ∃ i j, i < j ∧ IsElasticCollision m r i j (a t) v v') := by
    refine or_congr (configPoint_injective hm).eq_iff ?_
    simp only [reflectsAt_ballWall_iff hm hr]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨_, _, p.2, hp⟩, fun ⟨i, j, hij, h⟩ ↦ ⟨⟨(i, j), hij⟩, h⟩⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht ↦ (mem_table_ballWall_iff hm hr).1 (h1 t ht), fun t ht ↦ ?_⟩
    obtain ⟨u, u', hu, hu', huv, h⟩ := h2 t ht
    obtain ⟨v, rfl⟩ := configPoint_surjective hm u
    obtain ⟨v', rfl⟩ := configPoint_surjective hm u'
    obtain ⟨h3, h4⟩ := (hvel t v v').1 huv
    exact ⟨v, v', (hnorm v).1 hu, (hnorm v').1 hu', h3, h4, (hcoll t v v').1 h⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht ↦ (mem_table_ballWall_iff hm hr).2 (h1 t ht), fun t ht ↦ ?_⟩
    obtain ⟨v, v', hv, hv', h3, h4, h⟩ := h2 t ht
    exact ⟨_, _, (hnorm v).2 hv, (hnorm v').2 hv', (hvel t v v').2 ⟨h3, h4⟩, (hcoll t v v').2 h⟩

end Walls

/-! ### Two balls -/

instance : Subsingleton (BallPair (Fin 2)) := ⟨by decide⟩

/-- **Two balls** in infinite space collide at most once, for all masses and radii. -/
theorem encard_collisionTimes_two_balls_le_one {m r : Fin 2 → ℝ} {a : ℝ → Fin 2 → V} {I : Set ℝ}
    (hI : I.OrdConnected)
    (h : IsTrajectoryOn (ballWall V m r) (fun t ↦ configPoint m (a t)) I) :
    (collisionTimes (fun t ↦ configPoint m (a t)) I).encard ≤ 1 :=
  h.encard_collisionTimes_le_one hI

/-- Two balls of the same mass `μ` and the same radius `ρ` can collide once: the balls move towards
each other on a line and exchange their velocities. -/
theorem exists_isTrajectoryOn_two_balls [CompleteSpace V] [Nontrivial V] {μ ρ : ℝ} (hμ : 0 < μ)
    (hρ : 0 < ρ) : ∃ a : ℝ → Fin 2 → V,
      IsTrajectoryOn (ballWall V (fun _ ↦ μ) fun _ ↦ ρ) (fun t ↦ configPoint (fun _ ↦ μ) (a t))
        univ ∧
      collisionTimes (fun t ↦ configPoint (fun _ ↦ μ) (a t)) univ = {0} := by
  obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
  have hm : ∀ _ : Fin 2, 0 < μ := fun _ ↦ hμ
  have hr : ∀ _ : Fin 2, 0 < ρ := fun _ ↦ hρ
  set s := (√(2 * μ))⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hs2 : s ^ 2 = (2 * μ)⁻¹ := by rw [hs, inv_pow, Real.sq_sqrt (by positivity)]
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  refine ⟨fun t ↦ ![(ρ + |t| * s) • e, -((ρ + |t| * s) • e)],
    isTrajectoryOn_univ_of_reflectsAt (i := ⟨(0, 1), by decide⟩)
      (w := configPoint _ ![ρ • e, -(ρ • e)])
      (u := configPoint _ ![-(s • e), s • e]) (v := configPoint _ ![s • e, -(s • e)]) ?_
      ((reflectsAt_ballWall_iff hm hr _).2 ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      fun t ↦ (mem_table_ballWall_iff hm hr).2 ?_⟩
  · rw [norm_configPoint_eq_one_iff hm]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, norm_smul, he,
      mul_one, Real.norm_eq_abs, sq_abs, hs2]
    field_simp
    exact one_add_one_eq_two
  · have e1 : ρ • e - -(ρ • e) = (2 * ρ) • e := by module
    have e2 : -(s • e) - s • e = (-(2 * s)) • e := by module
    have e3 : ⟪(-(2 * s)) • e, (2 * ρ) • e⟫ = -(4 * s * ρ) := by
      rw [real_inner_smul_left, inner_smul_right, hee]
      ring
    have e4 : 2 * μ / (μ + μ) * (-(4 * s * ρ) / (ρ + ρ) ^ 2) * (2 * ρ) = -(2 * s) := by
      field_simp
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_eq_norm, e1, norm_smul, he,
        mul_one]
      rw [Real.norm_of_nonneg (by positivity)]
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2, e3]
      exact neg_neg_of_pos (by positivity)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2, e3, smul_smul, e4]
      module
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2, e3, smul_smul, e4]
      module
    · intro k h0 h1
      fin_cases k
      exacts [absurd rfl h0, absurd rfl h1]
  · dsimp only
    rw [configPoint_add_smul, abs_of_nonpos ht]
    congr 1
    ext k
    fin_cases k
    · simp
      module
    · simp
      module
  · dsimp only
    rw [configPoint_add_smul, abs_of_nonneg ht]
    congr 1
    ext k
    fin_cases k
    · simp
      module
    · simp
      module
  · intro i j hij
    have h1 : 0 ≤ |t| * s := by positivity
    have h2 : (ρ + |t| * s) • e - -((ρ + |t| * s) • e) = (2 * (ρ + |t| * s)) • e := by module
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, dist_eq_norm,
        h2, norm_smul, he, mul_one]
      rw [Real.norm_of_nonneg (by positivity)]
      linarith
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)

end TopComb.Billiards
