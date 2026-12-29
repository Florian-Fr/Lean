module

public import Mathlib.Analysis.Convex.Topology
public import PaperLib.Topology.Dimension.GeneralPosition
public import TopComb.BorsukUlamBall
import TopComb.Convex.GeneralPositionBisection
import TopComb.Convex.GenericConfigurations
import TopComb.Convex.WeakSeparation
import TopComb.ConvexPosition.CentralProjections
import TopComb.OrderTypes.ConvexPosition
import TopComb.Polytopes.VertexPerturbation
import TopComb.Por.Occurs

/-!
# Points in the interior of the convex hull of a set in general position

Let `p i` be points of `ℝ^d` in general position. If one of them lies in the convex hull of some of
the others, then it lies in the interior of this convex hull, and this remains true after small
changes of all points. Furthermore a point of `ℝ^(d+1)` is an interior point of a convex set `T` if
its vertical projection is an interior point of the projection of `T` and if `T` contains a point
above it and a point below it.

## Main results

* `TopComb.ConvexPosition.mem_convexHull_filter_of_inner_eq`: a point of the convex hull of `S` on a
  supporting hyperplane lies in the convex hull of the points of `S` on the hyperplane.
* `TopComb.ConvexPosition.mem_interior_of_inGeneralPosition`: points of a family in general
  position.
* `TopComb.ConvexPosition.eventually_mem_interior_of_tendsto`: stability of interior points.
* `TopComb.ConvexPosition.exists_combination_of_mem_interior`: convex combinations of at most
  `d + 1` points in which a prescribed point occurs.
* `TopComb.ConvexPosition.mem_interior_of_dropLast`: interior points and the vertical projection.
-/

public section

noncomputable section

open Finset Filter Module
open scoped Pointwise RealInnerProductSpace Topology

namespace TopComb.ConvexPosition

open TopComb.BorsukUlam

/-- **Faces of a convex hull.** If a finite set `S` lies on the side `c ≤ ⟪u, ·⟫` of a hyperplane,
then a point of its convex hull on the hyperplane lies in the convex hull of the points of `S` on
the hyperplane. -/
theorem mem_convexHull_filter_of_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset E} {u x : E} {c : ℝ} [DecidablePred fun z => ⟪u, z⟫ = c]
    (h : ∀ z ∈ S, c ≤ ⟪u, z⟫) (hx : x ∈ convexHull ℝ (S : Set E)) (hxc : ⟪u, x⟫ = c) :
    x ∈ convexHull ℝ (({z ∈ S | ⟪u, z⟫ = c} : Finset E) : Set E) := by
  classical
  rw [Finset.mem_convexHull'] at hx
  obtain ⟨w, hw0, hw1, rfl⟩ := hx
  have h5 : ∑ z ∈ S, w z * (⟪u, z⟫ - c) = 0 := by
    simp only [inner_sum, real_inner_smul_right] at hxc
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [hxc, hw1]
    ring
  have h6 := (sum_eq_zero_iff_of_nonneg fun z hz => mul_nonneg (hw0 z hz)
    (sub_nonneg.2 (h z hz))).1 h5
  rw [← sum_filter_of_ne (p := fun z => w z ≠ 0) fun z _ hz => left_ne_zero_of_smul hz]
  refine (convex_convexHull ℝ _).sum_mem (fun z hz => hw0 z (mem_filter.1 hz).1)
    (by rw [sum_filter_ne_zero, hw1]) fun z hz => subset_convexHull ℝ _ ?_
  obtain ⟨hz, hwz⟩ := mem_filter.1 hz
  exact mem_coe.2 (mem_filter.2
    ⟨hz, sub_eq_zero.1 ((mul_eq_zero.1 (h6 z hz)).resolve_left hwz)⟩)

/-- A point of a convex set in a Euclidean space that is not an interior point lies on a supporting
hyperplane. -/
private theorem exists_supporting {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : Set E} (hT : Convex ℝ T) {x : E} (hxT : x ∈ T)
    (hx : x ∉ interior T) : ∃ u : E, u ≠ 0 ∧ ∀ z ∈ T, ⟪u, x⟫ ≤ ⟪u, z⟫ := by
  obtain ⟨u, hu, h⟩ := hT.exists_ne_zero_forall_closure_inner_sub_nonpos (x := x)
    ⟨subset_closure hxT, hx⟩
  refine ⟨-u, neg_ne_zero.2 hu, fun z hz => ?_⟩
  have h1 := h z (subset_closure hz)
  rw [real_inner_comm, inner_sub_right] at h1
  rw [inner_neg_left, inner_neg_left]
  linarith

/-- **Points in convex position or in the interior.** If a member of a family in general position in
`ℝ^d`, `d ≥ 1`, lies in the convex hull of some of the other members, then it lies in the interior
of this convex hull. -/
theorem mem_interior_of_inGeneralPosition {d : ℕ} (hd : 1 ≤ d) {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : EuclideanSpace.InGeneralPosition p) {S : Finset ι}
    {i : ι} (hi : i ∉ S) (h : p i ∈ convexHull ℝ (p '' S)) :
    p i ∈ interior (convexHull ℝ (p '' S)) := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  by_contra hint
  obtain ⟨u, hu, hu'⟩ := exists_supporting (convex_convexHull ℝ _) h hint
  rw [← coe_image] at h
  have h1 := mem_convexHull_filter_of_inner_eq (u := u) (c := ⟪u, p i⟫)
    (fun z hz => hu' z (subset_convexHull ℝ _ (by simpa using hz))) h rfl
  set T : Finset ι := {j ∈ S | ⟪u, p j⟫ = ⟪u, p i⟫} with hT
  have h2 : p i ∈ convexHull ℝ (p '' T) := by
    refine convexHull_mono (fun z hz => ?_) h1
    obtain ⟨hz, hz'⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
    exact ⟨j, mem_coe.2 (mem_filter.2 ⟨hj, hz'⟩), rfl⟩
  have hiT : i ∉ T := fun h => hi (mem_filter.1 h).1
  have hval : ∀ j ∈ insert i T, ⟪u, p j⟫ = ⟪u, p i⟫ := fun j hj => by
    rcases mem_insert.1 hj with rfl | hj
    · rfl
    · exact (mem_filter.1 hj).2
  rcases le_or_gt #(insert i T) (d + 1) with h3 | h3
  · have h4 := OrderTypes.convexIndependent_of_affineIndependent (hp _ h3)
    have h5 := h4 {j | (j : ι) ∈ T} ⟨i, mem_insert_self _ _⟩ (convexHull_mono (fun z hz => by
      obtain ⟨j, hj, rfl⟩ := hz
      exact ⟨⟨j, mem_insert_of_mem hj⟩, hj, rfl⟩) h2)
    exact hiT h5
  · obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq h3.le
    have h4 := hp R hRc.le
    have hinj : Set.InjOn p R := fun a ha b hb hab =>
      congrArg Subtype.val (h4.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
    refine Transversal.not_forall_inner_eq_of_affineIndependent (S := R.image p)
      (by rw [card_image_of_injOn hinj, hRc]) ?_ hu ⟪u, p i⟫ fun x hx => ?_
    · have h5 := h4.range
      refine h5.mono fun z hz => ?_
      obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      exact ⟨⟨j, hj⟩, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      exact hval j (hR hj)

/-- **Stability of interior points.** If finitely many points `z a j` converge to `z₀ j` and points
`x a` converge to an interior point of the convex hull of the points `z₀ j`, then `x a` is finally
an interior point of the convex hull of the points `z a j`. -/
theorem eventually_mem_interior_of_tendsto {α κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite κ] {l : Filter α} {z : α → κ → E} {z₀ : κ → E} {x : α → E} {x₀ : E}
    (hz : ∀ j, Tendsto (fun a => z a j) l (𝓝 (z₀ j))) (hx : Tendsto x l (𝓝 x₀))
    (h : x₀ ∈ interior (convexHull ℝ (Set.range z₀))) :
    ∀ᶠ a in l, x a ∈ interior (convexHull ℝ (Set.range (z a))) := by
  have key : ∀ (y : κ → E) (b : E), b ∈ interior (convexHull ℝ (Set.range y)) ↔
      (0 : E) ∈ interior (convexHull ℝ (Set.range fun j => y j - b)) := fun y b => by
    have h1 : Set.range (fun j => y j - b) = (-b) +ᵥ Set.range y := by
      ext w
      simp only [Set.mem_range, Set.mem_vadd_set, vadd_eq_add, exists_exists_eq_and]
      simp only [neg_add_eq_sub]
    rw [h1, convexHull_vadd, interior_vadd, Set.mem_vadd_set_iff_neg_vadd_mem]
    simp
  have h1 : Tendsto (fun a j => z a j - x a) l (𝓝 fun j => z₀ j - x₀) :=
    tendsto_pi_nhds.2 fun j => (hz j).sub hx
  filter_upwards [h1.eventually (Polytopes.eventually_mem_interior_convexHull
    (p := fun _ => (0 : E)) continuousAt_const ((key _ _).1 h))] with a ha
  exact (key _ _).2 ha

/-- **The theorem of Carathéodory with a prescribed point.** A point `x` in the interior of the
convex hull of finitely many points of `ℝ^d` is a convex combination of at most `d + 1` of the
points with positive coefficients, one of which is a given point `a`. -/
theorem exists_combination_of_mem_interior {d : ℕ} {ι : Type*} {S : Finset ι}
    {q : ι → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior (convexHull ℝ (q '' S))) {a : ι} (ha : a ∈ S) :
    ∃ T ⊆ S, a ∈ T ∧ #T ≤ d + 1 ∧ ∃ c : ι → ℝ, (∀ s ∈ T, 0 < c s) ∧ ∑ s ∈ T, c s = 1 ∧
      ∑ s ∈ T, c s • q s = x := by
  classical
  let G : Finset ι → Prop := fun T => a ∈ T ∧ ∃ c : ι → ℝ, (∀ s ∈ T, 0 < c s) ∧ ∑ s ∈ T, c s = 1 ∧
    ∑ s ∈ T, c s • q s = x
  -- a nonnegative combination with a positive coefficient at `a` gives a positive one
  have hG : ∀ (T : Finset ι) (c : ι → ℝ), a ∈ T → 0 < c a → (∀ s ∈ T, 0 ≤ c s) → ∑ s ∈ T, c s = 1 →
      ∑ s ∈ T, c s • q s = x → G {s ∈ T | c s ≠ 0} := fun T c haT hca hc h1 h2 => by
    refine ⟨mem_filter.2 ⟨haT, hca.ne'⟩, c, fun s hs => ?_, by rw [sum_filter_ne_zero, h1], ?_⟩
    · obtain ⟨hs, hs0⟩ := mem_filter.1 hs
      exact lt_of_le_of_ne (hc s hs) (Ne.symm hs0)
    · rw [sum_filter_of_ne fun s _ hs => left_ne_zero_of_smul hs, h2]
  have hex : ∃ T ∈ S.powerset, G T := by
    have h1 := interior_subset hx
    -- a point beyond `x`, seen from `q a`
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hx
    have hcont : ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - q a) ∈ convexHull ℝ (q '' S) := by
      refine ⟨r / (2 * (‖x - q a‖ + 1)), by positivity, interior_subset (hball ?_)⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (x - q a)]
    obtain ⟨ε, hε, h2⟩ := hcont
    obtain ⟨w, hw0, hw1, hwx⟩ : ∃ w : ι → ℝ, (∀ s ∈ S, 0 ≤ w s) ∧ ∑ s ∈ S, w s = 1 ∧
        ∑ s ∈ S, w s • q s = x + ε • (x - q a) := by
      have h3 : q '' S = (fun s : S => q s) '' Set.univ := by
        rw [Set.image_univ, Set.image_eq_range]
        rfl
      rw [h3, mem_convexHull_image_iff] at h2
      obtain ⟨v, hv0, -, hv1, hvx⟩ := h2
      let w : ι → ℝ := fun s => if h : s ∈ S then v ⟨s, h⟩ else 0
      have hwv : ∀ s : S, w s = v s := fun s => by simp [w]
      refine ⟨w, fun s hs => (hwv ⟨s, hs⟩).symm ▸ hv0 _, ?_, ?_⟩
      · rw [← sum_coe_sort S]
        simpa only [hwv] using hv1
      · rw [← sum_coe_sort S fun s => w s • q s]
        simpa only [hwv] using hvx
    have hε1 : (1 + ε) ≠ 0 := by positivity
    refine ⟨_, mem_powerset.2 (filter_subset _ S),
      hG S (fun s => (1 + ε)⁻¹ * (w s + if s = a then ε else 0)) ha ?_ (fun s hs => ?_) ?_ ?_⟩
    · have := hw0 a ha
      simp only [ite_true]
      positivity
    · have := hw0 s hs
      positivity
    · rw [← mul_sum, sum_add_distrib, hw1, sum_ite_eq' S a, ite_eq_left ha, inv_mul_cancel₀ hε1]
    · have h3 : ∑ s ∈ S, (if s = a then ε else 0) • q s = ε • q a := by
        simp only [ite_smul, zero_smul]
        rw [sum_ite_eq' S a, ite_eq_left ha]
      simp only [mul_smul, add_smul]
      rw [← smul_sum, sum_add_distrib, hwx, h3, inv_smul_eq_iff₀ hε1]
      module
  obtain ⟨T, hT, hmin⟩ := exists_min_image {T ∈ S.powerset | G T} (fun T => #T) (by
    obtain ⟨T, hT, h⟩ := hex
    exact ⟨T, mem_filter.2 ⟨hT, h⟩⟩)
  obtain ⟨hTS, haT, c, hc0, hc1, hcx⟩ := mem_filter.1 hT
  rw [mem_powerset] at hTS
  refine ⟨T, hTS, haT, ?_, c, hc0, hc1, hcx⟩
  by_contra! hcard
  -- an affine dependence with a nonnegative coefficient at `a`
  obtain ⟨w, hwa, hw1, hwx, s₀, hs₀, hws⟩ : ∃ w : ι → ℝ, 0 ≤ w a ∧ ∑ s ∈ T, w s = 0 ∧
      ∑ s ∈ T, w s • q s = 0 ∧ ∃ s ∈ T, w s < 0 := by
    let F : (T → ℝ) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
      { toFun := fun w => (∑ s, w s, ∑ s, w s • q s)
        map_add' := fun v w => by simp [add_smul, sum_add_distrib]
        map_smul' := fun r w => by simp [mul_smul, mul_sum, smul_sum] }
    have h1 : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      simp only [finrank_prod, finrank_euclideanSpace_fin, finrank_self,
        finrank_fintype_fun_eq_card, Fintype.card_coe]
      omega)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    have hv1 : ∑ s, v s = 0 := congrArg Prod.fst (LinearMap.mem_ker.1 hv)
    have hv2 : ∑ s, v s • q s = 0 := congrArg Prod.snd (LinearMap.mem_ker.1 hv)
    let w : ι → ℝ := fun s => if h : s ∈ T then v ⟨s, h⟩ else 0
    have hwv : ∀ s : T, w s = v s := fun s => by simp [w]
    have hw1 : ∑ s ∈ T, w s = 0 := by
      rw [← sum_coe_sort T]
      simpa only [hwv] using hv1
    have hw2 : ∑ s ∈ T, w s • q s = 0 := by
      rw [← sum_coe_sort T fun s => w s • q s]
      simpa only [hwv] using hv2
    have hw0 : ∃ s ∈ T, w s ≠ 0 := by
      by_contra! h
      exact hv0 (funext fun s => (hwv s).symm.trans (h s s.2))
    have hneg : ∀ w : ι → ℝ, ∑ s ∈ T, w s = 0 → (∃ s ∈ T, w s ≠ 0) → ∃ s ∈ T, w s < 0 := by
      intro w hw ⟨s, hs, hs0⟩
      by_contra! h
      exact hs0 ((sum_eq_zero_iff_of_nonneg h).1 hw s hs)
    rcases le_total 0 (w a) with h | h
    · exact ⟨w, h, hw1, hw2, hneg w hw1 hw0⟩
    · have h3 : ∑ s ∈ T, -w s = 0 := by rw [sum_neg_distrib, hw1, neg_zero]
      refine ⟨fun s => -w s, neg_nonneg.2 h, h3, ?_, hneg _ h3 ?_⟩
      · simp only [neg_smul, sum_neg_distrib, hw2, neg_zero]
      · obtain ⟨s, hs, hs0⟩ := hw0
        exact ⟨s, hs, neg_ne_zero.2 hs0⟩
  obtain ⟨s₁, hs₁, hmin'⟩ := exists_min_image {s ∈ T | w s < 0} (fun s => c s / -w s)
    ⟨s₀, mem_filter.2 ⟨hs₀, hws⟩⟩
  obtain ⟨hs₁T, hs₁0⟩ := mem_filter.1 hs₁
  set t := c s₁ / -w s₁ with ht
  have ht0 : 0 < t := div_pos (hc0 s₁ hs₁T) (neg_pos.2 hs₁0)
  have hG' := hG T (fun s => c s + t * w s) haT (by have := hc0 a haT; positivity)
    (fun s hs => by
      rcases le_or_gt 0 (w s) with h | h
      · have := hc0 s hs
        positivity
      · have h1 := hmin' s (mem_filter.2 ⟨hs, h⟩)
        rw [le_div_iff₀ (neg_pos.2 h)] at h1
        linarith)
    (by rw [sum_add_distrib, ← mul_sum, hw1, hc1, mul_zero, add_zero])
    (by simp only [add_smul, mul_smul]; rw [sum_add_distrib, ← smul_sum, hwx, hcx]; simp)
  refine (hmin _ (mem_filter.2 ⟨mem_powerset.2 ((filter_subset _ _).trans hTS), hG'⟩)).not_gt
    (card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).2 ⟨s₁, hs₁T, fun h => ?_⟩))
  refine (mem_filter.1 h).2 ?_
  have h2 : -w s₁ ≠ 0 := (neg_pos.2 hs₁0).ne'
  have h3 : t * -w s₁ = c s₁ := div_mul_cancel₀ _ h2
  linarith

/-- The scalar product in `ℝ^(d+1)` in terms of the projection to `ℝ^d` and the last coordinate. -/
theorem inner_eq_inner_dropLast_add {d : ℕ} (u z : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪u, z⟫ = ⟪dropLast d u, dropLast d z⟫ + u (Fin.last d) * z (Fin.last d) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_castSucc, dropLast]
  simp [mul_comm]

/-- **Interior points and the vertical projection.** Let `T` be a convex set in `ℝ^(d+1)`. A point
`y` is an interior point of `T` if its projection to `ℝ^d` is an interior point of the projection of
`T` and if `T` contains a point above `y` and a point below `y` on the vertical line. -/
theorem mem_interior_of_dropLast {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hT : Convex ℝ T) {y a b : EuclideanSpace ℝ (Fin (d + 1))} (ha : a ∈ T) (hb : b ∈ T)
    (hya : dropLast d a = dropLast d y) (hyb : dropLast d b = dropLast d y)
    (hay : y (Fin.last d) < a (Fin.last d)) (hby : b (Fin.last d) < y (Fin.last d))
    (h : dropLast d y ∈ interior (dropLast d '' T)) : y ∈ interior T := by
  have hinner := inner_eq_inner_dropLast_add (d := d)
  have hyT : y ∈ T := by
    set s := a (Fin.last d) - b (Fin.last d) with hs
    have hs0 : 0 < s := by linarith
    have h1 : y = ((y (Fin.last d) - b (Fin.last d)) / s) • a +
        ((a (Fin.last d) - y (Fin.last d)) / s) • b := by
      ext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp
        rw [hs]
        ring
      · have h2 : a i.castSucc = y i.castSucc := congrArg (fun v => v i) hya
        have h3 : b i.castSucc = y i.castSucc := congrArg (fun v => v i) hyb
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h2, h3]
        field_simp
        rw [hs]
        ring
    rw [h1]
    refine hT ha hb (div_nonneg (by linarith) hs0.le) (div_nonneg (by linarith) hs0.le) ?_
    rw [← add_div, div_eq_one_iff_eq hs0.ne', hs]
    ring
  by_contra hint
  obtain ⟨u, hu, hu'⟩ := exists_supporting hT hyT hint
  have h1 := hu' a ha
  have h2 := hu' b hb
  rw [hinner, hinner u, hya] at h1
  rw [hinner, hinner u, hyb] at h2
  have h3 : u (Fin.last d) = 0 := by nlinarith
  have hu0 : dropLast d u ≠ 0 := fun h0 => hu (by
    ext i
    refine Fin.lastCases h3 (fun i => ?_) i
    exact congrArg (fun v => v i) h0)
  -- the projection of the hyperplane supports the projection of `T`
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ h
  have hn : 0 < ‖dropLast d u‖ := norm_pos_iff.2 hu0
  set z := dropLast d y - (r / (2 * ‖dropLast d u‖)) • dropLast d u with hz
  have h4 : z ∈ Metric.ball (dropLast d y) r := by
    rw [Metric.mem_ball, dist_eq_norm, hz, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    field_simp
    linarith
  obtain ⟨t, ht, htz⟩ := interior_subset (hball h4)
  have h5 := hu' t ht
  rw [hinner, hinner u, htz, hz, h3, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h5
  have h6 : 0 < r / (2 * ‖dropLast d u‖) * ‖dropLast d u‖ ^ 2 := by positivity
  linarith

end TopComb.ConvexPosition
