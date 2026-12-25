module

public import TopComb.EquivariantTriangulation.LipschitzApproximation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Smooth functions are limits of piecewise-linear maps in the Lipschitz norm

* `isPLLimitOn_of_contDiff`: a `C²` map on a finite-dimensional space is, on every compact
  polyhedron, a limit of PL maps in the Lipschitz norm. This is the function-space form of the
  approximation by secant maps on fine subdivisions (J. H. C. Whitehead, *On C¹-complexes*, Ann. of
  Math. 41 (1940); J. Munkres, *Elementary Differential Topology*, Section 9). The proof given here
  does not use subdivisions: a `C²` function on a ball is a difference of two strongly convex
  functions, and a strongly convex function is approximated by the maximum of its affine
  tangent functions at the points of a fine net (`IsTaylorConvexOn.isPLLimitOn`).
* `exists_smallOn_comp_add_sub`: if `θ` is `C²` and `u` is bounded and Lipschitz, then
  `θ (u + w) - θ u` is small when `w` is small.
* `IsPLLimitOn.contDiff_comp`: smooth maps preserve limits of PL maps.
-/

open Set Metric Geometry TauCeti Module Filter Topology

namespace TopComb.EquivariantTriangulation

variable {V F F' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-! ### Maxima of tangent functions -/

/-- The function `g` with derivative `g'` lies above its tangents on `B`, by at least the square of
the distance, and by at most `M` times the square of the distance; the derivative is Lipschitz
with constant `M`. -/
structure IsTaylorConvexOn (B : Set V) (M : ℝ) (g : V → ℝ) (g' : V → V →L[ℝ] ℝ) : Prop where
  /-- Strong convexity. -/
  lower : ∀ x ∈ B, ∀ y ∈ B, g x + g' x (y - x) + ‖y - x‖ ^ 2 ≤ g y
  /-- Bound of the second order remainder. -/
  upper : ∀ x ∈ B, ∀ y ∈ B, g y ≤ g x + g' x (y - x) + M * ‖y - x‖ ^ 2
  /-- The derivative is Lipschitz. -/
  lip : ∀ x ∈ B, ∀ y ∈ B, ‖g' x - g' y‖ ≤ M * ‖x - y‖

/-- A finite maximum of PL functions is PL. -/
theorem isPLOn_finset_sup' {ι : Type*} {N : Finset ι} (hN : N.Nonempty) {T : ι → V → ℝ} {P : Set V}
    (hT : ∀ i ∈ N, TauCeti.IsPLOn (T i) P) :
    TauCeti.IsPLOn (fun x => N.sup' hN fun i => T i x) P := by
  classical
  induction hN using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hT a (by simp)
  | cons a s ha hs ih =>
    simp only [Finset.sup'_cons hs]
    exact MW.LinearFrame.Cap.isPLOn_max (hT a (by simp)) (ih fun i hi => hT i (by simp [hi]))

/-- **Maxima of tangent functions.** A strongly convex function with Lipschitz derivative is a
limit of PL maps in the Lipschitz norm: the maximum of the tangent functions at the points of an
`h`-net differs from it by a function that is `O(h)` and Lipschitz with constant `O(h)`. -/
theorem IsTaylorConvexOn.isPLLimitOn {B : Set V} (hB : IsCompact B) {M : ℝ} {g : V → ℝ}
    {g' : V → V →L[ℝ] ℝ} (hg : IsTaylorConvexOn B M g g') (hM : 1 ≤ M) : IsPLLimitOn B g := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · intro ε _
    exact ⟨fun _ => 0, MW.LinearFrame.Cap.isPLOn_const 0 _, fun x hx => hx.elim⟩
  intro ε hε
  let h : ℝ := min 1 (ε / (2 * M * (M + 1)))
  have hh : 0 < h := lt_min one_pos (by positivity)
  have hh1 : h ≤ 1 := min_le_left _ _
  have hhε : M * (M + 1) * h * 2 ≤ ε := by
    have : h ≤ ε / (2 * M * (M + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨N₀, hN₀B, hN₀f, hN₀⟩ := finite_cover_balls_of_compact hB hh
  obtain ⟨N, rfl⟩ := hN₀f.exists_finset_coe
  have hN : N.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 (hN₀ hx)
    exact ⟨i, hi⟩
  let T : V → V → ℝ := fun i x => g i + g' i (x - i)
  let G : V → ℝ := fun x => N.sup' hN fun i => T i x
  have hG : TauCeti.IsPLOn G B := by
    refine isPLOn_finset_sup' hN fun i _ => ?_
    have : T i = fun x => (g i - g' i i) + g' i x := by
      ext x; simp only [T, map_sub]; ring
    rw [this]
    exact MW.LinearFrame.Cap.isPLOn_add (MW.LinearFrame.Cap.isPLOn_const _ _)
      (MW.LinearFrame.Cap.isPLOn_clm _ _)
  -- the maximum lies below `g`, and above `g - M h²`
  have hle : ∀ x ∈ B, G x ≤ g x := fun x hx =>
    Finset.sup'_le _ _ fun i hi => by
      have := hg.lower i (hN₀B hi) x hx
      simp only [T]; nlinarith [sq_nonneg ‖x - i‖]
  have hge : ∀ x ∈ B, g x - M * h ^ 2 ≤ G x := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hN₀ hx)
    rw [mem_ball_iff_norm] at hxi
    have h1 := hg.upper i (hN₀B hi) x hx
    have h2 : T i x ≤ G x := Finset.le_sup' (fun i => T i x) hi
    have h3 : ‖x - i‖ ^ 2 ≤ h ^ 2 := by gcongr
    simp only [T] at h2
    nlinarith
  -- an active tangent function belongs to a point that is close
  have hact : ∀ x ∈ B, ∃ i ∈ B, G x = T i x ∧ (∀ y, T i y ≤ G y) ∧ ‖x - i‖ ≤ M * h := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := N.exists_mem_eq_sup' hN fun i => T i x
    refine ⟨i, hN₀B hi, hxi, fun y => Finset.le_sup' (fun i => T i y) hi, ?_⟩
    have h1 := hg.lower i (hN₀B hi) x hx
    have h2 := hge x hx
    have h3 : G x = T i x := hxi
    simp only [T] at h3
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg h]
  have hlip : ∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≤ h → (G x - g x) - (G y - g y) ≤ ε * ‖x - y‖ := by
    intro x hx y hy hxy
    obtain ⟨i, hi, h1, h2, h3⟩ := hact x hx
    have h4 := h2 y
    have h5 := hg.lower y hy x hx
    have h6 : (G x - g x) - (G y - g y) ≤ (g' i - g' y) (x - y) := by
      simp only [T] at h1 h4
      have : (g' i - g' y) (x - y) = g' i (x - i) - g' i (y - i) - g' y (x - y) := by
        simp only [sub_apply, map_sub]; ring
      nlinarith [sq_nonneg ‖x - y‖]
    refine h6.trans ((le_abs_self _).trans ?_)
    refine ((g' i - g' y).le_opNorm (x - y)).trans ?_
    gcongr
    refine (hg.lip i hi y hy).trans ?_
    have h7 : ‖i - y‖ ≤ M * h + h := by
      calc ‖i - y‖ = ‖(x - y) - (x - i)‖ := by congr 1; abel
        _ ≤ ‖x - y‖ + ‖x - i‖ := norm_sub_le _ _
        _ ≤ M * h + h := by linarith
    calc M * ‖i - y‖ ≤ M * (M * h + h) := by gcongr
      _ ≤ ε := by nlinarith [mul_pos (mul_pos (by linarith : 0 < M) (by linarith : 0 < M + 1)) hh]
  have hMh : M * h ^ 2 * 2 ≤ ε * h := by
    have : M * h ≤ M * (M + 1) * h := by
      gcongr; nlinarith
    nlinarith
  refine ⟨G, hG, fun x hx => ⟨?_, fun y hy => ?_⟩⟩
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [hle x hx, hge x hx]
  · rcases le_total ‖x - y‖ h with hxy | hxy
    · rw [Real.norm_eq_abs, abs_le]
      have h1 := hlip x hx y hy hxy
      have h2 := hlip y hy x hx (by rwa [norm_sub_rev])
      rw [norm_sub_rev y x] at h2
      constructor <;> linarith
    · have : ε * h ≤ ε * ‖x - y‖ := by gcongr
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [hle x hx, hge x hx, hle y hy, hge y hy, sq_nonneg h]

/-! ### Approximation on compact polyhedra -/

/-- A `C²` function on Euclidean space is a limit of PL maps on every ball. -/
theorem isPLLimitOn_closedBall_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (R : ℝ) :
    IsPLLimitOn (closedBall (0 : E) R) f := by
  have hBc : IsCompact (closedBall (0 : E) R) := isCompact_closedBall _ _
  have hB : Convex ℝ (closedBall (0 : E) R) := convex_closedBall _ _
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, hK⟩ := hf1.contDiffOn.exists_lipschitzOnWith (s := closedBall (0 : E) R)
    one_ne_zero hB hBc
  have hK' : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R,
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x - y‖ := fun x hx y hy => by
    simpa [dist_eq_norm] using hK.dist_le_mul x hx y hy
  have hK0 : (0 : ℝ) ≤ K := K.2
  -- the second order remainder
  have hrem : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R,
      |f y - f x - fderiv ℝ f x (y - x)| ≤ K * ‖y - x‖ ^ 2 := by
    intro x hx y hy
    have := (hB.inter (convex_closedBall x ‖y - x‖)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := f) (f' := fderiv ℝ f) (φ := fderiv ℝ f x) (C := K * ‖y - x‖)
      (fun z _ => (hf.differentiable (by norm_num) z).hasFDerivAt.hasFDerivWithinAt)
      (fun z (hz : z ∈ closedBall (0 : E) R ∩ closedBall x ‖y - x‖) => (hK' z hz.1 x hx).trans (by
        gcongr
        simpa [dist_eq_norm] using hz.2))
      ⟨hx, mem_closedBall_self (norm_nonneg _)⟩ ⟨hy, by simp [dist_eq_norm]⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans_eq (by ring)
  have hsq : ∀ x y : E, ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x (y - x) + ‖y - x‖ ^ 2 := by
    intro x y
    have := norm_add_sq_real x (y - x)
    rwa [add_sub_cancel] at this
  have h1 : IsTaylorConvexOn (closedBall (0 : E) R) (3 * K + 2)
      (fun x => f x + (K + 1) * ‖x‖ ^ 2)
      (fun x => fderiv ℝ f x + (2 * (K + 1) : ℝ) • innerSL ℝ x) := by
    refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · have := abs_le.1 (hrem x hx y hy)
      have h2 := hsq x y
      simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [h2]; nlinarith [this.1]
    · have := abs_le.1 (hrem x hx y hy)
      have h2 := hsq x y
      simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [h2]; nlinarith [this.2, mul_nonneg hK0 (sq_nonneg ‖y - x‖), sq_nonneg ‖y - x‖]
    · have : fderiv ℝ f x + (2 * (K + 1) : ℝ) • innerSL ℝ x -
          (fderiv ℝ f y + (2 * (K + 1) : ℝ) • innerSL ℝ y) =
          (fderiv ℝ f x - fderiv ℝ f y) + (2 * (K + 1) : ℝ) • innerSL ℝ (x - y) := by
        rw [map_sub, smul_sub]; abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity)]
      nlinarith [hK' x hx y hy]
  have h2 : IsTaylorConvexOn (closedBall (0 : E) R) (3 * K + 2)
      (fun x => (K + 1) * ‖x‖ ^ 2) (fun x => (2 * (K + 1) : ℝ) • innerSL ℝ x) := by
    refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · have h2 := hsq x y
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [h2]; nlinarith [mul_nonneg hK0 (sq_nonneg ‖y - x‖)]
    · have h2 := hsq x y
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [h2]; nlinarith [mul_nonneg hK0 (sq_nonneg ‖y - x‖), sq_nonneg ‖y - x‖]
    · have : (2 * (K + 1) : ℝ) • innerSL ℝ x - (2 * (K + 1) : ℝ) • innerSL ℝ y =
          (2 * (K + 1) : ℝ) • innerSL ℝ (x - y) := by rw [map_sub, smul_sub]
      rw [this, norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity)]
      nlinarith [mul_nonneg hK0 (norm_nonneg (x - y)), norm_nonneg (x - y)]
  exact ((h1.isPLLimitOn hBc (by linarith)).sub (h2.isPLLimitOn hBc (by linarith))).congr
    fun x _ => by simp

/-- **`C²` maps are limits of PL maps** in the Lipschitz norm on compact polyhedra. -/
theorem isPLLimitOn_of_contDiff [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] {P : Set V}
    (hP : IsCompactPolyhedron P) {f : V → F} (hf : ContDiff ℝ 2 f) : IsPLLimitOn P f := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨R, hR⟩ := hP.isCompact.exists_bound_of_continuousOn e.continuous.continuousOn
  refine IsPLLimitOn.of_forall_dual fun φ => ?_
  refine ((isPLLimitOn_closedBall_of_contDiff ((φ.contDiff.comp hf).comp e.symm.contDiff)
    R).comp_isPLOn hP (MW.LinearFrame.Cap.isPLOn_clm (e : V →L[ℝ] _) P) fun x hx => ?_).congr
      fun x _ => ?_
  · simpa using hR x hx
  · simp

/-! ### Composition with smooth maps -/

/-- The difference of the increments of a `C¹` map with bounded and Lipschitz derivative on a
convex set. -/
theorem norm_sub_sub_sub_le {B : Set F} (hB : Convex ℝ B) {θ : F → F'} {θ' : F → F →L[ℝ] F'}
    (hθ : ∀ x, HasFDerivAt θ (θ' x) x) {M : ℝ} (hM : ∀ x ∈ B, ‖θ' x‖ ≤ M)
    (hL : ∀ x ∈ B, ∀ y ∈ B, ‖θ' x - θ' y‖ ≤ M * ‖x - y‖) (hM0 : 0 ≤ M) {a b c d : F} (ha : a ∈ B)
    (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) {δ r : ℝ} (h1 : ‖(a - b) - (c - d)‖ ≤ δ * r)
    (h2 : ‖a - c‖ ≤ r) (h3 : ‖b - d‖ ≤ r) (h4 : ‖c - d‖ ≤ δ) :
    ‖(θ a - θ b) - (θ c - θ d)‖ ≤ 2 * M * δ * r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h2
  let p : ℝ → F := fun s => b + s • (a - b)
  let q : ℝ → F := fun s => d + s • (c - d)
  have hder : ∀ (b v : F) (s : ℝ),
      HasDerivAt (fun s : ℝ => θ (b + s • v)) (θ' (b + s • v) v) s := by
    intro b v s
    have h : HasDerivAt (fun s : ℝ => b + s • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add b
    exact (hθ _).comp_hasDerivAt s h
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s => θ (p s) - θ (q s))
    (f' := fun s => θ' (p s) (a - b) - θ' (q s) (c - d)) (C := 2 * M * δ * r)
    (fun s _ => ((hder b (a - b) s).sub (hder d (c - d) s)).hasDerivWithinAt) (by
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
      have hp : p s ∈ B := by
        simpa [p, AffineMap.lineMap_apply, add_comm] using hB.lineMap_mem hb ha hs'
      have hq : q s ∈ B := by
        simpa [q, AffineMap.lineMap_apply, add_comm] using hB.lineMap_mem hd hc hs'
      have hpq : ‖p s - q s‖ ≤ r := by
        have : p s - q s = (1 - s) • (b - d) + s • (a - c) := by
          simp only [p, q]; module
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1,
          Real.norm_of_nonneg (by linarith [hs.2])]
        nlinarith [hs.1, hs.2]
      have hsplit : θ' (p s) (a - b) - θ' (q s) (c - d) =
          θ' (p s) ((a - b) - (c - d)) + (θ' (p s) - θ' (q s)) (c - d) := by
        rw [map_sub (θ' (p s)) (a - b) (c - d), sub_apply]; abel
      rw [hsplit]
      calc ‖θ' (p s) ((a - b) - (c - d)) + (θ' (p s) - θ' (q s)) (c - d)‖
          ≤ M * (δ * r) + (M * r) * δ := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hM _ hp)
            · exact (ContinuousLinearMap.le_opNorm _ _).trans (by
                gcongr
                exact (hL _ hp _ hq).trans (by gcongr))
        _ = 2 * M * δ * r := by ring)
  have e1 : p 1 = a := by simp [p]
  have e2 : q 1 = c := by simp [q]
  have e3 : p 0 = b := by simp [p]
  have e4 : q 0 = d := by simp [q]
  simp only [e1, e2, e3, e4] at key
  convert key using 2
  abel

omit [NormedSpace ℝ V] in
/-- If `θ` is `C²` and `u` is bounded and Lipschitz on `P`, then `θ (u + w) - θ u` is small on `P`
when `w` is, with a factor that does not depend on `w`. -/
theorem exists_smallOn_comp_add_sub [FiniteDimensional ℝ F] {θ : F → F'} (hθ : ContDiff ℝ 2 θ)
    {P : Set V} {u : V → F} {C : ℝ} (hu : SmallOn P C u) :
    ∃ M > 0, ∀ (w : V → F) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → SmallOn P δ w →
      SmallOn P (M * δ) fun x => θ (u x + w x) - θ (u x) := by
  have hθ1 : ContDiff ℝ 1 (fderiv ℝ θ) := hθ.fderiv_right (m := 1) (by norm_num)
  let B : Set F := closedBall 0 (|C| + 1)
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hB : Convex ℝ B := convex_closedBall _ _
  obtain ⟨M₁, hM₁⟩ := hBc.exists_bound_of_continuousOn hθ1.continuous.continuousOn
  obtain ⟨K, hK⟩ := hθ1.contDiffOn.exists_lipschitzOnWith (s := B) one_ne_zero hB hBc
  let M : ℝ := max M₁ K + 1
  have hKM : (K : ℝ) ≤ M := (le_max_right M₁ (K : ℝ)).trans (by simp only [M]; linarith)
  have hM₁M : M₁ ≤ M := (le_max_left M₁ (K : ℝ)).trans (by simp only [M]; linarith)
  have hM : 0 < M := by
    have : (0 : ℝ) ≤ K := K.2
    have := le_max_right M₁ (K : ℝ)
    simp only [M]; linarith
  have hd : ∀ x, HasFDerivAt θ (fderiv ℝ θ x) x := fun x =>
    (hθ.differentiable (by norm_num) x).hasFDerivAt
  have hCC : C ≤ |C| := le_abs_self C
  refine ⟨2 * M * (|C| + 1), by positivity, fun w δ hδ0 hδ1 hw x hx => ?_⟩
  have hux : ∀ x ∈ P, u x ∈ B := fun x hx => by
    rw [mem_closedBall_zero_iff]; linarith [(hu x hx).1]
  have huw : ∀ x ∈ P, u x + w x ∈ B := fun x hx => by
    rw [mem_closedBall_zero_iff]
    linarith [(hu x hx).1, (hw x hx).1, norm_add_le (u x) (w x)]
  have hC0 : 0 ≤ |C| := abs_nonneg C
  constructor
  · have := hB.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := θ)
      (fun y _ => (hd y).hasFDerivWithinAt) (fun y hy => (hM₁ y hy).trans hM₁M)
      (hux x hx) (huw x hx)
    rw [add_sub_cancel_left] at this
    calc _ ≤ M * ‖w x‖ := this
      _ ≤ M * δ := by gcongr; exact (hw x hx).1
      _ ≤ 2 * M * (|C| + 1) * δ := by
        have h1 := mul_nonneg hM.le hδ0
        have h2 := mul_nonneg h1 hC0
        nlinarith
  · intro y hy
    have h1 := (hw x hx).2 y hy
    have h2 := (hu x hx).2 y hy
    have hn : 0 ≤ ‖x - y‖ := norm_nonneg _
    have h2' : ‖u x - u y‖ ≤ |C| * ‖x - y‖ := h2.trans (by gcongr)
    have := norm_sub_sub_sub_le hB hd (fun y hy => (hM₁ y hy).trans hM₁M)
      (fun y hy z hz => by
        have := hK.dist_le_mul y hy z hz
        rw [dist_eq_norm, dist_eq_norm] at this
        exact this.trans (by gcongr)) hM.le (huw x hx) (hux x hx) (huw y hy) (hux y hy)
      (δ := δ) (r := (|C| + 1) * ‖x - y‖) (by
        rw [add_sub_cancel_left, add_sub_cancel_left]
        refine h1.trans ?_
        gcongr
        nlinarith) (by
        rw [add_sub_add_comm]
        refine (norm_add_le _ _).trans ?_
        nlinarith) (h2'.trans (by gcongr; linarith)) (by
        rw [add_sub_cancel_left]; exact (hw y hy).1)
    exact this.trans_eq (by ring)

/-- **Smooth maps preserve limits of PL maps** in the Lipschitz norm. -/
theorem IsPLLimitOn.contDiff_comp [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ F'] {P : Set V} (hP : IsCompactPolyhedron P) {u : V → F}
    (hu : IsPLLimitOn P u) {θ : F → F'}
    (hθ : ContDiff ℝ 2 θ) : IsPLLimitOn P fun x => θ (u x) := by
  obtain ⟨C, -, hC⟩ := hu.exists_smallOn hP
  obtain ⟨M, hM, hsmall⟩ := exists_smallOn_comp_add_sub hθ hC
  refine IsPLLimitOn.of_forall_near fun ε hε => ?_
  have hδ : 0 < min 1 (ε / M) := lt_min one_pos (by positivity)
  obtain ⟨s, hs, hsu⟩ := hu _ hδ
  refine ⟨fun x => θ (s x), ?_, ((hsmall _ _ hδ.le (min_le_left _ _) hsu).mono ?_).congr
    fun x _ => ?_⟩
  · exact (isPLLimitOn_of_contDiff (hP.image hs) hθ).comp_isPLOn hP hs
      (mapsTo_image s P)
  · calc M * min 1 (ε / M) ≤ M * (ε / M) := by gcongr; exact min_le_right _ _
      _ = ε := mul_div_cancel₀ _ hM.ne'
  · simp only [add_sub_cancel]

/-- Products of real limits of PL maps are limits of PL maps. -/
theorem IsPLLimitOn.mul [FiniteDimensional ℝ V] {P : Set V} (hP : IsCompactPolyhedron P)
    {u v : V → ℝ} (hu : IsPLLimitOn P u) (hv : IsPLLimitOn P v) :
    IsPLLimitOn P fun x => u x * v x :=
  (hu.prodMk hv).contDiff_comp hP (θ := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop)

end TopComb.EquivariantTriangulation
