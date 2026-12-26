module

public import TopComb.CarnotCaratheodory.Manifold
import TopComb.CarnotCaratheodory.SmoothPaths
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Smooth admissible paths on manifolds

Let `V i` be a family of vector fields of class `C^n`, `n ≥ 2`, on a connected smooth manifold `M`
of finite dimension without boundary, and let the values of the iterated Lie brackets span the
tangent space at each point. Then any two points of `M` are joined by a path `γ` of class `C^n` with
`γ' = Σ uᵢ Vᵢ(γ)` for controls `u i` of class `C^∞` (`mjoinedByControls_of_isMBracketGenerating`).

For a distribution `H`, that is, a linear subspace `H x` of each tangent space, the theorem applies
to the family of all smooth fields with values in `H`: if their iterated brackets span the tangent
spaces, then any two points are joined by a smooth path with `γ'(t) ∈ H (γ t)`
(`exists_contMDiff_horizontal`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.2,
  Exercises 5.4.7 and 5.4.9.
-/

@[expose] public section

open Set Filter VectorField Manifold
open scoped Topology ContDiff

namespace TopComb.CarnotCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}

variable (I) in
/-- The points `x` and `y` of the manifold are **joined by a path with smooth controls**: there are
a path `γ` of class `C^n` and controls `u i` of class `C^∞`, which are zero for all `i` outside a
finite set `J`, with `γ' = Σ uᵢ Vᵢ(γ)`. The path is `x` near `(-∞, 0]` and `y` near `[1, ∞)`. -/
def MJoinedByControls (n : ℕ∞) (V : ι → (x : M) → TangentSpace I x) (x y : M) : Prop :=
  ∃ (γ : ℝ → M) (J : Finset ι) (u : ι → ℝ → ℝ), ContMDiff 𝓘(ℝ, ℝ) I n γ ∧
    (∀ i, ContDiff ℝ ∞ (u i)) ∧ (∀ i ∉ J, u i = 0) ∧
    (∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ i ∈ J, u i t • V i (γ t)))) ∧
    ∃ η > 0, (∀ t ≤ η, γ t = x ∧ ∀ i, u i t = 0) ∧ ∀ t ≥ 1 - η, γ t = y ∧ ∀ i, u i t = 0

/-- The chain rule for a path in a manifold and a change of the parameter. -/
theorem hasMFDerivAt_comp_param {γ : ℝ → M} {f : ℝ → ℝ} {t α : ℝ} {v : TangentSpace I (γ (f t))}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) I γ (f t) ((1 : ℝ →L[ℝ] ℝ).smulRight v)) (hf : HasDerivAt f α t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => γ (f s)) t ((1 : ℝ →L[ℝ] ℝ).smulRight (α • v)) := by
  refine (h.comp t hf.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
  ext
  have key (W : Type _) [AddCommGroup W] [Module ℝ W] (v : W) :
      ((1 : ℝ) • α) • v = (1 : ℝ) • α • v := by simp
  exact key _ v

/-- If two paths agree near `t`, then the equation `γ' = Σ cᵢ Vᵢ(γ)` at `t` holds for both. -/
theorem hasMFDerivAt_sum_congr {V : ι → (x : M) → TangentSpace I x} {γ δ : ℝ → M} {t : ℝ}
    {J J' : Finset ι} {c c' : ι → ℝ} (h : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ i ∈ J, c i • V i (γ t)))) (e : δ =ᶠ[𝓝 t] γ)
    (hc : ∀ w : ι → E, ∑ i ∈ J, c i • w i = ∑ i ∈ J', c' i • w i) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I δ t ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ i ∈ J', c' i • V i (δ t))) := by
  let Φ : M → (ℝ →L[ℝ] E) := fun q =>
    (1 : ℝ →L[ℝ] ℝ).smulRight (∑ i ∈ J', c' i • (V i q : E))
  have h1 : (((1 : ℝ →L[ℝ] ℝ).smulRight (∑ i ∈ J, c i • V i (γ t))) : ℝ →L[ℝ] E) = Φ (δ t) := by
    rw [e.self_of_nhds]
    exact congrArg (fun w : E => (1 : ℝ →L[ℝ] ℝ).smulRight w) (hc fun i => V i (γ t))
  exact (h.congr_of_eventuallyEq e).congr_mfderiv h1

variable {n : ℕ∞} {V : ι → (x : M) → TangentSpace I x} {x y z : M}

theorem MJoinedByControls.refl (n : ℕ∞) (V : ι → (x : M) → TangentSpace I x) (x : M) :
    MJoinedByControls I n V x x := by
  refine ⟨fun _ => x, ∅, fun _ _ => 0, contMDiff_const, fun _ => contDiff_const, fun _ _ => rfl,
    fun t => (hasMFDerivAt_const x t).congr_mfderiv ?_, 1, one_pos, by simp, by simp⟩
  rw [Finset.sum_empty]
  exact (ContinuousLinearMap.smulRight_zero (1 : ℝ →L[ℝ] ℝ)).symm

theorem MJoinedByControls.symm (h : MJoinedByControls I n V x y) : MJoinedByControls I n V y x := by
  obtain ⟨γ, J, u, h1, h2, h3, h5, η, hη, h6, h7⟩ := h
  refine ⟨fun t => γ (1 - t), J, fun i t => -u i (1 - t),
    h1.comp (contMDiff_iff_contDiff.2 (by fun_prop)),
    fun i => ((h2 i).comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 1 - t)).neg, fun i hi => ?_,
    fun t => ?_, η, hη, fun t ht => ?_, fun t ht => ?_⟩
  · ext t
    simp [h3 i hi]
  · have h8 := hasMFDerivAt_comp_param (h5 (1 - t)) ((hasDerivAt_id t).const_sub 1)
    refine h8.congr_mfderiv ?_
    congr 1
    simp [Finset.sum_neg_distrib, neg_smul]
  · obtain ⟨h8, h9⟩ := h7 (1 - t) (by linarith)
    exact ⟨h8, fun i => by simp [h9]⟩
  · obtain ⟨h8, h9⟩ := h6 (1 - t) (by linarith)
    exact ⟨h8, fun i => by simp [h9]⟩

theorem MJoinedByControls.trans (h : MJoinedByControls I n V x y)
    (h' : MJoinedByControls I n V y z) : MJoinedByControls I n V x z := by
  classical
  obtain ⟨γ, J, u, h1, h2, h3, h5, η, hη, h6, h7⟩ := h
  obtain ⟨γ', J', u', h1', h2', h3', h5', η', hη', h6', h7'⟩ := h'
  let σ : ℝ → M := fun t => if t ≤ 1 / 2 then γ (2 * t) else γ' (2 * t - 1)
  -- Near each time `σ` agrees with one of the two paths, and the other control is `0`.
  have hσ1 (t : ℝ) (ht : t < 1 / 2) : σ =ᶠ[𝓝 t] fun t => γ (2 * t) := by
    filter_upwards [Iio_mem_nhds ht] with s hs using ite_eq_left (mem_Iio.1 hs).le
  have hσ2 (t : ℝ) (ht : 1 / 2 ≤ t) : σ =ᶠ[𝓝 t] fun t => γ' (2 * t - 1) := by
    filter_upwards [Ioi_mem_nhds (show 1 / 2 - η / 2 < t by linarith)] with s hs
    rw [mem_Ioi] at hs
    by_cases hs' : s ≤ 1 / 2
    · simp only [σ, ite_eq_left hs']
      rw [(h7 _ (by linarith)).1, (h6' _ (by linarith)).1]
    · exact ite_eq_right hs'
  have e1 (t : ℝ) : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have s1 (t : ℝ) (w : ι → E) :
      ∑ i ∈ J ∪ J', u i (2 * t) • w i = ∑ i ∈ J, u i (2 * t) • w i :=
    (Finset.sum_subset Finset.subset_union_left fun i _ hi => by simp [h3 i hi]).symm
  have s2 (t : ℝ) (w : ι → E) :
      ∑ i ∈ J ∪ J', u' i (2 * t - 1) • w i = ∑ i ∈ J', u' i (2 * t - 1) • w i :=
    (Finset.sum_subset Finset.subset_union_right fun i _ hi => by simp [h3' i hi]).symm
  refine ⟨σ, J ∪ J', fun i t => 2 * u i (2 * t) + 2 * u' i (2 * t - 1), fun t => ?_, fun i => ?_,
    fun i hi => ?_, fun t => ?_, min (min (η / 2) (η' / 2)) (1 / 4), by positivity,
    fun t ht => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge t (1 / 2) with ht | ht
    · exact ((h1.comp (contMDiff_iff_contDiff.2 (by fun_prop))).contMDiffAt).congr_of_eventuallyEq
        (hσ1 t ht)
    · exact ((h1'.comp (contMDiff_iff_contDiff.2 (by fun_prop))).contMDiffAt).congr_of_eventuallyEq
        (hσ2 t ht)
  · exact (contDiff_const.mul ((h2 i).comp (by fun_prop))).add
      (contDiff_const.mul ((h2' i).comp (by fun_prop)))
  · rw [Finset.mem_union, not_or] at hi
    ext t
    simp [h3 i hi.1, h3' i hi.2]
  · rcases lt_or_ge t (1 / 2) with ht | ht
    · have h8 := hasMFDerivAt_comp_param (h5 (2 * t)) (e1 t)
      rw [Finset.smul_sum] at h8
      simp only [smul_smul] at h8
      refine hasMFDerivAt_sum_congr (c := fun i => 2 * u i (2 * t)) h8 (hσ1 t ht) fun w => ?_
      simp only [(h6' (2 * t - 1) (by linarith)).2, mul_zero, add_zero, mul_smul,
        ← Finset.smul_sum, s1]
    · have h8 := hasMFDerivAt_comp_param (f := fun t => 2 * t - 1) (h5' (2 * t - 1))
        ((e1 t).sub_const 1)
      rw [Finset.smul_sum] at h8
      simp only [smul_smul] at h8
      refine hasMFDerivAt_sum_congr (c := fun i => 2 * u' i (2 * t - 1)) h8 (hσ2 t ht) fun w => ?_
      simp only [(h7 (2 * t) (by linarith)).2, mul_zero, zero_add, mul_smul,
        ← Finset.smul_sum, s2]
  · obtain ⟨⟨ht1, -⟩, ht3⟩ := le_min_iff.1 ht |>.imp_left le_min_iff.1
    obtain ⟨a1, a2⟩ := h6 (2 * t) (by linarith)
    obtain ⟨b1, b2⟩ := h6' (2 * t - 1) (by linarith)
    exact ⟨(ite_eq_left (by linarith)).trans a1, fun i => by simp [a2 i, b2 i]⟩
  · obtain ⟨⟨-, ht2⟩, ht3⟩ := le_min_iff.1 (sub_le_comm.1 ht) |>.imp_left le_min_iff.1
    obtain ⟨a1, a2⟩ := h7 (2 * t) (by linarith)
    obtain ⟨b1, b2⟩ := h7' (2 * t - 1) (by linarith)
    exact ⟨(ite_eq_right (by linarith)).trans b1, fun i => by simp [a2 i, b2 i]⟩

/-- The ends of an integral curve of one of the fields in the domain of a chart are joined by a path
with smooth controls. -/
theorem mjoinedByControls_of_integralCurve [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M]
    {i : ι} (hV : CMDiff n (T% (V i))) {γ : ℝ → M} {τ : ℝ} (x : M)
    (h : ∀ s ∈ uIcc 0 τ, HasMFDerivAt 𝓘(ℝ, ℝ) I γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (V i (γ s))) ∧
      γ s ∈ (extChartAt I x).source) : MJoinedByControls I n V (γ 0) (γ τ) := by
  set φ := extChartAt I x
  have hT : IsOpen φ.target := isOpen_extChartAt_target x
  -- The field and the curve in the chart.
  let W : ι → E → E := fun j z => chartVector I x (φ.symm z) (V j (φ.symm z))
  have h1 : JoinedByControls n W φ.target ((φ ∘ γ) 0) ((φ ∘ γ) τ) := by
    refine joinedByControls_of_integralCurve hT (i := i) (contDiffOn_chartVector hV x)
      fun s hs => ?_
    obtain ⟨h2, h3⟩ := h s hs
    have h4 := deriv_extChartAt_comp h2.mdifferentiableAt h3
    have h5 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (φ ∘ γ) s :=
      (mdifferentiableAt_extChartAt (by simpa [φ] using h3)).comp s h2.mdifferentiableAt
    rw [velocity_of_hasMFDerivAt h2] at h4
    refine ⟨?_, φ.map_source h3⟩
    have h6 := h5.differentiableAt.hasDerivAt
    rw [h4] at h6
    simp only [W, Function.comp_apply]
    rwa [φ.left_inv h3]
  obtain ⟨c, J, u, c1, c2, c3, c4, c5, η, hη, c6, c7⟩ := h1
  have hs0 := φ.left_inv (h 0 left_mem_uIcc).2
  have hsτ := φ.left_inv (h τ right_mem_uIcc).2
  refine ⟨φ.symm ∘ c, J, u, fun t => ?_, c2, c3, fun t => ?_, η, hη,
    fun t ht => ⟨(congrArg φ.symm (c6 t ht).1).trans hs0, (c6 t ht).2⟩,
    fun t ht => ⟨(congrArg φ.symm (c7 t ht).1).trans hsτ, (c7 t ht).2⟩⟩
  · exact (((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt (hT.mem_nhds (c4 t))).of_le
      (by simp)).comp t (contMDiff_iff_contDiff.2 c1).contMDiffAt
  · have h2 : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (c t) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt (hT.mem_nhds (c4 t))).mdifferentiableAt
        (by simp)
    refine (h2.hasMFDerivAt.comp t (c5 t).hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
    have h3 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) (c4 t)
    rw [I.range_eq_univ, mfderivWithin_univ] at h3
    have h4 (j : ι) : mfderiv 𝓘(ℝ, E) I φ.symm (c t) (W j (c t)) = V j (φ.symm (c t)) :=
      DFunLike.congr_fun h3 (V j (φ.symm (c t)))
    let L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I φ.symm (c t)
    have h5 : L (∑ j ∈ J, u j t • W j (c t)) = ∑ j ∈ J, u j t • (V j (φ.symm (c t)) : E) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => (map_smul L _ _).trans (congrArg (u j t • ·) (h4 j))
    have h6 (v w : E) (h : L v = w) : L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) =
        (1 : ℝ →L[ℝ] ℝ).smulRight w := by
      ext
      simp [h]
    exact h6 _ _ h5

/-- **The theorem of Chow and Rashevsky on manifolds with smooth controls** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Section 5.4.2, Exercises 5.4.7 and 5.4.9). Let `M`
be a connected smooth manifold of finite dimension without boundary, and let the values of the
iterated Lie brackets of the fields `V i` of class `C^n`, `n ≥ 2`, span the tangent space at each
point. Then any two points of `M` are joined by a path `γ` of class `C^n` with `γ' = Σ uᵢ Vᵢ(γ)` for
controls `u i` of class `C^∞`. -/
theorem mjoinedByControls_of_isMBracketGenerating [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [PreconnectedSpace M] (hn : 2 ≤ n) (hV : ∀ i, CMDiff n (T% (V i)))
    (hspan : IsMBracketGenerating I V) (x y : M) : MJoinedByControls I n V x y := by
  classical
  have := FiniteDimensional.completeSpace ℝ E
  -- The function `d` is `0` for joined points and `1` otherwise.
  let d : M → M → ENNReal := fun x y => if MJoinedByControls I n V x y then 0 else 1
  have hd (x y : M) : d x y < 1 ↔ MJoinedByControls I n V x y := by
    by_cases h : MJoinedByControls I n V x y <;> simp [d, h]
  have hopen (p : M) : ∀ᶠ q in 𝓝 p, MJoinedByControls I n V p q := by
    refine (eventually_lt_of_isMBracketGenerating (d := d) (fun x y z => ?_) (fun x y => ?_)
      (fun x => ?_) (fun i => (hV i).of_le (WithTop.coe_le_coe.2 hn)) hspan
      (fun i a ε hε => ?_) p one_pos).mono fun q hq => (hd p q).1 hq
    · by_cases h1 : MJoinedByControls I n V x y
      · by_cases h2 : MJoinedByControls I n V y z
        · simp [d, h1.trans h2]
        · simp only [d, h1, h2, ite_true, ite_false, zero_add]
          split_ifs <;> simp
      · simp only [d, h1, ite_false]
        refine le_trans ?_ le_self_add
        split_ifs <;> simp
    · by_cases h1 : MJoinedByControls I n V x y
      · simp [d, h1, h1.symm]
      · have h2 : ¬MJoinedByControls I n V y x := fun h => h1 h.symm
        simp [d, h1, h2]
    · simp [d, MJoinedByControls.refl n V x]
    · refine ⟨_, extChartAt_source_mem_nhds (I := I) a, 1, one_pos, fun γ t _ hγ => ?_⟩
      have := mjoinedByControls_of_integralCurve (hV i) a hγ
      simpa [d, this] using hε
  -- The points that are joined to `x` form an open and closed set.
  have hclopen : IsClopen {q : M | MJoinedByControls I n V x q} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro q hq
      filter_upwards [hopen q] with q' hq' h
      exact hq (h.trans hq'.symm)
    · rw [isOpen_iff_mem_nhds]
      intro q hq
      filter_upwards [hopen q] with q' hq' using hq.trans hq'
  exact (hclopen.eq_univ ⟨x, MJoinedByControls.refl n V x⟩).ge (mem_univ y)

/-- **The theorem of Chow and Rashevsky for distributions on manifolds** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Section 5.4.2). Let `H x` be a linear subspace of
the tangent space at each point `x` of the connected smooth manifold `M`. If the iterated Lie
brackets of the smooth fields with values in `H` span the tangent space at each point, then any two
points of `M` are joined by a smooth path with `γ'(t) ∈ H (γ t)`. -/
theorem exists_contMDiff_horizontal [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [PreconnectedSpace M] {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hspan : IsMBracketGenerating I
      fun X : {X : (x : M) → TangentSpace I x // CMDiff ∞ (T% X) ∧ ∀ x, X x ∈ D x} => X.1)
    (x y : M) : ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ (∀ t ≤ 0, γ t = x) ∧ (∀ t ≥ 1, γ t = y) ∧
      ∀ t, velocity I γ t ∈ D (γ t) := by
  obtain ⟨γ, J, u, h1, -, -, h5, η, hη, h6, h7⟩ :=
    mjoinedByControls_of_isMBracketGenerating (n := ⊤) le_top (fun X => X.2.1) hspan x y
  refine ⟨γ, h1, fun t ht => (h6 t (ht.trans hη.le)).1, fun t ht => (h7 t (by linarith)).1,
    fun t => ?_⟩
  rw [velocity_of_hasMFDerivAt (h5 t)]
  exact Submodule.sum_mem _ fun X _ => Submodule.smul_mem _ _ (X.2.2 _)

end TopComb.CarnotCaratheodory
