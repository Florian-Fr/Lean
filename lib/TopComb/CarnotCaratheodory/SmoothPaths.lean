module

public import TopComb.CarnotCaratheodory.FinslerOn
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Smooth admissible paths

Let `V i` be a family of vector fields on an open subset `Ω` of a finite-dimensional space `E` whose
iterated brackets span `E` at each point. If `Ω` is connected, then any two points of `Ω` are joined
by a path `γ` with `γ' = Σ uᵢ Vᵢ(γ)`, where `γ` is as smooth as the fields and the controls `uᵢ` are
of class `C^∞` (`joinedByControls_of_isBracketGenerating`). In particular the paths of the theorem
of Chow and Rashevsky need no corners.

The path is defined on the real line, runs from `x` to `y` for the parameters in `[0, 1]`, and is
constant near the parameters outside `(0, 1)` (`JoinedByControls`). So two such paths can be
concatenated without loss of smoothness.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Theorem 5.4.6,
  Exercises 5.4.7 and 5.4.9.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace TopComb.CarnotCaratheodory

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points `x` and `y` are **joined in `Ω` by a path with smooth controls**: there are a path
`γ` of class `C^n` in `Ω` and controls `u i` of class `C^∞`, which are zero for all `i` outside a
finite set `J`, with `γ' = Σ uᵢ Vᵢ(γ)`. The path is `x` near `(-∞, 0]` and `y` near `[1, ∞)`. -/
def JoinedByControls (n : ℕ∞) (V : ι → E → E) (Ω : Set E) (x y : E) : Prop :=
  ∃ (γ : ℝ → E) (J : Finset ι) (u : ι → ℝ → ℝ), ContDiff ℝ n γ ∧ (∀ i, ContDiff ℝ ∞ (u i)) ∧
    (∀ i ∉ J, u i = 0) ∧ (∀ t, γ t ∈ Ω) ∧
    (∀ t, HasDerivAt γ (∑ i ∈ J, u i t • V i (γ t)) t) ∧
    ∃ η > 0, (∀ t ≤ η, γ t = x ∧ ∀ i, u i t = 0) ∧ ∀ t ≥ 1 - η, γ t = y ∧ ∀ i, u i t = 0

variable {n : ℕ∞} {V : ι → E → E} {Ω : Set E} {x y z : E}

/-- The two ends of the path belong to the set. -/
theorem JoinedByControls.mem (h : JoinedByControls n V Ω x y) : x ∈ Ω ∧ y ∈ Ω := by
  obtain ⟨γ, J, u, -, -, -, h4, -, η, hη, h6, h7⟩ := h
  exact ⟨(h6 0 hη.le).1 ▸ h4 0, (h7 1 (by linarith)).1 ▸ h4 1⟩

theorem JoinedByControls.refl (n : ℕ∞) (V : ι → E → E) (hx : x ∈ Ω) :
    JoinedByControls n V Ω x x :=
  ⟨fun _ => x, ∅, fun _ _ => 0, contDiff_const, fun _ => contDiff_const, fun _ _ => rfl,
    fun _ => hx, fun t => by simpa using hasDerivAt_const t x, 1, one_pos, by simp, by simp⟩

theorem JoinedByControls.symm (h : JoinedByControls n V Ω x y) : JoinedByControls n V Ω y x := by
  obtain ⟨γ, J, u, h1, h2, h3, h4, h5, η, hη, h6, h7⟩ := h
  refine ⟨fun t => γ (1 - t), J, fun i t => -u i (1 - t), h1.comp (by fun_prop),
    fun i => ((h2 i).comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 1 - t)).neg, fun i hi => ?_,
    fun t => h4 _, fun t => ?_, η, hη, fun t ht => ?_, fun t ht => ?_⟩
  · ext t
    simp [h3 i hi]
  · have h8 := (h5 (1 - t)).scomp t ((hasDerivAt_id t).const_sub 1)
    simpa [Finset.sum_neg_distrib, neg_smul, Function.comp_def] using h8
  · obtain ⟨h8, h9⟩ := h7 (1 - t) (by linarith)
    exact ⟨h8, fun i => by simp [h9]⟩
  · obtain ⟨h8, h9⟩ := h6 (1 - t) (by linarith)
    exact ⟨h8, fun i => by simp [h9]⟩

theorem JoinedByControls.trans (h : JoinedByControls n V Ω x y) (h' : JoinedByControls n V Ω y z) :
    JoinedByControls n V Ω x z := by
  classical
  obtain ⟨γ, J, u, h1, h2, h3, h4, h5, η, hη, h6, h7⟩ := h
  obtain ⟨γ', J', u', h1', h2', h3', h4', h5', η', hη', h6', h7'⟩ := h'
  -- For each `t` one of the two paths is at the point `y` with the control `0`.
  have hcase (t : ℝ) : (γ (2 * t) = y ∧ ∀ i, u i (2 * t) = 0) ∨
      (γ' (2 * t - 1) = y ∧ ∀ i, u' i (2 * t - 1) = 0) := by
    rcases le_total t (1 / 2) with ht | ht
    · exact .inr (h6' _ (by linarith))
    · exact .inl (h7 _ (by linarith))
  refine ⟨fun t => γ (2 * t) + γ' (2 * t - 1) - y, J ∪ J',
    fun i t => 2 * u i (2 * t) + 2 * u' i (2 * t - 1), ?_, fun i => ?_, fun i hi => ?_, fun t => ?_,
    fun t => ?_, min (min (η / 2) (η' / 2)) (1 / 2), by positivity, fun t ht => ?_, fun t ht => ?_⟩
  · exact ((h1.comp (by fun_prop)).add (h1'.comp (by fun_prop))).sub contDiff_const
  · exact (contDiff_const.mul ((h2 i).comp (by fun_prop))).add
      (contDiff_const.mul ((h2' i).comp (by fun_prop)))
  · rw [Finset.mem_union, not_or] at hi
    ext t
    simp [h3 i hi.1, h3' i hi.2]
  · rcases hcase t with h | h
    · simpa [h.1] using h4' (2 * t - 1)
    · simpa [h.1] using h4 (2 * t)
  · have e1 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have h8 := (((h5 (2 * t)).scomp t e1).add
      ((h5' (2 * t - 1)).scomp t (e1.sub_const 1))).sub_const
      (y : E)
    refine h8.congr_deriv ?_
    have s1 (w : ι → E) : ∑ i ∈ J ∪ J', u i (2 * t) • w i = ∑ i ∈ J, u i (2 * t) • w i :=
      (Finset.sum_subset Finset.subset_union_left fun i _ hi => by simp [h3 i hi]).symm
    have s2 (w : ι → E) : ∑ i ∈ J ∪ J', u' i (2 * t - 1) • w i =
        ∑ i ∈ J', u' i (2 * t - 1) • w i :=
      (Finset.sum_subset Finset.subset_union_right fun i _ hi => by simp [h3' i hi]).symm
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, s1, s2]
    rcases hcase t with h | h
    · simp [h.1, h.2]
    · simp [h.1, h.2]
  · obtain ⟨⟨ht1, -⟩, ht3⟩ := le_min_iff.1 ht |>.imp_left le_min_iff.1
    obtain ⟨a1, a2⟩ := h6 (2 * t) (by linarith)
    obtain ⟨b1, b2⟩ := h6' (2 * t - 1) (by linarith)
    exact ⟨by simp [a1, b1], fun i => by simp [a2 i, b2 i]⟩
  · obtain ⟨⟨-, ht2⟩, ht3⟩ := le_min_iff.1 (sub_le_comm.1 ht) |>.imp_left le_min_iff.1
    obtain ⟨a1, a2⟩ := h7 (2 * t) (by linarith)
    obtain ⟨b1, b2⟩ := h7' (2 * t - 1) (by linarith)
    exact ⟨by simp [a1, b1], fun i => by simp [a2 i, b2 i]⟩

/-- A path with `c' = w v(c)` for a smooth function `w` and a field `v` of class `C^n` is of
class `C^n`. -/
theorem contDiff_of_hasDerivAt_smul (hΩ : IsOpen Ω) {v : E → E} (hv : ContDiffOn ℝ n v Ω)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) {c : ℝ → E} (hcΩ : ∀ t, c t ∈ Ω)
    (hc : ∀ t, HasDerivAt c (w t • v (c t)) t) : ContDiff ℝ n c := by
  have key : ∀ m : ℕ, (m : ℕ∞) ≤ n → ContDiff ℝ m c := by
    intro m
    induction m with
    | zero =>
      exact fun _ => contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hc t).continuousAt)
    | succ m ih =>
      intro hm
      have h1 := ih (le_trans (by exact_mod_cast m.le_succ) hm)
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hc t).differentiableAt, by simp, ?_⟩
      rw [show deriv c = fun t => w t • v (c t) from funext fun t => (hc t).deriv]
      refine (hw.of_le (by simp)).smul (contDiff_iff_contDiffAt.2 fun t => ?_)
      exact ((hv.contDiffAt (hΩ.mem_nhds (hcΩ t))).of_le (by
        exact_mod_cast le_trans (by exact_mod_cast m.le_succ) hm)).comp t h1.contDiffAt
  rcases eq_or_ne n ⊤ with rfl | hn
  · exact contDiff_infty.2 fun m => key m le_top
  · lift n to ℕ using hn
    exact key n le_rfl

/-- The ends of an integral curve of one of the fields are joined by a path with smooth controls:
change the parameter by a smooth function that is constant near `(-∞, 0]` and `[1, ∞)`. -/
theorem joinedByControls_of_integralCurve (hΩ : IsOpen Ω) {i : ι} (hv : ContDiffOn ℝ n (V i) Ω)
    {γ : ℝ → E} {τ : ℝ} (h : ∀ s ∈ uIcc 0 τ, HasDerivAt γ (V i (γ s)) s ∧ γ s ∈ Ω) :
    JoinedByControls n V Ω (γ 0) (γ τ) := by
  classical
  -- The function `σ` is `0` for `t ≤ 1/3` and `1` for `t ≥ 2/3`.
  let σ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hσ0 (t : ℝ) (ht : t ≤ 1 / 3) : σ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hσ1 (t : ℝ) (ht : 2 / 3 ≤ t) : σ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hmem (t : ℝ) : τ * σ t ∈ uIcc 0 τ := by
    have h0 : 0 ≤ σ t := Real.smoothTransition.nonneg _
    have h1 : σ t ≤ 1 := Real.smoothTransition.le_one _
    rcases le_total 0 τ with hτ | hτ
    · rw [uIcc_of_le hτ]
      exact ⟨by positivity, by nlinarith⟩
    · rw [uIcc_of_ge hτ]
      exact ⟨by nlinarith, by nlinarith⟩
  have hw : ContDiff ℝ ∞ fun t => τ * deriv σ t :=
    contDiff_const.mul (contDiff_infty_iff_deriv.1 hσ).2
  have hdσ (t : ℝ) : HasDerivAt σ (deriv σ t) t :=
    (hσ.differentiable (by simp) t).hasDerivAt
  have hd (t : ℝ) : HasDerivAt (fun t => γ (τ * σ t)) ((τ * deriv σ t) • V i (γ (τ * σ t))) t :=
    (h _ (hmem t)).1.scomp t ((hdσ t).const_mul τ)
  have hd0 (t : ℝ) (ht : t < 1 / 3 ∨ 2 / 3 < t) : deriv σ t = 0 := by
    rcases ht with ht | ht
    · have : σ =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds ht] with s hs using hσ0 s hs.le
      rw [this.deriv_eq, deriv_const]
    · have : σ =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds ht] with s hs using hσ1 s hs.le
      rw [this.deriv_eq, deriv_const]
  refine ⟨fun t => γ (τ * σ t), {i}, fun j t => if j = i then τ * deriv σ t else 0,
    contDiff_of_hasDerivAt_smul hΩ hv hw (fun t => (h _ (hmem t)).2) hd, fun j => ?_,
    fun j hj => ?_, fun t => (h _ (hmem t)).2, fun t => ?_, 1 / 4, by norm_num, fun t ht => ?_,
    fun t ht => ?_⟩
  · by_cases hj : j = i
    · simpa [hj] using hw
    · simpa [hj] using contDiff_const
  · rw [Finset.mem_singleton] at hj
    exact funext fun t => ite_eq_right hj
  · simpa using hd t
  · refine ⟨by simp [hσ0 t (by linarith)], fun j => ?_⟩
    by_cases hj : j = i
    · simp [hj, hd0 t (.inl (by linarith))]
    · simp [hj]
  · refine ⟨by simp [hσ1 t (by linarith)], fun j => ?_⟩
    by_cases hj : j = i
    · simp [hj, hd0 t (.inr (by linarith))]
    · simp [hj]

/-- **The theorem of Chow and Rashevsky with smooth controls** (D. Burago, Y. Burago, S. Ivanov,
*A Course in Metric Geometry*, 2001, Theorem 5.4.6, Exercises 5.4.7 and 5.4.9). Let the iterated
brackets of the fields `V i` of class `C^n`, `n ≥ 2`, span the finite-dimensional space at each
point of the connected open set `Ω`. Then any two points of `Ω` are joined in `Ω` by a path `γ` of
class `C^n` with `γ' = Σ uᵢ Vᵢ(γ)` for controls `u i` of class `C^∞`. -/
theorem joinedByControls_of_isBracketGenerating [FiniteDimensional ℝ E] (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hn : 2 ≤ n) (hV : ∀ i, ContDiffOn ℝ n (V i) Ω)
    (hspan : IsBracketGenerating V Ω) (hx : x ∈ Ω) (hy : y ∈ Ω) : JoinedByControls n V Ω x y := by
  classical
  -- The function `d` is `0` for joined points and `1` otherwise.
  let d : Ω → Ω → ENNReal := fun x y => if JoinedByControls n V Ω x y then 0 else 1
  have hd (x y : Ω) : d x y < 1 ↔ JoinedByControls n V Ω x y := by
    by_cases h : JoinedByControls n V Ω x y <;> simp [d, h]
  have hopen (p : Ω) : ∀ᶠ q : Ω in 𝓝 p, JoinedByControls n V Ω p q := by
    refine (eventually_lt_of_isBracketGenerating_subtype (d := d) (fun x y z => ?_) (fun x y => ?_)
      (fun x => ?_) hΩ (fun i => (hV i).of_le (WithTop.coe_le_coe.2 hn)) hspan
      (fun i a ha ε hε => ?_) p one_pos).mono fun q hq => (hd p q).1 hq
    · by_cases h1 : JoinedByControls n V Ω x y
      · by_cases h2 : JoinedByControls n V Ω y z
        · simp [d, h1.trans h2]
        · simp only [d, h1, h2, ite_true, ite_false, zero_add]
          split_ifs <;> simp
      · simp only [d, h1, ite_false]
        refine le_trans ?_ le_self_add
        split_ifs <;> simp
    · by_cases h1 : JoinedByControls n V Ω x y
      · simp [d, h1, h1.symm]
      · have h2 : ¬JoinedByControls n V Ω y x := fun h => h1 h.symm
        simp [d, h1, h2]
    · simp [d, JoinedByControls.refl n V x.2]
    · refine ⟨Ω, hΩ.mem_nhds ha, 1, one_pos, fun γ t _ hγ h0 ht => ?_⟩
      have : JoinedByControls n V Ω (γ 0) (γ t) := joinedByControls_of_integralCurve hΩ (hV i) hγ
      simpa [d, this] using hε
  -- The points that are joined to `x` form an open and closed set.
  have := isPreconnected_iff_preconnectedSpace.1 hconn
  have hclopen : IsClopen {q : Ω | JoinedByControls n V Ω x q} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro q hq
      filter_upwards [hopen q] with q' hq' h
      exact hq (JoinedByControls.trans h hq'.symm)
    · rw [isOpen_iff_mem_nhds]
      intro q hq
      filter_upwards [hopen q] with q' hq' using JoinedByControls.trans hq hq'
  have huniv := hclopen.eq_univ ⟨⟨x, hx⟩, JoinedByControls.refl n V hx⟩
  exact huniv.ge (mem_univ ⟨y, hy⟩)

end TopComb.CarnotCaratheodory
