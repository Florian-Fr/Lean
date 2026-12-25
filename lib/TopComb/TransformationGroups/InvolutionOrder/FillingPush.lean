module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

@[expose] public section

/-!
# Pushing the pages of a complex function off its zero set

Let `G : X → ℂ` be a map and let every zero of `G` in a compact set `C` have a chart in which `G` is
a coordinate (`TopComb.HasFlatChart`). For `t ∈ S¹` there is a homotopy `P : X × [0, 1] → X` with

`P(z, 0) = z`, `G(P(z, u)) = G(z) + r t`, `r = r(z, u) ≥ 0`,

that is constant outside of a given neighbourhood of `C`, and `r(z, 1) > 0` for the zeros `z ∈ C`
(`TopComb.exists_isPush`). In particular `P` preserves the *page* `{G ∈ ℝ_{≥ 0} t}` and moves it off
the zeros in `C`.

A strictly differentiable function with surjective derivative has such charts
(`TopComb.hasFlatChart_of_hasStrictFDerivAt`).
-/

noncomputable section

open Set Topology Filter Metric unitInterval

namespace TopComb

variable {X : Type} [TopologicalSpace X]

/-- **Functions that are a coordinate near a point**: near `x` there is a chart with values in
`ℂ × A`, `A` a finite-dimensional space, in which `G` is the first coordinate. -/
def HasFlatChart (G : X → ℂ) (x : X) : Prop :=
  ∃ (A : Type) (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : FiniteDimensional ℝ A)
    (e : OpenPartialHomeomorph X (ℂ × A)), x ∈ e.source ∧ ∀ z ∈ e.source, G z = (e z).1

/-- A strictly differentiable function with surjective derivative is a coordinate of a chart. -/
theorem hasFlatChart_of_hasStrictFDerivAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : E → ℂ} {G' : E →L[ℝ] ℂ} {x : E} (h : HasStrictFDerivAt G G' x)
    (hs : Function.Surjective G') : HasFlatChart G x := by
  have := FiniteDimensional.completeSpace ℝ E
  have hr : G'.range = ⊤ := LinearMap.range_eq_top.2 hs
  exact ⟨G'.ker, inferInstance, inferInstance, inferInstance,
    h.implicitToOpenPartialHomeomorph G G' hr,
    h.mem_implicitToOpenPartialHomeomorph_source hr, fun z _ =>
      (h.implicitToOpenPartialHomeomorph_fst hr z).symm⟩

/-- Charts can be composed with a chart of the space. -/
theorem HasFlatChart.of_comp {Y : Type} [TopologicalSpace Y] {G : X → ℂ} {x : X}
    (e : OpenPartialHomeomorph X Y) (hx : x ∈ e.source) (h : HasFlatChart (G ∘ e.symm) (e x)) :
    HasFlatChart G x := by
  obtain ⟨A, i₁, i₂, i₃, f, hf, hG⟩ := h
  refine ⟨A, i₁, i₂, i₃, e.trans f, ⟨hx, hf⟩, fun z hz => ?_⟩
  exact (congrArg G (e.left_inv hz.1)).symm.trans (hG _ hz.2)

/-- **Pushes in the direction** `t`: homotopies `P` of the identity, constant outside of `O`, along
which `G` changes by nonnegative multiples of `t`; points with constant value of `G` do not move. -/
structure IsPush (G : X → ℂ) (t : Circle) (O : Set X) (P : C(X × I, X)) : Prop where
  zero : ∀ z, P (z, 0) = z
  exists_eq : ∀ z u, ∃ r : ℝ, 0 ≤ r ∧ G (P (z, u)) = G z + r * t ∧ (r = 0 → P (z, u) = z)
  eq_self : ∀ z u, z ∉ O → P (z, u) = z
  mem : ∀ z u, z ∈ O → P (z, u) ∈ O

variable {G : X → ℂ} {t : Circle} {O : Set X}

theorem IsPush.fst : IsPush G t O ⟨Prod.fst, continuous_fst⟩ where
  zero _ := rfl
  exists_eq _ _ := ⟨0, le_rfl, by simp, fun _ => rfl⟩
  eq_self _ _ _ := rfl
  mem _ _ h := h

/-- The composition of two pushes. -/
theorem IsPush.comp {P Q : C(X × I, X)} (hP : IsPush G t O P) (hQ : IsPush G t O Q) :
    IsPush G t O (Q.comp ⟨fun p => (P p, p.2), by fun_prop⟩) where
  zero z := by
    change Q (P (z, 0), 0) = z
    rw [hP.zero, hQ.zero]
  exists_eq z u := by
    obtain ⟨r, hr, h₁, h₂⟩ := hP.exists_eq z u
    obtain ⟨r', hr', h₁', h₂'⟩ := hQ.exists_eq (P (z, u)) u
    refine ⟨r + r', add_nonneg hr hr', ?_, fun h => ?_⟩
    · change G (Q (P (z, u), u)) = _
      rw [h₁', h₁]
      push_cast
      ring
    · obtain ⟨h₃, h₄⟩ := (add_eq_zero_iff_of_nonneg hr hr').1 h
      exact (h₂' h₄).trans (h₂ h₃)
  eq_self z u hz := by
    change Q (P (z, u), u) = z
    rw [hP.eq_self z u hz, hQ.eq_self z u hz]
  mem z u hz := hQ.mem _ u (hP.mem z u hz)

/-- **The push in one chart.** -/
theorem HasFlatChart.exists_isPush [T2Space X] {x : X} (h : HasFlatChart G x) (t : Circle)
    (hO : IsOpen O) (hx : x ∈ O) : ∃ P, IsPush G t O P ∧
      ∀ᶠ z in 𝓝 x, ∃ r : ℝ, 0 < r ∧ G (P (z, 1)) = G z + r * t := by
  obtain ⟨A, _, _, _, e, hxe, hG⟩ := h
  have : ProperSpace A := FiniteDimensional.proper ℝ A
  -- a ball in the target
  obtain ⟨d, hd, hball⟩ : ∃ d > 0, closedBall (e x) d ⊆ e.target ∩ e.symm ⁻¹' O := by
    refine nhds_basis_closedBall.mem_iff.1
      (inter_mem (e.open_target.mem_nhds (e.map_source hxe)) ?_)
    refine (e.continuousAt_symm (e.map_source hxe)).preimage_mem_nhds ?_
    rw [e.left_inv hxe]
    exact hO.mem_nhds hx
  let η : ℂ × A → ℝ := fun q => max 0 (d - dist q (e x))
  have hη : Continuous η := by fun_prop
  let sh : (ℂ × A) × I → ℂ × A := fun p => (p.1.1 + (p.2 * η p.1 : ℝ) * t, p.1.2)
  have hsh : Continuous sh := by fun_prop
  have hdist : ∀ q u, dist (sh (q, u)) q ≤ η q := fun q u => by
    have h1 : sh (q, u) - q = (((u * η q : ℝ) : ℂ) * t, 0) := by
      refine Prod.ext ?_ ?_
      · exact add_sub_cancel_left _ _
      · exact sub_self _
    rw [dist_eq_norm, h1, Prod.norm_mk, norm_zero, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg u.2.1 (le_max_left _ _))]
    exact max_le (mul_le_of_le_one_left (le_max_left _ _) u.2.2) (le_max_left _ _)
  have hη0 : ∀ q, d ≤ dist q (e x) → η q = 0 := fun q hq => max_eq_left (by linarith)
  have hstay : ∀ q u, dist q (e x) ≤ d → sh (q, u) ∈ closedBall (e x) d := fun q u hq => by
    have h1 := dist_triangle (sh (q, u)) q (e x)
    have h2 := hdist q u
    have h3 : η q = d - dist q (e x) := max_eq_right (by linarith)
    rw [mem_closedBall]
    linarith
  have hsh0 : ∀ q u, η q = 0 → sh (q, u) = q := fun q u hq =>
    Prod.ext (by simp [sh, hq]) rfl
  let K : Set X := e.symm '' closedBall (e x) d
  have hK : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono fun q hq => (hball hq).1)).isClosed
  have hKe : K ⊆ e.source := by
    rintro _ ⟨q, hq, rfl⟩
    exact e.map_target (hball hq).1
  have hKO : K ⊆ O := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hball hq).2
  have hKd : ∀ z ∈ e.source, z ∉ K → η (e z) = 0 := fun z hz hzK => by
    refine hη0 _ (le_of_not_ge fun h => hzK ⟨e z, h, e.left_inv hz⟩)
  have hKd' : ∀ z ∈ K, dist (e z) (e x) ≤ d := by
    rintro _ ⟨q, hq, rfl⟩
    rw [e.right_inv (hball hq).1]
    exact hq
  classical
  let P : X × I → X := fun p => if p.1 ∈ K then e.symm (sh (e p.1, p.2)) else p.1
  have hP₁ : ∀ z ∈ e.source, ∀ u, P (z, u) = e.symm (sh (e z, u)) := fun z hz u => by
    by_cases h : z ∈ K
    · exact ite_eq_left h
    · refine (ite_eq_right h).trans ?_
      rw [hsh0 _ u (hKd z hz h), e.left_inv hz]
  have hP : Continuous P := by
    refine continuous_iff_continuousAt.2 fun ⟨z, u⟩ => ?_
    by_cases h : z ∈ K
    · have hz := hKe h
      have h1 : (fun p : X × I => e.symm (sh (e p.1, p.2))) =ᶠ[𝓝 (z, u)] P := by
        filter_upwards [(continuous_fst.tendsto (z, u)).eventually (e.open_source.mem_nhds hz)]
          with p hp using (hP₁ p.1 hp p.2).symm
      refine ContinuousAt.congr ?_ h1
      refine ContinuousAt.comp (g := e.symm) (e.continuousAt_symm (hball (hstay _ u
        (hKd' z h))).1) (hsh.continuousAt.comp ?_)
      exact ContinuousAt.prodMk ((e.continuousAt hz).comp continuousAt_fst) continuousAt_snd
    · refine continuousAt_fst.congr ?_
      filter_upwards [(continuous_fst.tendsto (z, u)).eventually (hK.isOpen_compl.mem_nhds h)]
        with p hp using (ite_eq_right hp).symm
  have hPG : ∀ z ∈ K, ∀ u, G (P (z, u)) = G z + (u * η (e z) : ℝ) * t := fun z hz u => by
    have h1 := (hball (hstay (e z) u (hKd' z hz))).1
    rw [hP₁ z (hKe hz), hG _ (e.map_target h1), e.right_inv h1, hG z (hKe hz)]
  refine ⟨⟨P, hP⟩, ⟨fun z => ?_, fun z u => ?_, fun z u hz => ite_eq_right fun h => hz (hKO h),
    fun z u hz => ?_⟩, ?_⟩
  · by_cases h : z ∈ K
    · refine (hP₁ z (hKe h) 0).trans ?_
      rw [show sh (e z, 0) = e z from Prod.ext (by simp [sh]) rfl, e.left_inv (hKe h)]
    · exact ite_eq_right h
  · by_cases h : z ∈ K
    · refine ⟨_, mul_nonneg u.2.1 (le_max_left _ _), hPG z h u, fun h0 => ?_⟩
      refine (hP₁ z (hKe h) u).trans ?_
      rw [show sh (e z, u) = e z from Prod.ext
        ((congrArg (fun a : ℝ => (e z).1 + (a : ℂ) * t) h0).trans (by simp)) rfl,
        e.left_inv (hKe h)]
    · exact ⟨0, le_rfl, by
        rw [show (⟨P, hP⟩ : C(X × I, X)) (z, u) = z from ite_eq_right h]; simp,
        fun _ => ite_eq_right h⟩
  · by_cases h : z ∈ K
    · exact mem_of_eq_of_mem (hP₁ z (hKe h) u) (hball (hstay _ u (hKd' z h))).2
    · rwa [show (⟨P, hP⟩ : C(X × I, X)) (z, u) = z from ite_eq_right h]
  · have h1 : ∀ᶠ z in 𝓝 x, dist (e z) (e x) < d :=
      (e.continuousAt hxe).eventually (ball_mem_nhds _ hd)
    filter_upwards [h1, e.open_source.mem_nhds hxe] with z hz hzs
    have hzK : z ∈ K := ⟨e z, hz.le, e.left_inv hzs⟩
    refine ⟨_, ?_, hPG z hzK 1⟩
    rw [Icc.coe_one, one_mul]
    exact lt_max_of_lt_right (by linarith)

/-- **Pushing the zeros of a function off a compact set.** -/
theorem exists_isPush [T2Space X] (hGc : Continuous G) (t : Circle) (hO : IsOpen O) {C : Set X}
    (hC : IsCompact C) (hCO : C ⊆ O) (h : ∀ x ∈ C, G x = 0 → HasFlatChart G x) :
    ∃ P, IsPush G t O P ∧ ∀ z ∈ C, G z = 0 → ∃ r : ℝ, 0 < r ∧ G (P (z, 1)) = r * t := by
  have hK : IsCompact (C ∩ G ⁻¹' {0}) := hC.inter_right (isClosed_singleton.preimage hGc)
  have key : ∃ P, IsPush G t O P ∧ ∀ z ∈ C ∩ G ⁻¹' {0}, ∃ r : ℝ, 0 < r ∧
      G (P (z, 1)) = G z + r * t := by
    refine hK.induction_on (p := fun s => ∃ P, IsPush G t O P ∧ ∀ z ∈ s, ∃ r : ℝ, 0 < r ∧
      G (P (z, 1)) = G z + r * t) ⟨_, .fst, fun z hz => hz.elim⟩
      (fun s s' hs ⟨P, hP, h⟩ => ⟨P, hP, fun z hz => h z (hs hz)⟩) ?_ fun x hx => ?_
    · rintro s s' ⟨P, hP, h₁⟩ ⟨Q, hQ, h₂⟩
      refine ⟨_, hP.comp hQ, fun z hz => ?_⟩
      obtain ⟨r, hr, h₃, h₄⟩ := hP.exists_eq z 1
      obtain ⟨r', hr', h₃', -⟩ := hQ.exists_eq (P (z, 1)) 1
      have hs : 0 < r → ∃ r : ℝ, 0 < r ∧ G (Q (P (z, 1), 1)) = G z + r * t := fun h =>
        ⟨r + r', by linarith, by rw [h₃', h₃]; push_cast; ring⟩
      rcases hr.eq_or_lt with h0 | h0
      · rcases hz with hz | hz
        · obtain ⟨r₁, hr₁, h₅⟩ := h₁ z hz
          rw [h₃, ← h0] at h₅
          have h6 := add_left_cancel h₅
          exact absurd (Complex.ofReal_injective (mul_right_cancel₀ (Circle.coe_ne_zero t) h6))
            hr₁.ne
        · obtain ⟨r₁, hr₁, h₅⟩ := h₂ z hz
          refine ⟨r₁, hr₁, ?_⟩
          change G (Q (P (z, 1), 1)) = _
          rw [h₄ h0.symm, h₅]
      · exact hs h0
    · obtain ⟨P, hP, hr⟩ := (h x hx.1 hx.2).exists_isPush t hO (hCO hx.1)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hr, P, hP, fun z hz => hz⟩
  obtain ⟨P, hP, h'⟩ := key
  refine ⟨P, hP, fun z hz h0 => ?_⟩
  obtain ⟨r, hr, h1⟩ := h' z ⟨hz, h0⟩
  exact ⟨r, hr, by rw [h1, h0, zero_add]⟩

end TopComb
