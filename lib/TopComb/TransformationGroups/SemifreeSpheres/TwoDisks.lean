module

public import TopComb.TransformationGroups.SemifreeSpheres.BallComplement
public import TopComb.TransformationGroups.SemifreeSpheres.StandardRep
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic

/-!
# Semifree circle actions on spheres as unions of two linear disks

Let the circle act smoothly, semifreely and not trivially on a manifold `N` that is homeomorphic to
`Sⁿ`, `n ≥ 7`, and let the fixed point set be the union of two smooth disks of dimension `k` that
meet in their boundary spheres. Then `N` has two orthogonal charts with values in the standard
representation `ℂʳ × ℝᵏ`, `n = 2r + k`, whose closed unit balls cover `N` and meet exactly in the
unit spheres (`IsTwistedSphere.exists_standard_charts`). The change of charts restricts to an
equivariant diffeomorphism of the unit sphere (`ComplementaryCharts.gluing`).

This is the content of Bredon, *Introduction to Compact Transformation Groups*, Corollary VI.9.2
(p. 350).
-/

@[expose] public section

noncomputable section

open Set Filter Function Manifold Topology Module Metric
open scoped ContDiff Manifold

namespace TopComb.SemifreeSpheres

open SemifreeDisks

/-! ### Complementary charts -/

section Charts

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : Type} [TopologicalSpace N]

/-- Close to a point of the unit sphere of a chart there are points inside and points outside. -/
theorem exists_inside_outside {χ : OpenPartialHomeomorph N V} {x : N} (hx : x ∈ χ.source)
    (h1 : ‖χ x‖ = 1) {O : Set N} (hO : O ∈ 𝓝 x) :
    (∃ y ∈ O, y ∈ χ.source ∧ ‖χ y‖ < 1) ∧ ∃ y ∈ O, y ∈ χ.source ∧ 1 < ‖χ y‖ := by
  have h2 : Tendsto (fun t : ℝ ↦ χ.symm (t • χ x)) (𝓝 1) (𝓝 x) := by
    have h3 : Tendsto (fun t : ℝ ↦ t • χ x) (𝓝 1) (𝓝 (χ x)) := by
      simpa using (tendsto_id (x := 𝓝 (1 : ℝ))).smul_const (χ x)
    have h4 := (χ.continuousAt_symm (χ.map_source hx)).tendsto.comp h3
    rwa [χ.left_inv hx] at h4
  have h3 : ∀ᶠ t : ℝ in 𝓝 1, t • χ x ∈ χ.target := by
    have h4 : ContinuousAt (fun t : ℝ ↦ t • χ x) 1 := by fun_prop
    exact h4.preimage_mem_nhds (by simpa using χ.open_target.mem_nhds (χ.map_source hx))
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 ((h2.eventually hO).and h3)
  have h5 (t : ℝ) (ht : |t - 1| < ε) (ht0 : 0 ≤ t) : χ.symm (t • χ x) ∈ O ∧
      χ.symm (t • χ x) ∈ χ.source ∧ ‖χ (χ.symm (t • χ x))‖ = t := by
    obtain ⟨h6, h7⟩ := h4 (y := t) (by rwa [Real.dist_eq])
    exact ⟨h6, χ.map_target h7, by
      rw [χ.right_inv h7, norm_smul, h1, mul_one, Real.norm_of_nonneg ht0]⟩
  constructor
  · have h6 : 0 < min (ε / 2) 1 := by positivity
    obtain ⟨h7, h8, h9⟩ := h5 (1 - min (ε / 2) 1) (by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos h6]
      linarith [min_le_left (ε / 2) 1]) (by linarith [min_le_right (ε / 2) 1])
    exact ⟨_, h7, h8, by rw [h9]; linarith⟩
  · obtain ⟨h7, h8, h9⟩ := h5 (1 + ε / 2) (by
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) (by linarith)
    exact ⟨_, h7, h8, by rw [h9]; linarith⟩

/-- **Complementary charts.** The closed unit ball in the chart `χ₁` is the complement of the open
unit ball in the chart `χ₀`. -/
structure ComplementaryCharts (χ₀ χ₁ : OpenPartialHomeomorph N V) : Prop where
  fst_target : closedBall 0 1 ⊆ χ₀.target
  snd_target : closedBall 0 1 ⊆ χ₁.target
  mem_iff : ∀ x, (x ∈ χ₁.source ∧ ‖χ₁ x‖ ≤ 1) ↔ ¬ (x ∈ χ₀.source ∧ ‖χ₀ x‖ < 1)

namespace ComplementaryCharts

variable {χ₀ χ₁ : OpenPartialHomeomorph N V} (h : ComplementaryCharts χ₀ χ₁)

include h

theorem snd_of_fst {x : N} (hx : x ∈ χ₀.source) (h1 : ‖χ₀ x‖ = 1) :
    x ∈ χ₁.source ∧ ‖χ₁ x‖ = 1 := by
  obtain ⟨h2, h3⟩ := (h.mem_iff x).2 fun h2 ↦ h2.2.ne h1
  refine ⟨h2, h3.antisymm (not_lt.1 fun h4 ↦ ?_)⟩
  obtain ⟨⟨y, ⟨h5, h6⟩, h7⟩, -⟩ := exists_inside_outside hx h1
    ((χ₁.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨h2, mem_ball_zero_iff.2 h4⟩)
  exact (h.mem_iff y).1 ⟨h5, (mem_ball_zero_iff.1 h6).le⟩ h7

variable [T2Space N] [FiniteDimensional ℝ V]

theorem fst_of_snd {x : N} (hx : x ∈ χ₁.source) (h1 : ‖χ₁ x‖ = 1) :
    x ∈ χ₀.source ∧ ‖χ₀ x‖ = 1 := by
  have h2 : IsClosed (χ₀.symm '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : V) 1).image_of_continuousOn
      (χ₀.continuousOn_symm.mono h.fst_target)).isClosed
  have h3 : x ∈ χ₀.symm '' closedBall 0 1 := by
    by_contra h3
    obtain ⟨-, y, h4, h5, h6⟩ := exists_inside_outside hx h1 (h2.isOpen_compl.mem_nhds h3)
    have h7 := not_not.1 (mt (h.mem_iff y).2 fun h7 ↦ h7.2.not_gt h6)
    exact h4 ⟨χ₀ y, mem_closedBall_zero_iff.2 h7.2.le, χ₀.left_inv h7.1⟩
  obtain ⟨v, hv, rfl⟩ := h3
  have h4 := χ₀.map_target (h.fst_target hv)
  refine ⟨h4, le_antisymm ?_ (not_lt.1 fun h5 ↦ (h.mem_iff _).1 ⟨hx, h1.le⟩ ⟨h4, h5⟩)⟩
  rw [χ₀.right_inv (h.fst_target hv)]
  exact mem_closedBall_zero_iff.1 hv

theorem symm : ComplementaryCharts χ₁ χ₀ := by
  refine ⟨h.snd_target, h.fst_target, fun x ↦ ⟨fun h1 h2 ↦ ?_, fun h1 ↦ ?_⟩⟩
  · rcases h1.2.lt_or_eq with h3 | h3
    · exact (h.mem_iff x).1 ⟨h2.1, h2.2.le⟩ ⟨h1.1, h3⟩
    · exact h2.2.ne (h.snd_of_fst h1.1 h3).2
  · by_cases h2 : x ∈ χ₀.source ∧ ‖χ₀ x‖ < 1
    · exact ⟨h2.1, h2.2.le⟩
    · obtain ⟨h3, h4⟩ := (h.mem_iff x).2 h2
      obtain ⟨h5, h6⟩ := h.fst_of_snd h3 (h4.antisymm (not_lt.1 fun h5 ↦ h1 ⟨h3, h5⟩))
      exact ⟨h5, h6.le⟩

omit [NormedSpace ℝ V] [T2Space N] [FiniteDimensional ℝ V] in
/-- The two closed balls cover the space. -/
theorem cover (x : N) : x ∈ χ₀.symm '' closedBall 0 1 ∪ χ₁.symm '' closedBall 0 1 := by
  by_cases h1 : x ∈ χ₀.source ∧ ‖χ₀ x‖ < 1
  · exact .inl ⟨χ₀ x, mem_closedBall_zero_iff.2 h1.2.le, χ₀.left_inv h1.1⟩
  · obtain ⟨h2, h3⟩ := (h.mem_iff x).2 h1
    exact .inr ⟨χ₁ x, mem_closedBall_zero_iff.2 h3, χ₁.left_inv h2⟩

omit [T2Space N] [FiniteDimensional ℝ V] in
/-- The change of charts maps the unit sphere to itself. -/
theorem norm_change {v : V} (hv : ‖v‖ = 1) :
    v ∈ χ₀.target ∧ χ₀.symm v ∈ χ₁.source ∧ ‖χ₁ (χ₀.symm v)‖ = 1 := by
  have h1 := h.fst_target (mem_closedBall_zero_iff.2 hv.le)
  exact ⟨h1, h.snd_of_fst (χ₀.map_target h1) (by rwa [χ₀.right_inv h1])⟩

omit [T2Space N] [FiniteDimensional ℝ V] in
/-- The two closed balls meet exactly in the unit spheres. -/
theorem eq_iff {v w : V} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    χ₀.symm v = χ₁.symm w ↔ ‖v‖ = 1 ∧ w = χ₁ (χ₀.symm v) := by
  have hv' := h.fst_target (mem_closedBall_zero_iff.2 hv)
  have hw' := h.snd_target (mem_closedBall_zero_iff.2 hw)
  refine ⟨fun h1 ↦ ⟨hv.antisymm (not_lt.1 fun h2 ↦ ?_), ?_⟩, ?_⟩
  · refine (h.mem_iff (χ₁.symm w)).1 ⟨χ₁.map_target hw', by rwa [χ₁.right_inv hw']⟩ ?_
    rw [← h1, χ₀.right_inv hv']
    exact ⟨χ₀.map_target hv', h2⟩
  · rw [h1, χ₁.right_inv hw']
  · rintro ⟨h1, rfl⟩
    exact (χ₁.left_inv (h.norm_change h1).2.1).symm

end ComplementaryCharts

end Charts

/-! ### The gluing diffeomorphism -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [MulAction Circle N]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction Circle V] {χ₀ χ₁ : OpenPartialHomeomorph N V} {p₀ p₁ : N}

/-- **The change of complementary charts on the unit sphere** is a diffeomorphism. -/
def ComplementaryCharts.gluing (h : ComplementaryCharts χ₀ χ₁) (h₀ : IsOrthogonalChart J χ₀ p₀)
    (h₁ : IsOrthogonalChart J χ₁ p₁) (m : ℕ) [Fact (finrank ℝ V = m + 1)] :
    sphere (0 : V) 1 ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ sphere (0 : V) 1 where
  toFun v := ⟨χ₁ (χ₀.symm v),
    mem_sphere_zero_iff_norm.2 (h.norm_change (mem_sphere_zero_iff_norm.1 v.2)).2.2⟩
  invFun v := ⟨χ₀ (χ₁.symm v),
    mem_sphere_zero_iff_norm.2 (h.symm.norm_change (mem_sphere_zero_iff_norm.1 v.2)).2.2⟩
  left_inv v := by
    obtain ⟨h1, h2, -⟩ := h.norm_change (mem_sphere_zero_iff_norm.1 v.2)
    exact Subtype.ext (by dsimp only; rw [χ₁.left_inv h2, χ₀.right_inv h1])
  right_inv v := by
    obtain ⟨h1, h2, -⟩ := h.symm.norm_change (mem_sphere_zero_iff_norm.1 v.2)
    exact Subtype.ext (by dsimp only; rw [χ₀.left_inv h2, χ₁.right_inv h1])
  contMDiff_toFun := ContMDiff.codRestrict_sphere
    (h₁.smooth.comp_contMDiff (h₀.smooth_symm.comp_contMDiff contMDiff_coe_sphere
      fun v ↦ (h.norm_change (mem_sphere_zero_iff_norm.1 v.2)).1)
      fun v ↦ (h.norm_change (mem_sphere_zero_iff_norm.1 v.2)).2.1) _
  contMDiff_invFun := ContMDiff.codRestrict_sphere
    (h₀.smooth.comp_contMDiff (h₁.smooth_symm.comp_contMDiff contMDiff_coe_sphere
      fun v ↦ (h.symm.norm_change (mem_sphere_zero_iff_norm.1 v.2)).1)
      fun v ↦ (h.symm.norm_change (mem_sphere_zero_iff_norm.1 v.2)).2.1) _

theorem ComplementaryCharts.gluing_smul (h : ComplementaryCharts χ₀ χ₁)
    (h₀ : IsOrthogonalChart J χ₀ p₀) (h₁ : IsOrthogonalChart J χ₁ p₁) (m : ℕ)
    [Fact (finrank ℝ V = m + 1)] (g : Circle) (v w : sphere (0 : V) 1)
    (hw : (w : V) = g • (v : V)) :
    (h.gluing h₀ h₁ m w : V) = g • (h.gluing h₀ h₁ m v : V) := by
  obtain ⟨h1, h2, -⟩ := h.norm_change (mem_sphere_zero_iff_norm.1 v.2)
  change χ₁ (χ₀.symm w) = g • χ₁ (χ₀.symm v)
  rw [hw, ← (h₀.smul_symm g h1).2, h₁.map_smul g _ h2]

/-! ### Charts in the standard representation -/

omit [T2Space N] [FiniteDimensional ℝ V] in
/-- An orthogonal chart of a semifree action has a semifree representation. -/
theorem semifree_of_chart (h₀ : IsOrthogonalChart J χ₀ p₀) [SMulCommClass Circle ℝ V]
    (hsemi : ∀ x : N, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1) (v : V) :
    (∀ g : Circle, g • v = v) ∨ ∀ g : Circle, g • v = v → g = 1 := by
  have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, t • v ∈ χ₀.target := by
    have h4 : ContinuousAt (fun t : ℝ ↦ t • v) 0 := by fun_prop
    have h5 : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ χ₀.target :=
      h4.preimage_mem_nhds (by simpa using χ₀.open_target.mem_nhds h₀.zero_mem)
    exact h5.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
  have h2 (g : Circle) : g • χ₀.symm (t • v) = χ₀.symm (t • v) ↔ g • v = v := by
    rw [(h₀.smul_symm g ht).2, χ₀.symm.injOn.eq_iff (h₀.smul_symm g ht).1 ht, smul_comm g,
      (smul_right_injective V ht0).eq_iff]
  simpa only [h2] using hsemi (χ₀.symm (t • v))

omit [T2Space N] [FiniteDimensional ℝ V] in
/-- Orthogonal charts composed with an equivariant linear isometry. -/
theorem isOrthogonalChart_trans (h₀ : IsOrthogonalChart J χ₀ p₀) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [DistribMulAction Circle W] (e : V ≃ₗᵢ[ℝ] W)
    (he : ∀ (g : Circle) v, e (g • v) = g • e v) :
    IsOrthogonalChart J (χ₀.transHomeomorph e.toHomeomorph) p₀ where
  mem_source := h₀.mem_source
  map_eq := (congrArg e h₀.map_eq).trans e.map_zero
  smooth := e.contDiff.contMDiff.comp_contMDiffOn h₀.smooth
  smooth_symm := h₀.smooth_symm.comp e.symm.contDiff.contMDiff.contMDiffOn fun _ hv ↦ hv
  smul_mem := h₀.smul_mem
  map_smul g y hy := (congrArg e (h₀.map_smul g y hy)).trans (he g _)

variable [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ N]
  [CompactSpace N] [ContMDiffSMul (𝓡 1) J ∞ Circle N]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {Ω₀ Ω₁ : Set U} {d₀ d₁ : U → N}

/-- **A semifree circle action on a sphere is the union of two linear disks** (Bredon,
*Introduction to Compact Transformation Groups*, Corollary VI.9.2, p. 350). Let the circle act
smoothly, semifreely and not trivially on a manifold that is homeomorphic to `Sⁿ`, `n ≥ 7`, with a
twisted sphere of dimension `k` as fixed point set. There are two complementary orthogonal charts
with values in the standard representation `ℂʳ × ℝᵏ`, `n = 2r + k`. -/
theorem IsTwistedSphere.exists_standard_charts (h : IsTwistedSphere J Ω₀ Ω₁ d₀ d₁)
    (h7 : 7 ≤ finrank ℝ E)
    (hsemi : ∀ x : N, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    (hne : ∃ (g : Circle) (x : N), g • x ≠ x) {n : ℕ}
    (eS : N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hn : 1 ≤ n) :
    ∃ r, finrank ℝ E = 2 * r + finrank ℝ U ∧
      ∃ (χ₀ χ₁ : OpenPartialHomeomorph N (StandardRep r (finrank ℝ U))) (p₁ : N),
        IsOrthogonalChart J χ₀ (d₀ 0) ∧ IsOrthogonalChart J χ₁ p₁ ∧ ball 0 4 ⊆ χ₀.target ∧
        ComplementaryCharts χ₀ χ₁ := by
  obtain ⟨V, _, _, _, _, _, _, W, _, _, _, _, _, _, ⟨hV, hVU, hVn⟩, ⟨hW, hWU, hWn⟩, χ₀, χ₁, p₁,
    h₀, h₁, ht₀, ht₁, hiff⟩ := h.exists_two_charts h7 hsemi hne eS hn (R := 4) (by norm_num)
  have h2 := exists_standard_coordinates hVn (semifree_of_chart h₀ hsemi)
  have h3 := exists_standard_coordinates hWn (semifree_of_chart h₁ hsemi)
  rw [hVU, hV] at h2
  rw [hWU, hW] at h3
  obtain ⟨r, hr, e₀, he₀⟩ := h2
  obtain ⟨r', hr', e₁, he₁⟩ := h3
  obtain rfl : r = r' := by omega
  refine ⟨r, hr, χ₀.transHomeomorph e₀.toHomeomorph, χ₁.transHomeomorph e₁.toHomeomorph, p₁,
    isOrthogonalChart_trans h₀ e₀ he₀, isOrthogonalChart_trans h₁ e₁ he₁, fun v hv ↦ ht₀ ?_,
    fun v hv ↦ ht₀ ?_, fun v hv ↦ ht₁ ?_, fun x ↦ ?_⟩
  · change e₀.symm v ∈ _
    simpa using hv
  · change e₀.symm v ∈ _
    have := mem_closedBall_zero_iff.1 hv
    rw [mem_ball_zero_iff, e₀.symm.norm_map]
    linarith
  · change e₁.symm v ∈ _
    simpa using hv
  · change (x ∈ χ₁.source ∧ ‖e₁ (χ₁ x)‖ ≤ 1) ↔ ¬ (x ∈ χ₀.source ∧ ‖e₀ (χ₀ x)‖ < 1)
    rw [e₀.norm_map, e₁.norm_map]
    exact hiff x

end TopComb.SemifreeSpheres
