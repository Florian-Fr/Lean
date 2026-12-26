module

public import TopComb.CircleBoundaryIndex.OpenCollars
public import TopComb.KTheory.FixedPointRepresentationExamples.StableFramings
public import TopComb.TransformationGroups.SphereInvolutions.Graft
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Homogeneity
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Deriv
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

@[expose] public section

/-!
# Framings of open manifolds without finitely many points

A connected smooth manifold `X` with a smooth open collar over a nonempty space embeds into the
complement of each of its finite subsets: a point can be moved into the collar by a diffeomorphism,
and `X` is diffeomorphic to the complement of a neighbourhood of the end. Hence a framing of the
complement of finitely many points gives a framing of `X`.

* `TopComb.OpenCollar.squeeze`: the map `(t, y) ↦ (h(t), y)` of the collar, extended by the
  identity;
* `TopComb.OpenCollar.exists_injective_avoiding`: the embedding of `X` into the complement of a
  finite set;
* `TopComb.OpenCollar.hasFraming_of_finite_compl`: framings of `X` from framings of the complement
  of a finite set.
-/

noncomputable section

open Set Function Topology Manifold TauCeti

open scoped ContDiff Manifold

namespace TopComb

/-- **A smooth function that moves the half-line away from zero**: `h` is strictly increasing with
nonzero derivative, `h(0) > 0`, and `h(t) = t` for `t ≥ ε / 2`. -/
theorem exists_strictMono_squeeze {ε : ℝ} (hε : 0 < ε) : ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
    StrictMono h ∧ (∀ t, deriv h t ≠ 0) ∧ 0 < h 0 ∧ ∀ t, ε / 2 ≤ t → h t = t := by
  let φ : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have h1 : ContDiff ℝ ∞ φ := φ.contDiff
  have h1' : Differentiable ℝ φ := h1.differentiable (by simp)
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.deriv.exists_bound_of_continuous
    (h1.continuous_deriv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hδ : (0 : ℝ) < (C + 1)⁻¹ := by positivity
  have hd : ∀ t, HasDerivAt (fun t ↦ t + (C + 1)⁻¹ * φ t) (1 + (C + 1)⁻¹ * deriv φ t) t := fun t ↦
    (hasDerivAt_id t).add ((h1' t).hasDerivAt.const_mul _)
  have hpos : ∀ t, 0 < 1 + (C + 1)⁻¹ * deriv φ t := fun t ↦ by
    have h2 : -C ≤ deriv φ t := (abs_le.1 (hC t)).1
    have h3 : (C + 1)⁻¹ * (C + 1) = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith
  refine ⟨fun t ↦ t + (C + 1)⁻¹ * φ t, contDiff_id.add (contDiff_const.mul h1),
    strictMono_of_deriv_pos fun t ↦ ?_, fun t ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · rw [(hd t).deriv]
    exact hpos t
  · rw [(hd t).deriv]
    exact (hpos t).ne'
  · have : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
    simpa [this] using hδ
  · have : φ t = 0 := φ.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact ht)
    simp [this]

namespace OpenCollar

section Squeeze

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] (c : OpenCollar X S) (h : ℝ → ℝ)

open Classical in
/-- The map `(t, y) ↦ (h(t), y)` of the collar, extended by the identity. -/
def squeeze (x : X) : X := if c.dist x < c.size then c.param (h (c.dist x), c.proj x) else x

variable {h}

theorem squeeze_apply {x : X} (hx : c.dist x < c.size) :
    c.squeeze h x = c.param (h (c.dist x), c.proj x) := ite_eq_left hx

theorem squeeze_eq_self (h₁ : ∀ t, c.size / 2 ≤ t → h t = t) {x : X}
    (hx : c.size / 2 ≤ c.dist x) : c.squeeze h x = x := by
  by_cases h2 : c.dist x < c.size
  · rw [c.squeeze_apply h2, h₁ _ hx, c.param_dist x h2]
  · exact ite_eq_right h2

section

variable (hm : StrictMono h) (h₀ : 0 < h 0) (h₁ : ∀ t, c.size / 2 ≤ t → h t = t)

include hm h₀ h₁

theorem squeeze_mem_strip {t : ℝ} (ht : 0 < t) (ht' : t < c.size) : 0 < h t ∧ h t < c.size :=
  ⟨h₀.trans (hm ht), (hm ht').trans_eq (h₁ _ (half_le_self c.size_pos.le))⟩

theorem dist_squeeze (x : X) : c.dist (c.squeeze h x) = h (c.dist x) := by
  by_cases h2 : c.dist x < c.size
  · obtain ⟨h3, h4⟩ := c.squeeze_mem_strip hm h₀ h₁ (c.dist_pos x) h2
    rw [c.squeeze_apply h2, c.dist_param _ _ h3 h4]
  · have h3 : c.size / 2 ≤ c.dist x := (half_le_self c.size_pos.le).trans (not_lt.1 h2)
    rw [c.squeeze_eq_self h₁ h3, h₁ _ h3]

theorem injective_squeeze : Injective (c.squeeze h) := by
  intro x y hxy
  have h2 : c.dist x = c.dist y := hm.injective (by
    rw [← c.dist_squeeze hm h₀ h₁, ← c.dist_squeeze hm h₀ h₁, hxy])
  by_cases h3 : c.dist x < c.size
  · obtain ⟨h4, h5⟩ := c.squeeze_mem_strip hm h₀ h₁ (c.dist_pos x) h3
    have h6 := congrArg c.proj hxy
    rw [c.squeeze_apply h3, c.squeeze_apply (h2 ▸ h3), ← h2, c.proj_param _ _ h4 h5,
      c.proj_param _ _ h4 h5] at h6
    rw [← c.param_dist x h3, ← c.param_dist y (h2 ▸ h3), h2, h6]
  · have h4 : c.size / 2 ≤ c.dist x := (half_le_self c.size_pos.le).trans (not_lt.1 h3)
    rwa [c.squeeze_eq_self h₁ h4, c.squeeze_eq_self h₁ (h2 ▸ h4)] at hxy

theorem lt_dist_squeeze (x : X) : h 0 < c.dist (c.squeeze h x) := by
  rw [c.dist_squeeze hm h₀ h₁]
  exact hm (c.dist_pos x)

end

end Squeeze

section Smooth

variable {E F H S X V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace S] [ChartedSpace H S] [TopologicalSpace X] [ChartedSpace E X]

/-- The parametrization of a smooth collar as a partial diffeomorphism. -/
def paramDiffeomorph {c : OpenCollar X S} (hc : c.IsSmooth (E := E) J) :
    PartialDiffeomorph (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) (ℝ × S) X ∞ where
  toFun := c.param
  invFun x := (c.dist x, c.proj x)
  source := {q | 0 < q.1 ∧ q.1 < c.size}
  target := c.collarSet
  map_source' q hq := c.param_mem q.2 hq.1 hq.2
  map_target' x hx := ⟨c.dist_pos x, hx⟩
  left_inv' _ hq := Prod.ext (c.dist_param _ _ hq.1 hq.2) (c.proj_param _ _ hq.1 hq.2)
  right_inv' x hx := c.param_dist x hx
  open_source := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)
  open_target := c.isOpen_collarSet
  contMDiffOn_toFun := hc.param
  contMDiffOn_invFun := hc.dist.prodMk hc.proj

theorem IsSmooth.isLocalDiffeomorphAt_param {c : OpenCollar X S} (hc : c.IsSmooth (E := E) J)
    {q : ℝ × S} (hq : 0 < q.1) (hq' : q.1 < c.size) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) ∞ c.param q :=
  isLocalDiffeomorphAt_of_eqOn (Φ := paramDiffeomorph hc) ⟨hq, hq'⟩ fun _ _ ↦ rfl

theorem IsSmooth.isLocalDiffeomorphAt_dist_proj {c : OpenCollar X S}
    (hc : c.IsSmooth (E := E) J) {x : X} (hx : x ∈ c.collarSet) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod J) ∞ (fun x ↦ (c.dist x, c.proj x)) x :=
  isLocalDiffeomorphAt_of_eqOn (Φ := (paramDiffeomorph hc).symm) hx fun _ _ ↦ rfl

theorem IsSmooth.isLocalDiffeomorph_squeeze {c : OpenCollar X S} (hc : c.IsSmooth (E := E) J)
    {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) (hd : ∀ t, deriv h t ≠ 0) (hm : StrictMono h) (h₀ : 0 < h 0)
    (h₁ : ∀ t, c.size / 2 ≤ t → h t = t) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c.squeeze h) := by
  intro x
  by_cases hx : c.dist x < c.size
  · obtain ⟨h3, h4⟩ := c.squeeze_mem_strip hm h₀ h₁ (c.dist_pos x) hx
    have h5 := (hc.isLocalDiffeomorphAt_dist_proj hx).comp (K := 𝓘(ℝ, ℝ).prod J)
      (hg := IsLocalDiffeomorphAt.prodMap (isLocalDiffeomorph_of_deriv_ne_zero hs (by simp) hd _)
        ((Diffeomorph.refl J S ∞).isLocalDiffeomorph _))
    refine isLocalDiffeomorphAt_congr (h5.comp
      (hg := hc.isLocalDiffeomorphAt_param (q := (h (c.dist x), c.proj x)) h3 h4)) ?_
    filter_upwards [c.isOpen_collarSet.mem_nhds hx] with y hy using c.squeeze_apply hy
  · refine isLocalDiffeomorphAt_congr
      ((Diffeomorph.refl 𝓘(ℝ, E) X ∞).isLocalDiffeomorph x) ?_
    have : c.size / 2 < c.dist x := (half_lt_self c.size_pos).trans_le (not_lt.1 hx)
    filter_upwards [(isOpen_lt continuous_const c.continuous_dist).mem_nhds this] with y hy using
      c.squeeze_eq_self h₁ hy.le

variable [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] [ConnectedSpace X]
  [Nonempty S]

/-- **A manifold with a collared end embeds into the complement of a point.** -/
theorem exists_injective_avoiding_point {c : OpenCollar X S} (hc : c.IsSmooth (E := E) J) (p : X) :
    ∃ j : X → X, Injective j ∧ IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j ∧ ∀ x, j x ≠ p := by
  obtain ⟨h, hs, hm, hd, h₀, h₁⟩ := exists_strictMono_squeeze c.size_pos
  obtain ⟨y₀⟩ := ‹Nonempty S›
  have h2 : 0 < min (h 0) (c.size / 2) := lt_min h₀ (half_pos c.size_pos)
  obtain ⟨Φ, -, -, -, hΦ⟩ := exists_diffeotopy_final_apply_eq (I := 𝓘(ℝ, E)) (n := ∞) (m := ⊤)
    (by simp) (by simp) p (c.param (min (h 0) (c.size / 2), y₀))
  refine ⟨Φ.final.symm ∘ c.squeeze h,
    Φ.final.symm.injective.comp (c.injective_squeeze hm h₀ h₁), fun x ↦
    ((hc.isLocalDiffeomorph_squeeze hs hd hm h₀ h₁) x).comp
      (hg := Φ.final.symm.isLocalDiffeomorph _), fun x hx ↦ ?_⟩
  have h3 : c.squeeze h x = Φ.final p := by
    rw [← hx, comp_apply, Diffeomorph.apply_symm_apply]
  have h4 := c.lt_dist_squeeze hm h₀ h₁ x
  rw [h3, hΦ, c.dist_param _ _ h2 ((min_le_right _ _).trans_lt (half_lt_self c.size_pos))] at h4
  exact (min_le_left _ _).not_gt h4

/-- **A manifold with a collared end embeds into the complement of a finite set.** -/
theorem exists_injective_avoiding {c : OpenCollar X S} (hc : c.IsSmooth (E := E) J) {A : Set X}
    (hA : A.Finite) :
    ∃ j : X → X, Injective j ∧ IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j ∧ ∀ x, j x ∉ A := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨id, injective_id, (Diffeomorph.refl 𝓘(ℝ, E) X ∞).isLocalDiffeomorph,
      fun _ ↦ notMem_empty _⟩
  | @insert a A ha _ ih =>
    obtain ⟨j, hj, hd, hjA⟩ := ih
    by_cases h : ∃ b, j b = a
    · obtain ⟨b, rfl⟩ := h
      obtain ⟨j', hj', hd', hb⟩ := exists_injective_avoiding_point hc b
      refine ⟨j ∘ j', hj.comp hj', fun x ↦ (hd' x).comp (hg := hd _), fun x hx ↦ ?_⟩
      exact hx.elim (fun h ↦ hb x (hj h)) (hjA _)
    · exact ⟨j, hj, hd, fun x hx ↦ hx.elim (fun h' ↦ h ⟨x, h'⟩) (hjA x)⟩

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Framings and finite sets.** A connected manifold with a smooth collared end is framed if the
complement of a finite set is framed. -/
theorem hasFraming_of_finite_compl {c : OpenCollar X S} (hc : c.IsSmooth (E := E) J)
    {U : TopologicalSpace.Opens X} (hU : ((U : Set X)ᶜ).Finite) (h : HasFraming 𝓘(ℝ, E) U V W) :
    HasFraming 𝓘(ℝ, E) X V W := by
  obtain ⟨j, -, hd, hj⟩ := exists_injective_avoiding hc hU
  have hj' : ∀ x, j x ∈ U := fun x ↦ not_not.1 (hj x)
  refine h.of_isLocalDiffeomorph (f := fun x ↦ (⟨j x, hj' x⟩ : U)) fun x ↦ ?_
  exact IsLocalDiffeomorphAt.of_comp_left (f := ((↑) : U → X)) (hd x)
    (isLocalDiffeomorph_subtype_val _) (hd.contMDiff.continuous.subtype_mk _).continuousAt

end Smooth

end OpenCollar

end TopComb
