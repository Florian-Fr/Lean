module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

/-!
# Maps of a sphere to a topological group

Let `E` be a real inner product space, `ρ` the reflection in `e^⊥`, `‖e‖ = 1`, and let `G` be a
topological group.

* `TopComb.homotopic_mul_reflection`: for a map `α : E ∖ 0 → G` with `α(-e) = 1` the product of
  `α ∘ ρ` and `α` is homotopic to `1` on the unit sphere;
* `TopComb.homotopic_one_of_reflections`: the map `y ↦ α(ρ y) r(e) r(y) α(y)⁻¹` is homotopic to `1`
  if `α · α` is homotopic to `1` and `r(e)² = 1`, where `r` is defined on `F ∖ 0` for a space `F`
  larger than `E`.
-/

noncomputable section

open Set Metric Function Module

open scoped unitInterval RealInnerProductSpace

namespace TopComb

section Group

variable {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

theorem _root_.ContinuousMap.Homotopic.group_mul {f f' g g' : C(X, G)} (h : f.Homotopic f')
    (h' : g.Homotopic g') : (f * g).Homotopic (f' * g') :=
  (ContinuousMap.Homotopic.refl (⟨fun p ↦ p.1 * p.2, continuous_mul⟩ : C(G × G, G))).comp
    (h.prodMk h')

theorem _root_.ContinuousMap.Homotopic.group_inv {f f' : C(X, G)} (h : f.Homotopic f') :
    f⁻¹.Homotopic f'⁻¹ :=
  (ContinuousMap.Homotopic.refl (⟨fun p ↦ p⁻¹, continuous_inv⟩ : C(G, G))).comp h

end Group

section Segments

variable {X F : Type*} [TopologicalSpace X] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousSMul ℝ F]

/-- Two maps to `F ∖ 0` are homotopic if the segments between their values do not contain `0`. -/
theorem homotopic_of_segment {f g : C(X, {v : F // v ≠ 0})}
    (h : ∀ x (t : ℝ), 0 ≤ t → t ≤ 1 → (1 - t) • (f x : F) + t • (g x : F) ≠ 0) :
    f.Homotopic g :=
  ⟨{ toFun p := ⟨(1 - (p.1 : ℝ)) • (f p.2 : F) + (p.1 : ℝ) • (g p.2 : F), h _ _ p.1.2.1 p.1.2.2⟩
     continuous_toFun := by fun_prop
     map_zero_left x := Subtype.ext (by simp)
     map_one_left x := Subtype.ext (by simp) }⟩

end Segments

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  {e : E}

/-- The inclusion of the unit sphere in `E ∖ 0`. -/
def unitSphereIncl (E : Type*) [NormedAddCommGroup E] : C(sphere (0 : E) 1, {v : E // v ≠ 0}) where
  toFun y := ⟨y, ne_zero_of_mem_unit_sphere y⟩

/-- The inclusion of the unit sphere of `E` in `(E × F) ∖ 0`. -/
def unitSphereInclLeft (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F] :
    C(sphere (0 : E) 1, {v : E × F // v ≠ 0}) where
  toFun y := ⟨(y, 0), fun h ↦ ne_zero_of_mem_unit_sphere y (congrArg Prod.fst h)⟩

/-- The reflection `v ↦ v - 2 ⟨e, v⟩ e` of the unit sphere. -/
def unitSphereReflection (he : ‖e‖ = 1) : C(sphere (0 : E) 1, sphere (0 : E) 1) where
  toFun y := ⟨y - (2 * ⟪e, (y : E)⟫) • e, by
    have hy : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sub_sq_real,
      inner_smul_right, norm_smul, mul_pow, he, hy, Real.norm_eq_abs, sq_abs, real_inner_comm]
    ring⟩

theorem inner_unitSphereReflection (he : ‖e‖ = 1) (y : sphere (0 : E) 1) :
    ⟪e, (unitSphereReflection he y : E)⟫ = -⟪e, (y : E)⟫ := by
  change ⟪e, (y : E) - (2 * ⟪e, (y : E)⟫) • e⟫ = _
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

/-- The segment from a unit vector `y` to `p y - (1 - p) e`, `p = max(0, ⟨e, y⟩)`. -/
theorem segment_neg_ne_zero (he : ‖e‖ = 1) (y : sphere (0 : E) 1) {t : ℝ} (h₀ : 0 ≤ t)
    (h₁ : t ≤ 1) :
    (1 - t) • (y : E) + t • (max 0 ⟪e, (y : E)⟫ • (y : E) - (1 - max 0 ⟪e, (y : E)⟫) • e) ≠ 0 := by
  intro h
  have hy : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  have hq : ⟪e, (y : E)⟫ ≤ 1 := by simpa [he, hy] using real_inner_le_norm e (y : E)
  set p := max 0 ⟪e, (y : E)⟫ with hp
  have hp₀ : 0 ≤ p := le_max_left _ _
  have hp₁ : p ≤ 1 := max_le zero_le_one hq
  have hc₀ : 0 ≤ t * (1 - p) := mul_nonneg h₀ (sub_nonneg.2 hp₁)
  have hc₁ : t * (1 - p) ≤ 1 := by nlinarith
  have h1 : (1 - t * (1 - p)) • (y : E) = (t * (1 - p)) • e :=
    sub_eq_zero.1 (.trans (by module) h)
  have h2 := congrArg norm h1
  rw [norm_smul, norm_smul, hy, he, Real.norm_of_nonneg hc₀, Real.norm_of_nonneg (by linarith)]
    at h2
  have h3 : t * (1 - p) = 1 / 2 := by linarith
  rw [h3] at h1
  have h4 : (y : E) = e := by
    have h5 := congrArg ((2 : ℝ) • ·) h1
    simp only [smul_smul] at h5
    norm_num at h5
    exact h5
  have h5 : p = 1 := by
    rw [hp, h4, real_inner_self_eq_norm_sq, he]
    norm_num
  rw [h5] at h3
  norm_num at h3

/-- The map `y ↦ p y - (1 - p) e`, `p = max(0, ⟨e, y⟩)`. It is `-e` on a half sphere. -/
def pushHalf (he : ‖e‖ = 1) : C(sphere (0 : E) 1, {v : E // v ≠ 0}) where
  toFun y := ⟨max 0 ⟪e, (y : E)⟫ • (y : E) - (1 - max 0 ⟪e, (y : E)⟫) • e, by
    simpa using segment_neg_ne_zero he y zero_le_one le_rfl⟩

theorem homotopic_pushHalf (he : ‖e‖ = 1) : (unitSphereIncl E).Homotopic (pushHalf he) :=
  homotopic_of_segment fun y _ h h' ↦ segment_neg_ne_zero he y h h'

/-- The folding map `y ↦ y + (|q| - q) e`, `q = ⟨e, y⟩`, of the sphere onto a half sphere. -/
def sphereFold (he : ‖e‖ = 1) : C(sphere (0 : E) 1, sphere (0 : E) 1) where
  toFun y := ⟨y + (|⟪e, (y : E)⟫| - ⟪e, (y : E)⟫) • e, by
    have hy : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real,
      inner_smul_right, norm_smul, mul_pow, he, hy, Real.norm_eq_abs, sq_abs,
      real_inner_comm e (y : E)]
    have := sq_abs ⟪e, (y : E)⟫
    linear_combination this⟩

theorem inner_sphereFold (he : ‖e‖ = 1) (y : sphere (0 : E) 1) :
    ⟪e, (sphereFold he y : E)⟫ = |⟪e, (y : E)⟫| := by
  change ⟪e, (y : E) + (|⟪e, (y : E)⟫| - ⟪e, (y : E)⟫) • e⟫ = _
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

/-- **The reflection inverts the homotopy classes.** -/
theorem homotopic_mul_reflection (he : ‖e‖ = 1) (hE : 1 < finrank ℝ E)
    (α : C({v : E // v ≠ 0}, G)) (hα : ∀ v : {v : E // v ≠ 0}, (v : E) = -e → α v = 1) :
    (α.comp ((unitSphereIncl E).comp (unitSphereReflection he)) *
      α.comp (unitSphereIncl E)).Homotopic 1 := by
  have he₀ : e ≠ 0 := norm_ne_zero_iff.1 (he.trans_ne one_ne_zero)
  have r := ContinuousMap.Homotopic.refl α
  have h1 := r.comp (homotopic_pushHalf he)
  have h2 := r.comp ((homotopic_pushHalf he).comp (.refl (unitSphereReflection he)))
  refine (h2.group_mul h1).trans ?_
  have h3 : α.comp ((pushHalf he).comp (unitSphereReflection he)) * α.comp (pushHalf he) =
      α.comp ((pushHalf he).comp (sphereFold he)) := by
    ext y
    change α (pushHalf he (unitSphereReflection he y)) * α (pushHalf he y) =
      α (pushHalf he (sphereFold he y))
    rcases le_total 0 ⟪e, (y : E)⟫ with hq | hq
    · rw [hα (pushHalf he (unitSphereReflection he y)), one_mul]
      · refine congrArg (fun z ↦ α (pushHalf he z)) (Subtype.ext ?_)
        change (y : E) = y + (|⟪e, (y : E)⟫| - ⟪e, (y : E)⟫) • e
        rw [abs_of_nonneg hq, sub_self, zero_smul, add_zero]
      · change max 0 ⟪e, (unitSphereReflection he y : E)⟫ • (unitSphereReflection he y : E) -
          (1 - max 0 ⟪e, (unitSphereReflection he y : E)⟫) • e = -e
        rw [inner_unitSphereReflection, max_eq_left (neg_nonpos.2 hq)]
        simp
    · rw [hα (pushHalf he y), mul_one]
      · refine congrArg (fun z ↦ α (pushHalf he z)) (Subtype.ext ?_)
        change (y : E) - (2 * ⟪e, (y : E)⟫) • e = y + (|⟪e, (y : E)⟫| - ⟪e, (y : E)⟫) • e
        rw [abs_of_nonpos hq]
        module
      · change max 0 ⟪e, (y : E)⟫ • (y : E) - (1 - max 0 ⟪e, (y : E)⟫) • e = -e
        rw [max_eq_left hq]
        simp
  rw [h3]
  refine (r.comp ((homotopic_pushHalf he).symm.comp (.refl (sphereFold he)))).trans ?_
  -- the half sphere is contractible in the complement of the origin
  obtain ⟨z, hz⟩ := exists_linearIndependent_pair_of_one_lt_finrank hE he₀
  rw [LinearIndependent.pair_iff] at hz
  have hz₀ : z ≠ 0 := fun h ↦ one_ne_zero (hz 0 1 (by simp [h])).2
  let c : {v : E // v ≠ 0} → C(sphere (0 : E) 1, {v : E // v ≠ 0}) := .const _
  have h4 : ((unitSphereIncl E).comp (sphereFold he)).Homotopic (c ⟨e, he₀⟩) := by
    refine homotopic_of_segment fun y t ht ht' h ↦ ?_
    change (1 - t) • (sphereFold he y : E) + t • e = 0 at h
    have h5 := congrArg (inner ℝ e) h
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_sphereFold,
      real_inner_self_eq_norm_sq, he, inner_zero_right] at h5
    have h6 := mul_nonneg (sub_nonneg.2 ht') (abs_nonneg ⟪e, (y : E)⟫)
    have h7 : t = 0 := by nlinarith
    rw [h7, sub_zero, one_smul, zero_smul, add_zero] at h
    exact ne_zero_of_mem_unit_sphere _ h
  have h5 : (c ⟨e, he₀⟩).Homotopic (c ⟨z, hz₀⟩) := by
    refine homotopic_of_segment fun y t ht ht' h ↦ ?_
    have := hz _ _ h
    linarith [this.1, this.2]
  have h6 : (c ⟨-e, neg_ne_zero.2 he₀⟩).Homotopic (c ⟨z, hz₀⟩) := by
    refine homotopic_of_segment fun y t ht ht' h ↦ ?_
    have := hz (-(1 - t)) t (by rw [← h]; change _ = (1 - t) • (-e) + t • z; module)
    linarith [this.1, this.2]
  have h7 : α.comp (c ⟨-e, neg_ne_zero.2 he₀⟩) = 1 := ContinuousMap.ext fun _ ↦ hα _ rfl
  exact h7 ▸ r.comp ((h4.trans h5).trans h6.symm)

/-- **The comparison of the framings on the neck of a double.** -/
theorem homotopic_one_of_reflections [Nontrivial F] (he : ‖e‖ = 1) (hE : 1 < finrank ℝ E)
    (α : C({v : E // v ≠ 0}, G)) (hα : ∀ v : {v : E // v ≠ 0}, (v : E) = -e → α v = 1)
    (hαα : (α.comp (unitSphereIncl E) * α.comp (unitSphereIncl E)).Homotopic 1)
    (r : C({v : E × F // v ≠ 0}, G)) {r₀ : G}
    (hr : ∀ v : {v : E × F // v ≠ 0}, (v : E × F) = (e, 0) → r v = r₀) (hr₀ : r₀ * r₀ = 1) :
    (α.comp ((unitSphereIncl E).comp (unitSphereReflection he)) * (.const _ r₀ *
      r.comp (unitSphereInclLeft E F)) * (α.comp (unitSphereIncl E))⁻¹).Homotopic 1 := by
  have h1 := homotopic_mul_reflection he hE α hα
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : F)
  have he₀ : e ≠ 0 := norm_ne_zero_iff.1 (he.trans_ne one_ne_zero)
  -- the reflections are homotopic to a constant map
  let c : C(sphere (0 : E) 1, {v : E × F // v ≠ 0}) :=
    .const _ ⟨(0, f₀), fun h ↦ hf₀ (congrArg Prod.snd h)⟩
  let c' : C(sphere (0 : E) 1, {v : E × F // v ≠ 0}) :=
    .const _ ⟨(e, 0), fun h ↦ he₀ (congrArg Prod.fst h)⟩
  have key : ∀ (u : E) (t : ℝ), u ≠ 0 → (1 - t) • (u, (0 : F)) + t • ((0 : E), f₀) ≠ 0 := by
    intro u t hu h
    have h3 : t • f₀ = 0 := by simpa using congrArg Prod.snd h
    have h4 : (1 - t) • u = 0 := by simpa using congrArg Prod.fst h
    rw [(smul_eq_zero.1 h3).resolve_right hf₀, sub_zero, one_smul] at h4
    exact hu h4
  have h2 : (unitSphereInclLeft E F).Homotopic c' :=
    .trans (homotopic_of_segment (g := c) fun y t _ _ ↦ key _ t (ne_zero_of_mem_unit_sphere y))
      (.symm (homotopic_of_segment (g := c) fun y t _ _ ↦ key _ t he₀))
  have h3 := (ContinuousMap.Homotopic.refl r).comp h2
  have h4 : r.comp c' = .const _ r₀ := ContinuousMap.ext fun _ ↦ hr _ rfl
  rw [h4] at h3
  have h5 := (ContinuousMap.Homotopic.refl (ContinuousMap.const (sphere (0 : E) 1) r₀)).group_mul h3
  have h6 : ContinuousMap.const (sphere (0 : E) 1) r₀ * .const _ r₀ = 1 :=
    ContinuousMap.ext fun _ ↦ hr₀
  rw [h6] at h5
  set a := α.comp (unitSphereIncl E)
  set b := α.comp ((unitSphereIncl E).comp (unitSphereReflection he))
  have h7 : b.Homotopic a⁻¹ := by simpa using h1.group_mul (.refl a⁻¹)
  have h8 := (h7.group_mul h5).group_mul (.refl a⁻¹)
  refine h8.trans ?_
  have h9 := hαα.group_inv
  simpa [mul_inv_rev] using h9

end TopComb
