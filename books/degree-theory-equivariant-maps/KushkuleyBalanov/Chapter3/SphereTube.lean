module

public import KushkuleyBalanov.Chapter1.Actions
public import KushkuleyBalanov.Chapter3.Product
public import TopComb.TransformationGroups.SphereTube

/-!
# Chapter 3, §3.3. Invariant tubes for semifree representation spheres

For a nontrivial semifree action, the nonprincipal set is the unit sphere of
the fixed subspace. The norm of the orthogonal component measures the radial
coordinate in its invariant tube. The squared coordinate has a regular outer
level, and the radial arcs give an equivariant product structure on the
punctured tube. The retraction is smooth on an open neighborhood of the
closed tube.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.SphereTube Submodule Set Metric MulAction
open scoped Manifold ContDiff RealInnerProductSpace unitInterval

namespace KushkuleyBalanov

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : G →* E ≃ₗᵢ[ℝ] E)

local notation "S" => sphere (0 : E) 1

/-- The linear subspace fixed by the entire representation. -/
def sphereFixedSpace : Submodule ℝ E where
  carrier := {x | ∀ g : G, ρ g x = x}
  zero_mem' _ := map_zero _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' t x hx g := by rw [map_smul, hx g]

local notation "F₀" => sphereFixedSpace ρ

/-- A nontrivial semifree representation has precisely its fixed sphere as
the nonprincipal locus. -/
theorem nonprincipal_iff_mem_fixed [Finite G] (hne : ∃ g, ρ g ≠ 1)
    (hs : letI := orthogonalSphereMulAction ρ
          IsSemifreeAction G S) (x : S) :
    letI := orthogonalSphereMulAction ρ
    ¬ IsPrincipalOrbit G x ↔ (x : E) ∈ F₀ := by
  let _ := orthogonalSphereMulAction ρ
  rw [isPrincipalOrbit_orthogonalSphere_iff ρ x]
  constructor
  · intro h
    rcases hs x with ht | hb
    · exact fun g => congrArg Subtype.val (mem_stabilizer_iff.mp
        (show g ∈ stabilizer G x by rw [ht]; exact Subgroup.mem_top _))
    · apply False.elim
      refine h fun g hg => ?_
      have hmem := mem_stabilizer_iff.mpr hg
      rw [hb, Subgroup.mem_bot] at hmem
      exact hmem ▸ map_one ρ
  · intro hx h
    obtain ⟨g, hg⟩ := hne
    exact hg (h g (Subtype.ext (hx g)))

variable [FiniteDimensional ℝ E]

/-- Projection onto the fixed space is constant on orbits. -/
theorem sphereFixedSpace_project (g : G) (x : E) :
    (F₀).starProjection (ρ g x) = (F₀).starProjection x := by
  have hfix : ρ g ((F₀).starProjection x) = (F₀).starProjection x :=
    (F₀).starProjection_apply_mem x g
  refine eq_starProjection_of_mem_orthogonal ((F₀).starProjection_apply_mem x) ?_
  rw [← hfix, ← map_sub]
  intro u hu
  have he : ρ g u = u := hu g
  rw [← he, LinearIsometryEquiv.inner_map_map]
  exact sub_starProjection_mem_orthogonal x u hu

theorem sphereFixedSpace_normal (g : G) (x : E) :
    F₀ᗮ.starProjection (ρ g x) = ρ g (F₀ᗮ.starProjection x) := by
  rw [starProjection_orthogonal_val, starProjection_orthogonal_val, map_sub,
    sphereFixedSpace_project, show ρ g ((F₀).starProjection x) = (F₀).starProjection x from
      (F₀).starProjection_apply_mem x g]

theorem sphereTube_radius_invariant (g : G) (x : E) :
    radius F₀ (ρ g x) = radius F₀ x := by
  rw [radius, sphereFixedSpace_normal, LinearIsometryEquiv.norm_map]
  rfl

theorem sphereTube_base_equivariant (g : G) (x : E) :
    base F₀ (ρ g x) = ρ g (base F₀ x) := by
  rw [show ρ g (base F₀ x) = base F₀ x from base_mem F₀ x g,
    base, sphereFixedSpace_project]
  rfl

/-- The group translates an entire radial arc preserving its time parameter. -/
theorem sphereTube_arc_equivariant (g : G) (x : E) (t : ℝ) :
    arc F₀ (ρ g x) t = ρ g (arc F₀ x t) := by
  rw [arc, arc, sphereTube_base_equivariant, sphereFixedSpace_normal, map_add,
    map_smul, map_smul, NormedSpace.normalize, NormedSpace.normalize, map_smul,
    LinearIsometryEquiv.norm_map]

variable [Finite G] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] {r : ℝ}

/-- **Lemma A** (p. 60) for semifree representation spheres. For every radius
between zero and one the invariant tube has a smoothly embedded boundary. The collar
identifies the punctured closed tube with the boundary times `(0,r]`. -/
theorem lemma_A_orthogonal (hne : ∃ g, ρ g ≠ 1)
    (hs : letI := orthogonalSphereMulAction ρ
          IsSemifreeAction G S) (hr : 0 < r) (hr1 : r < 1) :
    letI := orthogonalSphereMulAction ρ
    let N := {x : S | ¬ IsPrincipalOrbit G x}
    let U := tube F₀ r
    IsOpen U ∧ N ⊆ U ∧ (∀ (g : G), ∀ x ∈ U, g • x ∈ U) ∧
      frontier U = level F₀ r ∧
      (∀ x ∈ frontier U,
        mfderiv (𝓡 n) 𝓘(ℝ) (fun z : S => radius F₀ z ^ 2) x ≠ 0) ∧
      (let A := frontier U
       ∃ _ : ChartedSpace (Fin (n - 1) → ℝ) A,
         IsManifold 𝓘(ℝ, Fin (n - 1) → ℝ) ∞ A ∧
         Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (n - 1) → ℝ) (𝓡 n) ∞
           ((↑) : A → S)) ∧
      punctured F₀ r = closure U \ N ∧
      ∃ c : (level F₀ r × Ioc (0 : ℝ) r) ≃ₜ punctured F₀ r,
        ∀ p, (c p).val.val = arc F₀ p.1.val p.2 := by
  let _ := orthogonalSphereMulAction ρ
  refine ⟨isOpen_tube F₀ r, ?_, ?_, frontier_tube F₀ hr hr1, ?_,
    smoothEmbedding_frontier_tube F₀ hr hr1, ?_, collar F₀ hr hr1, fun _ => rfl⟩
  · intro x hx
    have hf := (nonprincipal_iff_mem_fixed ρ hne hs x).mp hx
    exact ((radius_zero_iff F₀ x).mpr hf).trans_lt hr
  · intro g x hx
    exact (sphereTube_radius_invariant ρ g x).trans_lt hx
  · intro x hx
    rw [frontier_tube F₀ hr hr1] at hx
    change radius F₀ x = r at hx
    exact mfderiv_radius_sq_ne_zero x (hr.trans_eq hx.symm) (hx.trans_lt hr1)
  · ext x
    have hzero : radius F₀ x = 0 ↔ ¬ IsPrincipalOrbit G x :=
      (radius_zero_iff F₀ x).trans (nonprincipal_iff_mem_fixed ρ hne hs x).symm
    change (0 < radius F₀ x ∧ radius F₀ x ≤ r) ↔
      x ∈ closure (tube F₀ r) ∧ ¬ ¬ IsPrincipalOrbit G x
    rw [mem_closure_tube_iff F₀ hr hr1, ← hzero, and_comm]
    exact and_congr_right fun _ => ⟨ne_of_gt, (norm_nonneg _).lt_of_ne'⟩

/-- **Remark 3.2** (p. 60) for semifree representation spheres. Normalized
projection is an equivariant retraction onto the nonprincipal locus, constant
on each closed radial arc. Its ambient vector-valued expression extends
smoothly across the boundary. -/
theorem remark_3_2_orthogonal (hne : ∃ g, ρ g ≠ 1)
    (hs : letI := orthogonalSphereMulAction ρ
          IsSemifreeAction G S) (hr : 0 < r) (hr1 : r < 1) :
    letI := orthogonalSphereMulAction ρ
    let N := {x : S | ¬ IsPrincipalOrbit G x}
    ∃ π : C(↥(closure (tube F₀ r)), ↥N),
      (∀ x, (π x).val.val = base F₀ x.val) ∧
      (∀ x, x.val ∈ N → (π x).val = x.val) ∧
      (∀ (g : G) x y, g • x.val = y.val → g • (π x).val = (π y).val) ∧
      (∀ (z : level F₀ r) (t : Icc (0 : ℝ) r),
        (π (radialFamily F₀ hr hr1 (z, t))).val.val = base F₀ z.val) ∧
      ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (fun x : S => base F₀ x) (tube F₀ 1) := by
  let _ := orthogonalSphereMulAction ρ
  have ht (x : closure (tube F₀ r)) : radius F₀ x.val < 1 :=
    ((mem_closure_tube_iff F₀ hr hr1 _).mp x.property).trans_lt hr1
  let b (x : closure (tube F₀ r)) : S :=
    ⟨base F₀ x.val, mem_sphere_zero_iff_norm.mpr
      (base_norm F₀ (norm_eq_of_mem_sphere x.val) (ht x))⟩
  have hb (x) : ¬ IsPrincipalOrbit G (b x) :=
    (nonprincipal_iff_mem_fixed ρ hne hs (b x)).mpr (base_mem F₀ _)
  have hc : Continuous (fun x : closure (tube F₀ r) => base F₀ x.val) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (contDiffAt_base F₀ (norm_eq_of_mem_sphere x.val) (ht x)).continuousAt.comp
      (f := fun y : closure (tube F₀ r) => y.val.val)
      continuous_subtype_val.subtype_val.continuousAt
  refine ⟨⟨fun x => ⟨b x, hb x⟩, (hc.subtype_mk _).subtype_mk _⟩, fun _ => rfl,
    ?_, ?_, ?_, contMDiffOn_base F₀⟩
  · intro x hx
    exact Subtype.ext (base_eq_self F₀ (norm_eq_of_mem_sphere x.val)
      ((nonprincipal_iff_mem_fixed ρ hne hs x.val).mp hx))
  · intro g x y h
    apply Subtype.ext
    change ρ g (base F₀ x.val) = base F₀ y.val
    rw [← sphereTube_base_equivariant, show ρ g x.val = (y.val : E) from
      congrArg Subtype.val h]
  · intro z t
    exact base_arc F₀ z.val t.property.1 (t.property.2.trans_lt hr1)


omit [Fact (Module.finrank ℝ E = n + 1)] in
/-- Tubes as in Lemma A can be taken inside any prescribed open neighborhood.
Compactness gives a positive minimum radius away from that neighborhood. -/
theorem exists_small_sphereTube (hne : ∃ g, ρ g ≠ 1)
    (hs : letI := orthogonalSphereMulAction ρ
          IsSemifreeAction G S) {W : Set S} (ho : IsOpen W)
    (hw : letI := orthogonalSphereMulAction ρ
          {x : S | ¬ IsPrincipalOrbit G x} ⊆ W) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ closure (tube F₀ r) ⊆ W := by
  let _ := orthogonalSphereMulAction ρ
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  rcases Wᶜ.eq_empty_or_nonempty with he | hne'
  · refine ⟨1 / 2, by norm_num, by norm_num, fun x _ => ?_⟩
    by_contra hx
    exact notMem_empty x (he.le hx)
  obtain ⟨x, hx, hmin⟩ := ho.isClosed_compl.isCompact.exists_isMinOn hne'
    ((continuous_radius F₀).comp continuous_subtype_val).continuousOn
  have hpos : 0 < radius F₀ x := by
    refine (norm_nonneg _).lt_of_ne fun h => hx (hw ?_)
    exact (nonprincipal_iff_mem_fixed ρ hne hs x).mpr ((radius_zero_iff F₀ _).mp h.symm)
  have hp := half_pos (lt_min hpos one_pos)
  have hlt := half_lt_self (lt_min hpos one_pos)
  have h1 := hlt.trans_le (min_le_right _ _)
  refine ⟨_, hp, h1, fun y hy => ?_⟩
  by_contra hy'
  exact ((mem_closure_tube_iff F₀ hp h1 y).mp hy).not_gt
    (hlt.trans_le ((min_le_left _ _).trans (hmin hy')))

omit [Fact (Module.finrank ℝ E = n + 1)] in
/-- A strong equivariant deformation of the closed tube onto the nonprincipal
sphere. At time `t` it multiplies the radial coordinate by `1 - t`. -/
theorem sphereTube_strong_deformation (hne : ∃ g, ρ g ≠ 1)
    (hs : letI := orthogonalSphereMulAction ρ
          IsSemifreeAction G S) (hr : 0 < r) (hr1 : r < 1) :
    letI := orthogonalSphereMulAction ρ
    let D := closure (tube F₀ r)
    ∃ H : C(I × ↥D, ↥D), (∀ x, H (0, x) = x) ∧
      (∀ x, ¬ IsPrincipalOrbit G (H (1, x)).val) ∧
      (∀ (x : D) t, ¬ IsPrincipalOrbit G x.val → H (t, x) = x) ∧
      (∀ (g : G) (x y : D) t, g • x.val = y.val → g • (H (t, x)).val = (H (t, y)).val) ∧
      ∀ (x : D) (t : I), (H (t, x)).val.val =
        arc F₀ x.val ((1 - (t : ℝ)) * radius F₀ x.val) := by
  let _ := orthogonalSphereMulAction ρ
  let D := closure (tube F₀ r)
  let v (p : I × ↥D) := p.2.val.val
  let a (p : I × ↥D) := 1 - (p.1 : ℝ)
  let d (p : I × ↥D) := a p * radius F₀ (v p)
  let Y (p : I × ↥D) := arc F₀ (v p) (d p)
  have hbound (x : D) := (mem_closure_tube_iff F₀ hr hr1 x.val).mp x.property
  have hc : Continuous Y := by
    have hv : Continuous v := continuous_snd.subtype_val.subtype_val
    have ha : Continuous a := continuous_const.sub continuous_fst.subtype_val
    have hd : Continuous d := ha.mul ((continuous_radius F₀).comp hv)
    have hb : Continuous (fun p => base F₀ (v p)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (contDiffAt_base F₀ (norm_eq_of_mem_sphere p.2.val)
          ((hbound p.2).trans_lt hr1)).continuousAt.comp (f := v) hv.continuousAt
    -- Cancel the normalizing denominator before taking the limit at the central sphere.
    have he : Y = fun p => Real.sqrt (1 - d p ^ 2) • base F₀ (v p) +
        a p • F₀ᗮ.starProjection (v p) := by
      funext p
      simp only [Y, arc, d, radius, mul_smul, NormedSpace.norm_smul_normalize]
    rw [he]
    exact ((continuous_const.sub (hd.pow 2)).sqrt.smul hb).add
      (ha.smul (F₀ᗮ.starProjection.continuous.comp hv))
  have hfix (p : I × ↥D) (hz : radius F₀ (v p) = 0) : Y p = v p := by
    dsimp only [Y, d]
    rw [hz, mul_zero, arc_zero]
    exact base_eq_self F₀ (norm_eq_of_mem_sphere p.2.val) ((radius_zero_iff F₀ _).mp hz)
  have hy (p : I × ↥D) : ‖Y p‖ = 1 ∧ radius F₀ (Y p) ≤ r := by
    rcases (show 0 ≤ radius F₀ (v p) from norm_nonneg _).eq_or_lt with hz | hp
    · rw [hfix p hz.symm]
      exact ⟨norm_eq_of_mem_sphere p.2.val, hbound _⟩
    have hd : 0 ≤ d p := mul_nonneg (sub_nonneg.mpr p.1.property.2) hp.le
    have hle : d p ≤ r := (mul_le_of_le_one_left hp.le
      (sub_le_self 1 p.1.property.1)).trans (hbound p.2)
    exact ⟨arc_norm (norm_eq_of_mem_sphere p.2.val) hp ((hbound _).trans_lt hr1)
      hd (hle.trans_lt hr1), (radius_arc hp hd).trans_le hle⟩
  let H : C(I × ↥D, ↥D) :=
    ⟨fun p => ⟨⟨Y p, mem_sphere_zero_iff_norm.mpr (hy p).1⟩,
      (mem_closure_tube_iff F₀ hr hr1 _).mpr (hy p).2⟩, (hc.subtype_mk _).subtype_mk _⟩
  refine ⟨H, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · intro x
    refine Subtype.ext (Subtype.ext ?_)
    change arc F₀ x.val ((1 - (0 : ℝ)) * radius F₀ x.val) = x.val.val
    rw [sub_zero, one_mul, arc_self F₀ (norm_eq_of_mem_sphere x.val)]
  · intro x
    apply (nonprincipal_iff_mem_fixed ρ hne hs _).mpr
    change arc F₀ x.val ((1 - (1 : ℝ)) * radius F₀ x.val) ∈ F₀
    rw [sub_self, zero_mul, arc_zero]
    exact base_mem _ _
  · intro x t hx
    exact Subtype.ext (Subtype.ext (hfix (t, x)
      ((radius_zero_iff F₀ _).mpr ((nonprincipal_iff_mem_fixed ρ hne hs x.val).mp hx))))
  · intro g x y t h
    apply Subtype.ext
    change ρ g (arc F₀ x.val ((1 - (t : ℝ)) * radius F₀ x.val)) =
      arc F₀ y.val ((1 - (t : ℝ)) * radius F₀ y.val)
    rw [← show ρ g x.val = (y.val : E) from congrArg Subtype.val h,
      sphereTube_radius_invariant, sphereTube_arc_equivariant]

end KushkuleyBalanov
