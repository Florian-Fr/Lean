module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import TopComb.Kneser.SphereTransfer
public import TopComb.PolytopeTverberg.Affine.DeletedJoins

/-!
# Joins of spheres

Let `𝓕` be a face family whose union is homeomorphic to the unit sphere of `ℝ^N`. The union of the
joins `F₁ * ⋯ * F_r` of members of `𝓕`, the `r`-fold join of the union, is homeomorphic to the unit
sphere of `ℝ^{rN}`:

* `TopComb.PolytopeTverberg.nonempty_homeomorph_sUnion_joinFaces`.

The map sends `t₁ x₁ ⊕ ⋯ ⊕ t_r x_r` to `(t₁ h(x₁), …, t_r h(x_r))`, where `h` is the given
homeomorphism, and its values are the vectors `(w₁, …, w_r)` with `|w₁| + ⋯ + |w_r| = 1`. For the
boundary `∂P` of a simplicial ball of dimension `N` this is the homeomorphism
`(∂P)^{*r} ≅ S^{rN-1}` in the proof of Lemma 3.2 of arXiv:2609.12483.

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Section 6.
-/

@[expose] public section

open Set Convex Module TopComb.Polytopes Filter Topology

namespace TopComb.PolytopeTverberg

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `t₁ x₁ ⊕ ⋯ ⊕ t_r x_r ↦ (t₁ g(x₁), …, t_r g(x_r))`. -/
noncomputable def joinScaling {W : Type*} [AddCommGroup W] [Module ℝ W] (g : E → W)
    (z : JoinSpace ι E) (i : ι) : W := (z i).1 • g ((z i).1⁻¹ • (z i).2)

omit [Fintype ι] in
/-- The map is continuous for a bounded function that is continuous on a set `S`, on the points
`t₁ x₁ ⊕ ⋯ ⊕ t_r x_r` with `x_i ∈ S` whenever `t_i ≠ 0`. -/
theorem continuousOn_joinScaling {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : E → W}
    {S : Set E} (hg : ContinuousOn g S) (hg1 : ∀ x, ‖g x‖ ≤ 1) {X : Set (JoinSpace ι E)}
    (hX : ∀ z ∈ X, ∀ i, (z i).1 ≠ 0 → (z i).1⁻¹ • (z i).2 ∈ S) :
    ContinuousOn (joinScaling g) X := by
  refine continuousOn_pi.2 fun i z hz => ?_
  have hfst : Continuous fun z : JoinSpace ι E => (z i).1 := by fun_prop
  have hsnd : Continuous fun z : JoinSpace ι E => (z i).2 := by fun_prop
  by_cases h0 : (z i).1 = 0
  · have h1 : joinScaling g z i = 0 := by rw [joinScaling, h0, zero_smul]
    rw [ContinuousWithinAt, h1]
    refine squeeze_zero_norm (a := fun z : JoinSpace ι E => |(z i).1|) (fun y => ?_) ?_
    · rw [joinScaling, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg1 _)
    · have h2 := (hfst.abs.tendsto z).mono_left (nhdsWithin_le_nhds (s := X))
      rwa [h0, abs_zero] at h2
  · have h1 : ContinuousWithinAt (fun z : JoinSpace ι E => (z i).1⁻¹ • (z i).2)
        (X ∩ {z | (z i).1 ≠ 0}) z :=
      ((hfst.continuousAt.inv₀ h0).smul hsnd.continuousAt).continuousWithinAt
    have h2 : ContinuousWithinAt (fun z => joinScaling g z i) (X ∩ {z | (z i).1 ≠ 0}) z :=
      hfst.continuousAt.continuousWithinAt.smul
        (ContinuousWithinAt.comp (g := g) (t := S) (hg _ (hX z hz i h0)) h1
          fun y hy => hX y hy.1 i hy.2)
    exact (continuousWithinAt_inter ((isOpen_ne_fun hfst continuous_const).mem_nhds h0)).1 h2

/-- **Joins of spheres are spheres.** If the union of a face family is homeomorphic to the unit
sphere of `ℝ^N`, the union of the joins of `r` members is homeomorphic to the unit sphere of
`ℝ^{rN}`. -/
theorem nonempty_homeomorph_sUnion_joinFaces {ι : Type} [Fintype ι] [DecidableEq ι]
    {𝓕 : Set (Set E)} (h𝓕 : IsFaceFamily 𝓕) {N m : ℕ}
    (h : ↥(⋃₀ 𝓕) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    (hm : Fintype.card ι * N = m) :
    Nonempty (↥(⋃₀ joinFaces ι 𝓕) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  classical
  let W := EuclideanSpace ℝ (Fin N)
  let g : E → W := fun x => if hx : x ∈ ⋃₀ 𝓕 then (h ⟨x, hx⟩ : W) else 0
  have hgh : ∀ x (hx : x ∈ ⋃₀ 𝓕), g x = h ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  have hg0 : ∀ x ∈ ⋃₀ 𝓕, ‖g x‖ = 1 := fun x hx => by
    rw [hgh x hx]
    exact mem_sphere_zero_iff_norm.1 (h ⟨x, hx⟩).2
  have hg1 : ∀ x, ‖g x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ ⋃₀ 𝓕
    · exact (hg0 x hx).le
    · rw [show g x = 0 from dite_eq_right hx, norm_zero]
      exact zero_le_one
  have hgc : ContinuousOn g (⋃₀ 𝓕) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (⋃₀ 𝓕).domRestrict g = fun x => (h x : W) := funext fun x => hgh x.1 x.2
    rw [this]
    exact continuous_subtype_val.comp h.continuous
  -- the points of the join
  have hmem : ∀ z : JoinSpace ι E, z ∈ ⋃₀ joinFaces ι 𝓕 ↔ ∑ i, (z i).1 = 1 ∧ ∀ i, 0 ≤ (z i).1 ∧
      ((z i).1 = 0 → (z i).2 = 0) ∧ ((z i).1 ≠ 0 → (z i).1⁻¹ • (z i).2 ∈ ⋃₀ 𝓕) := by
    intro z
    constructor
    · rintro ⟨_, ⟨F, hF, rfl⟩, hz⟩
      obtain ⟨h1, h2⟩ := (mem_joinHull_iff fun i => h𝓕.convex (hF i)).1 hz
      exact ⟨h1, fun i => ⟨(h2 i).1, (h2 i).2.1, fun hi => ⟨F i, hF i, (h2 i).2.2 hi⟩⟩⟩
    · rintro ⟨h1, h2⟩
      have h3 : ∀ i, ∃ F ∈ 𝓕, (z i).1 ≠ 0 → (z i).1⁻¹ • (z i).2 ∈ F := fun i => by
        by_cases hi : (z i).1 = 0
        · exact ⟨∅, h𝓕.empty_mem, fun h => absurd hi h⟩
        · obtain ⟨F, hF, hz⟩ := (h2 i).2.2 hi
          exact ⟨F, hF, fun _ => hz⟩
      choose F hF hz using h3
      exact ⟨_, ⟨F, hF, rfl⟩, (mem_joinHull_iff fun i => h𝓕.convex (hF i)).2
        ⟨h1, fun i => ⟨(h2 i).1, (h2 i).2.1, hz i⟩⟩⟩
  have hnorm : ∀ z ∈ ⋃₀ joinFaces ι 𝓕, ∀ i, ‖joinScaling g z i‖ = (z i).1 := fun z hz i => by
    obtain ⟨-, h2⟩ := (hmem z).1 hz
    rw [joinScaling, norm_smul, Real.norm_of_nonneg (h2 i).1]
    by_cases hi : (z i).1 = 0
    · rw [hi, zero_mul]
    · rw [hg0 _ ((h2 i).2.2 hi), mul_one]
  -- the homeomorphism to the sphere of the norm `|w₁| + ⋯ + |w_r|`
  let V := PiLp 1 fun _ : ι => W
  let f : ↥(⋃₀ joinFaces ι 𝓕) → Metric.sphere (0 : V) 1 := fun z =>
    ⟨WithLp.toLp 1 (joinScaling g z.1), by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L1]
      exact (Finset.sum_congr rfl fun i _ => hnorm z.1 z.2 i).trans ((hmem z.1).1 z.2).1⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 1 fun _ : ι => W).comp ?_) _
    exact continuousOn_iff_continuous_domRestrict.1 (continuousOn_joinScaling hgc hg1
      fun z hz i => (((hmem z).1 hz).2 i).2.2)
  have hinj : Function.Injective f := by
    intro z w hzw
    have h1 : joinScaling g z.1 = joinScaling g w.1 :=
      WithLp.toLp_injective 1 (congrArg Subtype.val hzw)
    refine Subtype.ext (funext fun i => ?_)
    obtain ⟨-, h2⟩ := (hmem z.1).1 z.2
    obtain ⟨-, h3⟩ := (hmem w.1).1 w.2
    have h4 : (z.1 i).1 = (w.1 i).1 := by
      rw [← hnorm z.1 z.2 i, ← hnorm w.1 w.2 i, h1]
    refine Prod.ext h4 ?_
    by_cases hi : (z.1 i).1 = 0
    · rw [(h2 i).2.1 hi, (h3 i).2.1 (h4 ▸ hi)]
    · have h5 := congrFun h1 i
      have hi' : (w.1 i).1 ≠ 0 := h4 ▸ hi
      rw [joinScaling, joinScaling, h4] at h5
      have h6 := smul_right_injective W hi' h5
      have hz' := h4 ▸ (h2 i).2.2 hi
      rw [hgh _ hz', hgh _ ((h3 i).2.2 hi')] at h6
      have h7 := congrArg Subtype.val (h.injective (Subtype.ext h6))
      exact smul_right_injective E (inv_ne_zero hi') h7
  have hsurj : Function.Surjective f := by
    rintro ⟨w, hw⟩
    rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L1] at hw
    let u : ι → W := WithLp.ofLp w
    have hu : ∀ i, u i ≠ 0 → ‖u i‖⁻¹ • u i ∈ Metric.sphere (0 : W) 1 := fun i hi => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hi)]
    let x : ι → E := fun i => if hi : u i ≠ 0 then (h.symm ⟨_, hu i hi⟩ : E) else 0
    have hx : ∀ i (hi : u i ≠ 0), x i = h.symm ⟨_, hu i hi⟩ := fun i hi => dite_eq_left hi
    have hz : joinPoint (fun i => ‖u i‖) x ∈ ⋃₀ joinFaces ι 𝓕 := by
      refine (hmem _).2 ⟨hw, fun i => ⟨norm_nonneg _, fun hi => ?_, fun hi => ?_⟩⟩
      · change ‖u i‖ • x i = 0
        rw [show ‖u i‖ = 0 from hi, zero_smul]
      · change ‖u i‖⁻¹ • ‖u i‖ • x i ∈ _
        rw [inv_smul_smul₀ (show ‖u i‖ ≠ 0 from hi), hx i (norm_ne_zero_iff.1 hi)]
        exact (h.symm _).2
    refine ⟨⟨_, hz⟩, Subtype.ext (WithLp.ofLp_injective 1 (funext fun i => ?_))⟩
    change ‖u i‖ • g (‖u i‖⁻¹ • ‖u i‖ • x i) = u i
    by_cases hi : u i = 0
    · rw [hi, norm_zero, zero_smul]
    · have hi' := norm_ne_zero_iff.2 hi
      rw [inv_smul_smul₀ hi', hx i hi, hgh _ (h.symm _).2]
      rw [Subtype.coe_eta, h.apply_symm_apply, smul_inv_smul₀ hi']
  have : CompactSpace ↥(⋃₀ joinFaces ι 𝓕) :=
    isCompact_iff_compactSpace.1 h𝓕.joinFaces.isCompact_sUnion
  have e₁ := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)
  have hdim : finrank ℝ V = finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_euclideanSpace_fin, ← hm, (WithLp.linearEquiv 1 ℝ (ι → W)).finrank_eq,
      finrank_pi_fintype]
    simp [W]
  exact ⟨e₁.trans (linearUnitSphereHomeomorph (ContinuousLinearEquiv.ofFinrankEq hdim))⟩

end TopComb.PolytopeTverberg
