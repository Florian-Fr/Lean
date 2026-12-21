module

public import TopComb.HW.FKTLemma5Sub
public import TopComb.Unknot.LinkBoundary

@[expose] public section

/-!
# Step B of Weber's theorem: Weber's slice is a PL ball (W4, b) of Lemma 5)

Weber's slice of a face `τ` through its link part `Λ` (`weberSlice`, `HW/FKTFace.lean`) is the
union of the rays in `face τ` from the centre `b` through `Λ`. For b) of Lemma 5 its image must be
a PL manifold whose interior points are known (`eventually_weberE_properPair`). Here:

* `weberSlice_eq_coneSet`: the slice is the cone from `b` over its far end `Y`, the radial image
  of `Λ` in the facets opposite the carrier `γ` of `b` (`radFar`);
* `weberSlice_ball`: if `#(τ ∖ γ) = n + 2` and the projection `oppProj` from `γ` maps `Λ`
  bijectively onto the opposite face (as in Weber's situation, `HW/FKTSliceWeber.lean`), the slice
  is a PL `(n + 2)`-ball, and its points off the facets of `τ` are not on its boundary. Route: `Y`
  is a PL `(n + 1)`-ball through the PL interpolation of `oppProj` (`exists_pwProj_interp`, with
  the traces of the facets), `b` sees `Y` injectively, and the cone on a ball is a ball
  (`IsPLBallE.isPLBall_coneSet`, `mem_plBoundary_coneSet_iff`).

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Finset Module

namespace TopComb.HW

section Slice

variable {N : ℕ}

/-- **Weber's slice is a PL ball** ([We67, §6]). Let `b ∈ face τ` with carrier `γ`,
`#(τ ∖ γ) = n + 2`, `Gf` homogeneous along the segments from `b`, and `Λ ⊆ face τ ∩ {Gf = 1}` a
compact polyhedron off the face `γ`, mapped bijectively onto `face (τ ∖ γ)` by `oppProj`. Then
the slice `weberSlice (face τ) b Gf Λ` is the cone from `b` over a PL `(n + 1)`-ball, a PL
`(n + 2)`-ball (`Gf ≥ 0`), and its points off the facets of `τ` are not on its boundary. -/
theorem weberSlice_ball {τ : Finset (Fin (N + 1))} {b : Fin (N + 1) → ℝ} (hbτ : b ∈ face τ)
    {Gf : (Fin (N + 1) → ℝ) → ℝ}
    (hhom : ∀ x ∈ face τ, ∀ t ∈ Icc (0 : ℝ) 1, Gf (AffineMap.lineMap b x t) = t * Gf x)
    (hGnn : ∀ x ∈ face τ, 0 ≤ Gf x) {Λ : Set (Fin (N + 1) → ℝ)} (hΛp : IsCompactPolyhedron Λ)
    (hΛ : Λ ⊆ face τ ∩ {x | Gf x = 1})
    (hΛpos : ∀ z ∈ Λ, 0 < ∑ i ∈ τ \ carrier τ b, z i)
    (hΛinj : InjOn (oppProj τ (carrier τ b)) Λ)
    (hΛsurj : face (τ \ carrier τ b) ⊆ oppProj τ (carrier τ b) '' Λ)
    {n : ℕ} (hn : #(τ \ carrier τ b) = n + 2) :
    IsPLBallE (n + 2) (weberSlice (face τ) b Gf Λ) ∧
      ∀ x ∈ weberSlice (face τ) b Gf Λ, (∀ i ∈ τ, x ∉ face (τ.erase i)) →
        x ∉ plBoundary (n + 2) (weberSlice (face τ) b Gf Λ) := by
  classical
  have hcen := isCentre_carrier hbτ
  set γ := carrier τ b with hγ_def
  have hγτ : γ ⊆ τ := Finset.filter_subset _ τ
  have hbγ : ∀ i ∈ τ \ γ, b i = 0 := fun i hi => by
    by_contra h
    exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hi).1, h⟩)
  have hbpos : ∀ e ∈ γ, 0 < b e := fun e he =>
    lt_of_le_of_ne (hbτ.1.1 e) (Ne.symm (Finset.mem_filter.1 he).2)
  have hγne : γ.Nonempty := Finset.image_nonempty.1 hcen.nonempty
  have hτγne : (τ \ γ).Nonempty := by rw [← Finset.card_pos]; omega
  have hGb : Gf b = 0 := apply_centre_of_hom hbτ hhom
  -- the radial projection onto the far facets
  have hρ : ∀ z ∈ Λ, radFar γ hγne b z ∈ face τ ∧ radFar γ hγne b z ∈ farSet (vtx τ) (vtx γ) ∧
      ∃ c : ℝ, 1 ≤ c ∧ radFar γ hγne b z = AffineMap.lineMap b z c ∧
        z = AffineMap.lineMap b (radFar γ hγne b z) c⁻¹ ∧ Gf (radFar γ hγne b z) = c := by
    intro z hz
    obtain ⟨hzτ, hz1⟩ := hΛ hz
    obtain ⟨⟨-, hm1⟩, hlin, e, he, hρe⟩ :=
      radFar_spec hbτ hγne hbpos hγτ hbγ hzτ (hΛpos z hz)
    have hρτ : radFar γ hγne b z ∈ face τ := face_erase_subset τ e hρe
    set c := (1 - γ.inf' hγne fun e => z e / b e)⁻¹ with hc
    have hc1 : 1 ≤ c := (one_le_inv₀ (by linarith)).2 (by linarith [(radFar_spec hbτ hγne hbpos
      hγτ hbγ hzτ (hΛpos z hz)).1.1])
    have hc0 : 0 < c := lt_of_lt_of_le one_pos hc1
    have hzρ : z = AffineMap.lineMap b (radFar γ hγne b z) c⁻¹ := by
      rw [hlin, AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ hc0.ne',
        AffineMap.lineMap_apply_one]
    refine ⟨hρτ, mem_farSet_vtx.2 ⟨e, he, hρe⟩, c, hc1, hlin, hzρ, ?_⟩
    have h1 : Gf z = c⁻¹ * Gf (radFar γ hγne b z) := by
      conv_lhs => rw [hzρ]
      exact hhom _ hρτ _ ⟨inv_nonneg.2 hc0.le, inv_le_one_of_one_le₀ hc1⟩
    rw [hz1] at h1
    calc Gf (radFar γ hγne b z) = c * (c⁻¹ * Gf (radFar γ hγne b z)) := by field_simp
      _ = c := by rw [← h1, mul_one]
  have hρinj : InjOn (radFar γ hγne b) Λ := by
    intro z hz z' hz' hzz
    obtain ⟨-, -, c, -, -, hzρ, hG⟩ := hρ z hz
    obtain ⟨-, -, c', -, -, hzρ', hG'⟩ := hρ z' hz'
    have hcc : c = c' := by rw [← hG, ← hG', hzz]
    rw [hzρ, hzρ', hzz, hcc]
  -- `Y = ρ(Λ)` is a compact polyhedron: `ρ` is projective on the pieces of `Λ`
  let G : ↥γ → ↥γ → (Fin (N + 1) → ℝ) →ᴬ[ℝ] ℝ := fun e e' =>
    (b e'.1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) e.1 -
      b e.1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) e'.1
      ).toContinuousAffineMap
  have hGapp : ∀ e e' z, G e e' z = b e'.1 * z e.1 - b e.1 * z e'.1 := fun e e' z => by
    simp [G]
  let P : ↥γ → Set (Fin (N + 1) → ℝ) := fun e => Λ ∩ {z | ∀ e', G e e' z ≤ 0}
  have hPp : ∀ e, IsCompactPolyhedron (P e) := fun e =>
    hΛp.inter_convexPolyhedron (TauCeti.isConvexPolyhedron_setOf_forall (G e))
  have hmP : ∀ e, ∀ z ∈ P e, γ.inf' hγne (fun e => z e / b e) = z e.1 / b e.1 := by
    intro e z hz
    refine le_antisymm (Finset.inf'_le _ e.2) (Finset.le_inf' _ _ fun e' he' => ?_)
    rw [div_le_div_iff₀ (hbpos e.1 e.2) (hbpos e' he')]
    have := hz.2 ⟨e', he'⟩
    rw [hGapp] at this
    linarith
  have hcov : Λ ⊆ ⋃ e, P e := fun z hz => by
    obtain ⟨e, he, hme⟩ := Finset.exists_mem_eq_inf' hγne fun e => z e / b e
    refine mem_iUnion.2 ⟨⟨e, he⟩, hz, fun e' => ?_⟩
    rw [hGapp]
    have h1 := Finset.inf'_le (fun e => z e / b e) e'.2
    rw [hme, div_le_div_iff₀ (hbpos e he) (hbpos e'.1 e'.2)] at h1
    linarith
  let Aρ : ↥γ → (Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin (N + 1) → ℝ) := fun e =>
    (LinearMap.id - (b e.1)⁻¹ •
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) e.1).smulRight b).toAffineMap
  let ℓρ : ↥γ → (Fin (N + 1) → ℝ) →ᵃ[ℝ] ℝ := fun e =>
    ((-(b e.1)⁻¹) • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => ℝ) e.1)).toAffineMap +
      AffineMap.const ℝ (Fin (N + 1) → ℝ) (1 : ℝ)
  have hAapp : ∀ e z, Aρ e z = z - (z e.1 / b e.1) • b := fun e z => by
    simp only [Aρ, LinearMap.coe_toAffineMap, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, smul_smul,
      div_eq_inv_mul]
  have hℓapp : ∀ e z, ℓρ e z = 1 - z e.1 / b e.1 := fun e z => by
    show (-(b e.1)⁻¹) * z e.1 + 1 = 1 - z e.1 / b e.1
    ring
  have hℓpos : ∀ e, ∀ z ∈ P e, 0 < ℓρ e z := fun e z hz => by
    rw [hℓapp, ← hmP e z hz]
    have := (radFar_spec hbτ hγne hbpos hγτ hbγ (hΛ hz.1).1 (hΛpos z hz.1)).1.2
    linarith
  have hφρ : ∀ e, ∀ z ∈ P e, radFar γ hγne b z = projMap (Aρ e) (ℓρ e) z := fun e z hz => by
    rw [projMap, hAapp, hℓapp, radFar, hmP e z hz]
  obtain ⟨κρ, hκρpl, -, hκρW, -⟩ := exists_pwProj_interp hΛp hPp (fun e => inter_subset_left)
    hcov Aρ ℓρ hℓpos hφρ hρinj (ι := Empty) (Y := Empty.elim) (fun i => i.elim)
    (fun i => i.elim)
  set Y := radFar γ hγne b '' Λ with hY_def
  have hYp : IsCompactPolyhedron Y := by rw [← hκρW]; exact hΛp.image hκρpl.isPLOn
  have hYF : Y ⊆ farSet (vtx τ) (vtx γ) := by rintro _ ⟨z, hz, rfl⟩; exact (hρ z hz).2.1
  -- the projection `p` onto the opposite face, on `Y`
  have hpρ : ∀ z ∈ Λ, oppProj τ γ (radFar γ hγne b z) = oppProj τ γ z := fun z hz => by
    obtain ⟨-, -, c, hc1, hlin, -, -⟩ := hρ z hz
    rw [hlin, oppProj_lineMap hbγ z (lt_of_lt_of_le one_pos hc1).ne']
  have hpY : oppProj τ γ '' Y = face (τ \ γ) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hpρ z hz]
      exact oppProj_mem_face (hΛ hz).1 (hΛpos z hz)
    · intro a ha
      obtain ⟨z, hz, rfl⟩ := hΛsurj ha
      exact ⟨_, ⟨z, hz, rfl⟩, hpρ z hz⟩
  have hpYinj : InjOn (oppProj τ γ) Y := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ h
    rw [hpρ z hz, hpρ z' hz'] at h
    rw [hΛinj hz hz' h]
  have hYden : ∀ y ∈ Y, 0 < oppDen τ γ y := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨-, -, c, hc1, hlin, -, -⟩ := hρ z hz
    rw [oppDen_apply, hlin]
    have : ∑ i ∈ τ \ γ, (AffineMap.lineMap b z c) i = c * ∑ i ∈ τ \ γ, z i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by
        simp [AffineMap.lineMap_apply_module, hbγ i hi]
    rw [this]
    exact mul_pos (by linarith) (hΛpos z hz)
  have hYτ : Y ⊆ face τ := by rintro _ ⟨z, hz, rfl⟩; exact (hρ z hz).1
  -- the chart of `Y`, with the traces of the facets `τ ∖ {i}`, `i ∈ τ ∖ γ`
  obtain ⟨κp, hκppl, hκpinj, hκpY, hκpS⟩ := exists_pwProj_interp hYp (J := Unit)
    (P := fun _ => Y) (fun _ => hYp) (fun _ => subset_rfl) (fun y hy => mem_iUnion.2 ⟨(), hy⟩)
    (fun _ => oppNum τ γ) (fun _ => oppDen τ γ) (fun _ y hy => hYden y hy)
    (fun _ y _ => oppProj_eq_projMap y) hpYinj (ι := ↥(τ \ γ))
    (Y := fun i => Y ∩ face (τ.erase i.1))
    (fun i => hYp.inter (by rw [← convexHull_vtx]; exact isCompactPolyhedron_convexHull_finset _))
    (fun _ => inter_subset_left)
  rw [hpY] at hκpY
  have hκpPL : TauCeti.IsPLOn κp Y := hκppl.isPLOn
  let eY := PLEquiv.ofInjOn' hYp hκpPL hκpinj hκpY
  have heY : ∀ y : Y, (eY.toHomeomorph y : Fin (N + 1) → ℝ) = κp y := fun y =>
    PLEquiv.ofInjOn'_apply _ _ _ _ y
  have hFball : IsPLBallE (n + 1) (face (τ \ γ)) := isPLBallE_face (by rw [hn])
  have hYball : IsPLBallE (n + 1) Y := hFball.of_plEquiv eY.symm
  -- the points of `Y` off the facets `τ ∖ {i}`, `i ∈ τ ∖ γ`, are not on the boundary of `Y`
  have hYint : ∀ y ∈ Y, (∀ i ∈ τ \ γ, y ∉ face (τ.erase i)) → y ∉ plBoundary (n + 1) Y := by
    intro y hy hyf
    rw [← eY.image_plBoundary hYball ⟨y, hy⟩, heY]
    have hκy : κp y ∈ face (τ \ γ) := hκpY ▸ mem_image_of_mem κp hy
    refine notMem_plBoundary_face (by rw [hn]) hκy fun i hi => ?_
    refine lt_of_le_of_ne (hκy.1.1 i) fun h0 => ?_
    obtain ⟨y', hy', hy'w⟩ := hpY.ge hκy
    have hy'i : y' i = 0 := by
      have hden := hYden y' hy'
      have := congrFun hy'w i
      rw [← h0] at this
      simp only [oppProj, Pi.smul_apply, smul_eq_mul, hi, ↓reduceIte] at this
      rw [oppDen_apply] at hden
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (inv_ne_zero hden.ne')
      · exact h
    have hy'f : y' ∈ Y ∩ face (τ.erase i) :=
      ⟨hy', mem_face_erase_of (hYτ hy') hy'i⟩
    have hmem : κp y ∈ κp '' (Y ∩ face (τ.erase i)) := by
      rw [hκpS ⟨i, hi⟩]
      exact ⟨y', hy'f, hy'w⟩
    obtain ⟨y'', hy'', hy''y⟩ := hmem
    have := hκpinj hy''.1 hy hy''y
    exact hyf i hi (this ▸ hy''.2)
  -- the slice is the cone from `b` over `Y`
  have hseg : ∀ z ∈ Λ, ∀ u : ℝ, 0 ≤ u → AffineMap.lineMap b z u ∈ face τ →
      ∃ c : ℝ, 1 ≤ c ∧ radFar γ hγne b z = AffineMap.lineMap b z c ∧ u ≤ c := by
    intro z hz u hu hzu
    obtain ⟨⟨hm0, hm1⟩, hlin, -⟩ := radFar_spec hbτ hγne hbpos hγτ hbγ (hΛ hz).1 (hΛpos z hz)
    refine ⟨(1 - γ.inf' hγne fun e => z e / b e)⁻¹, (one_le_inv₀ (by linarith)).2 (by linarith),
      hlin, ?_⟩
    obtain ⟨e, he, hme⟩ := Finset.exists_mem_eq_inf' hγne fun e => z e / b e
    set m := γ.inf' hγne fun e => z e / b e with hm
    have hcoord := hzu.1.1 e
    rw [AffineMap.lineMap_apply_module] at hcoord
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    have hze : z e = m * b e := by
      rw [hme, div_mul_cancel₀ _ (hbpos e he).ne']
    rw [hze] at hcoord
    have hbe := hbpos e he
    have h1m : 0 < 1 - m := by linarith
    have hkey : 0 ≤ b e * (1 - u * (1 - m)) := by nlinarith
    have hle : u * (1 - m) ≤ 1 := by
      by_contra hlt
      push Not at hlt
      nlinarith
    have : u ≤ 1 / (1 - m) := by rw [le_div_iff₀ h1m]; exact hle
    simpa [one_div] using this
  have hYne : Y.Nonempty := IsPLBallE.nonempty hYball
  have hWeq : weberSlice (face τ) b Gf Λ = coneSet b Y := by
    ext x
    constructor
    · rintro ⟨hxτ, rfl | hx⟩
      · obtain ⟨y, hy⟩ := hYne
        exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      · set z := radProj Gf b x with hz_def
        have hzb : z ≠ b := fun h => by
          have h1 : Gf z = 1 := (hΛ hx).2
          rw [h, hGb] at h1
          exact zero_ne_one h1
        have hGx : Gf x ≠ 0 := fun h => by
          apply hzb
          rw [hz_def, radProj, h, inv_zero, AffineMap.lineMap_apply_zero]
        have hxz : x = AffineMap.lineMap b z (Gf x) := by
          rw [hz_def, radProj, AffineMap.lineMap_lineMap_right, mul_inv_cancel₀ hGx,
            AffineMap.lineMap_apply_one]
        have hGx0 : 0 ≤ Gf x := hGnn x hxτ
        obtain ⟨c, hc1, hρz, hGc⟩ := hseg z hx (Gf x) hGx0 (hxz ▸ hxτ)
        have hc0 : 0 < c := by linarith
        refine ⟨radFar γ hγne b z, ⟨z, hx, rfl⟩, Gf x / c, ⟨div_nonneg hGx0 hc0.le,
          (div_le_one hc0).2 hGc⟩, ?_⟩
        have hcone : (Gf x / c) • radFar γ hγne b z + (1 - Gf x / c) • b =
            AffineMap.lineMap b (radFar γ hγne b z) (Gf x / c) := by
          rw [AffineMap.lineMap_apply_module]; exact add_comm _ _
        rw [hcone, hρz, AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ hc0.ne', ← hxz]
    · rintro ⟨y, ⟨z, hz, rfl⟩, t, ht, rfl⟩
      obtain ⟨hρτ, -, c, hc1, hlin, -, hGc⟩ := hρ z hz
      have hc0 : 0 < c := by linarith
      have hxτ : t • radFar γ hγne b z + (1 - t) • b ∈ face τ := by
        have := (isConvexPolyhedron_face τ).convex.lineMap_mem hbτ hρτ ht
        convert this using 1
        rw [AffineMap.lineMap_apply_module]; exact add_comm _ _
      refine ⟨hxτ, ?_⟩
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · left; rw [← h0]; simp
      · right
        have hx' : t • radFar γ hγne b z + (1 - t) • b =
            AffineMap.lineMap b (radFar γ hγne b z) t := by
          rw [AffineMap.lineMap_apply_module]; exact add_comm _ _
        have hG : Gf (t • radFar γ hγne b z + (1 - t) • b) = t * c := by
          rw [hx', hhom _ hρτ t ht, hGc]
        have hk : (t * c)⁻¹ * t * c = 1 := by field_simp
        rw [radProj, hG, hx', hlin, AffineMap.lineMap_lineMap_right,
          AffineMap.lineMap_lineMap_right, hk, AffineMap.lineMap_apply_one]
        exact hz
  -- `b` sees `Y` injectively
  have hcinj : IsConeInjective b Y := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ t ht t' ht' h
    obtain ⟨hρτ, -, c, hc1, hlin, -, hGc⟩ := hρ z hz
    obtain ⟨hρτ', -, c', hc1', hlin', -, hGc'⟩ := hρ z' hz'
    have e1 : Gf (t • radFar γ hγne b z + (1 - t) • b) = t * c := by
      rw [show t • radFar γ hγne b z + (1 - t) • b = AffineMap.lineMap b (radFar γ hγne b z) t by
        rw [AffineMap.lineMap_apply_module]; exact add_comm _ _, hhom _ hρτ t ht, hGc]
    have e2 : Gf (t' • radFar γ hγne b z' + (1 - t') • b) = t' * c' := by
      rw [show t' • radFar γ hγne b z' + (1 - t') • b =
          AffineMap.lineMap b (radFar γ hγne b z') t' by
        rw [AffineMap.lineMap_apply_module]; exact add_comm _ _, hhom _ hρτ' t' ht', hGc']
    have hG : t * c = t' * c' := by rw [← e1, ← e2, h]
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · left
      refine ⟨h0.symm, ?_⟩
      rw [← h0, zero_mul] at hG
      rcases mul_eq_zero.1 hG.symm with h' | h'
      · exact h'
      · linarith
    · right
      have ht'0 : t' ≠ 0 := fun h' => by
        rw [h', zero_mul] at hG
        rcases mul_eq_zero.1 hG with h'' | h''
        · linarith
        · linarith
      have hop := congrArg (oppProj τ γ) h
      rw [show t • radFar γ hγne b z + (1 - t) • b = AffineMap.lineMap b (radFar γ hγne b z) t by
          rw [AffineMap.lineMap_apply_module]; exact add_comm _ _,
        show t' • radFar γ hγne b z' + (1 - t') • b =
          AffineMap.lineMap b (radFar γ hγne b z') t' by
          rw [AffineMap.lineMap_apply_module]; exact add_comm _ _,
        oppProj_lineMap hbγ _ h0.ne', oppProj_lineMap hbγ _ ht'0, hpρ z hz, hpρ z' hz'] at hop
      have hzz := hΛinj hz hz' hop
      subst hzz
      refine ⟨?_, rfl⟩
      have hcc : c = c' := by rw [← hGc, ← hGc']
      rw [← hcc] at hG
      exact mul_right_cancel₀ (by linarith) hG
  -- the ball and its boundary
  have hW : IsPLBallE (n + 1 + 1) (coneSet b Y) := hYball.isPLBall_coneSet hcinj
  rw [hWeq]
  refine ⟨hW, ?_⟩
  rintro _ ⟨y, hy, t, ht, rfl⟩ hxf
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · exfalso
    obtain ⟨i, hi⟩ := hτγne
    refine hxf i (Finset.mem_sdiff.1 hi).1 ?_
    rw [← h0, zero_smul, sub_zero, one_smul, zero_add]
    exact mem_face_erase_of hbτ (hbγ i hi)
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · exfalso
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨-, hF, -⟩ := hρ z hz
    obtain ⟨e, he, hye⟩ := mem_farSet_vtx.1 hF
    refine hxf e (hγτ he) ?_
    rw [h1, one_smul, sub_self, zero_smul, add_zero]
    exact hye
  have hYτ' : ∀ i ∈ τ \ γ, y ∉ face (τ.erase i) := fun i hi hyi => by
    refine hxf i (Finset.mem_sdiff.1 hi).1 (mem_face_erase_of ?_ ?_)
    · exact (isConvexPolyhedron_face τ).convex (hYτ hy) hbτ ht.1 (by linarith) (by ring)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [zero_of_mem_face hyi (Finset.notMem_erase i τ), hbγ i hi]; ring
  intro hb
  exact hYint y hy hYτ' ((mem_plBoundary_coneSet_iff hYball hcinj hy h0 h1).1 hb)

end Slice

end TopComb.HW
