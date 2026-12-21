module

public import TopComb.HW.FKTSliceBall

@[expose] public section

/-!
# Step B of Weber's theorem: the image of Weber's slice (W4, b) of Lemma 5)

In the situation of `exists_trace_slice_face` (`f` PL and injective on `face τ`, radial on the
segments from the centre `b` to the points mapped into `N = {G ≤ 1}`, the link part
`Λ = face τ ∩ f⁻¹ S` mapped bijectively onto the opposite face by `oppProj`), the image of Weber's
slice is the manifold `V` in which b) of Lemma 5 is a proper pair:

* `exists_slice_image`: there is a set `W ⊆ face τ` (the slice for the homogeneous extension of
  `G ∘ f`) whose image `f(W)` is a PL `(n + 2)`-ball (`#(τ ∖ γ) = n + 2`) with its points off the
  images of the facets of `τ` off its boundary, which contains the segments from `b` to `Λ`,
  whose points in `f⁻¹ N` lie on these segments, and whose points with `G ∘ f ≥ 1` form the outer
  slice `τ₂`.

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Finset

namespace TopComb.HW

section SliceImage

variable {N d : ℕ}

/-- **The image of Weber's slice** ([We67, §6]; for b) of Lemma 5). With the hypotheses of
`exists_trace_slice_face` and `#(τ ∖ γ) = n + 2` (`γ` the carrier of `b`), there is `W ⊆ face τ`
such that `f(W)` is a PL `(n + 2)`-ball whose points off the images of the facets of `τ` are not
on its boundary; `W` contains the segments from `b` to `Λ = face τ ∩ f⁻¹ S`; its points mapped
into `N = {G ≤ 1}` lie on these segments; and its points with `G ∘ f ≥ 1` form the outer slice. -/
theorem exists_slice_image {τ : Finset (Fin (N + 1))} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hfpl : TauCeti.IsPiecewiseAffineOn f (face τ)) (hinj : InjOn f (face τ))
    {b : Fin (N + 1) → ℝ} (hbτ : b ∈ face τ) {G : (Fin d → ℝ) → ℝ} (hG : IsGaugeAt (f b) G)
    (hGpl : TauCeti.IsPiecewiseAffineOn G univ)
    (hcone : ∀ x ∈ face τ, G (f x) ≤ 1 →
      ∀ t ∈ Icc (0 : ℝ) 1, f (AffineMap.lineMap b x t) = AffineMap.lineMap (f b) (f x) t)
    {S : Set (Fin d → ℝ)} (hSp : IsCompactPolyhedron S) (hS1 : ∀ z ∈ S, G z = 1)
    (hΛpos : ∀ z ∈ face τ, f z ∈ S → 0 < ∑ i ∈ τ.filter (fun i => b i = 0), z i)
    (hΛinj : InjOn (oppProj τ (carrier τ b)) {x | x ∈ face τ ∧ f x ∈ S})
    (hΛsurj : face (τ.filter fun i => b i = 0) ⊆
      oppProj τ (carrier τ b) '' {x | x ∈ face τ ∧ f x ∈ S})
    {n : ℕ} (hn : #(τ.filter fun i => b i = 0) = n + 2) :
    ∃ W : Set (Fin (N + 1) → ℝ), W ⊆ face τ ∧ IsPLBallE (n + 2) (f '' W) ∧
      (∀ y ∈ f '' W, (∀ i ∈ τ, y ∉ f '' face (τ.erase i)) → y ∉ plBoundary (n + 2) (f '' W)) ∧
      (∀ z ∈ {x | x ∈ face τ ∧ f x ∈ S}, ∀ s ∈ Icc (0 : ℝ) 1, AffineMap.lineMap b z s ∈ W) ∧
      (∀ w ∈ W, G (f w) ≤ 1 →
        ∃ z ∈ {x | x ∈ face τ ∧ f x ∈ S}, ∃ s ∈ Icc (0 : ℝ) 1, w = AffineMap.lineMap b z s) ∧
      W ∩ {x | 1 ≤ G (f x)} =
        outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ S} (fun x => G (f x)) := by
  classical
  have hsd : τ \ carrier τ b = τ.filter fun i => b i = 0 := by
    rw [carrier, ← Finset.filter_not]; simp
  have hσc : face τ = convexHull ℝ (vtx τ : Set (Fin (N + 1) → ℝ)) := (convexHull_vtx τ).symm
  have hσcv : Convex ℝ (face τ) := hσc ▸ convex_convexHull ℝ _
  have hσp : IsCompactPolyhedron (face τ) := hσc ▸ isCompactPolyhedron_convexHull_finset _
  have hGf : ContinuousOn (fun x => G (f x)) (face τ) :=
    hGpl.continuousOn.comp hfpl.continuousOn (mapsTo_univ _ _)
  obtain ⟨ε, hε0, hε1, hεX⟩ := exists_homExt_eps hσp.isCompact hσcv hbτ hG hGf
  set Gf := homExt G f b ε with hGf_def
  have hlev : ∀ x ∈ face τ, 1 ≤ Gf x ↔ 1 ≤ G (f x) := fun x hx =>
    one_le_homExt_iff hG hcone hσcv hbτ hε0 hε1 hεX hGf hx
  have hlev1 : ∀ x ∈ face τ, Gf x = 1 ↔ G (f x) = 1 := fun x hx =>
    homExt_eq_one_iff hG hcone hσcv hbτ hε0 hε1 hεX hGf hx
  have hhom : ∀ x ∈ face τ, ∀ t ∈ Icc (0 : ℝ) 1, Gf (AffineMap.lineMap b x t) = t * Gf x :=
    fun x hx t ht => homExt_lineMap hG hcone hσcv hbτ hε0 hε1 hεX hx ht
  set Λ := {x | x ∈ face τ ∧ f x ∈ S} with hΛ_def
  have hΛ : Λ ⊆ face τ ∩ {x | Gf x = 1} := fun x hx => ⟨hx.1, (hlev1 x hx.1).2 (hS1 _ hx.2)⟩
  have hΛp : IsCompactPolyhedron Λ := hσp.inter_preimage hfpl.isPLOn hSp
  have houter : outerSlice (face τ) b Λ (fun x => G (f x)) =
      weberSlice (face τ) b Gf Λ ∩ {x | 1 ≤ Gf x} :=
    outerSlice_eq hbτ hhom hlev fun x hx => (hΛ hx).2
  have hGb : Gf b = 0 := apply_centre_of_hom hbτ hhom
  set W := weberSlice (face τ) b Gf Λ with hW_def
  have hWτ : W ⊆ face τ := fun x hx => hx.1
  obtain ⟨hWball, hWint⟩ := weberSlice_ball hbτ hhom (fun x _ => homExt_nonneg hG hε0 x) hΛp hΛ
    (fun z hz => by rw [hsd]; exact hΛpos z hz.1 hz.2) hΛinj (by rw [hsd]; exact hΛsurj)
    (by rw [hsd]; exact hn)
  have hhPL : TauCeti.IsPLOn f (face τ) := hfpl.isPLOn
  have hWp : IsCompactPolyhedron W := hWball.isCompactPolyhedron'
  refine ⟨W, hWτ, hWball.of_plEquiv (PLEquiv.ofInjOn' hWp (hhPL.mono hWτ) (hinj.mono hWτ) rfl),
    ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hy
    refine notMem_plBoundary_image hWball (hhPL.mono hWτ) (hinj.mono hWτ) hx
      (hWint x hx fun i hi hxi => hy i hi ⟨x, hxi, rfl⟩)
  · intro z hz s hs
    refine ⟨hσcv.lineMap_mem hbτ hz.1 hs, ?_⟩
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · left; rw [← h0, AffineMap.lineMap_apply_zero]
    · right
      have hGz : Gf z = 1 := (hΛ hz).2
      rw [radProj, hhom z hz.1 s hs, hGz, mul_one, AffineMap.lineMap_lineMap_right,
        inv_mul_cancel₀ h0.ne', AffineMap.lineMap_apply_one]
      exact hz
  · intro w hw hw1
    rcases hw.2 with hwb | hw'
    · obtain ⟨a, ha⟩ := IsPLBallE.nonempty
        (isPLBallE_face (T := τ.filter fun i => b i = 0) (n := n + 1) (by rw [hn]))
      obtain ⟨z, hz, -⟩ := hΛsurj ha
      exact ⟨z, hz, 0, ⟨le_rfl, zero_le_one⟩, by rw [hwb, AffineMap.lineMap_apply_zero]⟩
    · refine ⟨radProj Gf b w, hw', Gf w, ⟨homExt_nonneg hG hε0 w, ?_⟩, ?_⟩
      · have he := homExt_eq hG hcone hε0 hε1 hw.1 hw1
        rw [← hGf_def] at he
        rw [he]; exact hw1
      · have hGw : Gf w ≠ 0 := fun h => by
          have h1 : Gf (radProj Gf b w) = 1 := (hΛ hw').2
          rw [radProj, h, inv_zero, AffineMap.lineMap_apply_zero, hGb] at h1
          exact zero_ne_one h1
        rw [radProj, AffineMap.lineMap_lineMap_right, mul_inv_cancel₀ hGw,
          AffineMap.lineMap_apply_one]
  · rw [houter]
    ext x
    exact ⟨fun h => ⟨h.1, (hlev x h.1.1).2 h.2⟩, fun h => ⟨h.1, (hlev x h.1.1).1 h.2⟩⟩

end SliceImage

end TopComb.HW
