/-
The proofs of `slide_class_change_pair`, `exists_slideField` and `exists_slide_classes` are copied
in part from the theorems of the same names in qinz1yang/differential-geometry at revision
260d78bde1734eea2c25ed8b015c254d680f481f, files
`Topology/Morse/Handle/Middle/Geometry/MiddleSlide.lean` and
`Topology/Morse/Handle/Middle/Cancellation.lean`. Copyright 2026 The DifferentialGeometry
contributors. Released under the Apache License 2.0; see `lib/Vendor/DifferentialGeometry/LICENSE`
and `NOTICE`. The change: the classes of the attaching spheres are taken relative to an arbitrary
subset instead of the lower end of the strip.
-/
module

public import TopComb.LowestHandles.Separation

/-!
# Handle slides and the classes of the attaching spheres

A handle slide replaces the attaching sphere of a critical point `q₁` of index `ℓ + 1` by its sum
with the attaching sphere of another point `q₂` of the same index. The formula for the classes in
the homology of `f⁻¹[a, c]` holds relative to every subset `A`. In particular it holds in the
absolute homology of `f⁻¹[a, c]`.

The main statement is `TopComb.LowestHandles.exists_slide_classes`.
-/

@[expose] public section

noncomputable section

open Set Filter CategoryTheory DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Homology DifferentialGeometry.Topology.Morse
  DifferentialGeometry.Topology.Morse.Handle.Middle.Homology
  DifferentialGeometry.Topology.BlockConfig DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.Attachment.ModelCell (morseNorm)

open scoped Manifold ContDiff

namespace TopComb.LowestHandles

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] {f : M → ℝ} {a b : ℝ} {crit : Finset M} {ℓ : ℕ}
/-- **The effect of a slide on the class of the attaching sphere.** For the two fields `E`, `E₂`
that carry the attaching sphere of `q₁` across the belt sphere of `q₂` in the two directions, the
class of the attaching sphere of `q₁` in `H_ℓ(g⁻¹[a, c], A)` changes by the class of the attaching
sphere of `q₂`, with opposite signs. Here `A` is any subset, for instance the empty set. -/
theorem slide_class_change_pair (A : Set M) {g : M → ℝ} (hg : MorseStrip I g a b)
    (D : GradientLikeStrip I g a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ g x ∈ Ioo a b ∧ IsCriticalPointAt I g x)
    {q₁ q₂ : M} (hq₁ : q₁ ∈ crit) (hq₂ : q₂ ∈ crit) {ε : ℝ} {ℓ : ℕ} {c c₂ κ : ℝ}
    (hS : D.SlideSetup hq₁ hq₂ ε ℓ c c₂ κ) (Ch Ch₂ : D.CollarChart c₂ κ) {η : ℝ}
    (hCh : D.isSlideChart Ch hq₁ hq₂ ε η ℓ) (hCh₂ : D.isSlideChart Ch₂ hq₁ hq₂ ε (η / 2) ℓ)
    (htw : ∀ y, Ch₂.φ y = Ch.φ (slideTwist (n - 1) y)) {K : Set (Fin (n - 1) → ℝ)}
    {Hs : ℝ → (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℝ)} (hfin : isSlideFinger (n - 1) ℓ (η / 2) K Hs)
    {Z Z₂ : (x : M) → TangentSpace I x} (hZ : Ch.realizes K (Hs 1) Z)
    (hZ₂ : Ch₂.realizes K (Hs 1) Z₂) (E E₂ : GradientLikeStrip I g a b crit)
    (hE : ∀ x, E.V x = D.V x + Z x) (hE₂ : ∀ x, E₂.V x = D.V x + Z₂ x)
    (hEchart : ∀ x hx, E.chart x hx = D.chart x hx)
    (hE₂chart : ∀ x hx, E₂.chart x hx = D.chart x hx)
    (gD' : relativeHomology integerCoefficients (TopCat.of (ULift (Disk (ℓ + 1))))
      (ULift.down ⁻¹' diskSphere (ℓ + 1)) (ℓ + 1)) (hgD' : isGen gD') :
    ∃ m : ℤ, (m = 1 ∨ m = -1) ∧
      sphereClass (g ⁻¹' Icc a c) A (E.leftSphereHit q₁ (ℓ + 1) ε c)
          (boundaryGen gD') =
        sphereClass (g ⁻¹' Icc a c) A (D.leftSphereHit q₁ (ℓ + 1) ε c)
            (boundaryGen gD') +
          m • sphereClass (g ⁻¹' Icc a c) A (D.leftSphereMap q₂ (ℓ + 1) ε c)
            (boundaryGen gD') ∧
      sphereClass (g ⁻¹' Icc a c) A (E₂.leftSphereHit q₁ (ℓ + 1) ε c)
          (boundaryGen gD') =
        sphereClass (g ⁻¹' Icc a c) A (D.leftSphereHit q₁ (ℓ + 1) ε c)
            (boundaryGen gD') -
          m • sphereClass (g ⁻¹' Icc a c) A (D.leftSphereMap q₂ (ℓ + 1) ε c)
            (boundaryGen gD') := by
  classical
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := hg.smooth
  have hε : 0 < ε := hS.hε
  have hεr := hS.hεr
  have hac : a ≤ c := hS.hac.le
  have hcτ : c < g q₂ - ε := hS.hcq₂
  have hτt' : g q₂ + ε < c₂ - κ := hS.hq₂c₂
  have ht'b : c₂ - κ ≤ b := by linarith [hS.hc₂q₁, hS.hq₁b, hS.hκ, hS.hε]
  have hslab' : ∀ x ∈ crit, g x ∈ Icc c (c₂ - κ) → g x = g q₂ := by
    intro x hx hxI
    have := hS.hslab x hx ⟨hxI.1, by linarith [hxI.2, hS.hc₂q₁, hS.hκ]⟩
    rw [this]
  have hUup : ∀ y, g y ∈ Icc (g q₂ + ε) (c₂ - κ) → ∀ w hw, y ∉ D.smallBall w hw := fun y hy =>
    hS.hunit y (Or.inr ⟨hy.1, by linarith [hy.2, hS.hc₂q₁, hS.hκ]⟩)
  have hUlo : ∀ y, g y ∈ Icc c (g q₂ - ε) → ∀ w hw, y ∉ D.smallBall w hw := fun y hy =>
    hS.hunit y (Or.inl hy)
  have hℓ1 : 1 ≤ ℓ := by linarith [hS.hℓ]
  have hη : 0 < η := by
    obtain ⟨-, hKd, -, -, -, hout, -, -, -, -, t₀, -, hB, -⟩ := hfin
    have hPK : slidePt (n - 1) ∈ K := by
      by_contra hPK
      rw [hout t₀ _ hPK] at hB
      have h0 := hB.1
      simp only [slidePt, coordN] at h0
      split_ifs at h0 <;> norm_num at h0
    have h1 := (hKd hPK).2.2 1 le_rfl
    simp only [slidePt, coordN] at h1
    split_ifs at h1 <;> simp at h1 <;> linarith
  obtain ⟨Γ, s, hs, hΓ⟩ := exists_annulus_class ℓ hℓ1 (boundaryGen gD')
    (isGen_boundaryGen hℓ1 hgD') gD' hgD'
  obtain ⟨hsub, hiso⟩ := D.isIso_inclPair_slab hf hε hεr hac hcτ hτt' ht'b hslab'
  have hinj := (ConcreteCategory.bijective_of_isIso
    (inclPair (subset_refl (g ⁻¹' Icc a (c₂ - κ))) hsub (ℓ + 1))).1
  have hμ : ∀ x (hx : x ∈ crit), g x = g q₂ → (D.chart x hx).k = ℓ + 1 := by
    intro x hx hxq
    obtain rfl := hS.hslab x hx ⟨by rw [hxq]; linarith, by
      rw [hxq]; linarith [hS.hq₂c₂, hS.hc₂q₁, hS.hκ]⟩
    exact hS.hk₂
  obtain ⟨hF, hFY, hsphc⟩ := leftDisc_spec hf D hε hεr hac hcτ hτt' ht'b hslab'
    (fun y hy => hy.elim (hUlo y) (hUup y)) hμ (by omega) hq₂ rfl
  have hdiscIncl := inclPair_discClass (subset_refl (g ⁻¹' Icc a (c₂ - κ))) hsub
    (D.leftDiscMap q₂ (ℓ + 1) ε c) hF hFY hsphc gD'
  have hbd : tripleBoundary A (g ⁻¹' Icc a c) (g ⁻¹' Icc a (c₂ - κ)) ℓ
      (discClass (g ⁻¹' Icc a (c₂ - κ)) (g ⁻¹' Icc a c) (D.leftDiscMap q₂ (ℓ + 1) ε c) gD') =
      sphereClass (g ⁻¹' Icc a c) A (D.leftSphereMap q₂ (ℓ + 1) ε c) (boundaryGen gD') :=
    tripleBoundary_discClass _ _ _ hF hFY hsphc (leftDiscMap_eq_leftSphereMap D q₂ ε c) gD'
  have key : ∀ (C : D.CollarChart c₂ κ) (θ : ℝ), η / 2 ≤ θ → D.isSlideChart C hq₁ hq₂ ε θ ℓ →
      ∀ (Y : (x : M) → TangentSpace I x), C.realizes K (Hs 1) Y →
      ∀ F : GradientLikeStrip I g a b crit, (∀ x, F.V x = D.V x + Y x) →
      (∀ x hx, F.chart x hx = D.chart x hx) →
      ∃ z₀ : EuclideanSpace ℝ (Fin (ℓ + 1)), 1 < ‖z₀‖ ∧ ‖z₀‖ < 2 ∧
        (∀ z ∈ annulus (ℓ + 1),
          D.slideAnnulus C Hs q₁ ℓ ε c z ∈ D.slabCap (g q₂) → z = z₀) ∧
        D.slideAnnulus C Hs q₁ ℓ ε c z₀ ∈ D.captured q₂ hq₂ ∧
        LinearMap.det (fderiv ℝ (D.tubeCoordE q₂ hq₂ ε (ℓ + 1) ∘ D.slideAnnulus C Hs q₁ ℓ ε c)
          z₀ : EuclideanSpace ℝ (Fin (ℓ + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ + 1))) ≠ 0 ∧
        sphereClass (g ⁻¹' Icc a c) A (F.leftSphereHit q₁ (ℓ + 1) ε c)
            (boundaryGen gD') =
          sphereClass (g ⁻¹' Icc a c) A (D.leftSphereHit q₁ (ℓ + 1) ε c)
              (boundaryGen gD') +
            (s * ((SignType.sign (LinearMap.det (fderiv ℝ
              (D.tubeCoordE q₂ hq₂ ε (ℓ + 1) ∘ D.slideAnnulus C Hs q₁ ℓ ε c) z₀ :
                EuclideanSpace ℝ (Fin (ℓ + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ + 1)))) :
                  SignType) : ℤ)) •
              sphereClass (g ⁻¹' Icc a c) A (D.leftSphereMap q₂ (ℓ + 1) ε c)
                (boundaryGen gD') := by
    intro C θ hθ hC Y hY F hF hFchart
    obtain ⟨hcont, hmaps, hbdm, z₀, hz1, hz2, huniq, hcap, hdiff, hdet⟩ :=
      slideAnnulus_spec hg D hcrit hq₁ hq₂ hS C hθ hC hfin
    refine ⟨z₀, hz1, hz2, huniq, hcap, hdet, ?_⟩
    obtain ⟨hb1, hb2⟩ := slideAnnulus_boundary hg D hq₁ hq₂ hS C hθ hC hfin hY F hF hFchart
    have hT := hΓ.1 A (g ⁻¹' Icc a c) (g ⁻¹' Icc a (c₂ - κ))
      (D.slideAnnulus C Hs q₁ ℓ ε c) hcont hmaps hbdm
    rw [sphereClass_congr _ _ hb1, sphereClass_congr _ _ hb2] at hT
    set r₁ : ℝ := min (‖z₀‖ - 1) (2 - ‖z₀‖) / 2 with hr₁def
    have hr₁ : 0 < r₁ := by
      rw [hr₁def]
      have : 0 < min (‖z₀‖ - 1) (2 - ‖z₀‖) := lt_min (by linarith) (by linarith)
      linarith
    have hball : ∀ r, r ≤ r₁ → Metric.closedBall z₀ r ⊆ {z | 1 < ‖z‖ ∧ ‖z‖ < 2} := by
      intro r hr z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hm1 : min (‖z₀‖ - 1) (2 - ‖z₀‖) ≤ ‖z₀‖ - 1 := min_le_left _ _
      have hm2 : min (‖z₀‖ - 1) (2 - ‖z₀‖) ≤ 2 - ‖z₀‖ := min_le_right _ _
      have h1 : ‖z₀‖ ≤ ‖z‖ + ‖z - z₀‖ := by
        have := norm_sub_le z (z - z₀)
        rwa [sub_sub_cancel] at this
      have h2 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
        have := norm_add_le z₀ (z - z₀)
        rwa [add_sub_cancel] at this
      constructor <;> linarith
    have hballA : ∀ r, r ≤ r₁ → Metric.closedBall z₀ r ⊆ annulus (ℓ + 1) :=
      fun r hr z hz => ⟨(hball r hr hz).1.le, (hball r hr hz).2.le⟩
    obtain ⟨r₀, hr₀, hloc⟩ := D.discClass_tube_local hf hε hεr hac hcτ hτt' ht'b hslab'
      hUup hq₂ rfl hS.hk₂ (by omega) (D.slideAnnulus C Hs q₁ ℓ ε c) z₀ hr₁
      (hcont.mono (hballA r₁ le_rfl)) (hmaps.mono_left (hballA r₁ le_rfl)) hcap
      (fun y hy hyc => huniq y (hballA r₁ le_rfl hy) hyc) hdiff hdet gD'
    set r : ℝ := min r₀ r₁ / 2 with hrdef
    have hr : 0 < r := by
      rw [hrdef]
      have : 0 < min r₀ r₁ := lt_min hr₀ hr₁
      linarith
    have hrr₀ : r < r₀ := by
      rw [hrdef]
      have : min r₀ r₁ ≤ r₀ := min_le_left _ _
      have : 0 < min r₀ r₁ := lt_min hr₀ hr₁
      linarith
    have hrr₁ : r ≤ r₁ := by
      rw [hrdef]
      have : min r₀ r₁ ≤ r₁ := min_le_right _ _
      have : 0 < min r₀ r₁ := lt_min hr₀ hr₁
      linarith
    have hrm := D.rm_pos q₂ hq₂
    have hloc' := hloc r hr hrr₀ (D.rm q₂ hq₂ / 2) (half_pos hrm) (half_lt_self hrm)
    have hsm := D.discClass_leftDisc_eq_smallDisc hf hε hεr hac hcτ hτt'
      hq₂ rfl hS.hk₂ (half_pos hrm) (half_lt_self hrm) gD'
    have hL := hΓ.2 (g ⁻¹' Icc a (c₂ - κ)) (D.slabCap (g q₂)) (D.slideAnnulus C Hs q₁ ℓ ε c) z₀ r
      hr (hball r hrr₁) hcont hmaps huniq
    have hAincl := inclPair_annulusClass (subset_refl _) hsub
      (D.slideAnnulus C Hs q₁ ℓ ε c) hcont hmaps hbdm Γ
    have heq : annulusClass (g ⁻¹' Icc a (c₂ - κ)) (g ⁻¹' Icc a c)
        (D.slideAnnulus C Hs q₁ ℓ ε c) Γ =
        (s * ((SignType.sign (LinearMap.det (fderiv ℝ
          (D.tubeCoordE q₂ hq₂ ε (ℓ + 1) ∘ D.slideAnnulus C Hs q₁ ℓ ε c) z₀ :
            EuclideanSpace ℝ (Fin (ℓ + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ + 1)))) :
              SignType) : ℤ)) •
          discClass (g ⁻¹' Icc a (c₂ - κ)) (g ⁻¹' Icc a c) (D.leftDiscMap q₂ (ℓ + 1) ε c)
            gD' := by
      apply hinj
      rw [hAincl, map_zsmul, hdiscIncl, hL, hloc', ← hsm, mul_smul]
    rw [heq, map_zsmul, hbd] at hT
    rw [hT]
    abel
  obtain ⟨z₀, hz1, hz2, -, hcap, hdet, h1⟩ := key Ch η (by linarith) hCh Z hZ E hE hEchart
  obtain ⟨z₀', -, -, huniq', -, -, h2⟩ := key Ch₂ (η / 2) le_rfl hCh₂ Z₂ hZ₂ E₂ hE₂ hE₂chart
  have hcapS : D.slideAnnulus Ch Hs q₁ ℓ ε c z₀ ∈ D.slabCap (g q₂) :=
    mem_iUnion.2 ⟨q₂, mem_iUnion.2 ⟨hq₂, mem_iUnion.2 ⟨rfl, hcap⟩⟩⟩
  obtain ⟨hcap₂, hsgn⟩ :=
    slide_tubeSign_twist hg D hq₁ hq₂ hS Ch Ch₂ hCh hCh₂ htw hfin ⟨hz1, hz2⟩ hcapS
  have hzz : z₀ = z₀' := huniq' z₀ ⟨hz1.le, hz2.le⟩ hcap₂
  subst hzz
  rw [hsgn] at h2
  have hsg : SignType.sign (LinearMap.det (fderiv ℝ
      (D.tubeCoordE q₂ hq₂ ε (ℓ + 1) ∘ D.slideAnnulus Ch Hs q₁ ℓ ε c) z₀ :
        EuclideanSpace ℝ (Fin (ℓ + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ + 1)))) ≠ 0 := by
    rw [Ne, sign_eq_zero_iff]
    exact hdet
  revert h1 h2 hsg
  generalize SignType.sign (LinearMap.det (fderiv ℝ
      (D.tubeCoordE q₂ hq₂ ε (ℓ + 1) ∘ D.slideAnnulus Ch Hs q₁ ℓ ε c) z₀ :
        EuclideanSpace ℝ (Fin (ℓ + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ + 1)))) = σ
  intro h1 h2 hsg
  refine ⟨s * (σ : ℤ), ?_, h1, ?_⟩
  · have hσ : (σ : ℤ) = 1 ∨ (σ : ℤ) = -1 := by
      rcases σ with _ | _ | _
      · exact absurd rfl hsg
      · exact Or.inr rfl
      · exact Or.inl rfl
    rcases hs with hs | hs <;> rcases hσ with hσ | hσ <;> rw [hs, hσ] <;> norm_num
  · rw [h2]
    have hneg : ((-σ : SignType) : ℤ) = -(σ : ℤ) := by
      rcases σ with _ | _ | _ <;> rfl
    rw [hneg, mul_neg, neg_zsmul, sub_eq_add_neg]

/-- **Slides with a prescribed sign**, for the classes in `H_ℓ(g⁻¹[a, c], A)` with any subset `A`.
-/
theorem exists_slideField (A : Set M) {g : M → ℝ} (hg : MorseStrip I g a b)
    (D : GradientLikeStrip I g a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ g x ∈ Ioo a b ∧ IsCriticalPointAt I g x) {ε : ℝ} (hε : 0 < ε)
    (hεr : ∀ x hx, (D.chart x hx).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D.rm x hx ^ 2) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hℓn : ℓ + 3 ≤ n) {q₁ q₂ : M} (hq₁ : q₁ ∈ crit) (hq₂ : q₂ ∈ crit) (hne : q₁ ≠ q₂)
    (hk₁ : (D.chart q₁ hq₁).k = ℓ + 1) (hk₂ : (D.chart q₂ hq₂).k = ℓ + 1) {c : ℝ} (hac : a < c)
    (hcq₂ : c < g q₂ - ε) (hq₂q₁ : g q₂ + ε < g q₁ - ε) (hq₁b : g q₁ < b)
    (hunit : ∀ y, g y ∈ Icc c (g q₂ - ε) ∪ Icc (g q₂ + ε) (g q₁ - ε) → ∀ x hx, y ∉ D.smallBall x hx)
    (hslab : ∀ x ∈ crit, g x ∈ Icc c (g q₁ - ε) → x = q₂)
    (hidxL : ∀ x ∈ crit, g x = g q₁ → morseIndex I g x = ℓ + 1)
    (hidx : ∀ x ∈ crit, g x < g q₁ → 2 ≤ morseIndex I g x ∧ morseIndex I g x + 2 ≤ n)
    (hnoc : ∀ x (hx : x ∈ crit), g x = g q₁ → ∃ r > 0, D.noCommon x hx q₂ hq₂ r r)
    (hrmgap : ∀ x hx, D.rm x hx ^ 2 < g q₁ - g q₂ - 2 * ε)
    (hV₀ : PathConnectedSpace ↥(g ⁻¹' {a})) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (gD' : relativeHomology integerCoefficients (TopCat.of (ULift (Disk (ℓ + 1))))
      (ULift.down ⁻¹' diskSphere (ℓ + 1)) (ℓ + 1)) (hgD' : isGen gD') :
    ∃ E : GradientLikeStrip I g a b crit, (∀ x hx, E.chart x hx = D.chart x hx) ∧
      (∀ x hx, E.rm x hx = D.rm x hx) ∧
      (∃ c₂ κ : ℝ, g q₂ + ε < c₂ - κ ∧ c₂ + κ < g q₁ - ε ∧
        ∀ z, g z ∉ Ioo (c₂ - κ) (c₂ + κ) → E.V z = D.V z) ∧
      sphereClass (g ⁻¹' Icc a c) A (E.leftSphereHit q₁ (ℓ + 1) ε c)
          (boundaryGen gD') =
        sphereClass (g ⁻¹' Icc a c) A (D.leftSphereHit q₁ (ℓ + 1) ε c)
            (boundaryGen gD') +
          δ • sphereClass (g ⁻¹' Icc a c) A (D.leftSphereMap q₂ (ℓ + 1) ε c)
            (boundaryGen gD') ∧
      (∀ x (_hx : x ∈ crit), g x = g q₁ → x ≠ q₁ → ∀ y : EuclideanSpace ℝ (Fin (ℓ + 1)), y ≠ 0 →
        E.leftSphereHit x (ℓ + 1) ε c y = D.leftSphereHit x (ℓ + 1) ε c y) ∧
      (∀ y : EuclideanSpace ℝ (Fin (ℓ + 1)), y ≠ 0 →
        E.leftSphereMap q₂ (ℓ + 1) ε c y = D.leftSphereMap q₂ (ℓ + 1) ε c y) ∧
      ∃ ρ > 0, ∀ x (hx : x ∈ crit), g x = g q₁ → x ≠ q₂ → E.noCommon q₂ hq₂ x hx ρ ρ := by
  obtain ⟨c₂, κ, hS, hpc, hLR⟩ := exists_slideSetup hg D hcrit hε hεr hℓ hℓn hq₁ hq₂ hne hk₁ hk₂
    hac hcq₂ hq₂q₁ hq₁b hunit hslab hidx hnoc hrmgap hV₀
  obtain ⟨η, hη, Ch, Ch₂, hCh, hCh₂, htw, hLdisj, K, Hs, hfin, Z, Z₂, hZ, hZ₂, E, E₂, hE, hE₂,
    hEchart, hErm, hE₂chart, hE₂rm⟩ := exists_slide_realization hg D hq₁ hq₂ hS hidxL hpc hLR
  obtain ⟨m, hm, hcl₁, hcl₂⟩ := slide_class_change_pair A hg D hcrit hq₁ hq₂ hS Ch Ch₂ hCh hCh₂ htw
    hfin hZ hZ₂ E E₂ hE hE₂ hEchart hE₂chart gD' hgD'
  have hK : IsCompact K := hfin.1
  have hKU₂ : K ⊆ slideDom (n - 1) (η / 2) := hfin.2.1
  have hmono : slideDom (n - 1) (η / 2) ⊆ slideDom (n - 1) η := by
    intro y hy
    refine ⟨hy.1, hy.2.1, fun j hj => ?_⟩
    have := hy.2.2 j hj
    linarith
  have hKU : K ⊆ slideDom (n - 1) η := hKU₂.trans hmono
  have hH₁K : ∀ y, y ∉ K → Hs 1 y = y := fun y hy => hfin.2.2.2.2.2.1 1 y hy
  have hH₁bij : Function.Bijective (Hs 1) := hfin.2.2.2.1 1
  have hend : ∀ y ∈ slideA (n - 1) ℓ, y ∈ slideDom (n - 1) (η / 2) →
      Hs 1 y ∉ slideB (n - 1) ℓ := hfin.2.2.2.2.2.2.2.2.2.1
  have hH₁ : ∀ θ : ℝ, K ⊆ slideDom (n - 1) θ → ∀ y ∈ slideA (n - 1) ℓ,
      y ∈ slideDom (n - 1) θ → Hs 1 y ∉ slideB (n - 1) ℓ := by
    intro θ _ y hyA _
    by_cases hyK : y ∈ K
    · exact hend y hyA (hKU₂ hyK)
    · rw [hH₁K y hyK]
      intro hyB
      have h1 := hyA.1
      have h2 := hyB.1
      rw [h1] at h2
      norm_num at h2
  have hunit' : ∀ y, g y ∈ Icc (g q₂ + ε) (g q₁ - ε) → ∀ x hx, y ∉ D.smallBall x hx :=
    fun y hy x hx => hS.hunit y (Or.inr hy) x hx
  have hD : ∀ x (hx : x ∈ crit), g x = g q₁ → x ≠ q₁ →
      Disjoint (D.rightSphere q₂ hq₂ ε c₂) (D.leftSphere x hx ε c₂) :=
    fun x hx hxq _ => (hLR x hx hxq).symm
  rcases hm with hm | hm <;> rcases hδ with hδ | hδ
  · subst hm; subst hδ
    obtain ⟨hVeq, hhit, hsph⟩ := slide_untouched hg D hq₁ hq₂ hS Ch hCh hKU hZ E hE hEchart
    obtain ⟨ρ, hρ, hnc⟩ := noCommon_after_slide hg.smooth D hε hεr hq₁ hq₂ Ch hCh.1 hCh.2.1 hCh.2.2
      hS.hq₂c₂ hS.hc₂q₁ hunit' hS.hdisj (fun x hx h1 h2 => (hLdisj x hx h1 h2).1) hD hKU hH₁K
      hH₁bij (hH₁ η hKU) hZ E hE hEchart hErm
    exact ⟨E, hEchart, hErm, ⟨c₂, κ, hS.hq₂c₂, hS.hc₂q₁, hVeq⟩, hcl₁,
      fun x hx h1 h2 => hhit x hx h1 (hLdisj x hx h1 h2).1, hsph, ρ, hρ, hnc⟩
  · subst hm; subst hδ
    obtain ⟨hVeq, hhit, hsph⟩ :=
      slide_untouched hg D hq₁ hq₂ hS Ch₂ hCh₂ hKU₂ hZ₂ E₂ hE₂ hE₂chart
    obtain ⟨ρ, hρ, hnc⟩ := noCommon_after_slide hg.smooth D hε hεr hq₁ hq₂ Ch₂ hCh₂.1 hCh₂.2.1
      hCh₂.2.2 hS.hq₂c₂ hS.hc₂q₁ hunit' hS.hdisj (fun x hx h1 h2 => (hLdisj x hx h1 h2).2) hD
      hKU₂ hH₁K hH₁bij (hH₁ (η / 2) hKU₂) hZ₂ E₂ hE₂ hE₂chart hE₂rm
    refine ⟨E₂, hE₂chart, hE₂rm, ⟨c₂, κ, hS.hq₂c₂, hS.hc₂q₁, hVeq⟩, ?_,
      fun x hx h1 h2 => hhit x hx h1 (hLdisj x hx h1 h2).2, hsph, ρ, hρ, hnc⟩
    rw [hcl₂]; abel
  · subst hm; subst hδ
    obtain ⟨hVeq, hhit, hsph⟩ :=
      slide_untouched hg D hq₁ hq₂ hS Ch₂ hCh₂ hKU₂ hZ₂ E₂ hE₂ hE₂chart
    obtain ⟨ρ, hρ, hnc⟩ := noCommon_after_slide hg.smooth D hε hεr hq₁ hq₂ Ch₂ hCh₂.1 hCh₂.2.1
      hCh₂.2.2 hS.hq₂c₂ hS.hc₂q₁ hunit' hS.hdisj (fun x hx h1 h2 => (hLdisj x hx h1 h2).2) hD
      hKU₂ hH₁K hH₁bij (hH₁ (η / 2) hKU₂) hZ₂ E₂ hE₂ hE₂chart hE₂rm
    refine ⟨E₂, hE₂chart, hE₂rm, ⟨c₂, κ, hS.hq₂c₂, hS.hc₂q₁, hVeq⟩, ?_,
      fun x hx h1 h2 => hhit x hx h1 (hLdisj x hx h1 h2).2, hsph, ρ, hρ, hnc⟩
    rw [hcl₂]; abel
  · subst hm; subst hδ
    obtain ⟨hVeq, hhit, hsph⟩ := slide_untouched hg D hq₁ hq₂ hS Ch hCh hKU hZ E hE hEchart
    obtain ⟨ρ, hρ, hnc⟩ := noCommon_after_slide hg.smooth D hε hεr hq₁ hq₂ Ch hCh.1 hCh.2.1 hCh.2.2
      hS.hq₂c₂ hS.hc₂q₁ hunit' hS.hdisj (fun x hx h1 h2 => (hLdisj x hx h1 h2).1) hD hKU hH₁K
      hH₁bij (hH₁ η hKU) hZ E hE hEchart hErm
    exact ⟨E, hEchart, hErm, ⟨c₂, κ, hS.hq₂c₂, hS.hc₂q₁, hVeq⟩, hcl₁,
      fun x hx h1 h2 => hhit x hx h1 (hLdisj x hx h1 h2).1, hsph, ρ, hρ, hnc⟩

variable [SigmaCompactSpace M]

/-- **Handle slides.** For two points `q₁ ≠ q₂` of index `ℓ + 1` of a block configuration and a sign
`δ`, a modification above the middle level `c` replaces the class of the attaching sphere of `q₁` in
`H_ℓ(f⁻¹[a, c], A)` by its sum with `δ` times the class of the attaching sphere of `q₂`, and does
not change the classes of the other attaching spheres. Here `A` is any subset of the manifold; for
the empty set the classes are those of the absolute homology. -/
theorem exists_slide_classes (A : Set M) (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n) (hV₀ : PathConnectedSpace (f ⁻¹' {a})) {q₁ q₂ : M}
    (hq₁ : q₁ ∈ B.upperIndexCriticalPoints) (hq₂ : q₂ ∈ B.upperIndexCriticalPoints) (hne : q₁ ≠ q₂)
    {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (gD' : relativeHomology integerCoefficients (TopCat.of (ULift (Disk (ℓ + 1))))
      (ULift.down ⁻¹' diskSphere (ℓ + 1)) (ℓ + 1)) (hgD' : isGen gD') :
    ∃ g : M → ℝ, ModifiedWithin f a b g ∧ MorseStrip I g a b ∧ sameCritIn I f g a b ∧
      ModifiedWithin f B.c b g ∧
      ∃ B' : BlockConfig I g a b ℓ, B'.crit = B.crit ∧ B'.c = B.c ∧ B'.α = B.α ∧ B'.ε ≤ B.ε ∧
        (∀ x (hx : x ∈ B.crit) (hx' : x ∈ B'.crit), (B'.D.chart x hx').χ = (B.D.chart x hx).χ ∧
          (B'.D.chart x hx').k = (B.D.chart x hx).k) ∧
        (∃ φ : M → ℝ, Continuous φ ∧ (∃ m M₀ : ℝ, 0 < m ∧ ∀ x, m ≤ φ x ∧ φ x ≤ M₀) ∧
          ∀ z, f z ≤ B.c → B'.D.V z = φ z • B.D.V z) ∧
        sphereClass (f ⁻¹' Icc a B.c) A
            (B'.D.leftSphereMap q₁ (ℓ + 1) B'.ε B.c) (boundaryGen gD') =
          sphereClass (f ⁻¹' Icc a B.c) A
              (B.D.leftSphereMap q₁ (ℓ + 1) B.ε B.c) (boundaryGen gD') +
            δ • sphereClass (f ⁻¹' Icc a B.c) A
              (B.D.leftSphereMap q₂ (ℓ + 1) B.ε B.c) (boundaryGen gD') ∧
        ∀ q ∈ B.upperIndexCriticalPoints, q ≠ q₁ →
          sphereClass (f ⁻¹' Icc a B.c) A
              (B'.D.leftSphereMap q (ℓ + 1) B'.ε B.c) (boundaryGen gD') =
            sphereClass (f ⁻¹' Icc a B.c) A
              (B.D.leftSphereMap q (ℓ + 1) B.ε B.c) (boundaryGen gD') := by
  classical
  have hq₁c : q₁ ∈ B.crit := (B.mem_upperIndexCriticalPoints.1 hq₁).1
  have hq₂c : q₂ ∈ B.crit := (B.mem_upperIndexCriticalPoints.1 hq₂).1
  obtain ⟨g₁, hmod₁, hmod₁c, hg₁, hsame₁, hlev₁, hcrit₁, D₁, ε₁, hε₁, hε₁B, hεr₁, hchart₁,
    hcq₂, hq₂q₁, hunit₁, hslab₁, hnoc₁, hrmgap₁, ⟨φ₁, hφ₁c, ⟨m₁, M₁, hm₁, hφ₁b⟩, hφ₁V⟩,
    hsph₁, hsph₂⟩ := exists_lowered_stage hf B hq₁ hq₂ hne
  have hfq₁ : f q₁ = B.β := B.hQ q₁ hq₁c (B.mem_upperIndexCriticalPoints.1 hq₁).2
  have hg₁q₁ : g₁ q₁ = B.β := by rw [hlev₁ q₁ hq₁c hne, hfq₁]
  have hidx₁ : ∀ x ∈ B.crit, morseIndex I g₁ x = morseIndex I f x := fun x hx =>
    hsame₁.2 x ((B.hcrit x).1 hx).1 ((B.hcrit x).1 hx).2
  have hkq : ∀ q (hq : q ∈ B.upperIndexCriticalPoints),
      (D₁.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).k = ℓ + 1 := fun q hq => by
    obtain ⟨hqc, hqi⟩ := B.mem_upperIndexCriticalPoints.1 hq
    rw [(hchart₁ q hqc).2, ← (B.D.chart q hqc).hkidx]
    exact hqi
  have hac : a < B.c := by linarith [B.haα, B.hαc, B.hε]
  have hq₁b : g₁ q₁ < b := by rw [hg₁q₁]; exact B.hβb
  have hαβ : B.α < B.β := by linarith [B.hαc, B.hcβ, B.hε]
  have hidxL : ∀ x ∈ B.crit, g₁ x = g₁ q₁ → morseIndex I g₁ x = ℓ + 1 := by
    intro x hx hxl
    rw [hidx₁ x hx]
    by_cases hxq₂ : x = q₂
    · subst hxq₂; exact (B.mem_upperIndexCriticalPoints.1 hq₂).2
    · have hfx : f x = B.β := by rw [← hlev₁ x hx hxq₂, hxl, hg₁q₁]
      have h1 := B.hmin x hx
      rcases Nat.lt_or_ge (ℓ + 1) (morseIndex I f x) with h2 | h2
      · exact absurd (B.hhigh x hx h2) (by rw [hfx]; exact lt_irrefl _)
      · rcases Nat.lt_or_ge (morseIndex I f x) (ℓ + 1) with h3 | h3
        · have h4 : morseIndex I f x = ℓ := by omega
          have := B.hP x hx h4
          linarith
        · omega
  have hidx : ∀ x ∈ B.crit, g₁ x < g₁ q₁ →
      2 ≤ morseIndex I g₁ x ∧ morseIndex I g₁ x + 2 ≤ n := by
    intro x hx hxl
    rw [hidx₁ x hx]
    have h1 := B.hmin x hx
    have h2 : morseIndex I f x ≤ ℓ + 1 := by
      by_cases hxq₂ : x = q₂
      · subst hxq₂; exact (B.mem_upperIndexCriticalPoints.1 hq₂).2.le
      · have hfx : f x < B.β := by rw [← hlev₁ x hx hxq₂, ← hg₁q₁]; exact hxl
        by_contra h3
        have := B.hhigh x hx (by omega)
        linarith
    omega
  have hV₀' : PathConnectedSpace ↥(g₁ ⁻¹' {a}) := by
    rw [hmod₁.preimage_singleton_left]; exact hV₀
  obtain ⟨E, hEchart, hErm, ⟨c₂, κ, hc₂lo, hc₂hi, hEV⟩, hclass, hothers, hq₂sph, ⟨ρ, hρ, hnocE⟩⟩ :=
    exists_slideField A hg₁ D₁ hcrit₁ hε₁ hεr₁ hℓ hℓn hq₁c hq₂c hne
      (hkq q₁ hq₁) (hkq q₂ hq₂) hac hcq₂ hq₂q₁ hq₁b hunit₁ hslab₁ hidxL hidx hnoc₁ hrmgap₁ hV₀' hδ
      gD' hgD'
  have hεrE : ∀ x hx, (E.chart x hx).r₀ ^ 2 < 2 * ε₁ ∧ 8 * ε₁ < E.rm x hx ^ 2 := by
    intro x hx; rw [hEchart x hx, hErm x hx]; exact hεr₁ x hx
  have hq₂lev : B.c < g₁ q₂ - ε₁ ∧ g₁ q₂ + ε₁ < B.β - ε₁ := ⟨hcq₂, by rw [← hg₁q₁]; exact hq₂q₁⟩
  have hnocE' : ∃ ρ > 0, ∀ x (hx : x ∈ B.crit), g₁ x = B.β → x ≠ q₂ →
      E.noCommon q₂ (B.mem_upperIndexCriticalPoints.1 hq₂).1 x hx ρ ρ :=
    ⟨ρ, hρ, fun x hx hxβ hxq₂ => hnocE x hx (by rw [hxβ, hg₁q₁]) hxq₂⟩
  obtain ⟨g, hmod₂, hmod₂c, hg, hsame₂, B', hB'crit, hB'c, hB'α, hB'ε, hB'chart,
    ⟨φ₃, hφ₃c, ⟨m₃, M₃, hm₃, hφ₃b⟩, hφ₃V⟩, hsph'q, hsph'q₂⟩ :=
    exists_merged_stage B hq₂ hg₁ hcrit₁ hidx₁ hlev₁ E hε₁ hε₁B hεrE hq₂lev hnocE'
  have hIcc : g₁ ⁻¹' Icc a B.c = f ⁻¹' Icc a B.c := by
    ext x
    by_cases hx : f x ∈ Ioo B.c b
    · have hg := hmod₁c.mapsTo hx
      simp only [mem_preimage, mem_Icc]
      constructor
      · intro h; exact absurd h.2 (not_le.2 hg.1)
      · intro h; exact absurd h.2 (not_le.2 hx.1)
    · simp only [mem_preimage, hmod₁c.eqOn hx]
  have hSne : ∀ z ∈ Spheres.unitSphere ℓ, z ≠ 0 := by
    intro z hz h
    subst h
    simp at hz
  have key : ∀ {F G : EuclideanSpace ℝ (Fin (ℓ + 1)) → M}, (∀ y, y ≠ 0 → F y = G y) →
      sphereClass (f ⁻¹' Icc a B.c) A F (boundaryGen gD') =
        sphereClass (f ⁻¹' Icc a B.c) A G (boundaryGen gD') :=
    fun h => sphereClass_congr _ _ (fun z hz => h z (hSne z hz)) _
  have hclass' := hclass
  rw [hIcc] at hclass'
  refine ⟨g, hmod₁.trans hmod₂, hg, hsame₁.trans hmod₁ hsame₂, hmod₁c.trans hmod₂c, B', hB'crit,
    hB'c, hB'α, hB'ε.trans hε₁B, ?_, ?_, ?_, ?_⟩
  · intro x hx hx'
    rw [(hB'chart x hx hx').1, (hB'chart x hx hx').2, hEchart x hx]
    exact hchart₁ x hx
  · refine ⟨fun z => φ₃ z * φ₁ z, hφ₃c.mul hφ₁c, ⟨m₃ * m₁, M₃ * M₁, mul_pos hm₃ hm₁, fun x => ?_⟩,
      fun z hz => ?_⟩
    · obtain ⟨h31, h32⟩ := hφ₃b x
      obtain ⟨h11, h12⟩ := hφ₁b x
      exact ⟨mul_le_mul h31 h11 hm₁.le (hm₃.le.trans h31),
        mul_le_mul h32 h12 (hm₁.le.trans h11) ((hm₃.le.trans h31).trans h32)⟩
    · have hg₁z : g₁ z = f z := hmod₁c.eqOn (fun h => absurd h.1 (not_lt.2 hz))
      have hEz : E.V z = D₁.V z := by
        apply hEV
        intro h
        have := h.1
        linarith
      rw [hφ₃V z, hEz, hφ₁V z hz, smul_smul]
  · rw [key (hsph'q q₁ hq₁ hne), hclass', key (hsph₁ q₁ hq₁ hne), key hsph₂]
  · intro q hq hqq₁
    by_cases hqq₂ : q = q₂
    · subst hqq₂
      rw [key hsph'q₂, key hq₂sph, key hsph₂]
    · have hgq : g₁ q = g₁ q₁ := by
        obtain ⟨hqc, hqi⟩ := B.mem_upperIndexCriticalPoints.1 hq
        rw [hlev₁ q hqc hqq₂, B.hQ q hqc hqi, hg₁q₁]
      rw [key (hsph'q q hq hqq₂), key (hothers q (B.mem_upperIndexCriticalPoints.1 hq).1 hgq hqq₁),
        key (hsph₁ q hq hqq₂)]

end TopComb.LowestHandles
