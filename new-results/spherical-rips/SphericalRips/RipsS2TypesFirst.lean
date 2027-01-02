import SphericalRips.RipsS2TypesCover
import SphericalRips.RipsS2TypesMin
import SphericalRips.RipsTightCover
import SphericalRips.RipsFinal
import SphericalRips.RipsSymCircle

/-!
# The first occurrence of pair-covering sets

Manuscript, Lemma `lem:firstoccur`: on `S²`, a pair-covering set of `8` points has diameter at
least `r₇`, with equality only for the regular heptagonal pyramid. A pair-covering set of `7`
points, respectively `10` points, has diameter at least `r₉`, with equality only for `Σ`,
respectively the regular nonagon pyramid. On `S¹`, a pair-covering set of `p` points, `p` odd, has
diameter at least `u_p`, with equality only for the regular `p`-gon.

The proof follows the manuscript. The labeled pair-covered `k`-tuples of diameter at most `t`
form a compact set (`pcTup`, closed by local constancy of the positive bases). A tuple of minimal
diameter is a local maximum of `minIn` and therefore carries a nonzero stress
(`exists_stress_of_isMax_nhds`). Its stressed support is classified (Theorem `thm:s2spectrum`,
`s2_support_cases`; Lemma `lem:circle` on the circle), it is rigid, so every point of the tuple
lies in it, and the number of points decides.

* `IsCopyOf z S`: `S` is the image of the configuration `z` under a linear isometry.
* `s2_support_cases`: the stressed supports of stationary configurations on `S²` of diameter at
  most `r₉`, with their rigidity.
* `firstoccur_eight`, `firstoccur_seven`, `firstoccur_ten`, `firstoccur_circle`: Lemma
  `lem:firstoccur`.

The classification on `(r₅, r₉]` is used through `s2_spectrum_r5_r9_of_katzTiling`, so the
results on `S²` in this module take Katz's tiling lemma `KatzTiling` as a hypothesis. It is
discharged downstream by `katzTiling`; for instance `thm_s2types_models` has no hypothesis.
-/

noncomputable section

open Finset Real Topology Filter
open scoped RealInnerProductSpace

namespace SphericalRips.Law

/-! ## Congruent copies -/

section Copy

variable {m : ℕ} {κ : Type*}

/-- `S` is a congruent copy of the configuration `z`: the image of `z` under a linear isometry,
with a bijective labeling. -/
def IsCopyOf (z : κ → Eu m) (S : Finset (Eu m)) : Prop :=
  ∃ e : κ ≃ S, ∃ L : Eu m ≃ₗᵢ[ℝ] Eu m, ∀ i, L (z i) = e i

theorem IsCopyOf.card [Fintype κ] {z : κ → Eu m} {S : Finset (Eu m)} (h : IsCopyOf z S) :
    S.card = Fintype.card κ := by
  obtain ⟨e, -, -⟩ := h
  rw [← Fintype.card_coe S, Fintype.card_congr e.symm]

/-- A copy of a rigid configuration is rigid. -/
theorem IsCopyOf.mem_of_rigid {z : κ → Eu m} {S : Finset (Eu m)} (h : IsCopyOf z S) {a : ℝ}
    (hrig : Rigid z a) {u : Eu m} (hu : ‖u‖ = 1) (hc : ∀ s ∈ S, -a ≤ ⟪u, s⟫) : u ∈ S := by
  obtain ⟨e, L, hL⟩ := h
  obtain ⟨i, hi⟩ := hrig (L.symm u) (by rw [LinearIsometryEquiv.norm_map]; exact hu) fun i => by
    rw [← LinearIsometryEquiv.inner_map_map L, LinearIsometryEquiv.apply_symm_apply, hL i]
    exact hc _ (e i).2
  have : u = L (z i) := by rw [← hi, LinearIsometryEquiv.apply_symm_apply]
  rw [this, hL i]; exact (e i).2

end Copy

/-! ## Stressed supports and the labels of a stationary configuration -/

section Support

variable {m : ℕ} {ι : Type*} [Fintype ι]

theorem stressedSupport_subset_image (x : ι → Eu m) (w : ι → ι → ℝ) :
    stressedSupport x w ⊆ univ.image x :=
  image_subset_image (filter_subset _ _)

/-- If the stressed support is rigid at the closed bound `D`, every label of the configuration
is one of its points. -/
theorem mem_support_of_rigid {x : ι → Eu m} (hx : IsUnit x) {D : ℝ} (hb : PairBound x (-cos D))
    {w : ι → ι → ℝ}
    (hrig : ∀ u : Eu m, ‖u‖ = 1 → (∀ s ∈ stressedSupport x w, cos D ≤ ⟪u, s⟫) →
      u ∈ stressedSupport x w) (i : ι) : x i ∈ stressedSupport x w := by
  refine hrig (x i) (hx i) fun s hs => ?_
  obtain ⟨j, -, rfl⟩ := mem_image.mp (stressedSupport_subset_image x w hs)
  by_cases hij : i = j
  · subst hij; rw [real_inner_self_eq_norm_sq, hx i, one_pow]; exact cos_le_one D
  · have := hb i j hij; linarith

/-- With a rigid support, the support is the set of all labels. -/
theorem stressedSupport_eq_image_of_rigid {x : ι → Eu m} (hx : IsUnit x) {D : ℝ}
    (hb : PairBound x (-cos D)) {w : ι → ι → ℝ}
    (hrig : ∀ u : Eu m, ‖u‖ = 1 → (∀ s ∈ stressedSupport x w, cos D ≤ ⟪u, s⟫) →
      u ∈ stressedSupport x w) : stressedSupport x w = univ.image x := by
  refine subset_antisymm (stressedSupport_subset_image x w) fun v hv => ?_
  obtain ⟨i, -, rfl⟩ := mem_image.mp hv
  exact mem_support_of_rigid hx hb hrig i

end Support

/-! ## The stressed supports on `S²` up to `r₉` -/

theorem cos_zeta_two : cos (zeta 2) = -1 / 3 := by
  rw [zeta, cos_arccos (by norm_num) (by norm_num)]; norm_num

theorem rP_gt_pi_div_two {p : ℕ} (hp : 2 < p) : π / 2 < rP p := by
  rw [rP, ← arccos_zero]
  exact arccos_lt_arccos (by linarith [aP_lt_half hp]) (by linarith [aP_pos hp]) (by norm_num)

/-- **The stationary configurations of `S²` up to `r₉`** (Theorem `thm:s2spectrum`, with
Lemmas `lem:norm`, `lem:pyramid`, `lem:stack` for rigidity): the stressed support `S` of a
stationary configuration of diameter `D ∈ (0, r₉]` is rigid at the closed bound `D`, and either
`D < r₇` and `S` has at most six points (the regular tetrahedron or the pentagonal pyramid), or
`D = r₇` and `S` is a regular heptagonal pyramid, or `D = r₉` and `S` is a copy of `Σ` or of the
regular nonagon pyramid. -/
theorem s2_support_cases (hK : KatzTiling) {ι : Type} [Fintype ι] (y : ι → Eu 3) (hy : IsUnit y)
    {D : ℝ} (hD0 : 0 < D) (hD9 : D ≤ rP 9) (hb : PairBound y (-cos D)) {w : ι → ι → ℝ}
    (hw : IsStress y (-cos D) w) (hw0 : w ≠ 0) :
    (∀ u : Eu 3, ‖u‖ = 1 → (∀ s ∈ stressedSupport y w, cos D ≤ ⟪u, s⟫) →
      u ∈ stressedSupport y w) ∧
    ((D < rP 7 ∧ (stressedSupport y w).card ≤ 6) ∨
      (D = rP 7 ∧ IsCopyOf (pyramid 7) (stressedSupport y w)) ∨
      (D = rP 9 ∧ IsCopyOf stack (stressedSupport y w)) ∨
      (D = rP 9 ∧ IsCopyOf (pyramid 9) (stressedSupport y w))) := by
  have hr9 : rP 9 < π := rP_lt_pi (by norm_num)
  have hst : StationaryDiam 2 D := ⟨hD0, by linarith, ι, inferInstance, y, hy, hb, w, hw, hw0⟩
  have hζ : zeta 2 ≤ D := by
    by_contra h; push Not at h; exact not_stationaryDiam_of_lt_zeta hD0 h hst
  have h37 : rP 3 < rP 7 := rP_lt_rP (by norm_num) (by norm_num)
  have h57 : rP 5 < rP 7 := rP_lt_rP (by norm_num) (by norm_num)
  have h79 : rP 7 < rP 9 := rP_lt_rP (by norm_num) (by norm_num)
  rw [← rP_three] at hζ
  rcases hζ.lt_or_eq with hζ | hζ
  · rcases lt_trichotomy D (rP 5) with h5 | h5 | h5
    · exact absurd hst (s2_spectrum_upto_r5.2.1 D hζ h5)
    · -- the regular pentagonal pyramid
      subst h5
      have hc : cos (rP 5) = -aP 5 := cos_rP (by norm_num)
      rw [hc, neg_neg] at hb hw
      have hcopy : IsCopyOf (pyramid 5) (stressedSupport y w) :=
        s2_spectrum_upto_r5.2.2 y hy hb w hw hw0
      refine ⟨fun u hu hcu => hcopy.mem_of_rigid (pyramid_rigid (by decide) (by norm_num)) hu
        fun s hs => by have := hcu s hs; rw [hc] at this; exact this, Or.inl ⟨h57, ?_⟩⟩
      rw [hcopy.card]; simp
    · have spec := s2_spectrum_r5_r9_of_katzTiling hK
      rcases spec.2.1 D h5 hD9 hst with h7 | h9
      · subst h7
        have hc : cos (rP 7) = -aP 7 := cos_rP (by norm_num)
        rw [hc, neg_neg] at hb hw
        have hcopy : IsCopyOf (pyramid 7) (stressedSupport y w) := spec.2.2.1 y hy hb w hw hw0
        exact ⟨fun u hu hcu => hcopy.mem_of_rigid (pyramid_rigid (by decide) (by norm_num)) hu
          fun s hs => by have := hcu s hs; rw [hc] at this; exact this,
          Or.inr (Or.inl ⟨rfl, hcopy⟩)⟩
      · subst h9
        have hc : cos (rP 9) = -aP 9 := cos_rP (by norm_num)
        rw [hc, neg_neg] at hb hw
        rcases spec.2.2.2 y hy hb w hw hw0 with hcopy | hcopy
        · exact ⟨fun u hu hcu => IsCopyOf.mem_of_rigid hcopy stack_rigid hu
            fun s hs => by have := hcu s hs; rw [hc] at this; exact this,
            Or.inr (Or.inr (Or.inl ⟨rfl, hcopy⟩))⟩
        · exact ⟨fun u hu hcu => IsCopyOf.mem_of_rigid hcopy
            (pyramid_rigid (by decide) (by norm_num)) hu
            fun s hs => by have := hcu s hs; rw [hc] at this; exact this,
            Or.inr (Or.inr (Or.inr ⟨rfl, hcopy⟩))⟩
  · -- the regular tetrahedron at `ζ₂`
    rw [rP_three] at hζ
    subst hζ
    have hc : cos (zeta 2) = -1 / 3 := cos_zeta_two
    obtain ⟨hcard, hreg⟩ := (stationary_spectrum_supports (k := 1) le_rfl).2.1 y hy hb w hw hw0
    refine ⟨fun u hu hcu => ?_, Or.inl ⟨by rw [← rP_three]; exact h37, by rw [hcard]; norm_num⟩⟩
    refine mem_of_compatible_regular (m := 3) (by norm_num) hcard
      (fun t ht => ?_) (fun t ht s hs hts => ?_) hu fun t ht => ?_
    · obtain ⟨i, -, rfl⟩ := mem_image.mp (stressedSupport_subset_image y w ht); exact hy i
    · have := hreg t ht s hs hts; rw [this]; norm_num
    · have := hcu t ht; rw [hc] at this; norm_num; linarith

/-! ## Pair-covered tuples of bounded diameter -/

section PcTup

variable {m : ℕ}

/-- The labeled pair-covered `k`-tuples of unit vectors with `minIn ≥ c` (diameter at most
`arccos c`). -/
def pcTup (k m : ℕ) (c : ℝ) : Set (Fin k → Eu m) :=
  {y | IsUnit y ∧ c ≤ minIn y} ∩ {y | PairCovLab y univ}

theorem mem_bandTup_of_minIn {k : ℕ} {y : Fin k → Eu m} {c : ℝ} (hy : IsUnit y) (hc : c ≤ minIn y)
    (hc1 : c ≤ 1) : y ∈ bandTup m (Fin k) (-c) :=
  ⟨hy, (pairBound_iff_le_minIn hy (by rw [neg_neg]; exact hc1)).mpr (by rw [neg_neg]; exact hc)⟩

/-- In the band, `minIn` attains its maximum on a nonempty `pcTup`. -/
theorem exists_max_pcTup {k : ℕ} {c : ℝ} (hα : BandParam m (-c)) (hc1 : c ≤ 1)
    (hne : (pcTup k m c).Nonempty) :
    ∃ x ∈ pcTup k m c, ∀ y ∈ pcTup k m c, minIn y ≤ minIn x := by
  refine exists_max_minIn (isClosed_sublevel_of_locallyConstant fun z hz hzc => ?_)
    (fun y hy => hy.1.1) hne
  exact eventually_pairCovLab_iff (hα.noSmall (mem_bandTup_of_minIn hz hzc hc1) univ)

/-- An enumeration of a pair-covering set of `k` points is a pair-covered tuple. -/
theorem exists_mem_pcTup {k : ℕ} {X : Finset (Eu m)} (hcard : X.card = k)
    (hunit : ∀ v ∈ X, ‖v‖ = 1) (hpc : PairCovering X) {c : ℝ} (hα : BandParam m (-c))
    (hc1 : c ≤ 1) (hb : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → c ≤ ⟪v, u⟫) :
    ∃ x : Fin k → Eu m, univ.image x = X ∧ x ∈ pcTup k m c := by
  let e : Fin k ≃ X := (X.equivFin.trans (finCongr hcard)).symm
  set x : Fin k → Eu m := fun i => (e i : Eu m) with hxdef
  have hinj : Function.Injective x := fun i j h => e.injective (Subtype.ext h)
  have him : univ.image x = X := by
    ext v; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hv => ⟨e.symm ⟨v, hv⟩, by simp [hxdef]⟩⟩
  have hxu : IsUnit x := fun i => hunit _ (e i).2
  have hmin : c ≤ minIn x := by
    refine le_minIn_iff.mpr ⟨hc1, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij; rw [real_inner_self_eq_norm_sq, hxu i, one_pow]; exact hc1
    · exact hb _ (e i).2 _ (e j).2 fun h => hij (hinj h)
  have hxb := mem_bandTup_of_minIn hxu hmin hc1
  refine ⟨x, him, ⟨hxu, hmin⟩, ?_⟩
  show PairCovLab x univ
  rw [show (PairCovLab x univ) ↔ PairCovering (univ.image x) from
    pairCovLab_iff_image (hα.noSmall hxb univ) (noSmall_image_of_mem_bandTup hα hxb)
      hinj.injOn, him]
  exact hpc

/-- The points of a pair-covered tuple form a pair-covering set of `k` points. -/
theorem image_of_mem_pcTup {k : ℕ} {c : ℝ} (hα : BandParam m (-c)) (hc1 : c ≤ 1)
    {y : Fin k → Eu m} (hy : y ∈ pcTup k m c) :
    (univ.image y).card = k ∧ (∀ v ∈ univ.image y, ‖v‖ = 1) ∧ PairCovering (univ.image y) ∧
      ∀ v ∈ univ.image y, ∀ u ∈ univ.image y, v ≠ u → minIn y ≤ ⟪v, u⟫ := by
  have hinj := hy.2.injective
  have hyb := mem_bandTup_of_minIn hy.1.1 hy.1.2 hc1
  refine ⟨by rw [card_image_of_injective _ hinj, card_fin], fun v hv => ?_, ?_,
    fun v hv u hu _ => ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hv; exact hy.1.1 i
  · exact (pairCovLab_iff_image (hα.noSmall hyb univ) (noSmall_image_of_mem_bandTup hα hyb)
      hinj.injOn).mp hy.2
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    obtain ⟨j, -, rfl⟩ := mem_image.mp hu
    exact minIn_le_inner y i j

/-- **The minimizer is stationary.** A maximizer `x` of `minIn` on `pcTup k m (cos t)` (in the
band, `k ≥ 2`) carries a nonzero stress at its own diameter `D = arccos (minIn x) ≤ t`. -/
theorem stationary_of_max_pcTup {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π)
    (hα : BandParam m (-cos t)) {x : Fin k → Eu m} (hx : x ∈ pcTup k m (cos t))
    (hmax : ∀ y ∈ pcTup k m (cos t), minIn y ≤ minIn x) :
    0 < arccos (minIn x) ∧ arccos (minIn x) ≤ t ∧ cos (arccos (minIn x)) = minIn x ∧
      PairBound x (-cos (arccos (minIn x))) ∧
      ∃ w, IsStress x (-cos (arccos (minIn x))) w ∧ w ≠ 0 := by
  have hinj := hx.2.injective
  have hxb := mem_bandTup_of_minIn hx.1.1 hx.1.2 (cos_le_one t)
  have hlt : minIn x < 1 := by
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
    exact (minIn_le_inner x _ _).trans_lt
      (SphericalRips.inner_lt_one_of_ne hx.1.1 hinj h01)
  have hge : -1 ≤ minIn x := (neg_one_le_cos t).trans hx.1.2
  have hcos : cos (arccos (minIn x)) = minIn x := cos_arccos hge hlt.le
  obtain ⟨w, hw, hw0⟩ := exists_stress_of_isMax_nhds hx.1.1 hx.1.2
    (pairCovLab_mem_nhds (hα.noSmall hxb univ) hx.2) hlt
    fun y hyu hyc hyQ => hmax y ⟨⟨hyu, hyc⟩, hyQ⟩
  refine ⟨arccos_pos.mpr hlt, ?_, hcos, ?_, w, by rw [hcos]; exact hw, hw0⟩
  · calc arccos (minIn x) ≤ arccos (cos t) := arccos_le_arccos hx.1.2
      _ = t := arccos_cos ht0 htπ
  · rw [hcos]
    exact (pairBound_iff_le_minIn hx.1.1 (by rw [neg_neg]; exact minIn_le_one x)).mpr
      (by rw [neg_neg])

end PcTup

/-! ## Lemma `lem:firstoccur` on `S²` -/

section FirstS2

theorem bandParam_s2 {t : ℝ} (ht1 : π / 2 ≤ t) (ht9 : t ≤ rP 9) : BandParam 3 (-cos t) := by
  have hr9 := rP_lt_pi (p := 9) (by norm_num)
  refine ⟨by linarith [cos_nonpos_of_pi_div_two_le_of_le ht1 (by linarith)], ?_⟩
  have h1 : cos (rP 9) ≤ cos t :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) hr9.le ht9
  rw [cos_rP (by norm_num)] at h1
  have := aP_lt_half (p := 9) (by norm_num)
  push_cast; linarith

/-- **The key step of `lem:firstoccur` on `S²`.** For `π/2 ≤ t ≤ r₉` and a maximizer `x` of
`minIn` on `pcTup k 3 (cos t)`, with `D = arccos (minIn x) ≤ t` its diameter, the set of points
of `x` is its stressed support, and either `D < r₇` and `k ≤ 6`, or `D = r₇`, `k = 8` and the
points form a heptagonal pyramid, or `D = r₉` and the points form a copy of `Σ` (`k = 7`) or of
the nonagon pyramid (`k = 10`). -/
theorem key_s2 (hK : KatzTiling) {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht1 : π / 2 ≤ t)
    (ht9 : t ≤ rP 9) {x : Fin k → Eu 3} (hx : x ∈ pcTup k 3 (cos t))
    (hmax : ∀ y ∈ pcTup k 3 (cos t), minIn y ≤ minIn x) :
    arccos (minIn x) ≤ t ∧
      ((arccos (minIn x) < rP 7 ∧ k ≤ 6) ∨
        (arccos (minIn x) = rP 7 ∧ k = 8 ∧ IsCopyOf (pyramid 7) (univ.image x)) ∨
        (arccos (minIn x) = rP 9 ∧ k = 7 ∧ IsCopyOf stack (univ.image x)) ∨
        (arccos (minIn x) = rP 9 ∧ k = 10 ∧ IsCopyOf (pyramid 9) (univ.image x))) := by
  have hr9 := rP_lt_pi (p := 9) (by norm_num)
  obtain ⟨hD0, hDt, -, hb, w, hw, hw0⟩ := stationary_of_max_pcTup hk (by linarith [pi_pos])
    (by linarith) (bandParam_s2 ht1 ht9) hx hmax
  obtain ⟨hrig, hcases⟩ := s2_support_cases hK x hx.1.1 hD0 (hDt.trans ht9) hb hw hw0
  have heq := stressedSupport_eq_image_of_rigid hx.1.1 hb hrig
  have hcard : (univ.image x).card = k := by
    rw [card_image_of_injective _ hx.2.injective, card_fin]
  rw [heq] at hcases
  refine ⟨hDt, ?_⟩
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, hcard ▸ h2⟩
  · refine Or.inr (Or.inl ⟨h1, ?_, h2⟩)
    rw [← hcard, h2.card]; simp
  · refine Or.inr (Or.inr (Or.inl ⟨h1, ?_, h2⟩))
    rw [← hcard, h2.card, card_stackIdx]
  · refine Or.inr (Or.inr (Or.inr ⟨h1, ?_, h2⟩))
    rw [← hcard, h2.card]; simp

/-- Raising the bound. -/
theorem bound_mono {m : ℕ} {X : Finset (Eu m)} {t t' : ℝ} (ht0 : 0 ≤ t) (htt' : t ≤ t')
    (ht'π : t' ≤ π) (hb : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ ⟪v, u⟫) :
    ∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t' ≤ ⟪v, u⟫ :=
  fun v hv u hu h => (cos_le_cos_of_nonneg_of_le_pi ht0 ht'π htt').trans (hb v hv u hu h)

/-- The lower bound of `lem:firstoccur` on `S²`, uniformly: a pair-covering set of `k` points with
diameter at most `t < r_q` is excluded as soon as no support of the key step has diameter below
`r_q`. -/
theorem firstoccur_lower (hK : KatzTiling) {k q : ℕ} (hk : 2 ≤ k) (hq : q = 7 ∨ q = 9)
    (hno : ¬ (k ≤ 6) ∧ (q = 9 → k ≠ 8)) {X : Finset (Eu 3)} (hcard : X.card = k)
    (hunit : ∀ v ∈ X, ‖v‖ = 1) (hpc : PairCovering X) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π)
    (hb : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ ⟪v, u⟫) : rP q ≤ t := by
  have h79 : rP 7 < rP 9 := rP_lt_rP (by norm_num) (by norm_num)
  have hq9 : rP q ≤ rP 9 := by rcases hq with rfl | rfl <;> linarith
  have hqπ : π / 2 < rP q := by rcases hq with rfl | rfl <;> exact rP_gt_pi_div_two (by norm_num)
  by_contra hlt; push Not at hlt
  set t' := max t (π / 2) with ht'
  have ht'q : t' < rP q := max_lt hlt hqπ
  have ht'1 : π / 2 ≤ t' := le_max_right _ _
  have hα := bandParam_s2 ht'1 (ht'q.le.trans hq9)
  obtain ⟨x₀, -, hx₀⟩ := exists_mem_pcTup hcard hunit hpc hα (cos_le_one t')
    (bound_mono ht0 (le_max_left _ _) (max_le htπ (by linarith [pi_pos])) hb)
  obtain ⟨x, hx, hmax⟩ := exists_max_pcTup hα (cos_le_one t') ⟨x₀, hx₀⟩
  obtain ⟨hDt, hcases⟩ := key_s2 hK hk ht'1 (ht'q.le.trans hq9) hx hmax
  have hD := hDt.trans_lt ht'q
  rcases hcases with ⟨-, h⟩ | ⟨h1, h2, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hno.1 h
  · rcases hq with rfl | rfl
    · linarith
    · exact hno.2 rfl h2
  · linarith
  · linarith

/-- The equality case of `lem:firstoccur` on `S²`, uniformly: a pair-covering set `X` of `k`
points with diameter at most `r_q`, the lower bound `r_q` being known, is the point set of a
maximizer of `minIn` at the bound `r_q`, so the key step applies to it. -/
theorem firstoccur_key_eq (hK : KatzTiling) {k q : ℕ} (hk : 2 ≤ k) (hq : q = 7 ∨ q = 9)
    (hlow : ∀ X : Finset (Eu 3), X.card = k → (∀ v ∈ X, ‖v‖ = 1) → PairCovering X →
      ∀ t, 0 ≤ t → t ≤ π → (∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ ⟪v, u⟫) → rP q ≤ t)
    {X : Finset (Eu 3)} (hcard : X.card = k) (hunit : ∀ v ∈ X, ‖v‖ = 1) (hpc : PairCovering X)
    (hb : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos (rP q) ≤ ⟪v, u⟫) :
    ∃ x : Fin k → Eu 3, univ.image x = X ∧ arccos (minIn x) ≤ rP q ∧
      ((arccos (minIn x) < rP 7 ∧ k ≤ 6) ∨
        (arccos (minIn x) = rP 7 ∧ k = 8 ∧ IsCopyOf (pyramid 7) (univ.image x)) ∨
        (arccos (minIn x) = rP 9 ∧ k = 7 ∧ IsCopyOf stack (univ.image x)) ∨
        (arccos (minIn x) = rP 9 ∧ k = 10 ∧ IsCopyOf (pyramid 9) (univ.image x))) := by
  have h79 : rP 7 < rP 9 := rP_lt_rP (by norm_num) (by norm_num)
  have hq9 : rP q ≤ rP 9 := by rcases hq with rfl | rfl <;> linarith
  have hqπ : π / 2 < rP q := by rcases hq with rfl | rfl <;> exact rP_gt_pi_div_two (by norm_num)
  have hα := bandParam_s2 hqπ.le hq9
  obtain ⟨x, hxX, hx⟩ := exists_mem_pcTup hcard hunit hpc hα (cos_le_one _) hb
  refine ⟨x, hxX, key_s2 hK hk hqπ.le hq9 hx fun y hy => ?_⟩
  obtain ⟨hyc, hyu, hypc, hyb⟩ := image_of_mem_pcTup hα (cos_le_one _) hy
  have hge : -1 ≤ minIn y := (neg_one_le_cos _).trans hy.1.2
  have hcos : cos (arccos (minIn y)) = minIn y := cos_arccos hge (minIn_le_one y)
  have hl := hlow _ hyc hyu hypc (arccos (minIn y)) (arccos_nonneg _) (arccos_le_pi _)
    (by rw [hcos]; exact hyb)
  calc minIn y = cos (arccos (minIn y)) := hcos.symm
    _ ≤ cos (rP q) := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (arccos_le_pi _) hl
    _ ≤ minIn x := hx.1.2

/-- **Lemma `lem:firstoccur`, eight points.** On `S²`, a pair-covering set of `8` points has
diameter at least `r₇`, with equality only for the regular heptagonal pyramid: if all its pair
inner products are at least `cos t` (`0 ≤ t ≤ π`), then `r₇ ≤ t`, and for `t = r₇` it is a
congruent copy of the regular heptagonal pyramid. -/
theorem firstoccur_eight (hK : KatzTiling) {X : Finset (Eu 3)} (hcard : X.card = 8)
    (hunit : ∀ v ∈ X, ‖v‖ = 1) (hpc : PairCovering X) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π)
    (hb : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ ⟪v, u⟫) :
    rP 7 ≤ t ∧ (t = rP 7 → IsCopyOf (pyramid 7) X) := by
  have hlow : ∀ X : Finset (Eu 3), X.card = 8 → (∀ v ∈ X, ‖v‖ = 1) → PairCovering X →
      ∀ t, 0 ≤ t → t ≤ π → (∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ ⟪v, u⟫) → rP 7 ≤ t :=
    fun X hc hu hp t h0 hπ hb => firstoccur_lower hK (by norm_num) (Or.inl rfl)
      ⟨by norm_num, by norm_num⟩ hc hu hp h0 hπ hb
  refine ⟨hlow X hcard hunit hpc t ht0 htπ hb, fun ht => ?_⟩
  subst ht
  obtain ⟨x, hxX, hDt, hcases⟩ :=
    firstoccur_key_eq hK (by norm_num) (Or.inl rfl) hlow hcard hunit hpc hb
  have h79 : rP 7 < rP 9 := rP_lt_rP (by norm_num) (by norm_num)
  rcases hcases with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · omega
  · rwa [hxX] at h
  · linarith
  · linarith

/-- **Lemma `lem:firstoccur`, seven points.** On `S²`, a pair-covering set of `7` points has
diameter at least `r₉`, with equality only for the triangular stack `Σ`. -/
theorem firstoccur_seven (hK : KatzTiling) {X : Finset (Eu 3)} (hcard : X.card = 7)
    (hunit : ∀ v ∈ X, ‖v‖ = 1) (hpc : PairCovering X) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π)
    (hb : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ ⟪v, u⟫) :
    rP 9 ≤ t ∧ (t = rP 9 → IsCopyOf stack X) := by
  have hlow : ∀ X : Finset (Eu 3), X.card = 7 → (∀ v ∈ X, ‖v‖ = 1) → PairCovering X →
      ∀ t, 0 ≤ t → t ≤ π → (∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ ⟪v, u⟫) → rP 9 ≤ t :=
    fun X hc hu hp t h0 hπ hb => firstoccur_lower hK (by norm_num) (Or.inr rfl)
      ⟨by norm_num, fun _ => by norm_num⟩ hc hu hp h0 hπ hb
  refine ⟨hlow X hcard hunit hpc t ht0 htπ hb, fun ht => ?_⟩
  subst ht
  obtain ⟨x, hxX, hDt, hcases⟩ :=
    firstoccur_key_eq hK (by norm_num) (Or.inr rfl) hlow hcard hunit hpc hb
  rcases hcases with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
  · omega
  · omega
  · rwa [hxX] at h
  · omega

/-- **Lemma `lem:firstoccur`, ten points.** On `S²`, a pair-covering set of `10` points has
diameter at least `r₉`, with equality only for the regular nonagon pyramid. -/
theorem firstoccur_ten (hK : KatzTiling) {X : Finset (Eu 3)} (hcard : X.card = 10)
    (hunit : ∀ v ∈ X, ‖v‖ = 1) (hpc : PairCovering X) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π)
    (hb : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ ⟪v, u⟫) :
    rP 9 ≤ t ∧ (t = rP 9 → IsCopyOf (pyramid 9) X) := by
  have hlow : ∀ X : Finset (Eu 3), X.card = 10 → (∀ v ∈ X, ‖v‖ = 1) → PairCovering X →
      ∀ t, 0 ≤ t → t ≤ π → (∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ ⟪v, u⟫) → rP 9 ≤ t :=
    fun X hc hu hp t h0 hπ hb => firstoccur_lower hK (by norm_num) (Or.inr rfl)
      ⟨by norm_num, fun _ => by norm_num⟩ hc hu hp h0 hπ hb
  refine ⟨hlow X hcard hunit hpc t ht0 htπ hb, fun ht => ?_⟩
  subst ht
  obtain ⟨x, hxX, hDt, hcases⟩ :=
    firstoccur_key_eq hK (by norm_num) (Or.inr rfl) hlow hcard hunit hpc hb
  rcases hcases with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
  · omega
  · omega
  · omega
  · rwa [hxX] at h

end FirstS2

/-! ## Lemma `lem:firstoccur` on `S¹` -/

section FirstS1

theorem bandParam_s1 {t : ℝ} (ht1 : π / 2 ≤ t) (htπ : t < π) : BandParam 2 (-cos t) := by
  refine ⟨by linarith [cos_nonpos_of_pi_div_two_le_of_le ht1 (by linarith)], ?_⟩
  have := (cos_mem_Ioo (by linarith [pi_pos]) htπ).1
  push_cast; linarith

/-- **The key step of `lem:firstoccur` on `S¹`.** For `π/2 ≤ t < π` and a maximizer `x` of
`minIn` on `pcTup k 2 (cos t)`, the number `k` of labels is odd, the diameter of `x` is
`u_k = π(1 - 1/k) ≤ t`, and its points form a rotated regular `k`-gon. -/
theorem key_s1 {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht1 : π / 2 ≤ t) (htπ : t < π)
    {x : Fin k → Eu 2} (hx : x ∈ pcTup k 2 (cos t))
    (hmax : ∀ y ∈ pcTup k 2 (cos t), minIn y ≤ minIn x) :
    arccos (minIn x) ≤ t ∧ Odd k ∧ arccos (minIn x) = π * (1 - 1 / k) ∧
      ∃ g : OrthEu 2, ((univ.image x : Finset (Eu 2)) : Set (Eu 2)) =
        Set.range (fun i => g (poly k i)) := by
  obtain ⟨hD0, hDt, -, hb, w, hw, hw0⟩ := stationary_of_max_pcTup hk (by linarith [pi_pos])
    htπ.le (bandParam_s1 ht1 htπ) hx hmax
  obtain ⟨p, hodd, hp3, hD, g, -, hrange⟩ :=
    stressedSupport_circle x hx.1.1 hD0 (hDt.trans_lt htπ) hb hw hw0
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hcD : cos (arccos (minIn x)) = -cos (π / p) := by
    rw [hD, show π * (1 - 1 / (p : ℝ)) = π - π / p by ring, cos_pi_sub]
  have hrig : ∀ u : Eu 2, ‖u‖ = 1 → (∀ s ∈ stressedSupport x w, cos (arccos (minIn x)) ≤
      ⟪u, s⟫) → u ∈ stressedSupport x w := by
    intro u hu hc
    obtain ⟨i, hi⟩ := poly_rigid hodd (by omega) (g.symm u)
      (by rw [LinearIsometryEquiv.norm_map]; exact hu) fun i => by
        have hmem : g (poly p i) ∈ stressedSupport x w := by
          have : g (poly p i) ∈ (stressedSupport x w : Set (Eu 2)) := by
            rw [hrange]; exact ⟨i, rfl⟩
          exact this
        have := hc _ hmem
        rw [hcD] at this
        rw [← LinearIsometryEquiv.inner_map_map g, LinearIsometryEquiv.apply_symm_apply]
        exact this
    have : u = g (poly p i) := by rw [← hi, LinearIsometryEquiv.apply_symm_apply]
    have hmem : u ∈ (stressedSupport x w : Set (Eu 2)) := by rw [hrange, this]; exact ⟨i, rfl⟩
    exact hmem
  have heq := stressedSupport_eq_image_of_rigid hx.1.1 hb hrig
  rw [heq] at hrange
  -- the number of labels is `p`
  have hkp : k = p := by
    have h1 : (univ.image x).card = k := by
      rw [card_image_of_injective _ hx.2.injective, card_fin]
    have hinj : Function.Injective fun i => g (poly p i) :=
      g.injective.comp (poly_injective (by omega))
    have h2 : univ.image x = univ.image fun i => g (poly p i) := by
      apply coe_injective; rw [hrange, coe_image, coe_univ, Set.image_univ]
    rw [← h1, h2, card_image_of_injective _ hinj, card_fin]
  subst hkp
  exact ⟨hDt, hodd, hD, g, hrange⟩

/-- **Lemma `lem:firstoccur`, circle.** On `S¹`, a pair-covering set of `p ≥ 3` points has
diameter at least `u_p = π - π/p`, with equality only for the regular `p`-gon (and then `p` is
odd): if all its pair inner products are at least `cos t` (`0 ≤ t ≤ π`), then `π - π/p ≤ t`, and
for `t = π - π/p` the number `p` is odd and the set is the image of the regular `p`-gon under a
linear isometry. -/
theorem firstoccur_circle {p : ℕ} (hp3 : 3 ≤ p) {X : Finset (Eu 2)}
    (hcard : X.card = p) (hunit : ∀ v ∈ X, ‖v‖ = 1) (hpc : PairCovering X) {t : ℝ}
    (ht0 : 0 ≤ t) (htπ : t ≤ π) (hb : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ ⟪v, u⟫) :
    π - π / p ≤ t ∧ (t = π - π / p → Odd p ∧
      ∃ g : OrthEu 2, (X : Set (Eu 2)) = Set.range (fun i => g (poly p i))) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hpπ : π / p ≤ π / 3 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hpR
  have hpπ0 : 0 < π / p := by positivity
  have hu1 : π / 2 < π - π / p := by linarith [pi_pos]
  have hu2 : π - π / p < π := by linarith
  have hup : π * (1 - 1 / (p : ℝ)) = π - π / p := by ring
  have hlow : ∀ X : Finset (Eu 2), X.card = p → (∀ v ∈ X, ‖v‖ = 1) → PairCovering X →
      ∀ t, 0 ≤ t → t ≤ π → (∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ ⟪v, u⟫) →
        π - π / p ≤ t := by
    intro X hcard hunit hpc t ht0 htπ hb
    by_contra hlt; push Not at hlt
    set t' := max t (π / 2) with ht'
    have ht'q : t' < π - π / p := max_lt hlt hu1
    have ht'1 : π / 2 ≤ t' := le_max_right _ _
    have hα := bandParam_s1 ht'1 (by linarith)
    obtain ⟨x₀, -, hx₀⟩ := exists_mem_pcTup hcard hunit hpc hα (cos_le_one t')
      (bound_mono ht0 (le_max_left _ _) (max_le htπ (by linarith [pi_pos])) hb)
    obtain ⟨x, hx, hmax⟩ := exists_max_pcTup hα (cos_le_one t') ⟨x₀, hx₀⟩
    obtain ⟨hDt, -, hD, -⟩ := key_s1 (by omega) ht'1 (by linarith) hx hmax
    rw [hD, hup] at hDt; linarith
  refine ⟨hlow X hcard hunit hpc t ht0 htπ hb, fun ht => ?_⟩
  subst ht
  have hα := bandParam_s1 hu1.le hu2
  obtain ⟨x, hxX, hx⟩ := exists_mem_pcTup hcard hunit hpc hα (cos_le_one _) hb
  obtain ⟨-, hodd, -, g, hg⟩ := key_s1 (by omega) hu1.le hu2 hx fun y hy => by
    obtain ⟨hyc, hyu, hypc, hyb⟩ := image_of_mem_pcTup hα (cos_le_one _) hy
    have hge : -1 ≤ minIn y := (neg_one_le_cos _).trans hy.1.2
    have hcos : cos (arccos (minIn y)) = minIn y := cos_arccos hge (minIn_le_one y)
    have hl := hlow _ hyc hyu hypc (arccos (minIn y)) (arccos_nonneg _) (arccos_le_pi _)
      (by rw [hcos]; exact hyb)
    calc minIn y = cos (arccos (minIn y)) := hcos.symm
      _ ≤ cos (π - π / p) :=
        cos_le_cos_of_nonneg_of_le_pi (by linarith) (arccos_le_pi _) hl
      _ ≤ minIn x := hx.1.2
  exact ⟨hodd, g, by rw [← hxX]; exact hg⟩

end FirstS1

end SphericalRips.Law
