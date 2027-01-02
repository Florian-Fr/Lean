import SphericalRips.RipsS2TypesAttach
import SphericalRips.RipsMWGapPlateau
import SphericalRips.RipsKatzProofFlower

/-!
# Theorem `thm:s2types`: the strict Rips complexes of `S²` up to just above `r₉`

Manuscript, Theorem `thm:s2types`:
`VR(S²; r) ≃ S² ∗ Q₃` for `r₃ < r ≤ r₅`, `S² ∗ Y^{(5)}` for `r₅ < r ≤ r₇`, `S² ∗ Y^{(7)}` for
`r₇ < r ≤ r₉`, and `S² ∗ Y^{(9)}` for `r₉ < r < r₉ + η₉`, and the inclusions between scales in
each of these intervals are homotopy equivalences.

What is proved here.

* The inclusions (`s2_inclusions`): from the gap criterion (MW1) (`mwCriterion`, a theorem)
  and the stationary spectrum of `S²` (Theorem `thm:s2spectrum`, `exists_eta_nine`).
* The first line: Theorem `thm:firstplateau` (`first_plateau_homotopyEquiv_uncond`).
* `η₉` (`exists_eta_nine`).
* The other three lines, from the homotopy types just to the right of the three critical levels
  (`thm_s2types`). By the gap criterion a homotopy type valid on `(t, t + ε)` extends over every
  stationary-free interval to the right of `t` (`extend_rightModel`).

The homotopy types just to the right of `r₅`, `r₇`, `r₉` are the input, in one of two forms.

* `S2RightModel t Y` says `VR(S²; r) ≃ S² ∗ Y` for `r ∈ (t, t + ε)`, for some `ε > 0`. At `r₅`
  this is Theorem `thm:second` with `Y = Y^{(5)}` (`s2RightModel_rP_five`, module
  `RipsS2TypesLevels`, given CW type of `Y^{(5)}`). In the manuscript, at `r₇` and `r₉` it is
  Corollary `cor:rightplateau` applied to `B_N(r₇) ≃ Y^{(7)}` and `B_N(r₉) ≃ Y^{(9)}`
  (Propositions `prop:third`, `prop:fourth`). The package does not prove the right models at
  `r₇` and `r₉`; they are hypotheses.
* `RightPlateauS2` is Corollary `cor:rightplateau` on `S²` at every level. It is stated on the
  non-merging balanced law spaces `BLaw` with the condition satisfied by every set. With it,
  `thm_s2types_of_laws` derives the theorem from law-space facts alone, namely
  `B_m(t) ≃ Y` and `B_N(t) ↪ B_{N+1}(t)` a homotopy equivalence for `N ≥ m`, at `t = r₅, r₇, r₉`.
  The package does not prove `RightPlateauS2`. It proves the corollary one level at a time
  (`s2RightModel_of_rightPlateauHyp`, `thm_s2types_of_levels`, module `RipsS2TypesLevels`).

The `_uncond` versions use Katz's tiling lemma `katzTiling`.
-/

noncomputable section

open Real TopComb TopComb.Rips TopComb.Rips.Plateau AbstractSimplicialComplex TopComb.CriticalSphere
open scoped ContinuousMap

namespace SphericalRips.Law

/-! ## Interfaces -/

/-- The strict Rips complexes of `S²` just to the right of the level `t` have the homotopy type of
`S² ∗ Y`: for some `ε > 0`, `VR(S²; r) ≃ S² ∗ Y` for every `r ∈ (t, t + ε)` (the conclusion of
Corollary `cor:rightplateau` at the level `t`, and of Theorem `thm:second` at `t = r₅`). -/
def S2RightModel (t : ℝ) (Y : Type) [TopologicalSpace Y] : Prop :=
  ∃ ε > 0, ∀ r (h0 : 0 < r), t < r → r < t + ε →
    Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
      QuotientJoin (TopComb.Examples.Sphere 2) Y)

/-- **Corollary `cor:rightplateau` on `S²`**, the general statement at every level `t`: let
`ζ₂ < t < t + δ < 2π/3` with no stationary diameter in `(t, t + δ)`, let `m ≥ 4` be such that the
padding inclusions `B_N(t) ↪ B_{N+1}(t)` are homotopy equivalences for all `N ≥ m`, and let
`B_m(t)` be homotopy equivalent to a space `Y` of CW homotopy type. Then `VR(S²; r) ≃ S² ∗ Y`
just to the right of `t`. The package does not prove this statement: it needs Proposition
`prop:right` at an arbitrary level. What is proved is the form at one level, under
`RightPlateauHyp 2 t ε m` (`s2RightModel_of_rightPlateauHyp`, module `RipsS2TypesLevels`). -/
def RightPlateauS2 : Prop :=
  ∀ (t δ : ℝ) (Y : Type) [TopologicalSpace Y], zeta 2 < t → 0 < δ → t + δ < 2 * π / 3 →
    (∀ D, t < D → D < t + δ → ¬ StationaryDiam 2 D) → TauCeti.CWType Y →
    ∀ (hα : BandParam 3 (-cos t)) (m : ℕ), 4 ≤ m →
      (∀ N, m ≤ N → ∃ e : ContinuousMap.HomotopyEquiv (BLaw 3 N (-cos t) fun _ => True)
        (BLaw 3 (N + 1) (-cos t) fun _ => True), e.toFun = BLaw.pad hα) →
      Nonempty (ContinuousMap.HomotopyEquiv (BLaw 3 m (-cos t) fun _ => True) Y) →
      S2RightModel t Y

/-- The inclusion `VR(S²; r) ↪ VR(S²; s)` is a homotopy equivalence. -/
def S2InclHE (r s : ℝ) : Prop :=
  ∃ (h0 : 0 < r) (hrs : r ≤ s),
    ∃ e : ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere 2) r h0).Realization
        (vietorisRipsComplex (GeoSphere 2) s (h0.trans_le hrs)).Realization,
      ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ h0 (h0.trans_le hrs) hrs)

/-! ## Stationary-free intervals -/

/-- Over a stationary-free interval the inclusions are homotopy equivalences (gap criterion). -/
theorem s2InclHE_of_free {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ π)
    (hfree : ∀ D, r ≤ D → D < s → ¬ StationaryDiam 2 D) : S2InclHE r s := by
  obtain ⟨e, he⟩ := mwCriterion 2 r s hr hrs hs hfree
  exact ⟨hr, hrs, e, he⟩

/-- **Extension of a right model** over a stationary-free interval `(t, u)`. -/
theorem extend_rightModel {t u : ℝ} (ht : 0 < t) (hu : u ≤ π)
    (hfree : ∀ D, t < D → D < u → ¬ StationaryDiam 2 D) {Y : Type} [TopologicalSpace Y]
    (hY : S2RightModel t Y) {r : ℝ} (h0 : 0 < r) (htr : t < r) (hru : r ≤ u) :
    Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
      QuotientJoin (TopComb.Examples.Sphere 2) Y) := by
  obtain ⟨ε, hε, hmod⟩ := hY
  set r' := t + min (ε / 2) ((r - t) / 2) with hr'
  have hm1 : min (ε / 2) ((r - t) / 2) ≤ ε / 2 := min_le_left _ _
  have hm2 : min (ε / 2) ((r - t) / 2) ≤ (r - t) / 2 := min_le_right _ _
  have hm0 : 0 < min (ε / 2) ((r - t) / 2) := lt_min (by linarith) (by linarith)
  have h0' : 0 < r' := by linarith
  obtain ⟨e₁⟩ := hmod r' h0' (by linarith) (by linarith)
  obtain ⟨_, _, e₂, _⟩ := s2InclHE_of_free h0' (by linarith : r' ≤ r) (hru.trans hu)
    fun D hD1 hD2 => hfree D (by linarith) (by linarith)
  exact ⟨e₂.symm.trans e₁⟩

theorem spectrum_free (hK : KatzTiling) {D : ℝ}
    (h : (rP 5 < D ∧ D < rP 7) ∨ (rP 7 < D ∧ D < rP 9)) :
    ¬ StationaryDiam 2 D := by
  have h57 : rP 5 < rP 7 := rP_lt_rP (by norm_num) (by norm_num)
  have h79 : rP 7 < rP 9 := rP_lt_rP (by norm_num) (by norm_num)
  intro hst
  have hD5 : rP 5 < D := by rcases h with h | h <;> linarith [h.1, h.2]
  have hD9 : D ≤ rP 9 := by rcases h with h | h <;> linarith [h.1, h.2]
  rcases (s2_spectrum_r5_r9_of_katzTiling hK).2.1 D hD5 hD9 hst with rfl | rfl <;>
    rcases h with h | h <;> linarith [h.1, h.2]

/-! ## The inclusions -/

/-- **Theorem `thm:s2types`, inclusions.** There is `η₉ > 0` with `r₉ + η₉ < 2π/3` and no
stationary diameter in `(r₉, r₉ + η₉)`, and the inclusions `VR(S²; r) ↪ VR(S²; s)` are homotopy
equivalences for `r ≤ s` in each of the intervals `(r₃, r₅]`, `(r₅, r₇]`, `(r₇, r₉]` and
`(r₉, r₉ + η₉)`. -/
theorem s2_inclusions (hK : KatzTiling) :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r s, rP 3 < r → r ≤ s → s ≤ rP 5 → S2InclHE r s) ∧
      (∀ r s, rP 5 < r → r ≤ s → s ≤ rP 7 → S2InclHE r s) ∧
      (∀ r s, rP 7 < r → r ≤ s → s ≤ rP 9 → S2InclHE r s) ∧
      (∀ r s, rP 9 < r → r ≤ s → s < rP 9 + η₉ → S2InclHE r s) := by
  obtain ⟨η, hη, hηb, hno⟩ := exists_eta_nine hK
  have h3 := rP_pos (p := 3) (by norm_num)
  have h9 := rP_lt_two_pi_div_three (p := 9) (by norm_num)
  have h57 : rP 5 < rP 7 := rP_lt_rP (by norm_num) (by norm_num)
  have h79 : rP 7 < rP 9 := rP_lt_rP (by norm_num) (by norm_num)
  have h35 : rP 3 < rP 5 := rP_lt_rP (by norm_num) (by norm_num)
  refine ⟨η, hη, hηb, hno, fun r s hr hrs hs => ?_, fun r s hr hrs hs => ?_,
    fun r s hr hrs hs => ?_, fun r s hr hrs hs => ?_⟩
  · rw [rP_three] at hr
    rw [rP_five] at hs
    obtain ⟨h0, e, he⟩ := first_plateau_inclusion_uncond (n := 2) le_rfl hr hrs hs
    exact ⟨h0, hrs, e, he⟩
  · exact s2InclHE_of_free (by linarith) hrs (by linarith [pi_pos]) fun D hD1 hD2 =>
      spectrum_free hK (Or.inl ⟨by linarith, by linarith⟩)
  · exact s2InclHE_of_free (by linarith) hrs (by linarith [pi_pos]) fun D hD1 hD2 =>
      spectrum_free hK (Or.inr ⟨by linarith, by linarith⟩)
  · exact s2InclHE_of_free (by linarith) hrs (by linarith [pi_pos]) fun D hD1 hD2 =>
      hno D (by linarith) (by linarith)

/-! ## The homotopy types -/

/-- **Theorem `thm:s2types`**, given the homotopy types just to the right of the critical levels
`r₅`, `r₇`, `r₉` (`S2RightModel`): there is `η₉ > 0` with `r₉ + η₉ < 2π/3` and no stationary
diameter in `(r₉, r₉ + η₉)` such that
`VR(S²; r) ≃ S² ∗ Q₃` for `r₃ < r ≤ r₅`, `≃ S² ∗ Y₅` for `r₅ < r ≤ r₇`, `≃ S² ∗ Y₇` for
`r₇ < r ≤ r₉` and `≃ S² ∗ Y₉` for `r₉ < r < r₉ + η₉`, and the inclusions between scales in each
of these intervals are homotopy equivalences. -/
theorem thm_s2types (hK : KatzTiling) {Y₅ Y₇ Y₉ : Type} [TopologicalSpace Y₅]
    [TopologicalSpace Y₇] [TopologicalSpace Y₉] (h₅ : S2RightModel (rP 5) Y₅)
    (h₇ : S2RightModel (rP 7) Y₇) (h₉ : S2RightModel (rP 9) Y₉) :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) (RegularFrame.SimplexRotationQuotient 2))) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) Y₅)) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) Y₇)) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) Y₉)) ∧
      (∀ r s, rP 3 < r → r ≤ s → s ≤ rP 5 → S2InclHE r s) ∧
      (∀ r s, rP 5 < r → r ≤ s → s ≤ rP 7 → S2InclHE r s) ∧
      (∀ r s, rP 7 < r → r ≤ s → s ≤ rP 9 → S2InclHE r s) ∧
      (∀ r s, rP 9 < r → r ≤ s → s < rP 9 + η₉ → S2InclHE r s) := by
  obtain ⟨η, hη, hηb, hno, i1, i2, i3, i4⟩ := s2_inclusions hK
  have h9 := rP_lt_two_pi_div_three (p := 9) (by norm_num)
  have h57 : rP 5 < rP 7 := rP_lt_rP (by norm_num) (by norm_num)
  have h79 : rP 7 < rP 9 := rP_lt_rP (by norm_num) (by norm_num)
  refine ⟨η, hη, hηb, hno, fun r h0 hr hrs => ?_, fun r h0 hr hrs => ?_,
    fun r h0 hr hrs => ?_, fun r h0 hr hrs => ?_, i1, i2, i3, i4⟩
  · rw [rP_three] at hr
    rw [rP_five] at hrs
    exact first_plateau_homotopyEquiv_uncond (n := 2) le_rfl hr hrs h0
  · exact extend_rightModel (rP_pos (by norm_num)) (by linarith [pi_pos])
      (fun D hD1 hD2 => spectrum_free hK (Or.inl ⟨hD1, hD2⟩)) h₅ h0 hr hrs
  · exact extend_rightModel (rP_pos (by norm_num)) (by linarith [pi_pos])
      (fun D hD1 hD2 => spectrum_free hK (Or.inr ⟨hD1, hD2⟩)) h₇ h0 hr hrs
  · exact extend_rightModel (rP_pos (by norm_num)) (by linarith [pi_pos]) hno h₉ h0 hr hrs.le

/-- The law-space input of Theorem `thm:s2types` at a critical level `t`: for some `m ≥ 4` the
padding inclusions `B_N(t) ↪ B_{N+1}(t)` are homotopy equivalences for `N ≥ m`, and
`B_m(t) ≃ Y` (Theorem `thm:second` at `r₅`, Propositions `prop:third`, `prop:fourth` at `r₇`,
`r₉`). -/
def S2LawModel (t : ℝ) (hα : BandParam 3 (-cos t)) (Y : Type) [TopologicalSpace Y] : Prop :=
  ∃ m, 4 ≤ m ∧
    (∀ N, m ≤ N → ∃ e : ContinuousMap.HomotopyEquiv (BLaw 3 N (-cos t) fun _ => True)
      (BLaw 3 (N + 1) (-cos t) fun _ => True), e.toFun = BLaw.pad hα) ∧
    Nonempty (ContinuousMap.HomotopyEquiv (BLaw 3 m (-cos t) fun _ => True) Y)

theorem bandParam_rP {p : ℕ} (hp : 2 < p) : BandParam 3 (-cos (rP p)) := by
  rw [cos_rP hp, neg_neg]
  refine ⟨(aP_pos hp).le, ?_⟩
  have := aP_lt_half hp; push_cast; linarith

/-- **Theorem `thm:s2types` from law spaces**: given Corollary `cor:rightplateau` on `S²`
(`RightPlateauS2`) and the law-space models at `r₅`, `r₇`, `r₉` with spaces of CW homotopy
type, the conclusions of `thm_s2types` hold. -/
theorem thm_s2types_of_laws (hK : KatzTiling) (hR : RightPlateauS2) {Y₅ Y₇ Y₉ : Type}
    [TopologicalSpace Y₅] [TopologicalSpace Y₇] [TopologicalSpace Y₉]
    [TauCeti.CWType Y₅] [TauCeti.CWType Y₇] [TauCeti.CWType Y₉]
    (h₅ : S2LawModel (rP 5) (bandParam_rP (by norm_num)) Y₅)
    (h₇ : S2LawModel (rP 7) (bandParam_rP (by norm_num)) Y₇)
    (h₉ : S2LawModel (rP 9) (bandParam_rP (by norm_num)) Y₉) :
    S2RightModel (rP 5) Y₅ ∧ S2RightModel (rP 7) Y₇ ∧ S2RightModel (rP 9) Y₉ := by
  obtain ⟨η, hη, hηb, hno⟩ := exists_eta_nine hK
  have h9 := rP_lt_two_pi_div_three (p := 9) (by norm_num)
  have h57 : rP 5 < rP 7 := rP_lt_rP (by norm_num) (by norm_num)
  have h79 : rP 7 < rP 9 := rP_lt_rP (by norm_num) (by norm_num)
  have h35 : rP 3 < rP 5 := rP_lt_rP (by norm_num) (by norm_num)
  rw [rP_three] at h35
  obtain ⟨m₅, hm₅, hp₅, he₅⟩ := h₅
  obtain ⟨m₇, hm₇, hp₇, he₇⟩ := h₇
  obtain ⟨m₉, hm₉, hp₉, he₉⟩ := h₉
  refine ⟨hR (rP 5) (rP 7 - rP 5) Y₅ h35 (by linarith) (by linarith)
      (fun D hD1 hD2 => spectrum_free hK (Or.inl ⟨hD1, by linarith⟩)) inferInstance _ m₅ hm₅
      hp₅ he₅,
    hR (rP 7) (rP 9 - rP 7) Y₇ (by linarith) (by linarith) (by linarith)
      (fun D hD1 hD2 => spectrum_free hK (Or.inr ⟨hD1, by linarith⟩)) inferInstance _ m₇ hm₇
      hp₇ he₇,
    hR (rP 9) η Y₉ (by linarith) hη hηb hno inferInstance _ m₉ hm₉ hp₉ he₉⟩

/-! ## Without Katz's tiling lemma as a hypothesis -/

theorem firstoccur_eight_uncond {X : Finset (Eu 3)} (hcard : X.card = 8)
    (hunit : ∀ v ∈ X, ‖v‖ = 1) (hpc : PairCovering X) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π)
    (hb : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ inner ℝ v u) :
    rP 7 ≤ t ∧ (t = rP 7 → IsCopyOf (pyramid 7) X) :=
  firstoccur_eight katzTiling hcard hunit hpc ht0 htπ hb

theorem firstoccur_seven_uncond {X : Finset (Eu 3)} (hcard : X.card = 7)
    (hunit : ∀ v ∈ X, ‖v‖ = 1) (hpc : PairCovering X) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π)
    (hb : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ inner ℝ v u) :
    rP 9 ≤ t ∧ (t = rP 9 → IsCopyOf stack X) :=
  firstoccur_seven katzTiling hcard hunit hpc ht0 htπ hb

theorem firstoccur_ten_uncond {X : Finset (Eu 3)} (hcard : X.card = 10)
    (hunit : ∀ v ∈ X, ‖v‖ = 1) (hpc : PairCovering X) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π)
    (hb : ∀ v ∈ X, ∀ u ∈ X, v ≠ u → cos t ≤ inner ℝ v u) :
    rP 9 ≤ t ∧ (t = rP 9 → IsCopyOf (pyramid 9) X) :=
  firstoccur_ten katzTiling hcard hunit hpc ht0 htπ hb

/-- **`η₉`** without hypotheses. -/
theorem exists_eta_nine_uncond :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      ∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D :=
  exists_eta_nine katzTiling

theorem rigidLevel_rP_nine_uncond : RigidLevel 2 (rP 9) := rigidLevel_rP_nine katzTiling

theorem s2_inclusions_uncond :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r s, rP 3 < r → r ≤ s → s ≤ rP 5 → S2InclHE r s) ∧
      (∀ r s, rP 5 < r → r ≤ s → s ≤ rP 7 → S2InclHE r s) ∧
      (∀ r s, rP 7 < r → r ≤ s → s ≤ rP 9 → S2InclHE r s) ∧
      (∀ r s, rP 9 < r → r ≤ s → s < rP 9 + η₉ → S2InclHE r s) :=
  s2_inclusions katzTiling

/-- **Theorem `thm:s2types`** (right models as input, no other hypothesis). -/
theorem thm_s2types_uncond {Y₅ Y₇ Y₉ : Type} [TopologicalSpace Y₅]
    [TopologicalSpace Y₇] [TopologicalSpace Y₉] (h₅ : S2RightModel (rP 5) Y₅)
    (h₇ : S2RightModel (rP 7) Y₇) (h₉ : S2RightModel (rP 9) Y₉) :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) (RegularFrame.SimplexRotationQuotient 2))) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) Y₅)) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) Y₇)) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) Y₉)) ∧
      (∀ r s, rP 3 < r → r ≤ s → s ≤ rP 5 → S2InclHE r s) ∧
      (∀ r s, rP 5 < r → r ≤ s → s ≤ rP 7 → S2InclHE r s) ∧
      (∀ r s, rP 7 < r → r ≤ s → s ≤ rP 9 → S2InclHE r s) ∧
      (∀ r s, rP 9 < r → r ≤ s → s < rP 9 + η₉ → S2InclHE r s) :=
  thm_s2types katzTiling h₅ h₇ h₉

/-- **Theorem `thm:s2types` from law spaces** (no Katz hypothesis). -/
theorem thm_s2types_of_laws_uncond (hR : RightPlateauS2) {Y₅ Y₇ Y₉ : Type}
    [TopologicalSpace Y₅] [TopologicalSpace Y₇] [TopologicalSpace Y₉]
    [TauCeti.CWType Y₅] [TauCeti.CWType Y₇] [TauCeti.CWType Y₉]
    (h₅ : S2LawModel (rP 5) (bandParam_rP (by norm_num)) Y₅)
    (h₇ : S2LawModel (rP 7) (bandParam_rP (by norm_num)) Y₇)
    (h₉ : S2LawModel (rP 9) (bandParam_rP (by norm_num)) Y₉) :
    S2RightModel (rP 5) Y₅ ∧ S2RightModel (rP 7) Y₇ ∧ S2RightModel (rP 9) Y₉ :=
  thm_s2types_of_laws katzTiling hR h₅ h₇ h₉

/-- **Proposition `prop:third`, first assertion** (no Katz hypothesis). -/
theorem prop_third_inclusion_uncond {t b : ℝ} (ht : rP 5 < t) (ht7 : t < rP 7)
    (htb : t ≤ b) (hb : b < rP 9) (N : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 3 N (-cos t) (fun _ => True))
        (BLaw 3 N (-cos b) condSeven),
      e.toFun = (BLaw.mono (neg_cos_le_of_le (by linarith [rP_pos (p := 5) (by norm_num)]) htb
        (by linarith [rP_lt_pi (p := 9) (by norm_num)]))).comp
          (bLawCondSevenHomeo katzTiling N (by linarith [rP_pos (p := 5) (by norm_num)]) ht7 :
            C(BLaw 3 N (-cos t) (fun _ => True), BLaw 3 N (-cos t) condSeven)) :=
  prop_third_inclusion katzTiling ht ht7 htb hb N

/-- **Proposition `prop:fourth`, first assertion** (no Katz hypothesis). -/
theorem prop_fourth_inclusion_uncond {η : ℝ} (hηb : rP 9 + η < 2 * π / 3)
    (hno : ∀ D, rP 9 < D → D < rP 9 + η → ¬ StationaryDiam 2 D) {t b : ℝ} (ht : rP 7 < t)
    (ht9 : t < rP 9) (htb : t ≤ b) (hb : b < rP 9 + η) (N : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 3 N (-cos t) (fun _ => True))
        (BLaw 3 N (-cos b) condNine),
      e.toFun = (BLaw.mono (neg_cos_le_of_le (by linarith [rP_pos (p := 7) (by norm_num)]) htb
        (by linarith [pi_pos]))).comp
          (bLawCondNineHomeo katzTiling N (by linarith [rP_pos (p := 7) (by norm_num)]) ht9 :
            C(BLaw 3 N (-cos t) (fun _ => True), BLaw 3 N (-cos t) condNine)) :=
  prop_fourth_inclusion katzTiling hηb hno ht ht9 htb hb N

/-- At `r₇` (no Katz hypothesis): a set fails `condSeven` exactly when it contains a copy of
the heptagonal pyramid. -/
theorem not_condSeven_iff_uncond {P : Finset (Eu 3)} (hunit : ∀ v ∈ P, ‖v‖ = 1)
    (hb : ∀ v ∈ P, ∀ u ∈ P, v ≠ u → cos (rP 7) ≤ inner ℝ v u) :
    ¬ condSeven P ↔ ∃ T ⊆ P, IsCopyOf (pyramid 7) T :=
  not_condSeven_iff katzTiling hunit hb

/-- At `r₉` (no Katz hypothesis): a set fails `condNine` exactly when it contains a copy of `Σ`
or of the nonagon pyramid. -/
theorem not_condNine_iff_uncond {P : Finset (Eu 3)} (hunit : ∀ v ∈ P, ‖v‖ = 1)
    (hb : ∀ v ∈ P, ∀ u ∈ P, v ≠ u → cos (rP 9) ≤ inner ℝ v u) :
    ¬ condNine P ↔ (∃ T ⊆ P, IsCopyOf stack T) ∨ (∃ T ⊆ P, IsCopyOf (pyramid 9) T) :=
  not_condNine_iff katzTiling hunit hb

/-- A copy of the nonagon pyramid has the condition of `B'` (no Katz hypothesis). -/
theorem noPairCov_seven_nonagon_uncond {S : Finset (Eu 3)} (hS : IsCopyOf (pyramid 9) S) :
    NoPairCov 7 S :=
  noPairCov_seven_nonagon katzTiling hS

/-- Proper subsets of a copy of the nonagon pyramid have `condNine` (no Katz hypothesis). -/
theorem condNine_of_ssubset_nonagon_uncond {S T : Finset (Eu 3)} (hS : IsCopyOf (pyramid 9) S)
    (hT : T ⊂ S) : condNine T :=
  condNine_of_ssubset_nonagon katzTiling hS hT

end SphericalRips.Law
