import SphericalRips.RipsS2TypesIsol
import SphericalRips.RipsPentNoPent

/-!
# The geometric content of Propositions `prop:third` and `prop:fourth`

Manuscript, §§"The heptagonal attachment" and "The nonagon scale". Let `B^{(7)}_N(t)` be the laws
on `S²` whose support contains no pair-covering set of `8` points (condition `condSeven`),
`B^{(9)}_N(t)` the laws whose support contains no pair-covering set of `7` or of `10` points
(`condNine`), and `B'_N(t)` the laws whose support contains no pair-covering set of `7` points.

This module proves every step of the two propositions that concerns configurations:

* Below the critical level the conditions are automatic, by Lemma `lem:firstoccur`:
  `B_N(t) = B^{(7)}_N(t)` for `t < r₇` and `B_N(t) = B^{(9)}_N(t)` for `t < r₉`
  (`condSeven_of_lt`, `condNine_of_lt`, and the homeomorphisms `bLawCondSevenHomeo`,
  `bLawCondNineHomeo`).
* The descent: the conditions are admissible (`cAdm_condSeven`, `cAdm_condNine`), and no
  stationary configuration with the condition and full positive span has diameter in
  `(r₅, r₉)`, respectively `(r₇, r₉ + η₉)` (`not_stationaryC_condSeven`,
  `not_stationaryC_condNine`), because the only stressed supports there are the pair-covering
  heptagonal pyramid, respectively `Σ` and the nonagon pyramid (Theorem `thm:s2spectrum`,
  Lemma `lem:paircovering`, and `exists_eta_nine`). With Proposition `prop:descent` this gives
  `prop_third_inclusion` and `prop_fourth_inclusion`: the inclusions `B_N(t) ↪ B^{(7)}_N(b)`
  (`r₅ < t < r₇`, `t ≤ b < r₉`) and `B_N(t) ↪ B^{(9)}_N(b)` (`r₇ < t < r₉`,
  `t ≤ b < r₉ + η₉`) are homotopy equivalences for every `N`.
* The hypotheses of Lemma `lem:attach` at `r₇` and `r₉`: a set of diameter at most `r₇` fails
  `condSeven` exactly when it contains a copy of the heptagonal pyramid (`not_condSeven_iff`), a
  set of diameter at most `r₉` fails `condNine` exactly when it contains a copy of `Σ` or of the
  nonagon pyramid (`not_condNine_iff`), every proper subset of these sets has the condition
  (`condSeven_of_ssubset`, `condNine_of_ssubset_stack`, `condNine_of_ssubset_nonagon`), and the
  nonagon pyramid itself has the condition of `B'` (`noPairCov_seven_nonagon`), the input of the
  last assertion of Lemma `lem:attach`.

The rigidity, the symmetries of determinant `-1` and the orientation-preserving symmetry groups
`C₇`, `C₃`, `C₉` of these sets, also needed by Lemma `lem:attach`, are in the modules
`RipsSymPyramid` and `RipsSymStack`.
-/

noncomputable section

open Finset Real Topology Filter
open scoped RealInnerProductSpace

namespace SphericalRips.Law

/-- The condition of `B^{(7)}`: no pair-covering set of `8` points. -/
abbrev condSeven : Finset (Eu 3) → Prop := NoPairCov 8

/-- The condition of `B^{(9)}`: no pair-covering set of `7` points and none of `10` points. -/
abbrev condNine : Finset (Eu 3) → Prop := fun P => NoPairCov 7 P ∧ NoPairCov 10 P

/-! ## Copies of pair-covering sets -/

section Copies

variable {m : ℕ} {κ : Type*} [Fintype κ]

theorem IsCopyOf.eq_image {z : κ → Eu m} {S : Finset (Eu m)} (h : IsCopyOf z S) :
    ∃ L : Eu m ≃ₗᵢ[ℝ] Eu m, S = (univ.image z).image L := by
  obtain ⟨e, L, hL⟩ := h
  refine ⟨L, ?_⟩
  ext v
  simp only [mem_image, mem_univ, true_and, exists_exists_eq_and]
  constructor
  · intro hv; exact ⟨e.symm ⟨v, hv⟩, by rw [hL]; simp⟩
  · rintro ⟨i, rfl⟩; rw [hL]; exact (e i).2

omit [Fintype κ] in
/-- The points of a copy of a configuration with pair bound `-a` have pair bound `-a`. -/
theorem IsCopyOf.pairBound {z : κ → Eu m} {S : Finset (Eu m)} (h : IsCopyOf z S) {a : ℝ}
    (hz : PairBound z a) : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → -a ≤ ⟪v, u⟫ := by
  obtain ⟨e, L, hL⟩ := h
  intro v hv u hu hvu
  have hv' : v = L (z (e.symm ⟨v, hv⟩)) := by rw [hL]; simp
  have hu' : u = L (z (e.symm ⟨u, hu⟩)) := by rw [hL]; simp
  rw [hv', hu', LinearIsometryEquiv.inner_map_map]
  exact hz _ _ fun hij => hvu (by rw [hv', hu', hij])

omit [Fintype κ] in
theorem IsCopyOf.unit {z : κ → Eu m} {S : Finset (Eu m)} (h : IsCopyOf z S) (hz : IsUnit z) :
    ∀ v ∈ S, ‖v‖ = 1 := by
  obtain ⟨e, L, hL⟩ := h
  intro v hv
  have hv' : v = L (z (e.symm ⟨v, hv⟩)) := by rw [hL]; simp
  rw [hv', LinearIsometryEquiv.norm_map]; exact hz _

/-- A copy of a pair-covering configuration in the band is pair-covering. -/
theorem IsCopyOf.pairCovering {z : κ → Eu m} {S : Finset (Eu m)} (h : IsCopyOf z S) {a : ℝ}
    (ha : BandParam m a) (hz : IsUnit z) (hzb : PairBound z a)
    (hpc : PairCovering (univ.image z)) : PairCovering S := by
  obtain ⟨L, rfl⟩ := h.eq_image
  refine (pairCovering_map L ha (fun v hv => ?_) fun v hv u hu hvu => ?_).mpr hpc
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hv; exact hz i
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    obtain ⟨j, -, rfl⟩ := mem_image.mp hu
    exact hzb i j fun e => hvu (by rw [e])

end Copies

theorem copy_pyramid_pairCovering {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {S : Finset (Eu 3)}
    (h : IsCopyOf (pyramid p) S) : PairCovering S :=
  h.pairCovering (bandParam_aP hp3) (pyramid_unit (by omega)) (pyramid_pairBound hp (by omega))
    (pairCovering_pyramid hp hp3)

theorem copy_stack_pairCovering {S : Finset (Eu 3)} (h : IsCopyOf stack S) : PairCovering S :=
  h.pairCovering (bandParam_aP (p := 9) (by norm_num)) stack_unit stack_pairBound
    pairCovering_stack

/-! ## Below the critical levels -/

section Below

variable {P : Finset (Eu 3)} {t : ℝ}

/-- **`B_N(t) = B^{(7)}_N(t)` for `t < r₇`** (Lemma `lem:firstoccur`): a set of unit vectors of
diameter at most `t < r₇` contains no pair-covering set of `8` points. -/
theorem condSeven_of_lt (hK : KatzTiling) (hunit : ∀ v ∈ P, ‖v‖ = 1) (ht0 : 0 ≤ t)
    (ht : t < rP 7) (hb : ∀ v ∈ P, ∀ u ∈ P, v ≠ u → cos t ≤ ⟪v, u⟫) : condSeven P := by
  intro T hTP hT hpc
  have := (firstoccur_eight hK hT (fun v hv => hunit v (hTP hv)) hpc ht0
    (by linarith [rP_lt_pi (p := 7) (by norm_num)])
    fun v hv u hu h => hb v (hTP hv) u (hTP hu) h).1
  linarith

/-- **`B_N(t) = B^{(9)}_N(t)` for `t < r₉`** (Lemma `lem:firstoccur`). -/
theorem condNine_of_lt (hK : KatzTiling) (hunit : ∀ v ∈ P, ‖v‖ = 1) (ht0 : 0 ≤ t)
    (ht : t < rP 9) (hb : ∀ v ∈ P, ∀ u ∈ P, v ≠ u → cos t ≤ ⟪v, u⟫) : condNine P := by
  have htπ : t ≤ π := by linarith [rP_lt_pi (p := 9) (by norm_num)]
  refine ⟨fun T hTP hT hpc => ?_, fun T hTP hT hpc => ?_⟩
  · have := (firstoccur_seven hK hT (fun v hv => hunit v (hTP hv)) hpc ht0 htπ
      fun v hv u hu h => hb v (hTP hv) u (hTP hu) h).1
    linarith
  · have := (firstoccur_ten hK hT (fun v hv => hunit v (hTP hv)) hpc ht0 htπ
      fun v hv u hu h => hb v (hTP hv) u (hTP hu) h).1
    linarith

theorem points_of_mem_bandTup {N : ℕ} {x : Fin N → Eu 3}
    (hx : x ∈ bandTup 3 (Fin N) (-cos t)) :
    (∀ v ∈ univ.image x, ‖v‖ = 1) ∧
      ∀ v ∈ univ.image x, ∀ u ∈ univ.image x, v ≠ u → cos t ≤ ⟪v, u⟫ := by
  refine ⟨fun v hv => ?_, fun v hv u hu hvu => ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hv; exact hx.1 i
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    obtain ⟨j, -, rfl⟩ := mem_image.mp hu
    have := hx.2 i j fun e => hvu (by rw [e]); linarith

/-- **`B_N(t) ≅ B^{(7)}_N(t)` for `t < r₇`.** -/
def bLawCondSevenHomeo (hK : KatzTiling) (N : ℕ) (ht0 : 0 ≤ t) (ht : t < rP 7) :
    BLaw 3 N (-cos t) (fun _ => True) ≃ₜ BLaw 3 N (-cos t) condSeven :=
  bLawCondHomeo fun _ hx => ⟨fun _ => condSeven_of_lt hK (points_of_mem_bandTup hx).1 ht0 ht
    (points_of_mem_bandTup hx).2, fun _ => trivial⟩

/-- **`B_N(t) ≅ B^{(9)}_N(t)` for `t < r₉`.** -/
def bLawCondNineHomeo (hK : KatzTiling) (N : ℕ) (ht0 : 0 ≤ t) (ht : t < rP 9) :
    BLaw 3 N (-cos t) (fun _ => True) ≃ₜ BLaw 3 N (-cos t) condNine :=
  bLawCondHomeo fun _ hx => ⟨fun _ => condNine_of_lt hK (points_of_mem_bandTup hx).1 ht0 ht
    (points_of_mem_bandTup hx).2, fun _ => trivial⟩

end Below

/-! ## Admissibility and the absence of stationary configurations with the conditions -/

section Descent

theorem cAdm_condSeven {N : ℕ} {α : ℝ} (hα : BandParam 3 α) : CAdm 3 N α condSeven :=
  cAdm_noPairCov hα 8

theorem cAdm_condNine {N : ℕ} {α : ℝ} (hα : BandParam 3 α) : CAdm 3 N α condNine :=
  cAdm_and (cAdm_noPairCov hα 7) (cAdm_noPairCov hα 10)

theorem hereditary_condSeven : Hereditary condSeven := hereditary_noPairCov 8

theorem hereditary_condNine : Hereditary condNine :=
  hereditary_and (hereditary_noPairCov 7) (hereditary_noPairCov 10)

/-- The stressed support of a configuration is contained in its set of points, so a pair-covering
stressed support of `k` points violates `NoPairCov k` of the configuration. -/
theorem not_noPairCov_of_support {N k : ℕ} {x : Fin N → Eu 3} {w : Fin N → Fin N → ℝ}
    (hpc : PairCovering (stressedSupport x w)) (hk : (stressedSupport x w).card = k) :
    ¬ NoPairCov k (univ.image x) :=
  fun h => h _ (stressedSupport_subset_image x w) hk hpc

/-- **No stationary configuration with property `condSeven`** has diameter in `(r₅, r₉)`: the
only stressed supports there are regular heptagonal pyramids, which are pair-covering. -/
theorem not_stationaryC_condSeven (hK : KatzTiling) {N : ℕ} {D : ℝ} (h5 : rP 5 < D)
    (h9 : D < rP 9) : ¬ StationaryC 2 N condSeven D := by
  rintro ⟨hD0, hDπ, x, ⟨-, hC⟩, hx, hb, w, hw, hw0⟩
  have hst : StationaryDiam 2 D := ⟨hD0, hDπ, Fin N, inferInstance, x, hx, hb, w, hw, hw0⟩
  have spec := s2_spectrum_r5_r9_of_katzTiling hK
  rcases spec.2.1 D h5 h9.le hst with rfl | rfl
  · have hc : cos (rP 7) = -aP 7 := cos_rP (by norm_num)
    rw [hc, neg_neg] at hb hw
    have hcopy : IsCopyOf (pyramid 7) (stressedSupport x w) := spec.2.2.1 x hx hb w hw hw0
    exact not_noPairCov_of_support (copy_pyramid_pairCovering (by decide) (by norm_num) hcopy)
      (by rw [hcopy.card]; simp) hC
  · exact absurd h9 (lt_irrefl _)

/-- **No stationary configuration with property `condNine`** has diameter in `(r₇, r₉ + η)`,
when no stationary diameter lies in `(r₉, r₉ + η)`: the only stressed supports there are copies
of `Σ` and of the nonagon pyramid, which are pair-covering. -/
theorem not_stationaryC_condNine (hK : KatzTiling) {η : ℝ}
    (hη : ∀ D, rP 9 < D → D < rP 9 + η → ¬ StationaryDiam 2 D) {N : ℕ} {D : ℝ}
    (h7 : rP 7 < D) (hD : D < rP 9 + η) : ¬ StationaryC 2 N condNine D := by
  rintro ⟨hD0, hDπ, x, ⟨-, hC7, hC10⟩, hx, hb, w, hw, hw0⟩
  have hst : StationaryDiam 2 D := ⟨hD0, hDπ, Fin N, inferInstance, x, hx, hb, w, hw, hw0⟩
  have spec := s2_spectrum_r5_r9_of_katzTiling hK
  have h57 : rP 5 < rP 7 := rP_lt_rP (by norm_num) (by norm_num)
  rcases le_or_gt D (rP 9) with h9 | h9
  · rcases spec.2.1 D (h57.trans h7) h9 hst with rfl | rfl
    · exact absurd h7 (lt_irrefl _)
    · have hc : cos (rP 9) = -aP 9 := cos_rP (by norm_num)
      rw [hc, neg_neg] at hb hw
      rcases spec.2.2.2 x hx hb w hw hw0 with hcopy | hcopy
      · have hcopy : IsCopyOf stack (stressedSupport x w) := hcopy
        exact not_noPairCov_of_support (copy_stack_pairCovering hcopy)
          (by rw [hcopy.card, card_stackIdx]) hC7
      · have hcopy : IsCopyOf (pyramid 9) (stressedSupport x w) := hcopy
        exact not_noPairCov_of_support
          (copy_pyramid_pairCovering (by decide) (by norm_num) hcopy)
          (by rw [hcopy.card]; simp) hC10
  · exact hη D h9 hD hst

theorem bandParam_s2' {t : ℝ} (ht1 : π / 2 ≤ t) (ht : t < 2 * π / 3) :
    BandParam 3 (-cos t) := by
  refine ⟨by linarith [cos_nonpos_of_pi_div_two_le_of_le ht1 (by linarith [pi_pos])], ?_⟩
  have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos]) ht
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at this
  push_cast; linarith

/-- **Proposition `prop:third`, descent.** For `r₅ < t ≤ b < r₉` and every `N`, the inclusion
`B^{(7)}_N(t) ↪ B^{(7)}_N(b)` is a homotopy equivalence (Proposition `prop:descent` with the
admissible condition `condSeven`). -/
theorem prop_third_descent (hK : KatzTiling) {t b : ℝ} (ht : rP 5 < t) (htb : t ≤ b)
    (hb : b < rP 9) (N : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 3 N (-cos t) condSeven)
        (BLaw 3 N (-cos b) condSeven),
      e.toFun = BLaw.mono (neg_cos_le_of_le (by linarith [rP_pos (p := 5) (by norm_num)]) htb
        (by linarith [rP_lt_pi (p := 9) (by norm_num)])) := by
  have h5 := rP_gt_pi_div_two (p := 5) (by norm_num)
  have h9 := rP_lt_two_pi_div_three (p := 9) (by norm_num)
  exact bLaw_descent_all (n := 2) (by linarith) htb (by linarith [pi_pos])
    (bandParam_s2' (by linarith) (by linarith)) (bandParam_s2' (by linarith) (by linarith))
    hereditary_condSeven (fun _ => cAdm_condSeven (bandParam_s2' (by linarith) (by linarith)))
    (fun _ D hD1 hD2 => not_stationaryC_condSeven hK (ht.trans_le hD1) (hD2.trans_lt hb)) N

/-- **Proposition `prop:third`, first assertion.** For `r₅ < t < r₇`, `t ≤ b < r₉` and every
`N`, the inclusion `B_N(t) ↪ B^{(7)}_N(b)` (the identification `B_N(t) = B^{(7)}_N(t)` followed
by the level inclusion) is a homotopy equivalence. -/
theorem prop_third_inclusion (hK : KatzTiling) {t b : ℝ} (ht : rP 5 < t) (ht7 : t < rP 7)
    (htb : t ≤ b) (hb : b < rP 9) (N : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 3 N (-cos t) (fun _ => True))
        (BLaw 3 N (-cos b) condSeven),
      e.toFun = (BLaw.mono (neg_cos_le_of_le (by linarith [rP_pos (p := 5) (by norm_num)]) htb
        (by linarith [rP_lt_pi (p := 9) (by norm_num)]))).comp
          (bLawCondSevenHomeo hK N (by linarith [rP_pos (p := 5) (by norm_num)]) ht7 :
            C(BLaw 3 N (-cos t) (fun _ => True), BLaw 3 N (-cos t) condSeven)) := by
  obtain ⟨e, he⟩ := prop_third_descent hK ht htb hb N
  refine ⟨(bLawCondSevenHomeo hK N (by linarith [rP_pos (p := 5) (by norm_num)])
    ht7).toHomotopyEquiv.trans e, ?_⟩
  change e.toFun.comp _ = _
  rw [he]; rfl

/-- **Proposition `prop:fourth`, descent.** Let `η > 0` with `r₉ + η < 2π/3` be such that no
stationary diameter lies in `(r₉, r₉ + η)` (such `η₉` exists by `exists_eta_nine`). For
`r₇ < t ≤ b < r₉ + η` and every `N`, the inclusion `B^{(9)}_N(t) ↪ B^{(9)}_N(b)` is a homotopy
equivalence. -/
theorem prop_fourth_descent (hK : KatzTiling) {η : ℝ} (hηb : rP 9 + η < 2 * π / 3)
    (hno : ∀ D, rP 9 < D → D < rP 9 + η → ¬ StationaryDiam 2 D) {t b : ℝ} (ht : rP 7 < t)
    (htb : t ≤ b) (hb : b < rP 9 + η) (N : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 3 N (-cos t) condNine)
        (BLaw 3 N (-cos b) condNine),
      e.toFun = BLaw.mono (neg_cos_le_of_le (by linarith [rP_pos (p := 7) (by norm_num)]) htb
        (by linarith [pi_pos])) := by
  have h7 := rP_gt_pi_div_two (p := 7) (by norm_num)
  exact bLaw_descent_all (n := 2) (by linarith) htb (by linarith [pi_pos])
    (bandParam_s2' (by linarith) (by linarith)) (bandParam_s2' (by linarith) (by linarith))
    hereditary_condNine (fun _ => cAdm_condNine (bandParam_s2' (by linarith) (by linarith)))
    (fun _ D hD1 hD2 => not_stationaryC_condNine hK hno (ht.trans_le hD1) (hD2.trans_lt hb)) N

/-- **Proposition `prop:fourth`, first assertion.** With `η` as in `prop_fourth_descent`, for
`r₇ < t < r₉`, `t ≤ b < r₉ + η` and every `N`, the inclusion `B_N(t) ↪ B^{(9)}_N(b)` (the
identification `B_N(t) = B^{(9)}_N(t)` followed by the level inclusion) is a homotopy
equivalence. -/
theorem prop_fourth_inclusion (hK : KatzTiling) {η : ℝ} (hηb : rP 9 + η < 2 * π / 3)
    (hno : ∀ D, rP 9 < D → D < rP 9 + η → ¬ StationaryDiam 2 D) {t b : ℝ} (ht : rP 7 < t)
    (ht9 : t < rP 9) (htb : t ≤ b) (hb : b < rP 9 + η) (N : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw 3 N (-cos t) (fun _ => True))
        (BLaw 3 N (-cos b) condNine),
      e.toFun = (BLaw.mono (neg_cos_le_of_le (by linarith [rP_pos (p := 7) (by norm_num)]) htb
        (by linarith [pi_pos]))).comp
          (bLawCondNineHomeo hK N (by linarith [rP_pos (p := 7) (by norm_num)]) ht9 :
            C(BLaw 3 N (-cos t) (fun _ => True), BLaw 3 N (-cos t) condNine)) := by
  obtain ⟨e, he⟩ := prop_fourth_descent hK hηb hno ht htb hb N
  refine ⟨(bLawCondNineHomeo hK N (by linarith [rP_pos (p := 7) (by norm_num)])
    ht9).toHomotopyEquiv.trans e, ?_⟩
  change e.toFun.comp _ = _
  rw [he]; rfl

end Descent

/-! ## The hypotheses of Lemma `lem:attach` at `r₇` and `r₉` -/

section Attach

variable {P : Finset (Eu 3)}

/-- **At `r₇`, a set fails `condSeven` exactly when it contains a copy of the heptagonal
pyramid** (Lemmas `lem:firstoccur` and `lem:paircovering`). -/
theorem not_condSeven_iff (hK : KatzTiling) (hunit : ∀ v ∈ P, ‖v‖ = 1)
    (hb : ∀ v ∈ P, ∀ u ∈ P, v ≠ u → cos (rP 7) ≤ ⟪v, u⟫) :
    ¬ condSeven P ↔ ∃ T ⊆ P, IsCopyOf (pyramid 7) T := by
  constructor
  · intro h
    simp only [condSeven, NoPairCov, not_forall, not_not] at h
    obtain ⟨T, hTP, hT, hpc⟩ := h
    exact ⟨T, hTP, (firstoccur_eight hK hT (fun v hv => hunit v (hTP hv)) hpc
      (rP_pos (by norm_num)).le (rP_lt_pi (by norm_num)).le
      fun v hv u hu h => hb v (hTP hv) u (hTP hu) h).2 rfl⟩
  · rintro ⟨T, hTP, hT⟩ h
    exact h T hTP (by rw [hT.card]; simp)
      (copy_pyramid_pairCovering (by decide) (by norm_num) hT)

/-- Every proper subset of a copy of the heptagonal pyramid has property `condSeven`. -/
theorem condSeven_of_ssubset {S T : Finset (Eu 3)} (hS : IsCopyOf (pyramid 7) S)
    (hT : T ⊂ S) : condSeven T := by
  intro U hUT hU _
  have h1 := card_le_card hUT
  have h2 := card_lt_card hT
  rw [hS.card] at h2; simp at h2; omega

/-- **At `r₉`, a set fails `condNine` exactly when it contains a copy of `Σ` or of the nonagon
pyramid** (Lemmas `lem:firstoccur` and `lem:paircovering`). -/
theorem not_condNine_iff (hK : KatzTiling) (hunit : ∀ v ∈ P, ‖v‖ = 1)
    (hb : ∀ v ∈ P, ∀ u ∈ P, v ≠ u → cos (rP 9) ≤ ⟪v, u⟫) :
    ¬ condNine P ↔ (∃ T ⊆ P, IsCopyOf stack T) ∨ (∃ T ⊆ P, IsCopyOf (pyramid 9) T) := by
  have h0 := (rP_pos (p := 9) (by norm_num)).le
  have hπ := (rP_lt_pi (p := 9) (by norm_num)).le
  constructor
  · intro h
    simp only [condNine, NoPairCov, not_and_or, not_forall, not_not] at h
    rcases h with ⟨T, hTP, hT, hpc⟩ | ⟨T, hTP, hT, hpc⟩
    · exact Or.inl ⟨T, hTP, (firstoccur_seven hK hT (fun v hv => hunit v (hTP hv)) hpc h0 hπ
        fun v hv u hu h => hb v (hTP hv) u (hTP hu) h).2 rfl⟩
    · exact Or.inr ⟨T, hTP, (firstoccur_ten hK hT (fun v hv => hunit v (hTP hv)) hpc h0 hπ
        fun v hv u hu h => hb v (hTP hv) u (hTP hu) h).2 rfl⟩
  · rintro (⟨T, hTP, hT⟩ | ⟨T, hTP, hT⟩) ⟨h7, h10⟩
    · exact h7 T hTP (by rw [hT.card, card_stackIdx]) (copy_stack_pairCovering hT)
    · exact h10 T hTP (by rw [hT.card]; simp)
        (copy_pyramid_pairCovering (by decide) (by norm_num) hT)

/-- Every proper subset of a copy of `Σ` has property `condNine`. -/
theorem condNine_of_ssubset_stack {S T : Finset (Eu 3)} (hS : IsCopyOf stack S)
    (hT : T ⊂ S) : condNine T := by
  have h1 := card_lt_card hT
  rw [hS.card, card_stackIdx] at h1
  exact ⟨fun U hUT hU _ => by have := card_le_card hUT; omega,
    fun U hUT hU _ => by have := card_le_card hUT; omega⟩

/-- **A copy of the nonagon pyramid contains no pair-covering set of `7` points**: such a set
would be a copy of `Σ` (Lemma `lem:firstoccur`), and by the rigidity of `Σ` it would contain all
ten points. This is the condition of `B'` for the nonagon pyramid. -/
theorem noPairCov_seven_nonagon (hK : KatzTiling) {S : Finset (Eu 3)}
    (hS : IsCopyOf (pyramid 9) S) : NoPairCov 7 S := by
  intro U hUS hU hpc
  have hunit := hS.unit (pyramid_unit (by norm_num))
  have hpb := hS.pairBound (pyramid_pairBound (by decide) (by norm_num))
  have hc : cos (rP 9) = -aP 9 := cos_rP (by norm_num)
  have hcopy := (firstoccur_seven hK hU (fun v hv => hunit v (hUS hv)) hpc
    (rP_pos (by norm_num)).le (rP_lt_pi (by norm_num)).le fun v hv u hu h => by
      rw [hc]; exact hpb v (hUS hv) u (hUS hu) h).2 rfl
  have hsub : S ⊆ U := fun s hs => hcopy.mem_of_rigid stack_rigid (hunit s hs) fun u hu => by
    by_cases hsu : s = u
    · subst hsu; rw [real_inner_self_eq_norm_sq, hunit s hs, one_pow]
      linarith [a9_bounds.1]
    · exact hpb s hs u (hUS hu) hsu
  have h1 := card_le_card hsub
  rw [hS.card, hU] at h1; simp at h1

/-- Every proper subset of a copy of the nonagon pyramid has property `condNine`. -/
theorem condNine_of_ssubset_nonagon (hK : KatzTiling) {S T : Finset (Eu 3)}
    (hS : IsCopyOf (pyramid 9) S) (hT : T ⊂ S) : condNine T := by
  have h1 := card_lt_card hT
  rw [hS.card] at h1; simp at h1
  exact ⟨fun U hUT hU hpc => noPairCov_seven_nonagon hK hS U (hUT.trans hT.subset) hU hpc,
    fun U hUT hU _ => by have := card_le_card hUT; omega⟩

end Attach

end SphericalRips.Law
