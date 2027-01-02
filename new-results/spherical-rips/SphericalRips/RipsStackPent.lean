import SphericalRips.RipsPentAdm
import SphericalRips.RipsMWDescent
import SphericalRips.RipsThresholdBridge
import SphericalRips.RipsUniqueBridge
import SphericalRips.RipsCardinalEq

/-!
# Pentagonal six-tuples on the two-sphere

Manuscript, proof of Proposition `prop:stacksphere`, second paragraph. Let `E` be the set of
labeled six-tuples of unit vectors of `ℝ³` of diameter at most `r₉` whose balancing polytope is a
pentagon (`PentTup (aP 9)`: pair bound `-a₉`, at least five positive bases among the labels; by
Theorem `thm:pent` the polygon then has exactly five vertices). The manuscript argues that every
path component of `E` contains a labeled regular pentagonal pyramid: `E` is compact, open and
closed among the tuples of diameter at most `r₉` with full positive span (Lemma `lem:band`), a
tuple of minimal diameter in a component is a local minimum of the diameter, hence stationary, and
by Proposition `prop:seven` and rigidity it is a labeled pyramid.

We prove the same conclusion without counting connected components.

* `isClosed_pentTup`, `isCompact_pentTup`, `isClopen_pent`: `E` is compact, and open and closed
  in the set of tuples of diameter at most `r₉` (local constancy of the positive bases, Lemma
  `lem:band`(2)).
* `not_stationaryN_six`: no configuration with six labels is stationary at a diameter in
  `(r₅, r₉]`: its stressed support has at most six points, so by Proposition `prop:seven` it is the
  regular pentagonal pyramid, of diameter `r₅`.
* `exists_joinedIn_descent`: hence the fixed-label descent deformation moves every tuple of `E`,
  inside `E`, to diameter at most `a` for any `a ∈ (r₅, r₉]`.
* `exists_ball_joinedIn`: near a tuple of `E` of diameter `r₅`, the normalized straight segment
  to it stays in `E`.
* `exists_level_near`: by compactness, for some `a > r₅` every tuple of `E` of diameter at most
  `a` is that close to a tuple of diameter `r₅`.
* `pentTup_five_pyramid`: a tuple of `E` of diameter at most `r₅` is a labeled regular pentagonal
  pyramid (the equality case of Theorem `thm:pent`); `pentTup_exists_far`: every tuple of `E` has
  diameter at least `r₅` (its inequality case).
* **`exists_joinedIn_pyramid`**: every tuple of `E` is joined inside `E` to a labeled regular
  pentagonal pyramid, a tuple of minimal diameter `r₅` of `E`.
-/

noncomputable section

open Finset Real Topology Filter
open scoped RealInnerProductSpace

namespace SphericalRips.StackSphere

open Law

/-! ## The set `E` -/

/-- The labeled six-tuples of unit vectors of `ℝ³` with pair bound `-α` (closed diameter
`arccos(-α)`) whose balancing polytope has at least five vertices, i.e. at least five positive
bases among the labels. In the band these polygons are pentagons (Theorem `thm:pent`). For
`α = a₉` this is the set `E` of the proof of Proposition `prop:stacksphere`. -/
def PentTup (α : ℝ) : Set (Fin 6 → Eu 3) :=
  {x | x ∈ bandTup 3 (Fin 6) α ∧ 5 ≤ (posBasesOf x).card}

theorem bandParam_of_le {α : ℝ} (h0 : 0 ≤ α) (h : α ≤ aP 9) : BandParam 3 α := by
  refine ⟨h0, ?_⟩
  have := aP_lt_half (p := 9) (by norm_num)
  push_cast; linarith

theorem aP_five_lt_nine : aP 5 < aP 9 := aP_lt_aP (by norm_num) (by norm_num)

theorem aP_five_pos : 0 < aP 5 := aP_pos (by norm_num)

theorem pentTup_mono {α β : ℝ} (h : α ≤ β) : PentTup α ⊆ PentTup β :=
  fun _ hx => ⟨⟨hx.1.1, fun i j hij => (neg_le_neg h).trans (hx.1.2 i j hij)⟩, hx.2⟩

/-- `E` is open and closed in the tuples with pair bound `-α` (Lemma `lem:band`(2)). -/
theorem isClopen_pent {α : ℝ} (hα : BandParam 3 α) :
    IsClopen {x : bandTup 3 (Fin 6) α | 5 ≤ (posBasesOf (x : Fin 6 → Eu 3)).card} := by
  have h : IsLocallyConstant fun x : bandTup 3 (Fin 6) α => posBasesOf (x : Fin 6 → Eu 3) :=
    isLocallyConstant_posBases (m := 3) (ι := Fin 6) hα.1 hα.2
  have hc : IsClosed ((fun x : bandTup 3 (Fin 6) α => posBasesOf (x : Fin 6 → Eu 3)) ⁻¹'
      {s | 5 ≤ s.card}) := by
    rw [← isOpen_compl_iff, ← Set.preimage_compl]; exact h _
  exact ⟨hc, h {s | 5 ≤ s.card}⟩

theorem pentTup_eq_image (α : ℝ) :
    PentTup α = Subtype.val ''
      {x : bandTup 3 (Fin 6) α | 5 ≤ (posBasesOf (x : Fin 6 → Eu 3)).card} := by
  ext x
  constructor
  · intro hx; exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩

theorem isClosed_pentTup {α : ℝ} (hα : BandParam 3 α) : IsClosed (PentTup α) := by
  rw [pentTup_eq_image]
  exact (isClosed_bandTup α).isClosedEmbedding_subtypeVal.isClosedMap _ (isClopen_pent hα).1

/-- `E` is compact. -/
theorem isCompact_pentTup {α : ℝ} (hα : BandParam 3 α) : IsCompact (PentTup α) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 6 => Metric.sphere (0 : Eu 3) 1) :=
    isCompact_univ_pi fun _ => isCompact_sphere 0 1
  refine hK.of_isClosed_subset (isClosed_pentTup hα) fun x hx => ?_
  simp only [Set.mem_pi, Set.mem_univ, true_implies, mem_sphere_zero_iff_norm]
  exact hx.1.1

/-! ## No stationary six-label configurations between `r₅` and `r₉` -/

/-- **No six-label configuration is stationary at a diameter in `(r₅, r₉]`.** Its stressed
support is a positively stressed set of at most six points at `a ∈ (a₅, a₉]`, so by
Proposition `prop:seven` it is the regular pentagonal pyramid and `a = a₅`. -/
theorem not_stationaryN_six {D : ℝ} (h1 : rP 5 < D) (h2 : D ≤ rP 9) : ¬ StationaryN 2 6 D := by
  rintro ⟨hD0, hDπ, x, hx, hb, w, hw, hw0⟩
  have hc5 : cos D < cos (rP 5) :=
    cos_lt_cos_of_nonneg_of_le_pi (rP_pos (by norm_num)).le hDπ.le h1
  have hc9 : cos (rP 9) ≤ cos D :=
    cos_le_cos_of_nonneg_of_le_pi hD0.le (rP_lt_pi (by norm_num)).le h2
  rw [cos_rP (by norm_num)] at hc5 hc9
  have ha5 : 1 / 3 < aP 5 := by rw [← aP_three]; exact aP_lt_aP (by norm_num) (by norm_num)
  have ha9 := aP_lt_half (p := 9) (by norm_num)
  have hS := isStressedSet_stressedSupport x hx (α := -cos D) (by linarith) hb hw hw0
  have hcard : (stressedSupport x w).card ≤ 6 := by
    unfold stressedSupport
    exact card_image_le.trans ((card_filter_le _ _).trans (by simp))
  obtain ⟨-, he, -⟩ := stressedSet_six_s2 hS (by linarith) (by linarith) hcard
  linarith

/-! ## Descent inside `E` -/

theorem isClopen_preimage_pentTup {b : ℝ} (hb : BandParam 3 (-cos b)) :
    IsClopen ((Subtype.val : DiamLe 2 6 b → (Fin 6 → Eu 3)) ⁻¹' PentTup (-cos b)) := by
  have h := isClopen_pent hb
  have e : ((Subtype.val : DiamLe 2 6 b → (Fin 6 → Eu 3)) ⁻¹' PentTup (-cos b)) =
      {x : bandTup 3 (Fin 6) (-cos b) | 5 ≤ (posBasesOf (x : Fin 6 → Eu 3)).card} := by
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
  rw [e]; exact h

/-- **Descent inside `E`.** For `r₅ < a ≤ b ≤ r₉`, every tuple of `E` at level `b` is joined,
inside `E` at level `b`, to a tuple of diameter at most `a` (the fixed-label descent
deformation; `E` is open and closed, so the deformation preserves it). -/
theorem exists_joinedIn_descent {a b : ℝ} (h5 : rP 5 < a) (hab : a ≤ b) (h9 : b ≤ rP 9)
    {x : Fin 6 → Eu 3} (hx : x ∈ PentTup (-cos b)) :
    ∃ y ∈ PentTup (-cos a), JoinedIn (PentTup (-cos b)) x y := by
  have hapos : 0 < a := (rP_pos (by norm_num)).trans h5
  have hbπ : b < π := h9.trans_lt (rP_lt_pi (by norm_num))
  obtain ⟨H, hH⟩ := exists_descentDeformation (n := 2) (N := 6) hapos hab hbπ
    (fun D hD1 hD2 => not_stationaryN_six (h5.trans_le hD1) (hD2.trans h9))
  have hcb : cos (rP 9) ≤ cos b :=
    cos_le_cos_of_nonneg_of_le_pi (hapos.le.trans hab) (rP_lt_pi (by norm_num)).le h9
  rw [cos_rP (by norm_num)] at hcb
  have hcb0 : 0 ≤ -cos b := by
    have : cos b ≤ cos (rP 5) :=
      cos_le_cos_of_nonneg_of_le_pi (rP_pos (by norm_num)).le hbπ.le (h5.trans_le hab).le
    rw [cos_rP (by norm_num)] at this; linarith [aP_five_pos]
  have hband : BandParam 3 (-cos b) := bandParam_of_le hcb0 (by linarith)
  let x0 : DiamLe 2 6 b := ⟨x, hx.1⟩
  have hcl := isClopen_preimage_pentTup hband
  refine ⟨(H (1, x0)).1, ⟨hH.one x0, (hH.mem_of_isClopen' hcl 1 (x := x0) hx).2⟩, ?_⟩
  let γ : Path x (H (1, x0)).1 :=
    { toFun := fun s => (H (s, x0)).1
      continuous_toFun := continuous_subtype_val.comp
        (H.continuous.comp (Continuous.prodMk continuous_id continuous_const))
      source' := by simp only [hH.zero]; rfl
      target' := rfl }
  exact ⟨γ, fun s => hH.mem_of_isClopen' hcl s (x := x0) hx⟩

/-! ## Near the pyramids -/

theorem norm_normalize_sub_le {v w : Eu 3} (hv : ‖v‖ = 1) (hw : w ≠ 0) :
    ‖‖w‖⁻¹ • w - v‖ ≤ 2 * ‖w - v‖ := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : ‖‖w‖⁻¹ • w - w‖ = |1 - ‖w‖| := by
    have e : ‖w‖⁻¹ • w - w = (‖w‖⁻¹ - 1) • w := by rw [sub_smul, one_smul]
    rw [e, norm_smul, Real.norm_eq_abs,
      show |‖w‖⁻¹ - 1| * ‖w‖ = |(‖w‖⁻¹ - 1) * ‖w‖| by rw [abs_mul, abs_of_pos hw0]]
    congr 1; field_simp
  have h2 : |1 - ‖w‖| ≤ ‖w - v‖ := by
    rw [← hv, norm_sub_rev]; exact abs_norm_sub_norm_le v w
  calc ‖‖w‖⁻¹ • w - v‖ = ‖(‖w‖⁻¹ • w - w) + (w - v)‖ := by congr 1; abel
    _ ≤ ‖‖w‖⁻¹ • w - w‖ + ‖w - v‖ := norm_add_le _ _
    _ ≤ 2 * ‖w - v‖ := by rw [h1]; linarith

/-- The point `(1-t) u + t v` of a short chord of the unit sphere. -/
theorem norm_chord_sub_le {u v : Eu 3} (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖((1 - t) • u + t • v) - v‖ ≤ ‖u - v‖ := by
  have e : ((1 - t) • u + t • v) - v = (1 - t) • (u - v) := by
    rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

theorem chord_ne_zero {u v : Eu 3} (hv : ‖v‖ = 1) (huv : ‖u - v‖ < 1) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : (1 - t) • u + t • v ≠ 0 := by
  intro h
  have := norm_chord_sub_le (u := u) (v := v) t ht0 ht1
  rw [h, zero_sub, norm_neg, hv] at this
  linarith

/-- **The straight path near a tuple of diameter `r₅`.** If `y ∈ E` has diameter at most `r₅`,
every tuple of unit vectors close to `y` is joined to `y` inside `E` by the normalized straight
segment. -/
theorem exists_ball_joinedIn {y : Fin 6 → Eu 3} (hy : y ∈ PentTup (aP 5)) :
    ∃ δ > 0, ∀ z : Fin 6 → Eu 3, IsUnit z → dist z y < δ → JoinedIn (PentTup (aP 9)) z y := by
  have h5 := aP_five_lt_nine
  have hband : BandParam 3 (aP 5) := bandParam_of_le aP_five_pos.le h5.le
  have ev1 := eventually_posBases_eq (hband.noSmall hy.1 univ)
  have ev2 : ∀ᶠ z : Fin 6 → Eu 3 in 𝓝 y, ∀ i j, i ≠ j → -aP 9 < ⟪z i, z j⟫ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · have hc : Continuous fun z : Fin 6 → Eu 3 => ⟪z i, z j⟫ :=
        (continuous_apply i).inner (continuous_apply j)
      have hlt : -aP 9 < ⟪y i, y j⟫ := by linarith [hy.1.2 i j hij]
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hlt)] with z hz _ using hz
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  refine ⟨min (ε / 2) (1 / 2), by positivity, fun z hz hzy => ?_⟩
  have hzi : ∀ i, ‖z i - y i‖ < min (ε / 2) (1 / 2) := fun i => by
    rw [← dist_eq_norm]; exact (dist_le_pi_dist z y i).trans_lt hzy
  have hne : ∀ (t : unitInterval) i, (1 - (t : ℝ)) • z i + (t : ℝ) • y i ≠ 0 := fun t i =>
    chord_ne_zero (hy.1.1 i) (((hzi i).trans_le (min_le_right _ _)).trans (by norm_num)) t
      t.2.1 t.2.2
  let f : unitInterval → Fin 6 → Eu 3 := fun t i =>
    ‖(1 - (t : ℝ)) • z i + (t : ℝ) • y i‖⁻¹ • ((1 - (t : ℝ)) • z i + (t : ℝ) • y i)
  have hfc : Continuous f := by
    refine continuous_pi fun i => ?_
    have hw : Continuous fun t : unitInterval => (1 - (t : ℝ)) • z i + (t : ℝ) • y i :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    exact (hw.norm.inv₀ fun t => norm_ne_zero_iff.2 (hne t i)).smul hw
  have hf0 : f 0 = z := by
    funext i; simp [f, hz i]
  have hf1 : f 1 = y := by
    funext i; simp [f, hy.1.1 i]
  let γ : Path z y :=
    { toFun := f
      continuous_toFun := hfc
      source' := hf0
      target' := hf1 }
  refine ⟨γ, fun t => ?_⟩
  have hdist : dist (f t) y < ε := by
    rw [dist_pi_lt_iff hε]
    intro i
    rw [dist_eq_norm]
    calc ‖f t i - y i‖ ≤ 2 * ‖((1 - (t : ℝ)) • z i + (t : ℝ) • y i) - y i‖ :=
          norm_normalize_sub_le (hy.1.1 i) (hne t i)
      _ ≤ 2 * ‖z i - y i‖ := by
          gcongr; exact norm_chord_sub_le (t : ℝ) t.2.1 t.2.2
      _ < ε := by linarith [(hzi i).trans_le (min_le_left _ _)]
  obtain ⟨hpb, hpair⟩ := hP hdist
  refine ⟨⟨fun i => ?_, fun i j hij => (hpair i j hij).le⟩, ?_⟩
  · show ‖f t i‖ = 1
    simp only [f]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne t i))]
  · show 5 ≤ (posBasesOf (f t)).card
    rw [hpb]; exact hy.2

/-- The tuples of `E` of diameter at most `r₅` are the intersection of the tuples of `E` of
diameter at most `a` over `a ∈ (r₅, r₉]`. -/
theorem iInter_pentTup_subset :
    (⋂ α : {α : ℝ // aP 5 < α ∧ α ≤ aP 9}, PentTup α.1) ⊆ PentTup (aP 5) := by
  intro x hx
  rw [Set.mem_iInter] at hx
  have h5 := aP_five_lt_nine
  obtain ⟨⟨hu, -⟩, hc⟩ := hx ⟨aP 9, h5, le_rfl⟩
  refine ⟨⟨hu, fun i j hij => ?_⟩, hc⟩
  by_contra hlt
  push Not at hlt
  set t := -⟪x i, x j⟫
  have ht : aP 5 < t := by simp only [t]; linarith
  have hα : aP 5 < min (aP 9) ((aP 5 + t) / 2) := lt_min h5 (by linarith)
  have := (hx ⟨min (aP 9) ((aP 5 + t) / 2), hα, min_le_left _ _⟩).1.2 i j hij
  have h2 : min (aP 9) ((aP 5 + t) / 2) ≤ (aP 5 + t) / 2 := min_le_right _ _
  simp only [t] at ht h2
  linarith

/-- **Compactness.** For some `a ∈ (r₅, r₉]`, every tuple of `E` of diameter at most `a` is joined
inside `E` to a tuple of `E` of diameter at most `r₅`. -/
theorem exists_level_near :
    ∃ α, aP 5 < α ∧ α ≤ aP 9 ∧
      ∀ x ∈ PentTup α, ∃ y ∈ PentTup (aP 5), JoinedIn (PentTup (aP 9)) x y := by
  have h5 := aP_five_lt_nine
  have hδ : ∀ y : PentTup (aP 5), ∃ δ > 0, ∀ z : Fin 6 → Eu 3, IsUnit z → dist z y < δ →
      JoinedIn (PentTup (aP 9)) z y := fun y => exists_ball_joinedIn y.2
  choose δ hδpos hδJ using hδ
  set U : Set (Fin 6 → Eu 3) := ⋃ y : PentTup (aP 5), Metric.ball (y : Fin 6 → Eu 3) (δ y)
  have hU : IsOpen U := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hsub : PentTup (aP 5) ⊆ U := fun y hy =>
    Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hδpos _)⟩
  let V : {α : ℝ // aP 5 < α ∧ α ≤ aP 9} → Set (Fin 6 → Eu 3) := fun α => PentTup α.1
  have hne : Nonempty {α : ℝ // aP 5 < α ∧ α ≤ aP 9} := ⟨⟨aP 9, h5, le_rfl⟩⟩
  have hdir : Directed (fun s t => s ⊇ t) V := by
    intro α β
    refine ⟨⟨min α.1 β.1, lt_min α.2.1 β.2.1, (min_le_left _ _).trans α.2.2⟩,
      pentTup_mono (min_le_left _ _), pentTup_mono (min_le_right _ _)⟩
  have hband : ∀ α : {α : ℝ // aP 5 < α ∧ α ≤ aP 9}, BandParam 3 α.1 := fun α =>
    bandParam_of_le (aP_five_pos.le.trans α.2.1.le) α.2.2
  obtain ⟨α, hα⟩ := exists_subset_nhds_of_isCompact' hdir (fun α => isCompact_pentTup (hband α))
    (fun α => isClosed_pentTup (hband α))
    (hU.mem_nhdsSet.2 (iInter_pentTup_subset.trans hsub))
  refine ⟨α.1, α.2.1, α.2.2, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (hα hx)
  exact ⟨y, y.2, hδJ y x hx.1.1 hy⟩

/-! ## The minimum `r₅` and the pyramids -/

/-- A tuple of `E` has distinct labels: a repeated point leaves at most four positive bases. -/
theorem PentTup.injective {α : ℝ} (hα : BandParam 3 α) {x : Fin 6 → Eu 3}
    (hx : x ∈ PentTup α) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have h := card_basesIn_le_four_of_eq (hα.noSmall hx.1 univ) (subset_refl univ)
    (by simp) (mem_univ i) (mem_univ j) hne hij
  rw [basesIn_eq_filter] at h
  have e : (posBasesOf x).filter (· ⊆ (univ : Finset (Fin 6))) = posBasesOf x :=
    filter_true_of_mem fun _ _ => subset_univ _
  rw [e] at h
  have := hx.2
  omega

/-- The points of a tuple of `E` contain six points with at least five positive bases. -/
theorem PentTup.exists_posBases {α : ℝ} (hα : BandParam 3 α) {x : Fin 6 → Eu 3}
    (hx : x ∈ PentTup α) :
    ∃ T ⊆ univ.image x, T.card = 6 ∧ 5 ≤ (posBases T).card := by
  have hnf : ¬ FewVerts x univ := by
    intro h
    rw [fewVerts_iff_posBases (hα.noSmall hx.1 univ)] at h
    have h' := h univ (by simp)
    have e : (posBasesOf x).filter (· ⊆ (univ : Finset (Fin 6))) = posBasesOf x :=
      filter_true_of_mem fun _ _ => subset_univ _
    rw [e] at h'
    have := hx.2
    omega
  rw [← pentFree_iff_fewVerts_of_mem hα hx.1] at hnf
  simp only [PentFreePts, not_forall, not_le] at hnf
  obtain ⟨T, hT, hc, h4⟩ := hnf
  exact ⟨T, hT, hc, h4⟩

/-- **Theorem `thm:pent`, inequality.** Every tuple of `E` has diameter at least `r₅`: some pair
has inner product at most `-a₅`. -/
theorem PentTup.exists_far {α : ℝ} (hα : BandParam 3 α) {x : Fin 6 → Eu 3}
    (hx : x ∈ PentTup α) : ∃ i j, i ≠ j ∧ ⟪x i, x j⟫ ≤ -aP 5 := by
  obtain ⟨T, hT, hc, h5⟩ := PentTup.exists_posBases hα hx
  by_contra hno
  push Not at hno
  have hb := pentagonBound (n := 2) le_rfl T hc (fun v hv => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hT hv); exact hx.1.1 i) (fun v hv w hw hvw => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hT hv)
    obtain ⟨j, -, rfl⟩ := mem_image.1 (hT hw)
    rw [alphaStar_two]
    exact hno i j fun e => hvw (by rw [e]))
  omega

/-- **Theorem `thm:pent`, equality.** A tuple of `E` of diameter at most `r₅` is a labeled
regular pentagonal pyramid. -/
theorem pentTup_five_pyramid {y : Fin 6 → Eu 3} (hy : y ∈ PentTup (aP 5)) :
    ∃ e : Option (Fin 5) ≃ Fin 6, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, y (e i) = L (pyramid 5 i) := by
  have hband : BandParam 3 (aP 5) := bandParam_of_le aP_five_pos.le aP_five_lt_nine.le
  have hinj := PentTup.injective hband hy
  obtain ⟨T, hT, hc, h5⟩ := PentTup.exists_posBases hband hy
  obtain ⟨e, L, hL⟩ := pentagonEquality (k := 1) le_rfl T hc (fun v hv => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hT hv); exact hy.1.1 i) (fun v hv w hw hvw => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hT hv)
    obtain ⟨j, -, rfl⟩ := mem_image.1 (hT hw)
    rw [alphaStar_two]
    exact hy.1.2 i j fun e => hvw (by rw [e])) h5
  have hmem : ∀ i, y i ∈ T := by
    have hTe : T = univ.image y := by
      refine eq_of_subset_of_card_le hT ?_
      rw [hc]; exact card_image_le.trans (by simp)
    intro i; rw [hTe]; exact mem_image_of_mem y (mem_univ i)
  let g : Fin 6 → T := fun i => ⟨y i, hmem i⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j h => hinj (congrArg Subtype.val h), fun v => ?_⟩
    obtain ⟨i, -, hi⟩ := mem_image.1 (hT v.2)
    exact ⟨i, Subtype.ext hi⟩
  refine ⟨e.trans (Equiv.ofBijective g hg).symm, L, fun i => ?_⟩
  have h1 : g ((Equiv.ofBijective g hg).symm (e i)) = e i :=
    (Equiv.ofBijective g hg).apply_symm_apply _
  have h2 : y ((Equiv.ofBijective g hg).symm (e i)) = (e i : Eu 3) := congrArg Subtype.val h1
  have h3 : y ((Equiv.ofBijective g hg).symm (e i)) = L (pyramid 5 i) := by
    rw [h2, ← hL i, crit_one_eq_pyramid]
  exact h3

/-! ## Every component of `E` contains a pyramid -/

/-- Every tuple of `E` is joined inside `E` to a tuple of `E` of diameter at most `r₅`. -/
theorem exists_joinedIn_pentTup_five {x : Fin 6 → Eu 3} (hx : x ∈ PentTup (aP 9)) :
    ∃ y ∈ PentTup (aP 5), JoinedIn (PentTup (aP 9)) x y := by
  obtain ⟨α, h1, h2, hnear⟩ := exists_level_near
  have ha5 := aP_five_pos
  have ha9 := aP_lt_half (p := 9) (by norm_num)
  have hcos : cos (arccos (-α)) = -α := cos_arccos (by linarith) (by linarith)
  have hlt : rP 5 < arccos (-α) := arccos_lt_arccos (by linarith) (by linarith) (by linarith)
  have hle : arccos (-α) ≤ rP 9 := arccos_le_arccos (by linarith)
  have hx9 : x ∈ PentTup (-cos (rP 9)) := by rw [cos_rP (by norm_num), neg_neg]; exact hx
  obtain ⟨x', hx', hj⟩ := exists_joinedIn_descent hlt hle le_rfl hx9
  rw [hcos, neg_neg] at hx'
  rw [cos_rP (by norm_num), neg_neg] at hj
  obtain ⟨y, hy, hj'⟩ := hnear x' hx'
  exact ⟨y, hy, hj.trans hj'⟩

/-- **The pentagonal six-tuples** (proof of Proposition `prop:stacksphere`). Every labeled
six-tuple of unit vectors of `ℝ³` of diameter at most `r₉` whose balancing polytope is a pentagon
is joined, inside the set `E` of such tuples, to a labeled regular pentagonal pyramid; the
pyramids have the minimal diameter `r₅` of the tuples of `E`. -/
theorem exists_joinedIn_pyramid {x : Fin 6 → Eu 3} (hx : x ∈ PentTup (aP 9)) :
    ∃ y, JoinedIn (PentTup (aP 9)) x y ∧ y ∈ PentTup (aP 5) ∧
      ∃ e : Option (Fin 5) ≃ Fin 6, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, y (e i) = L (pyramid 5 i) := by
  obtain ⟨y, hy, hj⟩ := exists_joinedIn_pentTup_five hx
  exact ⟨y, hj, hy, pentTup_five_pyramid hy⟩

end SphericalRips.StackSphere
