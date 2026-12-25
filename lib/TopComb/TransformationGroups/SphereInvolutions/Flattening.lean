module

public import TopComb.TransformationGroups.SphereInvolutions.Cylinder
public import TopComb.Smooth.SphereCollar
public import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Involutions of `Sⁿ × [0, 1]` near the ends

* `TopComb.exists_flattening`: for a smooth involution `J` of `Sⁿ × [0, 1]` that preserves the ends
  there is a smooth map `(x, t) ↦ (x, S(x, t))` from `Sⁿ × ℝ` onto `Sⁿ × [0, 1]`, diffeomorphic over
  the interior, in whose coordinates `J` preserves `t` near the ends.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

/-- The model of `Sⁿ × [0, 1]`. -/
abbrev modelC (n : ℕ) :
    ModelWithCorners ℝ (Euc n × Euc 1) (ModelProd (Euc n) (EuclideanHalfSpace 1)) :=
  (𝓡 n).prod (𝓡∂ 1)

variable {n : ℕ} {J : USph n × Icc (0 : ℝ) 1 → USph n × Icc (0 : ℝ) 1}

/-- Maps into `[0, 1]` are smooth if they are smooth as real functions. -/
theorem contMDiff_Icc_of_coe {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → Icc (0 : ℝ) 1} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => (f x : ℝ)) :
    ContMDiff I (𝓡∂ 1) ∞ f :=
  contMDiff_iff_comp_subtypeVal_Icc.2 ⟨continuous_induced_rng.2 hf.continuous, hf⟩

theorem strictMonoOn_of_hasDerivAt_pos {f : ℝ → ℝ} (hf : Continuous f) {s : Set ℝ}
    (hs : Convex ℝ s) (h : ∀ t ∈ interior s, ∃ d, 0 < d ∧ HasDerivAt f d t) : StrictMonoOn f s :=
  strictMonoOn_of_deriv_pos hs hf.continuousOn fun t ht => by
    obtain ⟨d, hd, hd'⟩ := h t ht
    exact hd'.deriv ▸ hd

/-- An involution that preserves the lower end maps points above it to points above it. -/
theorem snd_pos_of_involutive (hi : Function.Involutive J) (h₀ : ∀ x, (J (x, 0)).2 = 0)
    {z : USph n × Icc (0 : ℝ) 1} (hz : 0 < (z.2 : ℝ)) : 0 < ((J z).2 : ℝ) := by
  refine (J z).2.2.1.lt_of_ne fun h => ?_
  have h1 : J z = ((J z).1, 0) := Prod.ext rfl (Subtype.ext h.symm)
  have h2 := h₀ (J z).1
  rw [← h1, hi] at h2
  exact hz.ne' (congrArg Subtype.val h2)

/-- **Coordinates near one end.** -/
theorem exists_flattening_end (hJ : ContMDiff (modelC n) (modelC n) ∞ J)
    (hi : Function.Involutive J) (h₀ : ∀ x, (J (x, 0)).2 = 0) :
    ∃ (S : USph n × ℝ → ℝ) (ε : ℝ), ContMDiff (modelQ n) 𝓘(ℝ, ℝ) ∞ S ∧ 0 < ε ∧ ε < 1 / 3 ∧ ∀ x,
      (∀ t ≤ 0, S (x, t) = 0) ∧ (∀ t, 1 / 3 ≤ t → S (x, t) = t) ∧
      (∀ t, 0 < t → ∃ d, 0 < d ∧ HasDerivAt (fun t => S (x, t)) d t) ∧
      ∀ t < ε, ∀ s : Icc (0 : ℝ) 1, (s : ℝ) = S (x, t) →
        ((J (x, s)).2 : ℝ) = S ((J (x, s)).1, t) := by
  let w : USph n × ℝ → ℝ := fun p => p.2 + (J (p.1, projIcc 0 1 zero_le_one p.2)).2
  have hproj : ∀ s : Icc (0 : ℝ) 1, projIcc 0 1 zero_le_one (s : ℝ) = s := projIcc_val _
  have hws : ∀ (x : USph n) (s : Icc (0 : ℝ) 1), w (x, s) = s + (J (x, s)).2 := fun x s => by
    simp only [w, hproj]
  have hw : ContMDiffOn (modelQ n) 𝓘(ℝ, ℝ) ∞ w (univ ×ˢ Icc 0 1) := by
    refine contMDiffOn_snd.add ?_
    have h1 : ContMDiffOn (modelQ n) (modelC n) ∞
        (Prod.map id (projIcc (0 : ℝ) 1 zero_le_one) : USph n × ℝ → _) (univ ×ˢ Icc 0 1) :=
      contMDiffOn_id.prodMap contMDiffOn_projIcc
    exact (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp hJ)).comp_contMDiffOn h1
  obtain ⟨S, ε₁, δ, hS, hε₁, hε₁', hδ, hδ1, h⟩ := exists_sphereCollar hw
    (fun x => by rw [show (0 : ℝ) = ((0 : Icc (0 : ℝ) 1) : ℝ) from rfl, hws, h₀]; simp)
    one_pos (fun x s hs => by
      rw [show s = ((⟨s, hs⟩ : Icc (0 : ℝ) 1) : ℝ) from rfl, hws, one_mul]
      linarith [(J (x, ⟨s, hs⟩)).2.2.1]) (ε₀ := 1 / 3) (by norm_num)
  have hpos : ∀ x t, 0 < t → 0 < S (x, t) := fun x t ht => by
    have h1 := strictMonoOn_of_hasDerivAt_pos (hS.continuous.comp (Continuous.prodMk_right x))
      (convex_Ici 0) (fun t ht => (h x).2.2.1 t (by rwa [interior_Ici] at ht))
      self_mem_Ici (mem_Ici.2 ht.le) ht
    exact ((h x).1 0 le_rfl).symm.trans_lt h1
  refine ⟨S, min ε₁ δ, hS, lt_min hε₁ hδ, (min_le_left _ _).trans_lt hε₁', fun x =>
    ⟨(h x).1, (h x).2.1, (h x).2.2.1, fun t ht s hs => ?_⟩⟩
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [(h _).1 t ht0] at hs ⊢
    rw [show s = 0 from Subtype.ext hs, h₀]
    rfl
  · have ht₁ := lt_min_iff.1 ht
    obtain ⟨h1, h2⟩ := (h x).2.2.2.1 t ht0 ht₁.1
    set y := (J (x, s)).1 with hy
    set s' := (J (x, s)).2 with hs'
    obtain ⟨h3, h4⟩ := (h y).2.2.2.1 t ht0 ht₁.1
    have hs0 : 0 < (s : ℝ) := hs ▸ hpos x t ht0
    have hs0' : 0 < (s' : ℝ) := snd_pos_of_involutive hi h₀ (z := (x, s)) hs0
    have h5 : J (y, s') = (x, s) := hi (x, s)
    rw [← hs, hws, ← hs'] at h2
    have h6 := expNegInvGlue_sq_lt ht0
    have h7 := expNegInvGlue.pos_of_pos ht0
    have h8 : expNegInvGlue t < t := lt_of_mul_lt_mul_right (by rwa [sq] at h6) h7.le
    refine (h y).2.2.2.2 _ _ hs0' (by nlinarith) (hpos y t ht0) h3 ?_
    rw [h4, hws, h5, ← h2, add_comm]

/-- The reflection of `Sⁿ × [0, 1]`. -/
def reflectC (z : USph n × Icc (0 : ℝ) 1) : USph n × Icc (0 : ℝ) 1 := (z.1, unitInterval.symm z.2)

theorem contMDiff_reflectC : ContMDiff (modelC n) (modelC n) ∞ (reflectC (n := n)) := by
  refine contMDiff_fst.prodMk (contMDiff_Icc_of_coe ?_)
  exact contMDiff_const.sub ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)).comp contMDiff_snd)

theorem reflectC_reflectC (z : USph n × Icc (0 : ℝ) 1) : reflectC (reflectC z) = z :=
  Prod.ext rfl (unitInterval.symm_symm _)

/-- **Coordinates in which an involution of `Sⁿ × [0, 1]` preserves the height near the ends.** -/
theorem exists_flattening (hJ : ContMDiff (modelC n) (modelC n) ∞ J)
    (hi : Function.Involutive J) (h₀ : ∀ x, (J (x, 0)).2 = 0) (h₁ : ∀ x, (J (x, 1)).2 = 1) :
    ∃ (S : USph n × ℝ → Icc (0 : ℝ) 1) (ε : ℝ), ContMDiff (modelQ n) (𝓡∂ 1) ∞ S ∧ 0 < ε ∧
      ε < 1 / 3 ∧ (∀ x, ∀ t ≤ 0, S (x, t) = 0) ∧ (∀ x t, 1 ≤ t → S (x, t) = 1) ∧
      (∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d, 0 < d ∧ HasDerivAt (fun t => (S (x, t) : ℝ)) d t) ∧
      ∀ x t, t < ε ∨ 1 - ε < t → (J (x, S (x, t))).2 = S ((J (x, S (x, t))).1, t) := by
  obtain ⟨S₀, ε₀, hS₀, hε₀, hε₀', H₀⟩ := exists_flattening_end hJ hi h₀
  obtain ⟨S₁, ε₁, hS₁, hε₁, hε₁', H₁⟩ := exists_flattening_end
    (J := fun z => reflectC (J (reflectC z)))
    (contMDiff_reflectC.comp (hJ.comp contMDiff_reflectC))
    (fun z => by
      change reflectC (J (reflectC (reflectC (J (reflectC z))))) = z
      rw [reflectC_reflectC, hi, reflectC_reflectC]) (fun x => by
      change unitInterval.symm (J (x, unitInterval.symm 0)).2 = 0
      rw [unitInterval.symm_zero, h₁, unitInterval.symm_one])
  have hle : ∀ {S : USph n × ℝ → ℝ}, ContMDiff (modelQ n) 𝓘(ℝ, ℝ) ∞ S → (∀ x,
      (∀ t ≤ 0, S (x, t) = 0) ∧ (∀ t, 1 / 3 ≤ t → S (x, t) = t) ∧
      (∀ t, 0 < t → ∃ d, 0 < d ∧ HasDerivAt (fun t => S (x, t)) d t)) →
      ∀ x, ∀ t ≤ 1, S (x, t) ∈ Icc (0 : ℝ) 1 := fun {S} hS H x t ht => by
    have hm := (strictMonoOn_of_hasDerivAt_pos (hS.continuous.comp (Continuous.prodMk_right x))
      (convex_Ici 0) (fun t ht => (H x).2.2 t (by rwa [interior_Ici] at ht))).monotoneOn
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [(H x).1 t ht0]
      exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨((H x).1 0 le_rfl).symm.trans_le (hm self_mem_Ici (mem_Ici.2 ht0.le) ht0.le),
        (hm (mem_Ici.2 ht0.le) (mem_Ici.2 zero_le_one) ht).trans_eq ((H x).2.1 1 (by norm_num))⟩
  have hI₀ := hle hS₀ fun x => ⟨(H₀ x).1, (H₀ x).2.1, (H₀ x).2.2.1⟩
  have hI₁ := hle hS₁ fun x => ⟨(H₁ x).1, (H₁ x).2.1, (H₁ x).2.2.1⟩
  let S : USph n × ℝ → Icc (0 : ℝ) 1 := fun p =>
    if h : p.2 < 1 / 2 then ⟨S₀ p, hI₀ p.1 p.2 (by linarith)⟩
    else unitInterval.symm ⟨S₁ (p.1, 1 - p.2), hI₁ p.1 _ (by linarith [not_lt.1 h])⟩
  have hSl : ∀ x, ∀ t < 2 / 3, (S (x, t) : ℝ) = S₀ (x, t) := fun x t ht => by
    by_cases h : t < 1 / 2
    · simp only [S, h, dite_true]
    · simp only [S, h, dite_false, unitInterval.coe_symm_eq]
      rw [(H₁ x).2.1 _ (by linarith), (H₀ x).2.1 _ (by linarith)]
      ring
  have hSr : ∀ x t, 1 / 3 < t → (S (x, t) : ℝ) = 1 - S₁ (x, 1 - t) := fun x t ht => by
    by_cases h : t < 1 / 2
    · simp only [S, h, dite_true]
      rw [(H₁ x).2.1 _ (by linarith), (H₀ x).2.1 _ (by linarith)]
      ring
    · simp only [S, h, dite_false, unitInterval.coe_symm_eq]
  have hS₁' : ContMDiff (modelQ n) 𝓘(ℝ, ℝ) ∞ fun p : USph n × ℝ => 1 - S₁ (p.1, 1 - p.2) :=
    contMDiff_const.sub (hS₁.comp (contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)))
  refine ⟨S, min ε₀ ε₁, contMDiff_Icc_of_coe fun p => ?_, lt_min hε₀ hε₁,
    (min_le_left _ _).trans_lt hε₀', fun x t ht => Subtype.ext ?_, fun x t ht => Subtype.ext ?_,
    fun x t ht => ?_, fun x t ht => Subtype.ext ?_⟩
  · rcases lt_or_ge p.2 (2 / 3) with h | h
    · refine (hS₀ p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with q hq
        using hSl q.1 q.2 hq
    · refine (hS₁' p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show 1 / 3 < p.2 by linarith)] with q hq using hSr q.1 q.2 hq
  · rw [hSl x t (by linarith), (H₀ x).1 t ht]
    rfl
  · rw [hSr x t (by linarith), (H₁ x).1 _ (by linarith)]
    simp
  · rcases lt_or_ge t (2 / 3) with h | h
    · obtain ⟨d, hd, hd'⟩ := (H₀ x).2.2.1 t ht.1
      refine ⟨d, hd, hd'.congr_of_eventuallyEq ?_⟩
      filter_upwards [gt_mem_nhds h] with t' ht' using hSl x t' ht'
    · obtain ⟨d, hd, hd'⟩ := (H₁ x).2.2.1 (1 - t) (by linarith [ht.2])
      refine ⟨d, hd, ?_⟩
      have h1 : HasDerivAt (fun t => 1 - S₁ (x, 1 - t)) d t := by
        simpa using ((hd'.comp_const_sub 1 t).const_sub 1)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (show 1 / 3 < t by linarith)] with t' ht' using hSr x t' ht'
  · rcases ht with ht | ht
    · have ht' := lt_min_iff.1 ht
      rw [(H₀ x).2.2.2 t ht'.1 _ (hSl x t (by linarith)), hSl _ t (by linarith)]
    · have h2 := min_le_right ε₀ ε₁
      have h1 := (H₁ x).2.2.2 (1 - t) (by linarith) (unitInterval.symm (S (x, t))) (by
        rw [unitInterval.coe_symm_eq, hSr x t (by linarith)]
        ring)
      rw [hSr _ t (by linarith)]
      simp only [reflectC, unitInterval.symm_symm, unitInterval.coe_symm_eq] at h1
      linarith

end TopComb
