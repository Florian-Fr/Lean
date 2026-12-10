module

public import AdmissiblePrescribable.RegNbhd.ConeMove
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Straightening PL arcs (C3(b))

A polygonal arc in an open set `U ⊆ ℝ^m` (`m ≥ 2`) is carried onto a straight segment by a
supported PL move (`exists_straighten`). The arc is a list of points, its free end first
(`arcSet`, `SimpleArc`); two kinds of cone moves shorten it:
* the *pull-back* (`pullBack`): the free end slides back along the last segment;
* the *pivot* (`pivot`): a short last segment at a vertex `z` is turned into the continuation of
  the previous segment beyond `z`, so that the vertex disappears.
Both are cone moves in thin boxes (`boxEquiv`) that meet the arc only in the moved segment.
-/

noncomputable section

open Set Filter Topology Metric

namespace AdmissiblePrescribable.RegNbhd

/-! ### Segments -/

section Segments

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A segment splits at each of its points. -/
theorem segment_union_of_mem {w e p : E} (hp : p ∈ segment ℝ w e) :
    segment ℝ w p ∪ segment ℝ p e = segment ℝ w e := by
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  simp only [segment_eq_image_lineMap]
  ext x
  simp only [mem_union, mem_image]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · refine ⟨u * s, ⟨mul_nonneg hu.1 hs.1, by nlinarith [hu.1, hu.2, hs.1, hs.2]⟩, ?_⟩
      simp only [AffineMap.lineMap_apply_module']
      module
    · refine ⟨s + u * (1 - s), ⟨by nlinarith [hu.1, hu.2, hs.1, hs.2],
        by nlinarith [hu.1, hu.2, hs.1, hs.2]⟩, ?_⟩
      simp only [AffineMap.lineMap_apply_module']
      module
  · rintro ⟨t, ht, rfl⟩
    rcases le_total t s with hts | hts
    · rcases eq_or_lt_of_le hs.1 with hs0 | hs0
      · left
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        have : t = 0 := le_antisymm (hs0 ▸ hts) ht.1
        simp [this, ← hs0]
      · left
        refine ⟨t / s, ⟨div_nonneg ht.1 hs.1, (div_le_one hs0).2 hts⟩, ?_⟩
        simp only [AffineMap.lineMap_apply_module']
        rw [add_sub_cancel_right, smul_smul, div_mul_cancel₀ _ hs0.ne']
    · rcases eq_or_lt_of_le hs.2 with hs1 | hs1
      · right
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        have : t = 1 := le_antisymm ht.2 (hs1 ▸ hts)
        simp [this, hs1]
      · right
        have h1 : 0 < 1 - s := by linarith
        refine ⟨(t - s) / (1 - s), ⟨div_nonneg (by linarith) h1.le,
          (div_le_one h1).2 (by linarith [ht.2])⟩, ?_⟩
        simp only [AffineMap.lineMap_apply_module']
        have : e - (s • (e - w) + w) = (1 - s) • (e - w) := by module
        rw [this, smul_smul, div_mul_cancel₀ _ h1.ne']
        module

end Segments

/-! ### Boxes along a frame -/

variable {n : ℕ}

local notation "E" => Fin (n + 2) → ℝ

/-- The indicator vector of the coordinate `0`. -/
def e0 : E := Pi.single 0 1

/-- Diagonal scaling. -/
def diagEquiv (lam : Fin (n + 2) → ℝ) (hlam : ∀ i, lam i ≠ 0) : E ≃ₗ[ℝ] E :=
  LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (lam i) (hlam i)

/-- The box `z + B (diag lam ([0,2] × [-1,1]^(n+1)))`, as the image of `[-1,1]^(n+2)`. -/
def boxEquiv (z : E) (B : E ≃ₗ[ℝ] E) (lam : Fin (n + 2) → ℝ) (hlam : ∀ i, lam i ≠ 0) :
    E ≃ᴬ[ℝ] E :=
  AffineEquiv.toContinuousAffineEquiv
    (((AffineEquiv.constVAdd ℝ E e0).trans (diagEquiv lam hlam).toAffineEquiv).trans
      (B.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E z)))

theorem boxEquiv_apply (z : E) (B : E ≃ₗ[ℝ] E) (lam : Fin (n + 2) → ℝ) (hlam : ∀ i, lam i ≠ 0)
    (y : E) : boxEquiv z B lam hlam y = z + B (fun i => lam i * (e0 i + y i)) := by
  simp [boxEquiv, diagEquiv, add_comm z]
  rw [← map_add]
  congr 1
  funext i
  simp [LinearEquiv.piCongrRight_apply, mul_add]

theorem e0_apply_zero : (e0 : E) 0 = 1 := by simp [e0]

theorem e0_apply_ne {i : Fin (n + 2)} (hi : i ≠ 0) : (e0 : E) i = 0 := by simp [e0, hi]

/-- The face point `-e₀` lies on the frontier of the cube, as seen from any interior point. -/
theorem cubeGauge_neg_e0 {c : E} (hc : c ∈ openCube (n + 2)) : cubeGauge c (-e0) = 1 :=
  cubeGauge_eq_one_of hc (fun i => by
    by_cases hi : i = 0
    · subst hi; simp [e0]
    · simp [e0_apply_ne hi]) ⟨0, Or.inl (by simp [e0])⟩

theorem boxEquiv_neg_e0 (z : E) (B : E ≃ₗ[ℝ] E) (lam : Fin (n + 2) → ℝ)
    (hlam : ∀ i, lam i ≠ 0) : boxEquiv z B lam hlam (-e0) = z := by
  rw [boxEquiv_apply]
  have : (fun i => lam i * ((e0 : E) i + (-e0 : E) i)) = 0 := by
    funext i
    simp
  rw [this, map_zero, add_zero]

/-- A bound on the part of `B w` outside the first `k` coordinates. -/
theorem norm_apply_le_of_small (B : E ≃ₗ[ℝ] E) {η : ℝ} (hη : 0 ≤ η) {w : E}
    (hw : ∀ i, ‖w i‖ ≤ η) :
    ‖B w‖ ≤ ‖LinearMap.toContinuousLinearMap (B : E →ₗ[ℝ] E)‖ * η :=
  calc ‖B w‖ = ‖LinearMap.toContinuousLinearMap (B : E →ₗ[ℝ] E) w‖ := rfl
    _ ≤ ‖LinearMap.toContinuousLinearMap (B : E →ₗ[ℝ] E)‖ * ‖w‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hη).2 hw) (norm_nonneg _)

/-- Segments are compact. -/
theorem isCompact_segment' (p e : E) : IsCompact (segment ℝ p e) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image (AffineMap.lineMap_continuous)

/-- Splitting a vector into its `0`-th coordinate and the rest. -/
theorem B_split (B : E ≃ₗ[ℝ] E) (w : E) : B w = w 0 • B e0 + B (w - w 0 • e0) := by
  rw [← map_smul, ← map_add]
  congr 1
  abel

theorem rest_small {w : E} {η : ℝ} (hη : 0 ≤ η) (hw : ∀ i, i ≠ 0 → |w i| ≤ η) :
    ∀ i, ‖(w - w 0 • (e0 : E)) i‖ ≤ η := by
  intro i
  by_cases hi : i = 0
  · subst hi
    simp [e0, hη]
  · simp only [Pi.sub_apply, Pi.smul_apply, e0_apply_ne hi, smul_eq_mul, mul_zero, sub_zero,
      Real.norm_eq_abs]
    exact hw i hi

/-- Points of the lineMap from `w`, as `p + t • (e - p)`. -/
theorem lineMap_rebase {w e : E} {s : ℝ} (hs : s ≠ 1) (t : ℝ) :
    AffineMap.lineMap w e t =
      AffineMap.lineMap w e s + ((t - s) / (1 - s)) • (e - AffineMap.lineMap w e s) := by
  have h1 : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  simp only [AffineMap.lineMap_apply_module']
  have : e - (s • (e - w) + w) = (1 - s) • (e - w) := by module
  rw [this, smul_smul, div_mul_cancel₀ _ h1]
  module

/-- **The pull-back move**: the free end `e` of the last segment `[w, e]` slides back to any
point `e'` of the open segment. -/
theorem pullBack {U A' : Set E} (hU : IsOpen U) (hA' : IsCompact A') {w e e' : E} (hwe : w ≠ e)
    (he' : e' ∈ openSegment ℝ w e) (hdisj : ∀ x ∈ A', x ∈ segment ℝ w e → x = w)
    (hsub : segment ℝ w e ⊆ U) :
    ∃ Θ Θ', IsSuppMove U Θ Θ' ∧ Θ '' (A' ∪ segment ℝ w e) = A' ∪ segment ℝ w e' := by
  rw [openSegment_eq_image_lineMap] at he'
  obtain ⟨s0, ⟨hs0, hs1⟩, rfl⟩ := he'
  set p := AffineMap.lineMap w e (s0 / 2) with hp
  set v := e - p with hv
  have hew : e - w ≠ 0 := sub_ne_zero.2 hwe.symm
  have hσ : 0 < 1 - s0 / 2 := by linarith
  have hvv : v = (1 - s0 / 2) • (e - w) := by
    simp only [hv, hp, AffineMap.lineMap_apply_module']
    module
  have hv0 : v ≠ 0 := by
    rw [hvv]
    exact smul_ne_zero hσ.ne' hew
  -- a frame with first vector `v`
  obtain ⟨B, hB⟩ := exists_linearEquiv_castLE (v := ![v]) (by omega)
    (by rw [linearIndependent_unique_iff]; simpa using hv0)
  have hBe0 : B e0 = v := by simpa [e0] using hB 0
  -- the core segment `[p, e]` misses `A'`
  set C := segment ℝ p e
  have hpwe : p ∈ segment ℝ w e := by
    rw [segment_eq_image_lineMap]
    exact ⟨s0 / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hCwe : C ⊆ segment ℝ w e := (convex_segment w e).segment_subset hpwe (right_mem_segment _ _ _)
  have hwC : w ∉ C := by
    intro hw
    change w ∈ segment ℝ p e at hw
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨t, ht, htw⟩ := hw
    simp only [hp, AffineMap.lineMap_apply_module'] at htw
    have : (s0 / 2 + t * (1 - s0 / 2)) • (e - w) = 0 := by
      rw [← sub_eq_zero.2 htw]
      module
    rcases smul_eq_zero.1 this with h | h
    · nlinarith [ht.1, ht.2]
    · exact hew h
  set W := U ∩ A'ᶜ
  have hW : IsOpen W := hU.inter hA'.isClosed.isOpen_compl
  have hCW : C ⊆ W := fun x hx => ⟨hsub (hCwe hx), fun hxA => hwC (hdisj x hxA (hCwe hx) ▸ hx)⟩
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_segment' p e).exists_thickening_subset_open hW hCW
  set nB := ‖LinearMap.toContinuousLinearMap (B : E →ₗ[ℝ] E)‖
  set τ := δ / (4 * (‖v‖ + 1))
  set η := δ / (4 * (nB + 1))
  have hτ : 0 < τ := by positivity
  have hη : 0 < η := by positivity
  have hτv : τ * ‖v‖ ≤ δ / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg v]
  have hηB : nB * η ≤ δ / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg (LinearMap.toContinuousLinearMap (B : E →ₗ[ℝ] E))]
  set lam : E := fun i => if i = 0 then (1 + τ) / 2 else η
  have hlam : ∀ i, lam i ≠ 0 := fun i => by
    by_cases hi : i = 0
    · rw [show lam i = (1 + τ) / 2 by simp [lam, hi]]
      positivity
    · rw [show lam i = η by simp [lam, hi]]
      positivity
  set G := boxEquiv p B lam hlam
  -- every point `G y` of the closed cube is within `δ` of the core
  have hnear : ∀ y : E, (∀ i, -1 ≤ y i ∧ y i ≤ 1) → G y ∈ W := by
    intro y hy
    refine hthick (mem_thickening_iff.2 ?_)
    set wv : E := fun i => lam i * (e0 i + y i)
    have hw0 : 0 ≤ wv 0 ∧ wv 0 ≤ 1 + τ := by
      simp only [wv, lam, e0_apply_zero, ite_true]
      constructor <;> nlinarith [(hy 0).1, (hy 0).2]
    have hwi : ∀ i, i ≠ 0 → |wv i| ≤ η := fun i hi => by
      simp only [wv, lam, ite_eq_right hi, e0_apply_ne hi, zero_add, abs_mul, abs_of_pos hη]
      exact mul_le_of_le_one_right hη.le (abs_le.2 ⟨(hy i).1, (hy i).2⟩)
    refine ⟨p + min (wv 0) 1 • v, ?_, ?_⟩
    · rw [segment_eq_image_lineMap]
      refine ⟨min (wv 0) 1, ⟨le_min hw0.1 zero_le_one, min_le_right _ _⟩, ?_⟩
      simp only [AffineMap.lineMap_apply_module', hv]
      abel
    · have hG : G y = p + (wv 0 • v + B (wv - wv 0 • e0)) := by
        rw [boxEquiv_apply, B_split, hBe0]
      rw [hG, dist_eq_norm]
      have : p + (wv 0 • v + B (wv - wv 0 • e0)) - (p + min (wv 0) 1 • v) =
          (wv 0 - min (wv 0) 1) • v + B (wv - wv 0 • e0) := by
        rw [sub_smul]
        abel
      rw [this]
      calc ‖(wv 0 - min (wv 0) 1) • v + B (wv - wv 0 • e0)‖
          ≤ ‖(wv 0 - min (wv 0) 1) • v‖ + ‖B (wv - wv 0 • e0)‖ := norm_add_le _ _
        _ ≤ τ * ‖v‖ + nB * η := by
          gcongr
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [min_le_left (wv 0) 1])]
            gcongr
            rcases le_total (wv 0) 1 with h | h
            · rw [min_eq_left h]; linarith
            · rw [min_eq_right h]; linarith [hw0.2]
          · exact norm_apply_le_of_small B hη.le (rest_small hη.le hwi)
        _ < δ := by linarith
  -- the cube points of the moved end and of its target
  set c : E := fun i => if i = 0 then 2 / (1 + τ) - 1 else 0
  set s' := (s0 / 2) / (1 - s0 / 2)
  have hs' : 0 < s' ∧ s' < 1 := ⟨by positivity, (div_lt_one hσ).2 (by linarith)⟩
  set c' : E := fun i => if i = 0 then 2 * s' / (1 + τ) - 1 else 0
  have hcube : ∀ {a : ℝ}, 0 < a → a < 1 + τ → (fun i : Fin (n + 2) =>
      if i = 0 then 2 * a / (1 + τ) - 1 else (0 : ℝ)) ∈ openCube (n + 2) := by
    intro a ha ha' i
    beta_reduce
    split_ifs
    · constructor
      · have : 0 < 2 * a / (1 + τ) := by positivity
        linarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
        linarith
    · norm_num
  have hc : c ∈ openCube (n + 2) := by
    have := hcube (a := 1) one_pos (by linarith)
    simpa [c] using this
  have hc' : c' ∈ openCube (n + 2) := hcube hs'.1 (by linarith [hs'.2])
  have hGc : G c = e := by
    rw [boxEquiv_apply]
    have : (fun i => lam i * ((e0 : E) i + c i)) = e0 := by
      funext i
      by_cases hi : i = 0
      · subst hi
        simp only [lam, c, e0_apply_zero, ite_true]
        field_simp
        ring
      · simp [lam, c, hi, e0_apply_ne hi]
    rw [this, hBe0, hv, add_sub_cancel]
  have hGc' : G c' = AffineMap.lineMap w e s0 := by
    rw [boxEquiv_apply]
    have : (fun i => lam i * ((e0 : E) i + c' i)) = s' • e0 := by
      funext i
      by_cases hi : i = 0
      · subst hi
        simp only [lam, c', e0_apply_zero, ite_true, Pi.smul_apply, smul_eq_mul, mul_one]
        field_simp
        ring
      · simp [lam, c', hi, e0_apply_ne hi]
    rw [this, map_smul, hBe0, hvv, smul_smul, hp]
    simp only [AffineMap.lineMap_apply_module', s']
    rw [div_mul_cancel₀ _ hσ.ne']
    module
  -- the rest of the arc misses the open box
  set S := A' ∪ segment ℝ w p
  have hS : ∀ x ∈ S, G.symm x ∉ openCube (n + 2) := by
    intro x hx hy
    set y := G.symm x
    have hxy : G y = x := G.apply_symm_apply x
    rcases hx with hxA | hxs
    · exact (hnear y fun i => ⟨(hy i).1.le, (hy i).2.le⟩).2 (hxy ▸ hxA)
    · -- points of `[w, p]` have negative `0`-th frame coordinate
      rw [segment_symm ℝ w p, segment_eq_image_lineMap] at hxs
      obtain ⟨t, ht, htx⟩ := hxs
      have hwp : w - p = -((s0 / 2) / (1 - s0 / 2)) • v := by
        rw [hvv, smul_smul]
        have : -(s0 / 2 / (1 - s0 / 2)) * (1 - s0 / 2) = -(s0 / 2) := by
          rw [neg_mul, div_mul_cancel₀ _ hσ.ne']
        rw [this, hp]
        simp only [AffineMap.lineMap_apply_module']
        module
      have hx' : x = p + B ((-(t * ((s0 / 2) / (1 - s0 / 2)))) • e0) := by
        rw [← htx, map_smul, hBe0, AffineMap.lineMap_apply_module', hwp, smul_smul]
        module
      rw [← hxy, boxEquiv_apply] at hx'
      have := congrFun (B.injective (add_left_cancel hx')) 0
      simp only [lam, e0_apply_zero, ite_true, Pi.smul_apply, smul_eq_mul, mul_one] at this
      have h0 := (hy 0).1
      have : 0 < (1 + τ) / 2 * (1 + y 0) := by
        have : 0 < 1 + y 0 := by linarith
        positivity
      nlinarith [ht.1, hs0, hσ]
  refine ⟨coneMove G c c', coneMove G c' c, isSuppMove_coneMove G hc hc' fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hx
    exact (hnear y fun i => ⟨hy.1 i, hy.2 i⟩).1
  · have h1 : A' ∪ segment ℝ w e = S ∪ segment ℝ (G c) (G (-e0)) := by
      rw [hGc, boxEquiv_neg_e0, segment_symm ℝ e p, union_assoc, segment_union_of_mem hpwe]
    have hpwe' : p ∈ segment ℝ w (AffineMap.lineMap w e s0) := by
      rw [segment_eq_image_lineMap]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp only [hp, AffineMap.lineMap_apply_module']
      module
    have h2 : A' ∪ segment ℝ w (AffineMap.lineMap w e s0) =
        S ∪ segment ℝ (G c') (G (-e0)) := by
      rw [hGc', boxEquiv_neg_e0, segment_symm ℝ _ p, union_assoc, segment_union_of_mem hpwe']
    rw [h1, h2]
    exact coneMove_image G hc (cubeGauge_neg_e0 hc) S hS

/-- The indicator vector of the coordinate `1`. -/
def e1 : E := Pi.single 1 1

theorem e1_apply_one : (e1 : E) 1 = 1 := by simp [e1]

theorem e1_apply_ne {i : Fin (n + 2)} (hi : i ≠ 1) : (e1 : E) i = 0 := by simp [e1, hi]

theorem e0_apply_one : (e0 : E) 1 = 0 := e0_apply_ne (by simp)

theorem e1_apply_zero : (e1 : E) 0 = 0 := e1_apply_ne (by simp)

theorem B_split₂ (B : E ≃ₗ[ℝ] E) (w : E) :
    B w = w 0 • B e0 + w 1 • B e1 + B (w - w 0 • e0 - w 1 • e1) := by
  rw [← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  abel

theorem rest_small₂ {w : E} {η : ℝ} (hη : 0 ≤ η) (hw : ∀ i, i ≠ 0 → i ≠ 1 → |w i| ≤ η) :
    ∀ i, ‖(w - w 0 • (e0 : E) - w 1 • (e1 : E)) i‖ ≤ η := by
  intro i
  by_cases hi0 : i = 0
  · subst hi0
    simp [e0_apply_zero, e1_apply_zero, hη]
  by_cases hi1 : i = 1
  · subst hi1
    simp [e0_apply_one, e1_apply_one, hη]
  simp only [Pi.sub_apply, Pi.smul_apply, e0_apply_ne hi0, e1_apply_ne hi1, smul_eq_mul,
    mul_zero, sub_zero, Real.norm_eq_abs]
  exact hw i hi0 hi1

/-- **The pivot move.** Let `z ∉ A'` be the end of the segment `[v, z]` attached to `A'`. A
short last segment `[z, c]`, not parallel to `[v, z]`, is turned into a continuation
`[z, z + r (z - v)]` of `[v, z]`. -/
theorem pivot {U A' : Set E} (hU : IsOpen U) (hA' : IsCompact A') {v z : E} (hzA : z ∉ A')
    (hzU : z ∈ U) (hvz : v ≠ z) :
    ∃ δ₀ > 0, ∀ c : E, ‖c - z‖ < δ₀ → LinearIndependent ℝ ![c - z, z - v] →
      ∃ r > (0 : ℝ), ∃ Θ Θ', IsSuppMove U Θ Θ' ∧
        (∀ x ∈ segment ℝ z (z + r • (z - v)), x ∉ A') ∧
        Θ '' (A' ∪ segment ℝ v z ∪ segment ℝ z c) = A' ∪ segment ℝ v (z + r • (z - v)) := by
  set W := U ∩ A'ᶜ
  have hW : IsOpen W := hU.inter hA'.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW z ⟨hzU, hzA⟩
  refine ⟨δ / 8, by positivity, fun c hc hind => ?_⟩
  set a := c - z
  set f := z - v
  have hf : f ≠ 0 := sub_ne_zero.2 hvz.symm
  set r := δ / (8 * (‖f‖ + 1))
  have hr : 0 < r := by positivity
  set b := r • f
  have hb : ‖b‖ < δ / 8 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, div_mul_eq_mul_div,
      div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg f]
  refine ⟨r, hr, ?_⟩
  -- a frame with first vectors `(a + b)/2`, `(a - b)/2`
  have hind' : LinearIndependent ℝ ![(1 / 2 : ℝ) • (a + b), (1 / 2 : ℝ) • (a - b)] := by
    rw [LinearIndependent.pair_iff] at hind ⊢
    intro s t hst
    have h := hind ((s + t) / 2) ((s - t) / 2 * r) (by
      rw [← hst]
      simp only [b]
      module)
    constructor <;> nlinarith [h.1, h.2, hr]
  obtain ⟨B, hB⟩ := exists_linearEquiv_castLE (by omega : 2 ≤ n + 2) hind'
  have hBe0 : B e0 = (1 / 2 : ℝ) • (a + b) := by simpa [e0] using hB 0
  have hBe1 : B e1 = (1 / 2 : ℝ) • (a - b) := by
    have h := hB 1
    have hc1 : Fin.castLE (by omega : 2 ≤ n + 2) (1 : Fin 2) = 1 := Fin.ext (by simp)
    rw [hc1] at h
    simpa [e1] using h
  set nB := ‖LinearMap.toContinuousLinearMap (B : E →ₗ[ℝ] E)‖
  set η := δ / (4 * (nB + 1))
  have hη : 0 < η := by positivity
  have hηB : nB * η ≤ δ / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg (LinearMap.toContinuousLinearMap (B : E →ₗ[ℝ] E))]
  set lam : E := fun i => if i = 0 then 1 else if i = 1 then 2 else η
  have hlam0 : lam 0 = 1 := by simp [lam]
  have hlam1 : lam 1 = 2 := by simp [lam]
  have hlami : ∀ i, i ≠ 0 → i ≠ 1 → lam i = η := fun i h0 h1 => by simp [lam, h0, h1]
  have hlam : ∀ i, lam i ≠ 0 := fun i => by
    by_cases h0 : i = 0
    · rw [h0, hlam0]; norm_num
    by_cases h1 : i = 1
    · rw [h1, hlam1]; norm_num
    rw [hlami i h0 h1]
    exact hη.ne'
  set G := boxEquiv z B lam hlam
  -- the closed box lies in the ball of radius `δ` about `z`
  have hnear : ∀ y : E, (∀ i, -1 ≤ y i ∧ y i ≤ 1) → G y ∈ W := by
    intro y hy
    refine hball (Metric.mem_ball.2 ?_)
    set wv : E := fun i => lam i * (e0 i + y i)
    have hw0 : |wv 0| ≤ 2 := by
      simp only [wv, hlam0, e0_apply_zero, one_mul]
      rw [abs_le]
      constructor <;> linarith [(hy 0).1, (hy 0).2]
    have hw1 : |wv 1| ≤ 2 := by
      simp only [wv, hlam1, e0_apply_one, zero_add, abs_mul]
      rw [abs_two]
      linarith [abs_le.2 ⟨(hy 1).1, (hy 1).2⟩]
    have hwi : ∀ i, i ≠ 0 → i ≠ 1 → |wv i| ≤ η := fun i h0 h1 => by
      simp only [wv, hlami i h0 h1, e0_apply_ne h0, zero_add, abs_mul, abs_of_pos hη]
      exact mul_le_of_le_one_right hη.le (abs_le.2 ⟨(hy i).1, (hy i).2⟩)
    rw [boxEquiv_apply, dist_eq_norm, add_sub_cancel_left, B_split₂, hBe0, hBe1]
    have ha : ‖a‖ < δ / 8 := hc
    calc ‖wv 0 • ((1 / 2 : ℝ) • (a + b)) + wv 1 • ((1 / 2 : ℝ) • (a - b)) +
          B (wv - wv 0 • e0 - wv 1 • e1)‖
        ≤ ‖wv 0 • ((1 / 2 : ℝ) • (a + b))‖ + ‖wv 1 • ((1 / 2 : ℝ) • (a - b))‖ +
          ‖B (wv - wv 0 • e0 - wv 1 • e1)‖ := norm_add₃_le
      _ ≤ 2 * (‖a‖ + ‖b‖) / 2 + 2 * (‖a‖ + ‖b‖) / 2 + nB * η := by
        gcongr
        · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num :
            (0 : ℝ) < 1 / 2)]
          calc |wv 0| * (1 / 2 * ‖a + b‖) ≤ 2 * (1 / 2 * (‖a‖ + ‖b‖)) := by
                gcongr
                exact norm_add_le a b
            _ = 2 * (‖a‖ + ‖b‖) / 2 := by ring
        · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num :
            (0 : ℝ) < 1 / 2)]
          calc |wv 1| * (1 / 2 * ‖a - b‖) ≤ 2 * (1 / 2 * (‖a‖ + ‖b‖)) := by
                gcongr
                exact norm_sub_le a b
            _ = 2 * (‖a‖ + ‖b‖) / 2 := by ring
        · exact norm_apply_le_of_small B hη.le (rest_small₂ hη.le hwi)
      _ < δ := by linarith
  -- cube points of `c`, `z + b`
  set yc : E := fun i => if i = 1 then 1 / 2 else 0
  set yb : E := fun i => if i = 1 then -1 / 2 else 0
  have hyc : yc ∈ openCube (n + 2) := fun i => by
    simp only [yc]
    split_ifs <;> norm_num
  have hyb : yb ∈ openCube (n + 2) := fun i => by
    simp only [yb]
    split_ifs <;> norm_num
  have hGframe : ∀ t : ℝ, G (fun i => if i = 1 then t else 0) =
      z + B e0 + (2 * t) • B e1 := by
    intro t
    rw [boxEquiv_apply, add_assoc, ← map_smul, ← map_add]
    congr 2
    funext i
    by_cases h0 : i = 0
    · subst h0
      simp [hlam0, e0_apply_zero, e1_apply_zero]
    by_cases h1 : i = 1
    · subst h1
      simp [hlam1, e0_apply_one, e1_apply_one]
    · simp [hlami i h0 h1, e0_apply_ne h0, e1_apply_ne h1, h1]
  have hGc : G yc = c := by
    rw [hGframe, hBe0, hBe1]
    simp only [a]
    module
  have hGb : G yb = z + b := by
    rw [hGframe, hBe0, hBe1]
    simp only [a]
    module
  -- the rest of the arc misses the open box
  set S := A' ∪ segment ℝ v z
  have hS : ∀ x ∈ S, G.symm x ∉ openCube (n + 2) := by
    intro x hx hy
    set y := G.symm x
    have hxy : G y = x := G.apply_symm_apply x
    rcases hx with hxA | hxs
    · exact (hnear y fun i => ⟨(hy i).1.le, (hy i).2.le⟩).2 (hxy ▸ hxA)
    · rw [segment_symm ℝ v z, segment_eq_image_lineMap] at hxs
      obtain ⟨t, ht, htx⟩ := hxs
      have hx' : x = z + B ((-(t / r)) • (e0 - e1)) := by
        rw [← htx, map_smul, map_sub, hBe0, hBe1, AffineMap.lineMap_apply_module']
        have : v - z = -(1 / r) • b := by
          simp only [b, smul_smul, one_div, neg_mul, inv_mul_cancel₀ hr.ne', neg_smul, one_smul,
            f, neg_sub]
        rw [this]
        simp only [smul_smul, smul_sub, smul_add]
        field_simp
        module
      rw [← hxy, boxEquiv_apply] at hx'
      have := congrFun (B.injective (add_left_cancel hx')) 0
      simp only [hlam0, e0_apply_zero, e1_apply_zero, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        sub_zero, mul_one, one_mul] at this
      have h0 := (hy 0).1
      have : 0 ≤ t / r := div_nonneg ht.1 hr.le
      linarith
  refine ⟨coneMove G yc yb, coneMove G yb yc, isSuppMove_coneMove G hyc hyb fun x hx => ?_,
    fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hx
    exact (hnear y fun i => ⟨hy.1 i, hy.2 i⟩).1
  · -- the new tail lies in the box, which misses `A'`
    rw [← hGb, ← boxEquiv_neg_e0 z B lam hlam, segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have h1 : AffineMap.lineMap (G (-e0)) (G yb) t = G (AffineMap.lineMap (-e0) yb t) :=
      (AffineMap.apply_lineMap G.toAffineEquiv.toAffineMap _ _ t).symm
    rw [h1]
    refine (hnear _ fun i => ?_).2
    have hmem : AffineMap.lineMap (-e0 : E) yb t ∈ Icc (-1 : E) 1 :=
      (convex_Icc (-1 : E) 1).lineMap_mem
        ⟨fun i => by by_cases hi : i = 0 <;> simp [e0, hi], fun i => by
          by_cases hi : i = 0 <;> simp [e0, hi]⟩
        ⟨fun i => (hyb i).1.le, fun i => (hyb i).2.le⟩ ht
    exact ⟨hmem.1 i, hmem.2 i⟩
  · have hzvb : z ∈ segment ℝ v (z + b) := by
      rw [segment_eq_image_lineMap]
      refine ⟨1 / (1 + r), ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩, ?_⟩
      have h1r : (1 + r) ≠ 0 := by positivity
      have : z + b - v = (1 + r) • (z - v) := by
        simp only [b, f]
        module
      rw [AffineMap.lineMap_apply_module', this, smul_smul, one_div, inv_mul_cancel₀ h1r,
        one_smul]
      abel
    have key := coneMove_image G hyc (cubeGauge_neg_e0 hyc) S hS (c' := yb)
    rw [hGc, boxEquiv_neg_e0, hGb] at key
    rw [show A' ∪ segment ℝ v z ∪ segment ℝ z c = S ∪ segment ℝ c z by
      rw [segment_symm ℝ z c], key, union_assoc, segment_symm ℝ (z + b) z,
      segment_union_of_mem hzvb]

end AdmissiblePrescribable.RegNbhd
