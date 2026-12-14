module

public import TopComb.Index.Products.RamosDegree.Chart
public import TopComb.Obstruction.RadialCollar

@[expose] public section

/-!
# Paired facets of a product of balls

The radial collar of a product of upper hemispheres splits into pieces according to the
unique factor of largest norm. Antipodal reflection of that factor pairs the two halves
of the piece. Avoiding intersections of facets and the separating equators makes the
change in Brouwer degree even, as in Lemma 2.3 of arXiv:1902.00935.
-/

noncomputable section

open Set Metric Topology TauCeti
open TopComb.RadialCollar

namespace TopComb.Products.RamosCollar

variable {k : ℕ} (n : Fin k → ℕ)

/-- Negation of one Euclidean factor. -/
def blockFlip (i : Fin k) : DegreeSpace n ≃L[ℝ] DegreeSpace n :=
  ContinuousLinearEquiv.piCongrRight fun j =>
    if j = i then (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv
    else ContinuousLinearEquiv.refl ℝ _

theorem blockFlip_apply (i j : Fin k) (z : DegreeSpace n) :
    blockFlip n i z j = if j = i then -z j else z j := by
  simp only [blockFlip, ContinuousLinearEquiv.piCongrRight_apply]
  split_ifs <;> rfl

theorem blockFlip_eq_update (i : Fin k) (z : DegreeSpace n) :
    blockFlip n i z = Function.update z i (-z i) := by
  funext j
  rw [blockFlip_apply]
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem norm_blockFlip_apply (i j : Fin k) (z : DegreeSpace n) :
    ‖blockFlip n i z j‖ = ‖z j‖ := by rw [blockFlip_apply]; split_ifs <;> simp

theorem norm_blockFlip (i : Fin k) (z : DegreeSpace n) : ‖blockFlip n i z‖ = ‖z‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun j => by
      rw [norm_blockFlip_apply]; exact norm_le_pi_norm z j
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg (blockFlip n i z))).2 fun j => by
      rw [← norm_blockFlip_apply n i j z]; exact norm_le_pi_norm _ j

theorem blockFlip_involutive (i : Fin k) (z : DegreeSpace n) :
    blockFlip n i (blockFlip n i z) = z := by
  funext j
  rw [blockFlip_apply, blockFlip_apply]
  split_ifs <;> simp

theorem retract_blockFlip (i : Fin k) (z : DegreeSpace n) :
    retract (blockFlip n i z) = blockFlip n i (retract z) := by
  simp only [retract, norm_blockFlip, map_smul]

theorem time_blockFlip (i : Fin k) (z : DegreeSpace n) : time (blockFlip n i z) = time z := by
  simp only [time, norm_blockFlip]

/-- The first coordinate of a factor, or zero when the factor has dimension zero. -/
def separator (i : Fin k) : DegreeSpace n →L[ℝ] ℝ :=
  (show DegreeSpace n →ₗ[ℝ] ℝ from
    { toFun := fun z => if h : 0 < n i then z i ⟨0, h⟩ else 0
      map_add' := by intros; split_ifs <;> simp
      map_smul' := by intros; split_ifs <;> simp }).toContinuousLinearMap

theorem separator_apply (i : Fin k) (z : DegreeSpace n) :
    separator n i z = if h : 0 < n i then z i ⟨0, h⟩ else 0 := rfl

theorem separator_blockFlip (i : Fin k) (z : DegreeSpace n) :
    separator n i (blockFlip n i z) = -separator n i z := by
  rw [separator_apply, separator_apply]
  split_ifs <;> simp [blockFlip_apply]

/-- The outward collar piece above the facet of factor `i`. -/
def slab (i : Fin k) : Set (DegreeSpace n) :=
  {z | ‖z‖ < 2 ∧ 1 < ‖z i‖ ∧ ∀ j, j ≠ i → ‖z j‖ < ‖z i‖}

theorem isOpen_slab (i : Fin k) : IsOpen (slab n i) := by
  have hc : ∀ j, Continuous fun z : DegreeSpace n => ‖z j‖ :=
    fun j => continuous_norm.comp (continuous_apply j)
  have h : IsOpen {z : DegreeSpace n | ∀ j, j ≠ i → ‖z j‖ < ‖z i‖} := by
    convert isOpen_iInter_of_finite (fun j : Fin k =>
      isOpen_iInter_of_finite (fun _ : j ≠ i =>
        isOpen_lt (hc j) (hc i))) using 1
    ext z; simp
  exact (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const (continuous_norm.comp (continuous_apply i))).inter h)

theorem slab_subset (i : Fin k) : slab n i ⊆ ball 0 2 :=
  fun _ hz => mem_ball_zero_iff.2 hz.1

theorem slab_disjoint_ball (i : Fin k) : Disjoint (ball 0 1) (slab n i) := by
  refine disjoint_left.2 fun z h1 h2 => ?_
  have := (norm_le_pi_norm z i).trans_lt (mem_ball_zero_iff.1 h1)
  linarith [h2.2.1]

theorem slab_disjoint (i j : Fin k) (hij : i ≠ j) : Disjoint (slab n i) (slab n j) := by
  exact disjoint_left.2 fun z hi hj => (lt_asymm (hi.2.2 j hij.symm) (hj.2.2 i hij))

theorem norm_eq_factor {i : Fin k} {z : DegreeSpace n}
    (hmax : ∀ j, ‖z j‖ ≤ ‖z i‖) : ‖z‖ = ‖z i‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg (z i))).2 hmax) (norm_le_pi_norm z i)

theorem norm_eq_of_mem_slab {i : Fin k} {z : DegreeSpace n} (hz : z ∈ slab n i) :
    ‖z‖ = ‖z i‖ := norm_eq_factor n fun j => by
  by_cases h : j = i
  · subst j; exact le_rfl
  · exact (hz.2.2 j h).le

theorem mem_slab_blockFlip_iff (i j : Fin k) (z : DegreeSpace n) :
    blockFlip n i z ∈ slab n j ↔ z ∈ slab n j := by
  simp only [slab, mem_ofPred_eq, norm_blockFlip, norm_blockFlip_apply]

theorem norm_retract_factor (i : Fin k) (z : DegreeSpace n) :
    ‖retract z i‖ = (max 1 ‖z‖)⁻¹ * ‖z i‖ := by
  change ‖(max 1 ‖z‖)⁻¹ • z i‖ = _
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (le_trans zero_le_one (le_max_left _ _)))]

theorem norm_retract_factor_eq_one {i : Fin k} {z : DegreeSpace n}
    (hz : 1 ≤ ‖z‖) (hi : ‖z i‖ = ‖z‖) : ‖retract z i‖ = 1 := by
  rw [norm_retract_factor, max_eq_right hz, hi, inv_mul_cancel₀ (by linarith : ‖z‖ ≠ 0)]

variable {n}

/-- Avoidance hypotheses for a homotopy on the boundary of a product of balls. -/
structure AvoidsSeparators (H : ℝ → DegreeSpace n → DegreeSpace n) : Prop where
  /-- No zeros on intersections of two equatorial facets. -/
  corner : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : DegreeSpace n, ‖w‖ = 1 →
    ∀ i j, i ≠ j → ‖w i‖ = 1 → ‖w j‖ = 1 → H t w ≠ 0
  /-- No zeros on the separating equator of a facet. -/
  separator : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : DegreeSpace n, ‖w‖ = 1 →
    ∀ i, ‖w i‖ = 1 → separator n i w = 0 → H t w ≠ 0

/-- Every zero lies inside the cell or inside a unique collar piece.
This partitions the boundary contributions in Lemma 2.3 of arXiv:1902.00935. -/
theorem zero_cover {H : ℝ → DegreeSpace n → DegreeSpace n}
    (h0 : ∀ w : DegreeSpace n, ‖w‖ = 1 → H 0 w ≠ 0) (hA : AvoidsSeparators H)
    {z : DegreeSpace n} (hz : z ∈ ball 0 2) (hzero : collarMap H z = 0) :
    z ∈ ball 0 1 ∨ ∃ i, z ∈ slab n i := by
  have hz2 := mem_ball_zero_iff.1 hz
  by_cases hlt : ‖z‖ < 1
  · exact Or.inl (mem_ball_zero_iff.2 hlt)
  have hge : 1 ≤ ‖z‖ := not_lt.1 hlt
  have hgt : 1 < ‖z‖ := by
    rcases hge.lt_or_eq with h | h
    · exact h
    · exact (h0 z h.symm (by simpa [collarMap_eq_zero_time H h.symm.le] using hzero)).elim
  have hex : ∃ i, ‖z i‖ = ‖z‖ := by
    by_contra hn
    push Not at hn
    have hlt' := (pi_norm_lt_iff (zero_lt_one.trans hgt)).2 fun i =>
      lt_of_le_of_ne (norm_le_pi_norm z i) (hn i)
    exact (lt_irrefl ‖z‖) hlt'
  obtain ⟨i, hi⟩ := hex
  refine Or.inr ⟨i, hz2, by rwa [hi], fun j hji => ?_⟩
  have hj := norm_le_pi_norm z j
  rw [← hi] at hj
  rcases hj.lt_or_eq with hj | hj
  · exact hj
  · exact (hA.corner (time z) (time_mem hz2.le) (retract z)
      (norm_retract_of_one_le hge) i j hji.symm
      (norm_retract_factor_eq_one n hge hi)
      (norm_retract_factor_eq_one n hge (hj.trans hi)) hzero).elim

theorem isCompact_zeros_slab {H : ℝ → DegreeSpace n → DegreeSpace n}
    (hH : Continuous fun p : ℝ × DegreeSpace n => H p.1 p.2)
    (h0 : ∀ w : DegreeSpace n, ‖w‖ = 1 → H 0 w ≠ 0)
    (h1 : ∀ w : DegreeSpace n, ‖w‖ = 1 → H 1 w ≠ 0) (hA : AvoidsSeparators H)
    (i : Fin k) : IsCompact {z ∈ slab n i | collarMap H z = 0} := by
  let V : Set (DegreeSpace n) := ball 0 1 ∪ ⋃ j ∈ Finset.univ.erase i, slab n j
  have hV : IsOpen V := isOpen_ball.union (isOpen_biUnion fun j _ => isOpen_slab n j)
  convert (isCompact_zeros_collar hH h1).inter_right hV.isClosed_compl using 1
  ext z
  constructor
  · rintro ⟨hz, hzero⟩
    refine ⟨⟨slab_subset n i hz, hzero⟩, ?_⟩
    rintro (hball | hothers)
    · exact (slab_disjoint_ball n i).ne_of_mem hball hz rfl
    · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hothers
      exact (slab_disjoint n j i (Finset.mem_erase.1 hj).1).ne_of_mem hzj hz rfl
  · rintro ⟨⟨hz, hzero⟩, hnot⟩
    rcases zero_cover h0 hA hz hzero with hball | ⟨j, hj⟩
    · exact (hnot (Or.inl hball)).elim
    · have hji : j = i := by
        by_contra hne
        exact hnot (Or.inr (mem_iUnion₂.2
          ⟨j, Finset.mem_erase.2 ⟨hne, Finset.mem_univ j⟩, hj⟩))
      subst j
      exact ⟨hj, hzero⟩

/-- Each paired collar piece has even degree. This is the facet pairing in the proof of
Lemma 2.3 of arXiv:1902.00935. -/
theorem even_degree_slab {H : ℝ → DegreeSpace n → DegreeSpace n}
    (hH : Continuous fun p : ℝ × DegreeSpace n => H p.1 p.2)
    (h0 : ∀ w : DegreeSpace n, ‖w‖ = 1 → H 0 w ≠ 0)
    (h1 : ∀ w : DegreeSpace n, ‖w‖ = 1 → H 1 w ≠ 0) (hA : AvoidsSeparators H)
    (i : Fin k) (T : DegreeSpace n ≃L[ℝ] DegreeSpace n)
    (heq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : DegreeSpace n, ‖w‖ = 1 → ‖w i‖ = 1 →
      H t (blockFlip n i w) = T (H t w)) :
    Even (brouwerDegree (collarMap H) (slab n i) 0) := by
  let P : Set (DegreeSpace n) := slab n i ∩ {z | 0 < separator n i z}
  let Q : Set (DegreeSpace n) := slab n i ∩ {z | separator n i z < 0}
  have hP : IsOpen P := (isOpen_slab n i).inter
    (isOpen_lt continuous_const (separator n i).continuous)
  have hQ : IsOpen Q := (isOpen_slab n i).inter
    (isOpen_lt (separator n i).continuous continuous_const)
  have hsplit : brouwerDegree (collarMap H) (slab n i) 0 =
      brouwerDegree (collarMap H) P 0 + brouwerDegree (collarMap H) Q 0 := by
    refine brouwerDegree_eq_add (isOpen_slab n i) hP hQ inter_subset_left inter_subset_left
      (continuous_collarMap hH).continuousOn (isCompact_zeros_slab hH h0 h1 hA i)
      (fun z hz hzero => ?_) (fun z hz hz' _ =>
        lt_asymm (show 0 < separator n i z from hz.2)
          (show separator n i z < 0 from hz'.2))
    rcases lt_trichotomy (separator n i z) 0 with hs | hs | hs
    · exact Or.inr ⟨hz, hs⟩
    · exfalso
      have hm := norm_eq_of_mem_slab n hz
      have hge : 1 ≤ ‖z‖ := by rw [hm]; exact hz.2.1.le
      refine hA.separator (time z) (time_mem hz.1.le) (retract z)
        (norm_retract_of_one_le hge) i (norm_retract_factor_eq_one n hge hm.symm) ?_ hzero
      simp [retract, map_smul, hs]
    · exact Or.inl ⟨hz, hs⟩
  have himage : blockFlip n i '' P = Q := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(mem_slab_blockFlip_iff n i i w).2 hw.1, ?_⟩
      change separator n i (blockFlip n i w) < 0
      rw [separator_blockFlip]
      have hp : 0 < separator n i w := hw.2
      linarith
    · rintro ⟨hz, hs⟩
      refine ⟨blockFlip n i z, ⟨(mem_slab_blockFlip_iff n i i z).2 hz, ?_⟩,
        blockFlip_involutive n i z⟩
      change 0 < separator n i (blockFlip n i z)
      change separator n i z < 0 at hs
      rw [separator_blockFlip]; linarith
  have hpair := brouwerDegree_image_of_equivariant_eq (blockFlip n i) T
    (A := collarMap H) (P := P) (fun z hz => by
      have hm := norm_eq_of_mem_slab n hz.1
      have hge : 1 ≤ ‖z‖ := by rw [hm]; exact hz.1.2.1.le
      simp only [collarMap, time_blockFlip, retract_blockFlip]
      exact heq (time z) (time_mem hz.1.1.le) (retract z)
        (norm_retract_of_one_le hge) (norm_retract_factor_eq_one n hge hm.symm))
  rw [himage] at hpair
  rw [hsplit]
  rcases hpair with hpair | hpair <;> rw [hpair]
  · exact ⟨_, rfl⟩
  · exact ⟨0, by ring⟩

/-- A homotopy avoiding the separators changes the degree by an even integer.
This is the collar form of Lemma 2.3 of arXiv:1902.00935. -/
theorem even_degree_difference {H : ℝ → DegreeSpace n → DegreeSpace n}
    (hH : Continuous fun p : ℝ × DegreeSpace n => H p.1 p.2)
    (h0 : ∀ w : DegreeSpace n, ‖w‖ = 1 → H 0 w ≠ 0)
    (h1 : ∀ w : DegreeSpace n, ‖w‖ = 1 → H 1 w ≠ 0) (hA : AvoidsSeparators H)
    (T : Fin k → DegreeSpace n ≃L[ℝ] DegreeSpace n)
    (heq : ∀ i t, t ∈ Icc (0 : ℝ) 1 → ∀ w : DegreeSpace n, ‖w‖ = 1 → ‖w i‖ = 1 →
      H t (blockFlip n i w) = T i (H t w)) :
    Even (brouwerDegree (H 1) (ball 0 1) 0 - brouwerDegree (H 0) (ball 0 1) 0) :=
  even_sub_degrees hH h1 (slab n) (isOpen_slab n) (slab_subset n) (slab_disjoint_ball n)
    (slab_disjoint n) (fun _ hz hzero => zero_cover h0 hA hz hzero)
    (fun i => even_degree_slab hH h0 h1 hA i (T i) (heq i))

end TopComb.Products.RamosCollar
