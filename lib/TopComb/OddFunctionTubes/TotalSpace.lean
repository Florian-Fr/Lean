module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.OddFunctionTubes.SubsetConstructions
public import TopComb.OddFunctionTubes.SubsetGluing

/-!
# The sum of two copies of a vector bundle

Let `Q(y)`, `y ∈ Y`, be a continuous family of projections of a Euclidean space `V` over a compact
set `Y`. The space `TopComb.OddFunctionTubes.totalSpace` of the `(y, u, w)`, `y ∈ Y`, `u` and `w` in
the image of `Q(y)`, is the total space of the sum of two copies of a vector bundle `ν` over `Y`.

* `TopComb.OddFunctionTubes.isCompact_diskBundle`: the disk bundles `{|u|² + |w|² ≤ c}` are compact;
* `TopComb.OddFunctionTubes.exists_ballBundle_subset`: a neighbourhood of the zero section contains
  a ball bundle `{|u|² + |w|² < ρ²}`;
* `TopComb.OddFunctionTubes.swapTotal`, `TopComb.OddFunctionTubes.negTotal`,
  `TopComb.OddFunctionTubes.halfTotal`: the maps `(y, u, w) ↦ (y, w, u)`, `(y, a, b) ↦ (y, a, -b)`
  and `(y, u, w) ↦ (y, (u + w) / 2, (w - u) / 2)`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module

open scoped ContDiff

namespace TopComb.OddFunctionTubes

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Y : Set V} {Q : V → V →L[ℝ] V}

/-- The square `|u|² + |w|²` of the distance to the zero section. -/
def normSqTotal (p : totalSpace Y Q) : ℝ := ‖p.1.2.1‖ ^ 2 + ‖p.1.2.2‖ ^ 2

theorem continuous_normSqTotal : Continuous (normSqTotal : totalSpace Y Q → ℝ) := by
  unfold normSqTotal
  fun_prop

/-- The ball bundle `{|u|² + |w|² < ρ²}`. -/
def ballBundle (Y : Set V) (Q : V → V →L[ℝ] V) (ρ : ℝ) : Set (totalSpace Y Q) :=
  {p | normSqTotal p < ρ ^ 2}

theorem isOpen_ballBundle (ρ : ℝ) : IsOpen (ballBundle Y Q ρ) :=
  isOpen_lt continuous_normSqTotal continuous_const

/-- The zero section. -/
def zeroTotal (y : Y) : totalSpace Y Q := ⟨(y, 0, 0), y.2, map_zero _, map_zero _⟩

theorem continuous_zeroTotal : Continuous (zeroTotal : Y → totalSpace Y Q) := by
  unfold zeroTotal
  fun_prop

theorem zeroTotal_mem_ballBundle (y : Y) {ρ : ℝ} (hρ : 0 < ρ) :
    (zeroTotal y : totalSpace Y Q) ∈ ballBundle Y Q ρ := by
  change ‖(0 : V)‖ ^ 2 + ‖(0 : V)‖ ^ 2 < ρ ^ 2
  rw [norm_zero, zero_pow two_ne_zero, add_zero]
  exact pow_pos hρ 2

/-- **The disk bundles are compact.** -/
theorem isCompact_diskBundle [FiniteDimensional ℝ V] (hY : IsCompact Y) (hQ : ContinuousOn Q Y)
    (c : ℝ) : IsCompact {p : totalSpace Y Q | normSqTotal p ≤ c} := by
  rw [Subtype.isCompact_iff]
  let B := Metric.closedBall (0 : V) (|c| + 1)
  have hB : IsCompact (Y ×ˢ B ×ˢ B) :=
    hY.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let F : V × V × V → V × V × ℝ := fun p =>
    (Q p.1 p.2.1 - p.2.1, Q p.1 p.2.2 - p.2.2, ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2)
  have hF : ContinuousOn F (Y ×ˢ B ×ˢ B) := by
    have h1 : ContinuousOn (fun p : V × V × V => Q p.1) (Y ×ˢ B ×ˢ B) :=
      hQ.comp continuous_fst.continuousOn fun p hp => hp.1
    exact ((h1.clm_apply (by fun_prop)).sub (by fun_prop)).prodMk
      (((h1.clm_apply (by fun_prop)).sub (by fun_prop)).prodMk (by fun_prop))
  have hC : IsClosed ({0} ×ˢ {0} ×ˢ Iic c : Set (V × V × ℝ)) :=
    isClosed_singleton.prod (isClosed_singleton.prod isClosed_Iic)
  have h2 := hB.of_isClosed_subset (hF.preimage_isClosed_of_isClosed hB.isClosed hC)
    inter_subset_left
  convert h2 using 1
  ext p
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h3 : ‖p.1.2.1‖ ^ 2 + ‖p.1.2.2‖ ^ 2 ≤ c := hp
    have h4 := le_abs_self c
    have h5 := abs_nonneg c
    refine ⟨⟨p.2.1, ?_, ?_⟩, sub_eq_zero.2 p.2.2.1, sub_eq_zero.2 p.2.2.2, h3⟩
    · rw [mem_closedBall_zero_iff]
      nlinarith [sq_nonneg ‖p.1.2.2‖, norm_nonneg p.1.2.1]
    · rw [mem_closedBall_zero_iff]
      nlinarith [sq_nonneg ‖p.1.2.1‖, norm_nonneg p.1.2.2]
  · rintro ⟨h3, h4, h5, h6⟩
    exact ⟨⟨p, h3.1, sub_eq_zero.1 h4, sub_eq_zero.1 h5⟩, h6, rfl⟩

/-- **A neighbourhood of the zero section contains a ball bundle.** -/
theorem exists_ballBundle_subset [FiniteDimensional ℝ V] (hY : IsCompact Y) (hQ : ContinuousOn Q Y)
    {O : Set (totalSpace Y Q)} (hO : IsOpen O) (h : ∀ y, zeroTotal y ∈ O) :
    ∃ ρ > 0, ballBundle Y Q ρ ⊆ O := by
  have h1 : IsCompact ({p : totalSpace Y Q | normSqTotal p ≤ 1} \ O) :=
    (isCompact_diskBundle hY hQ 1).diff hO
  rcases ({p : totalSpace Y Q | normSqTotal p ≤ 1} \ O).eq_empty_or_nonempty with h2 | h2
  · refine ⟨1, one_pos, fun p hp => by_contra fun hpO => ?_⟩
    have h3 : p ∈ ({p : totalSpace Y Q | normSqTotal p ≤ 1} \ O) :=
      ⟨(show normSqTotal p < 1 ^ 2 from hp).le.trans_eq (one_pow 2), hpO⟩
    rw [h2] at h3
    exact h3
  · obtain ⟨p, hp, hm⟩ := h1.exists_isMinOn h2 continuous_normSqTotal.continuousOn
    have h3 : 0 < normSqTotal p := by
      by_contra h4
      have h5 : ‖p.1.2.1‖ ^ 2 + ‖p.1.2.2‖ ^ 2 ≤ 0 := not_lt.1 h4
      have h6 : p.1.2.1 = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff]
        nlinarith [sq_nonneg ‖p.1.2.1‖, sq_nonneg ‖p.1.2.2‖]
      have h7 : p.1.2.2 = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff]
        nlinarith [sq_nonneg ‖p.1.2.1‖, sq_nonneg ‖p.1.2.2‖]
      apply hp.2
      have h8 : p = zeroTotal ⟨p.1.1, p.2.1⟩ := Subtype.ext (Prod.ext rfl (Prod.ext h6 h7))
      rw [h8]
      exact h _
    refine ⟨√(normSqTotal p), Real.sqrt_pos.2 h3, fun q hq => by_contra fun hqO => ?_⟩
    have h4 : normSqTotal q < normSqTotal p := by
      have h5 : normSqTotal q < √(normSqTotal p) ^ 2 := hq
      rwa [Real.sq_sqrt h3.le] at h5
    exact (hm ⟨h4.le.trans hp.1, hqO⟩).not_gt h4

/-! ### Fibrewise linear maps -/

/-- The map `(y, u, w) ↦ (y, w, u)`. -/
def swapTotal (p : totalSpace Y Q) : totalSpace Y Q :=
  ⟨(p.1.1, p.1.2.2, p.1.2.1), p.2.1, p.2.2.2, p.2.2.1⟩

theorem normSqTotal_swapTotal (p : totalSpace Y Q) : normSqTotal (swapTotal p) = normSqTotal p :=
  add_comm _ _

/-- The map `(y, a, b) ↦ (y, a, -b)`. -/
def negTotal (p : totalSpace Y Q) : totalSpace Y Q :=
  ⟨(p.1.1, p.1.2.1, -p.1.2.2), p.2.1, p.2.2.1, by rw [map_neg, p.2.2.2]⟩

theorem negTotal_negTotal (p : totalSpace Y Q) : negTotal (negTotal p) = p :=
  Subtype.ext (Prod.ext rfl (Prod.ext rfl (neg_neg _)))

theorem continuous_negTotal : Continuous (negTotal : totalSpace Y Q → totalSpace Y Q) := by
  unfold negTotal
  fun_prop

/-- The map `(y, u, w) ↦ (y, (u + w) / 2, (w - u) / 2)`. -/
def halfTotal (p : totalSpace Y Q) : totalSpace Y Q :=
  ⟨(p.1.1, (1 / 2 : ℝ) • (p.1.2.1 + p.1.2.2), (1 / 2 : ℝ) • (p.1.2.2 - p.1.2.1)), p.2.1,
    by rw [map_smul, map_add, p.2.2.1, p.2.2.2], by rw [map_smul, map_sub, p.2.2.1, p.2.2.2]⟩

/-- The map `(y, a, b) ↦ (y, a - b, a + b)`. -/
def doubleTotal (p : totalSpace Y Q) : totalSpace Y Q :=
  ⟨(p.1.1, p.1.2.1 - p.1.2.2, p.1.2.1 + p.1.2.2), p.2.1,
    by rw [map_sub, p.2.2.1, p.2.2.2], by rw [map_add, p.2.2.1, p.2.2.2]⟩

theorem doubleTotal_halfTotal (p : totalSpace Y Q) : doubleTotal (halfTotal p) = p :=
  Subtype.ext (Prod.ext rfl (Prod.ext
    (show (1 / 2 : ℝ) • (p.1.2.1 + p.1.2.2) - (1 / 2 : ℝ) • (p.1.2.2 - p.1.2.1) = p.1.2.1 by module)
    (show (1 / 2 : ℝ) • (p.1.2.1 + p.1.2.2) + (1 / 2 : ℝ) • (p.1.2.2 - p.1.2.1) = p.1.2.2 by
      module)))

theorem halfTotal_doubleTotal (p : totalSpace Y Q) : halfTotal (doubleTotal p) = p :=
  Subtype.ext (Prod.ext rfl (Prod.ext
    (show (1 / 2 : ℝ) • (p.1.2.1 - p.1.2.2 + (p.1.2.1 + p.1.2.2)) = p.1.2.1 by module)
    (show (1 / 2 : ℝ) • (p.1.2.1 + p.1.2.2 - (p.1.2.1 - p.1.2.2)) = p.1.2.2 by module)))

theorem negTotal_halfTotal (p : totalSpace Y Q) :
    negTotal (halfTotal p) = halfTotal (swapTotal p) :=
  Subtype.ext (Prod.ext rfl (Prod.ext
    (show (1 / 2 : ℝ) • (p.1.2.1 + p.1.2.2) = (1 / 2 : ℝ) • (p.1.2.2 + p.1.2.1) by module)
    (show -((1 / 2 : ℝ) • (p.1.2.2 - p.1.2.1)) = (1 / 2 : ℝ) • (p.1.2.1 - p.1.2.2) by module)))

theorem halfTotal_zeroTotal (y : Y) : halfTotal (zeroTotal y : totalSpace Y Q) = zeroTotal y :=
  Subtype.ext (Prod.ext rfl (Prod.ext
    (show (1 / 2 : ℝ) • ((0 : V) + 0) = 0 by module)
    (show (1 / 2 : ℝ) • ((0 : V) - 0) = 0 by module)))

theorem isSubsetDiffeo_halfTotal : IsSubsetDiffeo (halfTotal : totalSpace Y Q → totalSpace Y Q) univ
    (fun p => (p.1, p.2.1 - p.2.2, p.2.1 + p.2.2)) where
  isOpen := isOpen_univ
  smooth := ⟨fun p => (p.1, (1 / 2 : ℝ) • (p.2.1 + p.2.2), (1 / 2 : ℝ) • (p.2.2 - p.2.1)),
    ContDiff.contDiffOn (by fun_prop), fun _ _ => rfl⟩
  isOpen_image := fun O _ hO => by
    have h1 : halfTotal '' O = (doubleTotal ⁻¹' O : Set (totalSpace Y Q)) :=
      congrFun (image_eq_preimage_of_inverse doubleTotal_halfTotal halfTotal_doubleTotal) O
    rw [h1]
    refine hO.preimage ?_
    unfold doubleTotal
    fun_prop
  left_inv := fun p _ => congrArg Subtype.val (doubleTotal_halfTotal p)
  smooth_inv := ContDiff.contDiffOn (by fun_prop)

end TopComb.OddFunctionTubes
