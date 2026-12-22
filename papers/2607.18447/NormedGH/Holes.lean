module

public import NormedGH.Weak
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Empty balls and finite Gromov–Hausdorff distance

Theorem 3.1 of I. N. Mikhailov and A. A. Tuzhilin (arXiv:2411.13539) follows from
Corollary 3.5 of arXiv:2607.18447 by identifying the supremum of the empty-ball radii
with the extended Hausdorff distance to the ambient space. Example 3.1 of arXiv:2411.13539
uses the unilateral shift on real Hilbert space.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped ENNReal lp

namespace NormedGH

section

variable {X : Type*} [PseudoMetricSpace X]

/-- The supremum of the radii of open balls in the complement of A, as in Theorem 3.1
of arXiv:2411.13539. The supremum of the empty family is zero. -/
def holeRadius (A : Set X) : ℝ≥0∞ :=
  sSup {t | ∃ (x : X) (r : ℝ), 0 < r ∧ Disjoint (ball x r) A ∧ t = ENNReal.ofReal r}

/-- The largest possible empty-ball radius, understood as a supremum, is the extended
Hausdorff distance from the subset to the ambient space. -/
theorem holeRadius_eq_hausdorffEDist (A : Set X) :
    holeRadius A = hausdorffEDist A univ := by
  rw [hausdorffEDist_comm]
  apply le_antisymm
  · refine sSup_le ?_
    rintro t ⟨x, r, -, hd, rfl⟩
    by_contra! h
    obtain ⟨y, hy, hxy⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_univ x) h
    exact disjoint_left.mp hd (mem_ball'.mpr (edist_lt_ofReal.mp hxy)) hy
  · apply hausdorffEDist_le_of_infEDist
    · intro x _
      by_contra! h
      obtain ⟨r, -, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
      refine h₁.not_ge (le_sSup ⟨x, r, ENNReal.ofReal_pos.mp (bot_le.trans_lt h₁), ?_, rfl⟩)
      exact disjoint_left.mpr fun y hy hA ↦
        (h₂.trans_le (infEDist_le_edist_of_mem hA)).not_ge (edist_lt_ofReal.mpr
          (mem_ball'.mp hy)).le
    · intro x _
      rw [infEDist_zero_of_mem (mem_univ x)]
      exact bot_le

/-- A set has bounded empty-ball radii precisely when it is an ε-net for some ε. -/
theorem holes_finite_iff_net (A : Set X) :
    holeRadius A ≠ ⊤ ↔ ∃ ε > 0, ∀ x : X, ∃ y ∈ A, dist x y ≤ ε := by
  rw [holeRadius_eq_hausdorffEDist, hausdorffEDist_comm]
  constructor
  · intro h
    set H := hausdorffEDist univ A
    have hH : H + 1 ≠ ⊤ := by simp [h, H]
    refine ⟨(H + 1).toReal, ENNReal.toReal_pos (by simp) hH, fun x ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_univ x)
      (ENNReal.lt_add_right h one_ne_zero)
    rw [edist_dist] at hxy
    exact ⟨y, hy, (ENNReal.ofReal_le_iff_le_toReal hH).mp hxy.le⟩
  · rintro ⟨ε, -, h⟩
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ε)) ?_
    refine hausdorffEDist_le_of_mem_edist (fun x _ ↦ ?_) fun x _ ↦ ⟨x, mem_univ _, by simp⟩
    obtain ⟨y, hy, hxy⟩ := h x
    refine ⟨y, hy, ?_⟩
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hxy

end

/-- Theorem 3.1 of arXiv:2411.13539, extended to finite-dimensional real normed spaces by
Corollary 3.5 of arXiv:2607.18447. The extended distances also handle the empty subset. -/
theorem finite_gh_iff_bounded_holes {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : Set V) :
    correspondenceEGHDist V A ≠ ⊤ ↔ holeRadius A ≠ ⊤ := by
  rw [correspondenceEGHDist_comm, holeRadius_eq_hausdorffEDist]
  exact (corollary_3_5 A).2.symm

/-- **Theorem 3.1 of arXiv:2411.13539**, for a nonempty subset of Euclidean space. -/
theorem mikhailov_tuzhilin_theorem_3_1 {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (_hA : A.Nonempty) :
    correspondenceEGHDist (EuclideanSpace ℝ (Fin n)) A < ⊤ ↔ holeRadius A < ⊤ := by
  simp only [lt_top_iff_ne_top, finite_gh_iff_bounded_holes]

/-- The unilateral right shift on the real sequence Hilbert space. -/
def hilbertShift (x : ℓ²(ℕ, ℝ)) : ℓ²(ℕ, ℝ) :=
  ⟨fun i ↦ Nat.casesOn (motive := fun _ ↦ ℝ) i 0 x, by
    apply memℓp_gen
    apply (summable_nat_add_iff 1).mp
    exact (lp.hasSum_norm (by norm_num) x).summable⟩

/-- Inserting a zero preserves distances by splitting off the initial term of the series. -/
theorem isometry_hilbertShift : Isometry hilbertShift := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne').mp
  rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp,
    (lp.hasSum_norm hp (hilbertShift x - hilbertShift y)).summable.tsum_eq_zero_add]
  have hz : (hilbertShift x - hilbertShift y) 0 = 0 := sub_self (0 : ℝ)
  rw [hz, norm_zero, Real.zero_rpow hp.ne', zero_add]
  rfl

/-- Deleting the first coordinate provides a preimage of each point in the hyperplane. -/
theorem range_hilbertShift : range hilbertShift = {x : ℓ²(ℕ, ℝ) | x 0 = 0} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro hx
    have hm : Memℓp (fun i : ℕ ↦ x (i + 1)) 2 :=
      memℓp_gen ((summable_nat_add_iff 1).mpr (lp.hasSum_norm (by norm_num) x).summable)
    refine ⟨⟨_, hm⟩, lp.ext ?_⟩
    funext i
    cases i with
    | zero => exact (show x 0 = 0 from hx).symm
    | succ i => rfl

/-- **Example 3.1 of arXiv:2411.13539**. The coordinate hyperplane in real ℓ² is isometric
to the ambient space and fails to be an ε-net for every positive ε. Use a point at distance
ε + 1 from the hyperplane to handle even the weak inequality in the net condition. -/
theorem mikhailov_tuzhilin_example_3_1 :
    let A := {x : ℓ²(ℕ, ℝ) | x 0 = 0}
    Nonempty (ℓ²(ℕ, ℝ) ≃ᵢ ↥A) ∧ ∀ ε > 0, ∃ x : ℓ²(ℕ, ℝ), ∀ y ∈ A, ε < dist x y := by
  intro A
  constructor
  · rw [show A = range hilbertShift from range_hilbertShift.symm]
    exact ⟨isometry_hilbertShift.isometryEquivOnRange⟩
  · intro ε hε
    let v : ℓ²(ℕ, ℝ) := lp.single 2 0 (ε + 1)
    refine ⟨v, fun y hy ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_lt_of_le ?_ (lp.norm_apply_le_norm (by norm_num) (v - y) 0)
    rw [lp.coeFn_sub, Pi.sub_apply, show y 0 = 0 from hy, sub_zero,
      show v 0 = ε + 1 from lp.single_apply_self .., Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact lt_add_one ε

/-- Thus in infinite dimension the GH distance can vanish while the empty-ball radii
are unbounded. -/
theorem shift_range_unbounded_holes :
    let A := {x : ℓ²(ℕ, ℝ) | x 0 = 0}
    correspondenceEGHDist ℓ²(ℕ, ℝ) A = 0 ∧ holeRadius A = ⊤ := by
  intro A
  constructor
  · apply le_antisymm _ bot_le
    have h := TopComb.correspondenceEGHDist_le_hausdorffEDist_range isometry_hilbertShift
      (isometry_subtype_coe (s := A))
    rwa [Subtype.range_coe, range_hilbertShift, hausdorffEDist_self] at h
  · by_contra h
    obtain ⟨ε, hε, hnet⟩ := (holes_finite_iff_net A).mp h
    obtain ⟨v, hv⟩ := mikhailov_tuzhilin_example_3_1.2 ε hε
    obtain ⟨y, hy, hdist⟩ := hnet v
    exact (hv y hy).not_ge hdist

end NormedGH
