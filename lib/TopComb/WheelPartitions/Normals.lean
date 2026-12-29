module

public import TopComb.WheelPartitions.Polygon

/-!
# The wheel as an affine diagram

Supporting functions of distinct sides have different gradients.
The cells cover the plane and their pairwise intersections lie on both
boundaries.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace TopComb.WheelPartitions.Frame

variable {m : ℕ} (F : Frame m)

/-- The normal of each affine function. -/
def normal : Label m → Plane
  | none => 0
  | some none => !₂[0, 1 / F.gap none]
  | some (some i) => !₂[(F.t i + F.t (i.val+1))/F.gap (some i), -1/F.gap (some i)]

theorem score_linear (i : Label m) (p : Plane) :
    F.score i p = ⟪F.normal i, p⟫ + F.score i 0 := by
  rcases i with _ | (_ | i) <;>
    simp [normal, score, gauge, num, PiLp.inner_apply, Fin.sum_univ_two, div_eq_mul_inv] <;> ring

theorem cover : ⋃ i, F.cell i = univ := by
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => F.score i p
  exact mem_iUnion.mpr ⟨i, hi⟩

variable {F}

namespace Valid

variable (h : F.Valid)
include h

theorem increasing {i j : Fin m} (hij : i < j) :
    F.t i + F.t (i.val+1) < F.t j + F.t (j.val+1) :=
  add_lt_add (h.inc _ _ hij j.isLt.le) (h.inc _ _ (Nat.succ_lt_succ hij) j.isLt)

theorem normals : Function.Injective F.normal := by
  intro i j he
  have hx := congrArg (fun a : Plane => a 0) he
  have hy := congrArg (fun a : Plane => a 1) he
  have hp : 0 < 1 / F.gap none := one_div_pos.mpr (h.gap_pos _)
  have hn (k : Fin m) : -1 / F.gap (some k) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (h.gap_pos _)
  rcases i with _ | (_ | i) <;> rcases j with _ | (_ | j)
  all_goals try rfl
  all_goals simp only [normal] at hx hy
  · exact (hp.ne hy).elim
  · exact ((hn j).ne' hy).elim
  · exact (hp.ne' hy).elim
  · exact ((hn j).not_ge (hp.le.trans hy.le)).elim
  · exact ((hn i).ne hy).elim
  · exact ((hn i).not_ge (hp.le.trans hy.ge)).elim
  · change -1 / F.gap (some i) = -1 / F.gap (some j) at hy
    have hd : F.gap (some i) = F.gap (some j) := by
      rw [div_eq_div_iff (h.gap_pos _).ne' (h.gap_pos _).ne'] at hy
      linarith
    change (F.t i + F.t (i.val+1))/F.gap (some i) =
      (F.t j + F.t (j.val+1))/F.gap (some j) at hx
    rw [hd, div_left_inj₀ (h.gap_pos _).ne'] at hx
    rcases lt_trichotomy i j with hl | rfl | hg
    · exact ((h.increasing hl).ne hx).elim
    · rfl
    · exact ((h.increasing hg).ne' hx).elim

theorem boundary {i j : Label m} (hij : i ≠ j) :
    F.cell i ∩ F.cell j ⊆ frontier (F.cell i) := by
  rintro p ⟨hi,hj⟩
  refine ⟨subset_closure hi, fun hp => ?_⟩
  let v := F.normal j - F.normal i
  have hv : v ≠ 0 := sub_ne_zero.mpr (h.normals.ne hij.symm)
  have ht : Tendsto (fun t : ℝ => p + t • v) (𝓝[>] 0) (𝓝 p) := by
    simpa using (show Continuous (fun t : ℝ => p + t • v) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  obtain ⟨t, ht', hmem⟩ :=
    (Eventually.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)
    (ht.eventually (mem_interior_iff_mem_nhds.mp hp))).exists
  have hd := mul_pos (show 0 < t from ht') (real_inner_self_pos.mpr hv)
  have h₁ := (show p + t • v ∈ F.cell i from hmem) j
  have h₂ := hj i
  rw [score_linear F j, score_linear F i, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right] at h₁
  rw [score_linear F i, score_linear F j] at h₂
  have hvv : ⟪v, v⟫ = ⟪F.normal j, v⟫ - ⟪F.normal i, v⟫ := inner_sub_left _ _ _
  rw [hvv] at hd
  linarith

end Valid
end TopComb.WheelPartitions.Frame
