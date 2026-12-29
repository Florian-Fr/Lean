module

public import TopComb.WheelPartitions.Regularized

/-!
# A uniform bound on the intercepts

The maximum even intercept and the maximum odd intercept are adjacent.
The corresponding triangle has mass at most one quarter of the target
total. Thus these intercepts cannot both exceed the scale at which
every triangle has mass strictly larger than that. The regularized
equations make the sums on the diagonals equal.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace TopComb.WheelPartitions.Cobweb

variable {T : Four → Four} {c ε R : ℝ} {r t : Four}

theorem normalization (he : 0 < ε) (hr : Balanced c ε r t) :
    r 0 + r 2 = r 1 + r 3 := by
  apply mul_left_cancel₀ he.ne'
  have h0 : t 0 + t 3 + ε*r 0 = c/2 := hr 0
  have h1 : t 1 + t 0 + ε*r 1 = c/2 := hr 1
  have h2 : t 2 + t 1 + ε*r 2 = c/2 := hr 2
  have h3 : t 3 + t 2 + ε*r 3 = c/2 := hr 3
  linarith

theorem exact_values (hr : Balanced c 0 r t) (ha : Alternating t = 0) (i : Idx) :
    t i = c/4 := by
  have h0 : t 0 + t 3 + 0*r 0 = c/2 := hr 0
  have h1 : t 1 + t 0 + 0*r 1 = c/2 := hr 1
  have h2 : t 2 + t 1 + 0*r 2 = c/2 := hr 2
  unfold Alternating at ha
  fin_cases i <;> norm_num <;> linarith

theorem quarter_bound (he : 0 < ε) (hn : 0 ≤ r) (hr : Balanced c ε r t)
    (ha : Alternating t = 0) (i : Idx)
    (h₀ : r (i+2) ≤ r i) (h₁ : r (i+3) ≤ r (i+1)) : t i ≤ c/4 := by
  have ht : t i + t (i+2) - t (i+1) - t (i+3) = 0 := by
    unfold Alternating at ha
    fin_cases i <;> norm_num <;> linarith
  have h0 := hr i
  rw [(show ∀ j : Idx, j-1=j+3 by decide) i] at h0
  have h1 := hr (i+1)
  have h2 := hr (i+2)
  have h3 := hr (i+3)
  rw [add_sub_cancel_right] at h1
  rw [add_sub_assoc, show (2 : Idx)-1=1 by decide] at h2
  rw [add_sub_assoc, show (3 : Idx)-1=2 by decide] at h3
  have hp : 0 ≤ r i := hn i
  linarith [mul_le_mul_of_nonneg_left h₀ he.le, mul_le_mul_of_nonneg_left h₁ he.le,
    mul_nonneg he.le hp]

theorem bound_regularized (he : 0 < ε) (hm : SectorMonotone T)
    (hR : ∀ i, c/4 < T (fun _ => R) i)
    (hn : 0 ≤ r) (hr : Balanced c ε r (T r)) (ha : Alternating (T r) = 0) :
    r ∈ Icc 0 (fun _ => 2*R) := by
  obtain ⟨i, hi, hj⟩ : ∃ i : Idx, r (i+2) ≤ r i ∧ r (i+3) ≤ r (i+1) := by
    rcases le_total (r 2) (r 0) with h | h <;> rcases le_total (r 3) (r 1) with k | k
    · exact ⟨0,h,k⟩
    · exact ⟨3,k,h⟩
    · exact ⟨1,k,h⟩
    · exact ⟨2,h,k⟩
  have hsmall : r i < R ∨ r (i+1) < R := by
    by_contra! h
    exact (hR i).not_ge ((hm i _ r h.1 h.2).trans (quarter_bound he hn hr ha i hi hj))
  have hsum : r 0 + r 2 ≤ 2*R := by
    have hh := normalization he hr
    rcases hsmall with hs | hs <;> fin_cases i <;> norm_num at * <;> linarith
  have hp (j : Idx) : 0 ≤ r j := hn j
  refine ⟨hn, fun j => ?_⟩
  change r j ≤ 2*R
  have hh := normalization he hr
  fin_cases j <;> norm_num <;> linarith [hp 0, hp 1, hp 2, hp 3]

variable {P : Type*} [TopologicalSpace P] [CompactSpace P] {F : P → Four → Four}

theorem Family.uniform (H : Family F)
    (ht : ∀ x i, ∃ R : ℝ, c/4 < F x (fun _ => R) i) :
    ∃ R : ℝ, ∀ x i, c/4 < F x (fun _ => R) i := by
  let U (R : ℝ) := {x | ∀ i, c/4 < F x (fun _ => R) i}
  have hop (R : ℝ) : IsOpen (U R) := by
    unfold U
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((continuous_apply i).comp (H.cont.comp (Continuous.prodMk_left _)))
  have hmono : Monotone U :=
    fun x y h p hp i => (hp i).trans_le (H.mono p i _ _ h h)
  have hcover : univ ⊆ ⋃ R, U R := by
    intro x _
    choose r hr using ht x
    obtain ⟨i, hi⟩ := Finite.exists_max r
    exact mem_iUnion.mpr ⟨r i, fun j => (hr j).trans_le (H.mono x j _ _ (hi j) (hi j))⟩
  obtain ⟨R, hR⟩ := isCompact_univ.elim_directed_cover U hop hcover hmono.directed_le
  exact ⟨R, fun x => hR (mem_univ x)⟩

end TopComb.WheelPartitions.Cobweb
