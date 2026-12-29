module

public import TopComb.MixedHelly.Depth
public import TopComb.AbstractConvexity.SeparableFractionalHelly
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Fractional and colored Helly theorems

Averkov and Weismantel, arXiv:1002.0948.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity

open Piercing

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Traces of strict halfspaces. -/
def cuts (f : X → E) : Set (Set X) :=
  {H | ∃ l : E →ₗ[ℝ] ℝ, ∃ b : ℝ, H = {x | b < l (f x)}}

theorem separates (f : X → E) : IsSeparatingFamily (geom f) (cuts f) where
  mem_sets := by
    rintro H ⟨l,b,rfl⟩
    exact trace_mem (convex_halfSpace_gt l.isLinear b)
  exists_separating S hs x hx := by
    classical
    have h : f x ∉ convexHull ℝ (f '' (hs.toFinset : Set X)) := by
      rwa [Set.Finite.coe_toFinset,← mem_hull]
    obtain ⟨l,hl⟩ := strict_separator h
    exact ⟨_,⟨l,l (f x),rfl⟩,fun y hy => hl y (hs.mem_toFinset.mpr hy),lt_irrefl (l (f x))⟩

variable [FiniteDimensional ℝ E]

/-- The two opposite sign patterns of a dependence of the normals cannot both occur. -/
theorem dual_dimension (f : X → E) : DualVCDimLE (cuts f) (Module.finrank ℝ E) := by
  rintro ⟨H,hH,h⟩
  choose l b hl using hH
  have hlin : ¬ LinearIndependent ℝ l := fun h => by
    have h' := h.fintype_card_le_finrank
    change _ ≤ Module.finrank ℝ (Module.Dual ℝ E) at h'
    simp [Subspace.dual_finrank_eq] at h'
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hlin
  obtain ⟨x,hx⟩ := h {i | 0 < c i}
  obtain ⟨y,hy⟩ := h {i | c i < 0}
  simp only [hl,Set.mem_ofPred] at hx hy
  have hp (i) (hi : c i ≠ 0) : 0 < c i * l i (f x - f y) := by
    rw [map_sub]
    rcases hi.lt_or_gt with hi | hi
    · exact mul_pos_of_neg_of_neg hi (sub_neg.mpr (lt_of_le_of_lt
        (le_of_not_gt (mt (hx i).mp hi.asymm)) ((hy i).mpr hi)))
    · exact mul_pos hi (sub_pos.mpr (lt_of_le_of_lt
        (le_of_not_gt (mt (hy i).mp hi.asymm)) ((hx i).mpr hi)))
  have hz : 0 < ∑ i, c i * l i (f x - f y) := by
    refine sum_pos' (fun i _ => ?_) ⟨j,mem_univ _,hp j hj⟩
    by_cases he : c i = 0
    · simp [he]
    exact (hp i he).le
  apply hz.ne'
  simpa [LinearMap.sum_apply] using congrArg (fun v : E →ₗ[ℝ] ℝ => v (f x - f y)) hc

variable {f : X → E}

/-- Theorem 1.3 for any trace of finite Helly number. -/
theorem fractional (hh : helly f ≠ ⊤) :
    fractionalHellyNumber (geom f).sets ≤ (Module.finrank ℝ E + 1 : ℕ) := by
  classical
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp hh
  apply (separates f).fractionalHellyNumber_le _ (dual_dimension f)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (radon_le (hellyNumber_le_iff.mp hn.ge))

/-- Theorem 1.4. There are `d+1` colors with `t` sets of each color. -/
theorem colored (hh : helly f ≠ ⊤) {r : ℕ} (hr : 2 ≤ r) :
    ∃ t, HasWeakColorfulHelly (geom f).sets (Module.finrank ℝ E + 1) r t := by
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp hh
  obtain ⟨t,ht⟩ := exists_hasWeakColorfulHelly_of_isSeparatingFamily n
    (Module.finrank ℝ E) (le_trans one_le_two hr)
  exact ⟨t,ht (hellyNumber_le_iff.mp hn.ge) (separates f) (dual_dimension f)⟩

end TopComb.MixedHelly
