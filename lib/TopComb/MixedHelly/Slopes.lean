module

public import TopComb.MixedHelly.Separation
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Slopes at a point of a planar hull

Averkov and Weismantel, arXiv:1002.0948.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity


variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
  {p : E} {l g : E →ₗ[ℝ] ℝ} {S : Finset X} {c : ℝ}

/-- Slope in coordinates `l,g` relative to `p`. -/
def slope (f : X → E) (p : E) (l g : E →ₗ[ℝ] ℝ) (x : X) : ℝ :=
  g (f x - p) / l (f x - p)

theorem low_slope (hp : p ∈ convexHull ℝ (f '' (S : Set X)))
    (hl : ∀ x ∈ S, l (f x - p) ≠ 0)
    (hn : ∀ x ∈ S, l (f x - p) < 0 → slope f p l g x ≤ c) :
    ∃ x ∈ S, 0 < l (f x - p) ∧ slope f p l g x ≤ c := by
  obtain ⟨z,hz,hz'⟩ := above hp l
  let P := S.filter fun x => 0 < l (f x - p)
  have hz0 : z ∈ P := mem_filter.mpr ⟨hz,lt_of_le_of_ne
    (by rw [map_sub]; exact sub_nonneg.mpr hz') (hl z hz).symm⟩
  obtain ⟨a,ha,hmin⟩ := P.exists_min_image (slope f p l g) ⟨z,hz0⟩
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  refine ⟨a,ha,ha',?_⟩
  by_contra! h
  obtain ⟨t,hct,hta⟩ := exists_between h
  obtain ⟨x,hx,hx'⟩ := below hp (g - t • l)
  have hxe : g (f x - p) ≤ t * l (f x - p) := by
    have h' := sub_nonpos.mpr hx'
    rw [← map_sub,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at h'
    exact sub_nonpos.mp h'
  rcases (hl x hx).lt_or_gt with h | h
  · exact hxe.not_gt ((div_lt_iff_of_neg h).mp ((hn x hx h).trans_lt hct))
  · exact hxe.not_gt ((lt_div_iff₀ h).mp
      (hta.trans_le (hmin x (mem_filter.mpr ⟨hx,h⟩))))

theorem high_slope (hp : p ∈ convexHull ℝ (f '' (S : Set X)))
    (hl : ∀ x ∈ S, l (f x - p) ≠ 0)
    (hn : ∀ x ∈ S, l (f x - p) < 0 → c ≤ slope f p l g x) :
    ∃ x ∈ S, 0 < l (f x - p) ∧ c ≤ slope f p l g x := by
  have h : ∀ x, slope f p l (-g) x = -slope f p l g x := by
    intro x
    simp only [slope,LinearMap.neg_apply,neg_div]
  simpa only [h,neg_le_neg_iff] using low_slope (g := -g) (c := -c) hp hl
    (fun x hx h' => by simpa only [h,neg_le_neg_iff] using hn x hx h')

variable [FiniteDimensional ℝ E]

theorem coordinates (hd : Module.finrank ℝ E = 2) (hl : l ≠ 0) :
    ∃ g : E →ₗ[ℝ] ℝ, ∀ k : E →ₗ[ℝ] ℝ, ∃ a b : ℝ, a • l + b • g = k := by
  have hr : Module.finrank ℝ (Module.Dual ℝ E) = 2 := Subspace.dual_finrank_eq.trans hd
  obtain ⟨g,hg⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (show 1 < Module.finrank ℝ (Module.Dual ℝ E) by omega) hl
  refine ⟨g,fun k => Submodule.mem_span_pair.mp ?_⟩
  have h' := hg.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin,hr])
  rw [show ({l,g} : Set (Module.Dual ℝ E)) = Set.range ![l,g] by
    simp [Matrix.range_cons,Set.pair_comm],h']
  trivial

omit [FiniteDimensional ℝ E] in
theorem slope_triangle [DecidableEq X] (hb : ∀ k : E →ₗ[ℝ] ℝ, ∃ a b : ℝ, a • l + b • g = k)
    {x u v : X} (hx : l (f x - p) < 0) (hu : 0 < l (f u - p)) (hv : 0 < l (f v - p))
    (hs : slope f p l g u ≤ slope f p l g x ∧ slope f p l g x ≤ slope f p l g v) :
    p ∈ convexHull ℝ (f '' (↑({x,u,v} : Finset X) : Set X)) := by
  by_contra hn
  obtain ⟨k,hk⟩ := strict_separator hn
  obtain ⟨a,b,rfl⟩ := hb k
  have h (w) (hw : w ∈ ({x,u,v} : Finset X)) (he : l (f w - p) ≠ 0) :
      0 < (a + b * slope f p l g w) * l (f w - p) := by
    have h' := sub_pos.mpr (hk w hw)
    rw [← map_sub,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      smul_eq_mul,smul_eq_mul] at h'
    rw [slope,add_mul,mul_assoc,div_mul_cancel₀ _ he]
    exact h'
  have hx' := neg_of_mul_pos_left (h x (by simp) hx.ne) hx.le
  rcases le_total 0 b with h0 | h0
  · have hu' := pos_of_mul_pos_left (h u (by simp) hu.ne') hu.le
    linarith [mul_le_mul_of_nonneg_left hs.1 h0]
  · have hv' := pos_of_mul_pos_left (h v (by simp) hv.ne') hv.le
    linarith [mul_le_mul_of_nonpos_left hs.2 h0]

end TopComb.MixedHelly
