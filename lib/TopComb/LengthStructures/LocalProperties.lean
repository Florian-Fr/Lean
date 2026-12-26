module

public import TopComb.LengthStructures.FiniteDistance
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local and global properties of maps and subsets of length spaces

A map from a length space that is Lipschitz with constant `C` near each point is Lipschitz with
constant `C` (`lipschitzWith_of_locally`). For an open subset `A` of a length space, the intrinsic
distance of `A` agrees with the distance of the space near each point of `A`, and it is finite if
`A` is connected (`exists_intrinsicEDist_eq_edist`, `intrinsicEDist_ne_top_of_isOpen`). For a convex
subset of a normed space the intrinsic distance is the distance
(`intrinsicEDist_eq_edist_of_convex`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Sections 2.2 and 2.4.
-/

@[expose] public section

open Set Filter TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.LengthStructures

/-! ### Locally Lipschitz maps -/

section Lipschitz

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {f : X → Y} {C : ℝ≥0}

/-- Let `f` be Lipschitz with constant `C` near each point of a continuous curve `γ`. The distance
of the images of the ends of `γ` is at most `C` times the length of `γ`. -/
theorem edist_le_mul_eVariationOn {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hf : ∀ t ∈ Icc a b, ∃ U ∈ 𝓝 (γ t), LipschitzOnWith C f U) :
    edist (f (γ a)) (f (γ b)) ≤ C * eVariationOn γ (Icc a b) := by
  choose! U hU hUf using hf
  -- Divide `[a, b]` into intervals whose images are in sets where `f` is Lipschitz.
  let c : Icc a b → Set (Icc a b) := fun t => interior ((fun s : Icc a b => γ s) ⁻¹' U t)
  have hcont : Continuous fun s : Icc a b => γ s := hγ.domRestrict
  obtain ⟨t, ht0, htmono, ⟨m, hm⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := c) (fun _ => isOpen_interior) fun s _ => mem_iUnion.2 ⟨s, mem_interior_iff_mem_nhds.2 <|
      hcont.continuousAt.preimage_mem_nhds (hU s s.2)⟩
  have hstep (i : ℕ) : edist (f (γ (t i))) (f (γ (t (i + 1)))) ≤
      C * edist (γ (t i)) (γ (t (i + 1))) := by
    obtain ⟨s, hs⟩ := htc i
    have h1 := interior_subset (hs (left_mem_Icc.2 (htmono i.le_succ)))
    have h2 := interior_subset (hs (right_mem_Icc.2 (htmono i.le_succ)))
    exact hUf s s.2 h1 h2
  calc edist (f (γ a)) (f (γ b)) = edist (f (γ (t 0))) (f (γ (t m))) := by
        rw [ht0, hm m le_rfl]
    _ ≤ ∑ i ∈ Finset.range m, edist (f (γ (t i))) (f (γ (t (i + 1)))) :=
        edist_le_range_sum_edist (fun i => f (γ (t i))) m
    _ ≤ ∑ i ∈ Finset.range m, C * edist (γ (t i)) (γ (t (i + 1))) :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = C * ∑ i ∈ Finset.range m, edist (γ (t (i + 1))) (γ (t i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [edist_comm]
    _ ≤ C * eVariationOn γ (Icc a b) :=
        mul_le_mul_right (eVariationOn.sum_le (u := fun i => (t i : ℝ))
          (fun _ _ h => htmono h) fun i => (t i).2) _

/-- A map from a length space that is Lipschitz with constant `C` near each point satisfies
`d(f x, f y) ≤ C d(x, y)` for points at finite distance. -/
theorem edist_le_mul_of_locally [IsLengthSpace X]
    (hf : ∀ x, ∃ U ∈ 𝓝 x, LipschitzOnWith C f U) {x y : X} (hfin : edist x y ≠ ∞) :
    edist (f x) (f y) ≤ C * edist x y := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hδ : ((ε / (C + 1) : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    rw [ENNReal.coe_ne_zero]
    positivity
  obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt (ENNReal.lt_add_right hfin hδ)
  have h := edist_le_mul_eVariationOn zero_le_one hγ.continuousOn fun t _ => hf (γ t)
  rw [hγ.source, hγ.target] at h
  refine (h.trans (mul_le_mul_right hlen.le _)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
  gcongr
  simp

/-- **Locally Lipschitz maps from length spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 2.4.14). A map from a length space that is Lipschitz with constant
`C > 0` near each point is Lipschitz with constant `C`. -/
theorem lipschitzWith_of_locally [IsLengthSpace X] (hC : C ≠ 0)
    (hf : ∀ x, ∃ U ∈ 𝓝 x, LipschitzOnWith C f U) : LipschitzWith C f := by
  intro x y
  rcases eq_or_ne (edist x y) ∞ with h | h
  · rw [h, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hC)]
    exact le_top
  · exact edist_le_mul_of_locally hf h

/-- A map from a length space with finite distances that is Lipschitz with constant `C` near each
point is Lipschitz with constant `C`; here `C = 0` is allowed. -/
theorem lipschitzWith_of_locally' {X : Type*} [PseudoMetricSpace X] [IsLengthSpace X] {f : X → Y}
    (hf : ∀ x, ∃ U ∈ 𝓝 x, LipschitzOnWith C f U) : LipschitzWith C f :=
  fun x y => edist_le_mul_of_locally hf (edist_ne_top x y)

end Lipschitz

/-! ### Open subsets -/

section Open

variable {X : Type*} [PseudoEMetricSpace X] [IsLengthSpace X] {A : Set X}

/-- Let `A` contain the ball of radius `2 r` about a point `p` of a length space. For points of `A`
at distance less than `r` from `p` the intrinsic distance of `A` is the distance of the space. -/
theorem intrinsicEDist_eq_edist_of_eball_subset {p : X} {r : ℝ≥0∞}
    (hr : Metric.eball p (2 * r) ⊆ A) {x y : A} (hx : edist p x < r) (hy : edist p y < r) :
    intrinsicEDist x y = edist x y := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (edist_le_intrinsicEDist x y)
  have hxy : edist (x : X) y < 2 * r := by
    refine (edist_triangle_left (x : X) y p).trans_lt ?_
    rw [two_mul]
    exact ENNReal.add_lt_add hx hy
  -- A curve from `x` to `y` of length less than `2 r` stays in the ball of radius `2 r`.
  obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt
    (lt_min (show edist (x : X) y < c from hc) hxy)
  have hmaps : MapsTo γ (Icc 0 1) A := fun t ht => hr <| by
    have h1 := edist_add_edist_le_eVariationOn (γ := γ) ht
    rw [hγ.source, hγ.target] at h1
    rw [Metric.mem_eball, edist_comm]
    have h2 : 2 * edist p (γ t) < 2 * (2 * r) := by
      calc 2 * edist p (γ t) = edist p (γ t) + edist p (γ t) := two_mul _
        _ ≤ (edist p x + edist (x : X) (γ t)) + (edist p y + edist (y : X) (γ t)) :=
            add_le_add (edist_triangle _ _ _) (edist_triangle _ _ _)
        _ = (edist p x + edist p y) + (edist (x : X) (γ t) + edist (γ t) y) := by
            rw [edist_comm (y : X)]
            ring
        _ < (r + r) + 2 * r := ENNReal.add_lt_add (ENNReal.add_lt_add hx hy)
            (h1.trans_lt (hlen.trans_le (min_le_right _ _)))
        _ = 2 * (2 * r) := by ring
    exact (ENNReal.mul_lt_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2
  obtain ⟨δ, hδ, -, hvar⟩ := exists_isCurveJoining_subtype hγ hmaps
  rw [intrinsicEDist_eq_iInf_isCurveJoining]
  exact (iInf₂_le δ hδ).trans_lt (hvar ▸ hlen.trans_le (min_le_left _ _))

/-- **The intrinsic distance of an open subset** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 2.4.15). Each point of an open subset `A` of a length space has a
neighbourhood in `A` on which the intrinsic distance of `A` is the distance of the space. -/
theorem exists_intrinsicEDist_eq_edist (hA : IsOpen A) (p : A) :
    ∃ r > 0, ∀ x y : A, edist p x < r → edist p y < r → intrinsicEDist x y = edist x y := by
  obtain ⟨r, hr, h⟩ := EMetric.mem_nhds_iff.1 (hA.mem_nhds p.2)
  refine ⟨r / 2, ENNReal.half_pos hr.ne', fun x y hx hy =>
    intrinsicEDist_eq_edist_of_eball_subset (p := (p : X)) ?_ hx hy⟩
  rwa [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- The intrinsic distance of a connected open subset of a length space is finite (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 2.4.15). -/
theorem intrinsicEDist_ne_top_of_isOpen (hA : IsOpen A) (hc : IsPreconnected A) (p q : A) :
    intrinsicEDist p q ≠ ∞ := by
  have := isPreconnected_iff_preconnectedSpace.1 hc
  have hnear (x : A) : ∀ᶠ y in 𝓝 x, intrinsicEDist x y ≠ ∞ := by
    obtain ⟨r, hr, h⟩ := exists_intrinsicEDist_eq_edist hA x
    filter_upwards [Metric.eball_mem_nhds x hr] with y hy
    rw [Metric.mem_eball, edist_comm] at hy
    rw [h x y (by simpa using hr) hy]
    exact (hy.trans_le le_top).ne
  have htrans {x y z : A} (h : intrinsicEDist x y ≠ ∞) (h' : intrinsicEDist y z ≠ ∞) :
      intrinsicEDist x z ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (intrinsicEDist_triangle x y z)
  have hclopen : IsClopen {x : A | intrinsicEDist p x ≠ ∞} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_),
      isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    · filter_upwards [hnear x] with y hy hy'
      exact hx (htrans hy' (by rwa [intrinsicEDist_comm]))
    · filter_upwards [hnear x] with y hy using htrans hx hy
  have h := hclopen.eq_univ ⟨p, by simp⟩
  exact (h ▸ mem_univ q : q ∈ {x : A | intrinsicEDist p x ≠ ∞})

end Open

/-! ### Convex subsets of normed spaces -/

section Convex

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}

/-- A convex subset of a normed space is a geodesic space. -/
theorem isGeodesicSpace_of_convex (hA : Convex ℝ A) : IsGeodesicSpace A := by
  refine ⟨fun x y => ⟨fun t => ⟨AffineMap.lineMap (x : E) y (projIcc (0 : ℝ) 1 zero_le_one t : ℝ),
    hA.lineMap_mem x.2 y.2 (projIcc (0 : ℝ) 1 zero_le_one t).2⟩, ?_, ?_, fun s hs t ht => ?_⟩⟩
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)
  · have h := (isGeodesicSegment_lineMap (V := E) (x : E) y).dist_eq s hs t ht
    simpa only [Subtype.dist_eq, projIcc_of_mem _ hs, projIcc_of_mem _ ht] using h

/-- The intrinsic distance of a convex subset of a normed space is the distance (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 2.2.2). -/
theorem intrinsicEDist_eq_edist_of_convex (hA : Convex ℝ A) (x y : A) :
    intrinsicEDist x y = edist x y :=
  have := isGeodesicSpace_of_convex hA
  (isLengthSpace_iff_edist_eq_intrinsicEDist.1 inferInstance x y).symm

end Convex

end TopComb.LengthStructures
