module

public import Mathlib.Analysis.Convex.Independent
public import TopComb.Convex.GeneralPositionBisection
public import TopComb.ConvexPosition.InteriorPoints
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TopComb.Convex.GenericConfigurations
import TopComb.OrderTypes.ConvexPosition

/-!
# Sets of points in `ℝ^d` without large convex independent subsets

Let `p i` be finitely many points of `ℝ^(d+1)` in general position whose vertical projections to
`ℝ^d` are also in general position. Every point `p i` is replaced by the two points `p i - v` and
`p i + v`, where `v` is a short and almost vertical vector, and then all points are moved a little.
If a set `Y` of the resulting points is convex independent, then the points `p i` for which at least
one of the two points belongs to `Y` are convex independent, and the projections of the points `p i`
for which both points belong to `Y` are convex independent as well. So the largest size of a convex
independent subset grows at most by the largest size for the projection.

This is applied to the vectors `v = (ε^d, ε^(d-1), …, ε)`, for which also the projections to the
first `j` coordinates are short and almost vertical. After `m` steps there are `2^m` points in
`ℝ^d`, and no more than `2 (m + 1)^(d - 1)` of them are convex independent.

## Main results

* `TopComb.ConvexPosition.exists_card_eq_two_pow_forall_card_le`: **the construction of Károlyi and
  Valtr**. For `d ≥ 1` and every `m` there are `2^m` points in general position in `ℝ^d` such that
  every convex independent subset has at most `2 (m + 1)^(d - 1)` points.
* `TopComb.ConvexPosition.two_rpow_le_of_forall_exists_convexIndependent`: for `d ≥ 2` and `k ≥ 2`,
  if all sets of at least `N` points in general position in `ℝ^d` contain `k` convex independent
  points, then `N ≥ 2^(k^(1/(d-1)) / 6)`.

## References

* Gy. Károlyi, P. Valtr, *Point configurations in d-space without large subsets in convex position*,
  Discrete Comput. Geom. 30 (2003), 277–286.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.1.
-/

public section

noncomputable section

open Finset Filter Module
open scoped Topology

namespace TopComb.ConvexPosition

open TopComb.BorsukUlam

variable {d : ℕ} {ι : Type*}

/-- The sign of one of the two points that replace a point: `1` for `true` and `-1` for `false`. -/
private def sgn (b : Bool) : ℝ := if b then 1 else -1

private theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

/-- The upward unit vector. -/
private abbrev up (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  EuclideanSpace.single (Fin.last d) (1 : ℝ)

private theorem dropLast_up : dropLast d (up d) = 0 := by
  ext i
  simp [dropLast, up, Fin.castSucc_ne_last]

/-- If a point of a family lies in the convex hull of other points, the family is not convex
independent. -/
private theorem not_convexIndependent {κ E : Type*} [AddCommGroup E] [Module ℝ E] {q : κ → E}
    {Y : Finset κ} {a : κ} (ha : a ∈ Y) {S : Set κ} (hS : S ⊆ Y) (haS : a ∉ S)
    (h : q a ∈ convexHull ℝ (q '' S)) : ¬ ConvexIndependent ℝ fun i : Y => q i := fun hc => by
  have h1 := hc {i | (i : κ) ∈ S} ⟨a, ha⟩ (convexHull_mono (fun z hz => by
    obtain ⟨j, hj, rfl⟩ := hz
    exact ⟨⟨j, hS hj⟩, hj, rfl⟩) h)
  exact haS h1

/-- If `p i` is not a vertex of the convex hull of points `p j` that have successors in `Y`, then
`Y` is not convex independent. -/
private theorem eventually_of_mem_convexHull (hd : 1 ≤ d) [Finite ι]
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : EuclideanSpace.InGeneralPosition p)
    {α : Type*} {l : Filter α} {q : α → ι × Bool → EuclideanSpace ℝ (Fin d)}
    (hq : ∀ i, Tendsto (fun a => q a i) l (𝓝 (p i.1))) {Y : Finset (ι × Bool)} {S : Finset ι}
    (hS : ∀ j ∈ S, ∃ b, (j, b) ∈ Y) {i : ι} (hi : ∃ b, (i, b) ∈ Y) (hiS : i ∉ S)
    (h : p i ∈ convexHull ℝ (p '' S)) :
    ∀ᶠ a in l, ¬ ConvexIndependent ℝ fun y : Y => q a y := by
  have h1 := mem_interior_of_inGeneralPosition hd hp hiS h
  obtain ⟨b, hb⟩ := hi
  choose f hf using hS
  have h2 : Set.range (fun j : S => p j) = p '' S := by
    ext z
    simp
  rw [← h2] at h1
  filter_upwards [eventually_mem_interior_of_tendsto
    (z := fun a (j : S) => q a (j, f j j.2)) (fun j => hq _) (hq (i, b)) h1] with a ha
  refine not_convexIndependent hb (S := Set.range fun j : S => ((j : ι), f j j.2)) ?_ ?_ ?_
  · rintro _ ⟨j, rfl⟩
    exact hf j j.2
  · rintro ⟨j, hj⟩
    have h3 : (j : ι) = i := congrArg Prod.fst hj
    exact hiS (h3 ▸ j.2)
  · rw [← Set.range_comp]
    exact interior_subset ha

/-- The points `p i` and `p j`, `j ∈ S`. -/
private def withPoint {E : Type*} (p : ι → E) (S : Finset ι) (i : ι) (o : Option S) : E :=
  o.elim (p i) fun j => p j

/-- If the projection of `p i` lies in the convex hull of the projections of the points `p j`,
`j ∈ S`, then `p i` lies in the convex hull of these points, or the points slightly above or
slightly below `p i` are interior points of the convex hull of `p i` and these points. -/
private theorem exists_interior_vertical (hd : 1 ≤ d)
    {p : ι → EuclideanSpace ℝ (Fin (d + 1))}
    (hp' : EuclideanSpace.InGeneralPosition fun i => dropLast d (p i)) {S : Finset ι} {i : ι}
    (hiS : i ∉ S) (h : dropLast d (p i) ∈ convexHull ℝ ((fun i => dropLast d (p i)) '' S)) :
    p i ∈ convexHull ℝ (p '' S) ∨ ∃ (b : Bool) (ρ : ℝ), 0 < ρ ∧
      p i + (sgn b * ρ) • up d ∈ interior (convexHull ℝ (Set.range (withPoint p S i))) := by
  have hint := mem_interior_of_inGeneralPosition hd hp' hiS h
  have himg : dropLast d '' convexHull ℝ (p '' S) =
      convexHull ℝ ((fun i => dropLast d (p i)) '' S) := by
    have h1 := (dropLast d).toLinearMap.image_convexHull (p '' S)
    rw [Set.image_image] at h1
    exact h1
  -- a point of the convex hull on the vertical line through `p i`
  rw [← himg] at h
  obtain ⟨z, hz, hzi⟩ := h
  rcases eq_or_ne (z (Fin.last d)) (p i (Fin.last d)) with hτ | hτ
  · left
    have h1 : z = p i := by
      ext k
      refine Fin.lastCases hτ (fun k => ?_) k
      exact congrArg (fun v => v k) hzi
    exact h1 ▸ hz
  right
  have hv : p i ∈ convexHull ℝ (Set.range (withPoint p S i)) :=
    subset_convexHull ℝ _ ⟨none, rfl⟩
  have hSv : convexHull ℝ (p '' S) ⊆ convexHull ℝ (Set.range (withPoint p S i)) :=
    convexHull_mono (by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨some ⟨j, hj⟩, rfl⟩)
  have hint' := interior_mono (himg ▸ Set.image_mono hSv) hint
  have h1 : ∀ r : ℝ, dropLast d (p i + r • up d) = dropLast d (p i) := fun r => by
    rw [map_add, map_smul, dropLast_up, smul_zero, add_zero]
  have h2 : ∀ r : ℝ, (p i + r • up d) (Fin.last d) = p i (Fin.last d) + r := fun r => by simp
  have hT := convex_convexHull ℝ (Set.range (withPoint p S i))
  rcases hτ.lt_or_gt with h3 | h3
  · refine ⟨false, (p i (Fin.last d) - z (Fin.last d)) / 2, by linarith, ?_⟩
    exact mem_interior_of_dropLast hT hv (hSv hz) (h1 _).symm (hzi.trans (h1 _).symm)
      (by rw [h2, sgn, ite_eq_right Bool.false_ne_true]; linarith)
      (by rw [h2, sgn, ite_eq_right Bool.false_ne_true]; linarith) (by rwa [h1])
  · refine ⟨true, (z (Fin.last d) - p i (Fin.last d)) / 2, by linarith, ?_⟩
    exact mem_interior_of_dropLast hT (hSv hz) hv (hzi.trans (h1 _).symm) (h1 _).symm
      (by rw [h2, sgn, ite_eq_left rfl]; linarith)
      (by rw [h2, sgn, ite_eq_left rfl]; linarith) (by rwa [h1])

/-- The configuration of the points `p i + s w` and `p i - s w`. -/
private def doubled {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ι → E) (s : ℝ) (w : E)
    (y : ι × Bool) : E := p y.1 + (sgn y.2 * s) • w

private theorem tendsto_doubled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ι → E}
    {s : ℝ → ℝ} {w : ℝ → E} {w₀ : E} {l : Filter ℝ} (hs : Tendsto s l (𝓝 0))
    (hw : Tendsto w l (𝓝 w₀)) (y : ι × Bool) :
    Tendsto (fun t => doubled p (s t) (w t) y) l (𝓝 (p y.1)) := by
  have h1 := ((hs.const_mul (sgn y.2)).smul hw).const_add (p y.1)
  rwa [mul_zero, zero_smul, add_zero] at h1

/-- The point `p i ± s w` is an interior point of the convex hull of `p i ∓ s w` and the points
`p j ± s w`, `j ∈ S`, for small `s` and almost vertical `w`. -/
private theorem eventually_doubled_mem_interior {p : ι → EuclideanSpace ℝ (Fin (d + 1))}
    {s : ℝ → ℝ} {w : ℝ → EuclideanSpace ℝ (Fin (d + 1))} {l : Filter ℝ} (hs0 : ∀ᶠ t in l, 0 < s t)
    (hs : Tendsto s l (𝓝 0)) (hw : Tendsto w l (𝓝 (up d))) {S : Finset ι} {i : ι} {b : Bool}
    {ρ : ℝ} (hρ : 0 < ρ)
    (h : p i + (sgn b * ρ) • up d ∈ interior (convexHull ℝ (Set.range (withPoint p S i)))) :
    ∀ᶠ t in l, doubled p (s t) (w t) (i, b) ∈ interior (convexHull ℝ
      (Set.range fun o : Option S => doubled p (s t) (w t)
        (o.elim (i, !b) fun j => ((j : ι), b)))) := by
  have h1 : ∀ᶠ t in l, doubled p (s t) (w t) (i, !b) + (sgn b * ρ) • w t ∈
      interior (convexHull ℝ (Set.range fun o : Option S => doubled p (s t) (w t)
        (o.elim (i, !b) fun j => ((j : ι), b)))) := by
    refine eventually_mem_interior_of_tendsto (z₀ := withPoint p S i) (fun o => ?_)
      ((tendsto_doubled hs hw (i, !b)).add (hw.const_smul (sgn b * ρ))) h
    cases o
    · exact tendsto_doubled hs hw (i, !b)
    · exact tendsto_doubled hs hw _
  have h2 : ∀ᶠ t in l, 2 * s t < ρ := by
    have h3 := hs.const_mul 2
    rw [mul_zero] at h3
    exact h3.eventually_lt_const hρ
  filter_upwards [h1, h2, hs0] with t ht1 ht2 ht0
  have h4 := (convex_convexHull ℝ (Set.range fun o : Option S => doubled p (s t) (w t)
      (o.elim (i, !b) fun j => ((j : ι), b)))).add_smul_mem_interior
    (subset_convexHull ℝ _ ⟨none, rfl⟩) ht1 (t := 2 * s t / ρ)
    ⟨by positivity, (div_le_one hρ).2 ht2.le⟩
  have h5 : doubled p (s t) (w t) (i, b) =
      doubled p (s t) (w t) (i, !b) + (2 * s t / ρ) • (sgn b * ρ) • w t := by
    simp only [doubled]
    rw [sgn_not, smul_smul, add_assoc, ← add_smul]
    congr 2
    field_simp
    ring
  rw [h5]
  exact h4

/-- If the projection of `p i` is not a vertex of the convex hull of the projections of points
`p j`, and if for `i` and all these `j` both successors belong to `Y`, then `Y` is not convex
independent. -/
private theorem eventually_of_dropLast_mem_convexHull (hd : 1 ≤ d) [Finite ι]
    {p : ι → EuclideanSpace ℝ (Fin (d + 1))} (hp : EuclideanSpace.InGeneralPosition p)
    (hp' : EuclideanSpace.InGeneralPosition fun i => dropLast d (p i))
    {s : ℝ → ℝ} {w : ℝ → EuclideanSpace ℝ (Fin (d + 1))} {l : Filter ℝ} (hs0 : ∀ᶠ t in l, 0 < s t)
    (hs : Tendsto s l (𝓝 0)) (hw : Tendsto w l (𝓝 (up d))) {Y : Finset (ι × Bool)} {S : Finset ι}
    (hS : ∀ j ∈ S, ∀ b, (j, b) ∈ Y) {i : ι} (hi : ∀ b, (i, b) ∈ Y) (hiS : i ∉ S)
    (h : dropLast d (p i) ∈ convexHull ℝ ((fun i => dropLast d (p i)) '' S)) :
    ∀ᶠ t in l, ∀ᶠ q in 𝓝 (doubled p (s t) (w t)), ¬ ConvexIndependent ℝ fun y : Y => q y := by
  rcases exists_interior_vertical hd hp' hiS h with hz | ⟨b, ρ, hρ, hy⟩
  · have h1 := eventually_of_mem_convexHull (l := 𝓝 fun y : ι × Bool => p y.1) (q := fun q => q)
      (by omega) hp (fun y => (continuous_apply y).continuousAt) (fun j hj => ⟨true, hS j hj true⟩)
      ⟨true, hi true⟩ hiS hz
    exact (tendsto_pi_nhds.2 fun y => tendsto_doubled hs hw y).eventually
      (eventually_eventually_nhds.2 h1)
  filter_upwards [eventually_doubled_mem_interior hs0 hs hw hρ hy] with t ht
  filter_upwards [eventually_mem_interior_of_tendsto
    (z := fun (q : ι × Bool → EuclideanSpace ℝ (Fin (d + 1))) (o : Option S) =>
      q (o.elim (i, !b) fun j => ((j : ι), b))) (x := fun q => q (i, b))
    (fun o => (continuous_apply _).continuousAt) (continuous_apply (i, b)).continuousAt ht]
    with q hq
  refine not_convexIndependent (hi b)
    (S := Set.range fun o : Option S => o.elim (i, !b) fun j => ((j : ι), b)) ?_ ?_ ?_
  · rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact hi _
    | some j => exact hS _ j.2 b
  · rintro ⟨o, ho⟩
    cases o with
    | none => exact absurd (congrArg Prod.snd ho) (by simp)
    | some j =>
      have h3 : (j : ι) = i := congrArg Prod.fst ho
      exact hiS (h3 ▸ j.2)
  · rw [← Set.range_comp]
    exact interior_subset hq

/-- A family is convex independent on `Y` if no member lies in the convex hull of the others. -/
private theorem convexIndependent_coe_iff {κ E : Type*} [AddCommGroup E] [Module ℝ E] {q : κ → E}
    {Y : Finset κ} [DecidableEq κ] : (ConvexIndependent ℝ fun i : Y => q i) ↔
      ∀ i ∈ Y, q i ∉ convexHull ℝ (q '' (Y.erase i : Finset κ)) := by
  refine ⟨fun h i hi hc => ?_, fun h => ?_⟩
  · exact not_convexIndependent hi (coe_subset.2 (erase_subset i Y)) (by simp) hc h
  · refine convexIndependent_iff_notMem_convexHull_sdiff.2 fun i S hi => h i i.2 ?_
    refine convexHull_mono ?_ hi
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, mem_coe.2 (mem_erase.2 ⟨fun h => hj.2 (Subtype.ext h), j.2⟩), rfl⟩

open scoped Classical in
/-- **The doubling step.** Let `p i` be points in general position in `ℝ^(d+1)`, `d ≥ 1`, with
projections in general position in `ℝ^d`. Let every point `p i` be replaced by `p i ± s w` with a
small number `s` and an almost vertical vector `w`, and then move all points a little. If a set `Y`
of the resulting points is convex independent, then the points `p i` for which at least one of the
two points belongs to `Y` are convex independent, and so are the projections of the points `p i` for
which both points belong to `Y`. -/
private theorem eventually_convexIndependent_of_doubled (hd : 1 ≤ d) [Finite ι]
    {p : ι → EuclideanSpace ℝ (Fin (d + 1))} (hp : EuclideanSpace.InGeneralPosition p)
    (hp' : EuclideanSpace.InGeneralPosition fun i => dropLast d (p i))
    {s : ℝ → ℝ} {w : ℝ → EuclideanSpace ℝ (Fin (d + 1))} {l : Filter ℝ} (hs0 : ∀ᶠ t in l, 0 < s t)
    (hs : Tendsto s l (𝓝 0)) (hw : Tendsto w l (𝓝 (up d))) (Y : Finset (ι × Bool)) :
    ∀ᶠ t in l, ∀ᶠ q in 𝓝 (doubled p (s t) (w t)), (ConvexIndependent ℝ fun y : Y => q y) →
      (ConvexIndependent ℝ fun i : (Y.image Prod.fst : Finset ι) => p i) ∧
        ConvexIndependent ℝ fun i : ({i ∈ Y.image Prod.fst | ∀ b, (i, b) ∈ Y} : Finset ι) =>
          dropLast d (p i) := by
  have h1 : ∀ i ∈ Y.image Prod.fst, p i ∈ convexHull ℝ (p '' ((Y.image Prod.fst).erase i :
      Finset ι)) → ∀ᶠ t in l, ∀ᶠ q in 𝓝 (doubled p (s t) (w t)),
        ¬ ConvexIndependent ℝ fun y : Y => q y := fun i hi h => by
    have hY : ∀ j ∈ Y.image Prod.fst, ∃ b, (j, b) ∈ Y := fun j hj => by
      obtain ⟨⟨_, b⟩, hy, rfl⟩ := mem_image.1 hj
      exact ⟨b, hy⟩
    have h1 := eventually_of_mem_convexHull (l := 𝓝 fun y : ι × Bool => p y.1) (q := fun q => q)
      (by omega) hp (fun y => (continuous_apply y).continuousAt)
      (fun j hj => hY j (mem_of_mem_erase hj)) (hY i hi) (notMem_erase i _) h
    exact (tendsto_pi_nhds.2 fun y => tendsto_doubled hs hw y).eventually
      (eventually_eventually_nhds.2 h1)
  have h2 : ∀ i ∈ {i ∈ Y.image Prod.fst | ∀ b, (i, b) ∈ Y}, dropLast d (p i) ∈ convexHull ℝ
      ((fun i => dropLast d (p i)) '' ({i ∈ Y.image Prod.fst | ∀ b, (i, b) ∈ Y}.erase i :
        Finset ι)) → ∀ᶠ t in l, ∀ᶠ q in 𝓝 (doubled p (s t) (w t)),
          ¬ ConvexIndependent ℝ fun y : Y => q y := fun i hi h =>
    eventually_of_dropLast_mem_convexHull hd hp hp' hs0 hs hw
      (fun j hj => (mem_filter.1 (mem_of_mem_erase hj)).2) (mem_filter.1 hi).2 (notMem_erase i _) h
  have h3 := (eventually_all_finset _).2 fun i hi => (eventually_imp_distrib_left).2 (h1 i hi)
  have h4 := (eventually_all_finset _).2 fun i hi => (eventually_imp_distrib_left).2 (h2 i hi)
  filter_upwards [h3, h4] with t h5 h6
  have h7 := (eventually_all_finset _).2 fun i hi => (eventually_imp_distrib_left).2 (h5 i hi)
  have h8 := (eventually_all_finset _).2 fun i hi => (eventually_imp_distrib_left).2 (h6 i hi)
  filter_upwards [h7, h8] with q h9 h10 hq
  exact ⟨convexIndependent_coe_iff.2 fun i hi h => h9 i hi h hq,
    convexIndependent_coe_iff.2 fun i hi h => h10 i hi h hq⟩

open scoped Classical in
/-- The number of elements of `Y ⊆ ι × {0, 1}` in terms of the elements `i` of `ι` for which one or
both of the pairs belong to `Y`. -/
private theorem card_eq_add_card (Y : Finset (ι × Bool)) :
    #Y = #(Y.image Prod.fst) + #{i ∈ Y.image Prod.fst | ∀ b, (i, b) ∈ Y} := by
  have h1 : #Y = ∑ i ∈ Y.image Prod.fst, #{y ∈ Y | y.1 = i} :=
    card_eq_sum_card_image Prod.fst Y
  rw [h1, card_filter, card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h2 : #{y ∈ Y | y.1 = i} = #{b : Bool | (i, b) ∈ Y} := by
    refine card_bij' (fun y _ => y.2) (fun b _ => (i, b)) ?_ ?_ ?_ ?_
    · rintro ⟨j, b⟩ hy
      obtain ⟨hy', rfl⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨mem_univ _, hy'⟩
    · exact fun b hb => mem_filter.2 ⟨(mem_filter.1 hb).2, rfl⟩
    · rintro ⟨j, b⟩ hy
      obtain ⟨hy, rfl⟩ := mem_filter.1 hy
      rfl
    · exact fun b _ => rfl
  rw [h2]
  have h3 : ∃ b, (i, b) ∈ Y := by
    obtain ⟨⟨_, b⟩, hy, rfl⟩ := mem_image.1 hi
    exact ⟨b, hy⟩
  have h4 : ({b : Bool | (i, b) ∈ Y} : Finset Bool) =
      (if (i, true) ∈ Y then {true} else ∅) ∪ if (i, false) ∈ Y then {false} else ∅ := by
    ext b
    cases b <;> simp <;> split_ifs <;> simp_all
  rw [h4]
  simp only [Bool.forall_bool, Bool.exists_bool] at h3 ⊢
  by_cases h5 : (i, true) ∈ Y <;> by_cases h6 : (i, false) ∈ Y <;> simp_all

/-! ### The projections to the first coordinates -/

/-- The projection of `ℝ^d` to the first `j` coordinates. -/
private def firstCoords {j d : ℕ} (h : j ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin j) :=
  { toFun := fun x => WithLp.toLp 2 fun i => x (Fin.castLE h i)
    map_add' := fun x y => by ext i; simp
    map_smul' := fun c x => by ext i; simp
    cont := by fun_prop }

private theorem firstCoords_surjective {j d : ℕ} (h : j ≤ d) :
    Function.Surjective (firstCoords h) := fun y =>
  ⟨WithLp.toLp 2 fun i => if hi : (i : ℕ) < j then y ⟨i, hi⟩ else 0, by
    ext i
    simp [firstCoords]⟩

/-- Configurations of points whose projections to the first coordinates are in general position are
dense. -/
private theorem dense_firstCoords [Finite ι] :
    Dense {q : ι → EuclideanSpace ℝ (Fin d) | ∀ (j : ℕ) (h : j ≤ d),
      EuclideanSpace.InGeneralPosition fun i => firstCoords h (q i)} := by
  have := Fintype.ofFinite ι
  have h1 : {q : ι → EuclideanSpace ℝ (Fin d) | ∀ (j : ℕ) (h : j ≤ d),
      EuclideanSpace.InGeneralPosition fun i => firstCoords h (q i)} =
      ⋂ j : {j : ℕ // j ≤ d}, (fun q i => firstCoords j.2 (q i)) ⁻¹'
        {q : ι → EuclideanSpace ℝ (Fin j) | EuclideanSpace.InGeneralPosition q} := by
    ext q
    simp
  rw [h1]
  refine dense_iInter_of_isOpen (fun j => ?_) fun j => ?_
  · refine IsOpen.preimage (by fun_prop) ?_
    have h2 : {q : ι → EuclideanSpace ℝ (Fin j) | EuclideanSpace.InGeneralPosition q} =
        ⋂ s : {s : Finset ι // #s ≤ j + 1}, (fun q (i : s.1) => q i) ⁻¹'
          {r : s.1 → EuclideanSpace ℝ (Fin j) | AffineIndependent ℝ r} := by
      ext q
      simp [EuclideanSpace.InGeneralPosition]
    rw [h2]
    exact isOpen_iInter_of_finite fun s =>
      isOpen_setOfPred_affineIndependent.preimage (by fun_prop)
  · refine (dense_inGeneralPosition ι j).preimage ?_
    let F : (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] (ι → EuclideanSpace ℝ (Fin j)) :=
      ContinuousLinearMap.pi fun i => (firstCoords j.2).comp (ContinuousLinearMap.proj i)
    refine F.isOpenMap fun r => ?_
    choose g hg using firstCoords_surjective j.2
    exact ⟨fun i => g (r i), funext fun i => hg _⟩

/-- On a line at most two points are convex independent. -/
private theorem card_le_two_of_convexIndependent {p : ι → EuclideanSpace ℝ (Fin 1)} {Y : Finset ι}
    (h : ConvexIndependent ℝ fun i : Y => p i) : #Y ≤ 2 := by
  classical
  by_contra! hY
  have hne : Y.Nonempty := card_pos.1 (by omega)
  obtain ⟨a, ha, hmin⟩ := Y.exists_min_image (fun i => p i 0) hne
  obtain ⟨b, hb, hmax⟩ := Y.exists_max_image (fun i => p i 0) hne
  obtain ⟨c, hc, hcab⟩ := exists_mem_notMem_of_card_lt_card (card_le_two.trans_lt hY : #{a, b} < #Y)
  refine convexIndependent_coe_iff.1 h c hc ?_
  let L : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := LinearMap.toSpanSingleton ℝ _
    (EuclideanSpace.single 0 1)
  have hL : ∀ x : EuclideanSpace ℝ (Fin 1), L (x 0) = x := fun x => by
    ext i
    fin_cases i
    simp [L]
  have h1 : p c 0 ∈ segment ℝ (p a 0) (p b 0) := by
    rw [segment_eq_Icc (hmin b hb)]
    exact ⟨hmin c hc, hmax c hc⟩
  have h2 : p c ∈ segment ℝ (p a) (p b) := by
    have h3 := Set.mem_image_of_mem L h1
    have h4 := image_segment ℝ L.toAffineMap (p a 0) (p b 0)
    simp only [LinearMap.coe_toAffineMap] at h4
    rwa [h4, hL, hL, hL] at h3
  simp only [mem_insert, mem_singleton, not_or] at hcab
  have h3 : p a ∈ convexHull ℝ (p '' (Y.erase c : Finset ι)) :=
    subset_convexHull ℝ _ ⟨a, mem_coe.2 (mem_erase.2 ⟨Ne.symm hcab.1, ha⟩), rfl⟩
  have h4 : p b ∈ convexHull ℝ (p '' (Y.erase c : Finset ι)) :=
    subset_convexHull ℝ _ ⟨b, mem_coe.2 (mem_erase.2 ⟨Ne.symm hcab.2, hb⟩), rfl⟩
  exact (convex_convexHull ℝ _).segment_subset h3 h4 h2

/-! ### The construction -/

/-- The vector `(t^d, t^(d-1), …, t)` of `ℝ^d`. -/
private def shift (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k => t ^ (d - (k : ℕ))

/-- The vector `(t^e, t^(e-1), …, 1)` of `ℝ^(e+1)`. -/
private def direction (e : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin (e + 1)) :=
  WithLp.toLp 2 fun k => t ^ (e - (k : ℕ))

private theorem firstCoords_shift {e d : ℕ} (h : e + 1 ≤ d) (t : ℝ) :
    firstCoords h (shift d t) = t ^ (d - e) • direction e t := by
  ext k
  have h1 : d - (k : ℕ) = d - e + (e - k) := by omega
  simp [firstCoords, shift, direction, h1, pow_add]

private theorem tendsto_direction (e : ℕ) : Tendsto (direction e) (𝓝[>] 0) (𝓝 (up e)) := by
  have h1 : Continuous (direction e) := by
    unfold direction
    fun_prop
  have h2 : direction e 0 = up e := by
    ext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [direction]
    · have h3 : e - (k : ℕ) ≠ 0 := by omega
      simp [direction, h3, Fin.castSucc_ne_last]
  exact h2 ▸ (h1.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The construction, with bounds for the projections to the first coordinates. -/
private theorem exists_configuration (d m : ℕ) : ∃ (κ : Type) (_ : Fintype κ)
    (p : κ → EuclideanSpace ℝ (Fin d)), Fintype.card κ = 2 ^ m ∧
      (∀ (j : ℕ) (h : j ≤ d), EuclideanSpace.InGeneralPosition fun i => firstCoords h (p i)) ∧
      ∀ (e : ℕ) (h : e + 1 ≤ d) (Y : Finset κ),
        (ConvexIndependent ℝ fun i : Y => firstCoords h (p i)) → #Y ≤ 2 * (m + 1) ^ e := by
  classical
  induction m with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 0, by simp, fun j h s _ =>
      affineIndependent_of_subsingleton ℝ _, fun e h Y _ => ?_⟩
    have h1 : #Y ≤ 1 := card_le_univ Y
    simpa using h1.trans one_le_two
  | succ m ih =>
    obtain ⟨κ, _, p, hκ, hp, hb⟩ := ih
    -- the condition on the projections holds for small parameters and small changes
    have h1 : ∀ (e : ℕ) (h : e + 2 ≤ d) (Y : Finset (κ × Bool)), ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∀ᶠ q in 𝓝 (doubled p 1 (shift d t)),
          (ConvexIndependent ℝ fun y : Y => firstCoords h (q y)) → #Y ≤ 2 * (m + 2) ^ (e + 1) := by
      intro e h Y
      have hs0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ^ (d - (e + 1)) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact pow_pos ht _
      have hs : Tendsto (fun t : ℝ => t ^ (d - (e + 1))) (𝓝[>] 0) (𝓝 0) := by
        have h2 := ((continuous_pow (M := ℝ) (d - (e + 1))).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rwa [zero_pow (by omega)] at h2
      filter_upwards [eventually_convexIndependent_of_doubled (by omega) (hp (e + 2) h)
        (hp (e + 1) (by omega)) hs0 hs (tendsto_direction (e + 1)) Y] with t ht
      have h2 : Tendsto (fun (q : κ × Bool → EuclideanSpace ℝ (Fin d)) y => firstCoords h (q y))
          (𝓝 (doubled p 1 (shift d t))) (𝓝 (doubled (fun i => firstCoords h (p i))
            (t ^ (d - (e + 1))) (direction (e + 1) t))) := by
        have h3 : Continuous fun (q : κ × Bool → EuclideanSpace ℝ (Fin d)) y =>
          firstCoords h (q y) := by fun_prop
        convert h3.tendsto _ using 2
        ext1 y
        simp only [doubled]
        rw [map_add, map_smul, firstCoords_shift, smul_smul, mul_one]
      filter_upwards [h2.eventually ht] with q hq hc
      obtain ⟨h3, h4⟩ := hq hc
      rw [card_eq_add_card]
      have h5 := hb (e + 1) h _ h3
      have h6 := hb e (by omega) _ h4
      calc _ ≤ 2 * (m + 1) ^ (e + 1) + 2 * (m + 1) ^ e := Nat.add_le_add h5 h6
        _ = 2 * ((m + 1) ^ e * (m + 2)) := by ring
        _ ≤ 2 * ((m + 2) ^ e * (m + 2)) := by gcongr; omega
        _ = _ := by ring
    obtain ⟨t, ht⟩ := (eventually_all.2 fun x : {e : ℕ // e < d} × Finset (κ × Bool) =>
      eventually_all.2 fun h : x.1.1 + 2 ≤ d => h1 x.1 h x.2).exists
    have h2 := eventually_all.2 fun x : {e : ℕ // e < d} × Finset (κ × Bool) =>
      eventually_all.2 fun h : x.1.1 + 2 ≤ d => ht x h
    obtain ⟨q, hq, hq'⟩ := (dense_firstCoords (ι := κ × Bool) (d := d)).inter_nhds_nonempty h2
    refine ⟨κ × Bool, inferInstance, q, by simp [hκ, pow_succ], hq, fun e h Y hY => ?_⟩
    rcases e with _ | e
    · simpa using card_le_two_of_convexIndependent (p := fun i => firstCoords h (q i)) hY
    · exact hq' (⟨e, by omega⟩, Y) h hY

/-- **The construction of Károlyi and Valtr** (*Point configurations in d-space without large
subsets in convex position*, 2003). Let `d ≥ 1`. For every `m` there are `2^m` points in general
position in `ℝ^d` such that every convex independent subset has at most `2 (m + 1)^(d - 1)`
points. -/
theorem exists_card_eq_two_pow_forall_card_le (hd : 1 ≤ d) (m : ℕ) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin d)), #X = 2 ^ m ∧ Transversal.InGeneralPosition X ∧
      ∀ Y ⊆ X, ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin d)) →
        #Y ≤ 2 * (m + 1) ^ (d - 1) := by
  classical
  obtain ⟨κ, _, p, hκ, hp, hb⟩ := exists_configuration d m
  have hp0 : EuclideanSpace.InGeneralPosition p := hp d le_rfl
  have hinj : Function.Injective p := fun a b hab => by
    by_contra hne
    have h1 := (hp0 {a, b} (card_le_two.trans (by omega))).injective
      (a₁ := ⟨a, by simp⟩) (a₂ := ⟨b, by simp⟩) hab
    exact hne (congrArg Subtype.val h1)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  refine ⟨univ.image p, by rw [card_image_of_injective _ hinj, card_univ, hκ],
    fun S hS hSd => ?_, fun Y hY hc => ?_⟩
  · obtain ⟨T, -, rfl⟩ := subset_image_iff.1 hS
    rw [card_image_of_injective _ hinj] at hSd
    have h1 := (hp0 T hSd).range
    refine h1.mono fun z hz => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hz)
    exact ⟨⟨i, hi⟩, rfl⟩
  · obtain ⟨T, -, rfl⟩ := subset_image_iff.1 hY
    rw [card_image_of_injective _ hinj]
    refine hb d le_rfl T ?_
    exact hc.comp_embedding ⟨fun i : T => ⟨p i, mem_image_of_mem p i.2⟩,
      fun i j hij => Subtype.ext (hinj (congrArg Subtype.val hij))⟩

/-- **The lower bound of Károlyi and Valtr.** Let `d ≥ 2` and `k ≥ 2`. If every set of at least `N`
points in general position in `ℝ^d` contains `k` convex independent points, then
`N ≥ 2^(k^(1/(d-1)) / 6)`. J. Matoušek, *Lectures on Discrete Geometry*, Section 3.1. -/
theorem two_rpow_le_of_forall_exists_convexIndependent (hd : 2 ≤ d) {k N : ℕ} (hk : 2 ≤ k)
    (hN : ∀ X : Finset (EuclideanSpace ℝ (Fin d)), Transversal.InGeneralPosition X → N ≤ #X →
      ∃ Y ⊆ X, #Y = k ∧ ConvexIndependent ℝ ((↑) : Y → EuclideanSpace ℝ (Fin d))) :
    (2 : ℝ) ^ ((k : ℝ) ^ (1 / ((d : ℝ) - 1)) / 6) ≤ N := by
  -- large sets without `k` convex independent points
  have h1 : ∀ m : ℕ, 2 * (m + 1) ^ (d - 1) < k → 2 ^ m ≤ N := fun m hm => by
    by_contra! h
    obtain ⟨X, hX, hgp, hb⟩ := exists_card_eq_two_pow_forall_card_le (d := d) (by omega) m
    obtain ⟨Y, hY, hYk, hc⟩ := hN X hgp (hX ▸ h.le)
    exact (hb Y hY hc).not_gt (hYk ▸ hm)
  have h2 : 2 ≤ N := by
    obtain ⟨X, hX, hgp, -⟩ := exists_card_eq_two_pow_forall_card_le (d := d) (by omega) N
    obtain ⟨Z, hZ, hZN⟩ := exists_subset_card_eq (hX ▸ N.lt_two_pow_self.le)
    obtain ⟨Y, hY, hYk, -⟩ := hN Z (fun S hS => hgp S (hS.trans hZ)) hZN.ge
    have h3 := card_le_card hY
    omega
  set x := (k : ℝ) ^ (1 / ((d : ℝ) - 1)) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxk : x ^ (d - 1) = k := by
    have h3 : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hx, h3, one_div]
    exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
  rcases le_or_gt x 6 with h3 | h3
  · calc (2 : ℝ) ^ (x / 6) ≤ 2 ^ (1 : ℝ) := by
          gcongr
          · exact one_le_two
          · linarith
      _ ≤ N := by
          rw [Real.rpow_one]
          exact_mod_cast h2
  · have h4 := Nat.le_ceil (x / 6)
    have h5 := Nat.ceil_lt_add_one (div_nonneg hx0 (by norm_num : (0 : ℝ) ≤ 6))
    have h6 : 2 * (⌈x / 6⌉₊ + 1) ^ (d - 1) < k := by
      have h7 : (2 * ((⌈x / 6⌉₊ : ℝ) + 1)) ^ (d - 1) < x ^ (d - 1) := by
        gcongr
        · omega
        · linarith
      have h8 : (2 : ℝ) ≤ 2 ^ (d - 1) := le_self_pow₀ one_le_two (by omega)
      have h9 : (2 : ℝ) * ((⌈x / 6⌉₊ : ℝ) + 1) ^ (d - 1) < k := by
        rw [hxk, mul_pow] at h7
        refine (mul_le_mul_of_nonneg_right h8 (by positivity)).trans_lt h7
      exact_mod_cast h9
    calc (2 : ℝ) ^ (x / 6) ≤ 2 ^ (⌈x / 6⌉₊ : ℝ) := by
          gcongr
          exact one_le_two
      _ ≤ N := by
          rw [Real.rpow_natCast]
          exact_mod_cast h1 _ h6

end TopComb.ConvexPosition
