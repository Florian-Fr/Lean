module

public import TopComb.TropicalConvexity.MatroidCaratheodory
public import Mathlib.Analysis.Convex.Combination

/-!
# The condition on the rank in the colorful Carathéodory theorems with matroids

The colorful Carathéodory theorems with bases and cocircuits, in `ℝ ^ d` and in tropical convexity,
hold for matroids of rank at least `d + 1`. This module shows that they do not extend to any smaller
rank `r ≤ d`, not even if `0` is in the convex hull of `V(C)` for every cocircuit `C`.

The matroid is the partition matroid with `r` classes of `d + 1` elements, where `V` maps every
class onto the same `d + 1` points. In tropical convexity these points are in one sector of `0`
each, and in `ℝ ^ d` they are the vertices of a simplex with `0` in its interior. In both cases `0`
is in the hull of each class, that is, of each cocircuit, and it is not in the hull of fewer than
`d + 1` of the points.

* `exists_matroid_forall_isBase_notMem_tropicalConvexHull`: the tropical case.
* `exists_matroid_forall_isBase_notMem_convexHull`: the case of vectors.

For `r = d = 1` the matroid has two parallel elements.
-/

@[expose] public section

open Set Matroid TopComb.MatroidGeometry

namespace TopComb.TropicalConvexity

variable (ι : Type*) [Fintype ι] {r : ℕ}

omit [Fintype ι] in
private theorem snd_surjective : (Prod.snd : Option ι × Fin r → Fin r).Surjective :=
  fun k => ⟨(none, k), rfl⟩

/-- A base of the partition matroid with `r ≤ d` classes has no element with some first coordinate.
-/
private theorem exists_notMem_of_isBase (hr : r ≤ Fintype.card ι) {B : Set (Option ι × Fin r)}
    (hB : (partitionMatroid (Prod.snd : Option ι × Fin r → Fin r)).IsBase B) :
    ∃ i, ∀ u ∈ B, u.1 ≠ i := by
  by_contra! hcon
  have h1 : (univ : Set (Option ι)) ⊆ Prod.fst '' B := fun i _ => hcon i
  have h2 := (encard_le_encard h1).trans (encard_image_le _ _)
  rw [hB.encard_eq_eRank, eRank_partitionMatroid (snd_surjective ι), encard_univ,
    ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_option,
    Fintype.card_fin] at h2
  norm_cast at h2
  omega

/-- **The tropical theorems need rank at least `d + 1`.** For every `r ≤ d` there are a matroid of
rank `r` on a finite set and points `V e` with `d` coordinates in `ℝ ∪ {-∞}` such that `0` is in the
tropical convex hull of `V(C)` for every cocircuit `C`, but not in the tropical convex hull of
`V(B)` for any base `B`. -/
theorem exists_matroid_forall_isBase_notMem_tropicalConvexHull (hr : r ≤ Fintype.card ι) :
    ∃ (M : Matroid (Option ι × Fin r)) (V : Option ι × Fin r → ι → WithBot ℝ), M.eRank = r ∧
      (∀ C, M.IsCocircuit C → 0 ∈ tropicalConvexHull (V '' C)) ∧
      ∀ B, M.IsBase B → 0 ∉ tropicalConvexHull (V '' B) := by
  choose v hv using fun i : Option ι => exists_sectorIndices_zero_eq (singleton_nonempty i)
  refine ⟨partitionMatroid Prod.snd, fun u => v u.1, ?_, fun C hC => ?_, fun B hB => ?_⟩
  · rw [eRank_partitionMatroid (snd_surjective ι), ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  · obtain ⟨k, rfl⟩ := (isCocircuit_partitionMatroid_iff (snd_surjective ι)).1 hC
    refine zero_mem_tropicalConvexHull_iff.2 fun i => ⟨_, ⟨(i, k), rfl, rfl⟩, ?_⟩
    rw [hv]
    rfl
  · obtain ⟨i, hi⟩ := exists_notMem_of_isBase ι hr hB
    rw [zero_mem_tropicalConvexHull_iff]
    push Not
    refine ⟨i, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ h
    rw [hv] at h
    exact hi u hu h.symm

/-- The vertices `e i` and `-∑ i, e i` of a simplex with `0` in its interior. -/
private noncomputable def simplexVertex [DecidableEq ι] : Option ι → ι → ℝ
  | none => fun _ => -1
  | some i => Pi.single i 1

private theorem zero_mem_convexHull_range_simplexVertex [DecidableEq ι] :
    (0 : ι → ℝ) ∈ convexHull ℝ (range (simplexVertex ι)) := by
  have h0 : ∑ i, simplexVertex ι i = 0 := by
    ext j
    simp [Fintype.sum_option, simplexVertex, Finset.sum_apply, Pi.single_apply]
  have h1 := Finset.centerMass_mem_convexHull (R := ℝ) (s := range (simplexVertex ι))
    (Finset.univ : Finset (Option ι)) (w := fun _ => 1) (z := simplexVertex ι)
    (fun _ _ => zero_le_one) (by simp; positivity) fun i _ => mem_range_self i
  simpa [Finset.centerMass, h0] using h1

/-- For every vertex there is a linear form that is `1` at all other vertices. -/
private theorem exists_linearMap_simplexVertex [DecidableEq ι] (i : Option ι) :
    ∃ l : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ j, j ≠ i → l (simplexVertex ι j) = 1 := by
  let s : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ k, LinearMap.proj k
  have hs : ∀ j, s (simplexVertex ι (some j)) = 1 := fun j => by
    simp [s, simplexVertex, Pi.single_apply]
  have hs' : s (simplexVertex ι none) = -Fintype.card ι := by
    simp [s, simplexVertex]
  cases i with
  | none =>
    refine ⟨s, fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 hj
    exact hs j
  | some i =>
    refine ⟨s - ((Fintype.card ι : ℝ) + 1) • LinearMap.proj i, fun j hj => ?_⟩
    rcases j with _ | j
    · rw [LinearMap.sub_apply, hs']
      simp [simplexVertex]
    · rw [LinearMap.sub_apply, hs]
      have : j ≠ i := fun h => hj (h ▸ rfl)
      simp [simplexVertex, this.symm]

/-- **The theorem of Kalai and Meshulam for bases and cocircuits needs rank at least `d + 1`.** For
every `r ≤ d` there are a matroid of rank `r` on a finite set and vectors `V e` in `ℝ ^ d` such that
`0` is in the convex hull of `V(C)` for every cocircuit `C`, but not in the convex hull of `V(B)`
for any base `B`. -/
theorem exists_matroid_forall_isBase_notMem_convexHull (hr : r ≤ Fintype.card ι) :
    ∃ (M : Matroid (Option ι × Fin r)) (V : Option ι × Fin r → ι → ℝ), M.eRank = r ∧
      (∀ C, M.IsCocircuit C → 0 ∈ convexHull ℝ (V '' C)) ∧
      ∀ B, M.IsBase B → 0 ∉ convexHull ℝ (V '' B) := by
  classical
  refine ⟨partitionMatroid Prod.snd, fun u => simplexVertex ι u.1, ?_, fun C hC => ?_,
    fun B hB h0 => ?_⟩
  · rw [eRank_partitionMatroid (snd_surjective ι), ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  · obtain ⟨k, rfl⟩ := (isCocircuit_partitionMatroid_iff (snd_surjective ι)).1 hC
    refine convexHull_mono ?_ (zero_mem_convexHull_range_simplexVertex ι)
    rintro _ ⟨i, rfl⟩
    exact ⟨(i, k), rfl, rfl⟩
  · obtain ⟨i, hi⟩ := exists_notMem_of_isBase ι hr hB
    obtain ⟨l, hl⟩ := exists_linearMap_simplexVertex ι i
    have h1 : convexHull ℝ ((fun u : Option ι × Fin r => simplexVertex ι u.1) '' B) ⊆
        {x | l x = 1} := by
      refine convexHull_min ?_ (convex_hyperplane l.isLinear _)
      rintro _ ⟨u, hu, rfl⟩
      exact hl _ (hi u hu)
    have h2 := h1 h0
    rw [mem_ofPred_eq, map_zero] at h2
    exact zero_ne_one h2

end TopComb.TropicalConvexity
