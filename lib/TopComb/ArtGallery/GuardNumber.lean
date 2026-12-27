module

public import TopComb.ArtGallery.Visibility
public import TopComb.VCDimension.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Real
import TopComb.Arrangement.FaceCounts.Perturbation
import TopComb.ArtGallery.FivePairs
import TopComb.KSets.Planar
import TopComb.Rigidity.Dimension
import TopComb.VCDimension.MonochromaticShattering
import TopComb.VCDimension.Transversals

/-!
# The number of guards of an art gallery without holes

Let `X` be a compact set in the plane whose complement is connected, let `μ` be a measure with
`μ(X) = 1`, and let every point of `X` see a part of `X` of measure at least `1 / r`, `r ≥ 2`. Then
`X` can be guarded by `C r ln r` points with an absolute constant `C` (G. Kalai, J. Matoušek).

The system of the visibility regions of the points of `X` has bounded Vapnik–Chervonenkis dimension,
so the theorem follows from the ε-net theorem for closed sets. The bound for the dimension is proved
in three steps, starting with a shattered set of `d` points.

1. The lines through the pairs of the `d` points form an arrangement with at most `d ^ 4` faces. By
   the pigeonhole principle and the Sauer–Shelah lemma `k` of the points are shattered by viewers
   from one face.
2. For `k = 2 ^ m` one passes to the dual system: `m` of the viewers are shattered by the `k`
   points.
3. The first step is repeated for the `m` viewers. For `m = 38` this gives five viewers and five
   points with the properties that are excluded by
   `TopComb.ArtGallery.not_forall_segment_subset_iff_ne`.

## Main results

* `TopComb.ArtGallery.vcDimLE_visibilityRegions`: **the dimension of the system of the visibility
  regions** is at most `2 ^ 40`. The set `X` is an arbitrary bounded set with connected complement.
* `TopComb.ArtGallery.exists_guards`: **the art gallery theorem**, with `C = 94 · 2 ^ 40`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Theorem 10.3.5.
* G. Kalai, J. Matoušek, *Guarding galleries where every point sees a large area*, Israel J. Math.
  101 (1997), 125–140.
-/

public section

open Set MeasureTheory TopComb.AbstractConvexity TopComb.AffineArrangement TopComb.Incidences
  TopComb.KSets TopComb.VCDimension

namespace TopComb.ArtGallery

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {X : Set ℝ²}

/-- The lines through the pairs of the points `a i`. -/
private noncomputable def pairLines {d : ℕ} (a : Fin d → ℝ²)
    (p : {p : Fin d × Fin d // p.1 < p.2}) : ℝ² →ᵃ[ℝ] ℝ := orientationForm ![a p.1.1, a p.1.2]

/-- Points with the same sign vector have the same position with respect to all lines through two of
the points `a i`. -/
private theorem sign_signedArea_eq {d : ℕ} {a : Fin d → ℝ²} {x y : ℝ²}
    (h : signVector (pairLines a) x = signVector (pairLines a) y) (i j : Fin d) :
    SignType.sign (signedArea (a i) (a j) x) = SignType.sign (signedArea (a i) (a j) y) := by
  have key {i j : Fin d} (hij : i < j) :
      SignType.sign (signedArea (a i) (a j) x) = SignType.sign (signedArea (a i) (a j) y) := by
    have := congrFun h ⟨(i, j), hij⟩
    simpa only [signVector, pairLines, orientationForm_plane] using this
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key hij
  · simp [signedArea]
  · rw [signedArea_swap (a j), signedArea_swap (a j), Left.sign_neg, Left.sign_neg, key hij]

private theorem ncard_faces_pairLines_le {d : ℕ} (a : Fin d → ℝ²) :
    (faces (pairLines a)).ncard ≤ (d * (d - 1) + 1) ^ 2 := by
  have h := ncard_faces_le_pow (pairLines a)
  rwa [finrank_euclideanSpace_fin, Rigidity.card_pairs_lt, Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd] at h

/-- **One face.** Let the points `a i`, `i < d`, be shattered by the points `s B`. If `k` satisfies
a numerical condition, then `k` of the points are shattered by points `s (g B)` that have the same
position with respect to the lines through any two of these `k` points. -/
private theorem exists_shattered_one_face {d k : ℕ} (a : Fin d → ℝ²) (s : Finset (Fin d) → ℝ²)
    (h : ∀ i B, segment ℝ (a i) (s B) ⊆ X ↔ i ∈ B)
    (hd : (d * (d - 1) + 1) ^ 2 * ∑ i ∈ Finset.range k, d.choose i < 2 ^ d) :
    ∃ (e : Fin k → Fin d) (g : Finset (Fin k) → Finset (Fin d)),
      (∀ i B, segment ℝ (a (e i)) (s (g B)) ⊆ X ↔ i ∈ B) ∧
      ∀ i i' B B', SignType.sign (signedArea (a (e i)) (a (e i')) (s (g B))) =
        SignType.sign (signedArea (a (e i)) (a (e i')) (s (g B'))) := by
  obtain ⟨e, g, h1, h2⟩ := exists_monochromatic_traces (k := k)
    (fun B => signVector (pairLines a) (s B)) (toFinite (faces (pairLines a)))
    (fun B => mem_range_self _)
    ((Nat.mul_le_mul_right _ (ncard_faces_pairLines_le a)).trans_lt hd)
  exact ⟨e, g, fun i B => (h _ _).trans (h1 B i), fun i i' B B' => sign_signedArea_eq (h2 B B') _ _⟩

/-- The two applications of `exists_shattered_one_face` and the dual system. -/
private theorem not_shattered (hX : Bornology.IsBounded X) (hc : IsPreconnected Xᶜ) {d k m : ℕ}
    (hd : (d * (d - 1) + 1) ^ 2 * ∑ i ∈ Finset.range k, d.choose i < 2 ^ d) (hk : k = 2 ^ m)
    (hm : (m * (m - 1) + 1) ^ 2 * ∑ i ∈ Finset.range 5, m.choose i < 2 ^ m)
    (a : Fin d → ℝ²) (s : Finset (Fin d) → ℝ²) :
    ¬ ∀ i B, segment ℝ (a i) (s B) ⊆ X ↔ i ∈ B := by
  intro h
  obtain ⟨e, g, h1, h2⟩ := exists_shattered_one_face a s h hd
  -- the dual system
  let φ : Fin k ≃ Finset (Fin m) := Fintype.equivOfCardEq (by simp [hk])
  let a' (j : Fin m) : ℝ² := s (g {i | j ∈ φ i})
  let s' (B : Finset (Fin m)) : ℝ² := a (e (φ.symm B))
  have h' (j : Fin m) (B : Finset (Fin m)) : segment ℝ (a' j) (s' B) ⊆ X ↔ j ∈ B := by
    rw [segment_symm, h1]
    simp
  obtain ⟨e', g', h3, h4⟩ := exists_shattered_one_face a' s' h' hm
  refine not_forall_segment_subset_iff_ne hX hc (P := fun i => a' (e' i))
    (Q := fun j => s' (g' {j}ᶜ)) (fun i i' j j' => h4 i i' _ _) (fun i i' j j' => h2 _ _ _ _) ?_
  intro i j
  rw [h3]
  simp

/-- The numerical condition of the first step. The numbers are kept as variables, since they occur
in exponents. -/
private theorem numerical_condition {d k m : ℕ} (hd : d = 2 ^ 40) (hk : k = 2 ^ 38)
    (hm : m = 2 ^ 37) : (d * (d - 1) + 1) ^ 2 * ∑ i ∈ Finset.range k, d.choose i < 2 ^ d := by
  have h1 : d = 8 * m := by rw [hd, hm]; norm_num
  have h2 : k = 2 * m := by rw [hk, hm]; norm_num
  have h3 : 160 ≤ m := by rw [hm]; norm_num
  have h4 : (d * (d - 1) + 1) ^ 2 ≤ 2 ^ m :=
    calc (d * (d - 1) + 1) ^ 2 ≤ 2 ^ 160 := by rw [hd]; norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos h3
  have h5 := sum_choose_quarter_lt (by omega) h4
  rwa [← h1, ← h2] at h5

/-- **The Vapnik–Chervonenkis dimension of visibility regions.** Let `X` be a bounded set in the
plane whose complement is connected. The system of the visibility regions of the points of `X` has
the dimension at most `2 ^ 40`. -/
theorem vcDimLE_visibilityRegions (hX : Bornology.IsBounded X) (hc : IsPreconnected Xᶜ) :
    VCDimLE (visibilityRegion X '' X) (2 ^ 40) := by
  rw [vcDimLE_iff]
  intro A hA
  by_contra! hlt
  obtain ⟨A', hA', hcard⟩ := Finset.exists_subset_card_eq hlt.le
  have h1 := isShattered_iff.1 (hA.mono hA')
  let e := A'.equivFinOfCardEq hcard
  have key (B : Finset (Fin (2 ^ 40))) :
      ∃ x, ∀ i, segment ℝ ((e.symm i : A') : ℝ²) x ⊆ X ↔ i ∈ B := by
    classical
    obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := h1 (B.image fun i => ((e.symm i : A') : ℝ²)) (by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact (e.symm i).2)
    refine ⟨x, fun i => ?_⟩
    rw [segment_symm]
    refine (hx _ (e.symm i).2).trans ?_
    rw [Finset.mem_image]
    refine ⟨fun ⟨j, hj, hij⟩ => ?_, fun hi => ⟨i, hi, rfl⟩⟩
    rwa [← e.symm.injective (Subtype.ext hij)]
  choose s hs using key
  refine not_shattered hX hc (d := 2 ^ 40) (k := 2 ^ 38) (m := 38) ?_ rfl ?_ _ s fun i B => hs B i
  · exact numerical_condition rfl rfl rfl
  · decide +kernel

/-- **The art gallery theorem for galleries without holes** (G. Kalai, J. Matoušek; Theorem 10.3.5
of J. Matoušek, *Lectures on Discrete Geometry*). Let `X` be a compact set in the plane whose
complement is connected, and let `μ` be a Borel measure with `μ(X) = 1`. Let `r ≥ 2`, and let the
visibility region of every point of `X` have measure at least `1 / r`. Then there are at most
`94 · 2 ^ 40 · r ln r` points of `X` such that every point of `X` is seen by one of them. -/
theorem exists_guards (hX : IsCompact X) (hc : IsPreconnected Xᶜ) (μ : Measure ℝ²) (hμ : μ X = 1)
    {r : ℝ} (hr : 2 ≤ r) (h : ∀ x ∈ X, 1 / r ≤ μ.real (visibilityRegion X x)) :
    ∃ G : Finset ℝ², ↑G ⊆ X ∧ (G.card : ℝ) ≤ 94 * 2 ^ 40 * r * Real.log r ∧
      ∀ y ∈ X, ∃ x ∈ G, y ∈ visibilityRegion X x := by
  classical
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX
  let ν : Measure X := μ.comap (↑)
  have hν (S : Set ℝ²) (hS : S ⊆ X) : ν ((↑) ⁻¹' S) = μ S := by
    rw [comap_subtype_coe_apply hX.measurableSet, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hS]
  have : IsProbabilityMeasure ν := ⟨by simpa [hμ] using hν X subset_rfl⟩
  have h1 := vcDimLE_preimage (vcDimLE_visibilityRegions hX.isBounded hc) ((↑) : X → ℝ²)
  have h2 : ∀ S ∈ (((↑) : X → ℝ²) ⁻¹' ·) '' (visibilityRegion X '' X), IsClosed S := by
    rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
    exact (isClosed_visibilityRegion hX.isClosed x).preimage continuous_subtype_val
  obtain ⟨x, hx⟩ := exists_epsNet_of_isClosed ν h1 h2 (by norm_num) (ε := 1 / r) (by positivity)
    ((div_le_one (by linarith)).2 (by linarith))
  refine ⟨Finset.univ.image fun i => (x i : ℝ²), ?_, ?_, fun y hy => ?_⟩
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact (x i).2
  · have h3 := netSize_one_div_le (d := 2 ^ 40) (by norm_num) hr
    rw [Nat.cast_pow, Nat.cast_ofNat] at h3
    refine (Nat.cast_le.2 (Finset.card_image_le.trans_eq ?_)).trans h3
    rw [Finset.card_univ, Fintype.card_fin]
  · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hx _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ (by
      rw [measureReal_def, hν _ (visibilityRegion_subset X y)]
      exact h y hy)
    exact ⟨x i, Finset.mem_image_of_mem _ (Finset.mem_univ i), mem_visibilityRegion_comm.1 hi⟩

end TopComb.ArtGallery
