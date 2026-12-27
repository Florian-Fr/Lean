module

public import TopComb.Arrangement.FaceCounts.LowestVertices

/-!
# Regions of a simple arrangement and a hyperplane below all vertices

Let `h` be an affine form that is positive at all vertices of a simple arrangement and whose linear
part is a generic height. The regions on which `h` is not bounded from below correspond to the
regions of the arrangement in the hyperplane `h = 0`, and there are `∑_{i < d} C(n, i)` of them.
Together with the `C(n, d)` regions that have a lowest vertex this gives the number of all regions.

## Main results

* `AffineArrangement.IsGenericHeight.setOf_not_bddBelow_eq`: the regions without a lowest point are
  those of the arrangement in the hyperplane.
* `AffineArrangement.IsGenericHeight.ncard_regionsOn_hyperplane`: their number.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  second proof of Proposition 6.1.1.
-/

@[expose] public section

open Module

namespace TopComb.AffineArrangement.IsGenericHeight

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [Fintype ι] [FiniteDimensional K V] {f : ι → V →ᵃ[K] K} {h : V →ᵃ[K] K}

/-- **The regions without a lowest point** are the regions of the arrangement in a hyperplane
`h = 0` that lies below all vertices. -/
theorem setOf_not_bddBelow_eq (hf : IsGeneralPosition f) (hl : IsGenericHeight f h.linear)
    (hv : ∀ v, (zeroIndices f v).card = finrank K V → 0 < h v) :
    {σ ∈ regions f | ¬∃ c, ∀ y ∈ faceSet f σ, c ≤ h.linear y} =
      regionsOn f (hyperplane h) Finset.univ := by
  have h0 : ∀ x, h.linear x = h x - h 0 := fun x => by
    have := linear_sub h x 0
    rwa [sub_zero] at this
  have key : ∀ σ ∈ faces f, (¬∃ c, ∀ y ∈ faceSet f σ, c ≤ h.linear y) ↔
      ∃ x ∈ faceSet f σ, h x = 0 := fun σ hσ => by
    rw [hl.not_bddBelow_iff hf (c := -h 0) (fun v hv' => by linarith [h0 v, hv v hv']) hσ]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    rw [h0]
    constructor <;> intro h1 <;> linarith
  ext σ
  constructor
  · rintro ⟨hσ, h1⟩
    obtain ⟨h2, h3⟩ := mem_regions_iff.1 hσ
    obtain ⟨x, hx, h4⟩ := (key σ h2).1 h1
    refine ⟨x, mem_hyperplane.2 h4, fun i _ h5 => h3 i ?_, ?_⟩
    · rw [← hx]
      exact signVector_eq_zero_iff.2 h5
    · rw [signsOn_univ]
      exact hx
  · rintro ⟨x, hx, h1, h2⟩
    rw [signsOn_univ] at h2
    have h3 : σ ∈ regions f := ⟨x, fun i => h1 i (Finset.mem_univ i), h2⟩
    exact ⟨h3, (key σ (regions_subset_faces h3)).2 ⟨x, h2, mem_hyperplane.1 hx⟩⟩

/-- **The number of the regions without a lowest point** is `∑_{i < d} C(n, i)`. -/
theorem ncard_regionsOn_hyperplane (hf : IsGeneralPosition f) (hl : IsGenericHeight f h.linear)
    (hv : ∀ v, (zeroIndices f v).card = finrank K V → 0 < h v) :
    (regionsOn f (hyperplane h) Finset.univ).ncard =
      ∑ i ∈ Finset.range (finrank K V), (Fintype.card ι).choose i := by
  have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (regions f)
    {σ | ∃ c, ∀ y ∈ faceSet f σ, c ≤ h.linear y} (Set.toFinite _)
  have h2 : regions f \ {σ | ∃ c, ∀ y ∈ faceSet f σ, c ≤ h.linear y} =
      regionsOn f (hyperplane h) Finset.univ := hl.setOf_not_bddBelow_eq hf hv
  have h3 : (regions f ∩ {σ | ∃ c, ∀ y ∈ faceSet f σ, c ≤ h.linear y}).ncard =
      (Fintype.card ι).choose (finrank K V) := hl.ncard_regions_bddBelow hf
  rw [h2, h3, hf.ncard_regions, Finset.sum_range_succ] at h1
  omega

end TopComb.AffineArrangement.IsGenericHeight
