module

public import TopComb.MetricGluing.ChainDistance

/-!
# The largest semi-metric below a family of semi-metrics

Let `f i : Y i → X` be a family of maps from pseudo extended metric spaces to a set `X`, for
instance the inclusions of the sets of a covering. The *family distance* `familyEDist f` is the
largest semi-metric on `X`, with values in `[0, ∞]`, for which no map `f i` increases distances. The
set `X` with this distance is `ChainSpace (familyCost f)`.

* `familyEDist_map_le`, `edist_le_familyEDist`: existence of the largest semi-metric.
* `isLengthSpace_familyCost`: if all `Y i` are length spaces, then so is `X`.
* `familyEDist_ne_top`: if `X` is connected and covered by the open images of the `Y i`, and the
  distances in all `Y i` are finite, then the distances in `X` are finite.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.1.3.
-/

@[expose] public section

open Set TauCeti
open scoped ENNReal

namespace TopComb.MetricGluing

variable {ι X : Type*} {Y : ι → Type*} [∀ i, PseudoEMetricSpace (Y i)] {f : ∀ i, Y i → X}

/-- The infimum of the distances in the spaces `Y i` of the points over `x` and over `y`. -/
noncomputable def familyCost (f : ∀ i, Y i → X) (x y : X) : ℝ≥0∞ :=
  ⨅ (i : ι) (p : Y i) (q : Y i) (_ : f i p = x) (_ : f i q = y), edist p q

/-- The **family distance**: the largest semi-metric on `X` such that no map `f i : Y i → X`
increases distances. -/
noncomputable def familyEDist (f : ∀ i, Y i → X) : X → X → ℝ≥0∞ := chainEDist (familyCost f)

theorem familyCost_le (f : ∀ i, Y i → X) (i : ι) (p q : Y i) :
    familyCost f (f i p) (f i q) ≤ edist p q :=
  iInf_le_of_le i <| iInf₂_le_of_le p q <| iInf₂_le_of_le rfl rfl le_rfl

theorem le_familyCost_iff {x y : X} {c : ℝ≥0∞} :
    c ≤ familyCost f x y ↔ ∀ i (p q : Y i), f i p = x → f i q = y → c ≤ edist p q := by
  simp only [familyCost, le_iInf_iff]

/-- The maps `f i` do not increase distances. -/
theorem familyEDist_map_le (f : ∀ i, Y i → X) (i : ι) (p q : Y i) :
    familyEDist f (f i p) (f i q) ≤ edist p q :=
  (chainEDist_le _ _ _).trans (familyCost_le f i p q)

theorem lipschitzWith_toChainSpace_familyCost (f : ∀ i, Y i → X) (i : ι) :
    LipschitzWith 1 (toChainSpace (familyCost f) ∘ f i) := fun p q => by
  rw [ENNReal.coe_one, one_mul]
  exact familyEDist_map_le f i p q

/-- The family distance is the largest semi-metric such that the maps `f i` do not increase
distances. -/
theorem le_familyEDist {d : X → X → ℝ≥0∞} (h0 : ∀ x, d x x = 0) (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) (h : ∀ i (p q : Y i), d (f i p) (f i q) ≤ edist p q)
    (x y : X) : d x y ≤ familyEDist f x y := by
  refine le_chainEDist h0 hs ht (fun x y => le_familyCost_iff.2 ?_) x y
  rintro i p q rfl rfl
  exact h i p q

/-- **The largest semi-metric below a family of semi-metrics** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Corollary 3.1.24): a pseudo extended metric on `X`, for which the
maps `f i` do not increase distances, is at most the family distance. -/
theorem edist_le_familyEDist [PseudoEMetricSpace X] (h : ∀ i, LipschitzWith 1 (f i)) (x y : X) :
    edist x y ≤ familyEDist f x y :=
  le_familyEDist edist_self edist_comm edist_triangle (fun i p q => by simpa using h i p q) x y

/-- **Universal property of the family distance**: a map from `X` with the family distance to a
pseudo extended metric space is `1`-Lipschitz if and only if its compositions with all `f i` are. -/
theorem lipschitzWith_one_iff_comp {Z : Type*} [PseudoEMetricSpace Z] {g : X → Z} :
    LipschitzWith 1 (g ∘ (toChainSpace (familyCost f)).symm) ↔
      ∀ i, LipschitzWith 1 (g ∘ f i) := by
  rw [lipschitzWith_one_iff_edist_le]
  constructor
  · intro h i p q
    rw [ENNReal.coe_one, one_mul]
    exact (h _ _).trans (familyCost_le f i p q)
  · intro h x y
    refine le_familyCost_iff.2 ?_
    rintro i p q rfl rfl
    simpa using h i p q

/-- **A family of intrinsic semi-metrics has an intrinsic largest semi-metric** (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Corollary 3.1.24). -/
instance isLengthSpace_familyCost [∀ i, IsLengthSpace (Y i)] :
    IsLengthSpace (ChainSpace (familyCost f)) := by
  refine isLengthSpace_chainSpace_iff.2 fun x y => le_familyCost_iff.2 ?_
  rintro i p q rfl rfl
  rw [isLengthSpace_iff_edist_eq_intrinsicEDist.1 inferInstance p q]
  exact intrinsicEDist_le_of_lipschitzWith_one (lipschitzWith_toChainSpace_familyCost f i) p q

/-- **Finite distances** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Exercise 3.1.25). Let `X` be a connected topological space that is covered by the open images of the
spaces `Y i`, and let the distances in each `Y i` be finite. Then the family distance is finite. -/
theorem familyEDist_ne_top [TopologicalSpace X] [PreconnectedSpace X]
    (hopen : ∀ i, IsOpen (range (f i))) (hcover : ⋃ i, range (f i) = univ)
    (hfin : ∀ i (p q : Y i), edist p q ≠ ∞) (x y : X) : familyEDist f x y ≠ ∞ := by
  have hiff (z z' : X) (i : ι) (hz : z ∈ range (f i)) (hz' : z' ∈ range (f i)) :
      familyEDist f x z ≠ ∞ → familyEDist f x z' ≠ ∞ := by
    obtain ⟨p, rfl⟩ := hz
    obtain ⟨q, rfl⟩ := hz'
    intro h
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, ?_⟩) (chainEDist_triangle _ x (f i p) _)
    exact ne_top_of_le_ne_top (hfin i p q) (familyEDist_map_le f i p q)
  have hclopen : IsClopen {z | familyEDist f x z ≠ ∞} := by
    constructor
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm.subset (mem_univ z))
      filter_upwards [(hopen i).mem_nhds hi] with z' hz' h
      exact hz (hiff z' z i hz' hi h)
    · refine isOpen_iff_mem_nhds.2 fun z hz => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm.subset (mem_univ z))
      filter_upwards [(hopen i).mem_nhds hi] with z' hz'
      exact hiff z z' i hi hz' hz
  have h := hclopen.eq_univ ⟨x, by simp [familyEDist, chainEDist_self]⟩
  exact h.symm.subset (mem_univ y)

end TopComb.MetricGluing
