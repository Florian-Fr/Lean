module

public import TopComb.GromovHausdorff.SpaceTopology
public import TopComb.MetricConvergence.Nets
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Topology.MetricSpace.Length

/-!
# Gromov's precompactness theorem

A family of compact metric spaces is uniformly totally bounded if the diameters are bounded and for
every `ε > 0` there is a number `N` such that every space of the family has an `ε`-net with at most
`N` points. This file contains the theorem of M. Gromov that such families are precompact for the
Gromov–Hausdorff distance, and its converse. The proof uses the total boundedness criterion
`GromovHausdorff.totallyBounded` and the completeness of the Gromov–Hausdorff space in Mathlib.

## Main definitions

* `UniformlyTotallyBounded X` for a family `X : ι → Type*` of metric spaces.

## Main results

* `UniformlyTotallyBounded.exists_subseq_tendsto`: every sequence of a uniformly totally bounded
  family of compact spaces has a subsequence that converges to a compact space.
* `uniformlyTotallyBounded_iff_isCompact_closure`: a family of nonempty compact spaces is uniformly
  totally bounded if and only if the closure of the set of its classes in the Gromov–Hausdorff space
  is compact.
* `dist_le_of_net`, `uniformlyTotallyBounded_of_nets`: for connected spaces, in particular for
  length spaces, the bound of the diameters follows from the bound of the nets.
-/

@[expose] public section

open Filter Metric Set Topology GromovHausdorff
open scoped ENNReal NNReal

namespace TopComb.MetricConvergence

/-- A family of metric spaces is **uniformly totally bounded** if the diameters are bounded by one
number and for every `ε > 0` there is a number `N` such that every space of the family has an
`ε`-net with at most `N` points (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*
(2001), Definition 7.4.13). -/
def UniformlyTotallyBounded {ι : Type*} (X : ι → Type*) [∀ i, PseudoMetricSpace (X i)] : Prop :=
  (∃ D : ℝ, ∀ i, ∀ x y : X i, dist x y ≤ D) ∧
    ∀ ε > 0, ∃ N : ℕ, ∀ i, ∃ s : Finset (X i), s.card ≤ N ∧ ∀ x, ∃ y ∈ s, dist x y ≤ ε

section

variable {ι κ : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]

theorem UniformlyTotallyBounded.comp (h : UniformlyTotallyBounded X) (φ : κ → ι) :
    UniformlyTotallyBounded fun k ↦ X (φ k) :=
  ⟨h.1.imp fun _ hD k ↦ hD (φ k), fun ε hε ↦ (h.2 ε hε).imp fun _ hN k ↦ hN (φ k)⟩

/-- The nets of an approximate isometry: if `X` has a `δ`-net with at most `N` points and there is
an `ε`-isometry from `X` to `Y`, then `Y` has a `(δ + 2ε)`-net with at most `N` points. -/
theorem IsApproxIsometry.exists_finset_net {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε δ : ℝ} {N : ℕ} {f : X → Y} (hf : IsApproxIsometry ε f)
    (h : ∃ s : Finset X, s.card ≤ N ∧ ∀ x, ∃ y ∈ s, dist x y ≤ δ) :
    ∃ s : Finset Y, s.card ≤ N ∧ ∀ x, ∃ y ∈ s, dist x y ≤ δ + 2 * ε := by
  classical
  obtain ⟨s, hs, hd⟩ := h
  refine ⟨s.image f, Finset.card_image_le.trans hs, fun y ↦ ?_⟩
  obtain ⟨z, hz, hzy⟩ := hf.exists_mem_dist_le (s := s)
    (fun x ↦ (hd x).imp fun z hz ↦ ⟨hz.1, by rw [dist_comm]; exact hz.2⟩) y
  exact ⟨z, by simpa using hz, by rwa [dist_comm]⟩

end

section Compact

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]

/-- The classes of a uniformly totally bounded family form a totally bounded set in the
Gromov–Hausdorff space. -/
theorem UniformlyTotallyBounded.totallyBounded_range [∀ i, Nonempty (X i)]
    (h : UniformlyTotallyBounded X) : TotallyBounded (range fun i ↦ toGHSpace (X i)) := by
  obtain ⟨⟨D, hD⟩, hN⟩ := h
  have hpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  choose K hK using fun n : ℕ ↦ hN _ (half_pos (hpos n))
  have he (i : ι) : Nonempty (X i ≃ᵢ (toGHSpace (X i)).Rep) :=
    ⟨(GHSpace.nonempty_isometryEquiv_rep (X := X i)).some.symm⟩
  refine GromovHausdorff.totallyBounded (C := max D 0) (K := K)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ?_ ?_
  · rintro _ ⟨i, rfl⟩
    obtain ⟨e⟩ := he i
    refine diam_le_of_forall_dist_le (le_max_right _ _) fun x _ y _ ↦ ?_
    rw [← e.symm.dist_eq]
    exact (hD i _ _).trans (le_max_left _ _)
  · rintro _ ⟨i, rfl⟩ n
    obtain ⟨e⟩ := he i
    obtain ⟨s, hs, hd⟩ := e.isApproxIsometry.exists_finset_net (hK n i)
    refine ⟨s, by simpa using hs, fun x _ ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := hd x
    exact mem_iUnion₂.2 ⟨y, hy, by rw [mem_ball]; linarith [half_lt_self (hpos n)]⟩

/-- **Gromov's precompactness theorem**: every sequence of compact metric spaces that is uniformly
totally bounded has a subsequence that converges to a compact metric space (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry* (2001), Theorem 7.4.15). -/
theorem UniformlyTotallyBounded.exists_subseq_tendsto {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [∀ n, CompactSpace (X n)] (h : UniformlyTotallyBounded X) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y), StrictMono φ ∧ CompactSpace Y ∧
      Tendsto (fun n ↦ correspondenceEGHDist (X (φ n)) Y) atTop (𝓝 0) := by
  by_cases hemp : ∃ᶠ n in atTop, IsEmpty (X n)
  · obtain ⟨φ, hφ, hE⟩ := extraction_of_frequently_atTop hemp
    refine ⟨φ, Empty, inferInstance, hφ, inferInstance, ?_⟩
    have h0 (n : ℕ) : correspondenceEGHDist (X (φ n)) Empty = 0 := by
      have := hE n
      have hf : IsApproxIsometry 0 (Equiv.equivOfIsEmpty (X (φ n)) Empty) :=
        ⟨fun x ↦ isEmptyElim x, fun y ↦ isEmptyElim y⟩
      exact nonpos_iff_eq_zero.1 (hf.correspondenceEGHDist_le.trans (by simp))
    simp [h0]
  · rw [not_frequently, eventually_atTop] at hemp
    obtain ⟨m, hm⟩ := hemp
    have hne (n : ℕ) : Nonempty (X (n + m)) := not_isEmpty_iff.1 (hm _ (Nat.le_add_left m n))
    have h' : UniformlyTotallyBounded fun n ↦ X (n + m) := h.comp (· + m)
    have hc : IsCompact (closure (range fun n ↦ toGHSpace (X (n + m)))) :=
      h'.totallyBounded_range.closure.isCompact_of_isClosed isClosed_closure
    obtain ⟨p, -, φ, hφ, hp⟩ := hc.tendsto_subseq (x := fun n ↦ toGHSpace (X (n + m)))
      fun n ↦ subset_closure (mem_range_self n)
    refine ⟨fun n ↦ φ n + m, p.Rep, inferInstance, fun a b hab ↦ by simpa using hφ hab,
      inferInstance, ?_⟩
    rw [← p.toGHSpace_rep] at hp
    exact (tendsto_toGHSpace_iff (X := fun n ↦ X (φ n + m))).1 hp

/-- **Precompact families.** A family of nonempty compact metric spaces is uniformly totally bounded
if and only if its classes form a set with compact closure in the Gromov–Hausdorff space. -/
theorem uniformlyTotallyBounded_iff_isCompact_closure [∀ i, Nonempty (X i)] :
    UniformlyTotallyBounded X ↔ IsCompact (closure (range fun i ↦ toGHSpace (X i))) := by
  refine ⟨fun h ↦ h.totallyBounded_range.closure.isCompact_of_isClosed
    isClosed_closure, fun h ↦ ?_⟩
  have htb : TotallyBounded (range fun i ↦ toGHSpace (X i)) :=
    h.totallyBounded.subset subset_closure
  -- finitely many spaces of the family are `r`-dense in the family
  have hfin (r : ℝ) (hr : 0 < r) : ∃ t : Finset GHSpace, ∀ i, ∃ p ∈ t,
      ∃ f : p.Rep → X i, IsApproxIsometry (2 * r) f := by
    obtain ⟨t, ht, hcov⟩ := totallyBounded_iff.1 htb r hr
    refine ⟨ht.toFinset, fun i ↦ ?_⟩
    obtain ⟨p, hp, hd⟩ := mem_iUnion₂.1 (hcov (mem_range_self i))
    refine ⟨p, by simpa using hp, exists_isApproxIsometry_of_correspondenceEGHDist_lt ?_⟩
    rw [← edist_toGHSpace, p.toGHSpace_rep, edist_comm, edist_lt_ofReal]
    exact hd
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · obtain ⟨t, ht⟩ := hfin 1 one_pos
    refine ⟨∑ p ∈ t, diam (univ : Set p.Rep) + 6, fun i x y ↦ ?_⟩
    obtain ⟨p, hp, f, hf⟩ := ht i
    obtain ⟨x', hx'⟩ := hf.exists_dist_le x
    obtain ⟨y', hy'⟩ := hf.exists_dist_le y
    have h1 : dist x' y' ≤ diam (univ : Set p.Rep) :=
      dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
    have h2 := Finset.single_le_sum (f := fun p : GHSpace ↦ diam (univ : Set p.Rep))
      (fun _ _ ↦ diam_nonneg) hp
    linarith [dist_triangle4 x (f x') (f y') y, dist_comm x (f x'), hf.dist_le x' y']
  · obtain ⟨t, ht⟩ := hfin (ε / 8) (by positivity)
    have hnet (p : GHSpace) : ∃ s : Finset p.Rep, ∀ x, ∃ y ∈ s, dist x y ≤ ε / 2 := by
      obtain ⟨s, hs, hcov⟩ := totallyBounded_iff.1
        (isCompact_univ (X := p.Rep)).totallyBounded (ε / 2) (by positivity)
      refine ⟨hs.toFinset, fun x ↦ ?_⟩
      obtain ⟨y, hy, hd⟩ := mem_iUnion₂.1 (hcov (mem_univ x))
      exact ⟨y, by simpa using hy, (mem_ball.1 hd).le⟩
    choose s hs using hnet
    refine ⟨∑ p ∈ t, (s p).card, fun i ↦ ?_⟩
    obtain ⟨p, hp, f, hf⟩ := ht i
    obtain ⟨s', hs', hd⟩ := hf.exists_finset_net ⟨s p, le_rfl, hs p⟩
    exact ⟨s', hs'.trans (Finset.single_le_sum (f := fun p ↦ (s p).card)
      (fun _ _ ↦ Nat.zero_le _) hp), fun x ↦ (hd x).imp fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩⟩

end Compact

/-! ### Connected spaces -/

/-- **A connected space with an `ε`-net of `N` points has diameter at most `2Nε`.** For points `x`,
`y` the function `d(x, ·)` takes all values between `0` and `d(x, y)`, and these values are covered
by `N` intervals of length `2ε`. -/
theorem dist_le_of_net {X : Type*} [PseudoMetricSpace X] [PreconnectedSpace X] {ε : ℝ}
    (hε : 0 ≤ ε) (s : Finset X) (hs : ∀ x, ∃ y ∈ s, dist x y ≤ ε) (x y : X) :
    dist x y ≤ 2 * s.card * ε := by
  have hcov : Icc 0 (dist x y) ⊆ ⋃ z ∈ s, Icc (dist x z - ε) (dist x z + ε) := fun t ht ↦ by
    have hc : Continuous fun z ↦ dist x z := by fun_prop
    have ht' : t ∈ Icc (dist x x) (dist x y) := by rwa [dist_self]
    obtain ⟨w, rfl⟩ := intermediate_value_univ x y hc ht'
    obtain ⟨z, hz, hd⟩ := hs w
    refine mem_iUnion₂.2 ⟨z, hz, ?_, ?_⟩
    · linarith [dist_triangle x w z]
    · linarith [dist_triangle x z w, dist_comm z w]
  have h1 := (MeasureTheory.measure_mono hcov).trans
    (MeasureTheory.measure_biUnion_finset_le (μ := MeasureTheory.volume) s _)
  simp only [Real.volume_Icc, sub_zero] at h1
  have h2 : ∀ z : X, dist x z + ε - (dist x z - ε) = 2 * ε := fun z ↦ by ring
  simp only [h2, Finset.sum_const, nsmul_eq_mul] at h1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  linarith

/-- For connected spaces, the bound of the diameters in the definition of a uniformly totally
bounded family follows from the condition on the nets. -/
theorem uniformlyTotallyBounded_of_nets {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
    [∀ i, PreconnectedSpace (X i)]
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ i, ∃ s : Finset (X i), s.card ≤ N ∧ ∀ x, ∃ y ∈ s, dist x y ≤ ε) :
    UniformlyTotallyBounded X := by
  refine ⟨?_, h⟩
  obtain ⟨N, hN⟩ := h 1 one_pos
  refine ⟨2 * N, fun i x y ↦ ?_⟩
  obtain ⟨s, hs, hd⟩ := hN i
  have h1 := dist_le_of_net zero_le_one s hd x y
  have h2 : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  linarith

/-- For length spaces, the bound of the diameters in the definition of a uniformly totally bounded
family follows from the condition on the nets (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001), Exercise 7.4.14). -/
theorem uniformlyTotallyBounded_of_nets_of_isLengthSpace {ι : Type*} {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, TauCeti.IsLengthSpace (X i)]
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ i, ∃ s : Finset (X i), s.card ≤ N ∧ ∀ x, ∃ y ∈ s, dist x y ≤ ε) :
    UniformlyTotallyBounded X := by
  have (i : ι) : PreconnectedSpace (X i) := by
    rcases isEmpty_or_nonempty (X i) with hi | hi
    · infer_instance
    · have := TauCeti.IsLengthSpace.pathConnectedSpace (X := X i)
      infer_instance
  exact uniformlyTotallyBounded_of_nets h

end TopComb.MetricConvergence
