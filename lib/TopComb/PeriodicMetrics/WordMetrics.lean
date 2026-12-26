module

public import TopComb.PeriodicMetrics.BoundedDifference
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
import Mathlib.Analysis.Convex.Topology

/-!
# The stable norm of a word metric

Let `S` be a finite set of generators of a lattice `L` in a real vector space `V`, and let
`wordSeminorm S g` be the smallest number of elements of `S ∪ -S` with sum `g`. The unit ball of the
stable norm is the convex hull of `S ∪ -S` (`closedBall_stableNorm_wordSeminorm`), and the word
seminorm differs from its stable norm by a bounded function
(`exists_wordSeminorm_le_stableNorm_add_const`).

The word length is `Group.wordLength`, for the multiplicative form of the group.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercises 8.5.7 and 8.5.8
-/

@[expose] public section

open Filter Module Set Topology Metric
open scoped Pointwise

namespace TopComb.PeriodicMetrics

section Group

variable {G : Type*} [AddCommGroup G] {S : Set G}

private theorem closure_toAdd (hS : AddSubgroup.closure S = ⊤) :
    Subgroup.closure (Multiplicative.toAdd ⁻¹' S) = ⊤ := by
  rw [← AddSubgroup.toSubgroup_closure, hS]
  rfl

/-- The word length of a set `S` of generators of an abelian group, as a seminorm on the group: the
smallest number of elements of `S ∪ -S` with sum `g`. -/
noncomputable def wordSeminorm (S : Set G) (hS : AddSubgroup.closure S = ⊤) :
    AddGroupSeminorm G where
  toFun g := Group.wordLength (Multiplicative.toAdd ⁻¹' S) (Multiplicative.ofAdd g)
  map_zero' := by simp
  add_le' g h := by
    rw [ofAdd_add]
    exact_mod_cast Group.wordLength_mul_le (closure_toAdd hS) _ _
  neg' g := by rw [ofAdd_neg, Group.wordLength_inv]

theorem wordSeminorm_apply (hS : AddSubgroup.closure S = ⊤) (g : G) : wordSeminorm S hS g =
    Group.wordLength (Multiplicative.toAdd ⁻¹' S) (Multiplicative.ofAdd g) := rfl

theorem wordSeminorm_le_one (hS : AddSubgroup.closure S = ⊤) {g : G} (hg : g ∈ S) :
    wordSeminorm S hS g ≤ 1 := by
  rw [wordSeminorm_apply]
  exact_mod_cast Group.wordLength_le_one_of_mem (A := Multiplicative.toAdd ⁻¹' S)
    (a := Multiplicative.ofAdd g) hg

theorem finite_wordSeminorm_le (hS : AddSubgroup.closure S = ⊤) (hfin : S.Finite) (r : ℝ) :
    {g : G | wordSeminorm S hS g ≤ r}.Finite := by
  have h := Group.finite_setOf_wordLength_le (closure_toAdd hS)
    (hfin.preimage Multiplicative.toAdd.injective.injOn) ⌊r⌋₊
  refine (h.preimage Multiplicative.ofAdd.injective.injOn).subset fun g hg ↦ ?_
  exact Nat.le_floor hg

/-- Word metrics are roughly geodesic, with constant `0`. -/
theorem isRoughlyGeodesicSeminorm_wordSeminorm (hS : AddSubgroup.closure S = ⊤) :
    IsRoughlyGeodesicSeminorm 0 (wordSeminorm S hS) := by
  have : Fact (Subgroup.closure (Multiplicative.toAdd ⁻¹' S) = ⊤) := ⟨closure_toAdd hS⟩
  refine isRoughlyGeodesicSeminorm_iff.2 ⟨le_rfl, fun g ↦ ?_⟩
  obtain ⟨N, γ, h0, h1, h⟩ := (Group.isRoughlyGeodesicWith_zero_withWordDist
    (A := Multiplicative.toAdd ⁻¹' S)).2 (.ofGroup 1) (.ofGroup (Multiplicative.ofAdd g))
  refine ⟨N, fun i ↦ (γ i).toGroup.toAdd, by simp [h0], by simp [h1], fun i j hij hj ↦ ?_⟩
  convert h hij hj using 3
  rw [Group.dist_withWordDist, Group.wordDist_def, wordSeminorm_apply, ofAdd_sub, ofAdd_toAdd,
    ofAdd_toAdd, div_eq_inv_mul]

/-- A sum of `m` elements of `S ∪ -S` lies in the `m`-fold of every convex set that contains
`S ∪ -S` and `0`. -/
theorem mem_smul_of_wordSeminorm_le {V : Type*} [AddCommGroup V] [Module ℝ V] (f : G →+ V)
    (hS : AddSubgroup.closure S = ⊤) {K : Set V} (hK : Convex ℝ K) (h0 : (0 : V) ∈ K)
    (hSK : ∀ s ∈ S, f s ∈ K ∧ -f s ∈ K) (g : G) : f g ∈ wordSeminorm S hS g • K := by
  have h (m : ℕ) : ∀ g : G,
      Multiplicative.ofAdd g ∈ Group.symmUnit (Multiplicative.toAdd ⁻¹' S) ^ m →
      f g ∈ (m : ℝ) • K := by
    induction m with
    | zero =>
      intro g hg
      obtain rfl : g = 0 := by simpa using hg
      rw [map_zero]
      exact ⟨0, h0, by simp⟩
    | succ m ih =>
      intro g hg
      rw [pow_succ] at hg
      obtain ⟨a, ha, b, hb, hab⟩ := hg
      have hg' : g = a.toAdd + b.toAdd := (congrArg Multiplicative.toAdd hab).symm
      rw [hg', map_add, Nat.cast_succ, hK.add_smul m.cast_nonneg zero_le_one, one_smul]
      refine add_mem_add (ih _ ha) ?_
      rcases Group.mem_symmUnit_iff.1 hb with hb | hb | rfl
      · exact (hSK _ hb).1
      · have := (hSK (-b.toAdd) hb).2
        simpa using this
      · simpa using h0
  exact h _ g (Group.mem_symmUnit_pow_wordLength (closure_toAdd hS) _)

end Group

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L] {S : Set L}

/-- **The unit ball of the stable norm of a word metric is the convex hull of the generators and
their negatives.** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise
8.5.7.) -/
theorem closedBall_stableNorm_wordSeminorm (hS : AddSubgroup.closure S = ⊤) (hfin : S.Finite)
    (hne : S.Nonempty) :
    {v : V | stableNorm (wordSeminorm S hS) v ≤ 1} = convexHull ℝ ((↑) '' (S ∪ -S)) := by
  set p := wordSeminorm S hS
  set K : Set V := convexHull ℝ ((↑) '' (S ∪ -S)) with hKdef
  have hball : {v : V | stableNorm p v ≤ 1} = (stableNorm p).closedBall 0 1 := by
    ext v; simp [Seminorm.mem_closedBall]
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hsub (s : L) (hs : s ∈ S) : (s : V) ∈ K ∧ -(s : V) ∈ K :=
    ⟨subset_convexHull ℝ _ ⟨s, .inl hs, rfl⟩, subset_convexHull ℝ _ ⟨-s, .inr (by simpa), rfl⟩⟩
  have h0 : (0 : V) ∈ K := by
    obtain ⟨s, hs⟩ := hne
    have := hK (hsub s hs).1 (hsub s hs).2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    simpa using this
  have hKc : IsCompact K := ((hfin.union hfin.neg).image _).isCompact_convexHull ℝ
  refine Subset.antisymm (fun v hv ↦ ?_) ?_
  · obtain ⟨r, D, -, hD, hr⟩ := exists_rounding L
    -- `r (k • v) / k = c k • y k` with `y k ∈ K` and `c k → N v`
    have h1 (k : ℕ) := mem_smul_of_wordSeminorm_le L.subtype.toAddMonoidHom hS hK h0 hsub
      (r ((k : ℝ) • v))
    choose y hy hyv using h1
    obtain ⟨z, hz, φ, hφ, hlim⟩ := hKc.tendsto_subseq hy
    have h2 := (tendsto_rounding_stableNorm p hD hr v).comp hφ.tendsto_atTop
    have h3 := h2.smul hlim
    have h4 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • (r ((k : ℝ) • v) : V)) atTop (𝓝 v) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) ?_
        (tendsto_const_div_atTop_nhds_zero_nat D)
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have : (k : ℝ)⁻¹ • (r ((k : ℝ) • v) : V) - v =
          (k : ℝ)⁻¹ • ((r ((k : ℝ) • v) : V) - (k : ℝ) • v) := by
        rw [smul_sub, inv_smul_smul₀ hk'.ne']
      rw [this, norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hD _) (inv_nonneg.2 hk'.le)
    have h5 : v = stableNorm p v • z := by
      refine tendsto_nhds_unique (h4.comp hφ.tendsto_atTop) (h3.congr fun k ↦ ?_)
      simp only [Function.comp_apply]
      rw [div_eq_inv_mul, mul_smul]
      exact congrArg _ (hyv _)
    rw [h5]
    exact hK.smul_mem_of_zero_mem h0 hz ⟨apply_nonneg _ _, hv⟩
  · rw [hball]
    refine convexHull_min ?_ ((stableNorm p).convex_closedBall 0 1)
    rintro _ ⟨s, hs, rfl⟩
    rw [Seminorm.mem_closedBall, sub_zero]
    refine (stableNorm_le p s).trans ?_
    rcases hs with hs | hs
    · exact wordSeminorm_le_one hS hs
    · rw [← map_neg_eq_map]
      exact wordSeminorm_le_one hS hs

/-- **A word metric differs from its stable norm by a bounded function.** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Exercise 8.5.8.) -/
theorem exists_wordSeminorm_le_stableNorm_add_const (hS : AddSubgroup.closure S = ⊤)
    (hfin : S.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : L, wordSeminorm S hS g ≤ stableNorm (wordSeminorm S hS) g + C :=
  exists_le_stableNorm_add_const (isRoughlyGeodesicSeminorm_wordSeminorm hS)
    (finite_wordSeminorm_le hS hfin)

/-- The stable norm of the word metric of a finite set of generators is a norm. -/
theorem exists_mul_norm_le_stableNorm_wordSeminorm (hS : AddSubgroup.closure S = ⊤)
    (hfin : S.Finite) :
    ∃ a : ℝ, 0 < a ∧ ∀ v : V, a * ‖v‖ ≤ stableNorm (wordSeminorm S hS) v :=
  exists_mul_norm_le_stableNorm (isRoughlyGeodesicSeminorm_wordSeminorm hS)
    (finite_wordSeminorm_le hS hfin)

end TopComb.PeriodicMetrics
