module

public import TopComb.MatroidGeometry.MatroidPolytope
public import TopComb.PerfectGraphs.WeightedColorings
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.FieldSimp
import TopComb.Convex.VPolyhedron

/-!
# The polytope of the clique inequalities and the polytope of the independent sets

Let `G` be a graph with a finite set `V` of vertices. The clique polytope `P(G)` consists of the
points `x` of `ℝ^V` with nonnegative coordinates such that the sum of the coordinates over each
clique is at most `1`. It lies in the cube `[0, 1]^V`, and its integral points are the
characteristic vectors of the independent sets of `G`. So it contains the polytope of the
independent sets, the convex hull of these vectors. The two polytopes are equal if and only if all
vertices of `P(G)` are integral.

They are equal for a perfect graph. For a point `x` of `P(G)` and a number `n` put
`w v = ⌊n x v⌋`. All cliques have at most the weight `n`, and so there are `n` independent sets that
contain every vertex `v` exactly `w v` times. The mean of their characteristic vectors is `w / n`,
which is close to `x`.

## Main results

* `cliquePolytope G`, `independentSetPolytope G`.
* `cliquePolytope_subset_Icc`, `setVec_mem_cliquePolytope_iff`,
  `isIntegral_mem_cliquePolytope_iff`: the integral points of `P(G)`.
* `independentSetPolytope_eq_cliquePolytope_iff`: equality means that `P(G)` has integral vertices.
* `IsPerfectGraph.independentSetPolytope_eq_cliquePolytope`: equality for perfect graphs.
* `independentSetPolytope_eq_cliquePolytope_induce`: equality is inherited by induced subgraphs.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 12.1, 12.1.1 and 12.1.2,
  (ii) ⇒ (iii).
-/

@[expose] public section

open Finset Filter Topology
open TopComb.MatroidGeometry

namespace TopComb

variable {V : Type*} {G : SimpleGraph V} {x : V → ℝ}

/-- **The clique polytope** `P(G)` of a graph `G`: the points with nonnegative coordinates for which
the sum of the coordinates over each clique is at most `1`. -/
def cliquePolytope (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∀ K : Finset V, G.IsClique K → ∑ v ∈ K, x v ≤ 1}

/-- **The polytope of the independent sets** of a graph `G`: the convex hull of their characteristic
vectors. -/
noncomputable def independentSetPolytope (G : SimpleGraph V) : Set (V → ℝ) :=
  familyPolytope {I | G.IsIndepSet I}

theorem le_one_of_mem_cliquePolytope (hx : x ∈ cliquePolytope G) (v : V) : x v ≤ 1 := by
  simpa using hx.2 {v} (by simp)

/-- The clique polytope lies in the unit cube. -/
theorem cliquePolytope_subset_Icc (G : SimpleGraph V) : cliquePolytope G ⊆ Set.Icc 0 1 :=
  fun _ hx => ⟨hx.1, le_one_of_mem_cliquePolytope hx⟩

theorem convex_cliquePolytope (G : SimpleGraph V) : Convex ℝ (cliquePolytope G) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun v => add_nonneg (mul_nonneg ha (hx.1 v)) (mul_nonneg hb (hy.1 v)), fun K hK => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  nlinarith [hx.2 K hK, hy.2 K hK]

theorem isClosed_cliquePolytope (G : SimpleGraph V) : IsClosed (cliquePolytope G) := by
  simp only [cliquePolytope, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
    (isClosed_iInter fun K => isClosed_iInter fun _ => isClosed_le ?_ continuous_const)
  exact continuous_finsetSum _ fun v _ => continuous_apply v

theorem isCompact_cliquePolytope (G : SimpleGraph V) : IsCompact (cliquePolytope G) := by
  refine IsCompact.of_isClosed_subset (s := Set.Icc 0 1) ?_ (isClosed_cliquePolytope G)
    (cliquePolytope_subset_Icc G)
  rw [← Set.pi_univ_Icc]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- The clique polytope of a finite graph is a convex polytope. -/
theorem isPolytope_cliquePolytope [Finite V] (G : SimpleGraph V) :
    Convex.IsPolytope (cliquePolytope G) := by
  have := Fintype.ofFinite V
  refine isPolytope_iff_isConvexPolyhedron_and_isBounded.2
    ⟨?_, (isCompact_cliquePolytope G).isBounded⟩
  let g : V ⊕ {K : Finset V // G.IsClique K} → ((V → ℝ) →ᴬ[ℝ] ℝ) := Sum.elim
    (fun v => (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v).toContinuousAffineMap)
    (fun K => (∑ v ∈ K.1, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ)
      v).toContinuousAffineMap - ContinuousAffineMap.const ℝ (V → ℝ) 1)
  have hg : cliquePolytope G = {x | ∀ i, g i x ≤ 0} := by
    ext x
    simp [g, cliquePolytope]
  exact hg ▸ TauCeti.isConvexPolyhedron_setOf_forall g

/-! ### Integral points -/

/-- The characteristic vector of a set of vertices belongs to the clique polytope if and only if the
set is independent. -/
theorem setVec_mem_cliquePolytope_iff {I : Set V} :
    setVec I ∈ cliquePolytope G ↔ G.IsIndepSet I := by
  classical
  refine ⟨fun h u hu v hv huv hadj => ?_, fun h => ⟨setVec_nonneg I, fun K hK =>
    sum_indicator_le_one_of_isClique hK h⟩⟩
  have := h.2 {u, v} (by simpa using SimpleGraph.isClique_pair.2 fun _ => hadj)
  rw [sum_pair huv, setVec_of_mem hu, setVec_of_mem hv] at this
  norm_num at this

/-- **The integral points** of the clique polytope are the characteristic vectors of the independent
sets. -/
theorem isIntegral_mem_cliquePolytope_iff :
    (x ∈ cliquePolytope G ∧ ∀ v, ∃ z : ℤ, x v = z) ↔
      ∃ I : Set V, G.IsIndepSet I ∧ x = setVec I := by
  constructor
  · rintro ⟨hx, hz⟩
    have h : x = setVec {v | x v = 1} := by
      funext v
      by_cases hv : x v = 1
      · rw [setVec_of_mem (by exact hv), hv]
      · rw [setVec_of_notMem (by exact hv)]
        obtain ⟨z, hz⟩ := hz v
        have h0 := hx.1 v
        have h1 := lt_of_le_of_ne (le_one_of_mem_cliquePolytope hx v) hv
        rw [hz] at h0 h1 ⊢
        have h0' : 0 ≤ z := by exact_mod_cast h0
        have h1' : z < 1 := by exact_mod_cast h1
        rw [show z = 0 by lia, Int.cast_zero]
    exact ⟨_, setVec_mem_cliquePolytope_iff.1 (h ▸ hx), h⟩
  · rintro ⟨I, hI, rfl⟩
    refine ⟨setVec_mem_cliquePolytope_iff.2 hI, fun v => ?_⟩
    by_cases hv : v ∈ I
    · exact ⟨1, by simp [setVec_of_mem hv]⟩
    · exact ⟨0, by simp [setVec_of_notMem hv]⟩

/-- The characteristic vectors of the independent sets are vertices of the clique polytope. -/
theorem setVec_mem_extremePoints_cliquePolytope {I : Set V} (hI : G.IsIndepSet I) :
    setVec I ∈ (cliquePolytope G).extremePoints ℝ :=
  inter_extremePoints_subset_extremePoints_of_subset (cliquePolytope_subset_Icc G)
    ⟨setVec_mem_cliquePolytope_iff.2 hI, setVec_mem_extremePoints_Icc I⟩

/-- The polytope of the independent sets lies in the clique polytope. -/
theorem independentSetPolytope_subset_cliquePolytope (G : SimpleGraph V) :
    independentSetPolytope G ⊆ cliquePolytope G :=
  familyPolytope_subset (convex_cliquePolytope G) fun _ hI => setVec_mem_cliquePolytope_iff.2 hI

theorem isClosed_independentSetPolytope [Finite V] (G : SimpleGraph V) :
    IsClosed (independentSetPolytope G) :=
  (isPolytope_familyPolytope _).isCompact.isClosed

/-- **Integral vertices.** The clique polytope is the polytope of the independent sets if and only
if all its vertices are integral. -/
theorem independentSetPolytope_eq_cliquePolytope_iff [Finite V] :
    independentSetPolytope G = cliquePolytope G ↔
      ∀ x ∈ (cliquePolytope G).extremePoints ℝ, ∀ v, ∃ z : ℤ, x v = z := by
  constructor
  · intro h x hx
    rw [← h, independentSetPolytope, extremePoints_familyPolytope] at hx
    obtain ⟨I, hI, rfl⟩ := hx
    exact (isIntegral_mem_cliquePolytope_iff.2 ⟨I, hI, rfl⟩).2
  · intro h
    refine (independentSetPolytope_subset_cliquePolytope G).antisymm ?_
    rw [← closure_convexHull_extremePoints (isCompact_cliquePolytope G) (convex_cliquePolytope G)]
    refine closure_minimal (convexHull_mono fun x hx => ?_) (isClosed_independentSetPolytope G)
    obtain ⟨I, hI, rfl⟩ := isIntegral_mem_cliquePolytope_iff.1 ⟨hx.1, h x hx⟩
    exact ⟨I, hI, rfl⟩

/-! ### Perfect graphs -/

/-- If `N ≥ 1` independent sets contain every vertex `v` exactly `w v` times, then `w / N` lies in
the polytope of the independent sets. -/
theorem HasIndepCover.div_mem_independentSetPolytope {w : V → ℕ} {N : ℕ} (h : HasIndepCover G w N)
    (hN : N ≠ 0) : (fun v => (w v : ℝ) / N) ∈ independentSetPolytope G := by
  obtain ⟨I, hI, hw⟩ := hasIndepCover_iff_sum.1 h
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have : (fun v => (w v : ℝ) / N) = ∑ i : Fin N, (N : ℝ)⁻¹ • setVec (I i) := by
    funext v
    rw [← hw v, Finset.sum_apply, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun i _ => ?_
    by_cases hv : v ∈ I i <;> simp [setVec, hv]
  rw [this]
  exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) (by simp [hN'])
    fun i _ => setVec_mem_familyPolytope (hI i)

/-- **The polytope of the independent sets of a perfect graph** is given by the inequalities `x ≥ 0`
and `x(K) ≤ 1` for the cliques `K` (D. R. Fulkerson; Theorem 12.1.2, (ii) ⇒ (iii), of J. Matoušek,
*Lectures on Discrete Geometry*). -/
theorem IsPerfectGraph.independentSetPolytope_eq_cliquePolytope [Finite V] (hG : IsPerfectGraph G) :
    independentSetPolytope G = cliquePolytope G := by
  refine (independentSetPolytope_subset_cliquePolytope G).antisymm fun x hx => ?_
  have hlim : Tendsto (fun (n : ℕ) (v : V) => (⌊x v * n⌋₊ : ℝ) / n) atTop (𝓝 x) :=
    tendsto_pi_nhds.2 fun v =>
      (tendsto_nat_floor_mul_div_atTop (hx.1 v)).comp tendsto_natCast_atTop_atTop
  refine (isClosed_independentSetPolytope G).mem_of_tendsto hlim ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  refine ((hG.hasIndepCover fun v => ⌊x v * n⌋₊).mono ?_).div_mem_independentSetPolytope hn
  refine weightedCliqueNum_le_iff.2 fun K hK => ?_
  have h : ((∑ v ∈ K, ⌊x v * n⌋₊ : ℕ) : ℝ) ≤ n := by
    push_cast
    calc ∑ v ∈ K, (⌊x v * n⌋₊ : ℝ) ≤ ∑ v ∈ K, x v * n :=
          sum_le_sum fun v _ => Nat.floor_le (mul_nonneg (hx.1 v) n.cast_nonneg)
      _ = (∑ v ∈ K, x v) * n := (sum_mul _ _ _).symm
      _ ≤ 1 * n := by gcongr; exact hx.2 K hK
      _ = n := one_mul _
  exact_mod_cast h

/-! ### Induced subgraphs -/

/-- If the two polytopes are equal for `G`, then they are equal for each induced subgraph of `G`. -/
theorem independentSetPolytope_eq_cliquePolytope_induce
    (h : independentSetPolytope G = cliquePolytope G) (s : Set V) :
    independentSetPolytope (G.induce s) = cliquePolytope (G.induce s) := by
  classical
  refine (independentSetPolytope_subset_cliquePolytope _).antisymm fun x hx => ?_
  let y : V → ℝ := fun v => if hv : v ∈ s then x ⟨v, hv⟩ else 0
  have hy : y ∈ cliquePolytope G := by
    refine ⟨fun v => ?_, fun K hK => ?_⟩
    · by_cases hv : v ∈ s
      · simpa [y, hv] using hx.1 ⟨v, hv⟩
      · simp [y, hv]
    · have hK' : (G.induce s).IsClique (K.subtype (· ∈ s) : Finset s) := by
        intro a ha b hb hab
        rw [mem_coe, mem_subtype] at ha hb
        exact hK ha hb fun h => hab (Subtype.ext h)
      refine le_trans (le_of_eq ?_) (hx.2 _ hK')
      rw [← sum_filter_of_ne (p := (· ∈ s)) fun v _ hv => by
        by_contra hvs
        exact hv (dite_eq_right hvs), ← sum_subtype_eq_sum_filter]
      exact sum_congr rfl fun a _ => by simp [y]
  rw [← h] at hy
  have key : independentSetPolytope G ⊆
      LinearMap.funLeft ℝ ℝ (Subtype.val : s → V) ⁻¹' independentSetPolytope (G.induce s) := by
    refine familyPolytope_subset ((convex_convexHull ℝ _).linear_preimage _) fun I hI => ?_
    have h1 : LinearMap.funLeft ℝ ℝ (Subtype.val : s → V) (setVec I) =
        setVec (Subtype.val ⁻¹' I : Set s) := by
      funext a
      by_cases ha : a.1 ∈ I <;> simp [LinearMap.funLeft_apply, setVec, ha]
    rw [Set.mem_preimage, h1]
    exact setVec_mem_familyPolytope fun a ha b hb hab =>
      hI ha hb fun h => hab (Subtype.ext h)
  have hxy : LinearMap.funLeft ℝ ℝ (Subtype.val : s → V) y = x := by
    funext a
    simp [LinearMap.funLeft_apply, y]
  exact hxy ▸ key hy

end TopComb
