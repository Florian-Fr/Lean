module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-!
# Counting faces of a separated net

For Theorem 6 of arXiv:2409.05241 a maximal separated subset serves as a net.
The packing estimate below is uniform in the degree of homology.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Finset
open scoped Classical

namespace TopComb.PersistentCech

variable {X : Type*} [MetricSpace X] {ε R : ℝ}

/-- A net whose distinct points have distance strictly greater than `ε`. -/
theorem separated_net (S : Finset X) (hε : 0 < ε) :
    ∃ V : Finset X, V ⊆ S ∧ (∀ x ∈ S, ∃ y ∈ V, dist x y ≤ ε) ∧
      ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ε < dist x y := by
  let A := maximalSeparatedSet ε.toNNReal (S : Set X)
  have hs : A ⊆ S := maximalSeparatedSet_subset
  have ha := S.finite_toSet.subset hs
  have hf : packingNumber ε.toNNReal (S : Set X) ≠ ⊤ :=
    ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr S.finite_toSet)
      (packingNumber_le_encard_self _)
  refine ⟨ha.toFinset, fun x hx => hs (ha.mem_toFinset.mp hx),?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := isCover_maximalSeparatedSet hf (show x ∈ (S : Set X) from hx)
    refine ⟨y,ha.mem_toFinset.mpr hy,?_⟩
    change edist x y ≤ ENNReal.ofReal ε at hxy
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hε.le] at hxy
  · intro x hx y hy hne
    have h := isSeparated_maximalSeparatedSet (ha.mem_toFinset.mp hx)
      (ha.mem_toFinset.mp hy) hne
    change ENNReal.ofReal ε < edist x y at h
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne)] at h

/-- A bound for the size of any cluster of radius `R`. -/
def capacity (d : ℕ) (ε R : ℝ) : ℕ := ⌊(R + ε/2)^d / (ε/2)^d⌋₊

variable {d : ℕ}

theorem local_card (hε : 0 < ε) (hR : 0 ≤ R)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d))
    (hs : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ε < dist x y)
    (hc : ∀ x ∈ V, dist x a ≤ R) : V.card ≤ capacity d ε R := by
  have hd : (V : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun x => ball x (ε/2)) := by
    intro x hx y hy hne
    exact ball_disjoint_ball (by rw [add_halves]; exact (hs x hx y hy hne).le)
  have sub : (⋃ x ∈ V, ball x (ε/2)) ⊆ ball a (R + ε/2) := by
    refine Set.iUnion₂_subset fun x hx p hp => ?_
    rw [mem_ball] at hp ⊢
    linarith [dist_triangle p x a, hc x hx]
  have hv := measureReal_mono (μ := volume) sub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at hv
  have vol (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
      volume.real (ball x r) = r^d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]
  have unit : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  simp only [vol _ (ε/2) (by positivity), vol a (R + ε/2) (by positivity),
    sum_const, nsmul_eq_mul, ← mul_assoc] at hv
  exact Nat.le_floor ((le_div_iff₀ (by positivity : 0 < (ε/2)^d)).mpr
    (le_of_mul_le_mul_right hv unit))

/-- Cover all nonempty simplices by the powersets of the vertex neighborhoods. -/
theorem count_faces {N : ℕ} (V : Finset X) (F : Finset (Finset X))
    (hc : ∀ a ∈ V, (V.filter fun x => dist x a ≤ R).card ≤ N)
    (hf : ∀ σ ∈ F, σ.Nonempty ∧ σ ⊆ V ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ R) :
    F.card ≤ 2^N * V.card := by
  let f := fun a => (V.filter fun x => dist x a ≤ R).powerset
  have h : F ⊆ V.biUnion f := by
    intro σ hσ
    obtain ⟨⟨a,ha⟩,hsub,hpair⟩ := hf σ hσ
    exact mem_biUnion.mpr ⟨a,hsub ha,mem_powerset.mpr fun x hx =>
      mem_filter.mpr ⟨hsub hx,hpair x hx a ha⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul]
  apply sum_le_card_nsmul
  intro a ha
  unfold f
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (hc a ha)

/-- Uniform bound for any choice of the diameter cutoff and net radius. -/
theorem exists_net_capacity (d : ℕ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ V : Finset (EuclideanSpace ℝ (Fin d)), V ⊆ S ∧
      (∀ x ∈ S, ∃ y ∈ V, dist x y ≤ ε) ∧
      ∀ F : Finset (Finset (EuclideanSpace ℝ (Fin d))),
        (∀ σ ∈ F, σ.Nonempty ∧ σ ⊆ V ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ R) →
        F.card ≤ 2 ^ capacity d ε R * S.card := by
  obtain ⟨V,hv,hc,hs⟩ := separated_net S hε
  refine ⟨V,hv,hc,fun F hf => (count_faces V F ?_ hf).trans
    (Nat.mul_le_mul_left _ (card_le_card hv))⟩
  intro a _
  exact local_card hε hR _ a
    (fun x hx y hy => hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    (fun _ hx => (mem_filter.mp hx).2)

theorem exists_net_radius (d : ℕ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) :
    ∃ C : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
      ∃ V : Finset (EuclideanSpace ℝ (Fin d)), V ⊆ S ∧
        (∀ x ∈ S, ∃ y ∈ V, dist x y ≤ ε) ∧
        ∀ F : Finset (Finset (EuclideanSpace ℝ (Fin d))),
          (∀ σ ∈ F, σ.Nonempty ∧ σ ⊆ V ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ R) →
          F.card ≤ C * S.card :=
  ⟨_, exists_net_capacity d hε hR⟩

theorem exists_net (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
      ∃ V : Finset (EuclideanSpace ℝ (Fin d)), V ⊆ S ∧
        (∀ x ∈ S, ∃ y ∈ V, dist x y ≤ ε) ∧
        ∀ F : Finset (Finset (EuclideanSpace ℝ (Fin d))),
          (∀ σ ∈ F, σ.Nonempty ∧ σ ⊆ V ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ 2 * (1 + ε)) →
          F.card ≤ C * S.card :=
  exists_net_radius d hε (by positivity)

end TopComb.PersistentCech
