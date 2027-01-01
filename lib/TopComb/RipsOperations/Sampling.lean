module

public import TopComb.RipsOperations.Small
public import TopComb.RipsCone.Main

/-!
# Sampling and projection for the round metric models

All comparisons at positive scales use one finite sample in the Rips
complex at scale π/20. The projection maps are the canonical barycenter
maps on scales below π/2. The metric contraction is used both to kill
the sample and to control transitions starting beyond π/2.
-/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex Metric
open TopComb.OperationStability TopComb.Persistence
open Real NormedSpace
open scoped Classical RealInnerProductSpace

namespace TopComb.RipsOperations

/-- Geometric comparisons used in the homology interleaving. -/
structure Sampling (X : Type) [MetricSpace X] where
  /-- Compactness supplies a finite sample. -/
  compact : CompactSpace X
  /-- Projection onto the original space. -/
  project : ∀ {s}, s < cutoff → C(VR X s, X)
  /-- Projected points stay close to every supporting vertex. -/
  near : ∀ {s} (h : s < cutoff) z, ∀ i ∈ z.val.support, dist i.val (project h z) < s
  /-- The projection does not depend on which scale contains the simplex. -/
  natural : ∀ {s t} (h : s ≤ t) (ht : t < cutoff) z,
    project ht (inc X h z) = project (h.trans_lt ht) z
  /-- Short displacements give a homotopy. -/
  short : ∀ f : C(X, X), (∀ x, dist x (f x) < cutoff) → (ContinuousMap.id X).Homotopic f
  /-- The geodesic contraction to a pole. -/
  cone : ∀ {s t} (_ : 0 < s) (h : s ≤ t), s < 3*t - 2*π →
    ∃ x : VR X t, (inc X h).Homotopic (ContinuousMap.const _ x)

variable {X : Type} [MetricSpace X] {s t : ℝ} {n : ℕ}

/-- Sampling data for a sphere of positive dimension. -/
def Round.sampling (S : Round X n) (hn : 1 ≤ n) : Sampling X where
  compact := S.coord.symm.compactSpace
  project := S.project
  near := S.project_close
  natural := S.natural
  short := S.homotopic
  cone := S.cone hn

theorem cutoff_le : cutoff ≤ 2 * π / 3 := by unfold cutoff; linarith [pi_pos]

/-- Sampling data for the real projective metric. -/
def Projective.sampling (P : Projective X n) (hn : 1 ≤ n) : Sampling X where
  compact := P.coord.symm.compactSpace
  project h := (P.coord.symm : C(TauCeti.RealProjectiveSpace n, X)).comp
    (P.center (h.le.trans cutoff_le))
  near h := P.near (h.le.trans cutoff_le)
  natural h ht z := congrArg P.coord.symm (P.natural h (ht.le.trans cutoff_le) z)
  short := P.homotopic
  cone := P.cone hn

namespace Sampling

variable (S : Sampling X)

include S in
theorem exists_sample :
    ∃ f : C(X, VR X fine), ∀ x, ∀ i ∈ (f x).val.support, dist x i.val < fine / 2 := by
  have := S.compact
  exact sample X fine_pos (by linarith [fine_pos]) (by linarith)

/-- A single choice of finite sample for all shifts. -/
def points := S.exists_sample.choose

theorem points_close (x) (i) (hi : i ∈ (S.points x).val.support) :
    dist x i.val < fine / 2 := S.exists_sample.choose_spec x i hi

theorem retract (ht : fine ≤ t) (ha : t < cutoff) :
    (ContinuousMap.id X).Homotopic ((S.project ha).comp ((inc X ht).comp S.points)) := by
  apply S.short
  intro x
  obtain ⟨i, hi⟩ := support_nonempty (S.points x)
  simp only [ContinuousMap.comp_apply, S.natural]
  apply (dist_triangle _ i.val _).trans_lt
  have hp := S.points_close x i hi
  have hq := S.near (ht.trans_lt ha) (S.points x) i hi
  unfold cutoff fine at *
  linarith [pi_pos]

theorem factor (hs : 0 < s) (ha : s < cutoff) :
    (inc X (forward s)).Homotopic
      ((inc X (before_twice hs)).comp (S.points.comp (S.project ha))) := by
  apply segment
  intro z i hi j hj
  obtain ⟨a, h₁, ea⟩ := mem_inc (forward s) z hi
  obtain ⟨b, h₂, eb⟩ := mem_inc (before_twice hs) (S.points (S.project ha z)) hj
  rw [← ea, ← eb]
  apply (dist_triangle _ (S.project ha z) _).trans_lt
  have hp := S.points_close (S.project ha z) b h₂
  have hq := S.near ha z a h₁
  unfold step fine at *
  linarith [pi_pos]

include S in
theorem late (hs : cutoff ≤ s) :
    ∃ x : VR X (s + step + step),
      (inc X (forward s)).Homotopic (ContinuousMap.const _ x) := by
  apply S.cone _ (forward s)
  · unfold cutoff at hs
    unfold step
    linarith [pi_pos]
  · unfold cutoff at hs
    linarith [pi_pos]

include S in
theorem dies (h : fine ≤ t) (ht : cutoff + step ≤ t) :
    ∃ x : VR X t, (inc X h).Homotopic (ContinuousMap.const _ x) := by
  apply S.cone fine_pos h
  unfold cutoff step at ht
  unfold fine
  linarith [pi_pos]

end Sampling

end TopComb.RipsOperations
