module

public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The action on the space of closed subsets

Let the group `G` act continuously on the space `X`. Then `G` acts continuously on the space of the
nonempty compact subsets of `X`, by `g A = {g x | x ∈ A}`. For a compact metric space `X` these are
the nonempty closed subsets, and the topology is the one of the Hausdorff metric. For the
homogeneous space `G/H` of a compact group this is the action used by T. tom Dieck, *Transformation
Groups*, in the proof of Theorem I.(5.9), p. 41, and Exercise I.(5.18) 6, p. 45, where the
Hausdorff metric is `d(A, B) = max_a d(a, B) + max_b d(A, b)`.

* `nonemptyCompactsMulAction G X`: the action;
* `continuousSMul_nonemptyCompacts`: it is continuous;
* `stabilizer_singleton_nonemptyCompacts`: the isotropy group of the point `{x}` is `G_x`;
* `hausdorffDist_le_sSup_add_sSup`, `sSup_add_sSup_le_two_mul_hausdorffDist`: the comparison of the
  two expressions for the Hausdorff metric.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace Metric

namespace TopComb

section Action

variable (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X]

/-- The action of `G` on the set of the nonempty compact subsets of the `G`-space `X`, by
`g A = {g x | x ∈ A}`. It is a definition, to be used through `letI`. -/
abbrev nonemptyCompactsMulAction [ContinuousConstSMul G X] : MulAction G (NonemptyCompacts X) where
  smul g A := A.map (fun x ↦ g • x) (continuous_const_smul g)
  one_smul A := by
    refine SetLike.coe_injective (Eq.trans (NonemptyCompacts.coe_map _ _) ?_)
    simp
  mul_smul g h A := by
    refine SetLike.coe_injective ((NonemptyCompacts.coe_map _ _).trans ?_)
    refine Eq.trans ?_ (NonemptyCompacts.coe_map (continuous_const_smul g) _).symm
    refine Eq.trans ?_ (congrArg (image fun x ↦ g • x)
      (NonemptyCompacts.coe_map (continuous_const_smul h) A).symm)
    rw [image_image]
    simp only [mul_smul]

variable {G X}

/-- The set underlying `g A` is the image of `A` under `x ↦ g x`. -/
theorem coe_smul_nonemptyCompacts [ContinuousConstSMul G X] (g : G) (A : NonemptyCompacts X) :
    letI := nonemptyCompactsMulAction G X
    ((g • A : NonemptyCompacts X) : Set X) = (fun x ↦ g • x) '' A :=
  NonemptyCompacts.coe_map _ _

variable (G X) in
/-- **The action on the space of closed subsets is continuous** (T. tom Dieck, *Transformation
Groups*, Exercise I.(5.18) 6, p. 45). If the topological group `G` acts continuously on `X`, then it
acts continuously on the space of the nonempty compact subsets of `X`. -/
theorem continuousSMul_nonemptyCompacts [TopologicalSpace G] [ContinuousSMul G X] :
    letI := nonemptyCompactsMulAction G X
    ContinuousSMul G (NonemptyCompacts X) := by
  let _ := nonemptyCompactsMulAction G X
  refine ⟨?_⟩
  have h : Continuous fun q : (G × NonemptyCompacts X) × X ↦ q.1.1 • q.2 :=
    (continuous_fst.comp continuous_fst).smul continuous_snd
  exact Continuous.nonemptyCompacts_map' (g := fun (p : G × NonemptyCompacts X) x ↦ p.1 • x)
    continuous_snd h

/-- The isotropy group of the one-point set `{x}` is the isotropy group of `x`. -/
theorem stabilizer_singleton_nonemptyCompacts [ContinuousConstSMul G X] (x : X) :
    letI := nonemptyCompactsMulAction G X
    stabilizer G ({x} : NonemptyCompacts X) = stabilizer G x := by
  let _ := nonemptyCompactsMulAction G X
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← SetLike.coe_injective.eq_iff,
    coe_smul_nonemptyCompacts]
  simp

end Action

section Metric

variable {X : Type*} [PseudoMetricSpace X] {A B : Set X}

/-- The Hausdorff distance of compact sets is at most `max_a d(a, B) + max_b d(A, b)`. -/
theorem hausdorffDist_le_sSup_add_sSup (hA : IsCompact A) (hB : IsCompact B) :
    hausdorffDist A B ≤ sSup ((fun a ↦ infDist a B) '' A) + sSup ((fun b ↦ infDist b A) '' B) := by
  have h1 : 0 ≤ sSup ((fun a ↦ infDist a B) '' A) :=
    Real.sSup_nonneg (by rintro _ ⟨a, -, rfl⟩; exact infDist_nonneg)
  have h2 : 0 ≤ sSup ((fun b ↦ infDist b A) '' B) :=
    Real.sSup_nonneg (by rintro _ ⟨b, -, rfl⟩; exact infDist_nonneg)
  refine hausdorffDist_le_of_infDist (add_nonneg h1 h2) (fun a ha ↦ ?_) fun b hb ↦ ?_
  · exact (le_csSup (hA.image (continuous_infDist_pt B)).bddAbove ⟨a, ha, rfl⟩).trans
      (le_add_of_nonneg_right h2)
  · exact (le_csSup (hB.image (continuous_infDist_pt A)).bddAbove ⟨b, hb, rfl⟩).trans
      (le_add_of_nonneg_left h1)

/-- For nonempty compact sets, `max_a d(a, B) + max_b d(A, b)` is at most twice the Hausdorff
distance. -/
theorem sSup_add_sSup_le_two_mul_hausdorffDist (hA : IsCompact A) (hB : IsCompact B)
    (hA' : A.Nonempty) (hB' : B.Nonempty) :
    sSup ((fun a ↦ infDist a B) '' A) + sSup ((fun b ↦ infDist b A) '' B) ≤
      2 * hausdorffDist A B := by
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hA' hB' hA.isBounded hB.isBounded
  rw [two_mul]
  refine add_le_add (csSup_le (hA'.image _) ?_) (csSup_le (hB'.image _) ?_)
  · rintro _ ⟨a, ha, rfl⟩
    exact infDist_le_hausdorffDist_of_mem ha hfin
  · rintro _ ⟨b, hb, rfl⟩
    rw [hausdorffDist_comm]
    exact infDist_le_hausdorffDist_of_mem hb (by rwa [hausdorffEDist_comm])

end Metric

end TopComb
