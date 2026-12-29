module

public import TopComb.HSpaceComplexity.Cells
public import TopComb.HSpaceComplexity.Exhaustion
public import TopComb.HSpaceComplexity.Contraction
public import TauCeti.Topology.CWComplex.Classical.Normal

@[expose] public section

/-!
# Homotopy division in a connected CW H-space

Gluing takes place on the first factor, with the second point retained as
a parameter. No CW structure on the ordinary product is needed.
-/

noncomputable section

universe u

namespace TopComb.HSpaceComplexity

open Set Topology ContinuousMap
open scoped unitInterval

open Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [ConnectedSpace X]

/-- A continuous family of differences, assuming only a left unit up to homotopy. -/
theorem difference (m : C(X × X, X)) (e : X)
    (L : (m.comp ((const X e).prodMk (ContinuousMap.id X))).Homotopic (ContinuousMap.id X)) :
    ∃ D : C(X × X, X), (m.comp (ContinuousMap.fst.prodMk D)).Homotopic ContinuousMap.snd := by
  have patch (n) : ∃ V, IsOpen V ∧ layers X (n + 1) \ layers X n ⊆ V ∧
      Patch (Valid m) ((Prod.fst : X × X → X) ⁻¹' V) := by
    obtain ⟨V, op, s, h⟩ := layer_neighborhood n e
    exact ⟨V, op, s, patch_of_contraction h L⟩
  have zero : layers X 0 = ∅ := by
    unfold layers
    rw [Nat.cast_zero, skeletonLT_zero_eq_base]
  have cl (n) : IsClosed (layers X n) := (skeletonLT (univ : Set X) n).closed'
  have cover (x) : ∃ n, x ∈ layers X n := by
    obtain ⟨j, h⟩ := TauCeti.exists_mem_skeletonLT_add 0 (mem_univ x)
    exact ⟨0 + j, h⟩
  have : Nonempty (X × C(I, X)) := ⟨e, const I e⟩
  obtain ⟨f, h⟩ := solution (p := ContinuousMap.fst) (layers X) zero cl cover patch
  exact ⟨ContinuousMap.fst.comp f, ⟨{
    toFun q := (f q.2).2 q.1
    continuous_toFun := (f.continuous.snd.comp continuous_snd).eval continuous_fst
    map_zero_left z := (h z).1
    map_one_left z := (h z).2 }⟩⟩

/-- The difference map of §3 for a connected CW H-space. -/
theorem hSpace_difference (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [ConnectedSpace X] [HSpace X] :
    ∃ D : C(X × X, X),
      (HSpace.hmul.comp (ContinuousMap.fst.prodMk D)).Homotopic ContinuousMap.snd :=
  difference HSpace.hmul HSpace.e ⟨HSpace.eHmul.toHomotopy⟩

end TopComb.HSpaceComplexity
