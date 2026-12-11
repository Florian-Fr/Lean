module

public import TopComb.Index.DoubleCover
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-!
# Principal covers

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/PrincipalCover.lean` (general part).
-/

noncomputable section
open Finset
namespace TopComb.ConnectedCover

open Set Topology
variable {E B I G : Type*} [TopologicalSpace B] [TopologicalSpace E] [Group G] [MulAction G E]
variable {p : C(E,B)} {τ : C(E,E)}
theorem section_over (hp : IsQuotientCoveringMap p G) (U : Set B) [ContractibleSpace U] :
    ∃ l : C(U,E), ∀ x, p (l x) = x.val := by
  obtain ⟨b, ⟨H⟩⟩ := id_nullhomotopic U
  obtain ⟨e,he⟩ := hp.surjective b
  let K : C(unitInterval × U, B) := ⟨fun z => (H.symm z).val, continuous_subtype_val.comp H.symm.continuous⟩
  have h0 : ∀ x, K (0,x) = p e := fun x => (congrArg Subtype.val (H.symm.apply_zero x)).trans he.symm
  let L := hp.isCoveringMap.liftHomotopy K (ContinuousMap.const U e) h0
  refine ⟨⟨fun x => L (1,x), by fun_prop⟩, fun x => ?_⟩
  exact (congrFun (hp.isCoveringMap.liftHomotopy_lifts K (ContinuousMap.const U e) h0) (1,x)).trans
    (congrArg Subtype.val (H.symm.apply_one x))

variable [Fintype G]
omit [Fintype G] in
def action (hp : IsQuotientCoveringMap p G) (t : G) : C(E,E) :=
  ⟨fun x => t • x,hp.continuous_const_smul t⟩

end TopComb.ConnectedCover
