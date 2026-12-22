module

public import GHSpheres.KatzModel
public import GHSpheres.KatzQuotient
public import GHSpheres.KatzUnordered
import Mathlib.Analysis.Convex.Contractible

public section

/-!
# Unordered tetrahedra and the rotation orbit

For Remark 5.7 of arXiv:2301.00246, unordered weighted tetrahedra are described
by a set of four unit vectors and a positive overall scale. This scale factor
is contractible. Thus the rotation orbit computes the homotopy type of the space
of unordered spherical tetrahedra.
-/

noncomputable section
namespace GHSpheres.Katz

open Gram Topology
open scoped ContinuousMap

local notation "Scale" => Set.Ioi (0 : ℝ)

variable {q : ℝ} (hcut : q < cutoff)

private def classify : C(Weighted q, Unordered q × Scale) where
  toFun M := (forget (weightedModel hcut M).1, (weightedModel hcut M).2)
  continuous_toFun :=
    (continuous_forget.comp (weightedModel hcut).continuous.fst).prodMk
      (weightedModel hcut).continuous.snd

private theorem quotient_classify : IsQuotientMap (classify hcut) := by
  have h : IsOpenQuotientMap (forget (q := q)) :=
    ⟨forget_surjective, continuous_forget, isOpenMap_forget⟩
  exact (h.prodMap IsOpenQuotientMap.id).isQuotientMap.comp
    (weightedModel hcut).isQuotientMap

private theorem kernel_classify : weightedRel q = Setoid.ker (classify hcut) := by
  apply Setoid.ext
  intro M N
  rw [Setoid.ker_def]
  change (∃ e, M.val * (symmetries e).val = N.val) ↔
    (forget (weightedModel hcut M).1, (weightedModel hcut M).2) =
    (forget (weightedModel hcut N).1, (weightedModel hcut N).2)
  rw [Prod.mk.injEq, forget_eq]
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨hv, hs⟩ := weightedModel_perm hcut e he
    exact ⟨⟨e, hv⟩, hs.symm⟩
  · rintro ⟨⟨e, he⟩, hs⟩
    let L : Weighted q := ⟨M.val * (symmetries e).val, admissible_perm e⟩
    obtain ⟨hv, ht⟩ := weightedModel_perm hcut (M := M) (N := L) e rfl
    have eq : L = N := (weightedModel hcut).injective
      (Prod.ext (Subtype.ext (hv.trans he.symm)) (ht.trans hs))
    exact ⟨e, congrArg Subtype.val eq⟩

/-- The scale survives the quotient by relabeling as an independent positive coordinate. -/
def unorderedScale : weightedOrbit q ≃ₜ (Unordered q × Scale) := by
  unfold weightedOrbit
  rw [kernel_classify hcut]
  exact (quotient_classify hcut).homeomorph

/-- In the interval of Remark 5.7 the unordered spherical tetrahedra have the homotopy
type of the rotation group modulo the tetrahedral rotations. -/
def unorderedEquiv (hq : 1 / 3 < q) (hcut : q < cutoff) :
    Unordered q ≃ₕ Gram.rotationOrbit := by
  have : ContractibleSpace Scale := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, zero_lt_one⟩
  let e := (ContractibleSpace.hequiv Unit Scale).some
  exact (Homeomorph.prodUnique (Unordered q) Unit).symm.toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl _).prodCongr e).trans
      ((unorderedScale hcut).symm.toHomotopyEquiv.trans (weightedOrbitEquiv hq)))

end GHSpheres.Katz
