module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere

/-!
# Shellable intervals of thin posets are spheres

* `TopComb.isCombinatorialSphere_orderComplex_Ioo_of_isThinPoset`: if the order complex of an open
  interval of a graded thin poset is shellable, it is a combinatorial sphere. The poset need not have
  a least or a greatest element.

This is a form of a theorem of Danaraj and Klee for shellable pseudomanifolds, applied to the closed
interval, which has a least and a greatest element.

## References

* G. Danaraj, V. Klee, *Shellings of spheres and polytopes*, Duke Math. J. 41 (1974), 443–451.
-/

public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb

/-- A shellable open interval of a thin poset is a sphere. This is a form of the theorem of Danaraj
and Klee; see also `Order.IsThinPoset.isCombinatorialSphere_orderComplex_Ioo` for posets with a
least and a greatest element. -/
theorem isCombinatorialSphere_orderComplex_Ioo_of_isThinPoset {P : Type*}
    [PartialOrder P] [GradeOrder ℕ P] [DecidableEq P] (hP : Order.IsThinPoset P) {x y : P}
    (hxy : x ≤ y) {d : ℕ} (hd : grade ℕ y = grade ℕ x + d + 2)
    (hs : (orderComplex (Set.Ioo x y)).IsShellable d) :
    (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex.IsCombinatorialSphere d := by
  classical
  let _ : GradeOrder ℕ (Set.Icc x y) := Order.gradeOrderOrdConnected Set.ordConnected_Icc
  let _ : BoundedOrder (Set.Icc x y) :=
    { top := ⟨y, hxy, le_rfl⟩
      le_top := fun z => z.2.2
      bot := ⟨x, le_rfl, hxy⟩
      bot_le := fun z => z.2.1 }
  let e : Set.Ioo x y ≃o Set.Ioo (⊥ : Set.Icc x y) ⊤ :=
    { toFun := fun z => ⟨⟨z.1, z.2.1.le, z.2.2.le⟩, z.2.1, z.2.2⟩
      invFun := fun z => ⟨z.1.1, z.2.1, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have h := (hP.Icc x y).isCombinatorialSphere_orderComplex_Ioo hd
    ((Order.OrderIso.isShellable_orderComplex_iff e).mp hs)
  rwa [← Order.OrderIso.map_orderComplex e, isCombinatorialSphere_map_iff e.injective] at h

end TopComb
