module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CircleRepresentation
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.ModPDegree
public import TopComb.EquivariantHomotopy.TorusRep.DegreeConstancy

/-!
# Maps of degree one or minus one between homotopy spheres

A map between homotopy spheres of the same dimension is a homotopy equivalence if and only if its
degree is one or minus one (`TopComb.exists_homotopyEquiv_of_isUnit`). The dimensions zero and one
are treated separately.
-/

@[expose] public section

noncomputable section

open ContinuousMap (HomotopyEquiv)

namespace TopComb

open HomotopySphere HomotopyRep ConeCohomology CircleMaps

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A map of degree one or minus one between homotopy spheres** of the same dimension is
homotopic to a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_isUnit {n : ℕ} (hX : HasIndex X (n + 1)) (hY : HasIndex Y (n + 1))
    (a : ConeOrientation X (n + 1)) (b : ConeOrientation Y (n + 1)) (f : C(X, Y))
    (h : IsUnit (coneDegree a b f)) : ∃ e : HomotopyEquiv X Y, f.Homotopic e.toFun := by
  match n with
  | 0 =>
    refine (homotopic_const_or_homotopyEquiv hX hY f).resolve_left fun ⟨y, hy⟩ => ?_
    rw [coneDegree_homotopic a b hy, coneDegree_const] at h
    exact not_isUnit_zero h
  | 1 =>
    let e₀ : HomotopyEquiv Y Circle := hY.some.trans hasIndex_circle.some.symm
    let c := b.push e₀
    have key (a : ConeOrientation X 2) (h : coneDegree a b f = 1) :
        ∃ e : HomotopyEquiv X Y, f.Homotopic e.toFun := by
      have h1 : coneDegree a c (e₀.toFun.comp f) = 1 := by
        rw [coneDegree_comp a b c, b.coneDegree_push, h, one_mul]
      obtain ⟨e, he⟩ := exists_homotopyEquiv_of_coneDegree_eq_one hX a c _ h1
      refine ⟨e.trans e₀.symm, ?_⟩
      change f.Homotopic (e₀.invFun.comp e.toFun)
      rw [he]
      exact (e₀.left_inv.comp (ContinuousMap.Homotopic.refl f)).symm
    rcases Int.isUnit_iff.mp h with h | h
    · exact key a h
    · refine key (a.trans (LinearEquiv.neg ℤ)) ?_
      change -coneDegree a b f = 1
      rw [h, neg_neg]
  | n + 2 =>
    let e : HomotopyEquiv X Y := hX.some.trans hY.some.symm
    let u : C(X, X) := e.invFun.comp f
    have hu : IsUnit (degree (n + 2 + 1) u) := by
      rw [← coneDegree_self hX a, coneDegree_comp a b a]
      exact (isUnit_coneDegree b a e.symm).mul h
    have hu2 : (u.comp u).Homotopic (ContinuousMap.id X) := by
      refine homotopic_of_degree_eq hX (by omega) ?_
      rw [degree_comp, degree_id]
      rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] <;> norm_num
    let e' : HomotopyEquiv X X := ⟨u, u, hu2, hu2⟩
    refine ⟨e'.trans e, ?_⟩
    exact (e.right_inv.comp (ContinuousMap.Homotopic.refl f)).symm

/-- A map of degree one or minus one between homotopy spheres of the same dimension is a weak
homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_of_isUnit {n : ℕ} (hX : HasIndex X (n + 1))
    (hY : HasIndex Y (n + 1)) (a : ConeOrientation X (n + 1)) (b : ConeOrientation Y (n + 1))
    (f : C(X, Y)) (h : IsUnit (coneDegree a b f)) : f.IsWeakHomotopyEquivalence := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_isUnit hX hY a b f h
  exact e.isWeakHomotopyEquivalence.of_homotopic he.symm

end TopComb
