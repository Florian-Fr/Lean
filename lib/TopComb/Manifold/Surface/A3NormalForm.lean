module

public import TopComb.Manifold.Surface.A3HandleOne
public import TopComb.Manifold.Surface.A1SingleHandle
public import TopComb.Manifold.Surface.A2Merge

/-!
# The normal form of closed surfaces

Half A3 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of arXiv:2107.09816):
the property "`(X, B)` has a polygon complex model" (`HasModel`: a polygon complex with at least
two edges on each disc and with boundary cycles, homeomorphic to `X` with `B` onto its free
boundary) is closed under attaching single handles in dimension `2`
(`singleHandleClosed_hasModel`), and a compact connected Hausdorff space with a model and empty
boundary is homeomorphic to a polygon model. With the induction over the handles of a Morse
function (half A1) this proves `SurfaceNormalFormStatement`: every compact connected smooth
surface without boundary is homeomorphic to a polygon with its edges identified in pairs.

## Main results

* `TopComb.Surface.singleHandleClosed_hasModel`
* `TopComb.Surface.singleHandleModelStatement`
* `TopComb.Surface.surfaceNormalFormStatement`
-/

@[expose] public section

open Set Topology Function CategoryTheory Limits

noncomputable section

universe u

namespace TopComb.Surface

/-- `(X, B)` has a polygon complex model. -/
def HasModel (X : Type u) [TopologicalSpace X] (B : Set X) : Prop := Nonempty (Model X B)

/-- The empty polygon complex. -/
def emptyComplex : PolyComplex where
  ι := Empty
  e j := j.elim
  e_pos j := j.elim
  pair := id
  inv _ := false
  pair_lt x := x.1.elim
  pair_pair x := x.1.elim
  inv_pair x := x.1.elim

instance : IsEmpty emptyComplex.Pt := ⟨fun p => p.1.elim⟩

instance : IsEmpty emptyComplex.Space :=
  inferInstanceAs (IsEmpty (Quot emptyComplex.Rel))

/-- A homeomorphism between empty spaces. -/
def homeomorphOfIsEmpty' (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [IsEmpty X]
    [IsEmpty Y] : X ≃ₜ Y where
  toEquiv := Equiv.equivOfIsEmpty X Y
  continuous_toFun := continuous_def.2 fun s _ => by
    rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]; exact isOpen_empty
  continuous_invFun := continuous_def.2 fun s _ => by
    rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]; exact isOpen_empty

/-- **Polygon complex models are closed under attaching single handles.** -/
theorem singleHandleClosed_hasModel : SingleHandleClosed 2 HasModel.{u} where
  of_isEmpty X _ _ B := ⟨⟨emptyComplex, homeomorphOfIsEmpty' X _,
    by rw [Set.eq_empty_of_isEmpty B, image_empty]; exact (Set.eq_empty_of_isEmpty _).symm,
    fun j => j.elim,
    { cyc := []
      ne_nil := by simp
      free := by simp
      link := by simp
      nodup_edge := by simp
      nodup_start := by simp
      cover := fun f _ _ => f.1.elim }⟩⟩
  of_homeomorph X Y _ _ e B := by
    rintro ⟨M⟩
    refine ⟨⟨M.C, e.symm.trans M.e, ?_, M.two, M.bd⟩⟩
    rw [show ⇑(e.symm.trans M.e) '' (e '' B) = M.e '' B by ext y; simp]
    exact M.he
  of_isPushout X Y _ _ _ _ _ _ k hk B B' α χ j sq hemb hαB hχB hjB := by
    rintro ⟨M⟩
    interval_cases k
    · exact exists_model_zero B B' α χ j sq hemb.injective hχB hjB M
    · exact exists_model_one B B' α χ j sq hemb.injective hαB hχB hjB M
    · exact exists_model_two B B' α χ j sq hemb.injective hαB hχB hjB M

/-- **The interface of halves A2 and A3 holds**: the single-handle closure property with the
polygon models at the top. -/
theorem singleHandleModelStatement : SingleHandleModelStatement.{u} := by
  refine ⟨HasModel, singleHandleClosed_hasModel, fun X _ _ _ _ ⟨M⟩ => ?_⟩
  have hfb : M.C.freeBoundary = ∅ := by rw [← M.he, image_empty]
  have hcl : M.C.IsClosed := by
    intro x hx hfree
    have : M.C.proj (M.C.point x 0) ∈ M.C.freeBoundary :=
      ⟨x, hx, hfree, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    rw [hfb] at this
    exact this
  have : ConnectedSpace M.C.Space := M.e.surjective.connectedSpace M.e.continuous
  obtain ⟨n, w, ⟨E⟩⟩ := M.C.exists_homeomorph_polygon hcl M.two
  exact ⟨n, w, ⟨M.e.trans E⟩⟩

/-- **The normal form of closed surfaces**: every compact connected smooth surface without
boundary is homeomorphic to a polygon with its edges identified in pairs. -/
theorem surfaceNormalFormStatement : SurfaceNormalFormStatement.{u} :=
  surfaceNormalFormStatement_of_singleHandleModelStatement singleHandleModelStatement

end TopComb.Surface
