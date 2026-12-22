module

public import TopComb.TransformationGroups.BorelComparisonNaturality

/-!
# Comparisons over `BG` in the homotopy category

For a map into the product `BG × M`, requiring the triangle to commute up to
homotopy gives the same classes as requiring commutativity and homotopies
strictly over `BG`. The first coordinate may be replaced by `p_N`.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelComparison

open MilnorJoin

universe u

variable {G N M : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace N]
    [TopologicalSpace M] [MulAction G N]

/-- Comparison classes viewed as isomorphisms over `BG` in the homotopy category. -/
def OverClasses (G N M : Type u) [Group G] [TopologicalSpace G] [TopologicalSpace N]
    [TopologicalSpace M] [MulAction G N] :=
  {k : Classes (P G N) (Base G × M) //
    (Classes.mk ContinuousMap.fst).comp k = Classes.mk (p G N) ∧
    ∃ e : ContinuousMap.HomotopyEquiv (P G N) (Base G × M), Classes.mk e.toFun = k}

/-- Replace a first coordinate homotopic to the projection by the projection itself. -/
theorem straighten (e : ContinuousMap.HomotopyEquiv (P G N) (Base G × M))
    (he : (ContinuousMap.fst.comp e.toFun).Homotopic (p G N)) :
    ∃ v : ContinuousMap.HomotopyEquiv (P G N) (Base G × M),
      v.toFun = (p G N).prodMk (ContinuousMap.snd.comp e.toFun) ∧ e.toFun.Homotopic v.toFun := by
  let w := (p G N).prodMk (ContinuousMap.snd.comp e.toFun)
  have hw : e.toFun.Homotopic w :=
    he.prodMk (ContinuousMap.Homotopic.refl (ContinuousMap.snd.comp e.toFun))
  exact ⟨⟨w, e.invFun, ((ContinuousMap.Homotopic.refl _).comp hw.symm).trans e.left_inv,
    (hw.symm.comp (ContinuousMap.Homotopic.refl _)).trans e.right_inv⟩, rfl, hw⟩

/-- Second projection from the homotopy category version of `C(N,M)`. -/
def overSecond (v : OverClasses G N M) : C G N M := by
  refine ⟨(Classes.mk ContinuousMap.snd).comp v.val, ?_⟩
  obtain ⟨e, he⟩ := v.property.2
  have hv := v.property.1
  rw [← he, Classes.comp_mk] at hv ⊢
  obtain ⟨k, hk, -⟩ := straighten e (Classes.mk_eq_iff.mp hv)
  exact ⟨_, k, rfl, hk⟩

/-- A homotopy equivalence over `BG` in the homotopy category is determined up to
homotopy by its second coordinate. -/
theorem overSecond_injective : Function.Injective (overSecond (G := G) (N := N) (M := M)) := by
  intro v w h
  have hv := v.property.1
  have hw := w.property.1
  have hs : (Classes.mk ContinuousMap.snd).comp v.val =
      (Classes.mk ContinuousMap.snd).comp w.val := congrArg Subtype.val h
  obtain ⟨e, he⟩ := v.property.2
  obtain ⟨d, hd⟩ := w.property.2
  apply Subtype.ext
  have hf := hv.trans hw.symm
  rw [← he, ← hd] at hf hs ⊢
  exact Classes.mk_eq_iff.mpr ((Classes.mk_eq_iff.mp hf).prodMk (Classes.mk_eq_iff.mp hs))

/-- Pairing with `p_N` inverts the second projection. -/
theorem overSecond_surjective : Function.Surjective (overSecond (G := G) (N := N) (M := M)) := by
  rintro ⟨v, u, e, rfl, he⟩
  have h : (Classes.mk ContinuousMap.fst).comp (Classes.mk e.toFun) = Classes.mk (p G N) := by
    rw [he]
    rfl
  refine ⟨⟨Classes.mk e.toFun, h, e, rfl⟩, Subtype.ext ?_⟩
  change (Classes.mk ContinuousMap.snd).comp (Classes.mk e.toFun) = Classes.mk u
  rw [he]
  rfl

/-- Equivalence of the ordinary classes over `BG` and the second-coordinate presentation. -/
def overClassesEquiv : OverClasses G N M ≃ C G N M :=
  Equiv.ofBijective overSecond ⟨overSecond_injective, overSecond_surjective⟩

/-- The ordinary and fibrewise formulations of the comparison set agree. -/
def forgetFiberEquiv [IsTopologicalGroup G] [ContinuousSMul G N] :
    FiberClasses G N M ≃ OverClasses G N M :=
  fiberClassesEquiv.trans overClassesEquiv.symm

/-- Forgetting a fibrewise equivalence actually sends it to its ordinary homotopy class. -/
theorem forgetFiberEquiv_mk [IsTopologicalGroup G] [ContinuousSMul G N] (v : ComparisonMap G N M) :
    (forgetFiberEquiv (Quotient.mk (comparisonSetoid G N M) v)).val = Classes.mk v.toFun := by
  let w : OverClasses G N M :=
    ⟨Classes.mk v.toFun, congrArg Classes.mk v.comp_toFun, v.toHomotopyEquiv,
      congrArg Classes.mk (ContinuousMap.ext v.toHomotopyEquiv_apply)⟩
  have h : forgetFiberEquiv (Quotient.mk (comparisonSetoid G N M) v) = w :=
    overClassesEquiv.symm_apply_apply w
  exact congrArg Subtype.val h

end TopComb.BorelComparison
