module

public import TopComb.TransformationGroups.BorelComparisonFiber

/-!
# Classes over the classifying space

The set `C(N,M)` of tom Dieck I(8.19) can also be written directly in terms of
fibre homotopy equivalences `P N → BG × M`, identified by homotopies over `BG`.
Projection onto `M` identifies this quotient with the second-coordinate model.
-/

@[expose] public section

noncomputable section

open TauCeti

namespace TopComb.BorelComparison

open MilnorJoin

universe u

variable {G N M : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace N]
  [TopologicalSpace M] [MulAction G N]

/-- The maps over `BG` in the comparison problem, equipped with fibre homotopy inverses. -/
abbrev ComparisonMap (G N M : Type u) [Group G] [TopologicalSpace G] [TopologicalSpace N]
    [TopologicalSpace M] [MulAction G N] :=
  FiberHomotopyEquiv (p G N) (ContinuousMap.fst : C(Base G × M, Base G))

/-- Classes of the forward maps up to homotopy over `BG`. -/
def comparisonSetoid (G N M : Type u) [Group G] [TopologicalSpace G] [TopologicalSpace N]
    [TopologicalSpace M] [MulAction G N] : Setoid (ComparisonMap G N M) where
  r f g := f.toFun.HomotopicWith g.toFun (fun k => ContinuousMap.fst.comp k = p G N)
  iseqv := ⟨fun f => ContinuousMap.HomotopicWith.refl f.toFun f.comp_toFun,
    fun h => h.symm, fun h k => h.trans k⟩

/-- The fibre homotopy classes of comparisons `P N → BG × M`. -/
def FiberClasses (G N M : Type u) [Group G] [TopologicalSpace G] [TopologicalSpace N]
    [TopologicalSpace M] [MulAction G N] :=
  Quotient (comparisonSetoid G N M)

/-- Only the second coordinate of a map over `BG` is variable. -/
theorem pair_second (f : C(P G N, Base G × M)) (hf : ContinuousMap.fst.comp f = p G N) :
    (p G N).prodMk (ContinuousMap.snd.comp f) = f :=
  ContinuousMap.ext fun x => Prod.ext (ContinuousMap.congr_fun hf x).symm rfl

/-- A homotopy of second coordinates is equivalent to a homotopy through maps over `BG`. -/
theorem over_iff_second {f g : C(P G N, Base G × M)} (hf : ContinuousMap.fst.comp f = p G N)
    (hg : ContinuousMap.fst.comp g = p G N) :
    f.HomotopicWith g (fun k => ContinuousMap.fst.comp k = p G N) ↔
      (ContinuousMap.snd.comp f).Homotopic (ContinuousMap.snd.comp g) := by
  constructor
  · rintro ⟨H⟩
    exact (ContinuousMap.Homotopic.refl _).comp ⟨H.toHomotopy⟩
  · rintro ⟨H⟩
    let K := (ContinuousMap.Homotopy.refl (p G N)).prodMk H
    exact ⟨⟨K.cast (pair_second f hf) (pair_second g hg), fun _ => rfl⟩⟩

/-- Take the second coordinate of a fibre homotopy equivalence. -/
def second (v : ComparisonMap G N M) : C G N M :=
  ⟨Classes.mk (ContinuousMap.snd.comp v.toFun), _, v.toHomotopyEquiv, rfl,
    (ContinuousMap.ext v.toHomotopyEquiv_apply).trans (pair_second v.toFun v.comp_toFun).symm⟩

/-- The fibrewise relation defining `FiberClasses` is detected exactly on `M`. -/
theorem second_eq_iff {v w : ComparisonMap G N M} :
    second v = second w ↔ (comparisonSetoid G N M).r v w := by
  apply Iff.trans Subtype.ext_iff
  exact Classes.mk_eq_iff.trans (over_iff_second v.comp_toFun w.comp_toFun).symm

variable [IsTopologicalGroup G] [ContinuousSMul G N]

/-- Each comparison class is represented by a fibre homotopy equivalence. -/
theorem second_surjective : Function.Surjective (second (G := G) (N := N) (M := M)) := by
  rintro ⟨c, hc⟩
  obtain ⟨u, v, rfl, hv⟩ := hc
  have hu := (tests_iff_pair u).mpr ⟨v, hv⟩
  obtain ⟨w, hw⟩ := (tests_iff_fiber u).mp hu
  refine ⟨w, Subtype.ext ?_⟩
  change Classes.mk (ContinuousMap.snd.comp w.toFun) = Classes.mk u
  rw [hw]
  rfl

/-- The description of `C(N,M)` by actual maps over `BG` agrees with the one by
ordinary homotopy classes of second coordinates. -/
def fiberClassesEquiv : FiberClasses G N M ≃ C G N M :=
  Equiv.ofBijective (Quotient.lift second (fun _ _ h => second_eq_iff.mpr h)) (by
    constructor
    · rintro ⟨v⟩ ⟨w⟩ he
      exact Quotient.sound (second_eq_iff.mp he)
    · intro c
      obtain ⟨v, rfl⟩ := second_surjective c
      exact ⟨Quotient.mk _ v, rfl⟩)

/-- Evaluation on a representative of the fibre homotopy class. -/
theorem fiberClassesEquiv_mk (v : ComparisonMap G N M) :
    fiberClassesEquiv (Quotient.mk (comparisonSetoid G N M) v) = second v := rfl

end TopComb.BorelComparison
