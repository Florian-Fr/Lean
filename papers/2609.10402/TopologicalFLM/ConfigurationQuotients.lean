module

public import TopologicalFLM.CoverDetection
public import TopologicalFLM.LocalDimension
public import TauCeti.Topology.Constructions.Pi

@[expose] public section
noncomputable section

namespace TopologicalFLM.ConnectedCover

open TauCeti Topology CategoryTheory ContinuousMap Postnikov EquivariantMorse Set

/-- A nonzero class generated in degrees at most `r` on a finite principal cover
bounds the number of vertices in any homotopy triangulation of its base. -/
theorem cover_generated_bound {G E B V : Type} [Group G] [Fintype G] [TopologicalSpace E]
    [TopologicalSpace B] [MulAction G E] [Fintype V] (K : AbstractSimplicialComplex V)
    {p : C(E,B)} (hp : IsQuotientCoveringMap p G) (e : HomotopyEquiv K.Realization B)
    {r d : ℕ} (hr : 1 ≤ r) (hd : 0 < d) {M : ModuleCat.{0} ℤ} {x : H E M d}
    (gen : Generated E r M d x) (hx : x ≠ 0) : Estimates r d (Fintype.card V) := by
  classical
  let P := Pull hp e.toFun
  let s := Pull.snd hp e.toFun
  have hq := Pull.quotient hp e.toFun
  obtain ⟨j,_,⟨H₁,_⟩,⟨H₂,_⟩⟩ := covers_lift G E B K.Realization p hp e
  let eq : HomotopyEquiv P E := ⟨s,j,⟨H₂⟩,⟨H₁⟩⟩
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let _ := K.realizationCWComplex
  have : T2Space P := hq.isCoveringMap.t2Space
  let _ : CWComplex (univ : Set P) := cwComplexPreimage (univ : Set K.Realization) hq.isCoveringMap
  let f := sectionMap r P
  have surj : Surj r f := by
    intro R _ A n hn
    have : IsIso (pull f A n) := (section_connected r P).isIso_singularCohomologyMap R R A (show n < r+1 by omega)
    exact (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨y,hy⟩ := (gen.map s).lift surj
  exact cover_detection K hq hr hd (section_truncated r P) f (x := y) (hy ▸ pull_ne eq hx)

end TopologicalFLM.ConnectedCover

namespace TopologicalFLM.Geometry

open TauCeti Topology ContinuousMap Postnikov ConnectedCover

/-- Unordered configurations of `n` points in Euclidean `q`-space. -/
abbrev UnorderedEuclidean (q n : ℕ) := MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Conf q n)

private theorem configuration_cover (q n : ℕ) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (Conf q n))) (Equiv.Perm (Fin n)) := by
  let G := Equiv.Perm (Fin n)
  let _ : ContinuousConstSMul G (Conf q n) := ⟨fun g => by
    have hc : Continuous (fun x : Conf q n => x.val ∘ g.symm) :=
      continuous_pi fun i => (continuous_apply (g.symm i)).comp continuous_subtype_val
    exact hc.subtype_mk (fun x => x.property.comp g.symm.injective)⟩
  have : LocallyCompactSpace (Conf q n) := (isOpen_setOf_injective (κ := Fin n) (X := Vec q)).locallyCompactSpace
  have : IsCancelSMul G (Conf q n) := isCancelSMul_iff_eq_one_of_smul_eq.mpr (by
    intro g x h
    apply Equiv.ext
    intro i
    have hh := congrFun (congrArg Subtype.val h) (g i)
    change x.val (g.symm (g i)) = x.val (g i) at hh
    change g i = i
    exact (x.property ((congrArg x.val (g.left_inv i)).symm.trans hh)).symm)
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The ordered-configuration lower bound descends to unordered configurations in all
Euclidean dimensions at least two. The independent circle or sphere directions are
detected by the cohomology of the finite ordering cover. -/
theorem unordered_euclidean {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (q n : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n)
    (e : HomotopyEquiv K.Realization (UnorderedEuclidean q n)) :
    Estimates (q-1) ((q-1)*(n-1)) (Fintype.card V) := by
  cases q with | zero => omega | succ d =>
  cases n with | zero => omega | succ m =>
  obtain ⟨x,g,hx⟩ := dir_top d m (by omega) (by omega)
  let p : C(Conf (d+1) (m+1),UnorderedEuclidean (d+1) (m+1)) := ⟨Quotient.mk _,continuous_quot_mk⟩
  simp only [Nat.add_sub_cancel,mul_comm d m]
  exact cover_generated_bound K (p := p) (configuration_cover _ _) e (by omega)
    (Nat.mul_pos (by omega) (by omega)) (g.map (read d m)) (pull_retract _ _ (retract d m) hx)

/-- The planar braid-space application of §4.5. -/
theorem unordered_unconditional {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (n : ℕ) (hn : 2 ≤ n) (e : HomotopyEquiv K.Realization (Unordered n)) :
    Estimates 1 (n-1) (Fintype.card V) := by
  simpa using unordered_euclidean K 2 n (by decide) hn e

end TopologicalFLM.Geometry
