module

public import TopComb.Homotopy.Truncated
public import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups
public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import TopComb.Cohomology.Powers
public import TopComb.Cohomology.Singular
public import TopComb.Homotopy.TruncatedAux

@[expose] public section

/-!
# Postnikov sections

The Postnikov section `Postnikov.P r X` of a space, built by attaching cells of dimension at least
`r + 2` (for all basepoints at once): the inclusion is `(r + 1)`-connected and the section is
`r`-truncated. Its CW approximation `Postnikov.sectionCW`, and connectivity of maps that are
surjective in cohomology across a gap (`Postnikov.section_connected_of_gap`).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/PostnikovSection.lean`, `TopologicalFLM/PostnikovFactor.lean` (general part),
`TopologicalFLM/HomotopyGap.lean` (general part). `TopologicalFLM/PostnikovSection.lean` generalizes
the tower of `AlgebraicTopology/Homotopy/KillHomotopyGroups.lean` to all basepoints of TauCeti
(TauCetiProject/TauCeti @ d91980bd, Apache-2.0, copyright (c) 2026 the Tau Ceti contributors).
-/

noncomputable section
open Finset
namespace TopComb.Postnikov

open TauCeti CategoryTheory Limits Topology
open scoped Topology.Homotopy
universe u
variable (r : ℕ)
def attaching (Y : TopCat.{u}) : (m : ℕ) → Σ I : Type u,I → (TopCat.diskBoundary m ⟶ Y)
  | 0 => ⟨PEmpty,PEmpty.elim⟩
  | k+1 => ⟨Σ y : Y,{_q : Ω^ (Fin k) Y y // r < k}, fun q =>
      haveI : NeZero k := ⟨by have := q.2.2; omega⟩
      GenLoop.diskBoundaryMap q.2.1⟩
variable (X : TopCat.{u})
def stage : ℕ → TopCat.{u}
  | 0 => X
  | m+1 => cellAttachment (attaching r (stage m) m).2
def step (m : ℕ) : stage r X m ⟶ stage r X (m+1) := cellAttachmentIncl _
def tower := Functor.ofSequence (step r X)
def P : TopCat.{u} := colimit (tower r X)
def eta : X ⟶ P r X := colimit.ι (tower r X) 0
theorem step_eq (m : ℕ) : (tower r X).map (homOfLE (Order.le_succ m)) = step r X m :=
  Functor.ofSequence_map_homOfLE_succ _ m
def cells : TopCat.RelativeCWComplex (eta r X) where
  F := tower r X
  isoBot := Iso.refl _
  incl := (colimit.cocone (tower r X)).ι
  isColimit := colimit.isColimit _
  fac := Category.id_comp _
  attachCells m _ := (cellAttachmentAttachCells _).ofArrowIso
    (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by rw [step_eq]; exact (Category.id_comp _).trans (Category.comp_id _).symm))
theorem high (m) (hm : m ≤ r+1) : IsEmpty ((cells r X).attachCells m (not_isMax m)).ι := by
  change IsEmpty (attaching r (stage r X m) m).1
  cases m with
  | zero => exact inferInstanceAs (IsEmpty PEmpty)
  | succ k => exact ⟨fun q => absurd q.2.2 (by omega)⟩

variable [T2Space X]
instance stage_t2 (m) : T2Space (stage r X m) := by
  induction m with
  | zero => assumption
  | succ m ih => exact instT2SpaceCellAttachment _
instance : T2Space (P r X) := (cells r X).t2Space
theorem connected : (eta r X).hom.IsNConnected (r+1) := by
  let c := cells r X
  let _ := c.toRelCWComplex
  refine ⟨fun y => ?_,fun k hk x => (c.bijective_homotopyGroupMap (high r X) (by simpa using hk) x).1,
    fun k hk x => c.surjective_homotopyGroupMap (high r X) (by simpa using hk) x⟩
  have hA := c.skeletonLT_toRelCWComplex_eq_range (n := r+2) (fun m hm => high r X m (by omega))
  obtain ⟨z,hz⟩ := exists_joined_skeletonLT (n := r+1) hA (Set.subset_univ _) ⟨y,Set.mem_univ _⟩
  obtain ⟨x,hx⟩ := z.2
  exact ⟨x,hx.symm ▸ hz.map continuous_subtype_val⟩

def base (x : X) : (m : ℕ) → stage r X m
  | 0 => x
  | m+1 => step r X m (base x m)
omit [T2Space X] in
theorem base_eq (x : X) (m) : colimit.ι (tower r X) m (base r X x m) = eta r X x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [←ih,←colimit.w (tower r X) (homOfLE (Order.le_succ m)),step_eq];rfl

theorem kills (x : X) {k : ℕ} (hk : r < k) : Subsingleton (π_ k (P r X) (eta r X x)) := by
  have : NeZero k := ⟨by omega⟩
  let z := base r X x (k+1)
  let φ := (attaching r (stage r X (k+1)) (k+1)).2
  have hkill : Subsingleton (π_ k (cellAttachment φ) (cellAttachmentIncl φ z)) := by
    refine subsingleton_of_forall_eq 1 fun b => ?_
    obtain ⟨a,rfl⟩ := surjective_homotopyGroupMap_cellAttachmentIncl φ (N := Fin k) (by simp) z b
    induction a using Quotient.inductionOn with
    | h q => exact map_cellAttachmentIncl_mk_eq_one φ (i := ⟨z,q,hk⟩) rfl
  have : Subsingleton (π_ k (stage r X (k+2)) (base r X x (k+2))) := hkill
  have hs := (cells r X).surjective_homotopyGroupMap_incl_app (n := k+1) (N := Fin k) (by simp) (base r X x (k+2))
  rw [←base_eq r X x (k+2)]
  exact Function.Surjective.subsingleton (α := π_ k (stage r X (k+2)) _) hs

theorem truncated : Truncated.IsType (P r X) r := by
  intro k hk y
  obtain ⟨x,⟨p⟩⟩ := (connected r X).exists_joined y
  have := kills r X x hk
  exact (homotopyGroupEquivOfPath p.symm).subsingleton

end TopComb.Postnikov

end

@[expose] public section

noncomputable section
open Finset
namespace TopComb.Postnikov

open TauCeti ContinuousMap Topology
open scoped Topology.Homotopy
universe u v
variable (r : ℕ) (X : Type u) [TopologicalSpace X]
/-- A CW Postnikov section, also for spaces with several components. -/
abbrev sectionCW := sigmaCWApproximation (P r (TopCat.of X))
variable [CWType X]
def sectionMap : C(X,sectionCW r X) :=
  ((isWeakHomotopyEquivalence_sigmaCWApproximationMap (P r (TopCat.of X))).exists_comp_homotopic
    (eta r (TopCat.of X)).hom).choose
variable [T2Space X]
theorem section_connected : (sectionMap r X).IsNConnected (r+1) := by
  let h := isWeakHomotopyEquivalence_sigmaCWApproximationMap (P r (TopCat.of X))
  apply h.isNConnected_comp_iff.mp
  exact (connected r (TopCat.of X)).of_homotopic (h.exists_comp_homotopic (eta r (TopCat.of X)).hom).choose_spec.symm
omit [CWType X] in
theorem section_truncated : Truncated.IsType (sectionCW r X) r := by
  intro n hn y
  let B := P r (TopCat.of X)
  have := truncated r (TopCat.of X) n hn (sigmaCWApproximationMap B y)
  exact ((isWeakHomotopyEquivalence_sigmaCWApproximationMap B).bijective n y).1.subsingleton

variable {V : Type u} [Fintype V] (K : AbstractSimplicialComplex V)
theorem cw : CWType K.Realization := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let _ := K.realizationCWComplex
  infer_instance
attribute [local instance] cw
end TopComb.Postnikov

end

end

@[expose] public section

noncomputable section

namespace TopComb.Postnikov

open TauCeti CategoryTheory Topology ContinuousMap
open scoped Topology.Homotopy

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWType X]

/-- Vanishing above the truncation degree lets the Postnikov map remain connected
through the whole vanishing range. -/
theorem section_connected_of_gap {r d : ℕ}
    (gap : ∀ k, r < k → k ≤ d → ∀ x : X, Subsingleton (π_ k X x)) :
    (sectionMap r X).IsNConnected (d+1) := by
  have h := section_connected r X
  refine ⟨h.exists_joined,?_,?_⟩
  · intro k hk x
    by_cases hr : k ≤ r
    · exact h.injective k (by omega) x
    have := gap k (by omega) (by omega) x
    exact Function.injective_of_subsingleton _
  · intro k _ x
    by_cases hr : k ≤ r
    · exact h.surjective k (by omega) x
    have := section_truncated r X k (by omega) (sectionMap r X x)
    exact Function.surjective_to_subsingleton _

/-- Across a gap of vanishing homotopy groups, the map to the Postnikov section is surjective on
cohomology in the top degree. -/
theorem gap_surj {r d : ℕ} (gap : ∀ k, r < k → k ≤ d → ∀ x : X, Subsingleton (π_ k X x))
    {R : Type} [CommRing R] (M : ModuleCat.{0} R) :
    Function.Surjective (pull (sectionMap r X) M d) := by
  have : IsIso (pull (sectionMap r X) M d) :=
    (section_connected_of_gap gap).isIso_singularCohomologyMap R R M (Nat.lt_succ_self d)
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

end TopComb.Postnikov

end

end
