module

public import TopComb.Probability.RandomGraph.ActualCrosspolytopeTerminal
public import TopComb.Simplicial.OrientedChains
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Integral top-dimensional homology of the collapsed flag complex

A finite complex of dimension at most d has free integral d-th homology:
its degree-d boundaries vanish, so its homology equals a submodule of a
finite free chain module. High collapses at d≥2 preserve every vertex,
giving an actual abstract terminal complex. The collapse deformation
and the verified simplicial–singular comparison transfer the conclusion
to the original realization.
-/

@[expose] public section
noncomputable section

open Set Finset CategoryTheory AlgebraicTopology
open AbstractSimplicialComplex TopComb.SetChain TauCeti
open scoped ContinuousMap

namespace TopComb.RandomGraph

variable {V : Type} [Fintype V] [LinearOrder V]

omit [Fintype V] in
/-- Top-dimensional homology has no boundaries if there are no
faces in the next dimension. -/
theorem topBoundaries_eq_bot {S : Set (Finset V)} {d : ℕ}
    (hdim : ∀ s ∈ S, s.card ≤ d+1) :
    boundaries ℤ S d = ⊥ := by
  have hfaces : faces S (d+2) = ∅ := by
    ext s
    constructor
    · intro h
      exact False.elim (by have := hdim s h.1; have := h.2; omega)
    · exact False.elim
  simp [boundaries,hfaces,Finsupp.supported_empty]

/-- The homology of a finite face set in top dimension is free over ℤ. -/
theorem free_topRedHom {S : Set (Finset V)} {d : ℕ}
    (hdim : ∀ s ∈ S, s.card ≤ d+1) : Module.Free ℤ (RedHom ℤ S d) := by
  have hb := topBoundaries_eq_bot hdim
  have hinj : Function.Injective (homClass ℤ S d) := by
    intro z w h
    apply Subtype.ext
    have hh := homClass_eq_iff.mp h
    rw [hb,Submodule.mem_bot] at hh
    exact sub_eq_zero.mp hh
  let e := LinearEquiv.ofBijective (homClass ℤ S d) ⟨hinj,homClass_surjective d⟩
  have : Module.Free ℤ (cycles ℤ S d) := inferInstance
  exact Module.Free.of_equiv e

/-- The terminal complex of a sequence of high collapses retains all
vertices when d≥2. -/
def highCollapseTerminalAbstract {d : ℕ} (hd : 2 ≤ d) {G : SimpleGraph V}
    {T : Set (Finset V)} (h : HighCollapses d (allCliqueFaces G) T) :
    AbstractSimplicialComplex V where
  toPreAbstractSimplicialComplex := toNonemptyComplex T
    (h.downwardClosed (allCliqueFaces_downward G))
  singleton_mem v := by
    refine ⟨?_,Finset.singleton_nonempty _⟩
    have hsmall : ({v} : Finset V).card < d := by
      simp only [Finset.card_singleton]
      omega
    apply (h.mem_iff_of_card_lt hsmall).mp
    simpa only [mem_allCliqueFaces,Finset.coe_singleton] using G.isClique_singleton v

omit [Fintype V] [LinearOrder V] in
/-- An ordinary collapse between abstract complexes induces a homotopy
equivalence of their actual weak realizations. -/
theorem homotopyEquiv_of_abstract_collapses {K L : AbstractSimplicialComplex V}
    (h : PreAbstractSimplicialComplex.CollapsesTo K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex) : Nonempty (L.Realization ≃ₕ K.Realization) := by
  let X : Set K.Realization := {x | x.1.support ∈ K.toPreAbstractSimplicialComplex}
  let Y : Set K.Realization := {x | x.1.support ∈ L.toPreAbstractSimplicialComplex}
  have hLK : L ≤ K := h.le
  have hrange : range (realizationMap hLK) = Y := by
    ext x
    exact mem_range_realizationMap hLK x
  let e₁ : L.Realization ≃ₜ Y :=
    (isClosedEmbedding_realizationMap hLK).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hrange)
  obtain ⟨r,hr,H⟩ := h.exists_strong_deformation_retraction (A := K) le_rfl
  let i : C(Y, X) := ContinuousMap.inclusion fun _ hx => h.le hx
  have hr' : r.comp i = .id _ := ContinuousMap.ext hr
  let e₂ : Y ≃ₕ X := ⟨i,r,hr' ▸ .refl _,H.homotopic.symm⟩
  have hX : X = Set.univ := Set.eq_univ_of_forall fun x => support_mem K x
  let e₃ : X ≃ₜ K.Realization := (Homeomorph.setCongr hX).trans (Homeomorph.Set.univ _)
  exact ⟨(e₁.toHomotopyEquiv.trans e₂).trans e₃.toHomotopyEquiv⟩

/-- The integral singular homology of a finite abstract complex in
positive top dimension is free. -/
theorem free_topSingularHomology {K : AbstractSimplicialComplex V} {d : ℕ}
    (hd : 0 < d) (hdim : ∀ s ∈ K, s.card ≤ d+1) :
    Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of K.Realization)) := by
  cases d with
  | zero => omega
  | succ m =>
    have hf : Module.Free ℤ (RedHom ℤ (cxFaces K) (m+1)) :=
      free_topRedHom (fun s hs => by
        rcases hs with rfl | hs
        · simp
        · exact hdim s hs)
    exact Module.Free.of_equiv' hf (redHomSingularLinearEquiv K ℤ m)

/-- If the original graph's flag complex is almost d-collapsible, its
actual singular integral homology in degree d is a free module. -/
theorem graph_free_singularHomology_of_almostHighCollapsible {d : ℕ} (hd : 2 ≤ d)
    (G : SimpleGraph V) (h : AlmostHighCollapsible d (allCliqueFaces G)) :
    Module.Free ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of G.cliqueComplex.Realization)) := by
  obtain ⟨T,hT,hcross⟩ := h
  let L := highCollapseTerminalAbstract hd hT
  have hCollapse : PreAbstractSimplicialComplex.CollapsesTo
      G.cliqueComplex.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex := by
    rw [← toNonemptyComplex_allCliqueFaces]
    exact hT.toNonemptyComplex (by omega) (allCliqueFaces_downward G)
  have hf := free_topSingularHomology (K := L) (d := d) (by omega) (fun s hs => by
    by_contra! hn
    obtain ⟨f,c,he,_⟩ := hcross s hs.1 (by omega)
    rw [he,crosspolytopeFacet_card] at hn
    omega)
  obtain ⟨e⟩ := homotopyEquiv_of_abstract_collapses hCollapse
  let hiso := LinearEquiv.ofBijective (ContinuousMap.singularHomologyMap ℤ d e.toFun)
    (e.bijective_singularHomologyMap ℤ d)
  exact Module.Free.of_equiv' hf hiso

end TopComb.RandomGraph
