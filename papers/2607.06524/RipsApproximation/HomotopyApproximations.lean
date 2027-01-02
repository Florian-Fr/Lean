module

public import RipsApproximation.Factorization
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

@[expose] public section

/-!
# Homotopy interleavings and homotopy approximations

* `RipsApproximation.WeaklyEquivalent`: Definition 2.5 of arXiv:2607.06524, functors to topological
  spaces that are connected by a zigzag of objectwise homotopy equivalences.
* `RipsApproximation.IsHomotopyInterleaved`, `RipsApproximation.IsHomotopyApproximation`,
  `RipsApproximation.IsHomotopyApproximation₂`: Definition 2.6.
* `RipsApproximation.corollary_3_2`: Corollary 3.2, a homotopy `c`-approximation is a
  `c`-approximation.

A functor `F : P ⥤ SCpx` is regarded as a functor to topological spaces by geometric realization,
and simplicial homology is compared with singular homology by the natural isomorphism
`TopComb.SimplicialComplexCat.homologyIsoSingular`.
-/

open CategoryTheory TopComb TopComb.PersistenceModules AlgebraicTopology
open scoped NNReal

namespace RipsApproximation

attribute [local instance 2000] Preorder.smallCategory

variable {P : Type*} [Preorder P]

/-- A natural transformation of functors to topological spaces is an **objectwise homotopy
equivalence** if its components are homotopy equivalences. -/
def IsObjectwiseHomotopyEquivalence {F G : P ⥤ TopCat.{0}} (η : F ⟶ G) : Prop :=
  ∀ p, ∃ e : ContinuousMap.HomotopyEquiv (F.obj p) (G.obj p), e.toFun = (η.app p).hom

/-- **Definition 2.5 of arXiv:2607.06524**: two functors are **weakly equivalent** if they are
connected by a zigzag of objectwise homotopy equivalences. -/
def WeaklyEquivalent : (P ⥤ TopCat.{0}) → (P ⥤ TopCat.{0}) → Prop :=
  Relation.EqvGen fun F G => ∃ η : F ⟶ G, IsObjectwiseHomotopyEquivalence η

/-- **Definition 2.6 of arXiv:2607.06524**: two functors are homotopy interleaved if they are weakly
equivalent to interleaved functors. -/
def IsHomotopyInterleaved (s : Inflation P) (F G : P ⥤ TopCat.{0}) : Prop :=
  ∃ F' G' : P ⥤ TopCat.{0}, IsInterleaved s F' G' ∧ WeaklyEquivalent F F' ∧ WeaklyEquivalent G G'

/-- The functor of geometric realizations of a functor to simplicial complexes. -/
noncomputable abbrev realization (F : P ⥤ SCpx) : P ⥤ TopCat.{0} :=
  F ⋙ SimplicialComplexCat.realization

/-- **Definition 2.6 of arXiv:2607.06524** for functors on `[0, ∞)`: `F` is a **homotopy
`c`-approximation** to `G` if their realizations are `c`-homotopy interleaved. -/
def IsHomotopyApproximation {c : ℝ≥0} (hc : 1 ≤ c) (F G : ℝ≥0 ⥤ SCpx) : Prop :=
  IsHomotopyInterleaved (scaling hc) (realization F) (realization G)

/-- **Definition 2.6 of arXiv:2607.06524** for functors on `T × [0, ∞)`. -/
def IsHomotopyApproximation₂ {T : Type*} [Preorder T] {c : ℝ≥0} (hc : 1 ≤ c)
    (F G : T × ℝ≥0 ⥤ SCpx) : Prop :=
  IsHomotopyInterleaved (scaling₂ T hc) (realization F) (realization G)

variable (k : Type) [Field k]

/-- The singular homology functor in degree `i` with coefficients in `k`. -/
noncomputable abbrev singular (i : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} k :=
  (singularHomologyFunctor (ModuleCat.{0} k) i).obj (ModuleCat.of k k)

/-- Weakly equivalent functors have isomorphic persistent homology. -/
theorem WeaklyEquivalent.nonempty_iso {F G : P ⥤ TopCat.{0}} (h : WeaklyEquivalent F G) (i : ℕ) :
    Nonempty (F ⋙ singular k i ≅ G ⋙ singular k i) := by
  induction h with
  | rel F G h =>
    obtain ⟨η, hη⟩ := h
    have h₁ (p : P) : IsIso ((Functor.whiskerRight η (singular k i)).app p) := by
      obtain ⟨e, he⟩ := hη p
      have h₂ : (Functor.whiskerRight η (singular k i)).app p =
          (e.singularHomologyIso (ModuleCat.of k k) i).hom := by
        rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom, he]
        rfl
      rw [h₂]
      infer_instance
    have : IsIso (Functor.whiskerRight η (singular k i)) := NatIso.isIso_of_isIso_app _
    exact ⟨asIso (Functor.whiskerRight η (singular k i))⟩
  | refl F => exact ⟨Iso.refl _⟩
  | symm F G _ ih => exact ih.map Iso.symm
  | trans F G H _ _ ih ih' => exact ih.elim fun e => ih'.map e.trans

/-- Simplicial homology of a functor to simplicial complexes, as singular homology of its
realization. -/
noncomputable def homologyIsoSingular (F : P ⥤ SCpx) (i : ℕ) :
    homology k F i ≅ realization F ⋙ singular k i :=
  Functor.isoWhiskerLeft F (SimplicialComplexCat.homologyIsoSingular k i) ≪≫
    (Functor.associator _ _ _).symm

/-- Functors with weakly equivalent realizations have isomorphic persistent homology. -/
theorem nonempty_homology_iso {F G : P ⥤ SCpx}
    (h : WeaklyEquivalent (realization F) (realization G)) (i : ℕ) :
    Nonempty (homology k F i ≅ homology k G i) :=
  (h.nonempty_iso k i).map fun e =>
    homologyIsoSingular k F i ≪≫ e ≪≫ (homologyIsoSingular k G i).symm

/-- Homotopy interleaved functors have interleaved persistent homology. -/
theorem IsHomotopyInterleaved.isInterleaved_homology {s : Inflation P} {F G : P ⥤ SCpx}
    (h : IsHomotopyInterleaved s (realization F) (realization G)) (i : ℕ) :
    IsInterleaved s (homology k F i) (homology k G i) := by
  obtain ⟨F', G', h, hF, hG⟩ := h
  obtain ⟨e⟩ := hF.nonempty_iso k i
  obtain ⟨e'⟩ := hG.nonempty_iso k i
  exact (h.comp (singular k i)).of_iso (e.symm ≪≫ (homologyIsoSingular k F i).symm)
    (e'.symm ≪≫ (homologyIsoSingular k G i).symm)

/-- **Corollary 3.2 of arXiv:2607.06524** for functors on `[0, ∞)`: a homotopy `c`-approximation is
a `c`-approximation. -/
theorem corollary_3_2 {c : ℝ≥0} {hc : 1 ≤ c} {F G : ℝ≥0 ⥤ SCpx}
    (h : IsHomotopyApproximation hc F G) : IsApproximation k hc F G :=
  fun i => h.isInterleaved_homology k i

/-- **Corollary 3.2 of arXiv:2607.06524** for functors on `T × [0, ∞)`. -/
theorem corollary_3_2_two_parameters {T : Type*} [Preorder T] {c : ℝ≥0} {hc : 1 ≤ c}
    {F G : T × ℝ≥0 ⥤ SCpx} (h : IsHomotopyApproximation₂ hc F G) : IsApproximation₂ k hc F G :=
  fun i => h.isInterleaved_homology k i

/-- **Corollary 3.2 of arXiv:2607.06524**, the bound of Lemma 3.1 for homotopy
`c`-approximations. -/
theorem corollary_3_2_size {c : ℝ≥0} {hc : 1 ≤ c} {F G : ℝ≥0 ⥤ SCpx}
    (h : IsHomotopyApproximation hc F G) (hF : IsFinitelyPresented k F) (i : ℕ) (r : ℝ≥0) :
    structureRank (homology k G i) (le_sq_mul hc r) ≤ size k F :=
  (corollary_3_2 k h).structureRank_le hF i r

end RipsApproximation
