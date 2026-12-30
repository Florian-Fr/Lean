module

public import TopComb.HypergraphClosure.Upper
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Closure homology, incidence duality and the nerve

Propositions 7, 8 and 10 of arXiv:2409.18310v2. Homology is ordinary
simplicial homology, with coefficients in a ring. The ordered chain comparison
with singular homology transfers the Dowker equivalence.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Persistence
open scoped Classical

namespace TopComb.HypergraphClosure

open TauCeti AlgebraicTopology

/-- Realization on the vertices that occur as faces. -/
def realization : Simp ⥤ TopCat.{0} where
  obj K := TopCat.of (onVertices K.faces).Realization
  map {K L} f := by
    change {g : K.V → L.V // ∀ s ∈ K.faces, s.image g ∈ L.faces} at f
    exact realizationHom f.val f.property
  map_id K := realizationHom_id (K := K.faces) (fun _ h => by simpa using h)
  map_comp {K L M} f g := by
    change {u : K.V → L.V // ∀ s ∈ K.faces, s.image u ∈ L.faces} at f
    change {u : L.V → M.V // ∀ s ∈ L.faces, s.image u ∈ M.faces} at g
    exact (realizationHom_comp f.property g.property
      (h := g.val ∘ f.val) (fun s hs => by
        rw [← Finset.image_image]
        exact g.property _ (f.property s hs)) rfl).symm

variable (R : Type) [Ring R] (p : ℕ)

/-- The module of simplicial homology of a finite complex in degree `p`. -/
def simplicial (K : Simp) : ModuleCat R :=
  letI : LinearOrder (vertexSet K.faces) := IsWellOrder.linearOrder WellOrderingRel
  (orderedSimplicialChainComplex (onVertices K.faces) R).homology p

/-- Comparison with singular homology supplies maps for arbitrary vertex maps,
including ones that do not preserve the chosen auxiliary ordering. -/
def homology : Simp ⥤ ModuleCat R :=
  (realization ⋙ (singularHomologyFunctor.{0} (ModuleCat.{0} R) p).obj (ModuleCat.of R R)).copyObj
    (simplicial R p) fun K =>
      letI : LinearOrder (vertexSet K.faces) := IsWellOrder.linearOrder WellOrderingRel
      (orderedSimplicialHomologyIsoSingularHomology (onVertices K.faces) R p).symm

/-- Definition 6, functorial by Proposition 9. -/
def closureHomology : MHyp ⥤ ModuleCat R := upperClosure ⋙ homology R p

/-- Hypergraphs in one hyperblock have the same upper closure. -/
def SameBlock (H K : MHyp) : Prop := H.upper = K.upper

/-- **Proposition 7.** Closure homology is constant on each hyperblock. -/
theorem same_block {H K : MHyp} (h : SameBlock H K) :
    (closureHomology R p).obj H = (closureHomology R p).obj K :=
  congrArg (homology R p).obj h

/-- Dowker equivalence for finite multihypergraphs, including those with no incidences. -/
theorem dual_equiv (H : MHyp) :
    Nonempty (ContinuousMap.HomotopyEquiv (onVertices H.upper.faces).Realization
      (onVertices H.dual.upper.faces).Realization) :=
  nonempty_homotopyEquiv_dowkerComplex H.weight 0

/-- **Proposition 8.** The incidence dual has isomorphic closure homology. -/
theorem dual_iso (H : MHyp) :
    Nonempty ((closureHomology R p).obj H ≅ (closureHomology R p).obj H.dual) := by
  obtain ⟨e⟩ := dual_equiv H
  let : LinearOrder (vertexSet H.upper.faces) := IsWellOrder.linearOrder WellOrderingRel
  let : LinearOrder (vertexSet H.dual.upper.faces) := IsWellOrder.linearOrder WellOrderingRel
  exact ⟨(orderedSimplicialHomologyIsoSingularHomology (onVertices H.upper.faces) R p) ≪≫
    e.singularHomologyIso (ModuleCat.of R R) p ≪≫
    (orderedSimplicialHomologyIsoSingularHomology (onVertices H.dual.upper.faces) R p).symm⟩

/-- **Proposition 10.** The labeled nerve computes closure homology. -/
theorem nerve_iso (H : MHyp) :
    Nonempty ((closureHomology R p).obj H ≅ (homology R p).obj H.nerve) := by
  rw [H.nerve_eq]
  exact dual_iso R p H

/-- The abelian-group-valued closure homology functor. -/
def integral (p : ℕ) : MHyp ⥤ AddCommGrpCat.{0} :=
  closureHomology ℤ p ⋙ forget₂ (ModuleCat ℤ) AddCommGrpCat

section

variable {V E D : Type} [Finite V] [Finite E] [Finite D]

/-- One edge family covers the nonempty edges of another by inclusion. -/
def Refines (a : E → Set V) (b : D → Set V) : Prop :=
  ∀ i, (a i).Nonempty → ∃ j, a i ⊆ b j

theorem Refines.upper_le {a : E → Set V} {b : D → Set V} (h : Refines a b) :
    (MHyp.mk V E a).upper.faces ≤ (MHyp.mk V D b).upper.faces := by
  intro σ hs
  obtain ⟨hn,e,he⟩ := (MHyp.mem_upper (H := MHyp.mk V E a)).mp hs
  obtain ⟨v,hv⟩ := hn
  obtain ⟨d,hd⟩ := h e ⟨v,he v hv⟩
  exact (MHyp.mem_upper (H := MHyp.mk V D b)).mpr ⟨⟨v,hv⟩,d,fun x hx => hd (he x hx)⟩

/-- In particular, repetitions, empty edges and edges contained in larger ones
do not affect the closure homology groups. -/
theorem equal_of_mutual_refinement {a : E → Set V} {b : D → Set V}
    (h : Refines a b) (k : Refines b a) :
    (closureHomology R p).obj (MHyp.mk V E a) =
      (closureHomology R p).obj (MHyp.mk V D b) :=
  same_block R p (congrArg (fun K => Simp.mk V K) (le_antisymm h.upper_le k.upper_le))

end

end TopComb.HypergraphClosure
