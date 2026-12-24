module

public import TopComb.Hocolim.HomotopyColimit
public import TopComb.Hocolim.LevelwiseEquivalence
public import TauCeti.Topology.Homotopy.Sigma

/-!
# The homotopy lemma for homotopy colimits

If a diagram map `F : D₁ ⟶ D₂` over a trisp is a homotopy equivalence at every vertex, then the
induced map of homotopy colimits is a homotopy equivalence
(`TopComb.TrispDiagram.exists_homotopyEquiv_hocolimMap`). The trisp may be infinite and may have
simplices of all dimensions, and the spaces are arbitrary.

In particular the base projection of the homotopy colimit of a diagram of contractible spaces is a
homotopy equivalence (`TopComb.TrispDiagram.exists_homotopyEquiv_baseProjection`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 15.12, Remark 15.13.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite TauCeti Topology

open scoped Simplicial ContinuousMap

namespace TopComb

/-- Homotopic maps of the summands induce homotopic maps of the disjoint unions. -/
theorem homotopic_sigmaMap {ι : Type*} {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, TopologicalSpace (Y i)] {f g : ∀ i, C(X i, Y i)} (h : ∀ i, (f i).Homotopic (g i)) :
    (ContinuousMap.sigma fun i => (ContinuousMap.sigmaMk i).comp (f i)).Homotopic
      (ContinuousMap.sigma fun i => (ContinuousMap.sigmaMk (X := Y) i).comp (g i)) :=
  .sigma fun i => (ContinuousMap.Homotopic.refl _).comp (h i)

/-- A family of homotopy equivalences induces a homotopy equivalence of the disjoint unions. -/
def sigmaHomotopyEquiv {ι : Type*} {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, TopologicalSpace (Y i)] (e : ∀ i, X i ≃ₕ Y i) : (Σ i, X i) ≃ₕ Σ i, Y i where
  toFun := .sigma fun i => (ContinuousMap.sigmaMk i).comp (e i).toFun
  invFun := .sigma fun i => (ContinuousMap.sigmaMk i).comp (e i).invFun
  left_inv := homotopic_sigmaMap fun i => (e i).left_inv
  right_inv := homotopic_sigmaMap fun i => (e i).right_inv

namespace TrispDiagram

variable {S : GluingData.{u}} {D₁ D₂ : TrispDiagram S TopCat.{u}}

/-- **The homotopy lemma.** A diagram map that is a homotopy equivalence at every vertex induces a
homotopy equivalence of the homotopy colimits. -/
theorem exists_homotopyEquiv_hocolimMap (F : D₁ ⟶ D₂)
    (hF : ∀ v, ∃ e : D₁.obj v ≃ₕ D₂.obj v, e.toFun = (F.app v).hom) :
    ∃ e : hocolim D₁ ≃ₕ hocolim D₂, e.toFun = (hocolimMap F).hom := by
  choose e he using hF
  refine FatRealization.exists_homotopyEquiv_map (φ := totalMap F) fun n =>
    ⟨sigmaHomotopyEquiv fun s : S.Simplex n => e (GluingData.vertex s 0), ?_⟩
  ext ⟨s, x⟩ : 1
  exact congrArg (Sigma.mk (β := fun s : S.Simplex n => D₂.obj (GluingData.vertex s 0)) s)
    (ContinuousMap.congr_fun (he _) x)

/-- **The homotopy colimit of a diagram of contractible spaces** is homotopy equivalent to the
trisp, and the homotopy equivalence is the base projection. -/
theorem exists_homotopyEquiv_baseProjection (D : TrispDiagram S TopCat.{u})
    [∀ v, ContractibleSpace (D.obj v)] :
    ∃ e : hocolim D ≃ₕ S.Space, e.toFun = (baseProjection D).hom := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_hocolimMap (toPointDiagram D) fun v => by
    obtain ⟨e⟩ := ContractibleSpace.hequiv (D.obj v) PUnit.{u + 1}
    exact ⟨e, ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _⟩
  refine ⟨e.trans (pointHocolimHomeomorph (pointDiagram S)).toHomotopyEquiv, ?_⟩
  rw [baseProjection_eq]
  ext z
  exact congrArg (baseProjection (pointDiagram S)) (ContinuousMap.congr_fun he z)

end TrispDiagram

end TopComb
