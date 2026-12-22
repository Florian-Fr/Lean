module

public import TopComb.Index.EquivHopf.Cylinder
public import TopComb.Index.EquivHopf.Products
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Sphere
public import Mathlib.Analysis.Convex.Contractible

/-!
# Orienting the open cylinder

An oriented compact manifold times the open interval acquires an orientation by restriction
from its product with a circle. This supplies the cylinder orientation for the comparison
principle of Kushkuley and Balanov without any simple connectivity assumption.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Set Topology TauCeti Metric
open TopComb.BoundaryDegree

namespace TopComb.EquivHopf

/-- The radial image of the unit local generator is a fundamental class on every
positive-dimensional sphere. The complement of any single point is contractible. -/
theorem isFundamentalClass_sphereClass {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
    (oV : HomologicalOrientation V V (m + 1 + 1)) :
    IsFundamentalClass (sphereClass oV) := by
  refine (isFundamentalClass_iff_forall_isLocalOrientation _).mpr ?_
  intro x
  let S := sphere (0 : V) 1
  let P := TopPair.ofSubset ({x}ᶜ : Set (TopCat.of S))
  have : ContractibleSpace P.snd := contractibleSpace_sphere_compl_singleton x
  have : IsIso (P.singularHomologyπ Rℤ (m + 1)) :=
    TopPair.isIso_singularHomologyπ_of_contractibleSpace _ Rℤ m
  rw [isLocalOrientation_iff]
  intro y
  obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso (P.singularHomologyπ Rℤ (m + 1))).2 y
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (radialδ V m)).2 b
  obtain ⟨c, hc⟩ := (isLocalOrientation_iff _ _ _).1 (oV 0).property a
  refine ⟨c, ?_⟩
  erw [singularHomologyToLocalHomology_eq_singularHomologyπ, ← hb, ← ha, ← hc, map_zsmul, map_zsmul]
  rfl

/-- The open cylinder on a compact connected oriented manifold is orientable. -/
theorem nonempty_cylinder_orientation {M E : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
    (o : HomologicalOrientation M E n) (hE : finrank ℝ E = n) :
    Nonempty (HomologicalOrientation (M × ioo) (E × ℝ) (n + 1)) := by
  let V := EuclideanSpace ℝ (Fin 2)
  let S := sphere (0 : V) 1
  have hv : finrank ℝ V = 0 + 1 + 1 := by simp [V]
  let : Fact (finrank ℝ V = 0 + 1 + 1) := ⟨hv⟩
  have : ConnectedSpace S := connectedSpace_sphere (V := V) (m := 0)
  obtain ⟨oV⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) hv
  let e := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ)
    (F := EuclideanSpace ℝ (Fin 1)) (by simp)
  let : ChartedSpace ℝ (EuclideanSpace ℝ (Fin 1)) := e.toHomeomorph.chartedSpace
  let : ChartedSpace ℝ S := ChartedSpace.comp ℝ (EuclideanSpace ℝ (Fin 1)) S
  let : ChartedSpace (E × ℝ) (M × S) := prodChartedSpace E M ℝ S
  let oS : HomologicalOrientation S ℝ 1 :=
    orientationOfFundamentalClass ℝ (isFundamentalClass_sphereClass oV)
  let p : S := Classical.arbitrary S
  have he := (stereographic' 1 p).symm.isOpenEmbedding (stereographic'_target p)
  have hi := he.comp (e.toHomeomorph.isOpenEmbedding.comp ioo.isOpen.isOpenEmbedding_subtypeVal)
  exact ⟨(prodOrientation hE (finrank_self ℝ) o oS).comap (IsOpenEmbedding.id.prodMap hi)⟩

end TopComb.EquivHopf
