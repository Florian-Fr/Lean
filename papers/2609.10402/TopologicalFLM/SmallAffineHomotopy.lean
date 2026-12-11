module

public import TopologicalFLM.SmallAffineFaces
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.AffineRounding
open TopComb

open CategoryTheory MonoidalCategory Set Topology Convexity Height
open scoped Simplicial
variable {V : Type} [Fintype V] {K : AbstractSimplicialComplex V}

def blend {n : ℕ} (f g : C(StdSimplex ℝ (Fin (n+1)), K.Realization))
    (hg : ∀ z, (g z).val.support ⊆ (f z).val.support) (α : Fin (n+1) → Fin 2) :
    C(StdSimplex ℝ (Fin (n+1)), K.Realization) := by
  classical
  let t (z : StdSimplex ℝ (Fin (n+1))) := (z.map α).weights 1
  let point z := (1-t z) • (f z).val + t z • (g z).val
  have inside z : point z ∈ K.standardGeometricComplex.space := by
    have hf := K.mem_convexHull_carrier (f z)
    have h₂ := K.mem_convexHull_carrier (g z)
    rw [AbstractSimplicialComplex.carrier_val] at hf h₂
    have hh := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.mpr (Finset.image_mono (fun v => Finsupp.single v (1:ℝ)) (hg z))) h₂
    apply AbstractSimplicialComplex.mem_realization_iff.mpr
    exact ⟨_,K.support_mem (f z),convex_convexHull _ _ hf hh
      (sub_nonneg.mpr (StdSimplex.weights_apply_le_one _ _)) ((z.map α).nonneg 1) (sub_add_cancel _ _)⟩
  refine ⟨fun z => ⟨point z,inside z⟩,?_⟩
  apply (K.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding.isInducing.continuous_iff.mpr
  apply continuous_pi
  intro i
  have ht : Continuous t := by dsimp [t]; fun_prop
  have coord := (continuous_apply i).comp K.continuous_realization_coe
  exact ((continuous_const.sub ht).mul (coord.comp f.continuous)).add (ht.mul (coord.comp g.continuous))

variable {S : SSet.{0}}

abbrev atSimplex (f : S ⟶ Sing K.Realization) {n : SimplexCategoryᵒᵖ} (σ : S.obj n) :=
  (TopCat.of K.Realization).toSSetObjEquiv n (f.app n σ)

omit [Fintype V] in
private theorem at_map (f : S ⟶ Sing K.Realization) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (σ : S.obj n) (z : StdSimplex ℝ (Fin (m.unop.len+1))) :
    atSimplex f (S.map θ σ) z = atSimplex f σ (z.map θ.unop) := by
  have he := ConcreteCategory.congr_hom (f.naturality θ) σ
  change f.app _ (S.map θ σ) = _ at he
  unfold atSimplex
  rw [he]
  exact TopCat.toSSetObjEquiv_naturality_apply θ.unop _ z

/-- Pointwise inclusion of barycentric supports gives a simplicial homotopy for
maps into the singular simplicial set of a finite realization. -/
def supportHomotopy (f g : S ⟶ Sing K.Realization)
    (sub : ∀ {n : SimplexCategoryᵒᵖ} (σ : S.obj n) (z : StdSimplex ℝ (Fin (n.unop.len+1))), (atSimplex g σ z).val.support ⊆ (atSimplex f σ z).val.support) :
    SSet.Homotopy f g := by
  let C : S ⊗ Δ[1] ⟶ Sing K.Realization := {
    app n := ↾fun p => ((TopCat.of K.Realization).toSSetObjEquiv n).symm
      (blend (atSimplex f p.1) (atSimplex g p.1) (sub p.1) (SSet.stdSimplex.objEquiv p.2).toOrderHom)
    naturality n m θ := by
      ext p
      apply ((TopCat.of K.Realization).toSSetObjEquiv m).injective
      apply ContinuousMap.ext
      intro z
      simp only [TypeCat.Fun.toFun_apply,types_comp_apply,TypeCat.ofHom_apply,Equiv.apply_symm_apply]
      let α : Fin (n.unop.len+1) → Fin 2 := (SSet.stdSimplex.objEquiv p.2).toOrderHom
      let b := blend (atSimplex f p.1) (atSimplex g p.1) (sub p.1) α
      change blend (atSimplex f (S.map θ p.1)) (atSimplex g (S.map θ p.1)) _
          (fun i => α (θ.unop i)) z =
        (TopCat.of K.Realization).toSSetObjEquiv n (((TopCat.of K.Realization).toSSetObjEquiv n).symm b) (z.map θ.unop)
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      change (1-(z.map (fun i => α (θ.unop i))).weights 1) • (atSimplex f (S.map θ p.1) z).val +
        (z.map (fun i => α (θ.unop i))).weights 1 • (atSimplex g (S.map θ p.1) z).val =
        (1-((z.map θ.unop).map α).weights 1) • (atSimplex f p.1 (z.map θ.unop)).val +
        ((z.map θ.unop).map α).weights 1 • (atSimplex g p.1 (z.map θ.unop)).val
      rw [at_map,at_map,StdSimplex.map_map] }
  refine SSet.Homotopy.mk' C ?_ ?_
  · ext n σ
    apply ((TopCat.of K.Realization).toSSetObjEquiv n).injective
    apply ContinuousMap.ext
    intro z
    change (TopCat.of K.Realization).toSSetObjEquiv n (((TopCat.of K.Realization).toSSetObjEquiv n).symm
      (blend (atSimplex f σ) (atSimplex g σ) (sub σ) (fun _ => 0))) z = _
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    simp [blend,atSimplex]
  · ext n σ
    apply ((TopCat.of K.Realization).toSSetObjEquiv n).injective
    apply ContinuousMap.ext
    intro z
    change (TopCat.of K.Realization).toSSetObjEquiv n (((TopCat.of K.Realization).toSSetObjEquiv n).symm
      (blend (atSimplex f σ) (atSimplex g σ) (sub σ) (fun _ => 1))) z = _
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    simp [blend,atSimplex]

variable [LinearOrder V] (K)

/-- Rounding on small simplices induces the same map as their inclusion. -/
def straightenHomotopy : SSet.Homotopy (small K).ι (straighten K) :=
  supportHomotopy _ _ (fun σ z => straight_support K σ z)

end TopologicalFLM.Algorithms.AffineRounding
