module

public import TauCeti.Geometry.Manifold.SmoothSingular.MayerVietoris
public import TauCeti.Geometry.Manifold.SmoothSingular.Additivity
public import TauCeti.Geometry.Manifold.SmoothSingular.Contractible
public import TauCeti.Geometry.Manifold.MayerVietoris
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

public section

/-!
# Smooth singular simplices compute singular homology

Smooth singular simplices compute ordinary singular homology.
Mayer–Vietoris induction reduces the comparison to a smooth contraction
inside one convex chart domain.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/SmoothSingularComparison.lean`.
-/

noncomputable section
namespace TopComb.Geometry
open CategoryTheory Limits Set TopologicalSpace TauCeti
open scoped Manifold ContDiff
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Type*} [Category A] [Abelian A] [HasCoproducts.{0} A] (R : A)

/-- A nonempty convex piece of a chart domain contracts smoothly to a point. -/
theorem exists_chart_contraction (x : M) (C : Set E) (U : Opens M) (hc : Convex ℝ C)
    (ht : C ∩ range I ⊆ (extChartAt I x).target)
    (hu : (U : Set M) = (chartAt H x).source ∩ extChartAt I x ⁻¹' C) (hne : (U : Set M).Nonempty) :
    ∃ F : ℝ × U → U, ContMDiff (𝓘(ℝ).prod I) I ∞ F ∧ ∃ b : U,
      (∀ y, F (0, y) = y) ∧ ∀ y, F (1, y) = b := by
  obtain ⟨a,ha⟩ := hne
  let e := extChartAt I x
  have mem (y : U) : (y : M) ∈ (chartAt H x).source ∧ e y ∈ C := by
    have hy := y.property
    change (y : M) ∈ (U : Set M) at hy
    rw [hu] at hy
    exact hy
  have src (y : U) : (y : M) ∈ e.source := (extChartAt_source I x).symm ▸ (mem y).1
  have both (y : U) : e y ∈ C ∩ range I :=
    ⟨(mem y).2,extChartAt_target_subset_range x (e.map_source (src y))⟩
  let b : U := ⟨a,ha⟩
  let c := e b
  let v (p : ℝ × U) := c + (1-Real.smoothTransition p.1) • (e p.2-c)
  have inSet (p : ℝ × U) : v p ∈ C ∩ range I :=
    ((hc.inter I.convex_range).starConvex (both b)).add_smul_sub_mem (both p.2)
      (by linarith [Real.smoothTransition.le_one p.1]) (by linarith [Real.smoothTransition.nonneg p.1])
  have inU (p : ℝ × U) : e.symm (v p) ∈ U := by
    change e.symm (v p) ∈ (U : Set M)
    rw [hu]
    refine ⟨(extChartAt_source I x) ▸ e.map_target (ht (inSet p)), ?_⟩
    change e (e.symm (v p)) ∈ C
    rw [e.right_inv (ht (inSet p))]
    exact (inSet p).1
  let F (p : ℝ × U) : U := ⟨e.symm (v p),inU p⟩
  refine ⟨F, ?_, b, ?_, ?_⟩
  rotate_left
  · intro y
    apply Subtype.ext
    change e.symm (c+(1-Real.smoothTransition 0) • (e y-c)) = _
    simpa [Real.smoothTransition.zero] using e.left_inv (src y)
  · intro y
    apply Subtype.ext
    change e.symm (c+(1-Real.smoothTransition 1) • (e y-c)) = _
    simpa [Real.smoothTransition.one,c] using e.left_inv (src b)
  · rw [← ContMDiff.subtypeVal_comp_iff]
    have he : ContMDiff I 𝓘(ℝ,E) ∞ (fun y : U => e y) :=
      contMDiffOn_extChartAt.comp_contMDiff contMDiff_subtype_val fun y => (mem y).1
    have hψ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × U => Real.smoothTransition p.1) :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    exact (contMDiffOn_extChartAt_symm x).comp_contMDiff
      (contMDiff_const.add ((contMDiff_const.sub hψ).smul ((he.comp contMDiff_snd).sub contMDiff_const)))
      (fun p => ht (inSet p))

private theorem chart_contraction (x : M) (C : Set E) (U : Opens M) (hc : Convex ℝ C)
    (ht : C ∩ range I ⊆ (extChartAt I x).target)
    (hu : (U : Set M) = (chartAt H x).source ∩ extChartAt I x ⁻¹' C) (hne : (U : Set M).Nonempty) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I U).ι R) := by
  obtain ⟨F, hF, b, h₀, h₁⟩ := exists_chart_contraction I x C U hc ht hu hne
  exact quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_contraction R hF b h₀ h₁

variable [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
  [HasExactColimitsOfShape (Discrete ℕ) A]

/-- Smooth singular chains include into ordinary singular chains by a
quasi-isomorphism on every open subset of a second-countable manifold. -/
theorem smooth_singular_open_comparison (U : Opens M) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I U).ι R) := by
  refine mayerVietoris_induction_extChartAt I
    (fun V : Opens M => QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I V).ι R)) ?_
    (fun x C V _ => chart_contraction I R x C V)
    (quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_sup I R) ?_ U
  · have : IsEmpty (⊥ : Opens M) := ⟨fun y => y.property⟩
    exact quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_isEmpty R
  · intro s hs h
    exact quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_iSup s A R (fun i j hij => hs i j hij) h

private theorem smooth_map_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace H X] [ChartedSpace H Y] {f g : X → Y} (e : f = g)
    (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ g) :
    smoothSingularSubcomplexMap f hf = smoothSingularSubcomplexMap g hg := by subst g; rfl

/-- The inclusion of smooth chains computes ordinary singular homology in every
degree, for coefficients in any abelian category with exact countable coproducts. -/
theorem smooth_singular_chain_comparison :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) := by
  let T := (⊤ : Opens M)
  let d : T ≃ₘ⟮I,I⟯ M := Diffeomorph.ofTop T rfl
  let s : (smoothSingularSubcomplex I T : SSet) ≅ (smoothSingularSubcomplex I M : SSet) :=
    { hom := smoothSingularSubcomplexMap d d.contMDiff
      inv := smoothSingularSubcomplexMap d.symm d.symm.contMDiff
      hom_inv_id := by
        rw [← smoothSingularSubcomplexMap_comp]
        exact (smooth_map_congr I (g := id) (funext d.symm_apply_apply) _ contMDiff_id).trans smoothSingularSubcomplexMap_id
      inv_hom_id := by
        rw [← smoothSingularSubcomplexMap_comp]
        exact (smooth_map_congr I (g := id) (funext d.apply_symm_apply) _ contMDiff_id).trans smoothSingularSubcomplexMap_id }
  let c := _root_.TopCat.toSSet.mapIso (_root_.TopCat.isoOfHomeo (X := _root_.TopCat.of T)
    (Y := _root_.TopCat.of M) d.toHomeomorph)
  have comm : s.hom ≫ (smoothSingularSubcomplex I M).ι = (smoothSingularSubcomplex I T).ι ≫ c.hom :=
    smoothSingularSubcomplexMap_ι d.contMDiff
  have commute := congrArg (fun f => SSet.chainComplexMap f R) comm
  change ((SSet.chainComplexFunctor A).obj R).map _ = ((SSet.chainComplexFunctor A).obj R).map _ at commute
  rw [Functor.map_comp,Functor.map_comp] at commute
  have : QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I T).ι R) :=
    smooth_singular_open_comparison I R T
  have : IsIso (SSet.chainComplexMap s.hom R) := Iso.isIso_hom (((SSet.chainComplexFunctor A).obj R).mapIso s)
  have : IsIso (SSet.chainComplexMap c.hom R) := Iso.isIso_hom (((SSet.chainComplexFunctor A).obj R).mapIso c)
  rw [← quasiIso_iff_comp_left (SSet.chainComplexMap s.hom R),commute]
  exact quasiIso_comp _ _

/-- Restriction to smooth simplices is also a quasi-isomorphism on cochains
when the chain coefficients are projective. The value coefficients are arbitrary. -/
theorem smooth_singular_cochain_comparison [Projective R] (k : Type) [Ring k] [Linear k A] (N : A) :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := N) (smoothSingularSubcomplex I M).ι) := by
  have := smooth_singular_chain_comparison (M := M) I R
  exact _root_.ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective _ k N

end TopComb.Geometry
