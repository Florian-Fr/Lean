module

public import MetricReconstruction.LocallyFinite
public import Mathlib.AlgebraicTopology.SingularHomology.Basic

@[expose] public section

/-!
# Persistent homology of finite metric spaces: Corollary 6.10 of arXiv:1706.04876

A monotone family `p ↦ K p` of simplicial complexes on `X`, indexed by a preorder of scales, gives
two filtered spaces: the weak realizations `|K p|` (`realizationFunctor`) and the metric
thickenings `(K p)^m` (`thickeningFunctor`), as functors from the scales to `TopCat`, whose maps
are the inclusions. For a finite metric space `X`, the homeomorphisms `|K p| ≅ (K p)^m` of
Proposition 6.2 commute with the inclusions, so they form a natural isomorphism
(`realizationThickeningIso`). Composing with the singular homology functor in degree `i`, with
coefficients in any object of a category with homology, gives isomorphic persistent homology
modules (`persistentHomologyIso`). Corollary 6.10 is this statement for the Vietoris–Rips and
Čech filtrations, with both conventions; the scales are `r > 0`, and `r ≥ 0` for `VR_≤`, where
every point of `X` is a vertex.
-/

noncomputable section

open CategoryTheory TopComb AbstractSimplicialComplex AlgebraicTopology

universe u v w

namespace MetricReconstruction

variable {X : Type u} [MetricSpace X] {P : Type*} [Preorder P]
  (K : P → AbstractSimplicialComplex X) (hK : Monotone K)

/-- The filtration `p ↦ |K p|` of weak realizations, with the inclusions. -/
def realizationFunctor : P ⥤ TopCat.{u} where
  obj p := TopCat.of (Realization (K p))
  map {p q} h := TopCat.ofHom ⟨realizationMap (hK (leOfHom h)), continuous_realizationMap _⟩
  map_id p := by
    ext x a
    simp
  map_comp f g := by
    ext x a
    simp [realizationMap_val]

/-- The inclusion `(K p)^m → (K q)^m` for `p ≤ q`. -/
def thickeningInclusion {p q : P} (h : p ≤ q) (μ : ComplexThickening (K p)) :
    ComplexThickening (K q) :=
  ⟨μ.1, hK h μ.2⟩

theorem continuous_thickeningInclusion {p q : P} (h : p ≤ q) :
    Continuous (thickeningInclusion K hK h) :=
  continuous_subtype_val.subtype_mk _

/-- The filtration `p ↦ (K p)^m` of metric thickenings, with the inclusions. -/
def thickeningFunctor : P ⥤ TopCat.{u} where
  obj p := TopCat.of (ComplexThickening (K p))
  map {_ _} h := TopCat.ofHom ⟨thickeningInclusion K hK (leOfHom h),
    continuous_thickeningInclusion K hK _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- For a finite metric space, the homeomorphisms `|K p| ≅ (K p)^m` of Proposition 6.2 form a
natural isomorphism of filtrations. -/
def realizationThickeningIso [Finite X] : realizationFunctor K hK ≅ thickeningFunctor K hK :=
  NatIso.ofComponents (fun p => TopCat.isoOfHomeo (X := TopCat.of (Realization (K p)))
      (Y := TopCat.of (ComplexThickening (K p))) (ComplexThickening.realizationHomeomorph (K p)))
    fun {_ _} h => by
      ext x
      apply Subtype.ext
      apply FiniteProbability.ext
      change (realizationMap (hK (leOfHom h)) x : X →₀ ℝ) = x.1
      exact realizationMap_val _ x

/-- For a finite metric space, the persistent homology modules of the two filtrations are
isomorphic in every degree `i`, with coefficients in any object `R` of a category with homology
(the argument of Corollary 6.10 of arXiv:1706.04876). -/
def persistentHomologyIso [Finite X] (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ) :
    realizationFunctor K hK ⋙ (singularHomologyFunctor C i).obj R ≅
      thickeningFunctor K hK ⋙ (singularHomologyFunctor C i).obj R :=
  Functor.isoWhiskerRight (realizationThickeningIso K hK) _

variable (X)

/-- The Vietoris–Rips filtration `r ↦ VR_<(X; r)`, `r > 0`. -/
def vietorisRipsLtFiltration : {r : ℝ // 0 < r} → AbstractSimplicialComplex X :=
  fun r => vietorisRipsLtComplex X r.2

/-- The Vietoris–Rips filtration `r ↦ VR_≤(X; r)`, `r ≥ 0`. -/
def vietorisRipsLeFiltration : {r : ℝ // 0 ≤ r} → AbstractSimplicialComplex X :=
  fun r => vietorisRipsLeComplex X r.2

/-- The Čech filtration `r ↦ Č_<(X; r)`, `r > 0`. -/
def cechLtFiltration : {r : ℝ // 0 < r} → AbstractSimplicialComplex X :=
  fun r => cechLtComplex X r.2

/-- The Čech filtration `r ↦ Č_≤(X; r)`, `r > 0`. -/
def cechLeFiltration : {r : ℝ // 0 < r} → AbstractSimplicialComplex X :=
  fun r => cechLeComplex X r.2

theorem monotone_vietorisRipsLtFiltration : Monotone (vietorisRipsLtFiltration X) :=
  fun _ _ h _ hσ => ⟨hσ.1, fun x hx y hy => (hσ.2 x hx y hy).trans_le h⟩

theorem monotone_vietorisRipsLeFiltration : Monotone (vietorisRipsLeFiltration X) :=
  fun _ _ h _ hσ => ⟨hσ.1, fun x hx y hy => (hσ.2 x hx y hy).trans h⟩

theorem monotone_cechLtFiltration : Monotone (cechLtFiltration X) :=
  fun _ _ h _ hσ => by
    obtain ⟨hne, z, hz⟩ := hσ
    exact ⟨hne, z, fun x hx => Metric.ball_subset_ball h (hz x hx)⟩

theorem monotone_cechLeFiltration : Monotone (cechLeFiltration X) :=
  fun _ _ h _ hσ => by
    obtain ⟨hne, z, hz⟩ := hσ
    exact ⟨hne, z, fun x hx => closure_mono (Metric.ball_subset_ball h) (hz x hx)⟩

variable {X}

/-- **Corollary 6.10** of arXiv:1706.04876 for `VR_<`: for a finite metric space `X` and every
degree `i`, the persistent homology modules of `VR^m_<(X; −)` and `VR_<(X; −)` are isomorphic. -/
theorem corollary_6_10_vietorisRipsLt [Finite X] (C : Type v) [Category.{w} C]
    [Limits.HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ) :
    Nonempty (realizationFunctor _ (monotone_vietorisRipsLtFiltration X) ⋙
        (singularHomologyFunctor C i).obj R ≅
      thickeningFunctor _ (monotone_vietorisRipsLtFiltration X) ⋙
        (singularHomologyFunctor C i).obj R) :=
  ⟨persistentHomologyIso _ _ C R i⟩

/-- **Corollary 6.10** of arXiv:1706.04876 for `VR_≤`: for a finite metric space `X` and every
degree `i`, the persistent homology modules of `VR^m_≤(X; −)` and `VR_≤(X; −)` are isomorphic. -/
theorem corollary_6_10_vietorisRipsLe [Finite X] (C : Type v) [Category.{w} C]
    [Limits.HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ) :
    Nonempty (realizationFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R ≅
      thickeningFunctor _ (monotone_vietorisRipsLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R) :=
  ⟨persistentHomologyIso _ _ C R i⟩

/-- **Corollary 6.10** of arXiv:1706.04876 for `Č_<`: for a finite metric space `X` and every
degree `i`, the persistent homology modules of `Č^m_<(X; −)` and `Č_<(X; −)` are isomorphic. -/
theorem corollary_6_10_cechLt [Finite X] (C : Type v) [Category.{w} C]
    [Limits.HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ) :
    Nonempty (realizationFunctor _ (monotone_cechLtFiltration X) ⋙
        (singularHomologyFunctor C i).obj R ≅
      thickeningFunctor _ (monotone_cechLtFiltration X) ⋙ (singularHomologyFunctor C i).obj R) :=
  ⟨persistentHomologyIso _ _ C R i⟩

/-- **Corollary 6.10** of arXiv:1706.04876 for `Č_≤`: for a finite metric space `X` and every
degree `i`, the persistent homology modules of `Č^m_≤(X; −)` and `Č_≤(X; −)` are isomorphic. -/
theorem corollary_6_10_cechLe [Finite X] (C : Type v) [Category.{w} C]
    [Limits.HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ) :
    Nonempty (realizationFunctor _ (monotone_cechLeFiltration X) ⋙
        (singularHomologyFunctor C i).obj R ≅
      thickeningFunctor _ (monotone_cechLeFiltration X) ⋙ (singularHomologyFunctor C i).obj R) :=
  ⟨persistentHomologyIso _ _ C R i⟩

end MetricReconstruction
