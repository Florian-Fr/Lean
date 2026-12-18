module

public import TopComb.Cohomology.DualityMayerVietorisChains
public import TopComb.Cohomology.CapBoundarySupports
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex MonoidalCategory

universe w v u

namespace TopComb

/-- The boundary of the left chain in a split cycle determines the connecting
class, including the cycle condition in the intersection. -/
theorem simplicial_mayerVietorisδ_homologyπ_of_left_boundary {k : Type u} [Ring k]
    {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (R : ModuleCat.{max w v} k) (sq : IsPushout t l r b) [Mono t] [Mono b] (m : ℕ)
    (z : (X₄.chainComplex R).cycles (m + 1))
    (x : (X₂.chainComplex R).X (m + 1)) (y : (X₃.chainComplex R).X (m + 1))
    (a : (X₁.chainComplex R).X m)
    (hz : ((SSet.chainComplexMap r R).f (m + 1)).hom x + ((SSet.chainComplexMap b R).f (m + 1)).hom y =
      ((X₄.chainComplex R).iCycles (m + 1)).hom z)
    (hx : ((X₂.chainComplex R).d (m + 1) m).hom x = ((SSet.chainComplexMap t R).f m).hom a) :
    ∃ zi : (X₁.chainComplex R).cycles m,
      ((X₁.chainComplex R).iCycles m).hom zi = a ∧
        (SSet.mayerVietorisδ R sq (m + 1) m rfl).hom
          (((X₄.chainComplex R).homologyπ (m + 1)).hom z) =
          ((X₁.chainComplex R).homologyπ m).hom zi := by
  have ht : Mono ((SSet.chainComplexMap t R).f (ComplexShape.down ℕ |>.next m)) :=
    inferInstanceAs (Mono ((SSet.chainComplexMap (SSetPair.of t).hom R).f _))
  have ha : ((X₁.chainComplex R).d m ((ComplexShape.down ℕ).next m)).hom a = 0 := by
    apply (ModuleCat.mono_iff_injective _).1 ht
    have hx' : ((X₂.chainComplex R).d (m + 1) m) x = (SSet.chainComplexMap t R).f m a := hx
    rw [← HomologicalComplex.Hom.comm_apply, ← hx', map_zero]
    rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
    rfl
  let zi := (X₁.chainComplex R).moduleCatCyclesMk a _ rfl ha
  have hzi : ((X₁.chainComplex R).iCycles m).hom zi = a :=
    (X₁.chainComplex R).iCycles_moduleCatCyclesMk m a _ rfl ha
  have hb : Mono ((SSet.chainComplexMap b R).f m) :=
    inferInstanceAs (Mono ((SSet.chainComplexMap (SSetPair.of b).hom R).f m))
  have hy : ((X₃.chainComplex R).d (m + 1) m).hom y = -((SSet.chainComplexMap l R).f m).hom a := by
    apply (ModuleCat.mono_iff_injective _).1 hb
    have hd := congrArg (((X₄.chainComplex R).d (m + 1) m).hom) hz
    change ((X₄.chainComplex R).d (m + 1) m)
        (((SSet.chainComplexMap r R).f (m + 1)) x + ((SSet.chainComplexMap b R).f (m + 1)) y) =
      ((X₄.chainComplex R).d (m + 1) m) (((X₄.chainComplex R).iCycles (m + 1)) z) at hd
    rw [map_add, HomologicalComplex.Hom.comm_apply, HomologicalComplex.Hom.comm_apply,
      HomologicalComplex.moduleCat_d_iCycles_apply] at hd
    change ((SSet.chainComplexMap r R).f m).hom (((X₂.chainComplex R).d (m + 1) m).hom x) +
      ((SSet.chainComplexMap b R).f m).hom (((X₃.chainComplex R).d (m + 1) m).hom y) = 0 at hd
    rw [hx, ← ModuleCat.comp_apply, SSet.chainComplexMap_f_comp, sq.w,
      ← SSet.chainComplexMap_f_comp, ModuleCat.comp_apply] at hd
    exact (eq_neg_of_add_eq_zero_right hd).trans (map_neg _ _).symm
  refine ⟨zi, hzi, mayerVietorisδ_homologyπ_of_chains R sq rfl z zi x y hz ?_ ?_⟩
  · rw [hzi]
    exact hx
  · rw [hzi]
    exact hy


/-- The signed cap-boundary formula computes the homological Mayer–Vietoris
connecting class when the left summand of a split cycle is obtained by
capping the first and overlap chains. -/
theorem simplicial_mayerVietorisδ_homologyπ_of_cap_split
    {k : Type (max w v)} [CommRing k] {X A B W U V Y : SSet.{w}}
    {f : W ⟶ U} {g : W ⟶ V} {r : U ⟶ Y} {s : V ⟶ Y}
    (sq : IsPushout f g r s) [Mono f] [Mono s]
    (a : A ⟶ X) (i : U ⟶ X) [Mono i] (b : B ⟶ U)
    {R S T M N Z : ModuleCat.{max w v} k}
    (u : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ N) (p q n : ℕ) (h : p + q = n)
    (φ : (X.chainComplex R).X p ⟶ M)
    (hφ : (SSet.chainComplexMap a R).f p ≫ φ = 0)
    (hdφ : (SSet.chainComplexMap (b ≫ i) R).f (p + 1) ≫ (X.chainComplex R).d (p + 1) p ≫ φ = 0)
    (x : Z ⟶ (B.chainComplex T).X (n + 1)) (y : Z ⟶ (A.chainComplex T).X (n + 1))
    (w : Z ⟶ (W.chainComplex T).X (n + 1)) (dz : Z ⟶ (A.chainComplex T).X n)
    (hdz : (x ≫ (SSet.chainComplexMap (b ≫ i) T).f (n + 1) +
        y ≫ (SSet.chainComplexMap a T).f (n + 1) + w ≫ (SSet.chainComplexMap (f ≫ i) T).f (n + 1)) ≫
          (X.chainComplex T).d (n + 1) n = dz ≫ (SSet.chainComplexMap a T).f n)
    (e : Z) (v : (V.chainComplex N).X (q + 1)) (z : (Y.chainComplex N).cycles (q + 1)) :
    let leftChain := (x ≫ (SSet.chainComplexMap b T).f (n + 1) + w ≫ (SSet.chainComplexMap f T).f (n + 1)) ≫
      simplicialCapChain (k := k) U u μ p (q + 1) (n + 1) (by omega) ((SSet.chainComplexMap i R).f p ≫ φ)
    let overlapCap := w ≫ simplicialCapChain (k := k) W u μ (p + 1) q (n + 1) (by omega)
      ((SSet.chainComplexMap (f ≫ i) R).f (p + 1) ≫ (X.chainComplex R).d (p + 1) p ≫ φ)
    (SSet.chainComplexMap r N).f (q + 1) (leftChain e) + (SSet.chainComplexMap s N).f (q + 1) v =
      (Y.chainComplex N).iCycles (q + 1) z →
    ∃ zi : (W.chainComplex N).cycles q,
      (W.chainComplex N).iCycles q zi = -((-1 : ℤ) ^ p) • overlapCap e ∧
      SSet.mayerVietorisδ N sq (q + 1) q rfl ((Y.chainComplex N).homologyπ (q + 1) z) =
        (W.chainComplex N).homologyπ q zi := by
  intro leftChain overlapCap hz
  have hd := simplicialCapChain_boundary_split_in_subobject (k := k) a i b f u μ p q n h φ hφ hdφ x y w dz hdz
  have hd' : leftChain ≫ (U.chainComplex N).d (q + 1) q =
      -((-1 : ℤ) ^ p) • (overlapCap ≫ (SSet.chainComplexMap f N).f q) := by
    exact ((Category.assoc _ _ _).trans hd).trans
      (congrArg (-((-1 : ℤ) ^ p) • ·) (Category.assoc _ _ _).symm)
  have hx : (U.chainComplex N).d (q + 1) q (leftChain e) =
      (SSet.chainComplexMap f N).f q (-((-1 : ℤ) ^ p) • overlapCap e) := by
    have hh := ConcreteCategory.congr_hom hd' e
    simpa only [ModuleCat.comp_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply, map_zsmul] using hh
  exact simplicial_mayerVietorisδ_homologyπ_of_left_boundary N sq q z (leftChain e) v
    (-((-1 : ℤ) ^ p) • overlapCap e) hz hx

end TopComb
