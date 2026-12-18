module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Pair
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Biprod

@[expose] public section

/-!
# Chain representatives of the Mayer–Vietoris boundary

The boundary map on a cycle expressed as a sum of chains from the two
members of an open cover is represented by the boundary of its first
summand, viewed as a cycle in the intersection. These formulas use the
same signs and small-chain isomorphism as the existing exact sequence.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe w v u

namespace TopComb

/-- Compute the Mayer–Vietoris boundary of a pushout of simplicial sets from a
decomposition of a cycle into two chains with opposite boundaries. -/
theorem mayerVietorisδ_homologyπ_of_chains {k : Type u} [Ring k]
    {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (R : ModuleCat.{max w v} k) (sq : IsPushout t l r b) [Mono t] {n m : ℕ} (h : m + 1 = n)
    (z₄ : (X₄.chainComplex R).cycles n) (z₁ : (X₁.chainComplex R).cycles m)
    (x₂ : (X₂.chainComplex R).X n) (x₃ : (X₃.chainComplex R).X n)
    (hz : ((SSet.chainComplexMap r R).f n).hom x₂ + ((SSet.chainComplexMap b R).f n).hom x₃ =
      ((X₄.chainComplex R).iCycles n).hom z₄)
    (h₂ : ((X₂.chainComplex R).d n m).hom x₂ =
      ((SSet.chainComplexMap t R).f m).hom (((X₁.chainComplex R).iCycles m).hom z₁))
    (h₃ : ((X₃.chainComplex R).d n m).hom x₃ =
      -((SSet.chainComplexMap l R).f m).hom (((X₁.chainComplex R).iCycles m).hom z₁)) :
    (SSet.mayerVietorisδ R sq n m h).hom (((X₄.chainComplex R).homologyπ n).hom z₄) =
      ((X₁.chainComplex R).homologyπ m).hom z₁ := by
  let K₂ := X₂.chainComplex R
  let K₃ := X₃.chainComplex R
  let e₂ : K₂ ⟶ K₂ ⊞ K₃ := biprod.inl
  let e₃ : K₃ ⟶ K₂ ⊞ K₃ := biprod.inr
  let x : (K₂ ⊞ K₃).X n := (e₂.f n).hom x₂ + (e₃.f n).hom x₃
  rw [SSet.mayerVietorisδ_def R sq n m h]
  refine (SSet.shortExact_mayerVietorisShortComplex R sq).moduleCat_δ_homologyπ n m h z₄ x ?_ z₁ ?_
  · change ((biprod.desc (SSet.chainComplexMap r R) (SSet.chainComplexMap b R)).f n).hom x =
      ((X₄.chainComplex R).iCycles n).hom z₄
    calc
      _ = ((SSet.chainComplexMap r R).f n).hom x₂ + ((SSet.chainComplexMap b R).f n).hom x₃ := by
        simp only [x, map_add, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
          e₂, e₃, biprod.inl_desc, biprod.inr_desc]
      _ = _ := hz
  · change ((biprod.lift (SSet.chainComplexMap t R) (-SSet.chainComplexMap l R)).f m).hom
      (((X₁.chainComplex R).iCycles m).hom z₁) = ((K₂ ⊞ K₃).d n m).hom x
    rw [HomologicalComplex.biprod_lift_f_apply, show x = (e₂.f n).hom x₂ + (e₃.f n).hom x₃ from rfl,
      map_add, HomologicalComplex.Hom.comm_apply, HomologicalComplex.Hom.comm_apply, h₂, h₃]
    rfl

open TopCat in
/-- A small singular cycle split as chains in `U` and `V` has Mayer–Vietoris
boundary represented by the boundary of the `U` chain in the intersection. -/
theorem singular_mayerVietorisδ_homologyπ_of_chains {k : Type u} [Ring k] (R : ModuleCat.{max w v} k)
    {X : TopCat.{w}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {n m : ℕ} (h : m + 1 = n)
    (z : ((X.smallSingularSubcomplex ![U, V]).toSSet.chainComplex R).cycles n)
    (zI : ((toSSet.obj (of ↥(U ∩ V))).chainComplex R).cycles m)
    (x : ((toSSet.obj (of ↥U)).chainComplex R).X n)
    (y : ((toSSet.obj (of ↥V)).chainComplex R).X n)
    (hz : ((SSet.chainComplexMap (toSmallSingularSubcomplex ![U, V]
        (Matrix.cons_val_zero U ![V]).superset) R).f n).hom x +
      ((SSet.chainComplexMap (toSmallSingularSubcomplex ![U, V]
        ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset) R).f n).hom y =
      (((X.smallSingularSubcomplex ![U, V]).toSSet.chainComplex R).iCycles n).hom z)
    (hx : (((toSSet.obj (of ↥U)).chainComplex R).d n m).hom x =
      ((SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.inclusion
        (Set.inter_subset_left (s := U) (t := V))))) R).f m).hom
        ((((toSSet.obj (of ↥(U ∩ V))).chainComplex R).iCycles m).hom zI))
    (hy : (((toSSet.obj (of ↥V)).chainComplex R).d n m).hom y =
      -((SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.inclusion
        (Set.inter_subset_right (s := U) (t := V))))) R).f m).hom
        ((((toSSet.obj (of ↥(U ∩ V))).chainComplex R).iCycles m).hom zI)) :
    (TopCat.mayerVietorisδ R hU hV hUV n m h).hom
        ((SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R n).hom
          ((((X.smallSingularSubcomplex ![U, V]).toSSet.chainComplex R).homologyπ n).hom z)) =
      ((((toSSet.obj (of ↥(U ∩ V))).chainComplex R).homologyπ m).hom zI) := by
  rw [← ModuleCat.comp_apply, TopCat.homologyMap_ι_comp_mayerVietorisδ R hU hV hUV n m h]
  exact mayerVietorisδ_homologyπ_of_chains R (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V)
    h z zI x y hz hx hy

open Simplicial in
/-- Compute the relative cochain Mayer–Vietoris boundary when the difference of
two cochains restricts to the input cocycle and their coboundaries restrict
from a common cocycle. -/
theorem mayerVietorisCochainδ_homologyπ_of_cochains {k : Type u} [CommRing k]
    {P₁ P₂ P₃ P₄ : SSetPair.{w}} {t : P₁ ⟶ P₂} {l : P₁ ⟶ P₃} {r : P₂ ⟶ P₄} {b : P₃ ⟶ P₄}
    (R M : ModuleCat.{max w v} k) (sqL : IsPushout t.left l.left r.left b.left)
    (sqR : IsPushout t.right l.right r.right b.right) [Mono t.left] [Mono t.right]
    {n m : ℕ} (h : n + 1 = m)
    (z₁ : ((P₁.chainComplex R).linearYonedaObj k M).cycles n)
    (z₄ : ((P₄.chainComplex R).linearYonedaObj k M).cycles m)
    (x₂ : ((P₂.chainComplex R).linearYonedaObj k M).X n)
    (x₃ : ((P₃.chainComplex R).linearYonedaObj k M).X n)
    (hz : ((SSetPair.cochainComplexMap (R := R) (k := k) (M := M) t).f n).hom x₂ -
        ((SSetPair.cochainComplexMap (R := R) (k := k) (M := M) l).f n).hom x₃ =
      (((P₁.chainComplex R).linearYonedaObj k M).iCycles n).hom z₁)
    (h₂ : (((P₂.chainComplex R).linearYonedaObj k M).d n m).hom x₂ =
      ((SSetPair.cochainComplexMap (R := R) (k := k) (M := M) r).f m).hom
        ((((P₄.chainComplex R).linearYonedaObj k M).iCycles m).hom z₄))
    (h₃ : (((P₃.chainComplex R).linearYonedaObj k M).d n m).hom x₃ =
      ((SSetPair.cochainComplexMap (R := R) (k := k) (M := M) b).f m).hom
        ((((P₄.chainComplex R).linearYonedaObj k M).iCycles m).hom z₄)) :
    (SSetPair.mayerVietorisCochainδ R k M sqL sqR n m h).hom
        ((((P₁.chainComplex R).linearYonedaObj k M).homologyπ n).hom z₁) =
      (((P₄.chainComplex R).linearYonedaObj k M).homologyπ m).hom z₄ := by
  let Kᵢ (P : SSetPair.{w}) := (P.chainComplex R).linearYonedaObj k M
  let φ {P Q : SSetPair.{w}} (f : P ⟶ Q) : Kᵢ Q ⟶ Kᵢ P := SSetPair.cochainComplexMap f
  let e₂ : Kᵢ P₂ ⟶ Kᵢ P₂ ⊞ Kᵢ P₃ := biprod.inl
  let e₃ : Kᵢ P₃ ⟶ Kᵢ P₂ ⊞ Kᵢ P₃ := biprod.inr
  let x : (Kᵢ P₂ ⊞ Kᵢ P₃).X n := (e₂.f n).hom x₂ + (e₃.f n).hom x₃
  rw [SSetPair.mayerVietorisCochainδ_def R k M sqL sqR n m h]
  refine (SSetPair.shortExact_mayerVietorisCochainShortComplex R k M sqL sqR).moduleCat_δ_homologyπ
    n m (show (ComplexShape.up ℕ).Rel n m from h) z₁ x ?_ z₄ ?_
  · change ((biprod.desc (φ t) (-φ l)).f n).hom x = ((Kᵢ P₁).iCycles n).hom z₁
    calc
      _ = ((φ t).f n).hom x₂ + ((-φ l).f n).hom x₃ := by
        simp only [x, map_add, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
          e₂, e₃, biprod.inl_desc, biprod.inr_desc]
      _ = _ := by
        rw [HomologicalComplex.neg_f_apply, ModuleCat.hom_neg, LinearMap.neg_apply, ← sub_eq_add_neg]
        exact hz
  · change ((biprod.lift (φ r) (φ b)).f m).hom (((Kᵢ P₄).iCycles m).hom z₄) =
      ((Kᵢ P₂ ⊞ Kᵢ P₃).d n m).hom x
    rw [HomologicalComplex.biprod_lift_f_apply, show x = (e₂.f n).hom x₂ + (e₃.f n).hom x₃ from rfl,
      map_add, HomologicalComplex.Hom.comm_apply, HomologicalComplex.Hom.comm_apply]
    exact congrArg₂ (· + ·) (congrArg ((e₂.f m).hom) h₂.symm) (congrArg ((e₃.f m).hom) h₃.symm)

end TopComb
