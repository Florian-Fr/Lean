module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TopComb.ClassifyingSpaces.Circle.CohomologyRing
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Homology and cohomology of a space covered by two open sets, in elements

Let `X` be the union of two open sets `A` and `B`. The Mayer–Vietoris sequences give the
following statements.

* `TopComb.MooreSpace.surjective_homologyMap_of_cover`: if `H_n(A ∩ B) → H_n(A)` is injective and
  `H_{n+1}(B) = 0`, then `H_{n+1}(A) → H_{n+1}(X)` is surjective.
* `TopComb.MooreSpace.exists_cohomology_eq_of_cover`: a class of `H^n(A)` which vanishes on
  `A ∩ B` is the restriction of a class of `H^n(X)`.
* `TopComb.MooreSpace.subsingleton_cohomology_of_cover`: if `H^{n+1}(A)`, `H^{n+1}(B)` and
  `H^n(A ∩ B)` vanish, so does `H^{n+1}(X)`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Limits TauCeti AlgebraicTopology

namespace TopComb.MooreSpace

variable {X : Type} [TopologicalSpace X] {A B : Set X}

/-- **Surjectivity on homology from a cover.** Let `X` be the union of open sets `A`, `B`. If
`H_n(A ∩ B) → H_n(A)` is injective and `H_{n+1}(B) = 0`, then `H_{n+1}(A) → H_{n+1}(X)` is
surjective. -/
theorem surjective_homologyMap_of_cover (k : Type) [Ring k] (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = univ) (n : ℕ)
    (hi : Function.Injective ((ContinuousMap.inclusion inter_subset_left :
      C((A ∩ B : Set X), A)).singularHomologyMap k n))
    (h0 : Subsingleton (((singularChains k).obj (TopCat.of B)).homology (n + 1))) :
    Function.Surjective ((ContinuousMap.subtypeVal A).singularHomologyMap k (n + 1)) := by
  intro x
  let R := ModuleCat.of k k
  let Y := TopCat.of X
  let A' : Set Y := A
  let B' : Set Y := B
  let δ := TopCat.mayerVietorisδ (X := Y) (U := A') (V := B') R hA hB hAB (n + 1) n
  have h1 : δ.hom x = 0 := by
    refine hi (Eq.trans ?_ (map_zero _).symm)
    have h2 := congrArg (· ≫ biprod.fst)
      (TopCat.mayerVietorisδ_toBiprod (X := Y) (U := A') (V := B') R hA hB hAB (n + 1) n)
    simp only [Category.assoc, SSet.mayerVietorisToBiprod_fst, zero_comp] at h2
    exact ConcreteCategory.congr_hom h2 x
  obtain ⟨y, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (TopCat.mayerVietoris_exact₃ (X := Y) (U := A') (V := B') R hA hB hAB (n + 1) n) x h1
  let HA := (TopCat.toSSet.obj (TopCat.of A')).homology R (n + 1)
  let HB := (TopCat.toSSet.obj (TopCat.of B')).homology R (n + 1)
  let pA : HA ⊞ HB ⟶ HA := biprod.fst
  let pB : HA ⊞ HB ⟶ HB := biprod.snd
  let iA : HA ⟶ HA ⊞ HB := biprod.inl
  let iB : HB ⟶ HA ⊞ HB := biprod.inr
  have h3 : iA.hom (pA.hom y) + iB.hom (pB.hom y) = y :=
    ConcreteCategory.congr_hom (biprod.total (X := HA) (Y := HB)) y
  have h4 : pB.hom y = 0 := h0.elim _ _
  rw [h4, map_zero, add_zero] at h3
  refine ⟨pA.hom y, ?_⟩
  have h5 := SSet.inl_mayerVietorisFromBiprod R
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A')))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal B'))) (n + 1)
  exact (ConcreteCategory.congr_hom h5 _).symm.trans
    (congrArg (SSet.mayerVietorisFromBiprod R _ _ (n + 1)).hom h3)

variable (K : Type) [CommRing K]

/-- **Extension of cohomology classes over a cover.** Let `X` be the union of open sets `A`, `B`.
A class of `H^n(A; K)` which restricts to zero on `A ∩ B` is the restriction of a class of
`H^n(X; K)`. -/
theorem exists_cohomology_eq_of_cover (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = univ) (n : ℕ)
    (a : CohomologyGroup K (TopCat.of A) n)
    (ha : cohomologyMap (TopCat.ofHom (ContinuousMap.inclusion inter_subset_left :
      C((A ∩ B : Set X), A))) n a = 0) :
    ∃ w : CohomologyGroup K (TopCat.of X) n,
      cohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal A)) n w = a := by
  let R := ModuleCat.of K K
  let Y := TopCat.of X
  let A' : Set Y := A
  let B' : Set Y := B
  let inl := biprod.inl (X := (TopCat.of A').singularCohomology R K R n)
    (Y := (TopCat.of B').singularCohomology R K R n)
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (TopCat.singularCohomologyMayerVietoris_exact₂ (X := Y) (U := A') (V := B') R K R hA hB hAB n)
    (inl a) ((ConcreteCategory.congr_hom
      (TopCat.inl_singularCohomologyMayerVietorisFromBiprod R K R A' B' n) a).trans ha)
  refine ⟨w, (ConcreteCategory.congr_hom
    (TopCat.singularCohomologyMayerVietorisToBiprod_fst R K R A' B' n) w).symm.trans ?_⟩
  refine (congrArg (biprod.fst (X := (TopCat.of A').singularCohomology R K R n)
    (Y := (TopCat.of B').singularCohomology R K R n)).hom hw).trans ?_
  exact ConcreteCategory.congr_hom biprod.inl_fst a

/-- **Vanishing of cohomology from a cover.** Let `X` be the union of open sets `A`, `B`. If
`H^{n+1}(A; K)`, `H^{n+1}(B; K)` and `H^n(A ∩ B; K)` vanish, then `H^{n+1}(X; K) = 0`. -/
theorem subsingleton_cohomology_of_cover (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = univ)
    (n : ℕ) (h1 : Subsingleton (CohomologyGroup K (TopCat.of A) (n + 1)))
    (h2 : Subsingleton (CohomologyGroup K (TopCat.of B) (n + 1)))
    (h3 : Subsingleton (CohomologyGroup K (TopCat.of (A ∩ B : Set X)) n)) :
    Subsingleton (CohomologyGroup K (TopCat.of X) (n + 1)) := by
  let R := ModuleCat.of K K
  let Y := TopCat.of X
  let A' : Set Y := A
  let B' : Set Y := B
  have h0 : IsZero ((TopCat.of A').singularCohomology R K R (n + 1) ⊞
      (TopCat.of B').singularCohomology R K R (n + 1)) :=
    (IsZero.iff_id_eq_zero _).2 (biprod.hom_ext _ _
      ((@ModuleCat.isZero_of_subsingleton _ _ _ h1).eq_of_tgt _ _)
      ((@ModuleCat.isZero_of_subsingleton _ _ _ h2).eq_of_tgt _ _))
  have h4 : IsZero ((TopCat.of ↥(A' ∩ B')).singularCohomology R K R n) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ h3
  exact ModuleCat.subsingleton_of_isZero
    ((TopCat.singularCohomologyMayerVietoris_exact₁ (X := Y) (U := A') (V := B') R K R hA hB hAB
      n (n + 1)).isZero_of_both_zeros (h4.eq_of_src _ _) (h0.eq_of_tgt _ _))

end TopComb.MooreSpace
