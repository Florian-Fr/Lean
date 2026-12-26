module

public import TopComb.CircleBoundaryIndex.PairEvaluation
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Singular.Sphere

@[expose] public section

/-!
# Integral homology of open covers

* `TopComb.FramedSurgery.homMap`: the homomorphism `f_*` of integral singular homology;
* `TopComb.FramedSurgery.homMap_eq_zero_of_cover`: a class of an open subset `U` of `X = U ∪ V` that
  vanishes in `X` vanishes in `Y` for a map `f : U → Y`, if `f` on `U ∩ V` factors through a space
  without homology in this dimension.
-/

noncomputable section

open Set Function Topology TauCeti CategoryTheory CategoryTheory.Limits
open TopComb.SimplexCochains TopComb.FramedManifolds

namespace TopComb.FramedSurgery

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The homomorphism `f_* : Hₙ(X; ℤ) → Hₙ(Y; ℤ)`. -/
abbrev homMap (f : C(X, Y)) (n : ℕ) : AbsHomology X n ⟶ AbsHomology Y n :=
  SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) intObj n

theorem homMap_comp (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (u : AbsHomology X n) :
    homMap (g.comp f) n u = homMap g n (homMap f n u) :=
  ConcreteCategory.congr_hom (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    intObj).map_comp (TopCat.ofHom f) (TopCat.ofHom g)) u

/-- Homotopic maps induce the same homomorphism. -/
theorem homMap_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ) :
    homMap f n = homMap g n := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (f := TopCat.ofHom f)
    (g := TopCat.ofHom g) H intObj n

/-- The homology of a space that is homotopy equivalent to a space without homology. -/
theorem homology_eq_zero_of_retract {f : C(X, Y)} {g : C(Y, X)}
    (h : (g.comp f).Homotopic (.id X)) {n : ℕ} (hY : ∀ u : AbsHomology Y n, u = 0)
    (u : AbsHomology X n) : u = 0 := by
  have h1 : homMap (g.comp f) n u = homMap (.id X) n u := by rw [homMap_eq_of_homotopic h]
  have h2 : homMap (.id X) n u = u :=
    ConcreteCategory.congr_hom (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
      n).obj intObj).map_id (TopCat.of X)) u
  rw [← h2, ← h1, homMap_comp, hY (homMap f n u), map_zero]

/-- **Exactness of the Mayer–Vietoris sequence**: if a class `u` of an open subset `U` vanishes in
`X = U ∪ V`, then it is the image of a class of `U ∩ V` that vanishes in `V`. -/
theorem exists_inter_of_eq_zero {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    {n : ℕ} (u : AbsHomology U n) (hu : homMap (ContinuousMap.subtypeVal U) n u = 0) :
    ∃ z : AbsHomology (U ∩ V : Set X) n,
      homMap (ContinuousMap.inclusion inter_subset_left) n z = u := by
  have h1 := TopCat.mayerVietoris_exact₂ (X := TopCat.of X) intObj hU hV hUV n
  let v : ((AbsHomology U n ⊞ AbsHomology V n : ModuleCat.{0} ℤ)) :=
    (biprod.inl : AbsHomology U n ⟶ AbsHomology U n ⊞ AbsHomology V n) u
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 h1 v
    ((ConcreteCategory.congr_hom (SSet.inl_mayerVietorisFromBiprod intObj _ _ n) u).trans hu)
  refine ⟨z, ?_⟩
  have h2 := congrArg (biprod.fst : AbsHomology U n ⊞ AbsHomology V n ⟶ AbsHomology U n) hz
  have h3 := ConcreteCategory.congr_hom (SSet.mayerVietorisToBiprod_fst intObj
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_left (s := U)
      (t := V))))) (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
        (inter_subset_right (s := U) (t := V))))) n) z
  have h4 := ConcreteCategory.congr_hom
    (biprod.inl_fst : (biprod.inl : AbsHomology U n ⟶ AbsHomology U n ⊞ AbsHomology V n) ≫ _ = _) u
  exact h3.symm.trans (h2.trans h4)

/-- **Classes of an open subset that vanish in the union.** Let `X = U ∪ V` with open subsets, let
`u ∈ Hₙ(U; ℤ)` vanish in `X`, and let the restriction of `f : U → Y` to `U ∩ V` factor through a
space `Z` with `Hₙ(Z; ℤ) = 0`. Then `f_* u = 0`. -/
theorem homMap_eq_zero_of_cover {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    {n : ℕ} (u : AbsHomology U n) (hu : homMap (ContinuousMap.subtypeVal U) n u = 0) (f : C(U, Y))
    (g : C((U ∩ V : Set X), Z)) (h : C(Z, Y)) (hZ : ∀ z : AbsHomology Z n, z = 0)
    (hf : f.comp (ContinuousMap.inclusion inter_subset_left) = h.comp g) : homMap f n u = 0 := by
  obtain ⟨z, rfl⟩ := exists_inter_of_eq_zero hU hV hUV u hu
  rw [← homMap_comp, hf, homMap_comp, hZ (homMap g n z), map_zero]

/-- The groups `H_q(V × Sˡ; ℤ)`, `q ≠ 0, l`, vanish for a real vector space `V`. -/
theorem homology_prod_sphere_eq_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {l q : ℕ}
    (hq : q ≠ 0) (hl : q ≠ l)
    (u : AbsHomology (V × Metric.sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1) q) : u = 0 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  have h1 := isZero_singularHomologyFunctor_topCatSphere_of_ne (C := ModuleCat.{0} ℤ) intObj hl
  let e : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1, TopCat.sphere.{0} l) :=
    ⟨ULift.up, continuous_uliftUp⟩
  let e' : C(TopCat.sphere.{0} l, Metric.sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1) :=
    ⟨ULift.down, continuous_uliftDown⟩
  refine homology_eq_zero_of_retract (Y := TopCat.sphere.{0} l) (f := e.comp .snd)
    (g := (ContinuousMap.const _ 0).prodMk e') ?_
    (fun z ↦ (ModuleCat.subsingleton_of_isZero h1).elim _ _) u
  exact ⟨{ toFun := fun p ↦ ((p.1 : ℝ) • p.2.1, p.2.2)
           continuous_toFun := by fun_prop
           map_zero_left := fun p ↦ Prod.ext (zero_smul ℝ p.1) rfl
           map_one_left := fun p ↦ Prod.ext (one_smul ℝ p.1) rfl }⟩

end TopComb.FramedSurgery
