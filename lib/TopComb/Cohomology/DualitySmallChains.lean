module

public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Relative
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# Relative singular cycle representatives subordinate to finite open covers

A relative homology class has a representative that is the image of a sum
of ordinary chains from the members of a finite open cover. The quotient
of the sum itself is a relative cycle.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex Simplicial Topology
open scoped BigOperators

universe w v u

namespace TopComb

private theorem exists_sum_chainComplexMap_of_cover {k : Type u} [Ring k] (R : ModuleCat.{max w v} k)
    {ι : Type (max w v)} [Fintype ι] {S : SSet.{w}} (T : ι → SSet.{w}) (f : ∀ i, T i ⟶ S) (n : ℕ)
    (hs : ∀ s : S _⦋n⦌, ∃ i, ∃ t : (T i) _⦋n⦌, (f i).app _ t = s)
    (z : (S.chainComplex R).X n) :
    ∃ x : ∀ i, ((T i).chainComplex R).X n, ∑ i, ((SSet.chainComplexMap (f i) R).f n).hom (x i) = z := by
  classical
  choose idx simplex hsimplex using hs
  let A (i : ι) : ModuleCat.{max w v} k := ((T i).chainComplex R).X n
  let F (i : ι) : A i ⟶ (S.chainComplex R).X n := (SSet.chainComplexMap (f i) R).f n
  let B := ModuleCat.of k (∀ i, A i)
  let sum : B ⟶ (S.chainComplex R).X n :=
    ModuleCat.ofHom (∑ i, (F i).hom.comp (LinearMap.proj i))
  let insert (i : ι) : A i ⟶ B := ModuleCat.ofHom (LinearMap.single k (fun j => A j) i)
  let g : (S.chainComplex R).X n ⟶ B :=
    Cofan.IsColimit.desc (S.isColimitChainComplexXCofan R n)
      fun a => (T (idx a)).ιChainComplex (simplex a) ≫ insert (idx a)
  have hsum (x : B) : sum.hom x = ∑ i, (F i).hom (x i) := by
    simp only [sum, ModuleCat.hom_ofHom, LinearMap.sum_apply, LinearMap.comp_apply]
    rfl
  have hinsert (i : ι) : insert i ≫ sum = F i := by
    ext x
    change sum.hom ((LinearMap.single k (fun j => A j) i) x) = (F i).hom x
    rw [hsum, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [LinearMap.single_apply, Pi.single_eq_of_ne hj]
    · simp
  have hg : g ≫ sum = 𝟙 _ := by
    apply SSet.chainComplex_hom_ext
    intro a
    have ha : S.ιChainComplex a ≫ g = (T (idx a)).ιChainComplex (simplex a) ≫ insert (idx a) :=
      Cofan.IsColimit.fac (S.isColimitChainComplexXCofan R n)
        (fun a => (T (idx a)).ιChainComplex (simplex a) ≫ insert (idx a)) a
    rw [← Category.assoc, ha, Category.assoc, hinsert, Category.comp_id]
    simp only [F, SSet.ι_chainComplexMap_f, hsimplex]
  exact ⟨g.hom z, (hsum _).symm.trans (ConcreteCategory.congr_hom hg z)⟩

/-- Represent a relative homology class by a relative cycle obtained from a sum of absolute
chains subordinate to a finite open cover. -/
theorem exists_relativeHomology_decomposition_of_finite_open_cover {k : Type u} [Ring k]
    (R : ModuleCat.{max w v} k) (P : TopPair.{w}) {ι : Type (max w v)} [Fintype ι]
    (U : ι → Set P.fst) (hU : ∀ i, IsOpen (U i)) (hu : ⋃ i, U i = Set.univ)
    (n : ℕ) (a : (P.singularChainComplex (C := ModuleCat.{max w v} k) R).homology n) :
    ∃ (x : ∀ i, ((TopCat.toSSet.obj (TopCat.of (U i))).chainComplex R).X n)
      (z : (P.singularChainComplex R).cycles n),
      ((P.singularChainComplexπ R).f n).hom
          (∑ i, ((SSet.chainComplexMap (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.subtypeVal (U i)))) R).f n).hom (x i)) =
        ((P.singularChainComplex R).iCycles n).hom z ∧
      ((P.singularChainComplex R).homologyπ n).hom z = a := by
  classical
  let S := P.fst.smallSingularSubcomplex U
  let Q := (TopPair.toSSetPair.obj P).restrict S
  let j : Q ⟶ TopPair.toSSetPair.obj P := (TopPair.toSSetPair.obj P).restrictι S
  have : IsIso (SSetPair.homologyMap j R n) := by
    have hj := P.isIso_homologyMap_restrictι_smallSingularSubcomplex R U hU hu n
    rw [TopPair.smallSingularSubcomplex_eq] at hj
    exact hj
  obtain ⟨a', ha'⟩ := (ConcreteCategory.bijective_of_isIso (SSetPair.homologyMap j R n)).2 a
  obtain ⟨z', hz'⟩ := (Q.chainComplex R).moduleCat_homologyπ_surjective n a'
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective ((Q.chainComplexπ R).f n)).mp inferInstance
    (((Q.chainComplex R).iCycles n).hom z')
  let T (i : ι) := TopCat.toSSet.obj (TopCat.of (U i))
  let f (i : ι) : T i ⟶ S.toSSet := TopCat.toSmallSingularSubcomplex U (i := i) Set.Subset.rfl
  have hs (s : S.toSSet _⦋n⦌) : ∃ i, ∃ t : (T i) _⦋n⦌, (f i).app _ t = s := by
    obtain ⟨i, hi⟩ := (TopCat.mem_smallSingularSubcomplex_iff P.fst U s.val).mp s.property
    have hsub : IsInducing (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) :=
      IsEmbedding.subtypeVal.isInducing
    obtain ⟨τ, hτ⟩ := (hsub.mem_range_toSSet_map_app_iff _ s.val).2
      (fun x hx => ⟨⟨x, hi hx⟩, rfl⟩)
    refine ⟨i, τ, ?_⟩
    apply Subtype.ext
    have ht := CategoryTheory.congr_app
      (TopCat.toSmallSingularSubcomplex_ι U (i := i) Set.Subset.rfl) (Opposite.op (SimplexCategory.mk n))
    exact (ConcreteCategory.congr_hom ht τ).trans hτ
  let cS : (S.toSSet.chainComplex R).X n := c
  obtain ⟨x, hx⟩ := exists_sum_chainComplexMap_of_cover R T f n hs cS
  let z := (cyclesMap (SSetPair.chainComplexMap j R) n).hom z'
  refine ⟨x, z, ?_, ?_⟩
  · have hf (i : ι) : f i ≫ S.ι = TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) :=
      TopCat.toSmallSingularSubcomplex_ι U (i := i) Set.Subset.rfl
    have hc' : ((SSet.chainComplexMap S.ι R).f n).hom cS =
        ∑ i, ((SSet.chainComplexMap (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.subtypeVal (U i)))) R).f n).hom (x i) := by
      rw [← hx, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← ModuleCat.comp_apply, SSet.chainComplexMap_f_comp, hf]
    have hcomp : (SSet.chainComplexMap j.right R).f n ≫ (P.singularChainComplexπ R).f n =
        (Q.chainComplexπ R).f n ≫ (SSetPair.chainComplexMap j R).f n :=
      congrArg (fun f => f.f n) (SSetPair.chainComplexπ_naturality R j)
    calc
      _ = ((P.singularChainComplexπ R).f n).hom (((SSet.chainComplexMap S.ι R).f n).hom cS) :=
        congrArg ((P.singularChainComplexπ R).f n).hom hc'.symm
      _ = ((P.singularChainComplexπ R).f n).hom (((SSet.chainComplexMap j.right R).f n).hom c) := by
        rw [show j.right = S.ι from SSetPair.restrictι_right _ _]
        rfl
      _ = ((SSetPair.chainComplexMap j R).f n).hom (((Q.chainComplexπ R).f n).hom c) :=
        ConcreteCategory.congr_hom hcomp c
      _ = _ := (congrArg ((SSetPair.chainComplexMap j R).f n).hom hc).trans
        ((Q.chainComplex R).moduleCat_iCycles_cyclesMap_apply _ _ _).symm
  · change ((P.singularChainComplex R).homologyπ n).hom
      ((cyclesMap (SSetPair.chainComplexMap j R) n).hom z') = a
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyπ_naturality,
      ModuleCat.comp_apply, hz']
    exact ha'

end TopComb
