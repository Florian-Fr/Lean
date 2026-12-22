module

public import TopComb.Homology.CrossLifts

/-!
# Homology by representatives

A representative records the underlying chain and the class of a cycle.
Epimorphic families of lifted relative cycles detect identities of morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
open TauCeti TauCeti.TopTriple

universe w v u

namespace TopComb.RelativeProduct

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

section General

variable {C : Type u} [Category.{v} C] [Abelian C] {U : C} {K L : ChainComplex C ℕ}

/-- The generalized element `a` is a cycle representing the class `x`. -/
def Represents (K : ChainComplex C ℕ) {p : ℕ} (a : U ⟶ K.X p) (x : U ⟶ K.homology p) : Prop :=
  ∃ z : U ⟶ K.cycles p, z ≫ K.iCycles p = a ∧ z ≫ K.homologyπ p = x

namespace Represents

variable {p : ℕ} {a b : U ⟶ K.X p} {x y : U ⟶ K.homology p}

theorem unique (hx : Represents K a x) (hy : Represents K a y) : x = y := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  rw [(cancel_mono (K.iCycles p)).mp (hz.trans ht.symm)]

theorem add (hx : Represents K a x) (hy : Represents K b y) :
    Represents K (a + b) (x + y) := by
  obtain ⟨z, rfl, rfl⟩ := hx
  obtain ⟨t, rfl, rfl⟩ := hy
  exact ⟨z + t, Preadditive.add_comp .., Preadditive.add_comp ..⟩

theorem zsmul (hx : Represents K a x) (d : ℤ) : Represents K (d • a) (d • x) := by
  obtain ⟨z, rfl, rfl⟩ := hx
  exact ⟨d • z, Preadditive.zsmul_comp .., Preadditive.zsmul_comp ..⟩

theorem zero : Represents K (0 : U ⟶ K.X p) 0 := ⟨0, zero_comp, zero_comp⟩

theorem map (hx : Represents K a x) (f : K ⟶ L) :
    Represents L (a ≫ f.f p) (x ≫ homologyMap f p) := by
  obtain ⟨z, rfl, rfl⟩ := hx
  exact ⟨z ≫ cyclesMap f p, by rw [Category.assoc, cyclesMap_i, Category.assoc],
    by rw [Category.assoc, Category.assoc, homologyπ_naturality]⟩

end Represents

end General

section Pair

variable {X : TopCat.{w}} (A : Set X)
  {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C) {U : C}

/-- Every degree of relative homology admits a surjective family of lifted representatives. -/
theorem exists_epi_relativeClass {p i : ℕ} (hi : (ComplexShape.down ℕ).next p = i) :
    ∃ (U : C) (a : U ⟶ (chains X R).X p) (a' : U ⟶ (chains (TopCat.of A) R).X i)
      (ha : a' ≫ (push (TopPair.ofSubset A).map R).f i = a ≫ (chains X R).d p i),
      Epi (relativeClass A R hi a a' ha) := by
  subst i
  let P := TopPair.ofSubset A
  let K := P.singularChainComplex R
  let q := (P.singularChainComplexπ R).f p
  let a := pullback.snd (K.iCycles p) q
  have had : (a ≫ ((TopPair.toSSetPair.obj P).right.chainComplex R).d p
      ((ComplexShape.down ℕ).next p)) ≫ (P.singularChainComplexπ R).f _ = 0 := by
    rw [Category.assoc, ← HomologicalComplex.Hom.comm, ← Category.assoc, ← pullback.condition,
      Category.assoc, K.iCycles_d, comp_zero]
  let hk := Abelian.monoIsKernelOfCokernel _
    ((TopPair.toSSetPair.obj P).isColimitCokernelCoforkChainComplexX R
      ((ComplexShape.down ℕ).next p))
  let a' := hk.lift (KernelFork.ofι _ had)
  have ha : a' ≫ (SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom R).f _ =
      a ≫ ((TopPair.toSSetPair.obj P).right.chainComplex R).d p _ :=
    hk.fac (KernelFork.ofι _ had) WalkingParallelPair.zero
  have he : pullback.fst (K.iCycles p) q =
      K.liftCycles (a ≫ q) _ rfl (pair_cycle' R P p a a' ha) := by
    rw [← cancel_mono (K.iCycles p), K.liftCycles_i, pullback.condition]
  refine ⟨_, a, a', ha, ?_⟩
  have h : Epi (pullback.fst (K.iCycles p) q ≫ K.homologyπ p) := inferInstance
  rw [he] at h
  exact h

variable {p i : ℕ} (hi : (ComplexShape.down ℕ).next p = i)
  (a : U ⟶ (chains X R).X p) (a' : U ⟶ (chains (TopCat.of A) R).X i)
  (ha : a' ≫ (push (TopPair.ofSubset A).map R).f i = a ≫ (chains X R).d p i)

theorem relativeClass_represents :
    Represents ((TopPair.ofSubset A).singularChainComplex R)
      (a ≫ ((TopPair.ofSubset A).singularChainComplexπ R).f p)
      (relativeClass A R hi a a' ha) :=
  ⟨_, HomologicalComplex.liftCycles_i _ _ _ _ _, rfl⟩

/-- The boundary on nonnegative homology, extended by zero in degree zero. -/
def connecting (p i : ℕ) :
    (TopPair.ofSubset A).singularHomology R p ⟶ (chains (TopCat.of A) R).homology i :=
  if h : i + 1 = p then (TopPair.ofSubset A).singularHomologyδ R p i h else 0

theorem connecting_represents :
    Represents (chains (TopCat.of A) R) a' (relativeClass A R hi a a' ha ≫ connecting A R p i) := by
  cases p with
  | zero =>
    have he : a' = 0 := by
      have h := ha
      rw [HomologicalComplex.shape _ _ _ (by simp), comp_zero] at h
      exact (cancel_mono ((push (TopPair.ofSubset A).map R).f i)).mp (h.trans zero_comp.symm)
    erw [connecting, dite_eq_right (Nat.succ_ne_zero i), comp_zero, he]
    exact Represents.zero
  | succ p =>
    have hi' : p = i := (ChainComplex.next_nat_succ p).symm.trans hi
    cases hi'
    erw [connecting, dite_eq_left (rfl : i + 1 = i + 1), relativeClass, Category.assoc]
    refine ⟨_, HomologicalComplex.liftCycles_i _ _ _ rfl
      (pair_boundary_cycle R (TopPair.ofSubset A) i a a' ha), ?_⟩
    exact (liftCycles_singularHomologyδ R (TopPair.ofSubset A) i a a' ha).symm

end Pair

end TopComb.RelativeProduct
