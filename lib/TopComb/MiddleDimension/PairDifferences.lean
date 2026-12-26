module

public import TopComb.MiddleDimension.MiddleForm
public import TopComb.FramedSurgery.OpenCoverHomology

@[expose] public section

/-!
# Differences of relative classes

Let `f, g : (X, A) → (Y, B)` be maps of pairs whose restrictions `A → B` are homotopic. For every
class `w ∈ Hₙ₊₁(X, A; ℤ)` the difference `f_* w - g_* w` is the image of a class in `Hₙ₊₁(Y; ℤ)`
(`TopComb.MiddleDimension.exists_toPair_eq_sub`).
-/

noncomputable section

open CategoryTheory Limits TauCeti Set Topology
open TopComb.SimplexCochains TopComb.FramedManifolds TopComb.InvolutionSignature
open TopComb.FramedSurgery

namespace TopComb.MiddleDimension

variable {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
  {B : Set Y} {n : ℕ}

/-- The homomorphism `Hₙ(X; ℤ) → Hₙ(X, A; ℤ)`. -/
def toPair (A : Set X) (n : ℕ) : AbsHomology X n ⟶ PairHomology X A n :=
  (TopPair.ofSubset (X := TopCat.of X) A).singularHomologyπ intObj n

theorem pairEval_toPair (v : AbsHomology X (n + 1)) (a : PairH k X A (n + 1)) :
    pairEval (toPair A (n + 1) v) a = absEval v (toAbs A (n + 1) a) := by
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) a
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ (n + 1) v
  have hs : IsChainOf (X := X) (A := A)
      (((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).iCycles (n + 1) z)
      (toPair A (n + 1)
        (((TopCat.toSSet.obj (TopCat.of X)).chainComplex intObj).homologyπ (n + 1) z)) :=
    ⟨HomologicalComplex.cyclesMap (pairChains X A).g (n + 1) z,
      (ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (pairChains X A).g (n + 1)) z).symm,
      (ConcreteCategory.congr_hom
        (HomologicalComplex.homologyπ_naturality (pairChains X A).g (n + 1)) z).symm⟩
  exact (pairEval_eq hφ hs).trans ((cycleValue_homologyπ hφ.isCocycle z).symm.trans
    (absEval_eq (hφ.represents (k := k)) _).symm)

theorem pairEval_sub (w w' : PairHomology X A (n + 1)) (a : PairH k X A (n + 1)) :
    pairEval (w - w') a = pairEval w a - pairEval w' a := by
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) a
  obtain ⟨s, z, hs, hz⟩ := exists_isChainOf w
  obtain ⟨s', z', hs', hz'⟩ := exists_isChainOf w'
  have h : IsChainOf (s - s') (w - w') :=
    ⟨z - z', by rw [map_sub, map_sub, hs, hs'], by rw [map_sub, hz, hz']⟩
  rw [pairEval_eq hφ h, pairEval_eq hφ ⟨z, hs, hz⟩, pairEval_eq hφ ⟨z', hs', hz'⟩]
  exact map_sub (chainValue φ).hom s s'

/-- **Differences of relative classes.** Let `f, g : (X, A) → (Y, B)` have homotopic restrictions
`A → B`. The class `f_* w - g_* w` is the image of a class in `Hₙ₊₁(Y; ℤ)`. -/
theorem exists_toPair_eq_sub {f g : C(X, Y)} (hf : MapsTo f A B) (hg : MapsTo g A B)
    {f' g' : C(A, B)} (h₁ : ∀ x, (f' x : Y) = f x) (h₂ : ∀ x, (g' x : Y) = g x)
    (h : f'.Homotopic g') (w : PairHomology X A (n + 1)) :
    ∃ v : AbsHomology Y (n + 1),
      toPair B (n + 1) v = pairPush f hf (n + 1) w - pairPush g hg (n + 1) w := by
  let P := TopPair.ofSubset (X := TopCat.of X) A
  let Q := TopPair.ofSubset (X := TopCat.of Y) B
  have key {j : C(X, Y)} (hj : MapsTo j A B) {j' : C(A, B)} (hj' : ∀ x, (j' x : Y) = j x) :
      Q.singularHomologyδ intObj (n + 1) n rfl (pairPush j hj (n + 1) w) =
        homMap j' n (P.singularHomologyδ intObj (n + 1) n rfl w) := by
    obtain rfl : j' = ⟨fun x ↦ ⟨j x, hj x.2⟩, by fun_prop⟩ :=
      ContinuousMap.ext fun x ↦ Subtype.ext (hj' x)
    have h3 : TopPair.Hom.snd (TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of Y)
        (TopCat.ofHom j) hj) = TopCat.ofHom ⟨fun x : A ↦ (⟨j x, hj x.2⟩ : B), by fun_prop⟩ :=
      TopCat.ext fun p ↦ Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ p)
    have h4 := (ConcreteCategory.congr_hom (TopPair.singularHomologyδ_naturality intObj
      (TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom j) hj)
        (n + 1) n rfl) w).symm
    rw [h3] at h4
    exact h4
  refine (ShortComplex.moduleCat_exact_iff _).1
    (Q.singularHomology_exact_relative intObj (n + 1) n rfl) _ ?_
  refine (map_sub (Q.singularHomologyδ intObj (n + 1) n rfl).hom _ _).trans ?_
  exact sub_eq_zero.2 ((key hf h₁).trans ((congrArg (fun F : AbsHomology A n ⟶ AbsHomology B n ↦
    F (P.singularHomologyδ intObj (n + 1) n rfl w)) (homMap_eq_of_homotopic h n)).trans
      (key hg h₂).symm))

end TopComb.MiddleDimension
