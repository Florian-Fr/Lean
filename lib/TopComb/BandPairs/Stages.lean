module

public import TopComb.BandPairs.Naturality

/-!
# Identification with the relative stages of extended persistence

For a height bounded between a and d, the scale 2d − b has full ambient
band [a,d] and relative subspace [b,d]. The identification commutes with
the change of both stage parameters.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AlgebraicTopology
open scoped Classical ContinuousMap

universe u

namespace TopComb.BandPairs

open TopComb.BandDiamonds

open TopComb.ZigzagDistance

variable {X : Type u} [TopologicalSpace X] {a b c d : ℝ}

/-- Identity on points between two descriptions of the same pair of subsets. -/
def identify {A B A' B' : Set X} (h : A ⊆ B) (g : A' ⊆ B')
    (ha : A = A') (hb : B = B') :
    TopPair.ofInclusion (X := TopCat.of X) h ≅ TopPair.ofInclusion (X := TopCat.of X) g where
  hom := TopPair.ofInclusionMap h g (ContinuousMap.inclusion hb.subset) (fun _ hx => ha.subset hx)
  inv := TopPair.ofInclusionMap g h (ContinuousMap.inclusion hb.symm.subset)
    (fun _ hx => ha.symm.subset hx)
  hom_inv_id := by
    subst ha hb
    erw [← TopPair.ofInclusionMap_comp]
    exact TopPair.ofInclusionMap_id
  inv_hom_id := by
    subst ha hb
    erw [← TopPair.ofInclusionMap_comp]
    exact TopPair.ofInclusionMap_id

variable (f : Height X d) (lo : ∀ x, a ≤ f.val x)

omit [TopologicalSpace X] in
theorem high_set (b : ℝ) : space f.val b d = {x | 2 * d - f.val x ≤ 2 * d - b} := by
  ext x
  change (b ≤ f.val x ∧ f.val x ≤ d) ↔ _
  rw [mem_ofPred_eq, sub_le_sub_iff_left]
  exact and_iff_left (f.bound x)

omit [TopologicalSpace X] in
include lo in
theorem full_set (hd : b ≤ d) : space f.val a d = {x | f.val x ≤ 2 * d - b} := by
  ext x
  exact iff_of_true ⟨lo x,f.bound x⟩ ((f.bound x).trans
    (show d ≤ 2 * d - b by linarith))

/-- Relative-band pair at reversed height. -/
def relativeStage (lo : ∀ x, a ≤ f.val x) (hab : a ≤ b) (hd : b ≤ d) :
    pair f.val hab d ≅ f.stage (2 * d - b) :=
  identify _ (f.subset _) (high_set f b) (full_set f lo hd)

theorem expand_stage (hab : a ≤ b) (h : b ≤ c) (hd : c ≤ d) :
    expand f.val hab h d ≫ (relativeStage f lo hab (h.trans hd)).hom =
      (relativeStage f lo (hab.trans h) hd).hom ≫
        f.filtration.map (homOfLE (sub_le_sub_left h (2 * d))) := by
  dsimp only [Height.filtration, Height.includeStage, relativeStage, identify, expand]
  exact TopPair.ofInclusionMap_comp_ofInclusionMap_eq _ _ _ _ _ _ _ _ (fun _ => rfl)

variable (k : Type u) [Field k] (p : ℕ)

/-- Relative singular homology viewed as the value of the homology functor. -/
def indexIso (P : TopPair.{u}) :
    P.singularHomology (C := ModuleCat.{u} k) (ModuleCat.of k k) p ≅
      (TopPair.singularHomologyFunctor (ModuleCat.of k k) p).obj P :=
  eqToIso (TopPair.singularHomologyFunctor_obj P (ModuleCat.of k k) p).symm

theorem index_natural {P Q : TopPair.{u}} (g : P ⟶ Q) :
    TopPair.singularHomologyMap g (ModuleCat.of k k) p ≫ (indexIso k p Q).hom =
      (indexIso k p P).hom ≫ (TopPair.singularHomologyFunctor (ModuleCat.of k k) p).map g := by
  simp [indexIso,TopPair.singularHomologyFunctor_map]

/-- Homology of the upper band pair identified with its extended persistence stage. -/
def relativeIso (lo : ∀ x, a ≤ f.val x) (hab : a ≤ b) (hd : b ≤ d) :
    Rel k p f.val hab d ≅ (f.extended k p).obj (2 * d - b) :=
  indexIso k p _ ≪≫ (TopPair.singularHomologyFunctor (ModuleCat.of k k) p).mapIso
    (relativeStage f lo hab hd)

theorem relative_natural (hab : a ≤ b) (h : b ≤ c) (hd : c ≤ d) :
    TopPair.singularHomologyMap (expand f.val hab h d) (ModuleCat.of k k) p ≫
      (relativeIso f k p lo hab (h.trans hd)).hom =
      (relativeIso f k p lo (hab.trans h) hd).hom ≫
        (f.extended k p).map (homOfLE (sub_le_sub_left h (2 * d))) := by
  dsimp only [relativeIso,Iso.trans_hom,
    Height.extended,CategoryTheory.Functor.comp_map]
  erw [CategoryTheory.Functor.mapIso_hom,CategoryTheory.Functor.mapIso_hom,
    ← Category.assoc,index_natural,Category.assoc,Category.assoc,
    ← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,expand_stage f lo hab h hd]
  rfl

theorem relative_map (hab : a ≤ b) (h : b ≤ c) (hd : c ≤ d) :
    ((relativeIso f k p lo hab (h.trans hd)).hom.hom).comp (grow k p f.val hab h d) =
      ((f.extended k p).map (homOfLE (sub_le_sub_left h (2 * d)))).hom.comp
        (relativeIso f k p lo (hab.trans h) hd).hom.hom :=
  congrArg ModuleCat.Hom.hom (relative_natural f lo k p hab h hd)

end TopComb.BandPairs
