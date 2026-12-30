module

public import TopComb.BandPairs.Stages
public import TauCeti.AlgebraicTopology.Singular.Empty

/-!
# Projection from a band to an extended stage

The map on the ambient spaces of two pairs commutes on homology with
the projection to relative homology. When the target relative subspace
is empty this projection is invertible.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AlgebraicTopology
open scoped Classical ContinuousMap

universe u

namespace TopComb.BandPairs

open TopComb.BandDiamonds

open TopComb.ZigzagDistance

variable (k : Type u) [Field k] (p : ℕ)

/-- Projection to the value of the relative homology functor. -/
abbrev project (P : TopPair.{u}) :
    (hom k p).obj P.fst ⟶ (TopPair.singularHomologyFunctor (ModuleCat.of k k) p).obj P :=
  P.singularHomologyπ (ModuleCat.of k k) p ≫ (indexIso k p P).hom

theorem project_natural {P Q : TopPair.{u}} (g : P ⟶ Q) :
    (hom k p).map (TopPair.Hom.fst g) ≫ project k p Q =
      project k p P ≫ (TopPair.singularHomologyFunctor (ModuleCat.of k k) p).map g := by
  have m := TopPair.singularHomologyπ_naturality g (ModuleCat.of k k) p
  have n := index_natural k p g
  exact (Category.assoc
    (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst g)) (ModuleCat.of k k) p)
    (Q.singularHomologyπ (ModuleCat.of k k) p) (indexIso k p Q).hom).symm.trans
      ((congrArg (fun v => v ≫ (indexIso k p Q).hom) m).trans
        ((Category.assoc _ _ _).trans ((congrArg
          (fun v => P.singularHomologyπ (ModuleCat.of k k) p ≫ v) n).trans
            (Category.assoc _ _ _).symm)))

variable {X : Type u} [TopologicalSpace X] {a b c d : ℝ}
  (f : Height X d) (lo : ∀ x, a ≤ f.val x)

/-- Band inclusion into the ambient space at a later scale. -/
def into {s t : ℝ} (a : ℝ) (h : s ≤ t) :
    TopCat.of (space f.val a s) ⟶ (f.stage t).fst :=
  TopCat.ofHom (ContinuousMap.inclusion
    (show space f.val a s ⊆ {x | f.val x ≤ t} from fun _ h' => h'.2.trans h))

theorem into_expand {s t : ℝ} (a : ℝ) (h : s ≤ t) :
    into f a (le_refl s) ≫ TopPair.Hom.fst (f.filtration.map (homOfLE h)) =
      into f a h := by
  dsimp only [Height.filtration, Height.includeStage]
  erw [TopPair.ofInclusionMap_fst]
  rfl

/-- Value of an ordinary band class at a later extended scale. -/
abbrev sent {s t : ℝ} (a : ℝ) (h : s ≤ t) :
    H k p f.val a s ⟶ (f.extended k p).obj t :=
  (hom k p).map (into f a h) ≫ project k p (f.stage t)

theorem sent_natural {s t : ℝ} (a : ℝ) (h : s ≤ t) :
    sent k p f a (le_refl s) ≫ (f.extended k p).map (homOfLE h) = sent k p f a h := by
  let g : f.stage s ⟶ f.stage t := f.filtration.map (homOfLE h)
  let u := into f a (le_refl s)
  have m := project_natural k p g
  have n : (hom k p).map u ≫ (hom k p).map (TopPair.Hom.fst g) = (hom k p).map (into f a h) :=
    ((hom k p).map_comp u _).symm.trans (congrArg (hom k p).map (into_expand f a h))
  exact (Category.assoc ((hom k p).map u) (project k p (f.stage s))
    ((TopPair.singularHomologyFunctor (ModuleCat.of k k) p).map g)).trans
      ((congrArg (fun v => (hom k p).map u ≫ v) m.symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun v => v ≫ project k p (f.stage t)) n)))

theorem sent_inclusion {s t w : ℝ} (a : ℝ) (h : s ≤ t) (h' : t ≤ w) :
    ModuleCat.ofHom (inc k p f.val (le_refl a) h) ≫ sent k p f a h' =
      sent k p f a (h.trans h') := by
  let g := TopCat.ofHom (ContinuousMap.inclusion
    (preimage_mono (f := f.val) (Icc_subset_Icc (le_refl a) h)))
  have eq := (hom k p).map_comp g (into f a h')
  exact (Category.assoc ((hom k p).map g) _ _).symm.trans
    (congrArg (fun v => v ≫ project k p (f.stage w)) eq.symm)

include lo in
theorem into_iso (b : ℝ) : IsIso (into f a (le_refl b)) := by
  let q : space f.val a b ≃ₜ {x | f.val x ≤ b} := {
    toFun x := ⟨x.val,x.property.2⟩
    invFun x := ⟨x.val,lo _,x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := continuous_subtype_val.subtype_mk _
    continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact inferInstanceAs (IsIso
    (TopCat.isoOfHomeo (X := TopCat.of (space f.val a b)) (Y := (f.stage b).fst) q).hom)

include lo in
theorem sent_iso (hi : ∀ x, f.val x < d) (hd : b ≤ d) :
    IsIso (sent k p f a (le_refl b)) := by
  have : IsEmpty (f.stage b).snd := by
    refine ⟨fun x => ?_⟩
    have hz : 2 * d - f.val x.val ≤ b := x.property
    linarith [hi x.val]
  have := into_iso f lo b
  have : IsIso ((f.stage b).singularHomologyπ (ModuleCat.of k k) p) := inferInstance
  have hπ : IsIso (project k p (f.stage b)) := inferInstanceAs (IsIso
    ((f.stage b).singularHomologyπ (ModuleCat.of k k) p ≫ (indexIso k p (f.stage b)).hom))
  exact inferInstanceAs (IsIso ((hom k p).map (into f a (le_refl b)) ≫ project k p (f.stage b)))

end TopComb.BandPairs
