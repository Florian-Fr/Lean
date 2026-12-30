module

public import TopComb.BandPairs.Projection

/-!
# Ordinary and mixed arrows of extended persistence

For a strict upper bound, all first-half stages have empty relative
subspace. The mixed arrows go first to the full band and then to the
relative band pair. Together with the relative-stage formula this
identifies all three kinds of arrows.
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
  (f : Height X d) (lo : ∀ x, a ≤ f.val x) (k : Type u) [Field k] (p : ℕ)

/-- Ordinary first-half stage. -/
def ordinaryIso (lo : ∀ x, a ≤ f.val x) (hi : ∀ x, f.val x < d) (hb : b ≤ d) :
    H k p f.val a b ≅ (f.extended k p).obj b :=
  have := sent_iso k p f lo hi hb
  asIso (sent k p f a (le_refl b))

theorem ordinary_map (hi : ∀ x, f.val x < d) (h : b ≤ c) (hd : c ≤ d) :
    (ordinaryIso f k p lo hi hd).hom.hom.comp (inc k p f.val (le_refl a) h) =
      ((f.extended k p).map (homOfLE h)).hom.comp
        (ordinaryIso f k p lo hi (h.trans hd)).hom.hom :=
  congrArg ModuleCat.Hom.hom
    ((sent_inclusion k p f a h (le_refl c)).trans (sent_natural k p f a h).symm)

theorem full_relative (hac : a ≤ c) (hc : c ≤ d) :
    ModuleCat.ofHom (fromFull k p f.val hac d) ≫ (relativeIso f k p lo hac hc).hom =
      sent k p f a (show d ≤ 2 * d - c by linarith) := by
  let g := (relativeStage f lo hac hc).hom
  have hm : TopPair.Hom.fst g = into f a (show d ≤ 2 * d - c by linarith) := by
    dsimp only [g,relativeStage,identify]
    erw [TopPair.ofInclusionMap_fst]
    rfl
  exact (Category.assoc
    ((pair f.val hac d).singularHomologyπ (ModuleCat.of k k) p)
    (indexIso k p (pair f.val hac d)).hom
    ((TopPair.singularHomologyFunctor (ModuleCat.of k k) p).map g)).symm.trans
      ((project_natural k p g).symm.trans
        (congrArg (fun u => (hom k p).map u ≫ project k p (f.stage (2*d-c))) hm))

theorem mixed_map (hi : ∀ x, f.val x < d) (hb : b ≤ d) (hac : a ≤ c) (hc : c ≤ d) :
    (relativeIso f k p lo hac hc).hom.hom.comp
      ((fromFull k p f.val hac d).comp (inc k p f.val (le_refl a) hb)) =
      ((f.extended k p).map (homOfLE (show b ≤ 2 * d - c by linarith))).hom.comp
        (ordinaryIso f k p lo hi hb).hom.hom := by
  have hn := congrArg (fun g => ModuleCat.ofHom (inc k p f.val (le_refl a) hb) ≫ g)
    (full_relative f lo k p hac hc)
  exact congrArg ModuleCat.Hom.hom
    (hn.trans ((sent_inclusion k p f a hb (show d ≤ 2*d-c by linarith)).trans
      (sent_natural k p f a (show b ≤ 2*d-c by linarith)).symm))

end TopComb.BandPairs
