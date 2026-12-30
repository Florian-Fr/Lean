module

public import TopComb.BandPairs.Sequence

/-!
# Naturality for the upper bands

On the ambient band the inclusion of pairs induces the identity.
On the upper band it is the ordinary homology map for the inclusion
of the two closed bands.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AlgebraicTopology
open scoped Classical ContinuousMap

universe u

namespace TopComb.BandPairs

open TopComb.BandDiamonds

variable {X : Type u} [TopologicalSpace X] (k : Type u) [Field k] (p : ℕ) (f : X → ℝ)
  {a b c e : ℝ} (hab : a ≤ b) (h : b ≤ c) (d : ℝ)

theorem expand_full :
    TopPair.Hom.fst (expand f hab h d) = 𝟙 (TopCat.of (space f a d)) :=
  TopPair.ofInclusionMap_fst _ _

theorem expand_upper :
    TopPair.Hom.snd (expand f hab h d) =
      TopCat.ofHom (ContinuousMap.inclusion (preimage_mono (f := f)
        (Icc_subset_Icc h (le_refl d)))) := by
  ext x
  apply Subtype.ext
  unfold expand
  erw [TopPair.ofInclusionMap_snd_apply]
  rfl

theorem grow_fromFull :
    (grow k p f hab h d).comp (fromFull k p f (hab.trans h) d) = fromFull k p f hab d := by
  have hn := TopPair.singularHomologyπ_naturality (expand f hab h d) (ModuleCat.of k k) p
  erw [expand_full,CategoryTheory.Functor.map_id,SSet.homologyMap_id,Category.id_comp] at hn
  exact congrArg ModuleCat.Hom.hom hn.symm

theorem connect_grow :
    (connect k p f hab d).comp (grow k (p+1) f hab h d) =
      (inc k p f h (le_refl d)).comp (connect k p f (hab.trans h) d) := by
  have hn := TopPair.singularHomologyδ_naturality (ModuleCat.of k k)
    (expand f hab h d) (p+1) p
  rw [expand_upper] at hn
  exact congrArg ModuleCat.Hom.hom hn.symm

theorem grow_id : grow k p f hab (le_refl b) d = LinearMap.id := by
  have hh : expand f hab (le_refl b) d = 𝟙 _ := TopPair.ofInclusionMap_id
  rw [grow,hh,TopPair.singularHomologyMap_id]
  rfl

theorem grow_comp (g : c ≤ e) :
    (grow k p f hab h d).comp (grow k p f (hab.trans h) g d) =
      grow k p f hab (h.trans g) d := by
  have hh : expand f hab (h.trans g) d =
      expand f (hab.trans h) g d ≫ expand f hab h d := by
    unfold expand
    erw [← TopPair.ofInclusionMap_comp]
    rfl
  unfold grow
  rw [hh,TopPair.singularHomologyMap_comp]
  rfl

end TopComb.BandPairs
