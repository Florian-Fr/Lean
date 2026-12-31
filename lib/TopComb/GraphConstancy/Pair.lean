module

public import TopComb.GraphConstancy.Bands

/-!
# Comparison of successive extended stages

Componentwise homotopy equivalences induce isomorphisms of relative
homology by the five lemma. Use the maps in the two closed filtrations
themselves, including for an interval crossing the reversal height.
-/

@[expose] public section

noncomputable section

open Set TopComb.GraphDiagrams TopComb.ThinBands TopComb.ZigzagDistance
open CategoryTheory AlgebraicTopology TauCeti
open scoped ContinuousMap Classical

universe u

namespace TopComb.GraphConstancy

variable {X : Type u} [TopologicalSpace X] {A B : Set X} {R s t : ℝ}
    (k : Type u) [Field k] (p : ℕ)

theorem inclusion_iso (h : A ⊆ B) (he : RegularInclusion h) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion h))) (ModuleCat.of k k) p) := by
  obtain ⟨e,he⟩ := he
  rw [← he]
  have h₁ := (e.singularHomologyIso (ModuleCat.of k k) p).isIso_hom
  rw [e.singularHomologyIso_hom] at h₁
  exact h₁

theorem pair_iso {P Q : TopPair.{u}} (φ : P ⟶ Q)
    (ha : ∀ m, IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst φ))
      (ModuleCat.of k k) m))
    (hb : ∀ m, IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd φ))
      (ModuleCat.of k k) m)) :
    IsIso ((TopPair.singularHomologyFunctor (ModuleCat.of k k) p).map φ) := by
  have := TopPair.isIso_singularHomologyMap_of_isIso (ModuleCat.of k k) φ p
    (ha p) (hb p) (fun m _ => ha m) (fun m _ => hb m)
  rw [TopPair.singularHomologyFunctor_map]
  infer_instance

theorem inclusions_iso {Y : TopCat.{u}} {U V U' V' : Set Y} (h : U ⊆ V) (h' : U' ⊆ V')
    (ha : V ⊆ V') (hb : U ⊆ U') (he : RegularInclusion ha) (he' : RegularInclusion hb) :
    IsIso ((TopPair.singularHomologyFunctor (ModuleCat.of k k) p).map
      (TopPair.ofInclusionMap h h' (ContinuousMap.inclusion ha) (fun _ hx => hb hx))) := by
  let φ := TopPair.ofInclusionMap h h' (ContinuousMap.inclusion ha) (fun _ hx => hb hx)
  have hf : TopPair.Hom.fst φ = TopCat.ofHom (ContinuousMap.inclusion ha) :=
    TopPair.ofInclusionMap_fst _ _
  have hg : TopPair.Hom.snd φ = TopCat.ofHom (ContinuousMap.inclusion hb) := by
    ext x
    apply Subtype.ext
    unfold φ
    erw [TopPair.ofInclusionMap_snd_apply]
    rfl
  refine pair_iso k p φ (fun m => ?_) (fun m => ?_)
  · rw [hf]
    exact inclusion_iso k m ha he
  rw [hg]
  exact inclusion_iso k m hb he'

theorem comparison (f : Height X R) (h : s ≤ t)
    (h₁ : RegularInclusion (show {x | f.val x ≤ s} ⊆ {x | f.val x ≤ t} from
      fun _ hx => le_trans hx h))
    (h₂ : RegularInclusion (show {x | 2*R - f.val x ≤ s} ⊆ {x | 2*R - f.val x ≤ t} from
      fun _ hx => le_trans hx h)) :
    IsIso ((f.extended k p).map (homOfLE h)) := by
  exact inclusions_iso k p (f.subset s) (f.subset t) _ _ h₁ h₂

end TopComb.GraphConstancy
