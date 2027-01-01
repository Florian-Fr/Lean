module

public import TopComb.RipsOperations.Sampling
public import TopComb.RipsHomology.Joint

/-!
# Reduced mod-two homology comparison

The samples and projections of the round models give the maps for an
interleaving on reduced singular homology. The comparison persists after
adding a wedge summand whose double shifts vanish.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti Real
open TopComb.OperationStability TopComb.Persistence
open scoped Classical

namespace TopComb.RipsOperations

variable {X Y W : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace W] {s t : ℝ}

/-- The persistent reduced homology of the strict Vietoris–Rips filtration. -/
abbrev homology (X : Type) [MetricSpace X] (m : ℕ) := openRips X ⋙ rFunctor m

theorem homology_empty (X : Type) [MetricSpace X] (m : ℕ) (s : ℝ) (hs : s ≤ 0) :
    IsZero ((homology X m).obj s) := by
  have : IsEmpty ((openRips X).obj s) := by
    constructor
    intro z
    obtain ⟨i, hi⟩ := support_nonempty (X := X) (r := s) z
    exact hs.not_gt (dist_nonneg.trans_lt (support_close z hi hi))
  exact isZero_reducedSingularHomologyFunctor_of_isEmpty _ _ m

theorem homology_homotopic {A B : TopCat.{0}} (m : ℕ) {f g : A ⟶ B}
    (h : ContinuousMap.Homotopic f.hom g.hom) :
    (rFunctor m).map f = (rFunctor m).map g := by
  obtain ⟨h⟩ := h
  exact reducedSingularHomologyFunctor_map_eq_of_homotopy _ (f := f) (g := g) h m

theorem homology_zero (m : ℕ) (h : s ≤ t)
    (hz : ∃ x : VR X t, (inc X h).Homotopic (ContinuousMap.const _ x)) :
    (homology X m).map (homOfLE h) = 0 := by
  obtain ⟨x, hx⟩ := hz
  let f : (openRips X).obj s ⟶ TopCat.of Unit := TopCat.ofHom (ContinuousMap.const _ ())
  let g : TopCat.of Unit ⟶ (openRips X).obj t := TopCat.ofHom (ContinuousMap.const _ x)
  have he := homology_homotopic m (f := (openRips X).map (homOfLE h)) (g := f ≫ g) hx
  refine he.trans ?_
  have ht : IsZero ((rFunctor m).obj (TopCat.of Unit)) :=
    isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ _ _
  rw [(rFunctor m).map_comp, ht.eq_of_src ((rFunctor m).map g) 0, comp_zero]

namespace Sampling

variable (S : Sampling X)

/-- Projection as an arrow of spaces. -/
def proj (s : ℝ) (h : s < cutoff) : (openRips X).obj s ⟶ TopCat.of X :=
  TopCat.ofHom (S.project h)

/-- Sampling as an arrow of spaces. -/
def choose : TopCat.of X ⟶ (openRips X).obj fine :=
  TopCat.ofHom S.points

theorem proj_natural (h : s ≤ t) (ht : t < cutoff) :
    (openRips X).map (homOfLE h) ≫ S.proj t ht = S.proj s (h.trans_lt ht) :=
  TopCat.ext (S.natural h ht)

/-- Interleaving data for each sphere and projective space. -/
def approximation (m : ℕ) :
    Approximation (homology X m) ((rFunctor m).obj (TopCat.of X)) where
  p s _ h := (rFunctor m).map (S.proj s h)
  j := (rFunctor m).map S.choose
  natural hs h ht := by
    rw [Functor.comp_map, ← Functor.map_comp, proj_natural]
  retract ht ha := by
    rw [Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
    exact (homology_homotopic m (f := 𝟙 _) (g := S.choose ≫
      (openRips X).map (homOfLE ht) ≫ S.proj _ ha) (S.retract ht ha)).symm.trans
        ((rFunctor m).map_id _)
  factor hs ha := by
    rw [Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
    exact (homology_homotopic m (f := (openRips X).map (homOfLE (forward _)))
      (g := S.proj _ ha ≫ S.choose ≫ (openRips X).map (homOfLE (before_twice hs)))
      (S.factor hs ha)).symm
  dies h ht := by rw [homology_zero m h (S.dies h ht), comp_zero]
  late s hs := homology_zero m (forward s) (S.late hs)
  empty := homology_empty X m

end Sampling

/-- Nonexpanding maps induce natural transformations of homology diagrams. -/
def onHomology (m : ℕ) (f : X → Y) (hf : Short f) : homology X m ⟶ homology Y m where
  app r := (rFunctor m).map (lift f hf (le_refl r))
  naturality := by
    intro s t h
    rw [Functor.comp_map, Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (rFunctor m).map
      ((lift_comp short_id hf hf rfl (leOfHom h) (le_refl t)).trans
        (lift_comp hf short_id hf rfl (le_refl s) (leOfHom h)).symm)

namespace Wedge

variable {x : X} {y : Y} (G : Wedge x y W)

theorem split (m : ℕ) (t : ℝ) :
    (onHomology m G.left G.short_left).app t ≫
      (onHomology m G.project G.short_project).app t = 𝟙 _ := by
  change (rFunctor m).map (lift G.left G.short_left (le_refl t)) ≫
    (rFunctor m).map (lift G.project G.short_project (le_refl t)) = _
  rw [← Functor.map_comp,
    lift_comp G.short_left G.short_project short_id (funext G.project_left),
    lift_id, (rFunctor m).map_id]
  rfl

theorem compare (m : ℕ) (s : ℝ)
    (hy : (homology Y m).map (homOfLE (forward s)) = 0) :
    (onHomology m G.project G.short_project).app s ≫
      (onHomology m G.left G.short_left).app s ≫ (homology W m).map (homOfLE (forward s)) =
      (homology W m).map (homOfLE (forward s)) := by
  let i := onHomology m G.left G.short_left
  let p := onHomology m G.project G.short_project
  let j := onHomology m G.right G.short_right
  let h := homOfLE (forward s)
  apply G.joint_epi_reduced m s
  · change i.app s ≫ p.app s ≫ i.app s ≫ _ = i.app s ≫ _
    rw [← Category.assoc, show i.app s ≫ p.app s = 𝟙 _ from G.split m s, Category.id_comp]
  · change j.app s ≫ p.app s ≫ i.app s ≫ (homology W m).map h =
      j.app s ≫ (homology W m).map h
    rw [← i.naturality, ← Category.assoc (p.app s), ← p.naturality,
      ← Category.assoc (j.app s), ← Category.assoc (j.app s), ← j.naturality, hy,
      zero_comp, zero_comp, zero_comp]

/-- Adding a wedge summand invisible after the double shift does not affect
the interleaving comparison object. -/
def approximation {m : ℕ} {A : ModuleCat F₂} (D : Approximation (homology X m) A)
    (hy : ∀ s, (homology Y m).map (homOfLE (forward s)) = 0) :
    Approximation (homology W m) A :=
  D.extend (onHomology m _ G.short_left) (onHomology m _ G.short_project) (G.split m)
    (homology_empty W m) (fun s _ => G.compare m s (hy s))

end Wedge

end TopComb.RipsOperations
