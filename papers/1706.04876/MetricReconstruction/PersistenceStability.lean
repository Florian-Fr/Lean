module

public import MetricReconstruction.PersistenceBarcode
import Mathlib.Basic.ENNReal.Operations

@[expose] public section

/-!
# Combining induced persistence matchings

A partial matching controls both endpoints of every paired interval and the
length of every unpaired interval. Pairing through the labels of an image
barcode combines the induced matchings for an epimorphism and a monomorphism.
-/

noncomputable section

open CategoryTheory
open scoped NNReal ENNReal

namespace MetricReconstruction

/-- The result of translating both endpoints of a bar to the right. -/
def PersistenceBar.delay (b : PersistenceBar) (δ : ℝ≥0) : PersistenceBar where
  birth := b.birth + δ
  death := b.death + δ
  birth_lt_death := by
    rw [ENNReal.coe_add]
    exact ENNReal.add_lt_add_right ENNReal.coe_ne_top b.birth_lt_death

/-- A partial matching with bottleneck cost at most `δ`. The comparisons
allow infinite deaths, so an essential bar can only pair with another essential bar. -/
structure PersistencePartialMatching {A B : Type*} (barsA : A → PersistenceBar)
    (barsB : B → PersistenceBar) (δ : ℝ≥0) where
  pairs : A → B → Prop
  leftUnique : ∀ {i i' j}, pairs i j → pairs i' j → i = i'
  rightUnique : ∀ {i j j'}, pairs i j → pairs i j' → j = j'
  birthBounds : ∀ {i j}, pairs i j →
    (barsA i).birth ≤ (barsB j).birth + δ ∧ (barsB j).birth ≤ (barsA i).birth + δ
  deathBounds : ∀ {i j}, pairs i j →
    (barsA i).death ≤ (barsB j).death + δ ∧ (barsB j).death ≤ (barsA i).death + δ
  leftDiagonal : ∀ i, (¬∃ j, pairs i j) → (barsA i).death ≤ ((barsA i).birth + (δ + δ) : ℝ≥0)
  rightDiagonal : ∀ j, (¬∃ i, pairs i j) → (barsB j).death ≤ ((barsB j).birth + (δ + δ) : ℝ≥0)

/-- Both induced matchings label the same image intervals. The source barcode
is delayed by `δ`, while the target barcode already includes the shift back
by `δ`. Endpoint errors of at most `2δ` in the induced matchings therefore
give a partial matching of cost at most `δ` in the original coordinates. -/
def persistencePartialMatching_of_induced {A B J : Type*}
    (barsA : A → PersistenceBar) (barsB : B → PersistenceBar) (imageBars : J → PersistenceBar)
    (δ : ℝ≥0) (e : J ↪ A) (m : J ↪ B)
    (he : ∀ j, (imageBars j).birth = ((barsA (e j)).delay δ).birth ∧
      (imageBars j).death ≤ ((barsA (e j)).delay δ).death ∧
      ((barsA (e j)).delay δ).death ≤ (imageBars j).death + ((δ + δ : ℝ≥0) : ℝ≥0∞))
    (hm : ∀ j, (barsB (m j)).death = (imageBars j).death ∧
      (barsB (m j)).birth ≤ (imageBars j).birth ∧
      (imageBars j).birth ≤ (barsB (m j)).birth + (δ + δ))
    (he' : ∀ a, a ∉ Set.range e →
      ((barsA a).delay δ).death ≤ (((barsA a).delay δ).birth + (δ + δ) : ℝ≥0))
    (hm' : ∀ b, b ∉ Set.range m → (barsB b).death ≤ ((barsB b).birth + (δ + δ) : ℝ≥0)) :
    PersistencePartialMatching barsA barsB δ where
  pairs a b := ∃ j : J, e j = a ∧ m j = b
  leftUnique := by
    rintro a a' b ⟨j, rfl, hj⟩ ⟨j', rfl, hj'⟩
    rw [m.injective (hj.trans hj'.symm)]
  rightUnique := by
    rintro a b b' ⟨j, hj, rfl⟩ ⟨j', hj', rfl⟩
    rw [e.injective (hj.trans hj'.symm)]
  birthBounds := by
    rintro a b ⟨j, rfl, rfl⟩
    obtain ⟨hb, _, _⟩ := he j
    obtain ⟨_, hlo, hhi⟩ := hm j
    rw [hb] at hlo hhi
    refine ⟨?_, hlo⟩
    apply le_of_add_le_add_right (a := δ)
    simpa [PersistenceBar.delay, add_assoc] using hhi
  deathBounds := by
    rintro a b ⟨j, rfl, rfl⟩
    obtain ⟨_, hlo, hhi⟩ := he j
    rw [← (hm j).1] at hlo hhi
    refine ⟨?_, hlo⟩
    apply ENNReal.le_of_add_le_add_right ENNReal.coe_ne_top
    simpa [PersistenceBar.delay, ENNReal.coe_add, add_assoc] using hhi
  leftDiagonal := by
    intro a ha
    have hn : a ∉ Set.range e := fun ⟨j, hj⟩ => ha ⟨m j, j, hj, rfl⟩
    apply ENNReal.le_of_add_le_add_right ENNReal.coe_ne_top
    simpa [PersistenceBar.delay, ENNReal.coe_add, add_left_comm, add_assoc, add_comm] using he' a hn
  rightDiagonal := by
    intro b hb
    exact hm' b fun ⟨j, hj⟩ => hb ⟨e j, j, rfl, hj⟩

/-- The bottleneck distance between two bar families, including the possible
infinite value when the essential bars cannot be matched. -/
def persistenceBottleneckDistance {A B : Type*} (barsA : A → PersistenceBar)
    (barsB : B → PersistenceBar) : ℝ≥0∞ :=
  ⨅ (δ : ℝ≥0) (_ : Nonempty (PersistencePartialMatching barsA barsB δ)), (δ : ℝ≥0∞)

theorem persistenceBottleneckDistance_le_of_matching {A B : Type*} {barsA : A → PersistenceBar}
    {barsB : B → PersistenceBar} {δ : ℝ≥0} (m : PersistencePartialMatching barsA barsB δ) :
    persistenceBottleneckDistance barsA barsB ≤ (δ : ℝ≥0∞) :=
  (iInf_le _ δ).trans (iInf_le _ ⟨m⟩)

section Image

variable {P : Type*} [Preorder P] {k : Type*} [Field k] {V W : P ⥤ ModuleCat k}

private theorem persistence_nat_apply (f : V ⟶ W) {i j : P} (h : i ⟶ j) (x : V.obj i) :
    (f.app j).hom ((V.map h).hom x) = (W.map h).hom ((f.app i).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.naturality h)) x

/-- The image of a persistence morphism, formed by taking the image at each scale. -/
def persistenceImage (f : V ⟶ W) : P ⥤ ModuleCat k where
  obj i := ModuleCat.of k (LinearMap.range (f.app i).hom)
  map {i j} h := ModuleCat.ofHom (((W.map h).hom ∘ₗ (LinearMap.range (f.app i).hom).subtype).codRestrict
    (LinearMap.range (f.app j).hom) fun z => by
      obtain ⟨x, hx⟩ := z.property
      exact ⟨(V.map h).hom x, (persistence_nat_apply f h x).trans (congrArg (W.map h).hom hx)⟩)
  map_id i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (W.map (𝟙 i)).hom x.val = x.val
    rw [W.map_id, ModuleCat.hom_id, LinearMap.id_apply]
  map_comp h h' := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (W.map (h ≫ h')).hom x.val = (W.map h').hom ((W.map h).hom x.val)
    rw [W.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- Pointwise quotient onto the image of a persistence morphism. -/
def persistenceToImage (f : V ⟶ W) : V ⟶ persistenceImage f where
  app i := ModuleCat.ofHom (f.app i).hom.rangeRestrict
  naturality i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact persistence_nat_apply f h x

/-- Pointwise inclusion of the image of a persistence morphism. -/
def persistenceFromImage (f : V ⟶ W) : persistenceImage f ⟶ W where
  app i := ModuleCat.ofHom (LinearMap.range (f.app i).hom).subtype
  naturality _ _ _ := rfl

@[simp] theorem persistenceToImage_comp_fromImage (f : V ⟶ W) :
    persistenceToImage f ≫ persistenceFromImage f = f := rfl

theorem persistenceToImage_surjective (f : V ⟶ W) (i : P) :
    Function.Surjective ((persistenceToImage f).app i).hom := by
  intro z
  obtain ⟨x, hx⟩ := z.property
  exact ⟨x, Subtype.ext hx⟩

theorem persistenceFromImage_injective (f : V ⟶ W) (i : P) :
    Function.Injective ((persistenceFromImage f).app i).hom :=
  Subtype.val_injective

instance persistenceImage_obj_finite (f : V ⟶ W) (i : P) [Module.Finite k (W.obj i)] :
    Module.Finite k ((persistenceImage f).obj i) := by
  change Module.Finite k (LinearMap.range (f.app i).hom)
  infer_instance

end Image

section Interleaving

open PaperLib.CategoryTheory

variable {k : Type*} [Field k] {V W : ℝ≥0 ⥤ ModuleCat k} {δ : ℝ≥0}

/-- The kernel of the quotient onto an interleaving image dies after a shift of `2δ`. -/
theorem persistenceToImage_interleaving_kernel
    (I : Interleaving V W (show 0 ≤ δ from zero_le)) (t : ℝ≥0) (x : V.obj t)
    (hx : ((persistenceToImage I.φNatTrans).app t).hom x = 0) :
    (V.map (homOfLE (le_add_of_nonneg_right (show 0 ≤ δ + δ by positivity) : t ≤ t + (δ + δ)))).hom x =
      0 := by
  have h₀ : (I.φ t).hom x = 0 := congrArg Subtype.val hx
  have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (I.φ_ψ t)) x
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, h₀, map_zero] at h₁
  have h₂ (u : ℝ≥0) (htu : t ≤ u) (he : t + δ + δ = u) :
      (V.map (homOfLE htu)).hom x = 0 := by
    subst u
    exact h₁.symm
  exact h₂ _ _ (add_assoc t δ δ)

/-- Every target vector of a forward interleaving map enters its image after
two further shifts by the interleaving parameter. -/
theorem persistenceFromImage_interleaving_lift
    (I : Interleaving V W (show 0 ≤ δ from zero_le)) (t : ℝ≥0)
    (y : (PaperLib.CategoryTheory.Preorder.shiftFunctor δ ⋙ W).obj t) :
    ∃ z : (persistenceImage I.φNatTrans).obj (t + (δ + δ)),
      ((persistenceFromImage I.φNatTrans).app (t + (δ + δ))).hom z =
        ((PaperLib.CategoryTheory.Preorder.shiftFunctor δ ⋙ W).map
          (homOfLE (le_add_of_nonneg_right (show 0 ≤ δ + δ by positivity) : t ≤ t + (δ + δ)))).hom y := by
  let F := PaperLib.CategoryTheory.Preorder.shiftFunctor δ ⋙ W
  let h : t ≤ t + δ + δ := (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
  have h₁ : ∃ z : (persistenceImage I.φNatTrans).obj (t + δ + δ),
      ((persistenceFromImage I.φNatTrans).app (t + δ + δ)).hom z = (F.map (homOfLE h)).hom y := by
    have he := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (I.ψ_φ (t + δ))) y
    exact ⟨⟨_, (I.ψ (t + δ)).hom y, rfl⟩, he⟩
  have h₂ (u : ℝ≥0) (htu : t ≤ u) (he : t + δ + δ = u) :
      ∃ z : (persistenceImage I.φNatTrans).obj u,
        ((persistenceFromImage I.φNatTrans).app u).hom z = (F.map (homOfLE htu)).hom y := by
    subst u
    exact h₁
  exact h₂ _ _ (add_assoc t δ δ)

end Interleaving

end MetricReconstruction
