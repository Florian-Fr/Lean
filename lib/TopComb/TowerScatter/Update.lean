module

public import TopComb.TowerScatter.Duplicates

/-!
# Compact edge updates on all simplex dimensions

The live images in Collapse give the induced chain columns in every
degree. Taking a union of the live images with the local generator list
recovers one active copy of every simplex. A dimension-lowering image
already occurs as the live image of a subface.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerScatter

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

open Finset TopComb.TowerEvents TauCeti AbstractSimplicialComplex

universe v

namespace Events

variable {α : Type v} {V : P → Type u} [∀ s, LinearOrder (V s)] [∀ s, Finite (V s)]
    [Finite P] (T : Tower V) (lab : ∀ s, V s ↪ α)
    (D : Code P α) {x y : P}

/-- The output obtained from one face using the dictionary at an edge. -/
def update (x y : P) (σ : Finset α) := replace (lookup x y D) σ.toList

theorem update_image (h : x ⋖ y) (σ : Finset (V x)) :
    (update (encode T lab) x y (σ.image (lab x))).labels.toFinset =
      (σ.image (T.transition h.le)).image (lab y) := by
  rw [update,replace_set,lookup_face T lab h,arrive_eq T lab h.le]

theorem update_live (h : x ⋖ y) (σ : Finset (V x)) :
    (update (encode T lab) x y (σ.image (lab x))).live = true ↔
      (σ.image (T.transition h.le)).card = σ.card := by
  rw [update,← Bool.not_eq_false,replace_collapsed,lookup_face T lab h,arrive_eq T lab h.le,
    card_image_of_injective _ (lab x).injective,card_image_of_injective _ (lab y).injective]
  exact ⟨fun hl => le_antisymm card_image_le (not_lt.mp hl),fun he => not_lt.mpr he.ge⟩

variable (k) [CharP k 2] {n : ℕ}

/-- The discarded columns are exactly the zero columns. -/
theorem update_zero (h : x ⋖ y) (i : RealizationCell (T.K x) n) :
    (update (encode T lab) x y (i.val.val.image (lab x))).live = false ↔
      structureMap (T.chains k n) h.le (Finsupp.single i 1) = 0 := by
  rw [update,replace_collapsed,lookup_face T lab h,read_zero T lab k h.le,
    card_image_of_injective _ (lab x).injective,i.property]

/-- The image record determines the surviving row. -/
theorem update_column (h : x ⋖ y) (i : RealizationCell (T.K x) n)
    (j : RealizationCell (T.K y) n) :
    (update (encode T lab) x y (i.val.val.image (lab x))).labels.toFinset =
      j.val.val.image (lab y) ↔
      structureMap (T.chains k n) h.le (Finsupp.single i 1) = Finsupp.single j 1 := by
  rw [update,replace_set,lookup_face T lab h,read_column T lab k h.le]

/-- Hasse predecessors of one grade. -/
def parents (y : P) := (Set.toFinite {x | x ⋖ y}).toFinset

/-- One active record per distinct label set. -/
abbrev Active (P : Type u) (α : Type v) := P → Finset (Finset α)

/-- Combine new generators and all surviving incoming records. -/
def gather (M : Active P α) (y : P) :=
  D.atGrade y ∪ (parents y).biUnion fun x =>
    ((M x).filter fun σ => (update D x y σ).live).image
      (fun σ => (update D x y σ).labels.toFinset)

theorem gather_eq (M : Active P α) (y : P)
    (hM : ∀ x, x ⋖ y → (M x : Set (Finset α)) = faces T lab x) :
    (gather (encode T lab) M y : Set (Finset α)) = faces T lab y := by
  ext σ
  simp only [mem_coe,gather,mem_union,Code.mem_atGrade,mem_generators,
    mem_biUnion,parents,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,mem_image,mem_filter]
  constructor
  · rintro (⟨τ,hτ,rfl⟩ | ⟨x,h,τ,⟨hτ,_⟩,rfl⟩)
    · exact ⟨_,hτ.1,rfl⟩
    change τ ∈ (M x : Set (Finset α)) at hτ
    rw [hM _ h] at hτ
    obtain ⟨ρ,hρ,rfl⟩ := hτ
    exact ⟨_,(T.transition h.le).map_face hρ,(update_image T lab h ρ).symm⟩
  rintro ⟨τ,hτ,rfl⟩
  by_cases hb : Born T y τ
  · exact .inl ⟨_,hb,rfl⟩
  obtain ⟨x,h,ρ,hρ,he⟩ := earlier T hτ hb
  obtain ⟨η,hη,hc,hi⟩ := trim T h.le hρ he
  refine .inr ⟨x,h,η.image (lab x),⟨?_,?_⟩,?_⟩
  · rw [← mem_coe,hM _ h]
    exact ⟨_,hη,rfl⟩
  · rw [update_live T lab h,hi,hc]
  rw [update_image T lab h,hi]

end Events

end TopComb.TowerScatter
