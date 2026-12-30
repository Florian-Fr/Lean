module

public import TopComb.PosetTowers.Tower

/-!
# Simplex generators and edge events

Definitions 2 and 3 of Dey and Russold, arXiv:2505.08755. The labels
of vertices at a single grade are distinct. Labels belonging to different
grades may coincide. Vertex sets are allowed to vary freely with the grade.
-/

@[expose] public section

noncomputable section

open TopComb.PosetTowers Finset
open scoped Classical

universe u v

namespace TopComb.TowerEvents

variable {P : Type u} [PartialOrder P] {α : Type v}
    {V : P → Type u} [∀ x, LinearOrder (V x)]
    (T : Tower V) (lab : ∀ x, V x ↪ α)

/-- The two finite lists in the representation of §2.1, without repetitions. -/
structure Code (P : Type u) (α : Type v) where
  /-- Pairs of a grade and a simplex. -/
  S : Finset (P × Finset α)
  /-- Covering edges and their changes of vertex labels. -/
  C : Finset (P × P × α × α)

/-- The size parameter `n` of §4. -/
def Code.size (D : Code P α) := D.S.card + D.C.card

/-- The part of the generator list in dimension `d`. -/
def Code.stratum (D : Code P α) (d : ℕ) := D.S.filter (fun g => g.2.card = d+1)

/-- The union of vertex sets in the common label space. -/
def vertices (lab : ∀ x, V x ↪ α) : Set α := ⋃ x, Set.range (lab x)

/-- Faces at one grade with their labels. -/
def faces (x : P) := Finset.image (lab x) '' (T.K x).faces

/-- A *simplex generator* is a face which is in no predecessor image. -/
def Born (x : P) (σ : Finset (V x)) : Prop :=
  σ ∈ T.K x ∧ ∀ y (h : y ⋖ x) (τ : Finset (V y)), τ ∈ T.K y →
    τ.image (T.transition h.le) ≠ σ

/-- Labels at which a covering map changes a vertex. -/
def Event (x y : P) (a b : α) : Prop :=
  ∃ (h : x ⋖ y) (v : V x), lab x v = a ∧ lab y (T.transition h.le v) = b ∧ a ≠ b

variable [Finite P] [∀ x, Finite (V x)]

omit [PartialOrder P] [∀ x, LinearOrder (V x)] in
theorem finite_vertices : (vertices lab).Finite :=
  Set.finite_iUnion (fun _ => Set.finite_range _)

theorem finite_events :
    {p : P × P × α × α | Event T lab p.1 p.2.1 p.2.2.1 p.2.2.2}.Finite := by
  have h := finite_vertices lab
  refine (Set.finite_univ.prod (Set.finite_univ.prod (h.prod h))).subset ?_
  rintro ⟨x,y,a,b⟩ he
  change Event T lab x y a b at he
  obtain ⟨g,v,rfl,rfl,_⟩ := he
  exact ⟨Set.mem_univ _,Set.mem_univ _,Set.mem_iUnion.mpr ⟨x,v,rfl⟩,
    Set.mem_iUnion.mpr ⟨y,_,rfl⟩⟩

theorem finite_births : {p : Σ x, Finset (V x) | Born T p.1 p.2}.Finite := by
  have : ∀ x, Fintype (V x) := fun x => Fintype.ofFinite _
  have : ∀ x, Finite (Finset (V x)) := fun x => inferInstance
  exact Set.toFinite _

/-- Record just the generators and the events. -/
def encode : Code P α where
  S := ((finite_births T).image
    (fun p => (p.1, p.2.image (lab p.1)))).toFinset
  C := (finite_events T lab).toFinset

theorem mem_generators {x : P} {σ : Finset α} :
    (x,σ) ∈ (encode T lab).S ↔ ∃ τ, Born T x τ ∧ τ.image (lab x) = σ := by
  rw [encode,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨⟨y,τ⟩,h,he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨τ,h,rfl⟩
  rintro ⟨τ,h,rfl⟩
  exact ⟨⟨x,τ⟩,h,rfl⟩

theorem mem_events {x y : P} {a b : α} :
    (x,y,a,b) ∈ (encode T lab).C ↔ Event T lab x y a b :=
  (finite_events T lab).mem_toFinset

/-- Read the new label at a covering edge, with the identity as default. -/
def Code.step (D : Code P α) (x y : P) (a : α) : α :=
  if h : ∃ b, (x,y,a,b) ∈ D.C then h.choose else a

theorem step_eq {x y : P} (h : x ⋖ y) (v : V x) :
    (encode T lab).step x y (lab x v) = lab y (T.transition h.le v) := by
  unfold Code.step
  split
  next he =>
    obtain ⟨_,u,hu,hb,_⟩ := (mem_events T lab).mp he.choose_spec
    obtain rfl := (lab x).injective hu
    exact hb.symm
  next he =>
    by_contra hn
    exact he ⟨_,(mem_events T lab).mpr ⟨h,v,rfl,rfl,hn⟩⟩

theorem image_step {x y : P} (h : x ⋖ y) (τ : Finset (V x)) :
    (τ.image (lab x)).image ((encode T lab).step x y) =
      (τ.image (T.transition h.le)).image (lab y) := by
  simp [image_image, Function.comp_def, step_eq T lab h]

end TopComb.TowerEvents
