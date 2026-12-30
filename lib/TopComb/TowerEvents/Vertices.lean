module

public import TopComb.TowerEvents.Decode

/-!
# The vertex set and the compact description

Equation (2) and Proposition 4 of arXiv:2505.08755. The reconstruction
works up to grade-wise bijections preserving all common labels.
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

/-- The union of singleton generator labels and edge-event targets. -/
def Code.recorded (D : Code P α) : Set α :=
  {a | ∃ x, (x,{a}) ∈ D.S} ∪ (fun p => p.2.2.2) '' (D.C : Set (P × P × α × α))

theorem singleton_iff {x : P} {a : α} :
    {a} ∈ faces T lab x ↔ a ∈ Set.range (lab x) := by
  constructor
  · rintro ⟨σ,_,hs⟩
    have hm : a ∈ σ.image (lab x) := by rw [hs]; simp
    obtain ⟨v,_,he⟩ := mem_image.mp hm
    exact ⟨v,he⟩
  · rintro ⟨v,rfl⟩
    exact ⟨{v},(T.K x).singleton_mem _,image_singleton _ _⟩

variable [Finite P] [∀ x, Finite (V x)]

/-- Equation (2). An inherited vertex has a predecessor of the same
name unless it occurs as the target of a recorded event. -/
theorem vertices_eq : vertices lab = (encode T lab).recorded := by
  ext a
  constructor
  · intro h
    obtain ⟨x,v,rfl⟩ := Set.mem_iUnion.mp h
    clear h
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_cases h : Born T x {v}
      · exact .inl ⟨x,(mem_generators T lab).mpr ⟨_,h,image_singleton _ _⟩⟩
      obtain ⟨y,g,τ,_,ht⟩ := earlier T ((T.K x).singleton_mem v) h
      have hv : v ∈ τ.image (T.transition g.le) := by rw [ht]; simp
      obtain ⟨w,_,rfl⟩ := mem_image.mp hv
      by_cases he : lab y w = lab x (T.transition g.le w)
      · rw [← he]
        exact ih y g.lt w
      exact .inr ⟨(y,x,lab y w,_),(mem_events T lab).mpr ⟨g,w,rfl,rfl,he⟩,rfl⟩
  · rintro (⟨x,h⟩ | ⟨⟨x,y,b,c⟩,h,rfl⟩)
    · obtain ⟨τ,hτ,he⟩ := (mem_generators T lab).mp h
      exact Set.mem_iUnion.mpr ⟨x,(singleton_iff T lab).mp ⟨τ,hτ.1,he⟩⟩
    · obtain ⟨g,v,_,he,_⟩ := (mem_events T lab).mp h
      exact Set.mem_iUnion.mpr ⟨y,_,he⟩

variable {W : P → Type u} [∀ x, LinearOrder (W x)] [∀ x, Finite (W x)]
    (U : Tower W) (names : ∀ x, W x ↪ α)

/-- **Proposition 4.** Equal generator lists and event lists give a
label-preserving isomorphism of simplicial towers. -/
theorem determined (h : encode T lab = encode U names) :
    ∃ e : ∀ x, V x ≃ W x,
      (∀ x v, names x (e x v) = lab x v) ∧
      (∀ x σ, σ ∈ T.K x ↔ σ.image (e x) ∈ U.K x) ∧
      ∀ x y (g : x ≤ y) v, e y (T.transition g v) = U.transition g (e x v) := by
  have hf (x : P) : faces T lab x = faces U names x := by
    rw [← reconstruct,← reconstruct,h]
  have hr (x : P) (a : α) : a ∈ Set.range (lab x) ↔ a ∈ Set.range (names x) := by
    rw [← singleton_iff T,← singleton_iff U,hf]
  have hp (x : P) (v : V x) : ∃ w, names x w = lab x v :=
    (hr x _).mp (Set.mem_range_self v)
  choose f he using hp
  have hb (x : P) : Function.Bijective (f x) := by
    constructor
    · intro v w hv
      apply (lab x).injective
      rw [← he,← he,hv]
    · intro w
      obtain ⟨v,hv⟩ := (hr x _).mpr (Set.mem_range_self w)
      exact ⟨v,(names x).injective ((he x v).trans hv)⟩
  refine ⟨fun x => Equiv.ofBijective (f x) (hb x),he,?_,?_⟩
  · intro x σ
    have hi : (σ.image (f x)).image (names x) = σ.image (lab x) := by
      simp [image_image,Function.comp_def,he]
    constructor
    · intro hs
      have hm : σ.image (lab x) ∈ faces U names x := hf x ▸ ⟨_,hs,rfl⟩
      obtain ⟨τ,hτ,hσ⟩ := hm
      have ht := image_injective (names x).injective (hσ.trans hi.symm)
      exact ht ▸ hτ
    · intro hs
      have hm : σ.image (lab x) ∈ faces T lab x := by
        rw [hf]; exact ⟨_,hs,hi⟩
      obtain ⟨τ,hτ,hσ⟩ := hm
      exact image_injective (lab x).injective hσ ▸ hτ
  · intro x y g v
    apply (names y).injective
    change names y (f y _) = names y (U.transition g (f x v))
    rw [he,← transport_eq,← transport_eq,h,he]

end TopComb.TowerEvents
