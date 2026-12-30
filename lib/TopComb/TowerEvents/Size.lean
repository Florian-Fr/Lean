module

public import TopComb.TowerEvents.Vertices

/-!
# Origins of simplices and size bounds

A simplex comes from a generator of the same dimension. A higher-dimensional
preimage may always be trimmed to an injective preimage. This gives the
cardinality bounds for active simplices used in §4 of arXiv:2505.08755.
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

open PreAbstractSimplicialComplex

variable {x y : P}

/-- If a simplex has a preimage, it has a preimage of the same cardinality. -/
theorem trim (h : y ≤ x) {τ : Finset (V y)} {σ : Finset (V x)}
    (hτ : τ ∈ T.K y) (he : τ.image (T.transition h) = σ) :
    ∃ ρ ∈ T.K y, ρ.card = σ.card ∧ ρ.image (T.transition h) = σ := by
  subst σ
  obtain ⟨ρ,hr,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn (τ : Set _)
    (τ.image (T.transition h)) (f := T.transition h) (by rw [coe_image]; exact Set.surjOn_image _ _)
  have hn : (τ.image (T.transition h)).Nonempty :=
    image_nonempty.mpr (((T.K y).isRelLowerSet_faces hτ).1)
  rw [← he] at hn
  exact ⟨ρ, ((T.K y).isRelLowerSet_faces hτ).2 (coe_subset.mp hr) (image_nonempty.mp hn),
    (card_image_of_injOn hi).symm.trans (congrArg card he),he⟩

variable [Finite P]

/-- Same-dimensional origin of every simplex, as used in Proposition 29. -/
theorem origin (x : P) (σ : Finset (V x)) (hσ : σ ∈ T.K x) :
    ∃ y, ∃ h : y ≤ x, ∃ τ, Born T y τ ∧ τ.card = σ.card ∧ τ.image (T.transition h) = σ := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hb : Born T x σ
    · exact ⟨x,le_rfl,σ,hb,rfl,by rw [T.refl]; simp⟩
    obtain ⟨z,h,ρ,hr,he⟩ := earlier T hσ hb
    obtain ⟨π,hp,hc,he'⟩ := trim T h.le hr he
    obtain ⟨y,g,τ,hτ,hτc,hτe⟩ := ih z h.lt π hp
    refine ⟨y,g.trans h.le,τ,hτ,hτc.trans hc,?_⟩
    rw [T.trans g h.le,SimplicialMap.coe_comp,image_comp,hτe,he']

/-- Send a generator's labels to a requested grade using the event list. -/
def Code.arrive (D : Code P α) (x : P) (g : P × Finset α) :=
  g.2.image (D.transport g.1 x)

variable [∀ x, Finite (V x)]

theorem arrive_eq (h : y ≤ x) (τ : Finset (V y)) :
    (encode T lab).arrive x (y,τ.image (lab y)) =
      (τ.image (T.transition h)).image (lab x) := by
  simp [Code.arrive,image_image,Function.comp_def,transport_eq T lab h]

theorem has_origin (x : P) {σ : Finset (V x)} (hs : σ ∈ T.K x) :
    ∃ g ∈ (encode T lab).S, g.2.card = σ.card ∧
      (encode T lab).arrive x g = σ.image (lab x) := by
  obtain ⟨y,h,τ,hb,hc,he⟩ := origin T x σ hs
  exact ⟨(y,τ.image (lab y)),(mem_generators T lab).mpr ⟨_,hb,rfl⟩,
    (card_image_of_injective _ (lab y).injective).trans hc,
    (arrive_eq T lab h τ).trans (by rw [he])⟩

/-- The number of simplices at any grade is bounded by the number of generators. -/
theorem grade_bound (x : P) : (T.K x).faces.ncard ≤ (encode T lab).S.card := by
  let D := encode T lab
  have hs : faces T lab x ⊆ D.arrive x '' (D.S : Set (P × Finset α)) := by
    rintro _ ⟨σ,hσ,rfl⟩
    obtain ⟨g,hg,_,he⟩ := has_origin T lab x hσ
    exact ⟨g,hg,he⟩
  rw [← Set.ncard_image_of_injective _ (image_injective (lab x).injective)]
  exact (Set.ncard_le_ncard hs (D.S.finite_toSet.image _)).trans
    ((Set.ncard_image_le D.S.finite_toSet).trans_eq (Set.ncard_coe_finset _))

/-- The dimension-wise version of the active list bound. -/
theorem degree_bound (x : P) (d : ℕ) :
    {σ : Finset (V x) | σ ∈ T.K x ∧ σ.card = d+1}.ncard ≤
      ((encode T lab).stratum d).card := by
  let D := encode T lab
  have hs : Finset.image (lab x) '' {σ : Finset (V x) | σ ∈ T.K x ∧ σ.card = d+1} ⊆
      D.arrive x '' (D.stratum d : Set (P × Finset α)) := by
    rintro _ ⟨σ,⟨hσ,hc⟩,rfl⟩
    obtain ⟨g,hg,he,hq⟩ := has_origin T lab x hσ
    exact ⟨g,mem_filter.mpr ⟨hg,he.trans hc⟩,hq⟩
  rw [← Set.ncard_image_of_injective _ (image_injective (lab x).injective)]
  exact (Set.ncard_le_ncard hs ((D.stratum d).finite_toSet.image _)).trans
    ((Set.ncard_image_le (D.stratum d).finite_toSet).trans_eq (Set.ncard_coe_finset _))

omit [PartialOrder P] [Finite P] in
theorem Code.recorded_bound (D : Code P α) :
    D.recorded.ncard ≤ (D.stratum 0).card + D.C.card := by
  let U := {a | ∃ x, (x,{a}) ∈ D.S}
  have hu : U.ncard ≤ (D.stratum 0).card := by
    let f (p : P × Finset α) := p.2
    have hs : (fun a : α => ({a} : Finset α)) '' U ⊆
        f '' (D.stratum 0 : Set (P × Finset α)) := by
      rintro _ ⟨a,⟨x,hx⟩,rfl⟩
      exact ⟨(x,{a}),mem_filter.mpr ⟨hx,card_singleton _⟩,rfl⟩
    rw [← Set.ncard_image_of_injective U singleton_injective]
    exact (Set.ncard_le_ncard hs ((D.stratum 0).finite_toSet.image _)).trans
      ((Set.ncard_image_le (D.stratum 0).finite_toSet).trans_eq (Set.ncard_coe_finset _))
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hu
    ((Set.ncard_image_le D.C.finite_toSet).trans_eq (Set.ncard_coe_finset _)))

theorem vertices_bound : (vertices lab).ncard ≤ (encode T lab).size := by
  rw [vertices_eq T lab]
  exact (Code.recorded_bound _).trans (Nat.add_le_add (card_filter_le _ _) le_rfl)

end TopComb.TowerEvents
