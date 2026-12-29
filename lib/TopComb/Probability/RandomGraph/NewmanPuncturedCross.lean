module

public import TopComb.Probability.RandomGraph.NewmanSmallFlag

/-! # A punctured crosspolytope collapses in its top dimension

Any downward subfamily of the boundary missing at least one facet can
be collapsed above its codimension-one skeleton. The exposed-ridge
argument follows from the binary cube of facet choices.
-/

@[expose] public section
noncomputable section
open Finset Set
open scoped Classical

namespace TopComb.RandomGraph

variable {α : Type*} [DecidableEq α]

/-- A labeled vertex belongs to a selected facet exactly when its bit agrees. -/
theorem newman_mem_crossFacet_iff {d : ℕ} (e : Fin (d+1) × Bool ↪ α)
    (c : Fin (d+1) → Bool) (i : Fin (d+1)) (b : Bool) :
    e (i,b) ∈ crosspolytopeFacet e c ↔ b = c i := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    have hh := e.injective hj
    have hi : j = i := congrArg Prod.fst hh
    subst j
    exact (congrArg Prod.snd hh).symm
  · intro h
    exact mem_image.mpr ⟨i,mem_univ _,by rw [h]⟩

/-- The ridge omitting one axis has cardinality d. -/
theorem newman_crossRidge_card {d : ℕ} (e : Fin (d+1) × Bool ↪ α)
    (c : Fin (d+1) → Bool) (i : Fin (d+1)) :
    ((crosspolytopeFacet e c).erase (e (i,c i))).card = d := by
  rw [card_erase_of_mem ((newman_mem_crossFacet_iff e c i (c i)).mpr rfl),crosspolytopeFacet_card]
  omega

/-- If a crosspolytope facet survives but its one-axis flip is absent,
the ridge omitting that axis is free. -/
theorem newman_freePair_crossFlip {d : ℕ} {K U : Set (Finset α)}
    (hU : DownwardFaces U) (hsub : U ⊆ K)
    (e : Fin (d+1) × Bool ↪ α)
    (he : ∀ s, s ∈ K ↔ ∃ c, s ⊆ crosspolytopeFacet e c)
    (c : Fin (d+1) → Bool) (i : Fin (d+1))
    (hc : crosspolytopeFacet e c ∈ U)
    (hn : crosspolytopeFacet e (Function.update c i (!c i)) ∉ U) :
    FreePair U ((crosspolytopeFacet e c).erase (e (i,c i))) (crosspolytopeFacet e c) := by
  classical
  let ρ := (crosspolytopeFacet e c).erase (e (i,c i))
  have hr : ρ.card = d := newman_crossRidge_card e c i
  have hs : ρ ⊆ crosspolytopeFacet e c := erase_subset _ _
  have hp : ρ ⊂ crosspolytopeFacet e c := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hs,fun h => ?_⟩
    have hh := congrArg Finset.card h
    rw [hr,crosspolytopeFacet_card] at hh
    omega
  refine ⟨hU _ hc _ hs,hc,hp,by rw [hr,crosspolytopeFacet_card],?_⟩
  intro s hsU hproper
  obtain ⟨b,hb⟩ := (he _).mp (hsub hsU)
  have hs' : s = crosspolytopeFacet e b := eq_of_subset_of_card_le hb (by
    have hh := card_lt_card hproper
    rw [hr] at hh
    rw [crosspolytopeFacet_card]
    omega)
  have hcompat (j : Fin (d+1)) (hj : j ≠ i) : c j = b j := by
    apply (newman_mem_crossFacet_iff e b j (c j)).mp
    apply hb
    apply hproper.subset
    apply mem_erase.mpr
    exact ⟨fun h => hj (congrArg Prod.fst (e.injective h)),
      (newman_mem_crossFacet_iff e c j (c j)).mpr rfl⟩
  by_cases hi : b i = c i
  · have hbc : b = c := by
      funext j
      by_cases hj : j = i
      · simpa [hj] using hi
      · exact (hcompat j hj).symm
    simpa [hbc] using hs'
  · have hbi : b i = !(c i) := by
      cases hc' : c i <;> cases hb' : b i <;> simp_all
    have hbc : b = Function.update c i (!c i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simpa using hbi
      · simp [Function.update_of_ne hj,(hcompat j hj).symm]
    rw [hbc] at hs'
    exact (hn (hs' ▸ hsU)).elim

/-- A nonempty proper family of top facets admits an exposed free ridge. -/
theorem newman_exists_freePair_of_punctured {d : ℕ} {K U : Set (Finset α)}
    (hU : DownwardFaces U) (hsub : U ⊆ K)
    (e : Fin (d+1) × Bool ↪ α)
    (he : ∀ s, s ∈ K ↔ ∃ c, s ⊆ crosspolytopeFacet e c)
    (hmiss : ∃ c, crosspolytopeFacet e c ∉ U)
    (hhigh : ∃ s ∈ U, d < s.card) :
    ∃ ρ τ, FreePair U ρ τ ∧ ρ.card = d := by
  classical
  obtain ⟨s,hs,hsc⟩ := hhigh
  obtain ⟨c,hc⟩ := (he _).mp (hsub hs)
  have heq : s = crosspolytopeFacet e c := eq_of_subset_of_card_le hc (by
    rw [crosspolytopeFacet_card]; omega)
  have hstart : crosspolytopeFacet e c ∈ U := heq ▸ hs
  obtain ⟨b,hb⟩ := hmiss
  by_contra! h
  have hflip (a : Fin (d+1) → Bool) (ha : crosspolytopeFacet e a ∈ U) (i : Fin (d+1)) :
      crosspolytopeFacet e (Function.update a i (!a i)) ∈ U := by
    by_contra hm
    exact h _ _ (newman_freePair_crossFlip hU hsub e he a i ha hm)
      (newman_crossRidge_card e a i)
  let mix (S : Finset (Fin (d+1))) (j : Fin (d+1)) := if j ∈ S then b j else c j
  have hall (S : Finset (Fin (d+1))) : crosspolytopeFacet e (mix S) ∈ U := by
    induction S using Finset.induction_on with
    | empty => simpa [mix] using hstart
    | insert i S hi ih =>
      by_cases hbi : b i = c i
      · have hh : mix (insert i S) = mix S := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [mix,hi,hbi]
          · simp [mix,hj]
        rwa [hh]
      · have hbi' : b i = !c i := by
          cases hc' : c i <;> cases hb' : b i <;> simp_all
        have hh : mix (insert i S) = Function.update (mix S) i (!(mix S i)) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [mix,hi,hbi']
          · simp [mix,hj]
        rw [hh]
        exact hflip _ ih _
  exact hb (by simpa [mix] using hall univ)

variable [Fintype α]

/-- Top-dimensional collapse of any proper downward subfamily of a
crosspolytope boundary. It applies after a facet disappears from a link. -/
theorem highCollapsible_of_punctured_crosspolytope {d : ℕ} {K U : Set (Finset α)}
    (hU : DownwardFaces U) (hsub : U ⊆ K)
    (e : Fin (d+1) × Bool ↪ α)
    (he : ∀ s, s ∈ K ↔ ∃ c, s ⊆ crosspolytopeFacet e c)
    (hmiss : ∃ c, crosspolytopeFacet e c ∉ U) : HighCollapsible d U := by
  classical
  let measure (U : Set (Finset α)) := (univ.filter fun s : Finset α => s ∈ U).card
  generalize hn : measure U = n
  induction n using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases hhigh : ∃ s ∈ U, d < s.card
    · obtain ⟨ρ,τ,hp,hr⟩ := newman_exists_freePair_of_punctured hU hsub e he hmiss hhigh
      let U' := erasePair U ρ τ
      have hlt : measure U' < n := by
        rw [← hn]
        apply card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨fun s hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.1⟩,?_⟩
        intro heq
        have hh : τ ∈ univ.filter (fun s : Finset α => s ∈ U) := by simp [hp.upper_mem]
        have hm : τ ∈ U' := by
          have hh' := heq.symm ▸ hh
          simpa using hh'
        exact hm.2.2 rfl
      have hmiss' : ∃ c, crosspolytopeFacet e c ∉ U' := by
        obtain ⟨c,hc⟩ := hmiss
        exact ⟨c,fun h => hc h.1⟩
      obtain ⟨T,hT,hcard⟩ := ih _ hlt (erasePair_downwardClosed hU hp)
        ((erasePair_subset _ _ _).trans hsub) hmiss' rfl
      exact ⟨T,.cons hp hr.ge hT,hcard⟩
    · push Not at hhigh
      exact highCollapsible_of_card_le hhigh

end TopComb.RandomGraph
