module

public import TopComb.Probability.RandomGraph.TorsionPentagonSigns
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Actual pentagon row parity on integer chains

The sum of the five distinguished ridge coefficients, reduced modulo two,
annihilates every allowed facet boundary and detects the boundary of an
exterior cone over one distinguished ridge. The sign of a boundary
coefficient is irrelevant modulo two.
-/

noncomputable section

open Finset TopComb.SetChain
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type*} [LinearOrder V]

/-- A codimension-one face has boundary coefficient one modulo two precisely
when it is a subset of the simplex. This evaluates the actual integer boundary. -/
theorem int_bdFace_modTwo_indicator (s t : Finset V) (hc : s.card = t.card+1) :
    ((bdFace ℤ s t : ℤ) : ZMod 2) = if t ⊆ s then 1 else 0 := by
  rw [bdFace_apply, Int.cast_sum]
  by_cases h : t ⊆ s
  · rw [ite_eq_left h]
    have hd : (s \ t).card = 1 := by rw [card_sdiff_of_subset h,hc]; omega
    obtain ⟨w,hw⟩ := card_eq_one.mp hd
    have hwm : w ∈ s \ t := by rw [hw]; simp
    have hws := (mem_sdiff.1 hwm).1
    have hwt := (mem_sdiff.1 hwm).2
    have he : s = insert w t := by rw [← sdiff_union_of_subset h,hw,singleton_union]
    rw [sum_eq_single w]
    · have hwdel : s.erase w = t := by rw [he,erase_insert hwt]
      rw [ite_eq_left hwdel]
      simp [sgn,show (-1 : ZMod 2) = 1 by decide]
    · intro u hu huw
      have hwu : w ∈ s.erase u := mem_erase.2 ⟨huw.symm,hws⟩
      have hne : s.erase u ≠ t := fun he' => hwt (he' ▸ hwu)
      rw [ite_eq_right hne]
      simp
    · exact fun hw' => (hw' hws).elim
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro w _
    have hn : s.erase w ≠ t := fun he => h (he ▸ erase_subset _ _)
    rw [ite_eq_right hn]
    simp

/-- The linear mod-two parity functional on the five distinguished ridge rows. -/
def pentagonParity (C : Finset V) (v : Fin 5 → V) (c : Finset V →₀ ℤ) : ZMod 2 :=
  ∑ i : Fin 5, (c (pentagonRidge C v i) : ZMod 2)

variable {C : Finset V} {v : Fin 5 → V}

theorem pentagonParity_add (x y : Finset V →₀ ℤ) :
    pentagonParity C v (x+y) = pentagonParity C v x + pentagonParity C v y := by
  simp [pentagonParity,sum_add_distrib]

/-- Every designated facet is incident to exactly two distinguished ridges,
and its actual integer boundary has zero pentagon parity. -/
theorem pentagonParity_bdFace_facet (hv : Function.Injective v) (hC : ∀ i, v i ∉ C)
    (j : Fin 5) : pentagonParity C v (bdFace ℤ (pentagonFacet C v j)) = 0 := by
  unfold pentagonParity
  have he (i : Fin 5) :
      ((bdFace ℤ (pentagonFacet C v j) (pentagonRidge C v i) : ℤ) : ZMod 2) =
        if i=j ∨ i=j+1 then 1 else 0 := by
    rw [int_bdFace_modTwo_indicator _ _ (by rw [card_pentagonFacet hv hC,card_pentagonRidge hv hC])]
    simp only [pentagonRidge_subset_facet_iff hv hC]
  simp_rw [he]
  have h : ∀ j : Fin 5, (∑ i : Fin 5, if i=j ∨ i=j+1 then (1 : ZMod 2) else 0) = 0 := by
    decide
  exact h j

/-- Any other facet avoiding all distinguished ridges has zero pentagon parity. -/
theorem pentagonParity_bdFace_avoids (hv : Function.Injective v) (hC : ∀ i, v i ∉ C)
    (U : Finset V) (hU : U.card=C.card+3)
    (havoid : ∀ i, ¬ pentagonRidge C v i ⊆ U) :
    pentagonParity C v (bdFace ℤ U) = 0 := by
  unfold pentagonParity
  apply sum_eq_zero
  intro i _
  rw [int_bdFace_modTwo_indicator _ _ (by rw [hU,card_pentagonRidge hv hC]),ite_eq_right (havoid i)]

/-- An outside vertex adjoined to one designated ridge produces exactly one
distinguished ridge incidence. -/
theorem pentagonRidge_subset_exterior_iff (hv : Function.Injective v) (hC : ∀ i, v i ∉ C)
    {w : V} (hwC : w ∉ C) (hwv : ∀ i, w ≠ v i) (i j : Fin 5) :
    pentagonRidge C v i ⊆ insert w (pentagonRidge C v j) ↔ i=j := by
  have hnot (k : Fin 5) : w ∉ pentagonRidge C v k := by
    intro hm
    rcases mem_union.1 hm with hc | hm
    · exact hwC hc
    · obtain ⟨a,_,ha⟩ := mem_image.1 hm
      exact hwv a ha.symm
  constructor
  · intro h
    have hs : pentagonRidge C v i ⊆ pentagonRidge C v j := by
      intro x hx
      exact (mem_insert.1 (h hx)).resolve_left (fun h => hnot i (h ▸ hx))
    have he := eq_of_subset_of_card_le hs (by rw [card_pentagonRidge hv hC,card_pentagonRidge hv hC])
    exact pentagonRidge_injective hv hC he
  · rintro rfl
    exact subset_insert _ _

/-- The actual boundary of an exterior cone on ridge j has pentagon parity one. -/
theorem pentagonParity_bdFace_exterior (hv : Function.Injective v) (hC : ∀ i, v i ∉ C)
    {w : V} (hwC : w ∉ C) (hwv : ∀ i, w ≠ v i) (j : Fin 5) :
    pentagonParity C v (bdFace ℤ (insert w (pentagonRidge C v j))) = 1 := by
  have hnot : w ∉ pentagonRidge C v j := by
    intro h
    rcases mem_union.1 h with hc | hm
    · exact hwC hc
    · obtain ⟨a,_,ha⟩ := mem_image.1 hm
      exact hwv a ha.symm
  have he (i : Fin 5) :
      ((bdFace ℤ (insert w (pentagonRidge C v j)) (pentagonRidge C v i) : ℤ) : ZMod 2) =
        if i=j then 1 else 0 := by
    rw [int_bdFace_modTwo_indicator _ _ (by rw [card_insert_of_notMem hnot,
      card_pentagonRidge hv hC,card_pentagonRidge hv hC])]
    simp only [pentagonRidge_subset_exterior_iff hv hC hwC hwv]
  unfold pentagonParity
  simp_rw [he]
  have h : ∀ j : Fin 5, (∑ i : Fin 5, if i=j then (1 : ZMod 2) else 0) = 1 := by decide
  exact h j

end TopComb.RandomGraph
