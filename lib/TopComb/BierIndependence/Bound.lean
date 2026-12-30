module

public import TopComb.BierIndependence.Shore

/-!
# The independence bound for Bier spheres

A shore with three independent vertices forces every opposite label to be active.
The argument for three actual vertices uses the sizes of the two shores.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.Bier
open scoped Classical

namespace TopComb.BierIndependence

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Set (Finset V)}

omit [DecidableEq V] in
theorem face_subset_active (hK : IsLowerSet K) {s : Finset V} (hs : s ∈ K) : s ⊆ active K :=
  fun _ ha => mem_active.mpr (hK (singleton_subset_iff.mpr ha) hs)

/-- A singleton shore cannot face a shore with exactly two vertices. -/
theorem not_one_two (hK : IsLowerSet K) (h : #(active K) = 1)
    (h' : #(active (alexanderDual K)) = 2) : False := by
  obtain ⟨x,hx⟩ := card_eq_one.mp h
  obtain ⟨y,hy,hne⟩ : ∃ y ∈ active (alexanderDual K), y ≠ x := by
    simpa using exists_mem_notMem_of_card_lt_card
      (show #({x} : Finset V) < #(active (alexanderDual K)) by simp [h'])
  have hall : ∀ z : V, z ∈ active (alexanderDual K) := by
    intro z
    rw [mem_active, mem_alexanderDual]
    intro hz
    have hs := face_subset_active hK hz
    rw [hx] at hs
    have hyx := mem_alexanderDual.mp (mem_active.mp hy)
    have hm : y = z := by
      by_contra hn
      exact hne (mem_singleton.mp (hs (mem_compl.mpr (by simpa using hn))))
    subst z
    exact hyx (hK hs (mem_active.mp (hx.symm ▸ mem_singleton_self x)))
  have hm : Fintype.card V = 2 := by
    rw [show active (alexanderDual K) = univ from eq_univ_of_forall hall, card_univ] at h'
    exact h'
  have he : ({y} : Finset V)ᶜ = {x} := by
    refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr ?_) ?_).symm
    · simpa using hne.symm
    · simp [card_compl, hm]
  have hh := mem_alexanderDual.mp (mem_active.mp hy)
  rw [he] at hh
  exact hh (mem_active.mp (by simp [hx]))

/-- Three active vertices force one of the shores to be empty. -/
theorem three_vertices (hK : IsLowerSet K)
    (h : #(active K) + #(active (alexanderDual K)) = 3) :
    #(active K) = 0 ∨ #(active (alexanderDual K)) = 0 := by
  have h₁ := not_one_two hK
  have h₂ := not_one_two (isLowerSet_alexanderDual hK)
  rw [dual_dual] at h₂
  by_contra! hn
  rcases (show #(active K) = 1 ∨ #(active K) = 2 by omega) with he | he
  · exact h₁ he (by omega)
  · exact h₂ (by omega) he

theorem Free.card_of_absent {s : Finset V} (hs : Free K s) (hK : IsLowerSet K)
    {z : V} (hz : z ∉ active (alexanderDual K)) : #(s.erase z) ≤ 1 := by
  have he : ({z} : Finset V)ᶜ ∈ K := by simpa [mem_alexanderDual] using hz
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha',ha⟩ := mem_erase.mp ha
  obtain ⟨hb',hb⟩ := mem_erase.mp hb
  by_contra h
  apply hs.2 a ha b hb h
  exact hK (show ({a,b} : Finset V) ⊆ {z}ᶜ by simp [ha'.symm,hb'.symm]) he

/-- Three independent vertices on one shore force a full opposite shore. -/
theorem Free.full_dual {s : Finset V} (hs : Free K s) (hK : IsLowerSet K) (h : 3 ≤ #s) :
    active (alexanderDual K) = univ := by
  apply eq_univ_of_forall
  intro z
  by_contra hz
  have hx := hs.card_of_absent hK hz
  have := card_le_card (show s ⊆ insert z (s.erase z) by simp)
  have := card_insert_le z (s.erase z)
  omega

theorem Free.shore_bound {s : Finset V} (hs : Free K s) (hK : IsLowerSet K)
    (hn : 3 ≤ #(active K) + #(active (alexanderDual K))) :
    2 * #s ≤ #(active K) + #(active (alexanderDual K)) := by
  have hle := card_le_card hs.1
  by_cases h : 3 ≤ #s
  · rw [hs.full_dual hK h, card_univ]
    have := card_le_univ s
    omega
  by_contra hbad
  have hz : #(active (alexanderDual K)) = 0 := by
    have := three_vertices hK (by omega)
    omega
  obtain ⟨z, _, hzs⟩ := exists_mem_notMem_of_card_lt_card
    (show #s < #(active K) by omega)
  have he := hs.card_of_absent hK (z := z) (by simp [card_eq_zero.mp hz])
  rw [erase_eq_of_notMem hzs] at he
  omega

/-- Theorem 1.4 of arXiv:2608.05568, upper bound, counting actual vertices. -/
theorem upper (hK : IsLowerSet K) (h0 : ∅ ∈ K) (h1 : univ ∉ K)
    (hn : 3 ≤ #(active (bierComplex K))) :
    (graph (bierComplex K)).indepNum ≤ #(active (bierComplex K)) / 2 := by
  obtain ⟨s, hs, he⟩ := exists_largest (bierComplex K)
  rw [← he, ← s.toLeft_disjSum_toRight, card_disjSum]
  rw [active_bier h0 h1, card_disjSum] at hn ⊢
  obtain ⟨hl,hr,hm⟩ := (free_bier h0 h1 s.toLeft s.toRight).mp (by rwa [toLeft_disjSum_toRight])
  have hls := hl.shore_bound hK hn
  have hrs := hr.shore_bound (isLowerSet_alexanderDual hK)
    (by rw [dual_dual, Nat.add_comm]; exact hn)
  rw [dual_dual] at hrs
  rcases s.toLeft.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he, card_empty]; omega
  rcases s.toRight.eq_empty_or_nonempty with he | ⟨y,hy⟩
  · rw [he, card_empty]; omega
  have ha : #s.toLeft ≤ 1 := card_le_one.mpr fun a ha b hb =>
    (hm a ha y hy).trans (hm b hb y hy).symm
  have hb : #s.toRight ≤ 1 := card_le_one.mpr fun a ha b hb =>
    (hm x hx a ha).symm.trans (hm x hx b hb)
  have h₁ := card_pos.mpr (show (active K).Nonempty from ⟨_,hl.1 hx⟩)
  have h₂ := card_pos.mpr (show (active (alexanderDual K)).Nonempty from ⟨_,hr.1 hy⟩)
  have := three_vertices hK
  omega

end TopComb.BierIndependence
