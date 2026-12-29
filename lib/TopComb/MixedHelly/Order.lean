module

public import TopComb.MixedHelly.Trace

/-! # Selecting disjoint pairs on a line

Averkov and Weismantel, arXiv:1002.0948.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity


variable {X : Type*} [DecidableEq X] {P : Finset X}

private theorem extremes (s : X → ℝ) (hp : 2 ≤ #P) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ∀ z ∈ P, s a ≤ s z ∧ s z ≤ s b := by
  obtain ⟨a,ha,hmin⟩ := P.exists_min_image s (card_pos.mp (by omega))
  obtain ⟨b,hb,hmax⟩ := (P.erase a).exists_max_image s
    (card_pos.mp (by rw [card_erase_of_mem ha]; omega))
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  refine ⟨a,ha,b,hb,hne.symm,fun z hz => ⟨hmin z hz,?_⟩⟩
  by_cases he : z = a
  · subst z
    exact hmin b hb
  exact hmax z (mem_erase.mpr ⟨he,hz⟩)

/-- Intervals bracketing two given points. Endpoints may coincide within a pair. -/
theorem bracket (s : X → ℝ) {u v : ℝ} (hn : #P ≠ 3)
    (hu : ∃ z ∈ P, s z ≤ u) (hv : ∃ z ∈ P, v ≤ s z)
    (hl : ∀ a ∈ P, ∃ z ∈ P, z ≠ a ∧ s z ≤ v)
    (hr : ∀ a ∈ P, ∃ z ∈ P, z ≠ a ∧ u ≤ s z) :
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P,
      (s a ≤ u ∧ u ≤ s b) ∧ (s c ≤ v ∧ v ≤ s d) ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  obtain ⟨x,hx,hx'⟩ := hu
  obtain ⟨y,hy,hy'⟩ := hv
  have hp : 2 ≤ #P := by
    obtain ⟨z,hz,he,_⟩ := hl x hx
    have := card_le_card (show ({z,x} : Finset X) ⊆ P from
      insert_subset hz (singleton_subset_iff.mpr hx))
    rwa [card_pair he] at this
  obtain ⟨a,ha,d,hd,had,had'⟩ := extremes s hp
  have hau := (had' x hx).1.trans hx'
  have hvd := hy'.trans (had' y hy).2
  obtain ⟨i,hi,hia,hiv⟩ := hl a ha
  obtain ⟨j,hj,hjd,huj⟩ := hr d hd
  let Q := (P.erase a).erase d
  have hq : #Q = #P - 1 - 1 := by
    rw [show Q = _ from rfl,card_erase_of_mem (mem_erase.mpr ⟨had.symm,hd⟩),
      card_erase_of_mem ha]
  by_cases he : #P = 2
  · have h (z) (hz : z ∈ P) (hza : z ≠ a) (hzd : z ≠ d) : False := by
      have := card_pos.mpr (show Q.Nonempty from
        ⟨z,mem_erase.mpr ⟨hzd,mem_erase.mpr ⟨hza,hz⟩⟩⟩)
      omega
    have hi' : i = d := by_contra (h i hi hia)
    have hj' : j = a := by_contra fun hja => h j hj hja hjd
    subst i j
    exact ⟨a,ha,a,ha,d,hd,d,hd,⟨hau,huj⟩,⟨hiv,hvd⟩,had,had,had,had⟩
  obtain ⟨c,hc,b,hb,hcb,hcb'⟩ := extremes (P := Q) s (by omega)
  have hmem (z) (hz : z ∈ Q) : z ∈ P ∧ z ≠ a ∧ z ≠ d := by
    simp only [Q,mem_erase] at hz
    exact ⟨hz.2.2,hz.2.1,hz.1⟩
  obtain ⟨hc',hca,hcd⟩ := hmem c hc
  obtain ⟨hb',hba,hbd⟩ := hmem b hb
  refine ⟨a,ha,b,hb',c,hc',d,hd,⟨hau,?_⟩,⟨?_,hvd⟩,hca.symm,had,hcb.symm,hbd⟩
  · by_cases h : j = a
    · subst j
      exact huj.trans (had' b hb').1
    exact huj.trans (hcb' j (mem_erase.mpr ⟨hjd,mem_erase.mpr ⟨h,hj⟩⟩)).2
  · by_cases h : i = d
    · subst i
      exact (had' c hc').2.trans hiv
    exact (hcb' i (mem_erase.mpr ⟨h,mem_erase.mpr ⟨hia,hi⟩⟩)).1.trans hiv

end TopComb.MixedHelly
