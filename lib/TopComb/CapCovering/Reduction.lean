module

public import TopComb.CapCovering.Block

/-! # The reduction for non-separable families, arXiv:2006.02192 -/

@[expose] public section
noncomputable section
namespace TopComb.CapCovering

open Finset Real
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type}
  {F G : ι → Cap E} {s u : Finset ι}

/-- Every signed cap is contained in its assigned cap of a smaller family,
and the retained indices have their original orientation. -/
structure Reduction (s : Finset ι) (F : ι → Cap E) (u : Finset ι) (G : ι → Cap E)
    (p : ι → ι) (d : ι → Bool) : Prop where
  sub : u ⊆ s
  maps : ∀ i ∈ s, p i ∈ u
  fixed : ∀ i ∈ u, p i = i ∧ d i = false
  inside : ∀ i ∈ s, ∀ y ∈ (F i).points, flip (d i) y ∈ (G (p i)).points

variable {p : ι → ι} {d : ι → Bool}

theorem Reduction.nonseparable (h : Reduction s F u G p d) (hn : Nonseparable s F) :
    Nonseparable u G := by
  intro v b hb i hi j hj
  have hh := hn v (fun k => b (p k) ^^ d k) (fun k hk y hy => by
    rw [← flip_flip]
    exact hb _ (h.maps k hk) _ (h.inside k hk y hy)) i (h.sub hi) j (h.sub hj)
  simpa [(h.fixed i hi).1,(h.fixed i hi).2,(h.fixed j hj).1,(h.fixed j hj).2] using hh

theorem Reduction.cover (h : Reduction s F u G p d) (hn : Nonseparable s F)
    (hne : u.Nonempty) {v : E} (hv : ‖v‖ = 1) {a : ℝ} (ha : a < π/2)
    (hc : ∀ i ∈ u, (G i).points ⊆ ball v a) :
    ∀ i ∈ s, (F i).points ⊆ ball v a := by
  obtain ⟨j,hj⟩ := hne
  have hx (i) (hi : i ∈ s) (y) (hy : y ∈ (F i).points) :=
    hc _ (h.maps i hi) (h.inside i hi y hy)
  have hv' : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have he := hn v d (fun i hi y hy =>
    acute hv' (hx i hi y hy).1 ((hx i hi y hy).2.trans_lt ha))
  intro i hi y hy
  simpa [(he i hi j (h.sub hj)).trans (h.fixed j hj).2] using hx i hi y hy

private theorem reduce (hp : ∀ i ∈ s, 0 < (F i).radius)
    (hb : ∑ i ∈ s, (F i).radius < π/2) (b : ι → Bool)
    (h : sin (∑ i ∈ s, (F i).radius) < ‖vector s F b‖) :
    ∃ (u : Finset ι) (G : ι → Cap E) (p : ι → ι) (d : ι → Bool),
      Reduction s F u G p d ∧
      #u < #s ∧ u.Nonempty ∧ (∀ i ∈ u, 0 < (G i).radius) ∧
      ∑ i ∈ u, (G i).radius = ∑ i ∈ s, (F i).radius := by
  classical
  obtain ⟨t,ht,htc,j,hj,C,d,hC,hd,hy⟩ := block hp hb b h
  let u := insert j (s \ t)
  let G := Function.update F j C
  have hg : G j = C := Function.update_self ..
  have hout (i) (hi : i ∉ t) : G i = F i :=
    Function.update_of_ne (show i ≠ j from fun he => hi (he ▸ hj)) _ _
  have hj' : j ∉ s \ t := by simp [hj]
  refine ⟨u, G, fun i => if i ∈ t then j else i, fun i => if i ∈ t then d i else false,
    ⟨?_,?_,?_,?_⟩, ?_, ⟨j,mem_insert_self ..⟩, ?_, ?_⟩
  · exact insert_subset (ht hj) sdiff_subset
  · intro i hi
    by_cases hx : i ∈ t <;> simp [hx,u,hi]
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simp [hj,hd]
    · simp [(mem_sdiff.mp hi).2]
  · intro i hi y hiy
    by_cases hx : i ∈ t
    · simpa [hx,hg] using hy i hx y hiy
    · simpa [hx,hout i hx] using hiy
  · unfold u
    rw [card_insert_of_notMem hj']
    have := card_sdiff_add_card_eq_card ht
    omega
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · rw [hg,hC]
      exact sum_pos (fun k hk => hp k (ht hk)) ⟨_,hj⟩
    · obtain ⟨his,hit⟩ := mem_sdiff.mp hi
      rw [hout i hit]
      exact hp i his
  · unfold u
    rw [sum_insert hj',hg,hC,← sum_sdiff ht]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [hout i (mem_sdiff.mp hi).2]

/-- The cap covering theorem for a nonempty family with positive radii. -/
theorem positive [Fintype ι] {s : Finset ι} {F : ι → Cap E}
    (hne : s.Nonempty) (hp : ∀ i ∈ s, 0 < (F i).radius)
    (hn : Nonseparable s F) (hb : ∑ i ∈ s, (F i).radius < π/2) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ i ∈ s, (F i).points ⊆ ball v (∑ i ∈ s, (F i).radius) := by
  by_cases h : ∀ b, ‖vector s F b‖ ≤ sin (∑ i ∈ s, (F i).radius)
  · exact small hne hp hn rfl hb h
  push Not at h
  obtain ⟨b,h⟩ := h
  obtain ⟨u,G,p,d,hr,hu,he,hp',hs⟩ := reduce hp hb b h
  obtain ⟨v,hv,hc⟩ := positive he hp' (hr.nonseparable hn) (hs.trans_lt hb)
  rw [hs] at hc
  exact ⟨v,hv,hr.cover hn he hv hb hc⟩
termination_by #s

end TopComb.CapCovering
