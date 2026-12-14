module

public import NerveArcs.Arcs
public import NerveArcs.DiscreteArcs

/-!
# Finite models of circular-arc families

One point in every nonempty intersection gives a finite witness set. Its cyclic order turns
each arc into a discrete circular interval, preserving the entire nerve. This is the finite
reduction in the proof of Proposition 9.2 of arXiv:1410.4336.
-/

@[expose] public section

noncomputable section

open Set AbstractSimplicialComplex
open TopComb.Nerve.Circular
open scoped Classical

namespace NerveArcs

/-- A finite family of circular arcs has the same nerve as a family of discrete cyclic
intervals (the finite reduction in Proposition 9.2 of arXiv:1410.4336). -/
theorem exists_discrete_model {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → Set UnitAddCircle) (hU : ∀ i, IsArc (U i)) :
    ∃ m : ℕ, ∃ hm : NeZero m, ∃ a : ι → Fin m, ∃ k : ι → ℕ,
      (∀ i, k i < m) ∧ nerve U (fun i => (hU i).nonempty) = @discreteNerve ι m hm a k := by
  classical
  obtain ⟨W, hW, hwitness⟩ := exists_finite_witnesses U (fun i => (hU i).nonempty)
  let R := W.image (cutLift 0)
  have hR : R.Nonempty := hW.image _
  have hm : NeZero R.card := ⟨Finset.card_ne_zero.mpr hR⟩
  let r : Fin R.card ↪o ℝ := R.orderEmbOfFin rfl
  have hr : ∀ q, r q ∈ R := fun q => Finset.orderEmbOfFin_mem R rfl q
  have hb : ∀ q, r q ∈ Ico (0 : ℝ) 1 := by
    intro q
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (hr q)
    rw [← hx]
    simpa using cutLift_mem 0 x
  have hcover : ∀ x ∈ W, ∃ q, (r q : UnitAddCircle) = x := by
    intro x hx
    have hmem : cutLift 0 x ∈ R := Finset.mem_image_of_mem _ hx
    have hrange : cutLift 0 x ∈ Set.range r := by
      simpa only [r, Finset.range_orderEmbOfFin, Finset.mem_coe] using hmem
    obtain ⟨q, hq⟩ := hrange
    exact ⟨q, by rw [hq, coe_cutLift]⟩
  have htrace : ∀ i, ∃ q, (r q : UnitAddCircle) ∈ U i := by
    intro i
    obtain ⟨x, hx, hi⟩ := (hwitness {i} (Finset.singleton_nonempty i)).mp (by
      simpa using (hU i).nonempty)
    obtain ⟨q, hq⟩ := hcover x hx
    exact ⟨q, hq ▸ hi i (Finset.mem_singleton_self i)⟩
  let := hm
  choose a k hk hmem using fun i =>
    (hU i).exists_cyclicInterval_trace r r.strictMono hb (htrace i)
  refine ⟨R.card, hm, a, k, hk, SetLike.ext fun s => ?_⟩
  rw [mem_nerve_iff, mem_discreteNerve]
  constructor
  · rintro ⟨hs, h⟩
    obtain ⟨x, hx, hi⟩ := (hwitness s hs).mp h
    obtain ⟨q, hq⟩ := hcover x hx
    exact ⟨hs, q, fun i his => (hmem i q).mp (hq ▸ hi i his)⟩
  · rintro ⟨hs, q, hi⟩
    exact ⟨hs, (r q : UnitAddCircle), Set.mem_iInter₂.mpr fun i his =>
      (hmem i q).mpr (hi i his)⟩

end NerveArcs
