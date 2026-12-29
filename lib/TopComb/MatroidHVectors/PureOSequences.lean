module

public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Pure O-sequences

An order ideal of monomials is a finite nonempty set of monomials that contains all divisors of its
elements. It is pure if all its maximal elements have the same degree. A sequence `h_0, h_1, …` is a
**pure O-sequence** if there is a pure order ideal with `h_k` monomials of degree `k` for each `k`.
Exponents of monomials in `n` variables are elements of `Fin n →₀ ℕ`.

* `TopComb.MatroidHVectors.IsPureOSequence`: the definition. Sequences are indexed by all natural
  numbers, and a vector `(h_0, …, h_d)` is continued by zeros. Entries that are zero are permitted
  also for indices up to `d`; for instance, the `h`-vectors of matroids with coloops end with zeros.
* `TopComb.MatroidHVectors.isPureOSequence_of_embedding`: the order ideal may be given by a finite
  lower set of a partially ordered set that embeds into the monomials.
-/

@[expose] public section

open Finset

namespace TopComb.MatroidHVectors

/-- A sequence of integers is a **pure O-sequence** if there is a finite nonempty order ideal of
monomials in finitely many variables all of whose maximal elements have the same degree, with `h k`
monomials of degree `k` for every `k`. -/
def IsPureOSequence (h : ℕ → ℤ) : Prop :=
  ∃ (n : ℕ) (O : Finset (Fin n →₀ ℕ)), O.Nonempty ∧ IsLowerSet (O : Set (Fin n →₀ ℕ)) ∧
    (∃ e, ∀ m, Maximal (· ∈ O) m → m.degree = e) ∧ ∀ k, h k = #{m ∈ O | m.degree = k}

/-- A finite lower set `O` of a partially ordered set `P` gives a pure O-sequence if `P` embeds as a
lower set into the monomials in finitely many variables and every element of `O` is below an element
of `O` of a fixed degree. -/
theorem isPureOSequence_of_embedding {ι P : Type*} [Finite ι] [PartialOrder P] {Φ : P → ι →₀ ℕ}
    (hΦ : ∀ p q, Φ p ≤ Φ q ↔ p ≤ q) (hlow : ∀ m p, m ≤ Φ p → m ∈ Set.range Φ) {deg : P → ℕ}
    (hdeg : ∀ p, (Φ p).degree = deg p) {O : Finset P} (hne : O.Nonempty)
    (hO : IsLowerSet (O : Set P)) {e : ℕ} (hpure : ∀ p ∈ O, ∃ q ∈ O, p ≤ q ∧ deg q = e)
    {h : ℕ → ℤ} (hh : ∀ k, h k = #{p ∈ O | deg p = k}) : IsPureOSequence h := by
  classical
  let := Fintype.ofFinite ι
  let f := Fintype.equivFin ι
  let Ψ : P → Fin (Fintype.card ι) →₀ ℕ := fun p =>
    Finsupp.equivFunOnFinite.symm fun i => Φ p (f.symm i)
  have hv : ∀ p i, Ψ p i = Φ p (f.symm i) := fun p i => rfl
  have hΨ : ∀ p q, Ψ p ≤ Ψ q ↔ p ≤ q := by
    intro p q
    rw [← hΦ]
    exact ⟨fun h i => by simpa [hv] using h (f i), fun h i => h (f.symm i)⟩
  have hinj : Function.Injective Ψ := fun p q hpq =>
    le_antisymm ((hΨ p q).mp hpq.le) ((hΨ q p).mp hpq.ge)
  have hdeg' : ∀ p, (Ψ p).degree = deg p := by
    intro p
    rw [← hdeg, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    exact Equiv.sum_comp f.symm fun v => Φ p v
  refine ⟨Fintype.card ι, O.image Ψ, hne.image _, ?_, ⟨e, ?_⟩, fun k => ?_⟩
  · intro m m' hm h
    simp only [coe_image, Set.mem_image, mem_coe] at h ⊢
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨q, hq⟩ := hlow (Finsupp.equivFunOnFinite.symm fun v => m' (f v)) p
      fun v => by simpa [hv] using hm (f v)
    have hq' : Ψ q = m' := by
      ext i
      rw [hv, hq]
      simp
    exact ⟨q, hO ((hΨ q p).mp (hq' ▸ hm)) hp, hq'⟩
  · intro m hm
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm.prop
    obtain ⟨q, hq, hpq, he⟩ := hpure p hp
    rw [hinj.eq_iff.mp (hm.eq_of_le (mem_image_of_mem Ψ hq) ((hΨ p q).mpr hpq)), hdeg', he]
  · rw [hh, filter_image, card_image_of_injective _ hinj]
    simp only [hdeg']

end TopComb.MatroidHVectors
