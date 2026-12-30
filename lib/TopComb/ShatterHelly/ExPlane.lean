module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log

/-!
# Pairwise intersecting families of finite sets of real numbers

For a finite field `F` with `q` elements, the lines `y = a x + b` of the affine plane over `F`,
each completed by its point at infinity `a`, form `q²` sets of `q + 1` points. Any two of them
meet: lines with different slopes in an affine point, lines with the same slope at infinity. Every
point lies on exactly `q` of them. These are the lines of the projective plane of order `q` that do
not pass through the point at infinity of the vertical lines. Realizing the points as real numbers
gives finite subsets of `ℝ`.

## Main results

* `TopComb.ShatterHelly.exists_affinePlane_design`: the design for a finite field.
* `TopComb.ShatterHelly.exists_design`: for every `B ≥ 1`, pairwise intersecting sets of at most `B`
  real numbers, such that every number lies in at most `D` of them and `D B ≤ 2 |Λ|`, where `|Λ|` is
  the number of sets.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.ShatterHelly

/-- **The affine plane over a finite field.** For a finite field with `q` elements there are `q²`
pairwise intersecting sets of at most `q + 1` real numbers such that every real number lies in at
most `q` of them. -/
theorem exists_affinePlane_design (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∃ L : F × F → Finset ℝ, (∀ l, (L l).card ≤ Fintype.card F + 1) ∧
      (∀ l l', ∃ v, v ∈ L l ∧ v ∈ L l') ∧
      ∀ v : ℝ, (univ.filter fun l => v ∈ L l).card ≤ Fintype.card F := by
  classical
  let e := Fintype.equivFin ((F × F) ⊕ F)
  let ρ : (F × F) ⊕ F → ℝ := fun p => ((e p : ℕ) : ℝ)
  have hρ : Function.Injective ρ := fun p p' h => by
    have h' : ((e p : ℕ) : ℝ) = ((e p' : ℕ) : ℝ) := h
    exact e.injective (Fin.ext (by exact_mod_cast h'))
  let L : F × F → Finset ℝ := fun l =>
    insert (ρ (.inr l.1)) (univ.image fun x => ρ (.inl (x, l.1 * x + l.2)))
  have hmem (l : F × F) (v : ℝ) : v ∈ L l ↔
      v = ρ (.inr l.1) ∨ ∃ x, ρ (.inl (x, l.1 * x + l.2)) = v := by
    simp [L]
  refine ⟨L, fun l => ?_, fun l l' => ?_, fun v => ?_⟩
  · refine (card_insert_le _ _).trans ?_
    rw [add_le_add_iff_right]
    exact card_image_le.trans (by simp)
  · obtain ⟨a, b⟩ := l
    obtain ⟨a', b'⟩ := l'
    by_cases ha : a = a'
    · subst ha
      exact ⟨ρ (.inr a), (hmem _ _).2 (Or.inl rfl), (hmem _ _).2 (Or.inl rfl)⟩
    · have hsub : a - a' ≠ 0 := sub_ne_zero.2 ha
      let x := (b' - b) / (a - a')
      have hx : a * x + b = a' * x + b' := by
        simp only [x]
        field_simp
        ring
      refine ⟨ρ (.inl (x, a * x + b)), (hmem _ _).2 (Or.inr ⟨x, rfl⟩), (hmem _ _).2 ?_⟩
      exact Or.inr ⟨x, by rw [hx]⟩
  · by_cases hv : ∃ p, ρ p = v
    · obtain ⟨p, rfl⟩ := hv
      rcases p with ⟨x, y⟩ | a₀
      · refine (card_le_card (t := univ.image fun a => (a, y - a * x)) ?_).trans
          (card_image_le.trans (by simp))
        rintro ⟨a, b⟩ hl
        rw [mem_filter, hmem] at hl
        rcases hl.2 with h | ⟨x', h⟩
        · exact absurd (hρ h) (by simp)
        · have h' := hρ h
          simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          exact mem_image.2 ⟨a, mem_univ _, by simp⟩
      · refine (card_le_card (t := univ.image fun b => (a₀, b)) ?_).trans
          (card_image_le.trans (by simp))
        rintro ⟨a, b⟩ hl
        rw [mem_filter, hmem] at hl
        rcases hl.2 with h | ⟨x', h⟩
        · have h' := hρ h
          simp only [Sum.inr.injEq] at h'
          subst h'
          exact mem_image.2 ⟨b, mem_univ _, rfl⟩
        · exact absurd (hρ h) (by simp)
    · push Not at hv
      refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ hl => ?_)).le.trans (Nat.zero_le _)
      rcases (hmem l v).1 hl with h | ⟨x, h⟩
      · exact hv _ h.symm
      · exact hv _ h

/-- **Pairwise intersecting sets of real numbers.** For every `B ≥ 1` there are finitely many,
pairwise intersecting sets `L ℓ` of at most `B` real numbers, at least one, and a number `D` such
that every real number lies in at most `D` of them and `D B ≤ 2 |Λ|`. For `B ≥ 3` they come from the
affine plane over the field with `q` elements, where `q` is the largest power of `2` with
`q + 1 ≤ B`. -/
theorem exists_design (B : ℕ) (hB : 1 ≤ B) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : Nonempty Λ) (L : Λ → Finset ℝ) (D : ℕ),
      (∀ l, (L l).card ≤ B) ∧ (∀ l l', ∃ v, v ∈ L l ∧ v ∈ L l') ∧
      (∀ v : ℝ, (univ.filter fun l => v ∈ L l).card ≤ D) ∧ D * B ≤ 2 * Fintype.card Λ := by
  classical
  by_cases hB2 : B ≤ 2
  · refine ⟨Unit, inferInstance, inferInstance, fun _ => {0}, 1, fun _ => by simpa using hB,
      fun _ _ => ⟨0, by simp, by simp⟩, fun v => ?_, by simpa using hB2⟩
    exact (card_le_univ _).trans (by simp)
  · set k := Nat.log 2 (B - 1) with hk
    have hk0 : k ≠ 0 := (Nat.log_pos (by norm_num) (by omega)).ne'
    have h1 : 2 ^ k ≤ B - 1 := Nat.pow_log_le_self 2 (by omega)
    have h2 : B - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    let F := GaloisField 2 k
    let _ : Fintype F := Fintype.ofFinite F
    have hF : Fintype.card F = 2 ^ k := by
      rw [Fintype.card_eq_nat_card]
      exact GaloisField.card 2 k hk0
    obtain ⟨L, hL, hint, hD⟩ := exists_affinePlane_design F
    refine ⟨F × F, inferInstance, inferInstance, L, Fintype.card F, fun l => ?_, hint, hD, ?_⟩
    · exact (hL l).trans (by rw [hF]; omega)
    · rw [Fintype.card_prod, hF]
      have hBle : B ≤ 2 * 2 ^ k := by rw [pow_succ] at h2; omega
      calc 2 ^ k * B ≤ 2 ^ k * (2 * 2 ^ k) := Nat.mul_le_mul_left _ hBle
        _ = 2 * (2 ^ k * 2 ^ k) := by ring

end TopComb.ShatterHelly
