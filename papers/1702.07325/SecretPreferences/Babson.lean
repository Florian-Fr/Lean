module

public import SecretPreferences.Sperner

/-!
# Prescribed numbers of distinct labels

Theorem 3 of arXiv:1702.07325: a biased average of the Sperner maps hits
the barycenter. Each labeling must then use the prescribed number of labels
on a face containing that preimage.
-/

@[expose] public section

noncomputable section
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

open Set Geometry
open scoped BigOperators

namespace SecretPreferences

/-- Theorem 3 (Babson's theorem): the requested label counts can be attained
simultaneously whenever they are positive and sum to `n + m`. -/
theorem thm3 {n m : ℕ} {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hfin : T.faces.Finite) (hspace : T.space = stdSimplex ℝ (Fin (n + 1)))
    (ℓ : Fin m → (Fin (n + 1) → ℝ) → Fin (n + 1))
    (hℓ : ∀ j, IsSpernerLabeling T (ℓ j))
    (k : Fin m → ℕ) (hk : ∀ j, 0 < k j) (hsum : ∑ j, k j = n + m) :
    ∃ s ∈ T.faces, ∀ j, k j ≤ (s.image (ℓ j)).card := by
  classical
  by_cases hm : m = 0
  · subst m
    obtain ⟨s, hs, _⟩ := T.mem_space_iff.mp
      (hspace ▸ (barycenter_mem (ι := Fin (n + 1))))
    exact ⟨s, hs, fun j => Fin.elim0 j⟩
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hnpos : 0 < (n : ℝ) + 1 := by positivity
  let a : Fin m → ℝ := fun j => ((k j : ℝ) - 1 + 1 / m) / ((n : ℝ) + 1)
  have ha0 (j : Fin m) : 0 ≤ a j := by
    have hj : (1 : ℝ) ≤ k j := by exact_mod_cast hk j
    dsimp [a]
    positivity
  have hsumR : ∑ j, (k j : ℝ) = (n : ℝ) + m := by exact_mod_cast hsum
  have ha1 : ∑ j, a j = 1 := by
    simp only [a, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hsumR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  obtain ⟨x, hx, heq⟩ := weighted_labelingMap_surjective hfin hspace ℓ hℓ a ha0 ha1
    (barycenter_mem (ι := Fin (n + 1)))
  obtain ⟨s, hs, hxs⟩ := T.mem_space_iff.mp (hspace ▸ hx)
  have hq (j : Fin m) : labelingMap T hfin (ℓ j) x ∈ stdSimplex ℝ (Fin (n + 1)) :=
    labelingMap_mem hfin hspace (ℓ j) hx
  refine ⟨s, hs, fun j => ?_⟩
  let L := s.image (ℓ j)
  have hmass : ∑ i ∈ L, labelingMap T hfin (ℓ j) x i = 1 := by
    calc
      _ = ∑ i, labelingMap T hfin (ℓ j) x i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        exact labelingMap_zero_of_not_mem_image hfin (ℓ j) hs hxs hi
      _ = 1 := (hq j).2
  have hcoord (i : Fin (n + 1)) :
      a j * labelingMap T hfin (ℓ j) x i ≤ barycenter (Fin (n + 1)) i := by
    have hle : a j * labelingMap T hfin (ℓ j) x i ≤
        ∑ t, a t * labelingMap T hfin (ℓ t) x i :=
      Finset.single_le_sum (fun t _ => mul_nonneg (ha0 t) ((hq t).1 i))
        (Finset.mem_univ j)
    have hi := congrArg (fun v => v i) heq
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    exact hi ▸ hle
  have hbound : a j ≤ (L.card : ℝ) / ((n : ℝ) + 1) := by
    calc
      a j = a j * (∑ i ∈ L, labelingMap T hfin (ℓ j) x i) := by rw [hmass, mul_one]
      _ = ∑ i ∈ L, a j * labelingMap T hfin (ℓ j) x i := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ L, barycenter (Fin (n + 1)) i :=
        Finset.sum_le_sum (fun i _ => hcoord i)
      _ = (L.card : ℝ) / ((n : ℝ) + 1) := by
        simp [barycenter, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  have hbound' : (k j : ℝ) - 1 + 1 / (m : ℝ) ≤ L.card :=
    (div_le_div_iff_of_pos_right hnpos).mp hbound
  change k j ≤ L.card
  by_contra h
  have hcard : (L.card : ℝ) + 1 ≤ k j := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge h)
  have : 0 < 1 / (m : ℝ) := one_div_pos.mpr hmpos
  linarith

end SecretPreferences
