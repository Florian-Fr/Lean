module

public import TopComb.TolerantTverberg.ColorDeletion
public import TopComb.TolerantTverberg.Sharp.Defs
import TopComb.TolerantTverberg.Sharp.Main
import TopComb.TolerantTverberg.Sharp.MarkedNets

/-!
# Rainbow partitions and the deletion of vertices

The vertex set is `Fin N × Fin r`, with `N` color classes of `r` vertices. `colorNumber r d t` is
the least `N` such that every continuous map to `ℝ^d` has a rainbow partition with tolerance `t` for
the deletion of vertices.

* `TopComb.TolerantTverberg.exists_perm_isTolerant_colorNumber`: the minimum is attained.
* `TopComb.TolerantTverberg.topNumber_le_colorNumber_mul`: `N_top(r, d, t) ≤ r N` for this number.
* `TopComb.TolerantTverberg.isTolerant_add_of_columns`: one partition of `Fin N` that is tolerant
  for the restrictions of the map to the `r` columns `Fin N × {j}` gives a rainbow partition by
  shifts of the labels.
* `TopComb.TolerantTverberg.exists_forall_colorNumber_bounds`: Theorem 6.2 (i), that is
  `colorNumber r d t = t + Θ(t ^ (1 / 2 - 1 / (2 d)))` for `r, d ≥ 2`.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 6.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

variable {r d t N : ℕ}

/-- **The minimum is attained:** `colorNumber r d t` color classes suffice. -/
theorem exists_perm_isTolerant_colorNumber (hr : 2 ≤ r) (d t : ℕ)
    (f : (Fin (colorNumber r d t) × Fin r → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (simplex (Fin (colorNumber r d t) × Fin r))) :
    ∃ σ : Fin (colorNumber r d t) → Equiv.Perm (Fin r), IsTolerant f (fun x => σ x.1 x.2) t := by
  obtain ⟨C, hC⟩ := exists_forall_exists_perm_isTolerant.{0} hr d
  exact Nat.sInf_mem (s := {N | ∀ f : (Fin N × Fin r → ℝ) → Fin d → ℝ,
    ContinuousOn f (simplex (Fin N × Fin r)) →
      ∃ σ : Fin N → Equiv.Perm (Fin r), IsTolerant f (fun x => σ x.1 x.2) t})
    ⟨⌈t + C * (√(t + 1) * Real.log (t + 2))⌉₊, fun f hf => hC t (Fin _)
      (by rw [Fintype.card_fin]; exact Nat.le_ceil _) f hf⟩ f hf

/-- A guarantee for rainbow partitions on `N` color classes is a guarantee for `r N` vertices. -/
theorem topNumber_le_colorNumber_mul (hr : 2 ≤ r) (d t : ℕ) :
    topNumber r d t ≤ colorNumber r d t * r := by
  have h : Guarantees r d t (Fintype.card (Fin (colorNumber r d t) × Fin r)) :=
    guarantees_card_iff.2 fun f hf => by
      obtain ⟨σ, hσ⟩ := exists_perm_isTolerant_colorNumber hr d t f hf
      exact ⟨fun x => σ x.1 x.2, hσ⟩
  simpa using h.topNumber_le

/-- The vertices of the column `j`. -/
def column (N : ℕ) (j : Fin r) : Fin N ↪ Fin N × Fin r :=
  ⟨fun u => (u, j), fun _ _ h => congrArg Prod.fst h⟩

/-- If the partition `c` of `Fin N` has tolerance `s` for the restrictions of `f` to all columns,
for all `s ≤ t / r`, then the rainbow partition with the label `c u + j` at the vertex `(u, j)` has
tolerance `t`: some column loses at most `t / r` vertices. -/
theorem isTolerant_add_of_columns [NeZero r] {f : (Fin N × Fin r → ℝ) → Fin d → ℝ}
    {c : Fin N → Fin r} (h : ∀ (j : Fin r) (s : ℕ), r * s ≤ t →
      IsTolerant (fun x => f (Function.extend (column N j) x 0)) c s) :
    IsTolerant f (fun x => Equiv.addLeft (c x.1) x.2) t := by
  classical
  intro Y hY
  let Z : Fin r → Finset (Fin N) := fun j => {u | (u, j) ∈ Y}
  have hsum : ∑ j, #(Z j) = #Y := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (by simp)]
    refine sum_congr rfl fun j _ => ?_
    refine card_bij' (fun u _ => (u, j)) (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro u hu
      simpa [Z] using hu
    · rintro ⟨u, i⟩ hx
      obtain ⟨hx, rfl⟩ := mem_filter.1 hx
      simpa [Z] using hx
    · intro u _
      rfl
    · rintro ⟨u, i⟩ hx
      obtain ⟨-, rfl⟩ := mem_filter.1 hx
      rfl
  obtain ⟨j, hj⟩ : ∃ j, r * #(Z j) ≤ t := by
    by_contra! hcon
    have h1 : ∑ _j : Fin r, (t + 1) ≤ ∑ j, r * #(Z j) := sum_le_sum fun j _ => hcon j
    rw [← mul_sum, hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have := Nat.le_of_mul_le_mul_left h1 (Nat.pos_of_ne_zero (NeZero.ne r))
    omega
  obtain ⟨y, hy⟩ := h j _ hj (Z j) le_rfl
  refine ⟨y, Set.mem_iInter.2 fun i => ?_⟩
  have h1 := Set.mem_iInter.1 hy (i - j)
  rw [image_comp_extend_face] at h1
  refine Set.image_mono (face_mono ?_) h1
  rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩
  refine ⟨?_, fun hY => hu' (mem_filter.2 ⟨mem_univ u, hY⟩)⟩
  change c u + j = i
  rw [hu, sub_add_cancel]

/-- **Theorem 6.2 (i) of arXiv:2612.30206.** For `r, d ≥ 2` the least number of color classes of `r`
vertices that guarantees a rainbow partition with tolerance `t` for the deletion of vertices is
`t + Θ(t ^ (1 / 2 - 1 / (2 d)))`. -/
theorem exists_forall_colorNumber_bounds (hr : 2 ≤ r) (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ ∀ t : ℕ, 1 ≤ t → t + c * (t : ℝ) ^ alpha d ≤ colorNumber r d t ∧
      colorNumber r d t ≤ t + C * (t : ℝ) ^ alpha d := by
  have : NeZero r := ⟨by omega⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨c, hc, hlow⟩ := exists_mul_add_rpow_le_topNumber hr (by omega : 1 ≤ d)
  obtain ⟨C₀, -, hC₀⟩ := exists_forall_isTolerant_of_finitely_many_maps hr hd r
  obtain ⟨C, hC, hinv⟩ := exists_forall_lt_sub_rpow one_pos (alpha_nonneg (by omega : 1 ≤ d))
    (alpha_le_half d) (r * C₀) 0
  refine ⟨c / r, C + 1, by positivity, fun t ht => ⟨?_, ?_⟩⟩
  · have h1 := (hlow t ht).trans (Nat.cast_le.2 (topNumber_le_colorNumber_mul hr d t))
    push_cast at h1
    refine le_of_mul_le_mul_right ?_ hr0
    refine le_trans (le_of_eq ?_) h1
    field_simp
  · have ht1 : (1 : ℝ) ≤ (t : ℝ) ^ alpha d :=
      Real.one_le_rpow (by exact_mod_cast ht) (alpha_nonneg (by omega))
    have h0 : 0 ≤ (t : ℝ) + C * (t : ℝ) ^ alpha d := by positivity
    set N := ⌈(t : ℝ) + C * (t : ℝ) ^ alpha d⌉₊ with hN
    obtain ⟨-, h2⟩ := hinv t N ht (by rw [div_one]; exact Nat.le_ceil _)
    have h3 : colorNumber r d t ≤ N := by
      refine Nat.sInf_le fun f hf => ?_
      obtain ⟨c, hc⟩ := hC₀ (Fin N) (fun j x => f (Function.extend (column N j) x 0))
        fun j => ContinuousOn.comp_extend _ hf
      refine ⟨fun u => Equiv.addLeft (c u), isTolerant_add_of_columns fun j s hs => hc j s ?_⟩
      have h4 : (r : ℝ) * s ≤ t := by exact_mod_cast hs
      rw [Fintype.card_fin]
      refine lt_of_mul_lt_mul_left (a := (r : ℝ)) ?_ hr0.le
      rw [mul_sub, mul_div_cancel₀ _ hr0.ne', ← mul_assoc]
      linarith
    have h4 := (Nat.ceil_lt_add_one h0).le
    have h5 : (colorNumber r d t : ℝ) ≤ N := by exact_mod_cast h3
    linarith

end TopComb.TolerantTverberg
