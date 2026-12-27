module

public import TopComb.ColoredTverberg.BaranyLarman
public import TopComb.ColoredTverberg.BaranyLarmanPrime
public import TopComb.PlanarColoredTverberg.Overview
public import TopComb.Tverberg.AffineColored

/-!
# Chapter 8: The colored Tverberg theorem

J. Matoušek, *Lectures on Discrete Geometry*, Section 8.3, pp. 203 and 205.

`coloredTverbergNumber d r` is the number `T_col(d, r)` of the book: the smallest `t` such that for
any `d + 1` pairwise disjoint color classes with `t` points each in `ℝ^d` there are `r` pairwise
disjoint rainbow sets whose convex hulls have a common point.
-/

@[expose] public section

open Finset

namespace LecturesOnDiscreteGeometry

/-- The color classes `Y_0, …, Y_d` contain `r` pairwise disjoint rainbow sets, that is, sets with
exactly one point of each color, whose convex hulls have a common point (p. 203). -/
def HasRainbowTverbergSets {d : ℕ} (Y : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)))
    (r : ℕ) : Prop :=
  open scoped Classical in
  ∃ A : Fin r → Finset (EuclideanSpace ℝ (Fin d)), (∀ i, A i ⊆ univ.biUnion Y) ∧
    (∀ i i', i ≠ i' → Disjoint (A i) (A i')) ∧ (∀ i j, #(A i ∩ Y j) = 1) ∧
    (⋂ i, convexHull ℝ (A i : Set (EuclideanSpace ℝ (Fin d)))).Nonempty

/-- The number `T_col(d, r)` (p. 203). -/
noncomputable def coloredTverbergNumber (d r : ℕ) : ℕ :=
  sInf {t | ∀ Y : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
    (∀ j j', j ≠ j' → Disjoint (Y j) (Y j')) → (∀ j, #(Y j) = t) → HasRainbowTverbergSets Y r}

/-- **Theorem 8.3.3** (p. 203), the colored Tverberg theorem. For all `d` and `r ≥ 2` there is a
number `t` such that for any `d + 1` pairwise disjoint color classes with `t` points each in `ℝ^d`
there are `r` pairwise disjoint rainbow sets whose convex hulls have a common point; `t = 2 r - 2`
has this property. -/
theorem theorem_8_3_3 {d r : ℕ} (hr : 2 ≤ r) :
    ∃ t, t = 2 * r - 2 ∧ ∀ Y : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
      (∀ j j', j ≠ j' → Disjoint (Y j) (Y j')) → (∀ j, #(Y j) = t) →
        HasRainbowTverbergSets Y r := by
  classical
  refine ⟨_, rfl, fun Y hY hc => ?_⟩
  obtain ⟨A, h1, h2, h3, h4⟩ := TopComb.colored_tverberg_affine hr Y hY fun j => (hc j).ge
  exact ⟨A, by convert h1, h2, by convert h3, h4⟩

/-- For `d ≥ 1` the number `T_col(d, r)` is at least `r`. -/
private theorem le_coloredTverbergNumber {d r t : ℕ} (hd : 1 ≤ d)
    (h : ∀ Y : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
      (∀ j j', j ≠ j' → Disjoint (Y j) (Y j')) → (∀ j, #(Y j) = t) →
        HasRainbowTverbergSets Y r) : r ≤ t := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Infinite (EuclideanSpace ℝ (Fin d)) := Module.Free.infinite ℝ _
  let f := Infinite.natEmbedding (EuclideanSpace ℝ (Fin d))
  let g : Fin (d + 1) × Fin t ↪ EuclideanSpace ℝ (Fin d) :=
    finProdFinEquiv.toEmbedding.trans (Fin.valEmbedding.trans f)
  let Y : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)) := fun j =>
    univ.image fun k => g (j, k)
  obtain ⟨A, -, h2, h3, -⟩ := h Y
    (fun j j' hj => by
      rw [disjoint_left]
      intro x hx hx'
      simp only [Y, mem_image, mem_univ, true_and] at hx hx'
      obtain ⟨k, rfl⟩ := hx
      obtain ⟨k', hk⟩ := hx'
      exact hj (congrArg Prod.fst (g.injective hk)).symm)
    (fun j => by
      rw [card_image_of_injective _ fun k k' hk => congrArg Prod.snd (g.injective hk)]
      simp)
  have h4 : ∀ i, ∃ x, x ∈ A i ∧ x ∈ Y 0 := fun i => by
    obtain ⟨x, hx⟩ := card_pos.1 (zero_lt_one.trans_eq (h3 i 0).symm)
    exact ⟨x, mem_inter.1 hx⟩
  choose x hx hx' using h4
  have hinj : Function.Injective x := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (h2 i j hne) (hx i) (hij ▸ hx j)
  calc r = #(univ.image x) := by rw [card_image_of_injective _ hinj]; simp
    _ ≤ #(Y 0) := card_le_card (image_subset_iff.2 fun i _ => hx' i)
    _ ≤ t := card_image_le.trans (by simp)

private theorem coloredTverbergNumber_eq {d r : ℕ} (hd : 1 ≤ d)
    (h : ∀ (S : Finset (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (col : EuclideanSpace ℝ (Fin d) → Fin (d + 1)),
      (∀ c, r ≤ #{x ∈ S | col x = c}) →
        ∃ A : Fin r → Finset (EuclideanSpace ℝ (Fin d)), (∀ i, A i ⊆ S) ∧
          (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i c, #{x ∈ A i | col x = c} = 1) ∧
          (⋂ i, convexHull ℝ (p '' (A i : Set _))).Nonempty) :
    coloredTverbergNumber d r = r := by
  classical
  have hr : ∀ Y : Fin (d + 1) → Finset (EuclideanSpace ℝ (Fin d)),
      (∀ j j', j ≠ j' → Disjoint (Y j) (Y j')) → (∀ j, #(Y j) = r) →
        HasRainbowTverbergSets Y r := by
    intro Y hY hc
    let col : EuclideanSpace ℝ (Fin d) → Fin (d + 1) := fun x =>
      if h : ∃ j, x ∈ Y j then h.choose else 0
    have hcol : ∀ x ∈ univ.biUnion Y, ∀ j, col x = j ↔ x ∈ Y j := by
      intro x hx j
      have hx' : ∃ j, x ∈ Y j := by simpa using hx
      have h1 : x ∈ Y (col x) := by
        simp only [col, dite_eq_left hx']
        exact hx'.choose_spec
      refine ⟨fun h2 => h2 ▸ h1, fun h2 => ?_⟩
      by_contra hne
      exact disjoint_left.1 (hY _ _ hne) h1 h2
    obtain ⟨A, h1, h2, h3, h4⟩ := h (univ.biUnion Y) id col fun c => by
      rw [← hc c]
      refine card_le_card fun x hx => ?_
      have hx' : x ∈ univ.biUnion Y := mem_biUnion.2 ⟨c, mem_univ _, hx⟩
      exact mem_filter.2 ⟨hx', (hcol x hx' c).2 hx⟩
    refine ⟨A, by convert h1, h2, fun i j => ?_, by simpa using h4⟩
    rw [← h3 i j]
    congr 1
    ext x
    simp only [mem_inter, mem_filter]
    exact and_congr_right fun hx => (hcol x (h1 i hx) j).symm
  exact le_antisymm (Nat.sInf_le hr) (le_csInf ⟨r, hr⟩ fun t ht => le_coloredTverbergNumber hd ht)

/-- **The plane** (p. 203): `T_col(2, r) = r` for all `r`. -/
theorem page_203_plane (r : ℕ) : coloredTverbergNumber 2 r = r :=
  coloredTverbergNumber_eq one_le_two fun S p col hc => by
    convert TopComb.exists_rainbow_simplices_plane S p col (by convert hc) using 8

/-- **Bounds for `T_col(d, r)`** (p. 203). For all `d` and `r ≥ 2` one has `T_col(d, r) ≤ 2 r - 2`,
and so `T_col(d, r) ≤ 2 r - 1`. If `r` or `r + 1` is a prime number and `d ≥ 1`, then `T_col(d, r) =
r`. -/
theorem page_203_bounds {d r : ℕ} :
    (2 ≤ r → coloredTverbergNumber d r ≤ 2 * r - 2) ∧
      (1 ≤ d → r.Prime ∨ (r + 1).Prime → coloredTverbergNumber d r = r) := by
  refine ⟨fun hr => ?_, fun hd hr => coloredTverbergNumber_eq hd fun S p col hc => ?_⟩
  · obtain ⟨t, rfl, ht⟩ := theorem_8_3_3 (d := d) hr
    exact Nat.sInf_le ht
  · rcases hr with hr | hr
    · convert TopComb.exists_rainbow_simplices_of_prime hr S p col (by convert hc) using 8
    · convert TopComb.exists_rainbow_simplices_of_succ_prime hr S p col (by convert hc) using 8

/-- **Two rainbow sets** (p. 205), a theorem of Lovász: `T_col(d, 2) = 2` for `d ≥ 1`. -/
theorem page_205_two {d : ℕ} (hd : 1 ≤ d) : coloredTverbergNumber d 2 = 2 :=
  page_203_bounds.2 hd (.inl Nat.prime_two)

end LecturesOnDiscreteGeometry
