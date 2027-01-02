module

public import HypercubeRips.VertexDecomposable

@[expose] public section

/-!
# Shedding vertices and facets for `r ≥ 2` and `n ≥ r + 2`

The implications (i) ⇒ (iv) and (iii) ⇒ (iv) in Theorem 6.4 of arXiv:2611.20820.

* `HypercubeRips.not_isSheddingVertex`: for `r ≥ 2` and `n ≥ r + 2` the complex `VR(I_n; r)` has no
  shedding vertex.
* `HypercubeRips.maximal_subcube`: the coordinate subcubes of dimension `r` are facets of
  `VR(I_n; r)`.
* `HypercubeRips.exists_two_pow_lt_card`: for `r ≥ 2` and `n ≥ r + 2` the complex `VR(I_n; r)` has a
  face with more than `2^r` elements. The face is the product of a ball with five points in `I_4`
  and a cube. Kleitman's formula for the largest faces is not used.
-/

open Finset TopComb TopComb.Leray HypercubeRips.Point

namespace HypercubeRips

variable {n r : ℕ}

/-! ### No shedding vertex -/

/-- **(i) ⇒ (iv) in Theorem 6.4 of arXiv:2611.20820**: for `r ≥ 2` and `n ≥ r + 2` the complex
`VR(I_n; r)` has no shedding vertex. -/
theorem not_isSheddingVertex (hr : 2 ≤ r) (hn : r + 2 ≤ n) (v : Point n) :
    ¬ IsSheddingVertex (cubeRips n r) v := by
  intro hshed
  let B : Finset (Point n) := insert v (univ.image fun i => flip {i} v)
  have hB : B ∈ cubeRips n r := by
    have h1 : ∀ x ∈ B, hammingDist v x ≤ 1 := by
      simp only [B, mem_insert, mem_image, mem_univ, true_and, forall_eq_or_imp, hammingDist_self,
        zero_le, forall_exists_index, forall_apply_eq_imp_iff, hammingDist_flip, card_singleton,
        le_refl, implies_true]
    refine mem_cubeRips.2 fun x hx y hy => ?_
    have h2 := hammingDist_triangle x v y
    rw [hammingDist_comm x v] at h2
    have := h1 x hx
    have := h1 y hy
    omega
  obtain ⟨σ, hBσ, hσ⟩ := (Set.toFinite (cubeRips n r)).exists_le_maximal hB
  have hvσ : v ∈ σ := hBσ (mem_insert_self _ _)
  refine hshed (σ.erase v) ⟨disjoint_singleton_right.2 (notMem_erase v σ), ?_⟩
    ⟨⟨isLowerSet_rips _ r (erase_subset v σ) hσ.prop, notMem_erase v σ⟩, fun ρ hρ hle => ?_⟩
  · rw [union_singleton, insert_erase hvσ]
    exact hσ.prop
  have hρ1 := mem_cubeRips.1 hρ.1
  have hnb : ∀ i, flip {i} v ∈ ρ := fun i => hle (mem_erase.2 ⟨fun h => by
    have h1 := hammingDist_flip {i} v
    rw [h, hammingDist_self, card_singleton] at h1
    omega, hBσ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))⟩)
  have hclose : ∀ y ∈ ρ, hammingDist v y ≤ r := by
    intro y hy
    by_contra! hfar
    by_cases hi : ∃ i, v i = y i
    · obtain ⟨i, hi⟩ := hi
      have h1 : diff (flip {i} v) y = insert i (diff v y) := by
        ext j
        simp only [mem_insert, mem_diff, flip_apply, mem_singleton]
        by_cases h : j = i
        · subst h
          simp [hi]
        · simp [h]
      have h2 := hρ1 _ (hnb i) y hy
      rw [← card_diff, h1, card_insert_of_notMem (by simpa [mem_diff] using hi), card_diff] at h2
      omega
    · push Not at hi
      have h1 : hammingDist v y = n := by
        rw [← card_diff, (eq_univ_iff_forall.2 fun i => mem_diff.2 (hi i) : diff v y = univ),
          card_univ, Fintype.card_fin]
      have h2 := hρ1 _ (hnb ⟨0, by omega⟩) y hy
      have h3 := hammingDist_triangle v (flip {⟨0, by omega⟩} v) y
      rw [hammingDist_flip, card_singleton] at h3
      omega
  refine subset_erase.2 ⟨(subset_insert v ρ).trans (hσ.le_of_ge (y := insert v ρ) ?_ ?_), hρ.2⟩
  · rw [mem_cubeRips]
    simp only [mem_insert, forall_eq_or_imp, hammingDist_self, zero_le, true_and]
    exact ⟨hclose, fun x hx => ⟨hammingDist_comm v x ▸ hclose x hx, hρ1 x hx⟩⟩
  · rw [← insert_erase hvσ]
    exact insert_subset_insert v hle

/-! ### Facets of different sizes -/

theorem exists_dim (h : r ≤ n) : ∃ s : Finset (Fin n), #s = r := by
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := r)
    (by rwa [card_univ, Fintype.card_fin])
  exact ⟨s, hs⟩

/-- The coordinate subcubes of dimension `r` are facets of `VR(I_n; r)`. They have `2^r`
elements. -/
theorem maximal_subcube {s : Finset (Fin n)} (hs : #s = r) (z : Point n) :
    Maximal (· ∈ cubeRips n r) (subcube s z) := by
  refine ⟨mem_cubeRips.2 fun x hx y hy => ?_, fun ρ hρ hle y hy => ?_⟩
  · rw [← card_diff, ← hs]
    refine card_le_card fun i hi => ?_
    by_contra h
    exact mem_diff.1 hi ((mem_subcube.1 hx i h).trans (mem_subcube.1 hy i h).symm)
  · by_contra h
    rw [mem_subcube] at h
    push Not at h
    obtain ⟨i, hi, hyi⟩ := h
    let x : Point n := fun j => if j ∈ s then !y j else z j
    have hx : x ∈ subcube s z := mem_subcube.2 fun j hj => ite_eq_right hj
    have h1 : insert i s ⊆ diff x y := by
      refine insert_subset (mem_diff.2 ?_) fun j hj => mem_diff.2 ?_
      · rw [show x i = z i from ite_eq_right hi]
        exact hyi.symm
      · rw [show x j = !y j from ite_eq_left hj]
        cases y j <;> decide
    have h2 := card_le_card h1
    rw [card_insert_of_notMem hi, hs, card_diff] at h2
    have h3 := mem_cubeRips.1 hρ x (hle hx) y hy
    omega

/-- The products of a face with the interval `I_1`. -/
theorem exists_card_double {σ : Finset (Point n)} (hσ : σ ∈ cubeRips n r) :
    ∃ τ ∈ cubeRips (n + 1) (r + 1), #τ = 2 * #σ := by
  refine ⟨(σ ×ˢ univ).image fun p => (Fin.snoc p.1 p.2 : Point (n + 1)), ?_, ?_⟩
  · rw [mem_cubeRips]
    simp only [forall_mem_image, mem_product, mem_univ, and_true, Prod.forall]
    intro x s hx y t hy
    rw [hammingDist_snoc]
    have := mem_cubeRips.1 hσ x hx y hy
    split <;> omega
  · rw [card_image_of_injective, card_product, card_univ, Fintype.card_bool, mul_comm]
    rintro ⟨x, s⟩ ⟨y, t⟩ h
    obtain ⟨h1, h2⟩ := Fin.snoc_injective2 h
    exact Prod.ext h1 h2

/-- For `r ≥ 2` and `n ≥ r + 2` the complex `VR(I_n; r)` has a face with more than `2^r` elements.
-/
theorem exists_two_pow_lt_card (hr : 2 ≤ r) (hn : r + 2 ≤ n) :
    ∃ σ ∈ cubeRips n r, 2 ^ r < #σ := by
  induction n, hn using Nat.le_induction with
  | base =>
    induction r, hr using Nat.le_induction with
    | base =>
      refine ⟨insert (origin 4) (univ.image fun i => flip {i} (origin 4)),
        mem_cubeRips.2 ?_, ?_⟩ <;> decide +kernel
    | succ r hr ih =>
      obtain ⟨σ, hσ, h1⟩ := ih
      obtain ⟨τ, hτ, h2⟩ := exists_card_double hσ
      exact ⟨τ, hτ, by rw [h2, pow_succ]; omega⟩
  | succ n hn ih =>
    obtain ⟨σ, hσ, h1⟩ := ih
    refine ⟨σ.image slice, mem_cubeRips.2 ?_, ?_⟩
    · simp only [forall_mem_image, hammingDist_slice]
      exact mem_cubeRips.1 hσ
    · rwa [card_image_of_injective _ (injective_of_isometry hammingDist_slice)]

end HypercubeRips
