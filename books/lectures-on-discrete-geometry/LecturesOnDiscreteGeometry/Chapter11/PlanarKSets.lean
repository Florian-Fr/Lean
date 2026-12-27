module

public import TopComb.Incidences.KSets

/-!
# Chapter 11: Planar k-sets and halving edges

J. Matoušek, *Lectures on Discrete Geometry*, Sections 11.1, 11.3 and 11.4, pp. 266–283.

For a finite set `X` in the plane `directedKEdges X k` is the set of the pairs `(p, q)` of different
points of `X` such that exactly `k` points of `X` lie to the left of the directed line from `p` to
`q`, and `kSets X k` is the set of the subsets of `k` points that are cut off by a line. General
position means that no three points of `X` are on a line. -/

@[expose] public section

open Finset TopComb.Incidences

open scoped EuclideanGeometry

namespace LecturesOnDiscreteGeometry

variable {X : Finset (EuclideanSpace ℝ (Fin 2))}

open scoped Classical in
/-- The halving edges of a finite set `X` in the plane (p. 266): the unordered pairs of different
points `p`, `q` of `X` such that the line through `p` and `q` has the same number of points of `X`
on both sides. The sides are given by the sign of the area `signedArea p q r`. -/
noncomputable def halvingEdges (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
  {e ∈ X ×ˢ X | e.1 ≠ e.2 ∧
    #{r ∈ X | 0 < signedArea e.1 e.2 r} = #{r ∈ X | signedArea e.1 e.2 r < 0}}.image
      fun e => s(e.1, e.2)

/-- **Bounds for planar `k`-sets and `k`-edges** (p. 269). A set of `n` points in general position
in the plane has at most `8 (k + 1)^(1/3) n` directed `k`-edges and, for `1 ≤ k < n`, at most `8
k^(1/3) n` subsets of `k` points that are cut off by a line. This is the bound of Dey. It implies
the bounds `8 (k + 1)^(1/2) n` and `8 k^(1/2) n` of Lovász and of Erdős, Lovász, Simmons and Straus.
-/
theorem page_269_planar_bounds
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) :
    (∀ k : ℕ, (#(directedKEdges X k) : ℝ) ≤ 8 * ((k : ℝ) + 1) ^ (1 / 3 : ℝ) * #X ∧
      (#(directedKEdges X k) : ℝ) ≤ 8 * √((k : ℝ) + 1) * #X) ∧
    ∀ k : ℕ, 1 ≤ k → k < #X → (#(kSets X k) : ℝ) ≤ 8 * (k : ℝ) ^ (1 / 3 : ℝ) * #X ∧
      (#(kSets X k) : ℝ) ≤ 8 * √(k : ℝ) * #X := by
  have key : ∀ t : ℝ, 1 ≤ t → 8 * t ^ (1 / 3 : ℝ) * #X ≤ 8 * √t * #X := fun t ht => by
    rw [Real.sqrt_eq_rpow]
    have := Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
    gcongr
  refine ⟨fun k => ?_, fun k hk hkX => ?_⟩
  · have h := card_directedKEdges_le hX k
    exact ⟨h, h.trans (key _ (by simp))⟩
  · have h := card_kSets_le hX hk hkX
    exact ⟨h, h.trans (key _ (by exact_mod_cast hk))⟩

private theorem signedArea_swap (p q r : EuclideanSpace ℝ (Fin 2)) :
    signedArea q p r = -signedArea p q r := by
  unfold signedArea
  ring

private theorem card_left_add_card_right
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q) :
    open scoped Classical in
    #{r ∈ X | 0 < signedArea p q r} + #{r ∈ X | signedArea p q r < 0} + 2 = #X := by
  classical
  have h1 : #{r ∈ X | signedArea p q r = 0} = 2 := by
    refine (congrArg card ?_).trans (card_pair hpq)
    ext r
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hr, h⟩
      by_contra! hne
      exact hX p hp q hq r hr hpq hne.1.symm hne.2.symm (collinear_of_signedArea_eq_zero hpq h)
    · rintro (rfl | rfl)
      · exact ⟨hp, by simp [signedArea]⟩
      · exact ⟨hq, by simp only [signedArea]; ring⟩
  refine (congrArg (_ + ·) h1.symm).trans ?_
  rw [← card_union_of_disjoint (disjoint_filter.2 fun r _ h h' => lt_asymm h h'),
    ← filter_or, ← card_union_of_disjoint (disjoint_filter.2 fun r _ h h' => by
      rcases h with h | h <;> simp [h'] at h), ← filter_or]
  congr 1
  refine filter_true_of_mem fun r _ => ?_
  rcases lt_trichotomy (signedArea p q r) 0 with h | h | h
  · exact .inl (.inr h)
  · exact .inr h
  · exact .inl (.inl h)

private theorem two_mul_card_halvingEdges_le
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) :
    2 * #(halvingEdges X) ≤ #(directedKEdges X ((#X - 2) / 2)) := by
  classical
  refine (mul_card_image_le_card _ 2 fun a ha => ?_).trans (card_le_card fun e he => ?_)
  · obtain ⟨⟨p, q⟩, he, rfl⟩ := mem_image.1 ha
    obtain ⟨hpq, hne, h⟩ := mem_filter.1 he
    have hswap : (q, p) ∈ ({e ∈ X ×ˢ X | e.1 ≠ e.2 ∧ #{r ∈ X | 0 < signedArea e.1 e.2 r} =
        #{r ∈ X | signedArea e.1 e.2 r < 0}} : Finset _) := by
      refine mem_filter.2 ⟨mem_product.2 (mem_product.1 hpq).symm, Ne.symm hne, ?_⟩
      simp only [signedArea_swap p q, Left.neg_pos_iff, Left.neg_neg_iff]
      exact h.symm
    refine (card_pair (a := (p, q)) (b := (q, p)) fun h => hne (congrArg Prod.fst h)).ge.trans
      (card_le_card ?_)
    intro e he'
    rcases mem_insert.1 he' with rfl | he'
    · exact mem_filter.2 ⟨he, rfl⟩
    · obtain rfl := mem_singleton.1 he'
      exact mem_filter.2 ⟨hswap, Sym2.eq_swap⟩
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 he
    have h4 := card_left_add_card_right hX (mem_product.1 h1).1 (mem_product.1 h1).2 h2
    refine mem_filter.2 ⟨h1, h2, ?_⟩
    omega

/-- **Theorem 11.4.1** (p. 283), the theorem of Dey. A set of `n` points in general position in the
plane has at most `4 (n / 2)^(1/3) n ≤ 4 n^(4/3)` halving edges. -/
theorem theorem_11_4_1
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) :
    (#(halvingEdges X) : ℝ) ≤ 4 * ((#X : ℝ) / 2) ^ (1 / 3 : ℝ) * #X ∧
      (#(halvingEdges X) : ℝ) ≤ 4 * (#X : ℝ) ^ (4 / 3 : ℝ) := by
  have h1 : (#(halvingEdges X) : ℝ) ≤ 4 * ((#X : ℝ) / 2) ^ (1 / 3 : ℝ) * #X := by
    rcases (halvingEdges X).eq_empty_or_nonempty with h0 | ⟨e, he⟩
    · rw [h0]
      simpa using by positivity
    obtain ⟨⟨p, q⟩, he, -⟩ := mem_image.1 he
    obtain ⟨hpq, hne, -⟩ := mem_filter.1 he
    have h2 := card_left_add_card_right hX (mem_product.1 hpq).1 (mem_product.1 hpq).2 hne
    have h3 : (2 * #(halvingEdges X) : ℝ) ≤ #(directedKEdges X ((#X - 2) / 2)) := by
      exact_mod_cast two_mul_card_halvingEdges_le hX
    have h4 : (((#X - 2) / 2 : ℕ) : ℝ) + 1 ≤ (#X : ℝ) / 2 := by
      have h5 : ((#X - 2) / 2 + 1) * 2 ≤ #X := by omega
      rw [le_div_iff₀ two_pos]
      exact_mod_cast h5
    have h6 := h3.trans (card_directedKEdges_le hX ((#X - 2) / 2))
    have h7 := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 (by norm_num : (0 : ℝ) ≤ 8))
      (Nat.cast_nonneg (α := ℝ) #X)
    linarith
  refine ⟨h1, h1.trans ?_⟩
  rcases Nat.eq_zero_or_pos #X with h | h
  · rw [h]
    norm_num
  have h0 : (0 : ℝ) < #X := by exact_mod_cast h
  have h2 := Real.rpow_le_rpow (by positivity) (half_le_self h0.le) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add_one h0.ne', ← mul_assoc]
  gcongr

/-- **Theorem 11.3.3 for `d = 2`** (p. 279): a set of `n` points in general position in the plane
has at most `4 n^(3/2)` halving edges. The bound follows here from the stronger Theorem 11.4.1; the
separate argument on p. 279 is not formalized. -/
theorem theorem_11_3_3_plane
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) :
    (#(halvingEdges X) : ℝ) ≤ 4 * (#X : ℝ) ^ (3 / 2 : ℝ) := by
  refine (theorem_11_4_1 hX).2.trans ?_
  rcases Nat.eq_zero_or_pos #X with h | h
  · rw [h]
    norm_num
  · have := Real.rpow_le_rpow_of_exponent_le (x := (#X : ℝ)) (by exact_mod_cast h)
      (by norm_num : (4 / 3 : ℝ) ≤ 3 / 2)
    gcongr

end LecturesOnDiscreteGeometry
