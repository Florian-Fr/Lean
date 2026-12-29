module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Incidences.Curves

/-!
# Distinct distances between two lines

Let `P₁` be a set of `n` points on a line of the plane and `P₂` a set of `m` points on another line.
If the two lines are neither parallel nor orthogonal, then there are at least
`c · min (n^(2/3) m^(2/3)) (min n² m²)` distinct distances between the points of `P₁` and those of
`P₂`, for an absolute constant `c > 0`. This is the theorem of M. Sharir, A. Sheffer, J. Solymosi,
*Distinct distances on two lines*, arXiv:1302.3081.

Points of the lines are given by their signed distances from the intersection point. After a
restriction to one side on each line these are positive numbers `a` and `p`, and by the law of
cosines the square of the distance is `a² + p² - 2 s a p`, where `s` is the cosine of the angle of
the lines, `s ≠ 0` and `|s| < 1`. As in the paper, the quadruples `(a, p, b, q)` with equal
distances are counted as incidences between points and hyperbolas. In the coordinates `u = p + q`,
`v = p - q` and `α = a + b`, `β = a - b` the condition is `u v + α β = s (β u + α v)`. Two of these
hyperbolas can have two common points, but the product of their first coordinates is then `α α'`.
Therefore the parts with `u > α` meet at most once, and
`TopComb.Incidences.card_incidences_curves_le` applies to them. The condition is symmetric in
`(u, v)` and `(α, β)`, and this gives the same bound for the quadruples with `u < α`.

## Main results

* `min_le_card_distances_two_lines`: the theorem, with the constant `1 / 171`
* `rpow_le_card_distances_two_lines`: the case of `m` points on each of the lines
* `card_distances_parallel_le`, `card_distances_orthogonal_le`: on some parallel lines and on some
  orthogonal lines there are sets of `m` points with at most `2 m` distinct distances
* `card_le_two_mul_card_distancesBetween`: there are always at least `m / 2` distances
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped RealInnerProductSpace

namespace TopComb.Incidences

/-! ### The hyperbolas -/

/-- The part `u > a + b` of the hyperbola of the points `(p + q, p - q)` for which the pairs
`(a, p)` and `(b, q)` have the same distance, where `k = (a, b)`. It is a graph over the
first coordinate `u = a + b + exp t`. -/
def distanceHyperbola (s : ℝ) (k : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (k.1 + k.2 + Real.exp t, (k.1 - k.2) * (s * (k.1 + k.2 + Real.exp t) - (k.1 + k.2)) /
    (k.1 + k.2 + Real.exp t - s * (k.1 + k.2)))

variable {s : ℝ}

theorem injective_distanceHyperbola (k : ℝ × ℝ) : Function.Injective (distanceHyperbola s k) := by
  intro t t' h
  have h1 : k.1 + k.2 + Real.exp t = k.1 + k.2 + Real.exp t' := congrArg Prod.fst h
  exact Real.exp_injective (add_left_cancel h1)

theorem sub_pos_of_lt (hs : |s| < 1) {α u : ℝ} (hα : 0 < α) (hu : α < u) : 0 < u - s * α := by
  have := (abs_lt.1 hs).2
  nlinarith

theorem continuous_distanceHyperbola (hs : |s| < 1) {k : ℝ × ℝ} (hk : 0 < k.1 + k.2) :
    Continuous (distanceHyperbola s k) := by
  unfold distanceHyperbola
  refine Continuous.prodMk (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_)
  exact (sub_pos_of_lt hs hk (by linarith [Real.exp_pos t])).ne'

/-- The points of the curve. -/
theorem mem_range_distanceHyperbola_iff (hs : |s| < 1) {k x : ℝ × ℝ} (hk : 0 < k.1 + k.2) :
    x ∈ Set.range (distanceHyperbola s k) ↔ k.1 + k.2 < x.1 ∧
      x.1 * x.2 + (k.1 + k.2) * (k.1 - k.2) = s * ((k.1 - k.2) * x.1 + (k.1 + k.2) * x.2) := by
  constructor
  · rintro ⟨t, rfl⟩
    have h1 : k.1 + k.2 < k.1 + k.2 + Real.exp t := by linarith [Real.exp_pos t]
    refine ⟨h1, ?_⟩
    have h2 := (sub_pos_of_lt hs hk h1).ne'
    simp only [distanceHyperbola]
    generalize k.1 + k.2 + Real.exp t = u at *
    generalize k.1 + k.2 = α at *
    generalize k.1 - k.2 = β at *
    field_simp
    ring
  · rintro ⟨h1, h2⟩
    refine ⟨Real.log (x.1 - (k.1 + k.2)), ?_⟩
    have h3 := (sub_pos_of_lt hs hk h1).ne'
    rw [distanceHyperbola, Real.exp_log (sub_pos.2 h1), add_sub_cancel]
    refine Prod.ext rfl ?_
    rw [div_eq_iff h3]
    linarith

/-- Two of the curves with different pairs `(a, b)`, `a ≠ b`, have at most one common point. -/
theorem subsingleton_distanceHyperbola_inter (hs0 : s ≠ 0) (hs : |s| < 1) {k k' : ℝ × ℝ}
    (hk : 0 < k.1 + k.2) (hk' : 0 < k'.1 + k'.2) (hne : k.1 ≠ k.2) (hkk' : k ≠ k') :
    (Set.range (distanceHyperbola s k) ∩ Set.range (distanceHyperbola s k')).Subsingleton := by
  have hs1 : 0 < 1 - s ^ 2 := by
    have := abs_lt.1 hs
    nlinarith
  rintro ⟨u, v⟩ ⟨h1, h2⟩ ⟨u', v'⟩ ⟨h3, h4⟩
  rw [mem_range_distanceHyperbola_iff hs hk] at h1 h3
  rw [mem_range_distanceHyperbola_iff hs hk'] at h2 h4
  obtain ⟨h1, e1⟩ := h1
  obtain ⟨h2, e2⟩ := h2
  obtain ⟨h3, e3⟩ := h3
  obtain ⟨h4, e4⟩ := h4
  simp only at *
  have hβ : k.1 - k.2 ≠ 0 := sub_ne_zero.2 hne
  have hkk : k.1 + k.2 ≠ k'.1 + k'.2 ∨ k.1 - k.2 ≠ k'.1 - k'.2 := by
    by_contra! h
    exact hkk' (Prod.ext (by linarith [h.1, h.2]) (by linarith [h.1, h.2]))
  generalize k.1 + k.2 = α at *
  generalize k.1 - k.2 = β at *
  generalize k'.1 + k'.2 = α' at *
  generalize k'.1 - k'.2 = β' at *
  -- the equation for the first coordinate of a common point
  have key : ∀ u v : ℝ, u * v + α * β = s * (β * u + α * v) →
      u * v + α' * β' = s * (β' * u + α' * v) →
      β * (s * u - α) * (u - s * α') = β' * (s * u - α') * (u - s * α) := by
    intro u v h h'
    have h5 : v * (u - s * α) = β * (s * u - α) := by linarith
    have h6 : v * (u - s * α') = β' * (s * u - α') := by linarith
    rw [← h5, ← h6]
    ring
  have hββ : β ≠ β' := by
    rintro rfl
    have h5 : β * (u * ((α' - α) * (1 - s ^ 2))) = 0 := by linear_combination key u v e1 e2
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hβ) with h6 | h6
    · linarith
    · rcases mul_eq_zero.1 h6 with h7 | h7
      · exact hkk.elim (fun h => h (by linarith)) fun h => h rfl
      · linarith
  have huu : u = u' := by
    have h5 : s * ((β - β') * ((u - u') * (u * u' - α * α'))) = 0 := by
      linear_combination u' * key u v e1 e2 - u * key u' v' e3 e4
    have h6 := (mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hs0)).resolve_left
      (sub_ne_zero.2 hββ)
    refine sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right (ne_of_gt ?_))
    have h7 := mul_lt_mul'' h1 h4 hk.le hk'.le
    linarith
  subst huu
  have h8 := (sub_pos_of_lt hs hk h1).ne'
  refine Prod.ext rfl (mul_right_cancel₀ h8 ?_)
  linarith

/-! ### The number of quadruples -/

/-- The quadruples with `a ≠ b` and `a + b < p + q` are incidences between points and curves. -/
theorem card_filter_lt_le (hs0 : s ≠ 0) (hs : |s| < 1) (A B : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) :
    (#{t ∈ (A ×ˢ A) ×ˢ (B ×ˢ B) | t.1.1 ≠ t.1.2 ∧ t.1.1 + t.1.2 < t.2.1 + t.2.2 ∧
      t.1.1 ^ 2 + t.2.1 ^ 2 - 2 * s * t.1.1 * t.2.1 =
        t.1.2 ^ 2 + t.2.2 ^ 2 - 2 * s * t.1.2 * t.2.2} : ℝ) ≤
      (2 : ℝ) ^ (5 / 3 : ℝ) * ((#A * #B : ℝ) ^ 2) ^ (2 / 3 : ℝ) + 4 * #B ^ 2 + #A ^ 2 := by
  classical
  set K : Finset (ℝ × ℝ) := (A ×ˢ A).filter fun k => k.1 ≠ k.2 with hK
  have hKpos : ∀ k : K, 0 < k.1.1 + k.1.2 := fun k => by
    have := mem_product.1 (mem_filter.1 k.2).1
    exact add_pos (hA _ this.1) (hA _ this.2)
  let g : ℝ × ℝ → ℝ × ℝ := fun x => (x.1 + x.2, x.1 - x.2)
  have hg : Function.Injective g := by
    intro x y h
    have h1 : x.1 + x.2 = y.1 + y.2 := congrArg Prod.fst h
    have h2 : x.1 - x.2 = y.1 - y.2 := congrArg Prod.snd h
    exact Prod.ext (by linarith) (by linarith)
  set Q : Finset (ℝ × ℝ) := (B ×ˢ B).image g with hQ
  have h1 := card_incidences_curves_le (γ := fun k : K => distanceHyperbola s k.1)
    Complex.equivRealProdCLM.symm.toHomeomorph
    (fun k => continuous_distanceHyperbola hs (hKpos k)) (fun k => injective_distanceHyperbola _)
    (fun k k' h => subsingleton_distanceHyperbola_inter hs0 hs (hKpos k) (hKpos k')
      (mem_filter.1 k.2).2 fun h' => h (Subtype.ext h')) Q
  have h2 : #{t ∈ (A ×ˢ A) ×ˢ (B ×ˢ B) | t.1.1 ≠ t.1.2 ∧ t.1.1 + t.1.2 < t.2.1 + t.2.2 ∧
      t.1.1 ^ 2 + t.2.1 ^ 2 - 2 * s * t.1.1 * t.2.1 =
        t.1.2 ^ 2 + t.2.2 ^ 2 - 2 * s * t.1.2 * t.2.2} ≤
      ∑ k : K, #{x ∈ Q | x ∈ Set.range (distanceHyperbola s k.1)} := by
    set F := (A ×ˢ A) ×ˢ (B ×ˢ B) |>.filter fun t => t.1.1 ≠ t.1.2 ∧
      t.1.1 + t.1.2 < t.2.1 + t.2.2 ∧ t.1.1 ^ 2 + t.2.1 ^ 2 - 2 * s * t.1.1 * t.2.1 =
        t.1.2 ^ 2 + t.2.2 ^ 2 - 2 * s * t.1.2 * t.2.2 with hF
    rw [sum_coe_sort K fun k => #{x ∈ Q | x ∈ Set.range (distanceHyperbola s k)},
      card_eq_sum_card_fiberwise (f := Prod.fst) (t := K)]
    · refine sum_le_sum fun k hk => ?_
      refine card_le_card_of_injOn (fun t => g t.2) (fun t ht => ?_) fun t ht t' ht' h => ?_
      · obtain ⟨htF, rfl⟩ := mem_filter.1 (mem_coe.1 ht)
        obtain ⟨htP, -, h3, h4⟩ := mem_filter.1 htF
        refine mem_coe.2 (mem_filter.2 ⟨mem_image_of_mem g (mem_product.1 htP).2, ?_⟩)
        rw [mem_range_distanceHyperbola_iff hs (hKpos ⟨_, hk⟩)]
        refine ⟨h3, ?_⟩
        simp only [g]
        linear_combination h4
      · exact Prod.ext ((mem_filter.1 (mem_coe.1 ht)).2.trans
          (mem_filter.1 (mem_coe.1 ht')).2.symm) (hg h)
    · intro t ht
      obtain ⟨ht, h3, -⟩ := mem_filter.1 (mem_coe.1 ht)
      exact mem_coe.2 (mem_filter.2 ⟨(mem_product.1 ht).1, h3⟩)
  have hQc : (#Q : ℝ) = #B ^ 2 := by
    rw [hQ, card_image_of_injective _ hg, card_product]
    push_cast
    ring
  have hKc : (Fintype.card K : ℝ) ≤ #A ^ 2 := by
    rw [Fintype.card_coe]
    have := card_filter_le (A ×ˢ A) fun k => k.1 ≠ k.2
    rw [card_product] at this
    exact_mod_cast this.trans_eq (sq _).symm
  refine (Nat.cast_le.2 h2).trans (h1.trans ?_)
  rw [hQc]
  have h3 : (#B : ℝ) ^ 2 * Fintype.card K ≤ (#A * #B : ℝ) ^ 2 := by
    rw [mul_pow, mul_comm ((#A : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left hKc (by positivity)
  gcongr

/-- Quadruples with equal distances. -/
theorem card_equal_distances_le (hs0 : s ≠ 0) (hs : |s| < 1) (A B : Finset ℝ)
    (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b) :
    (#{t ∈ (A ×ˢ B) ×ˢ (A ×ˢ B) | t.1.1 ^ 2 + t.1.2 ^ 2 - 2 * s * t.1.1 * t.1.2 =
        t.2.1 ^ 2 + t.2.2 ^ 2 - 2 * s * t.2.1 * t.2.2} : ℝ) ≤
      7 * ((#A * #B : ℝ) ^ 2) ^ (2 / 3 : ℝ) + 6 * #A ^ 2 + 6 * #B ^ 2 := by
  classical
  set F := fun (A B : Finset ℝ) => (A ×ˢ A) ×ˢ (B ×ˢ B) |>.filter fun t => t.1.1 ≠ t.1.2 ∧
      t.1.1 + t.1.2 < t.2.1 + t.2.2 ∧ t.1.1 ^ 2 + t.2.1 ^ 2 - 2 * s * t.1.1 * t.2.1 =
        t.1.2 ^ 2 + t.2.2 ^ 2 - 2 * s * t.1.2 * t.2.2 with hF
  have h1 : (#(F A B) : ℝ) ≤ _ := card_filter_lt_le hs0 hs A B hA
  have h2 : (#(F B A) : ℝ) ≤ _ := card_filter_lt_le hs0 hs B A hB
  set E := (A ×ˢ B) ×ˢ (A ×ˢ B) |>.filter fun t => t.1.1 ^ 2 + t.1.2 ^ 2 - 2 * s * t.1.1 * t.1.2 =
        t.2.1 ^ 2 + t.2.2 ^ 2 - 2 * s * t.2.1 * t.2.2 with hE
  have hsub : E ⊆ (F A B).image (fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))) ∪
      (F B A).image (fun t => ((t.2.1, t.1.1), (t.2.2, t.1.2))) ∪
      (A ×ˢ B).image (fun x => (x, x)) ∪ (A ×ˢ B).image (fun x => (x, (x.2, x.1))) := by
    rintro ⟨⟨a, p⟩, ⟨b, q⟩⟩ ht
    obtain ⟨ht, h⟩ := mem_filter.1 ht
    simp only [mem_product] at ht h
    obtain ⟨⟨ha, hp⟩, hb, hq⟩ := ht
    have hs1 := (abs_lt.1 hs).2
    have ha0 := hA a ha
    have hb0 := hA b hb
    have hp0 := hB p hp
    have hq0 := hB q hq
    simp only [mem_union]
    rcases lt_trichotomy (a + b) (p + q) with hlt | heq | hlt
    · by_cases hab : a = b
      · subst hab
        have h3 : (p - q) * (p + q - 2 * s * a) = 0 := by linear_combination h
        have h4 : p = q := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (by nlinarith))
        subst h4
        exact Or.inl (Or.inr (mem_image.2 ⟨(a, p), mem_product.2 ⟨ha, hp⟩, rfl⟩))
      · exact Or.inl (Or.inl (Or.inl (mem_image.2 ⟨((a, b), (p, q)), mem_filter.2
          ⟨by simp [ha, hb, hp, hq], hab, hlt, h⟩, rfl⟩)))
    · have h3 : (p + q) * ((1 - s) * (p - b)) = 0 := by
        obtain rfl : a = p + q - b := by linarith
        linear_combination h / 2
      have h4 : p = b := by
        have h5 := (mul_eq_zero.1 h3).resolve_left (by positivity)
        exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (by linarith))
      obtain rfl : q = a := by linarith
      subst h4
      exact Or.inr (mem_image.2 ⟨(q, p), mem_product.2 ⟨ha, hp⟩, rfl⟩)
    · by_cases hpq : p = q
      · subst hpq
        have h3 : (a - b) * (a + b - 2 * s * p) = 0 := by linear_combination h
        have h4 : a = b := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (by nlinarith))
        subst h4
        exact Or.inl (Or.inr (mem_image.2 ⟨(a, p), mem_product.2 ⟨ha, hp⟩, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr (mem_image.2 ⟨((p, q), (a, b)), mem_filter.2
          ⟨by simp [ha, hb, hp, hq], hpq, hlt, by linear_combination h⟩, rfl⟩)))
  have h3 : #E ≤ #(F A B) + #(F B A) + #A * #B + #A * #B := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add
      ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
        (add_le_add card_image_le card_image_le)) ?_)) ?_)) <;>
      exact card_image_le.trans_eq (card_product _ _)
  have h3' : (#E : ℝ) ≤ #(F A B) + #(F B A) + #A * #B + #A * #B := by exact_mod_cast h3
  have h4 : (2 : ℝ) ^ (5 / 3 : ℝ) ≤ 7 / 2 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  rw [mul_comm (#B : ℝ)] at h2
  have h5 : 0 ≤ ((#A * #B : ℝ) ^ 2) ^ (2 / 3 : ℝ) := by positivity
  have h6 := mul_le_mul_of_nonneg_right h4 h5
  nlinarith [sq_nonneg ((#A : ℝ) - #B)]

/-! ### Points given by their distances from the intersection point -/

/-- The least of the three numbers in the theorem. -/
def distanceBound (n m : ℕ) : ℝ :=
  min ((n : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ)) (min ((n : ℝ) ^ 2) ((m : ℝ) ^ 2))

/-- The squares of the distances, for points on two lines with the cosine `s` of the angle between
them, given by their signed distances from the intersection point. -/
def sqDistances (s : ℝ) (A B : Finset ℝ) : Finset ℝ :=
  (A ×ˢ B).image fun x => x.1 ^ 2 + x.2 ^ 2 - 2 * s * x.1 * x.2

/-- The theorem for points on one side of the intersection point on each of the lines. -/
theorem distanceBound_le_of_pos (hs0 : s ≠ 0) (hs : |s| < 1) (A B : Finset ℝ)
    (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b) :
    distanceBound #A #B ≤ 19 * #(sqDistances s A B) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAn
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by simp))
  rcases B.eq_empty_or_nonempty with rfl | hBn
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by simp))
  have hn : (0 : ℝ) < #A := by exact_mod_cast hAn.card_pos
  have hm : (0 : ℝ) < #B := by exact_mod_cast hBn.card_pos
  set f : ℝ × ℝ → ℝ := fun x => x.1 ^ 2 + x.2 ^ 2 - 2 * s * x.1 * x.2 with hf
  set S := A ×ˢ B with hS
  set D := sqDistances s A B with hD
  set E := (S ×ˢ S).filter fun t => f t.1 = f t.2 with hE
  have hE1 : (#E : ℝ) ≤ 7 * ((#A * #B : ℝ) ^ 2) ^ (2 / 3 : ℝ) + 6 * #A ^ 2 + 6 * #B ^ 2 :=
    card_equal_distances_le hs0 hs A B hA hB
  -- the inequality of Cauchy and Schwarz
  have hCS : (#A * #B) ^ 2 ≤ #D * #E := by
    have h1 : #S = ∑ d ∈ D, #{x ∈ S | f x = d} :=
      card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem f hx
    have h2 : #E = ∑ d ∈ D, #{x ∈ S | f x = d} ^ 2 := by
      rw [card_eq_sum_card_fiberwise (f := fun t => f t.1) (t := D)
        fun t ht => mem_image_of_mem f (mem_product.1 (mem_filter.1 ht).1).1]
      refine sum_congr rfl fun d _ => ?_
      rw [sq, ← card_product]
      congr 1
      ext t
      simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩
        exact ⟨⟨h3, h6⟩, h4, h5 ▸ h6⟩
      · rintro ⟨⟨h3, h6⟩, h4, h5⟩
        exact ⟨⟨⟨h3, h4⟩, h6.trans h5.symm⟩, h6⟩
    rw [← card_product, ← hS, h2, h1]
    exact sq_sum_le_card_mul_sum_sq
  have hCS' : (#A * #B : ℝ) ^ 2 ≤ #D * #E := by exact_mod_cast hCS
  -- the powers in terms of `y = (n m)^(2/3)`
  set μ := distanceBound #A #B with hμ
  have hμ1 : μ ≤ (#A : ℝ) ^ (2 / 3 : ℝ) * (#B : ℝ) ^ (2 / 3 : ℝ) := min_le_left _ _
  have hμ2 : μ ≤ (#A : ℝ) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hμ3 : μ ≤ (#B : ℝ) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  rw [← Real.mul_rpow hn.le hm.le] at hμ1
  have hN : (0 : ℝ) < #A * #B := mul_pos hn hm
  have hy2 : ((#A * #B : ℝ) ^ 2) ^ (2 / 3 : ℝ) = ((#A * #B : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_mul hN.le]
    norm_num
  have hy3 : ((#A * #B : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (#A * #B : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  rw [hy2] at hE1
  have hμ0 : 0 ≤ μ := le_min (by positivity) (le_min (by positivity) (by positivity))
  set y := (#A * #B : ℝ) ^ (2 / 3 : ℝ) with hy
  have h1 : #E * μ ≤ 19 * (#A * #B : ℝ) ^ 2 := by
    calc #E * μ ≤ (7 * y ^ 2 + 6 * #A ^ 2 + 6 * #B ^ 2) * μ := by gcongr
      _ = 7 * (y ^ 2 * μ) + 6 * (#A ^ 2 * μ) + 6 * (#B ^ 2 * μ) := by ring
      _ ≤ 7 * (y ^ 2 * y) + 6 * (#A ^ 2 * #B ^ 2) + 6 * (#B ^ 2 * #A ^ 2) := by gcongr
      _ = 7 * y ^ 3 + 12 * (#A * #B : ℝ) ^ 2 := by ring
      _ = 19 * (#A * #B : ℝ) ^ 2 := by rw [hy3]; ring
  have h2 : (#A * #B : ℝ) ^ 2 * μ ≤ (#A * #B : ℝ) ^ 2 * (19 * #D) := by
    calc (#A * #B : ℝ) ^ 2 * μ ≤ #D * #E * μ := by gcongr
      _ = #D * (#E * μ) := by ring
      _ ≤ #D * (19 * (#A * #B : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- One of the two sides of the origin contains at least a third of the points. -/
theorem exists_side (A : Finset ℝ) (hA : 2 ≤ #A) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∃ A' : Finset ℝ, (∀ a ∈ A', 0 < a ∧ σ * a ∈ A) ∧ #A ≤ 3 * #A' := by
  classical
  have h1 : #A ≤ #{a ∈ A | 0 < a} + #{a ∈ A | a < 0} + 1 := by
    have h2 : A ⊆ (A.filter fun a => 0 < a) ∪ (A.filter fun a => a < 0) ∪ {0} := by
      intro a ha
      rcases lt_trichotomy a 0 with h | h | h <;> simp [ha, h]
    refine (card_le_card h2).trans ((card_union_le _ _).trans ?_)
    rw [card_singleton]
    exact Nat.add_le_add_right (card_union_le _ _) 1
  rcases le_total #{a ∈ A | a < 0} #{a ∈ A | 0 < a} with h2 | h2
  · refine ⟨1, by norm_num, {a ∈ A | 0 < a}, fun a ha => ?_, by omega⟩
    rw [one_mul]
    exact (mem_filter.1 ha).symm
  · refine ⟨-1, by norm_num, {a ∈ A | a < 0}.image (-·), fun a ha => ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
      have h3 := mem_filter.1 hb
      exact ⟨by linarith [h3.2], by simpa using h3.1⟩
    · rw [card_image_of_injective _ neg_injective]
      omega

/-- The theorem for points given by their signed distances from the intersection point. -/
theorem distanceBound_le (hs0 : s ≠ 0) (hs : |s| < 1) (A B : Finset ℝ) :
    distanceBound #A #B ≤ 171 * #(sqDistances s A B) := by
  classical
  have h1 : distanceBound #A #B ≤ (#A : ℝ) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : distanceBound #A #B ≤ (#B : ℝ) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  rcases A.eq_empty_or_nonempty with rfl | hAn
  · exact h1.trans (by simp)
  rcases B.eq_empty_or_nonempty with rfl | hBn
  · exact h2.trans (by simp)
  have hD : (1 : ℝ) ≤ #(sqDistances s A B) := by
    exact_mod_cast ((hAn.product hBn).image _).card_pos
  by_cases hA : #A ≤ 1
  · have : (#A : ℝ) ≤ 1 := by exact_mod_cast hA
    nlinarith [Nat.cast_nonneg (α := ℝ) #A]
  by_cases hB : #B ≤ 1
  · have : (#B : ℝ) ≤ 1 := by exact_mod_cast hB
    nlinarith [Nat.cast_nonneg (α := ℝ) #B]
  obtain ⟨σ, hσ, A', hA', hAc⟩ := exists_side A (by omega)
  obtain ⟨τ, hτ, B', hB', hBc⟩ := exists_side B (by omega)
  have hστ : |σ * τ * s| = |s| := by
    rw [abs_mul, abs_mul, (abs_eq zero_le_one).2 (sq_eq_one_iff.1 hσ),
      (abs_eq zero_le_one).2 (sq_eq_one_iff.1 hτ), one_mul, one_mul]
  have h3 := distanceBound_le_of_pos (s := σ * τ * s)
    (abs_ne_zero.1 (by rw [hστ]; exact abs_ne_zero.2 hs0)) (hστ ▸ hs) A' B'
    (fun a ha => (hA' a ha).1) fun b hb => (hB' b hb).1
  have h4 : sqDistances (σ * τ * s) A' B' ⊆ sqDistances s A B := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
    have hx := mem_product.1 hx
    refine mem_image.2 ⟨(σ * x.1, τ * x.2), mem_product.2 ⟨(hA' _ hx.1).2, (hB' _ hx.2).2⟩, ?_⟩
    simp only
    linear_combination x.1 ^ 2 * hσ + x.2 ^ 2 * hτ
  have h5 : (#(sqDistances (σ * τ * s) A' B') : ℝ) ≤ #(sqDistances s A B) := by
    exact_mod_cast card_le_card h4
  have hAr : (#A : ℝ) ≤ 3 * #A' := by exact_mod_cast hAc
  have hBr : (#B : ℝ) ≤ 3 * #B' := by exact_mod_cast hBc
  have h6 : distanceBound #A #B ≤ 9 * distanceBound #A' #B' := by
    rw [distanceBound, distanceBound, mul_min_of_nonneg _ _ (by norm_num),
      mul_min_of_nonneg _ _ (by norm_num)]
    have h7 : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 3 * y → x ^ (2 / 3 : ℝ) ≤ 3 * y ^ (2 / 3 : ℝ) := by
      intro x y hx hxy
      have hy : 0 ≤ y := by linarith
      refine (Real.rpow_le_rpow hx hxy (by norm_num)).trans ?_
      rw [Real.mul_rpow (by norm_num) hy]
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq
        (Real.rpow_one 3)
    refine min_le_min ?_ (min_le_min ?_ ?_)
    · refine (mul_le_mul (h7 (Nat.cast_nonneg _) hAr) (h7 (Nat.cast_nonneg _) hBr)
        (by positivity) (by positivity)).trans_eq ?_
      ring
    · nlinarith [Nat.cast_nonneg (α := ℝ) #A]
    · nlinarith [Nat.cast_nonneg (α := ℝ) #B]
  linarith

/-! ### Two lines in the plane -/

/-- The distances between the points of `P₁` and the points of `P₂`. -/
def distancesBetween (P₁ P₂ : Finset (EuclideanSpace ℝ (Fin 2))) : Finset ℝ :=
  (P₁ ×ˢ P₂).image fun x => dist x.1 x.2

/-- A line has a unit direction vector. -/
theorem exists_unit_direction {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : finrank ℝ ℓ.direction = 1) : ∃ d : EuclideanSpace ℝ (Fin 2), ‖d‖ = 1 ∧
      ℓ.direction = ℝ ∙ d := by
  obtain ⟨⟨d, hd⟩, hd0, h1⟩ := finrank_eq_one_iff'.1 h
  have hd0' : d ≠ 0 := fun h => hd0 (Subtype.ext h)
  have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd0'
  refine ⟨‖d‖⁻¹ • d, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn], ?_⟩
  rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 (inv_ne_zero hn))]
  refine le_antisymm (fun w hw => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hd)
  obtain ⟨c, hc⟩ := h1 ⟨w, hw⟩
  exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩

/-- The trivial lower bound: `n` points on a line have at least `n / 2` distinct distances from a
nonempty set, since a circle meets a line in at most two points. -/
theorem card_le_two_mul_card_distancesBetween {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hℓ : finrank ℝ ℓ.direction = 1) {P₁ P₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP₁ : (P₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ) (hP₂ : P₂.Nonempty) :
    #P₁ ≤ 2 * #(distancesBetween P₁ P₂) := by
  classical
  obtain ⟨p, hp⟩ := hP₂
  obtain ⟨d, hd, hdir⟩ := exists_unit_direction hℓ
  have h1 : #P₁ ≤ 2 * #(P₁.image fun x => dist x p) := by
    refine card_le_mul_card_image _ 2 fun r hr => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hr
    refine (card_le_card (t := {x, x - (2 * ⟪x - p, d⟫) • d}) fun y hy => ?_).trans card_le_two
    obtain ⟨hy, hyx⟩ := mem_filter.1 hy
    have h2 : y - x ∈ ℓ.direction := AffineSubspace.vsub_mem_direction (hP₁ hy) (hP₁ hx)
    rw [hdir] at h2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h2
    have h3 : ‖(x - p) + c • d‖ ^ 2 = ‖x - p‖ ^ 2 := by
      rw [hc, show x - p + (y - x) = y - p by abel, ← dist_eq_norm, ← dist_eq_norm, hyx]
    rw [norm_add_sq_real, inner_smul_right, norm_smul, hd, mul_one, Real.norm_eq_abs, sq_abs] at h3
    have h4 : c * (c + 2 * ⟪x - p, d⟫) = 0 := by linear_combination h3
    rw [mem_insert, mem_singleton]
    rcases mul_eq_zero.1 h4 with h5 | h5
    · refine Or.inl (sub_eq_zero.1 ?_)
      rw [← hc, h5, zero_smul]
    · refine Or.inr ?_
      rw [show y = x + (y - x) by abel, ← hc, eq_neg_of_add_eq_zero_left h5]
      module
  refine h1.trans (Nat.mul_le_mul_left 2 (card_le_card fun r hr => ?_))
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hr
  exact mem_image.2 ⟨(x, p), mem_product.2 ⟨hx, hp⟩, rfl⟩

/-- **Distinct distances between two lines** (M. Sharir, A. Sheffer, J. Solymosi, *Distinct
distances on two lines*, arXiv:1302.3081, Theorem 1.1). There is a constant `c > 0` with the
following property. Let `P₁` and `P₂` be sets of `n` and `m` points in the plane, let `P₁` lie on a
line `ℓ₁` and `P₂` on a line `ℓ₂`, and let these lines be neither parallel nor orthogonal. Then the
number of distinct distances between the points of `P₁` and `P₂` is at least
`c · min (n^(2/3) m^(2/3)) (min n² m²)`. One can take `c = 1 / 171`. -/
theorem min_le_card_distances_two_lines : ∃ c : ℝ, 0 < c ∧
    ∀ (ℓ₁ ℓ₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
      (P₁ P₂ : Finset (EuclideanSpace ℝ (Fin 2))),
      finrank ℝ ℓ₁.direction = 1 → finrank ℝ ℓ₂.direction = 1 → ¬ ℓ₁.Parallel ℓ₂ →
      ¬ ℓ₁.direction ⟂ ℓ₂.direction → (P₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ₁ →
      (P₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ₂ →
      c * min ((#P₁ : ℝ) ^ (2 / 3 : ℝ) * (#P₂ : ℝ) ^ (2 / 3 : ℝ))
        (min ((#P₁ : ℝ) ^ 2) ((#P₂ : ℝ) ^ 2)) ≤ #(distancesBetween P₁ P₂) := by
  classical
  refine ⟨1 / 171, by norm_num, fun ℓ₁ ℓ₂ P₁ P₂ h1 h2 hpar hort hP₁ hP₂ => ?_⟩
  obtain ⟨d₁, hd₁, hℓ₁⟩ := exists_unit_direction h1
  obtain ⟨d₂, hd₂, hℓ₂⟩ := exists_unit_direction h2
  have hne : ∀ {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}, finrank ℝ ℓ.direction = 1 →
      (ℓ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    intro ℓ h
    refine (AffineSubspace.nonempty_iff_ne_bot ℓ).2 ?_
    rintro rfl
    rw [AffineSubspace.direction_bot, finrank_bot] at h
    exact zero_ne_one h
  have hdir : ℓ₁.direction ≠ ℓ₂.direction := fun h =>
    hpar (AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.2
      ⟨h, iff_of_false ((AffineSubspace.nonempty_iff_ne_bot ℓ₁).1 (hne h1))
        ((AffineSubspace.nonempty_iff_ne_bot ℓ₂).1 (hne h2))⟩)
  -- the cosine of the angle
  have hs0 : ⟪d₁, d₂⟫ ≠ 0 := by
    intro h
    refine hort ?_
    rw [hℓ₁, hℓ₂, Submodule.isOrtho_span]
    rintro _ rfl _ rfl
    exact h
  have hd0 : ∀ {d : EuclideanSpace ℝ (Fin 2)}, ‖d‖ = 1 → d ≠ 0 := fun h =>
    norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)
  have hs : |⟪d₁, d₂⟫| < 1 := by
    have h3 := abs_real_inner_le_norm d₁ d₂
    rw [hd₁, hd₂, mul_one] at h3
    refine lt_of_le_of_ne h3 fun h4 => hdir ?_
    obtain ⟨-, r, hr, h5⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff d₁ d₂).1
      (by rw [hd₁, hd₂, mul_one, div_one, h4])
    rw [hℓ₁, hℓ₂, h5, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 hr)]
  -- the intersection point
  have hsup : ℓ₁.direction ⊔ ℓ₂.direction = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [finrank_euclideanSpace_fin]
    have h3 : ℓ₁.direction < ℓ₁.direction ⊔ ℓ₂.direction := by
      refine lt_of_le_of_ne le_sup_left fun h4 => hdir ?_
      have h5 : ℓ₂.direction ≤ ℓ₁.direction := h4 ▸ le_sup_right
      exact (Submodule.eq_of_le_of_finrank_eq h5 (h2.trans h1.symm)).symm
    have := Submodule.finrank_lt_finrank_of_lt h3
    omega
  obtain ⟨o, ho₁, ho₂⟩ := AffineSubspace.inter_nonempty_of_nonempty_of_sup_direction_eq_top
    (hne h1) (hne h2) hsup
  have hcoord : ∀ {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} {d : EuclideanSpace ℝ (Fin 2)}
      {P : Finset (EuclideanSpace ℝ (Fin 2))}, ‖d‖ = 1 → ℓ.direction = ℝ ∙ d → o ∈ ℓ →
      (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ →
      ∃ A : Finset ℝ, P = A.image fun a => o + a • d := by
    intro ℓ d P hd hℓ ho hP
    refine ⟨P.image fun x => ⟪d, x - o⟫, ?_⟩
    rw [image_image]
    refine (image_id (s := P)).symm.trans (image_congr fun x hx => ?_)
    have h3 : x - o ∈ ℓ.direction := AffineSubspace.vsub_mem_direction (hP hx) ho
    rw [hℓ] at h3
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h3
    simp only [id, Function.comp]
    rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq, hd, one_pow, mul_one, hc]
    abel
  obtain ⟨A, rfl⟩ := hcoord hd₁ hℓ₁ ho₁ hP₁
  obtain ⟨B, rfl⟩ := hcoord hd₂ hℓ₂ ho₂ hP₂
  have hinj : ∀ {d : EuclideanSpace ℝ (Fin 2)}, ‖d‖ = 1 →
      Function.Injective fun a : ℝ => o + a • d := fun hd a b h =>
    smul_left_injective ℝ (hd0 hd) (add_left_cancel h)
  rw [card_image_of_injective _ (hinj hd₁), card_image_of_injective _ (hinj hd₂)]
  have h3 := distanceBound_le hs0 hs A B
  have h4 : #(sqDistances ⟪d₁, d₂⟫ A B) ≤ #(distancesBetween (A.image fun a => o + a • d₁)
      (B.image fun a => o + a • d₂)) := by
    refine (card_le_card ?_).trans (card_image_le (f := fun x : ℝ => x ^ 2))
    intro x hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 hx
    obtain ⟨ha, hb⟩ := mem_product.1 hab
    refine mem_image.2 ⟨dist (o + a • d₁) (o + b • d₂), mem_image.2 ⟨(_, _),
      mem_product.2 ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb⟩, rfl⟩, ?_⟩
    rw [dist_add_left, dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul, hd₁, hd₂,
      inner_smul_left, inner_smul_right, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, RCLike.conj_to_real]
    ring
  have h4' : (#(sqDistances ⟪d₁, d₂⟫ A B) : ℝ) ≤ #(distancesBetween (A.image fun a => o + a • d₁)
      (B.image fun a => o + a • d₂)) := by exact_mod_cast h4
  rw [distanceBound] at h3
  linarith

/-- **The balanced case** (M. Sharir, A. Sheffer, J. Solymosi, *Distinct distances on two lines*,
arXiv:1302.3081, Corollary 1.2). There is a constant `c > 0` such that for all sets `P₁` and `P₂` of
`m` points on two lines of the plane that are neither parallel nor orthogonal there are at least
`c · m^(4/3)` distinct distances between the points of `P₁` and `P₂`. -/
theorem rpow_le_card_distances_two_lines : ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (ℓ₁ ℓ₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
      (P₁ P₂ : Finset (EuclideanSpace ℝ (Fin 2))), #P₁ = m → #P₂ = m →
      finrank ℝ ℓ₁.direction = 1 → finrank ℝ ℓ₂.direction = 1 → ¬ ℓ₁.Parallel ℓ₂ →
      ¬ ℓ₁.direction ⟂ ℓ₂.direction → (P₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ₁ →
      (P₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ₂ →
      c * (m : ℝ) ^ (4 / 3 : ℝ) ≤ #(distancesBetween P₁ P₂) := by
  obtain ⟨c, hc, h⟩ := min_le_card_distances_two_lines
  refine ⟨c, hc, fun m ℓ₁ ℓ₂ P₁ P₂ hP₁ hP₂ h1 h2 h3 h4 h5 h6 => ?_⟩
  have h7 := h ℓ₁ ℓ₂ P₁ P₂ h1 h2 h3 h4 h5 h6
  rw [hP₁, hP₂, min_self] at h7
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
    exact Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h8 : (m : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) = (m : ℝ) ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_add hm0]
    norm_num
  have h9 : (m : ℝ) ^ (4 / 3 : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  rwa [h8, min_eq_left h9] at h7

/-! ### Parallel and orthogonal lines -/

/-- The line through `o` with the direction vector `d` has dimension one. -/
theorem finrank_direction_mk' {d : EuclideanSpace ℝ (Fin 2)} (hd : d ≠ 0)
    (o : EuclideanSpace ℝ (Fin 2)) : finrank ℝ (AffineSubspace.mk' o (ℝ ∙ d)).direction = 1 := by
  rw [AffineSubspace.direction_mk', finrank_span_singleton hd]

/-- **Parallel lines.** There are two parallel lines in the plane and for every `m` sets of `m`
points on them with at most `m` distinct distances. So the condition that the lines are not parallel
cannot be omitted in `min_le_card_distances_two_lines`. -/
theorem card_distances_parallel_le : ∃ ℓ₁ ℓ₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
    finrank ℝ ℓ₁.direction = 1 ∧ finrank ℝ ℓ₂.direction = 1 ∧ ℓ₁.Parallel ℓ₂ ∧ ℓ₁ ≠ ℓ₂ ∧
      ∀ m : ℕ, ∃ P₁ P₂ : Finset (EuclideanSpace ℝ (Fin 2)), #P₁ = m ∧ #P₂ = m ∧
        (P₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ₁ ∧
        (P₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ₂ ∧ #(distancesBetween P₁ P₂) ≤ m := by
  classical
  have hd : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => by
    have := congrFun (congrArg WithLp.ofLp h) 0
    simp at this
  have hmem : ∀ (y t : ℝ), !₂[t, y] ∈ AffineSubspace.mk' (!₂[0, y] : EuclideanSpace ℝ (Fin 2))
      (ℝ ∙ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) := by
    intro y t
    rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
    refine ⟨t, ?_⟩
    ext i
    fin_cases i <;> simp
  have hinj : ∀ y : ℝ, Function.Injective
      fun i : ℕ => (!₂[(i : ℝ), y] : EuclideanSpace ℝ (Fin 2)) := by
    intro y i j h
    have := congrFun (congrArg WithLp.ofLp h) 0
    simpa using this
  refine ⟨_, _, finrank_direction_mk' hd !₂[0, 0], finrank_direction_mk' hd !₂[0, 1], ?_, ?_,
    fun m => ⟨(range m).image fun i : ℕ => !₂[(i : ℝ), 0],
      (range m).image fun i : ℕ => !₂[(i : ℝ), 1], ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot,
      AffineSubspace.direction_mk', AffineSubspace.direction_mk']
    exact ⟨rfl, iff_of_false ((AffineSubspace.nonempty_iff_ne_bot _).1 ⟨_, hmem 0 0⟩)
      ((AffineSubspace.nonempty_iff_ne_bot _).1 ⟨_, hmem 1 0⟩)⟩
  · intro h
    have h1 := hmem 1 0
    rw [← h, AffineSubspace.mem_mk', Submodule.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    have := congrFun (congrArg WithLp.ofLp hc) 1
    simp at this
  · rw [card_image_of_injective _ (hinj 0), card_range]
  · rw [card_image_of_injective _ (hinj 1), card_range]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact hmem 0 i
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact hmem 1 i
  · have h1 : distancesBetween ((range m).image fun i : ℕ => !₂[(i : ℝ), 0])
        ((range m).image fun i : ℕ => !₂[(i : ℝ), 1]) ⊆
        (range m).image fun k : ℕ => √((k : ℝ) ^ 2 + 1) := by
      intro x hx
      obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hx
      obtain ⟨hp, hq⟩ := mem_product.1 hpq
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
      rw [mem_range] at hi hj
      refine mem_image.2 ⟨((i : ℤ) - j).natAbs, mem_range.2 (by omega), ?_⟩
      have h2 : ((((i : ℤ) - j).natAbs : ℕ) : ℝ) ^ 2 = ((i : ℝ) - j) ^ 2 := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
        push_cast
        ring
      rw [h2, EuclideanSpace.dist_eq]
      simp [Real.dist_eq, sq_abs]
    exact (card_le_card h1).trans (card_image_le.trans_eq (card_range m))

/-- **Orthogonal lines.** There are two orthogonal lines in the plane and for every `m` sets of `m`
points on them with at most `2 m` distinct distances. So the condition that the lines are not
orthogonal cannot be omitted in `min_le_card_distances_two_lines`. -/
theorem card_distances_orthogonal_le : ∃ ℓ₁ ℓ₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
    finrank ℝ ℓ₁.direction = 1 ∧ finrank ℝ ℓ₂.direction = 1 ∧ ℓ₁.direction ⟂ ℓ₂.direction ∧
      ∀ m : ℕ, ∃ P₁ P₂ : Finset (EuclideanSpace ℝ (Fin 2)), #P₁ = m ∧ #P₂ = m ∧
        (P₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ₁ ∧
        (P₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ₂ ∧ #(distancesBetween P₁ P₂) ≤ 2 * m := by
  classical
  have hd : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => by
    have := congrFun (congrArg WithLp.ofLp h) 0
    simp at this
  have hd' : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => by
    have := congrFun (congrArg WithLp.ofLp h) 1
    simp at this
  have hinj : Function.Injective fun i : ℕ => (!₂[√i, 0] : EuclideanSpace ℝ (Fin 2)) := by
    intro i j h
    have := congrFun (congrArg WithLp.ofLp h) 0
    simpa [Real.sqrt_inj] using this
  have hinj' : Function.Injective fun i : ℕ => (!₂[0, √i] : EuclideanSpace ℝ (Fin 2)) := by
    intro i j h
    have := congrFun (congrArg WithLp.ofLp h) 1
    simpa [Real.sqrt_inj] using this
  refine ⟨_, _, finrank_direction_mk' hd 0, finrank_direction_mk' hd' 0, ?_,
    fun m => ⟨(range m).image fun i : ℕ => !₂[√i, 0],
      (range m).image fun i : ℕ => !₂[0, √i], ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [AffineSubspace.direction_mk', AffineSubspace.direction_mk', Submodule.isOrtho_span]
    rintro _ rfl _ rfl
    simp [PiLp.inner_apply]
  · rw [card_image_of_injective _ hinj, card_range]
  · rw [card_image_of_injective _ hinj', card_range]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
    refine ⟨√i, ?_⟩
    ext j
    fin_cases j <;> simp
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
    refine ⟨√i, ?_⟩
    ext j
    fin_cases j <;> simp
  · have h1 : distancesBetween ((range m).image fun i : ℕ => !₂[√i, 0])
        ((range m).image fun i : ℕ => !₂[0, √i]) ⊆ (range (2 * m)).image fun k : ℕ => √k := by
      intro x hx
      obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hx
      obtain ⟨hp, hq⟩ := mem_product.1 hpq
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
      rw [mem_range] at hi hj
      refine mem_image.2 ⟨i + j, mem_range.2 (by omega), ?_⟩
      rw [EuclideanSpace.dist_eq]
      simp [Real.dist_eq, sq_abs]
    exact (card_le_card h1).trans (card_image_le.trans_eq (card_range _))

end TopComb.Incidences
