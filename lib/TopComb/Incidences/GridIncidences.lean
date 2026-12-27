module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import TopComb.Incidences.MaximumIncidences

@[expose] public section

/-!
# Many incidences between the points of a grid and lines or graphs of polynomials

* `TopComb.Incidences.maxPolynomialIncidences k m n`: the largest number of incidences between `m`
  points in the plane and `n` graphs of polynomials of degree less than `k`.
* `TopComb.Incidences.mul_le_maxPolynomialIncidences`: the example of a `t × H` grid. If the
  polynomials with natural coefficients `a ℓ < A ℓ` have values less than `H` at `0, …, t - 1`, then
  each of their graphs contains `t` points of the grid.
* `TopComb.Incidences.rpow_mul_rpow_le_maxPolynomialIncidences`: for `k ≥ 2` and `n ≥ m^((k-1)/2)`
  there are at least `m^(2/(k+1)) n^(1-2/(k(k+1))) / (4 k)` incidences.
* `TopComb.Incidences.four_mul_pow_four_le_maxIncidences`: `I(n, n) ≥ 4 k⁴` for `n = 4 k³`, where
  `I(m, n)` is the largest number of incidences between `m` points and `n` lines.
* `TopComb.Incidences.rpow_mul_rpow_le_maxIncidences`: `I(m, n) ≥ m^(2/3) n^(2/3) / 8` for all
  `m, n`, so that the theorem of Szemerédi and Trotter is tight up to the constant
  (`TopComb.Incidences.add_le_ten_mul_maxIncidences`,
  `TopComb.Incidences.maxIncidences_le_four_mul`).

## References

* G. Elekes, *Sums versus products in number theory, algebra and Erdős geometry*, in: Paul Erdős
  and his Mathematics II, Bolyai Society Mathematical Studies 11, 2002, 241–290.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 4.2.
-/

noncomputable section

open Finset Module Polynomial

namespace TopComb.Incidences

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Graphs of polynomials -/

/-- **The largest number of incidences between `m` points in the plane and `n` graphs of polynomials
of degree less than `k`.** -/
def maxPolynomialIncidences (k m n : ℕ) : ℕ :=
  maxIncidencesOf (fun (p : ℝ²) (f : ℝ[X]) => p 1 = f.eval (p 0)) {f | f.degree < k} m n

variable {k m n : ℕ}

theorem infinite_setOf_degree_lt (hk : 1 ≤ k) : {f : ℝ[X] | f.degree < k}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := (C : ℝ → ℝ[X])) C_injective fun a =>
    degree_C_le.trans_lt (by exact_mod_cast hk)

/-- For `k ≥ 2` there are `n` graphs through one point: `n` is a lower bound for `m ≥ 1`. -/
theorem le_maxPolynomialIncidences (hk : 2 ≤ k) (hm : 1 ≤ m) (n : ℕ) :
    n ≤ maxPolynomialIncidences k m n := by
  classical
  let g : ℝ ↪ ℝ[X] := ⟨fun a => C a * Polynomial.X, fun a b h => by
    simpa using congrArg (fun f => f.coeff 1) h⟩
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq ℝ n
  refine le_trans (le_of_eq ?_) (card_le_maxIncidencesOf
    (fun (p : ℝ²) (f : ℝ[X]) => p 1 = f.eval (p 0)) (infinite_setOf_degree_lt (by omega))
    (P := {0}) (L := S.map g) (by simpa using hm) (by simp [hS]) ?_)
  · rw [filter_true_of_mem]
    · simp [hS]
    · rintro ⟨p, f⟩ h
      obtain ⟨hp, hf⟩ := mem_product.1 h
      obtain ⟨a, -, rfl⟩ := mem_map.1 hf
      obtain rfl := mem_singleton.1 hp
      change (0 : ℝ) = (C a * Polynomial.X).eval 0
      simp
  · intro f hf
    obtain ⟨a, -, rfl⟩ := mem_map.1 (mem_coe.1 hf)
    refine (degree_C_mul_X_le a).trans_lt ?_
    exact_mod_cast (show 1 < k from hk)

/-- **The example of a grid.** Let `t`, `H` and `A 0, …, A (k-1)` be natural numbers such that every
polynomial `∑ a ℓ x^ℓ` with natural numbers `a ℓ < A ℓ` has values less than `H` at the numbers
`0, …, t - 1`. Then the graph of each of these `∏ A ℓ` polynomials contains `t` of the `t H` points
`(i, j)`, `i < t`, `j < H`. -/
theorem mul_le_maxPolynomialIncidences (hk : 1 ≤ k) {t H : ℕ} (A : Fin k → ℕ)
    (h : ∀ i < t, ∀ a : Fin k → ℕ, (∀ ℓ, a ℓ < A ℓ) → ∑ ℓ, a ℓ * i ^ (ℓ : ℕ) < H)
    (hm : t * H ≤ m) (hn : n ≤ ∏ ℓ, A ℓ) : t * n ≤ maxPolynomialIncidences k m n := by
  classical
  let P : Finset ℝ² := (range t ×ˢ range H).image fun q => !₂[(q.1 : ℝ), (q.2 : ℝ)]
  let f (a : Fin k → ℕ) : ℝ[X] := ∑ ℓ, C (a ℓ : ℝ) * Polynomial.X ^ (ℓ : ℕ)
  have hf : Function.Injective f := fun a b hab => funext fun ℓ => by
    have h1 (a : Fin k → ℕ) : (f a).coeff ℓ = a ℓ := by
      simp [f, coeff_X_pow, Fin.val_inj]
    exact_mod_cast (h1 a).symm.trans ((congrArg (fun g => g.coeff ℓ) hab).trans (h1 b))
  obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq
    (hn.trans_eq (by simp : _ = #(Fintype.piFinset fun ℓ => range (A ℓ))))
  have hP : #P ≤ m := (card_image_le.trans_eq (by simp)).trans hm
  refine le_trans ?_ (card_le_maxIncidencesOf (fun (p : ℝ²) (f : ℝ[X]) => p 1 = f.eval (p 0))
    (infinite_setOf_degree_lt hk) hP (card_image_le (s := S) (f := f)) ?_)
  · rw [← card_range t, ← card_product]
    refine card_le_card_of_injOn (fun q => (!₂[(q.1 : ℝ), (f q.2).eval (q.1 : ℝ)], f q.2)) ?_ ?_
    · rintro ⟨i, a⟩ hq
      obtain ⟨hi, ha⟩ := mem_product.1 (mem_coe.1 hq)
      refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨?_, mem_image_of_mem f ha⟩, rfl⟩)
      refine mem_image.2 ⟨(i, ∑ ℓ, a ℓ * i ^ (ℓ : ℕ)), mem_product.2 ⟨hi, mem_range.2
        (h i (mem_range.1 hi) a fun ℓ => mem_range.1 (Fintype.mem_piFinset.1 (hS ha) ℓ))⟩, ?_⟩
      simp [f, eval_finsetSum]
    · rintro ⟨i, a⟩ - ⟨i', a'⟩ - h
      have h1 : (i : ℝ) = i' := congrArg (fun q : ℝ² × ℝ[X] => q.1 0) h
      exact Prod.ext (by exact_mod_cast h1) (hf (congrArg Prod.snd h))
  · intro g hg
    obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hg)
    exact degree_sum_fin_lt _

/-- The example of a grid with the parameter `t`: if `n (2 k t)^(1 + 2 + ⋯ + k) ≤ m^k` and
`k t^k ≤ m`, then there are at least `t n` incidences. -/
theorem mul_le_maxPolynomialIncidences_of_pow_le {t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (h1 : n * (2 * k * t) ^ (∑ ℓ : Fin k, ((ℓ : ℕ) + 1)) ≤ m ^ k) (h2 : k * t ^ k ≤ m) :
    t * n ≤ maxPolynomialIncidences k m n := by
  have hpos (ℓ : ℕ) : 0 < k * t ^ (ℓ + 1) := by positivity
  refine mul_le_maxPolynomialIncidences (H := m / t) hk (fun ℓ => m / (k * t ^ ((ℓ : ℕ) + 1)))
    (fun i hi a ha => ?_) (Nat.mul_div_le m t) ?_
  · have h3 (ℓ : Fin k) : k * (a ℓ * i ^ (ℓ : ℕ)) < m / t := by
      calc k * (a ℓ * i ^ (ℓ : ℕ)) ≤ a ℓ * (k * t ^ (ℓ : ℕ)) := by
            rw [mul_left_comm]
            gcongr
        _ < m / t := by
            have h4 := ha ℓ
            rw [pow_succ', mul_left_comm, ← Nat.div_div_eq_div_mul] at h4
            have h5 : 0 < k * t ^ (ℓ : ℕ) := by positivity
            exact (Nat.mul_lt_mul_of_pos_right h4 h5).trans_le (Nat.div_mul_le_self _ _)
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have h4 : ∑ ℓ, k * (a ℓ * i ^ (ℓ : ℕ)) < ∑ _ℓ : Fin k, m / t :=
      sum_lt_sum_of_nonempty univ_nonempty fun ℓ _ => h3 ℓ
    rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h4
    exact Nat.lt_of_mul_lt_mul_left h4
  · have h3 (ℓ : Fin k) :
        m ≤ 2 * k * t * t ^ (ℓ : ℕ) * (m / (k * t ^ ((ℓ : ℕ) + 1))) := by
      have h4 : k * t ^ ((ℓ : ℕ) + 1) ≤ m :=
        (Nat.mul_le_mul_left k (Nat.pow_le_pow_right ht ℓ.2)).trans h2
      have h5 := Nat.lt_mul_div_succ m (hpos ℓ)
      have h6 : 1 ≤ m / (k * t ^ ((ℓ : ℕ) + 1)) := (Nat.one_le_div_iff (hpos ℓ)).2 h4
      calc m ≤ k * t ^ ((ℓ : ℕ) + 1) * (m / (k * t ^ ((ℓ : ℕ) + 1)) + 1) := h5.le
        _ ≤ k * t ^ ((ℓ : ℕ) + 1) * (2 * (m / (k * t ^ ((ℓ : ℕ) + 1)))) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have h4 := prod_le_prod fun (ℓ : Fin k) (_ : ℓ ∈ univ) => h3 ℓ
    rw [prod_const, card_univ, Fintype.card_fin, prod_mul_distrib] at h4
    have h5 : ∏ ℓ : Fin k, 2 * k * t * t ^ (ℓ : ℕ) ≤
        (2 * k * t) ^ (∑ ℓ : Fin k, ((ℓ : ℕ) + 1)) := by
      rw [← prod_pow_eq_pow_sum]
      refine prod_le_prod fun ℓ _ => ?_
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
    refine Nat.le_of_mul_le_mul_left (c := (2 * k * t) ^ (∑ ℓ : Fin k, ((ℓ : ℕ) + 1))) ?_
      (by positivity)
    rw [mul_comm]
    exact h1.trans (h4.trans (Nat.mul_le_mul_right _ h5))

private theorem sum_fin_add_one (k : ℕ) :
    ((∑ ℓ : Fin k, ((ℓ : ℕ) + 1) : ℕ) : ℝ) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    push_cast at ih ⊢
    rw [ih]
    ring

/-- **Many incidences between points and graphs of polynomials**: for `k ≥ 2` and
`n ≥ m^((k-1)/2)` there are `m` points and `n` graphs of polynomials of degree less than `k` with at
least `m^(2/(k+1)) n^(1-2/(k(k+1))) / (4 k)` incidences. For `k = 2` this is
`m^(2/3) n^(2/3) / 8`. -/
theorem rpow_mul_rpow_le_maxPolynomialIncidences (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hn : (m : ℝ) ^ (((k : ℝ) - 1) / 2) ≤ n) :
    (m : ℝ) ^ (2 / ((k : ℝ) + 1)) * (n : ℝ) ^ (1 - 2 / ((k : ℝ) * (k + 1))) ≤
      4 * k * maxPolynomialIncidences k m n := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := (Real.rpow_pos_of_pos hm0 _).trans_le hn
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  -- the parameter `T`, with `T^(k(k+1)/2) = m^k / n`
  set E := ∑ ℓ : Fin k, ((ℓ : ℕ) + 1) with hE
  have hE' : (E : ℝ) = k * (k + 1) / 2 := sum_fin_add_one k
  have hE0 : (0 : ℝ) < E := by rw [hE']; positivity
  set T : ℝ := ((m : ℝ) ^ k / n) ^ (1 / (E : ℝ)) with hT
  have hT0 : 0 < T := by positivity
  have hTE : T ^ E = (m : ℝ) ^ k / n := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hE0.ne',
      Real.rpow_one]
  have hmain : (m : ℝ) ^ (2 / ((k : ℝ) + 1)) * (n : ℝ) ^ (1 - 2 / ((k : ℝ) * (k + 1))) =
      n * T := by
    have h1 : (1 : ℝ) / E = 2 / (k * (k + 1)) := by
      rw [hE']
      field_simp
    rw [hT, h1, Real.div_rpow (by positivity) hn0.le, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le,
      Real.rpow_sub hn0, Real.rpow_one]
    have h2 : (k : ℝ) * (2 / (k * (k + 1))) = 2 / (k + 1) := by field_simp
    rw [h2]
    ring
  rw [hmain]
  have hI : (n : ℝ) ≤ maxPolynomialIncidences k m n := by
    exact_mod_cast le_maxPolynomialIncidences hk hm n
  rcases lt_or_ge T (2 * k) with hT2 | hT2
  · calc n * T ≤ n * (2 * k) := by gcongr
      _ ≤ maxPolynomialIncidences k m n * (2 * k) := by gcongr
      _ ≤ _ := by nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ maxPolynomialIncidences k m n)]
  · have h2k : (0 : ℝ) < 2 * k := by positivity
    have hu : 1 ≤ T / (2 * k) := (one_le_div h2k).2 hT2
    set t := ⌊T / (2 * k)⌋₊ with ht
    have ht1 : 1 ≤ t := Nat.one_le_floor_iff _ |>.2 hu
    have ht2 : (t : ℝ) ≤ T / (2 * k) := Nat.floor_le (by positivity)
    have ht3 : T / (2 * k) < t + 1 := Nat.lt_floor_add_one _
    have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    have h3 : (2 * k * t : ℝ) ≤ T := by
      rw [le_div_iff₀ h2k] at ht2
      linarith
    have h4 : (2 * k * t : ℝ) ^ E ≤ (m : ℝ) ^ k / n := hTE ▸ pow_le_pow_left₀ (by positivity) h3 E
    have h5 : ((2 * k * t : ℝ)) ^ k ≤ m := by
      have h6 : (m : ℝ) ^ k / n ≤ (m : ℝ) ^ (((k : ℝ) + 1) / 2) := by
        rw [div_le_iff₀ hn0]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hn (by positivity))
        rw [← Real.rpow_add hm0, ← Real.rpow_natCast]
        congr 1
        ring
      have h7 := Real.rpow_le_rpow (by positivity) (h4.trans h6)
        (by positivity : (0 : ℝ) ≤ 2 / ((k : ℝ) + 1))
      rw [← Real.rpow_mul hm0.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hE'] at h7
      have h8 : ((k : ℝ) + 1) / 2 * (2 / (k + 1)) = 1 := by field_simp
      have h9 : (k : ℝ) * (k + 1) / 2 * (2 / (k + 1)) = k := by field_simp
      rwa [h8, h9, Real.rpow_one, Real.rpow_natCast] at h7
    have h6 := mul_le_maxPolynomialIncidences_of_pow_le (m := m) (n := n) (one_le_two.trans hk) ht1
      (by
        rw [le_div_iff₀ hn0, mul_comm] at h4
        exact_mod_cast h4)
      (by
        have h7 : (k : ℝ) * t ^ k ≤ (2 * k * t) ^ k := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (k : ℝ) ≤ 2 * k := by linarith
            _ ≤ (2 * k) ^ k := le_self_pow₀ (by linarith) (by omega)
        exact_mod_cast h7.trans h5)
    have h7 : (t : ℝ) * n ≤ maxPolynomialIncidences k m n := by exact_mod_cast h6
    have h8 : T ≤ 4 * k * t := by
      rw [div_lt_iff₀ h2k] at ht3
      nlinarith
    calc n * T ≤ n * (4 * k * t) := by gcongr
      _ = 4 * k * (t * n) := by ring
      _ ≤ _ := by gcongr

/-! ### Lines -/

/-- The line `y = b + a x`. -/
private def graphLine (b a : ℝ) : AffineSubspace ℝ ℝ² :=
  AffineSubspace.mk' !₂[0, b] (ℝ ∙ (!₂[1, a] : ℝ²))

private theorem finrank_graphLine (b a : ℝ) : finrank ℝ (graphLine b a).direction = 1 := by
  rw [graphLine, AffineSubspace.direction_mk']
  refine finrank_span_singleton fun h => ?_
  simpa using congrArg (fun x : ℝ² => x 0) h

private theorem mem_graphLine {b a : ℝ} {x : ℝ²} : x ∈ graphLine b a ↔ x 1 = b + a * x 0 := by
  rw [graphLine, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h0 : c * 1 = x 0 - 0 := congrArg (fun x : ℝ² => x 0) hc
    have h1 : c * a = x 1 - b := congrArg (fun x : ℝ² => x 1) hc
    have h2 : c = x 0 := by linarith
    rw [← h2]
    linarith
  · intro h
    refine ⟨x 0, PiLp.ext fun i => ?_⟩
    fin_cases i
    · change x 0 * 1 = x 0 - 0
      ring
    · change x 0 * a = x 1 - b
      rw [h]
      ring

/-- Graphs of polynomials of degree at most one are lines. -/
theorem maxPolynomialIncidences_two_le (m n : ℕ) :
    maxPolynomialIncidences 2 m n ≤ maxIncidences m n := by
  classical
  refine maxIncidencesOf_le_iff.2 fun P L hP hL hB => ?_
  let g (f : ℝ[X]) : AffineSubspace ℝ ℝ² := graphLine (f.coeff 0) (f.coeff 1)
  have hf {f : ℝ[X]} (hf : f ∈ L) : f = C (f.coeff 1) * Polynomial.X + C (f.coeff 0) :=
    eq_X_add_C_of_degree_le_one (Order.lt_succ_iff.1 (hB hf))
  have hmem {f : ℝ[X]} (h : f ∈ L) (x : ℝ²) : x ∈ g f ↔ x 1 = f.eval (x 0) := by
    rw [mem_graphLine]
    conv_rhs => rw [hf h]
    simp [add_comm]
  have hg : Set.InjOn g L := by
    intro f h f' h' hff
    have key (x : ℝ) : f.eval x = f'.eval x := by
      have h1 : (!₂[x, f.eval x] : ℝ²) ∈ g f := (hmem h _).2 rfl
      rw [hff] at h1
      exact (hmem h' _).1 h1
    exact Polynomial.funext key
  refine le_trans ?_ (card_le_maxIncidences (P := P) (L := L.image g) hP.le
    (card_image_le.trans hL.le) fun ℓ hℓ => ?_)
  · refine card_le_card_of_injOn (fun q => (q.1, g q.2)) (fun q hq => ?_) fun q hq q' hq' h => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hq)
      obtain ⟨h3, h4⟩ := mem_product.1 h1
      exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨h3, mem_image_of_mem g h4⟩, (hmem h4 _).2 h2⟩)
    · have h1 := (mem_product.1 (mem_filter.1 (mem_coe.1 hq)).1).2
      have h2 := (mem_product.1 (mem_filter.1 (mem_coe.1 hq')).1).2
      have h : (q.1, g q.2) = (q'.1, g q'.2) := h
      exact Prod.ext (Prod.mk.inj h).1 (hg h1 h2 (Prod.mk.inj h).2)
  · obtain ⟨f, -, rfl⟩ := mem_image.1 hℓ
    exact finrank_graphLine _ _

/-- **Many incidences between `n` points and `n` lines** (P. Erdős, with the example of G. Elekes;
J. Matoušek, *Lectures on Discrete Geometry*, Proposition 4.2.1): for `n = 4 k³` the points of a
`k × 4 k²` grid and the lines `y = a x + b` with `a < 2 k` and `b < 2 k²` have at least
`4 k⁴ = 4^(-1/3) n^(4/3)` incidences. -/
theorem four_mul_pow_four_le_maxIncidences (k : ℕ) :
    4 * k ^ 4 ≤ maxIncidences (4 * k ^ 3) (4 * k ^ 3) := by
  refine le_trans (le_of_eq (by ring)) ((mul_le_maxPolynomialIncidences (k := 2) (t := k)
    (H := 4 * k ^ 2) (n := 4 * k ^ 3) one_le_two ![2 * k ^ 2, 2 * k] (fun i hi a ha => ?_)
    (le_of_eq (by ring)) (by simp; ring_nf; rfl)).trans (maxPolynomialIncidences_two_le _ _))
  have h0 : a 0 < 2 * k ^ 2 := ha 0
  have h1 : a 1 < 2 * k := ha 1
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  nlinarith [Nat.mul_le_mul h1.le hi.le]

/-- **The theorem of Szemerédi and Trotter is tight**: `I(m, n) ≥ m^(2/3) n^(2/3) / 8` for all `m`
and `n`. -/
theorem rpow_mul_rpow_le_maxIncidences (m n : ℕ) :
    (m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) ≤ 8 * maxIncidences m n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_total ((m : ℝ) ^ (1 / 2 : ℝ)) n with h | h
  · have h1 := rpow_mul_rpow_le_maxPolynomialIncidences (k := 2) le_rfl hm (by norm_num; exact h)
    have h2 : (maxPolynomialIncidences 2 m n : ℝ) ≤ maxIncidences m n := by
      exact_mod_cast maxPolynomialIncidences_two_le m n
    norm_num at h1 ⊢
    linarith
  · have h1 : (m : ℝ) ≤ maxIncidences m n := by
      exact_mod_cast (le_max_left m n).trans (max_le_maxIncidences hm hn)
    have h2 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (m : ℝ) ^ (1 / 3 : ℝ) := by
      refine (Real.rpow_le_rpow hn0.le h (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul hm0.le]
      norm_num
    calc _ ≤ (m : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ) := by gcongr
      _ = m := by rw [← Real.rpow_add hm0]; norm_num
      _ ≤ _ := by linarith

/-- **The lower bound for the largest number of incidences** for all `m, n ≥ 1`:
`m^(2/3) n^(2/3) + m + n ≤ 10 I(m, n)`. -/
theorem add_le_ten_mul_maxIncidences {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + m + n ≤ 10 * maxIncidences m n := by
  have h1 : (m : ℝ) ≤ maxIncidences m n := by
    exact_mod_cast (le_max_left m n).trans (max_le_maxIncidences hm hn)
  have h2 : (n : ℝ) ≤ maxIncidences m n := by
    exact_mod_cast (le_max_right m n).trans (max_le_maxIncidences hm hn)
  linarith [rpow_mul_rpow_le_maxIncidences m n]

/-- The upper bound of Szemerédi and Trotter with one constant:
`I(m, n) ≤ 4 (m^(2/3) n^(2/3) + m + n)`. -/
theorem maxIncidences_le_four_mul (m n : ℕ) :
    (maxIncidences m n : ℝ) ≤ 4 * ((m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) + m + n) := by
  have h1 := maxIncidences_le m n
  have h2 : (2 : ℝ) ^ (5 / 3 : ℝ) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (5 / 3 : ℝ) ≤ 2)).trans_eq
      (by norm_num)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at h1
  have h3 : (0 : ℝ) ≤ (m : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end TopComb.Incidences
