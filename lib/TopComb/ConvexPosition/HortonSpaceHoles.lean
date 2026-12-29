module

public import TopComb.ConvexPosition.Holes
public import TopComb.ConvexPosition.HortonSetsInSpace
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Analysis.Convex.Strict.Extreme
import TopComb.ConvexPosition.CentralProjections
import TopComb.ConvexPosition.InteriorPoints

/-!
# Horton sets in higher dimensions have no large holes

Let `P(m)` be the product of the first `m` prime numbers. A Horton set in `ℝ^d` has no hole with
more than `2^(d-1) (P(d-1) + 1)` points. For `d = 2` this is the statement that planar Horton sets
have no holes with seven points.

Let the points of the Horton set be numbered from left to right, and let `V` be a set of more than
`2^(d-1) (P(d-1) + 1)` numbers. The proof constructs a number `k` such that the point with the
number `k` is an interior point of the convex hull of the points with numbers in `V`. Let `p` be the
prime number that belongs to the last coordinate. The numbers in `V` are congruent modulo some power
`p^m`, but not modulo `p^(m+1)`, so that `V` is divided into an upper part and a lower part. The
larger part `W` has more than `2^(d-2) (P(d-1) + 1)` elements and is divided in the same way into
two parts. The number `k` is chosen in the residue class of an element of the part of `W` that is
next to the smaller part of `V`. By induction there is such a `k` for which the projection to the
first `d - 1` coordinates is an interior point. Then the convex hull of `W` contains a point above
the point with the number `k` and, since `V` has elements on the other side of `W`, the convex hull
of `V` contains a point below it, or conversely. At the end the number `k` has to belong to a
residue class modulo the product of a number `M` and `P(d-1)`, where `V` lies in one residue class
modulo `M`; by the Chinese remainder theorem this is possible if at least `P(d-1) + 2` numbers are
left.

## Main results

* `TopComb.ConvexPosition.IsHortonSequence.exists_mem_interior`: the statement on interior points.
* `TopComb.ConvexPosition.IsHortonOfDim.not_isHole`: **the theorem of Valtr** on holes of Horton
  sets.

## References

* P. Valtr, *Sets in `ℝ^d` with no large empty convex subsets*, Discrete Math. 108 (1992), 115–124.
* B. Bukh, T.-W. Chao, R. Holzman, *On convex holes in d-dimensional point sets*, Combin. Probab.
  Comput. 31 (2022), 101–108, arXiv:2007.08972.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.2.
-/

public section

noncomputable section

open Finset Module
open scoped RealInnerProductSpace

namespace TopComb.ConvexPosition

open TopComb.BorsukUlam TopComb.Transversal

variable {d : ℕ}

/-! ### Points above and below in a convex hull -/

/-- Every hyperplane through `d + 1` points of `B` has the set `A` on the side given by the sign
`σ`. -/
private def OnSide (σ : ℝ) (A B : Finset (Pt (d + 1))) : Prop :=
  ∀ T ⊆ B, #T = d + 1 → ∀ (u : Pt (d + 1)) (c : ℝ), 0 < u (Fin.last d) →
    (∀ t ∈ T, ⟪u, t⟫ = c) → ∀ a ∈ A, 0 < σ * (⟪u, a⟫ - c)

/-- Let `y` be a point of `B` whose projection is an interior point of the convex hull of the
projection of `S`. If `S` is contained in the union of `B` and a set on the side `σ` of `B`, but not
in `B`, then the convex hull of `S` contains a point on the vertical line through `y` on the side
`σ` of `y`. -/
private theorem exists_vertical {A B S : Finset (Pt (d + 2))} {σ : ℝ} (hAB : OnSide σ A B)
    (hinj : Set.InjOn (dropLast (d + 1)) B)
    (hgp : ∀ T ⊆ B, #T ≤ d + 2 → AffineIndependent ℝ
      ((↑) : (T.image (dropLast (d + 1)) : Finset (Pt (d + 1))) → Pt (d + 1)))
    (hB : d + 2 ≤ #B) (hS : ∀ s ∈ S, s ∈ B ∨ s ∈ A) {y a : Pt (d + 2)} (hy : y ∈ B) (ha : a ∈ S)
    (haB : a ∉ B)
    (h : dropLast (d + 1) y ∈ interior (convexHull ℝ (dropLast (d + 1) '' S))) :
    ∃ z ∈ convexHull ℝ (S : Set (Pt (d + 2))), dropLast (d + 1) z = dropLast (d + 1) y ∧
      0 < σ * (z (Fin.last _) - y (Fin.last _)) := by
  classical
  obtain ⟨T, hTS, haT, hT, c, hc0, hc1, hcy⟩ := exists_combination_of_mem_interior h ha
  -- the points of `B` in the combination, `y`, and further points of `B`
  have h1 : #(insert y {s ∈ T | s ∈ B}) ≤ d + 2 := by
    refine (card_insert_le _ _).trans (Nat.succ_le_succ (Nat.le_of_lt_succ (lt_of_lt_of_le
      (card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).2 ⟨a, haT, ?_⟩)) hT)))
    exact fun h => haB (mem_filter.1 h).2
  obtain ⟨R, hR, hRB, hRc⟩ := exists_subsuperset_card_eq
    (insert_subset hy fun s hs => (mem_filter.1 hs).2 : insert y {s ∈ T | s ∈ B} ⊆ B) h1 hB
  -- the hyperplane through these points
  obtain ⟨w, e, hwe⟩ := exists_inner_add_eq (hgp R hRB hRc.le) fun x =>
    (Function.invFunOn (dropLast (d + 1)) (R : Set (Pt (d + 2))) x) (Fin.last _)
  let u : Pt (d + 2) := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => -w i) 1)
  have hu1 : u (Fin.last _) = 1 := by simp [u]
  have hu2 : dropLast (d + 1) u = -w := by
    ext i
    simp [u, dropLast]
  have hu : ∀ x, ⟪u, x⟫ = x (Fin.last _) - ⟪w, dropLast (d + 1) x⟫ := fun x => by
    rw [inner_eq_inner_dropLast_add, hu1, hu2, inner_neg_left]
    ring
  have huR : ∀ r ∈ R, ⟪u, r⟫ = e := fun r hr => by
    have h2 := hwe _ (mem_image_of_mem _ hr)
    rw [(hinj.mono (coe_subset.2 hRB)).leftInvOn_invFunOn (mem_coe.2 hr)] at h2
    rw [hu]
    linarith
  refine ⟨∑ s ∈ T, c s • s, (convex_convexHull ℝ _).sum_mem (fun s hs => (hc0 s hs).le) hc1
    fun s hs => subset_convexHull ℝ _ (hTS hs), by simpa only [map_sum, map_smul] using hcy, ?_⟩
  have h2 : (∑ s ∈ T, c s • s) (Fin.last _) - y (Fin.last _) = ∑ s ∈ T, c s * (⟪u, s⟫ - e) := by
    have h3 := huR y (hR (mem_insert_self _ _))
    have h4 := hu (∑ s ∈ T, c s • s)
    rw [map_sum] at h4
    simp only [map_smul] at h4
    rw [hcy, inner_sum] at h4
    simp only [real_inner_smul_right] at h4
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [hu] at h3
    rw [hc1, h4]
    linarith
  rw [h2, mul_sum]
  refine sum_pos' (fun s hs => ?_) ⟨a, haT, ?_⟩
  · by_cases hsB : s ∈ B
    · rw [huR s (hR (mem_insert_of_mem (mem_filter.2 ⟨hs, hsB⟩)))]
      simp
    · have h3 := hAB R hRB hRc u e (by rw [hu1]; exact one_pos) huR s
        ((hS s (hTS hs)).resolve_left hsB)
      have h4 := hc0 s hs
      rw [mul_left_comm]
      positivity
  · have h3 := hAB R hRB hRc u e (by rw [hu1]; exact one_pos) huR a
      ((hS a ha).resolve_left haB)
    have h4 := hc0 a haT
    rw [mul_left_comm]
    positivity

/-! ### Residue classes -/

/-- A finite set of numbers in one residue class modulo `q` contains two numbers whose difference is
at least `q (#W - 1)`. -/
private theorem exists_add_mul_le {W : Finset ℕ} {q : ℕ} (hW : W.Nonempty)
    (h : ∀ i ∈ W, ∀ j ∈ W, i ≡ j [MOD q]) : ∃ a ∈ W, ∃ b ∈ W, a + q * (#W - 1) ≤ b := by
  refine ⟨W.min' hW, min'_mem _ _, W.max' hW, max'_mem _ _, ?_⟩
  set a := W.min' hW
  set b := W.max' hW
  have hab : a ≤ b := min'_le _ _ (max'_mem _ _)
  have hdvd : ∀ i ∈ W, a + q * ((i - a) / q) = i := fun i hi => by
    have h1 : a ≤ i := min'_le _ _ hi
    rw [Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' h1).1 (h a (min'_mem _ _) i hi))]
    omega
  have h1 : #W ≤ #(range ((b - a) / q + 1)) := by
    refine card_le_card_of_injOn (fun i => (i - a) / q) (fun i hi => ?_) fun i hi j hj hij => ?_
    · have h2 : i ≤ b := le_max' _ _ hi
      exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
    · rw [← hdvd i hi, ← hdvd j hj]
      exact congrArg (fun x => a + q * x) hij
  rw [card_range] at h1
  calc a + q * (#W - 1) ≤ a + q * ((b - a) / q) := by
        gcongr
        exact Nat.sub_le_of_le_add h1
    _ = b := hdvd b (max'_mem _ _)

/-- If `a` and `e` are congruent modulo `q`, then one of the numbers `a + q t` with `t < p` is
congruent to `e` modulo `q p`. -/
private theorem exists_add_mul_modEq {a e q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (h : a ≡ e [MOD q]) : ∃ t < p, a + q * t ≡ e [MOD q * p] := by
  have h1 : a ≤ e + q * p * a := (Nat.le_mul_of_pos_left a (Nat.mul_pos hq hp)).trans
    (Nat.le_add_left _ _)
  obtain ⟨z, hz⟩ : q ∣ e + q * p * a - a := (Nat.modEq_iff_dvd' h1).1 (h.trans (by
    rw [mul_assoc]
    exact (Nat.add_mul_mod_self_left e q _).symm))
  refine ⟨z % p, Nat.mod_lt _ hp, ?_⟩
  have h2 : a + q * (z % p) ≡ a + q * z [MOD q * p] :=
    ((Nat.mod_modEq z p).mul_left' q).add_left a
  refine h2.trans ?_
  rw [show a + q * z = e + q * p * a by omega]
  exact Nat.add_mul_mod_self_left e (q * p) a

/-- Let `W` be a set of at least `p t` numbers below `n` in the residue class of `e` modulo `q`.
Then at least `t` numbers below `n` are congruent to `e` modulo `q p`. -/
private theorem le_card_modEq {W : Finset ℕ} {q p t n e : ℕ} (hq : 0 < q) (hp : 0 < p)
    (hW : W.Nonempty) (h : ∀ i ∈ W, i ≡ e [MOD q]) (hn : ∀ i ∈ W, i < n) (ht : p * t ≤ #W) :
    t ≤ #{i ∈ range n | i ≡ e [MOD q * p]} := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_add_mul_le hW fun i hi j hj => (h i hi).trans (h j hj).symm
  obtain ⟨s, hs, hse⟩ := exists_add_mul_modEq hq hp (h a ha)
  calc t = #(range t) := (card_range t).symm
    _ ≤ _ := card_le_card_of_injOn (fun i => a + q * s + q * p * i) (fun i hi => ?_)
      fun i _ j _ hij => ?_
  · refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 (lt_of_le_of_lt ?_ (hn b hb)), ?_⟩)
    · have hi : i + 1 ≤ t := mem_range.1 (mem_coe.1 hi)
      have h1 : p * (i + 1) ≤ p * t := Nat.mul_le_mul_left p hi
      have h2 : s + p * i ≤ #W - 1 := by
        rw [mul_add] at h1
        omega
      have h3 := Nat.mul_le_mul_left q h2
      rw [mul_add, ← mul_assoc] at h3
      change a + q * s + q * p * i ≤ b
      omega
    · exact (Nat.add_mul_mod_self_left (a + q * s) (q * p) i).trans hse
  · exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq hp) (Nat.add_left_cancel hij)

/-- The largest power of `p` such that the numbers in `V` are congruent modulo this power. -/
private theorem exists_pow_modEq {p : ℕ} (hp : 1 < p) {V : Finset ℕ} (hV : 1 < #V) :
    ∃ m, (∀ i ∈ V, ∀ j ∈ V, i ≡ j [MOD p ^ m]) ∧
      ∃ i ∈ V, ∃ j ∈ V, ¬ i ≡ j [MOD p ^ (m + 1)] := by
  classical
  have hex : ∃ m, ∃ i ∈ V, ∃ j ∈ V, ¬ i ≡ j [MOD p ^ m] := by
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 hV
    refine ⟨i + j, i, hi, j, hj, fun h => hij ?_⟩
    have h1 := Nat.lt_pow_self (n := i + j) hp
    exact Nat.ModEq.eq_of_lt_of_lt h (by omega) (by omega)
  have h0 : Nat.find hex ≠ 0 := fun h => by
    obtain ⟨i, _, j, _, hij⟩ := Nat.find_spec hex
    rw [h, pow_zero] at hij
    exact hij Nat.modEq_one
  refine ⟨Nat.find hex - 1, ?_, ?_⟩
  · have h1 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    push Not at h1
    exact h1
  · rw [Nat.sub_add_cancel (by omega)]
    exact Nat.find_spec hex

/-! ### Interior points -/

/-- The points of a Horton sequence are in general position. -/
theorem IsHortonSequence.inGeneralPosition [DecidableEq (Pt (d + 1))] {y : ℕ → Pt (d + 1)} {n : ℕ}
    (h : IsHortonSequence d y n) : InGeneralPosition ((range n).image y) := by
  rcases d with _ | d
  · intro S hS hc
    have h1 : ∀ x ∈ S, ∀ z ∈ S, x 0 = z 0 → x = z := fun x _ z _ hxz => by
      ext i
      rw [Fin.fin_one_eq_zero i, hxz]
    refine (affineIndependent_coe_iff).2 fun w hw0 hw1 => ?_
    rcases Nat.lt_or_ge #S 2 with h2 | h2
    · intro s hs
      have h3 : S = {s} := (card_le_one_iff_subset_singleton.1 (by omega : #S ≤ 1)).elim
        fun x hx => by
          have := mem_singleton.1 (hx hs)
          subst this
          exact (subset_singleton_iff.1 hx).resolve_left (ne_empty_of_mem hs)
      rw [h3, sum_singleton] at hw0
      exact hw0
    · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (le_antisymm hc h2)
      rw [sum_pair hab] at hw0 hw1
      have h3 := congrArg (fun v : Pt 1 => v 0) hw1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h3
      have h4 : a 0 - b 0 ≠ 0 := fun h => hab (h1 a (by simp) b (by simp) (sub_eq_zero.1 h))
      have h5 : w a = 0 := by
        refine (mul_eq_zero.1 (?_ : w a * (a 0 - b 0) = 0)).resolve_right h4
        linear_combination h3 - b 0 * hw0
      intro s hs
      rcases mem_insert.1 hs with rfl | hs
      · exact h5
      · rw [mem_singleton.1 hs]
        linarith
  · convert h.2.1.1

open scoped Classical in
/-- The two parts of a set of numbers: for each sign `σ`, a part on the side `σ` and a part on the
other side. -/
private theorem exists_parts {p n : ℕ} {y : ℕ → Pt (d + 1)} (h : HasHortonPartitions p y n) {m : ℕ}
    {V : Finset ℕ} (hV : ∀ i ∈ V, ∀ j ∈ V, i ≡ j [MOD p ^ m])
    (hV' : ∃ i ∈ V, ∃ j ∈ V, ¬ i ≡ j [MOD p ^ (m + 1)]) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ J K, J ∪ K = V ∧ J.Nonempty ∧ K.Nonempty ∧
      (∀ i ∈ J, ∀ j ∈ K, ¬ i ≡ j [MOD p ^ (m + 1)]) ∧
        OnSide σ ((congruentTo (p ^ (m + 1)) n J).image y)
          ((congruentTo (p ^ (m + 1)) n K).image y) ∧
        OnSide (-σ) ((congruentTo (p ^ (m + 1)) n K).image y)
          ((congruentTo (p ^ (m + 1)) n J).image y) := by
  obtain ⟨J, K, hJK, hJ, hK, hsep, hab⟩ := h m V hV hV'
  have h1 : OnSide 1 ((congruentTo (p ^ (m + 1)) n J).image y)
      ((congruentTo (p ^ (m + 1)) n K).image y) := fun T hT hTd u c hu huc a ha => by
    have := hab.below T hT hTd u c hu huc a ha
    linarith
  have h2 : OnSide (-1) ((congruentTo (p ^ (m + 1)) n K).image y)
      ((congruentTo (p ^ (m + 1)) n J).image y) := fun T hT hTd u c hu huc a ha => by
    have := hab.above T hT hTd u c hu huc a ha
    linarith
  rcases hσ with rfl | rfl
  · exact ⟨J, K, hJK, hJ, hK, hsep, h1, h2⟩
  · refine ⟨K, J, (union_comm _ _).trans hJK, hK, hJ, fun i hi j hj h => hsep j hj i hi h.symm, h2,
      ?_⟩
    rwa [neg_neg]

/-- The product of the first `m` prime numbers. -/
@[expose] def primeProduct (m : ℕ) : ℕ := ∏ i ∈ range m, Nat.nth Nat.Prime i

theorem primeProduct_pos (m : ℕ) : 0 < primeProduct m :=
  prod_pos fun i _ => (Nat.prime_nth_prime i).pos

theorem primeProduct_succ (m : ℕ) :
    primeProduct (m + 1) = primeProduct m * Nat.nth Nat.Prime m := prod_range_succ _ _

private theorem coprime_primeProduct (m : ℕ) :
    (Nat.nth Nat.Prime m).Coprime (primeProduct m) :=
  Nat.Coprime.prod_right fun i hi => (Nat.coprime_primes (Nat.prime_nth_prime m)
    (Nat.prime_nth_prime i)).2 fun h => (mem_range.1 hi).ne'
      (Nat.nth_injective Nat.infinite_setOfPred_prime h)

/-- The parts of a set with more than `2^d (Q P(d+1) + 1)` numbers are large enough. -/
private theorem mul_add_two_le {d Q : ℕ} (hQ : 0 < Q) :
    Nat.nth Nat.Prime d * (d + 2) ≤ 2 ^ d * (Q * primeProduct (d + 1) + 1) + 1 := by
  rw [primeProduct_succ]
  set p := Nat.nth Nat.Prime d with hp
  rcases d with _ | d
  · have h2 : p = 2 := Nat.nth_prime_zero_eq_two
    simp only [primeProduct, range_zero, prod_empty, h2]
    omega
  · have h1 : d + 1 + 2 ≤ 2 ^ (d + 1) * primeProduct (d + 1) := by
      have h2 : 2 ≤ primeProduct (d + 1) := by
        have h3 : 2 ∣ primeProduct (d + 1) := by
          rw [← Nat.nth_prime_zero_eq_two]
          exact dvd_prod_of_mem _ (mem_range.2 (Nat.succ_pos d))
        exact Nat.le_of_dvd (primeProduct_pos _) h3
      have h3 : d + 1 + 1 ≤ 2 ^ (d + 1) := (d + 1).lt_two_pow_self
      have h4 := Nat.mul_le_mul h3 h2
      omega
    calc p * (d + 1 + 2) ≤ p * (2 ^ (d + 1) * primeProduct (d + 1)) := Nat.mul_le_mul_left _ h1
      _ ≤ Q * (p * (2 ^ (d + 1) * primeProduct (d + 1))) := Nat.le_mul_of_pos_left _ hQ
      _ = 2 ^ (d + 1) * (Q * (primeProduct (d + 1) * p)) := by ring
      _ ≤ _ := by rw [mul_add]; omega

/-- The induction for `IsHortonSequence.exists_mem_interior`: the numbers in `V` are congruent to
`c` modulo `M`, and the constructed number is congruent to `c` modulo `M Q`. -/
private theorem exists_mem_interior_of_modEq {n : ℕ} : ∀ {d : ℕ} {y : ℕ → Pt (d + 1)},
    IsHortonSequence d y n → ∀ {V : Finset ℕ} {M Q c : ℕ}, 0 < M → 0 < Q →
      (M * Q).Coprime (primeProduct d) → (∀ i ∈ V, i < n) → (∀ i ∈ V, i ≡ c [MOD M]) →
      2 ^ d * (Q * primeProduct d + 1) < #V →
      ∃ k < n, k ≡ c [MOD M * Q] ∧ y k ∈ interior (convexHull ℝ (y '' V))
  | 0, y, hy, V, M, Q, c, hM, hQ, _, hVn, hVc, hV => by
    simp only [primeProduct, range_zero, prod_empty, pow_zero, one_mul, mul_one] at hV
    obtain ⟨a, ha, b, hb, hab⟩ := exists_add_mul_le (card_pos.1 (by omega))
      fun i hi j hj => (hVc i hi).trans (hVc j hj).symm
    obtain ⟨t, ht, htc⟩ := exists_add_mul_modEq hM hQ (hVc a ha)
    have hab' : a + M * (Q + 1) ≤ b := le_trans (by gcongr; omega) hab
    obtain ⟨k, hak, hkb, hk⟩ : ∃ k, a < k ∧ k < b ∧ k ≡ c [MOD M * Q] := by
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · refine ⟨a + M * Q, ?_, ?_, ?_⟩
        · have := Nat.mul_pos hM hQ
          omega
        · rw [mul_add] at hab'
          omega
        · refine Nat.ModEq.trans ?_ htc
          rw [mul_zero, add_zero]
          exact Nat.add_mod_right a (M * Q)
      · refine ⟨a + M * t, ?_, ?_, htc⟩
        · have := Nat.mul_pos hM ht0
          omega
        · have := Nat.mul_lt_mul_of_pos_left (by omega : t < Q + 1) hM
          omega
    have hbn := hVn b hb
    refine ⟨k, hkb.trans hbn, hk, ?_⟩
    have h1 := hy a k hak (hkb.trans hbn)
    have h2 := hy k b hkb hbn
    have hc := convex_convexHull ℝ (y '' V)
    have hopen : IsOpen {z : Pt 1 | y a 0 < z 0 ∧ z 0 < y b 0} := by
      have hcont : Continuous fun z : Pt 1 => z 0 := by fun_prop
      exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
    refine interior_maximal (t := {z : Pt 1 | y a 0 < z 0 ∧ z 0 < y b 0}) (fun z hz => ?_) hopen
      ⟨h1, h2⟩
    obtain ⟨hz1, hz2⟩ := hz
    have h3 : y a ∈ convexHull ℝ (y '' V) := subset_convexHull ℝ _ ⟨a, ha, rfl⟩
    have h4 : y b ∈ convexHull ℝ (y '' V) := subset_convexHull ℝ _ ⟨b, hb, rfl⟩
    have h5 : 0 < y b 0 - y a 0 := by linarith
    have h6 : z = ((y b 0 - z 0) / (y b 0 - y a 0)) • y a +
        ((z 0 - y a 0) / (y b 0 - y a 0)) • y b := by
      ext i
      rw [Fin.fin_one_eq_zero i]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [h6]
    refine hc h3 h4 (div_nonneg (by linarith) h5.le) (div_nonneg (by linarith) h5.le) ?_
    rw [← add_div, div_eq_one_iff_eq h5.ne']
    ring
  | d + 1, y, hy, V, M, Q, c, hM, hQ, hcop, hVn, hVc, hV => by
    classical
    set p := Nat.nth Nat.Prime d with hpd
    have hp : p.Prime := Nat.prime_nth_prime d
    have hyi := hy.increasesUpTo
    have hcop' : (M * Q).Coprime (primeProduct d) ∧ (M * Q).Coprime p :=
      Nat.coprime_mul_iff_right.1 (primeProduct_succ d ▸ hcop)
    have h2pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hV2 : 1 < #V := lt_of_le_of_lt (Nat.mul_pos (pow_pos two_pos _) (Nat.succ_pos _)) hV
    -- the larger part `W` of `V`
    obtain ⟨m, hm, hm'⟩ := exists_pow_modEq hp.one_lt hV2
    obtain ⟨σ, W, W', hσ, hWV, hW'0, hsep, hside, hWc⟩ : ∃ (σ : ℝ) (W W' : Finset ℕ),
        (σ = 1 ∨ σ = -1) ∧ W ∪ W' = V ∧ W'.Nonempty ∧
        (∀ i ∈ W, ∀ j ∈ W', ¬ i ≡ j [MOD p ^ (m + 1)]) ∧
        OnSide (-σ) ((congruentTo (p ^ (m + 1)) n W').image y)
          ((congruentTo (p ^ (m + 1)) n W).image y) ∧
        2 ^ d * (Q * primeProduct (d + 1) + 1) < #W := by
      obtain ⟨J, K, hJK, hJ, hK, hsep, h1, h2⟩ := exists_parts hy.2.2 hm hm' (Or.inl rfl)
      have h3 := card_union_le J K
      rw [hJK] at h3
      rw [pow_succ, mul_right_comm] at hV
      rcases le_total #K #J with h4 | h4
      · exact ⟨1, J, K, Or.inl rfl, hJK, hK, hsep, h2, by omega⟩
      · exact ⟨-1, K, J, Or.inr rfl, (union_comm _ _).trans hJK, hJ,
          fun i hi j hj h => hsep j hj i hi h.symm, by rwa [neg_neg], by omega⟩
    have hWV' : W ⊆ V := hWV ▸ subset_union_left
    have hW2 : 1 < #W := lt_of_le_of_lt (Nat.mul_pos h2pos (Nat.succ_pos _)) hWc
    -- the parts of `W`
    obtain ⟨l, hl, hl'⟩ := exists_pow_modEq hp.one_lt hW2
    have hml : m ≤ l := by
      by_contra! h
      obtain ⟨i, hi, j, hj, hij⟩ := hl'
      exact hij ((hm i (hWV' hi) j (hWV' hj)).of_dvd (pow_dvd_pow p h))
    obtain ⟨J, K, hJK, ⟨j, hj⟩, ⟨e, he⟩, hsep', hside', -⟩ := exists_parts hy.2.2 hl hl' hσ
    have heW : e ∈ W := hJK ▸ mem_union_right J he
    have hjW : j ∈ W := hJK ▸ mem_union_left K hj
    -- the residue class of the number
    have hcp : (M * Q).Coprime (p ^ (l + 1)) := hcop'.2.pow_right _
    obtain ⟨c', hc1, hc2⟩ := Nat.chineseRemainder hcp c e
    obtain ⟨k, hkn, hkc, hk⟩ := exists_mem_interior_of_modEq hy.1 (V := W) (M := M * p ^ l)
      (Q := Q * p) (c := c') (Nat.mul_pos hM (pow_pos hp.pos _)) (Nat.mul_pos hQ hp.pos) (by
        rw [show M * p ^ l * (Q * p) = M * Q * p ^ (l + 1) by ring]
        exact Nat.Coprime.mul_left hcop'.1 ((coprime_primeProduct d).pow_left _))
      (fun i hi => hVn i (hWV' hi)) (fun i hi => by
        refine (Nat.modEq_and_modEq_iff_modEq_mul
          (hcp.coprime_mul_right.coprime_dvd_right (pow_dvd_pow p (Nat.le_succ l)))).1 ⟨?_, ?_⟩
        · exact (hVc i (hWV' hi)).trans (hc1.of_mul_right Q).symm
        · exact (hl i hi e heW).trans (hc2.of_dvd (pow_dvd_pow p (Nat.le_succ l))).symm)
      (by rw [mul_assoc, mul_comm p, ← primeProduct_succ]; exact hWc)
    rw [show M * p ^ l * (Q * p) = M * Q * p ^ (l + 1) by ring] at hkc
    have hke : k ≡ e [MOD p ^ (l + 1)] := (hkc.of_mul_left _).trans hc2
    refine ⟨k, hkn, (hkc.of_mul_right _).trans hc1, ?_⟩
    -- the conditions for vertical lines
    have hinj : Set.InjOn (dropLast (d + 1)) ((range n).image y : Finset (Pt (d + 2))) := by
      intro x hx z hz hxz
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      exact congrArg y (hy.1.increasesUpTo.injOn hi hj hxz)
    have hgp : ∀ T ⊆ (range n).image y, #T ≤ d + 2 → AffineIndependent ℝ
        ((↑) : (T.image (dropLast (d + 1)) : Finset (Pt (d + 1))) → Pt (d + 1)) := fun T hT hTc =>
      hy.1.inGeneralPosition _ (by
        refine (image_subset_image hT).trans ?_
        rw [image_image]
        exact Subset.rfl) (card_image_le.trans hTc)
    have hsub : ∀ (q : ℕ) (L : Finset ℕ), (congruentTo q n L).image y ⊆ (range n).image y :=
      fun q L => image_subset_image (filter_subset _ _)
    have hcard : ∀ (s : ℕ) (L : Finset ℕ), s ≤ l → e ∈ L →
        d + 2 ≤ #((congruentTo (p ^ (s + 1)) n L).image y) := fun s L hs heL => by
      rw [card_image_of_injOn (s := congruentTo _ n L)
        (hyi.injOn.mono (coe_subset.2 (filter_subset _ _)))]
      refine (le_card_modEq (W := W) (q := p ^ l) (p := p) (e := e) (pow_pos hp.pos _) hp.pos
        ⟨e, heW⟩ (fun i hi => hl i hi e heW) (fun i hi => hVn i (hWV' hi))
        ((mul_add_two_le hQ).trans hWc)).trans (card_le_card fun i hi => ?_)
      obtain ⟨hin, hie⟩ := mem_filter.1 hi
      rw [← pow_succ] at hie
      exact mem_congruentTo.2 ⟨mem_range.1 hin, e, heL,
        hie.of_dvd (pow_dvd_pow p (Nat.succ_le_succ hs))⟩
    have hnot : ∀ {q : ℕ} {L : Finset ℕ} {i : ℕ}, i < n → (∀ j ∈ L, ¬ i ≡ j [MOD q]) →
        y i ∉ (congruentTo q n L).image y := fun {q L i} hin h hi => by
      obtain ⟨i', hi', heq⟩ := mem_image.1 hi
      obtain ⟨hin', a, ha, hia⟩ := mem_congruentTo.1 hi'
      obtain rfl := hyi.injOn (mem_coe.2 (mem_range.2 hin')) (mem_coe.2 (mem_range.2 hin)) heq
      exact h a ha hia
    have hself : ∀ {q : ℕ} {L : Finset ℕ} {i : ℕ}, i < n → i ∈ L →
        y i ∈ (congruentTo q n L).image y := fun hin hi =>
      mem_image_of_mem y (mem_congruentTo.2 ⟨hin, _, hi, rfl⟩)
    -- a point of the convex hull of `W` on the side `σ`
    obtain ⟨z₁, hz₁, hz₁k, hz₁σ⟩ := exists_vertical hside' (hinj.mono (coe_subset.2 (hsub _ _)))
      (fun T hT => hgp T (hT.trans (hsub _ _))) (hcard l K le_rfl he) (S := W.image y)
      (fun s hs => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
        have hin := hVn i (hWV' hi)
        rcases mem_union.1 (hJK.symm ▸ hi) with h | h
        · exact Or.inr (hself hin h)
        · exact Or.inl (hself hin h))
      (y := y k) (a := y j) (mem_image_of_mem y (mem_congruentTo.2 ⟨hkn, e, he, hke⟩))
      (mem_image_of_mem y hjW) (hnot (hVn j (hWV' hjW)) (hsep' j hj))
      (by rwa [coe_image, Set.image_image])
    -- a point of the convex hull of `V` on the other side
    obtain ⟨w, hw⟩ := hW'0
    have hwV : w ∈ V := hWV ▸ mem_union_right W hw
    have hkV : dropLast (d + 1) (y k) ∈
        interior (convexHull ℝ (dropLast (d + 1) '' (V.image y : Finset (Pt (d + 2))))) := by
      rw [coe_image, Set.image_image]
      exact interior_mono (convexHull_mono (Set.image_mono (coe_subset.2 hWV'))) hk
    obtain ⟨z₂, hz₂, hz₂k, hz₂σ⟩ := exists_vertical hside (hinj.mono (coe_subset.2 (hsub _ _)))
      (fun T hT => hgp T (hT.trans (hsub _ _))) (hcard m W hml heW) (S := V.image y)
      (fun s hs => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
        have hin := hVn i hi
        rcases mem_union.1 (hWV.symm ▸ hi) with h | h
        · exact Or.inl (hself hin h)
        · exact Or.inr (hself hin h))
      (y := y k) (a := y w) (mem_image_of_mem y (mem_congruentTo.2 ⟨hkn, e, heW,
        hke.of_dvd (pow_dvd_pow p (Nat.succ_le_succ hml))⟩))
      (mem_image_of_mem y hwV) (hnot (hVn w hwV) fun i hi h => hsep i hi w hw h.symm) hkV
    have hz₁' : z₁ ∈ convexHull ℝ (y '' V) := by
      rw [coe_image] at hz₁
      exact convexHull_mono (Set.image_mono (coe_subset.2 hWV')) hz₁
    rw [coe_image] at hz₂ hkV
    have hint : dropLast (d + 1) (y k) ∈
        interior (dropLast (d + 1) '' convexHull ℝ (y '' V)) := by
      have h1 := LinearMap.image_convexHull (dropLast (d + 1)).toLinearMap (y '' (V : Set ℕ))
      rw [ContinuousLinearMap.coe_coe] at h1
      rwa [h1]
    rcases hσ with rfl | rfl
    · exact mem_interior_of_dropLast (convex_convexHull ℝ _) hz₁' hz₂ hz₁k hz₂k (by linarith)
        (by linarith) hint
    · exact mem_interior_of_dropLast (convex_convexHull ℝ _) hz₂ hz₁' hz₂k hz₁k (by linarith)
        (by linarith) hint

/-- **Interior points in Horton sets.** Let `y 0, …, y (n - 1)` be a Horton sequence in `ℝ^(d+1)`,
and let `V` be a set of more than `2^d (P(d) + 1)` numbers below `n`, where `P(d)` is the product of
the first `d` prime numbers. Then one of the points of the sequence is an interior point of the
convex hull of the points with numbers in `V`. -/
theorem IsHortonSequence.exists_mem_interior {y : ℕ → Pt (d + 1)} {n : ℕ}
    (h : IsHortonSequence d y n) {V : Finset ℕ} (hVn : ∀ i ∈ V, i < n)
    (hV : 2 ^ d * (primeProduct d + 1) < #V) :
    ∃ k < n, y k ∈ interior (convexHull ℝ (y '' V)) := by
  obtain ⟨k, hk, -, h1⟩ := exists_mem_interior_of_modEq h (V := V) (M := 1) (Q := 1) (c := 0)
    one_pos one_pos (by simp) hVn (fun _ _ => Nat.modEq_one) (by rwa [one_mul])
  exact ⟨k, hk, h1⟩

/-! ### Holes -/

/-- A vertex of a finite convex independent set is not an interior point of the convex hull. -/
private theorem notMem_interior_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {Y : Set E} (hY : ConvexIndependent ℝ ((↑) : Y → E)) {x : E} (hx : x ∈ Y) :
    x ∉ interior (convexHull ℝ Y) := fun h => by
  refine Set.disjoint_left.1 (disjoint_interior_extremePoints _) h
    (mem_extremePoints.2 ⟨subset_convexHull ℝ _ hx, fun a ha b hb hab => ?_⟩)
  have h1 : x ∈ ({a, b} : Set E) := mem_of_mem_convexHull_of_subset hY
    (Set.insert_subset ha (Set.singleton_subset_iff.2 hb)) hx (by
      rw [convexHull_pair]
      exact openSegment_subset_segment ℝ a b hab)
  rcases h1 with rfl | rfl
  · exact ⟨rfl, (left_mem_openSegment_iff.1 hab).symm⟩
  · exact ⟨right_mem_openSegment_iff.1 hab, rfl⟩

/-- **The theorem of Valtr on holes of Horton sets** (P. Valtr, *Sets in `ℝ^d` with no large empty
convex subsets*, 1992). Let `P(d)` be the product of the first `d` prime numbers. A Horton set in
`ℝ^(d+1)` has no hole with more than `2^d (P(d) + 1)` points. J. Matoušek, *Lectures on Discrete
Geometry*, Section 3.2. -/
theorem IsHortonOfDim.not_isHole {H Y : Finset (Pt (d + 1))} (h : IsHortonOfDim d H)
    (hY : 2 ^ d * (primeProduct d + 1) < #Y) : ¬ IsHole (H : Set (Pt (d + 1))) Y := fun hH => by
  classical
  obtain ⟨y, hy, hHy⟩ := exists_increasesUpTo h.injOn
  generalize #H = n at hy hHy
  subst hHy
  have hYs := hH.subset
  obtain ⟨V, hV, rfl⟩ := subset_image_iff.1 (coe_subset.1 hYs)
  obtain ⟨k, hk, hkV⟩ := ((isHortonOfDim_iff_isHortonSequence hy).1 h).exists_mem_interior
    (fun i hi => mem_range.1 (hV hi)) (hY.trans_le card_image_le)
  rw [← coe_image] at hkV
  exact notMem_interior_convexHull hH.convexIndependent (hH.convexHull_inter.subset
    ⟨interior_subset hkV, mem_coe.2 (mem_image_of_mem y (mem_range.2 hk))⟩) hkV

end TopComb.ConvexPosition
