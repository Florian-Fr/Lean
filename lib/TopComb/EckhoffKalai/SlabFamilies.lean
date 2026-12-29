module

public import TopComb.EckhoffKalai.SeparatedNodes
public import TopComb.Leray.Wegner

/-!
# Families of convex polytopes with a prescribed nerve

Let `D k`, for `k ≤ d`, be families of `k`-sets of natural numbers that are closed under subsets and
initial in the colexicographic order, and let `A 0 ⊇ A 1 ⊇ ⋯` be subfamilies of `D d` such that `A
s` is an initial family of `d`-sets of numbers larger than `s`
(`TopComb.EckhoffKalai.IsLevelSystem`). They describe a simplicial complex: a set `U` with at most
`d` elements is a face if it belongs to `D |U|`, and a larger set `U` is a face if the set `T` of
its `d` largest elements belongs to `A s` for every `s ∈ U ∖ T`
(`TopComb.EckhoffKalai.IsLevelFace`).

This complex is the nerve of compact convex sets in `ℝ^d`
(`TopComb.EckhoffKalai.slabSet_inter_nonempty_iff`). A point `c` of `ℝ^d` is identified with the
monic polynomial `P = X^d + c 0 X^(d - 1) + ⋯ + c (d - 1)`. The set of the number `s` consists of
the points of a box for which `|P (t s)|` is at most a bound that depends on `A s`, where the nodes
`t s` grow fast. So it is the intersection of a box with a slab around the hyperplane `P (t s) = 0`.

## References

* G. Kalai, *Characterization of f-vectors of families of convex sets in `ℝ^d`, Part II: Sufficiency
  of Eckhoff's conditions*, J. Combin. Theory Ser. A 41 (1986), 167–188.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace TopComb.EckhoffKalai

/-! ### Points as monic polynomials -/

/-- The monic polynomial `X^k + c 0 X^(k - 1) + ⋯ + c (k - 1)`. -/
def monicPoly (k : ℕ) (c : ℕ → ℝ) : ℝ[X] := X ^ k + ∑ j ∈ range k, C (c j) * X ^ (k - 1 - j)

theorem degree_sum_lt (k : ℕ) (c : ℕ → ℝ) :
    (∑ j ∈ range k, C (c j) * X ^ (k - 1 - j) : ℝ[X]).degree < k := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2
    fun j hj => lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_)
  have := mem_range.1 hj
  exact WithBot.coe_lt_coe.2 (show k - 1 - j < k by omega)

theorem monic_monicPoly (k : ℕ) (c : ℕ → ℝ) : (monicPoly k c).Monic :=
  monic_X_pow_add (degree_sum_lt k c)

theorem natDegree_monicPoly (k : ℕ) (c : ℕ → ℝ) : (monicPoly k c).natDegree = k :=
  natDegree_eq_of_degree_eq_some <| by
    rw [monicPoly, degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    exact degree_sum_lt k c

theorem eval_monicPoly (k : ℕ) (c : ℕ → ℝ) (z : ℝ) :
    (monicPoly k c).eval z = z ^ k + ∑ j ∈ range k, c j * z ^ (k - 1 - j) := by
  simp [monicPoly, eval_finsetSum]

theorem eval_zero_monicPoly_succ (k : ℕ) (c : ℕ → ℝ) : (monicPoly (k + 1) c).eval 0 = c k := by
  rw [eval_monicPoly, sum_range_succ, sum_eq_zero fun j hj => ?_]
  · simp
  · have := mem_range.1 hj
    rw [zero_pow (by omega), mul_zero]

/-- The leading part of a monic polynomial is bounded by the polynomial and the other
coefficients. -/
theorem abs_eval_monicPoly_le {k d : ℕ} (hk : k ≤ d) (c : ℕ → ℝ) {z : ℝ} (hz : 1 ≤ z) :
    |(monicPoly k c).eval z| ≤ |(monicPoly d c).eval z| + ∑ j ∈ Ico k d, |c j| := by
  have h1 : (monicPoly d c).eval z =
      z ^ (d - k) * (monicPoly k c).eval z + ∑ j ∈ Ico k d, c j * z ^ (d - 1 - j) := by
    rw [eval_monicPoly, eval_monicPoly, ← sum_range_add_sum_Ico _ hk, mul_add, ← pow_add,
      Nat.sub_add_cancel hk, add_assoc, mul_sum]
    congr 2
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [show d - 1 - j = d - k + (k - 1 - j) by omega, pow_add]
    ring
  have h2 : 1 ≤ z ^ (d - k) := one_le_pow₀ hz
  have h3 : |∑ j ∈ Ico k d, c j * z ^ (d - 1 - j)| ≤ z ^ (d - k) * ∑ j ∈ Ico k d, |c j| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have := mem_Ico.1 hj
    rw [abs_mul, mul_comm, abs_of_nonneg (pow_nonneg (by linarith) _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (by omega)) (abs_nonneg _)
  have h4 : z ^ (d - k) * |(monicPoly k c).eval z| ≤
      z ^ (d - k) * (|(monicPoly d c).eval z| + ∑ j ∈ Ico k d, |c j|) := by
    rw [← abs_of_nonneg (zero_le_one.trans h2), ← abs_mul, abs_of_nonneg (zero_le_one.trans h2),
      show z ^ (d - k) * (monicPoly k c).eval z =
        (monicPoly d c).eval z - ∑ j ∈ Ico k d, c j * z ^ (d - 1 - j) by rw [h1]; ring, mul_add]
    refine (abs_sub _ _).trans (add_le_add ?_ h3)
    exact le_mul_of_one_le_left (abs_nonneg _) h2
  exact le_of_mul_le_mul_left h4 (by linarith)

/-- The coordinates of a point of `ℝ^d`, continued by zero. -/
def coord {d : ℕ} (x : Fin d → ℝ) (j : ℕ) : ℝ := if h : j < d then x ⟨j, h⟩ else 0

theorem coord_of_lt {d : ℕ} (x : Fin d → ℝ) {j : ℕ} (h : j < d) : coord x j = x ⟨j, h⟩ := by
  rw [coord, dite_eq_left_of_eq_true (eq_true h)]

theorem eval_coord {d : ℕ} (x : Fin d → ℝ) (z : ℝ) : (monicPoly d (coord x)).eval z =
    z ^ d + ∑ j : Fin d, x j * z ^ (d - 1 - (j : ℕ)) := by
  rw [eval_monicPoly, ← Fin.sum_univ_eq_sum_range fun j => coord x j * z ^ (d - 1 - j)]
  congr 1
  exact sum_congr rfl fun j _ => by rw [coord_of_lt x j.2]

/-- The point whose polynomial has the roots `t i`, `i ∈ S`, and otherwise the root `0`. -/
def rootPoint (d : ℕ) (t : ℕ → ℝ) (S : Finset ℕ) (j : Fin d) : ℝ :=
  (-1) ^ ((j : ℕ) + 1) * ∑ U ∈ powersetCard (j + 1) S, ∏ i ∈ U, t i

theorem eval_rootPoint {d : ℕ} (t : ℕ → ℝ) {S : Finset ℕ} (hS : #S ≤ d) (z : ℝ) :
    (monicPoly d (coord (rootPoint d t S))).eval z = z ^ (d - #S) * ∏ i ∈ S, (z - t i) := by
  have h1 : ∏ i ∈ S, (z - t i) = ∑ m ∈ range (#S + 1),
      (-1) ^ m * (∑ U ∈ powersetCard m S, ∏ i ∈ U, t i) * z ^ (#S - m) := by
    have h2 : ∏ i ∈ S, (z - t i) = ∏ i ∈ S, (-t i + z) :=
      prod_congr rfl fun i _ => by ring
    rw [h2, prod_add, sum_powerset]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun U hU => ?_
    obtain ⟨hUS, hUm⟩ := mem_powersetCard.1 hU
    rw [prod_neg, prod_const, card_sdiff_of_subset hUS, hUm]
  have h3 : ∀ m, #S < m → ∑ U ∈ powersetCard m S, ∏ i ∈ U, t i = 0 := fun m hm => by
    rw [powersetCard_eq_empty.2 hm, sum_empty]
  have h4 : z ^ (d - #S) * ∏ i ∈ S, (z - t i) = ∑ m ∈ range (d + 1),
      (-1) ^ m * (∑ U ∈ powersetCard m S, ∏ i ∈ U, t i) * z ^ (d - m) := by
    rw [h1, mul_sum, ← sum_subset (range_mono (show #S + 1 ≤ d + 1 by omega)) fun m _ hm => ?_]
    · refine sum_congr rfl fun m hm => ?_
      have := mem_range.1 hm
      rw [show d - m = d - #S + (#S - m) by omega, pow_add]
      ring
    · rw [h3 m (by rw [mem_range] at hm; omega), mul_zero, zero_mul]
  rw [h4, eval_coord, sum_range_succ', add_comm, ← Fin.sum_univ_eq_sum_range fun m =>
    (-1) ^ (m + 1) * (∑ U ∈ powersetCard (m + 1) S, ∏ i ∈ U, t i) * z ^ (d - (m + 1))]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [rootPoint, show d - 1 - (j : ℕ) = d - (j + 1) by omega]
  · simp

/-! ### Level systems -/

/-- Families `D k` of `k`-sets, `k ≤ d`, that are closed under subsets and initial in the
colexicographic order, and a decreasing sequence of subfamilies `A s` of `D d`, where `A s` is
initial among the `d`-sets of numbers larger than `s`. -/
structure IsLevelSystem (d : ℕ) (D A : ℕ → Finset (Finset ℕ)) : Prop where
  empty_mem : ∅ ∈ D 0
  card_eq : ∀ k, ∀ S ∈ D k, #S = k
  mem_of_subset : ∀ k ≤ d, ∀ S ∈ D k, ∀ U ⊆ S, U ∈ D #U
  lt_of_notMem : ∀ j ≤ d, ∀ W ∈ D j, ∀ U, #U ≤ j → U ∉ D #U → toColex W < toColex U
  level_subset : ∀ s, A s ⊆ D d
  lt_of_mem_level : ∀ s, ∀ T ∈ A s, ∀ t ∈ T, s < t
  antitone : Antitone A
  lt_of_notMem_level : ∀ s, ∀ W ∈ A s, ∀ T, #T = d → (∀ t ∈ T, s < t) → T ∉ A s →
    toColex W < toColex T

/-- The faces of the complex of a level system: the sets `U` with at most `d` elements in `D |U|`,
and the sets `U` with more elements such that the set `T` of the `d` largest elements belongs to `A
s` for all `s ∈ U ∖ T`. -/
def IsLevelFace (d : ℕ) (D A : ℕ → Finset (Finset ℕ)) (U : Finset ℕ) : Prop :=
  #U ≤ d ∧ U ∈ D #U ∨ d < #U ∧ ∃ T ⊆ U, #T = d ∧ ∀ s ∈ U \ T, T ∈ A s

/-- The `d` largest elements of a set with at least `d` elements. -/
theorem exists_top_subset (d : ℕ) (U : Finset ℕ) (h : d ≤ #U) :
    ∃ T ⊆ U, #T = d ∧ ∀ s ∈ U \ T, ∀ t ∈ T, s < t := by
  induction d with
  | zero => exact ⟨∅, empty_subset U, card_empty, by simp⟩
  | succ d ih =>
    obtain ⟨T, hTU, hT, hlt⟩ := ih (by omega)
    have hne : (U \ T).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hTU]
      omega
    have hm := max'_mem _ hne
    refine ⟨insert ((U \ T).max' hne) T, insert_subset (mem_sdiff.1 hm).1 hTU, ?_, ?_⟩
    · rw [card_insert_of_notMem (mem_sdiff.1 hm).2, hT]
    · intro s hs t ht
      obtain ⟨hsU, hs⟩ := mem_sdiff.1 hs
      rw [mem_insert, not_or] at hs
      have hs' := mem_sdiff.2 ⟨hsU, hs.2⟩
      rcases mem_insert.1 ht with rfl | ht
      · exact lt_of_le_of_ne (le_max' _ s hs') hs.1
      · exact hlt s hs' t ht

/-- The sum of the products of the nodes of the sets of a family. -/
def weight (d : ℕ) (K : ℝ) (𝒲 : Finset (Finset ℕ)) : ℝ := ∑ W ∈ 𝒲, ∏ i ∈ W, node d K i

/-- The convex set of the number `s`: the points `x` of a box such that the polynomial of `x` has a
small value at the node of `s`. -/
def slabSet (d : ℕ) (K : ℝ) (D A : ℕ → Finset (Finset ℕ)) (s : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ j : Fin d, |x j| ≤ weight d K (D (j + 1))) ∧
    |(monicPoly d (coord x)).eval (node d K s)| ≤ weight d K (A s)}

variable {d : ℕ} {K : ℝ} {D A : ℕ → Finset (Finset ℕ)}

theorem convex_slabSet (s : ℕ) : Convex ℝ (slabSet d K D A s) := by
  have h : ∀ {a b u v r : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → |u| ≤ r → |v| ≤ r →
      |a * u + b * v| ≤ r := by
    intro a b u v r ha hb hab hu hv
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hu ha)
          (mul_le_mul_of_nonneg_left hv hb)
      _ = r := by rw [← add_mul, hab, one_mul]
  intro x hx y hy a b ha hb hab
  refine ⟨fun j => h ha hb hab (hx.1 j) (hy.1 j), ?_⟩
  have h1 : (monicPoly d (coord (a • x + b • y))).eval (node d K s) =
      a * (monicPoly d (coord x)).eval (node d K s) +
        b * (monicPoly d (coord y)).eval (node d K s) := by
    simp only [eval_coord, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
      mul_add, mul_sum, mul_assoc]
    linear_combination -(node d K s ^ d * hab)
  rw [h1]
  exact h ha hb hab hx.2 hy.2

theorem isCompact_slabSet (s : ℕ) : IsCompact (slabSet d K D A s) := by
  have h1 : IsCompact (Set.univ.pi fun j : Fin d =>
      Set.Icc (-weight d K (D (j + 1))) (weight d K (D (j + 1)))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have h2 : IsClosed {x : Fin d → ℝ |
      |(monicPoly d (coord x)).eval (node d K s)| ≤ weight d K (A s)} := by
    simp only [eval_coord]
    exact isClosed_le (by fun_prop) continuous_const
  convert h1.inter_right h2 using 1
  ext x
  simp only [slabSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc, abs_le]

theorem prod_node_pos (hK : 2 ≤ K) (U : Finset ℕ) : 0 < ∏ i ∈ U, node d K i :=
  prod_pos fun i _ => by linarith [le_node (d := d) hK i]

/-- The weight of a family that precedes the set `U`. -/
theorem mul_weight_le (hK : 2 ≤ K) {𝒲 : Finset (Finset ℕ)} {U : Finset ℕ} {N : ℕ}
    (h𝒲 : ∀ W ∈ 𝒲, #W ≤ d) (hN : #𝒲 ≤ N) (h : ∀ W ∈ 𝒲, toColex W < toColex U) :
    K * weight d K 𝒲 ≤ N * ∏ i ∈ U, node d K i := by
  rw [weight, mul_sum]
  calc _ ≤ ∑ _W ∈ 𝒲, ∏ i ∈ U, node d K i :=
        sum_le_sum fun W hW => mul_prod_node_le hK (h𝒲 W hW) (h W hW)
    _ = #𝒲 * ∏ i ∈ U, node d K i := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (prod_node_pos hK U).le

theorem prod_node_le_weight (hK : 2 ≤ K) {𝒲 : Finset (Finset ℕ)} {W : Finset ℕ} (hW : W ∈ 𝒲) :
    ∏ i ∈ W, node d K i ≤ weight d K 𝒲 :=
  single_le_sum (f := fun W => ∏ i ∈ W, node d K i) (fun U _ => (prod_node_pos hK U).le) hW

theorem weight_nonneg (hK : 2 ≤ K) (𝒲 : Finset (Finset ℕ)) : 0 ≤ weight d K 𝒲 :=
  sum_nonneg fun U _ => (prod_node_pos hK U).le

/-- The point with the roots `t i`, `i ∈ S`, belongs to the box if the subsets of `S` belong to the
families `D k`. -/
theorem abs_rootPoint_le (hK : 2 ≤ K) {S : Finset ℕ} (hS : ∀ U ⊆ S, U ∈ D #U) (j : Fin d) :
    |rootPoint d (node d K) S j| ≤ weight d K (D (j + 1)) := by
  rw [rootPoint, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (sum_nonneg fun U _ => (prod_node_pos hK U).le)]
  refine sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun U _ _ => (prod_node_pos hK U).le
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hU
  exact h2 ▸ hS U h1

/-- A point with the root `t s` belongs to the set of `s`. -/
theorem rootPoint_mem_slabSet (hK : 2 ≤ K) {S : Finset ℕ} (hSd : #S ≤ d) (hS : ∀ U ⊆ S, U ∈ D #U)
    {s : ℕ} (hs : s ∈ S) : rootPoint d (node d K) S ∈ slabSet d K D A s := by
  refine ⟨abs_rootPoint_le hK hS, ?_⟩
  rw [eval_rootPoint _ hSd, prod_eq_zero hs (sub_self _), mul_zero, abs_zero]
  exact weight_nonneg hK _

/-- The point with the roots `t i`, `i ∈ T`, where `|T| = d`, belongs to the set of `s` if `T`
belongs to `A s`. -/
theorem rootPoint_mem_slabSet_of_mem_level (hK : 2 ≤ K) (h : IsLevelSystem d D A) {T : Finset ℕ}
    {s : ℕ} (hT : T ∈ A s) : rootPoint d (node d K) T ∈ slabSet d K D A s := by
  have hTD := h.level_subset s hT
  have hTd := h.card_eq d T hTD
  refine ⟨abs_rootPoint_le hK (h.mem_of_subset d le_rfl T hTD), ?_⟩
  rw [eval_rootPoint _ hTd.le, hTd, Nat.sub_self, pow_zero, one_mul, abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_).trans (prod_node_le_weight hK hT)
  have h1 := two_mul_node_le (d := d) hK (h.lt_of_mem_level s T hT i hi)
  have h2 := le_node (d := d) hK s
  rw [abs_le]
  constructor <;> linarith

/-- The constant in the choice of the nodes. -/
def growth (d N : ℕ) : ℝ := 2 ^ d * (1 + d * 2 ^ d) * ((d + 1) * N) + 2

theorem two_le_growth (d N : ℕ) : 2 ≤ growth d N := by
  rw [growth]
  have : (0 : ℝ) ≤ 2 ^ d * (1 + d * 2 ^ d) * ((d + 1) * N) := by positivity
  linarith

/-- There is no monic polynomial of degree `k ≤ d` whose values at the nodes of a set with `k`
elements and at a smaller point are small in comparison with the product of the nodes. -/
theorem false_of_small_values {N : ℕ} {U : Finset ℕ} (hU : #U ≤ d) {x : ℝ} (h0 : 0 ≤ x)
    (hx : ∀ i ∈ U, 2 * x ≤ node d (growth d N) i) {F : ℝ[X]} (hF : F.Monic)
    (hdeg : F.natDegree = #U)
    (hM : ∀ i ∈ U, growth d N * |F.eval (node d (growth d N) i)| ≤
      (d + 1) * N * ∏ i ∈ U, node d (growth d N) i)
    (hMx : growth d N * |F.eval x| ≤ (d + 1) * N * ∏ i ∈ U, node d (growth d N) i) : False := by
  set K := growth d N with hKdef
  have hK : 2 ≤ K := two_le_growth d N
  have hK0 : 0 < K := by linarith
  have hw := prod_node_pos (d := d) hK U
  set w := ∏ i ∈ U, node d K i
  have h1 := prod_le_of_abs_eval_le (M := (d + 1) * N * w / K) h0 hx
    (fun i _ => by linarith [le_node (d := d) hK i])
    (fun i _ j _ hij => two_mul_node_le hK hij) hF hdeg
    (fun i hi => (le_div_iff₀' hK0).2 (hM i hi)) ((le_div_iff₀' hK0).2 hMx)
  have h2 : (2 : ℝ) ^ #U * (1 + #U * 2 ^ #U) ≤ 2 ^ d * (1 + d * 2 ^ d) := by
    have h3 : (2 : ℝ) ^ #U ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hU
    have h4 : (#U : ℝ) ≤ d := by exact_mod_cast hU
    gcongr
  have h5 : w ≤ 2 ^ d * (1 + d * 2 ^ d) * ((d + 1) * N * w / K) :=
    h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have h6 : w * K ≤ 2 ^ d * (1 + d * 2 ^ d) * ((d + 1) * N) * w := by
    have h7 := mul_le_mul_of_nonneg_right h5 hK0.le
    rwa [show 2 ^ d * (1 + d * 2 ^ d) * ((d + 1) * N * w / K) * K =
      2 ^ d * (1 + d * 2 ^ d) * ((d + 1) * N) * w by field_simp] at h7
  have h8 : 2 ^ d * (1 + d * 2 ^ d) * ((d + 1) * N) = K - 2 := by rw [hKdef, growth]; ring
  rw [h8] at h6
  nlinarith

/-- **The nerve of the sets of a level system.** If all families have at most `N` members, then the
sets of the numbers in `U` have a common point if and only if `U` is a face of the complex of the
level system. -/
theorem slabSet_inter_nonempty_iff (h : IsLevelSystem d D A) {N : ℕ} (hN : ∀ k ≤ d, #(D k) ≤ N)
    (U : Finset ℕ) :
    (⋂ i ∈ U, slabSet d (growth d N) D A i).Nonempty ↔ IsLevelFace d D A U := by
  have hK : 2 ≤ growth d N := two_le_growth d N
  have hAN : ∀ s, #(A s) ≤ N := fun s => (card_le_card (h.level_subset s)).trans (hN d le_rfl)
  have hAd : ∀ s, ∀ W ∈ A s, #W ≤ d := fun s W hW => (h.card_eq d W (h.level_subset s hW)).le
  constructor
  · rintro ⟨x, hx⟩
    replace hx := Set.mem_iInter₂.1 hx
    rcases Nat.lt_or_ge d #U with hU | hU
    · -- a large set
      obtain ⟨T, hTU, hT, hlt⟩ := exists_top_subset d U hU.le
      refine .inr ⟨hU, T, hTU, hT, fun s hs => ?_⟩
      by_contra hTA
      have hsmall : ∀ i ∈ U, s ≤ i →
          growth d N * |(monicPoly d (coord x)).eval (node d (growth d N) i)| ≤
            (d + 1) * N * ∏ i ∈ T, node d (growth d N) i := fun i hi hsi => by
        have h1 := mul_weight_le hK (U := T) (hAd i) (hAN i) fun W hW =>
          h.lt_of_notMem_level s W (h.antitone hsi hW) T hT (hlt s hs) hTA
        refine (mul_le_mul_of_nonneg_left (hx i hi).2 (by linarith)).trans (h1.trans ?_)
        have h2 : (0 : ℝ) ≤ d * (N * ∏ i ∈ T, node d (growth d N) i) := by
          have := prod_node_pos (d := d) hK T
          positivity
        linarith
      exact false_of_small_values hT.le (by linarith [le_node (d := d) hK s])
        (fun i hi => two_mul_node_le hK (hlt s hs i hi)) (monic_monicPoly d _)
        (by rw [natDegree_monicPoly, hT])
        (fun i hi => hsmall i (hTU hi) (hlt s hs i hi).le) (hsmall s (mem_sdiff.1 hs).1 le_rfl)
    · -- a set with at most `d` elements
      refine .inl ⟨hU, ?_⟩
      by_contra hUD
      obtain ⟨k, hk⟩ : ∃ k, #U = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => hUD <| by
        rw [card_eq_zero.1 h0, card_empty]
        exact h.empty_mem
      have hw := prod_node_pos (d := d) hK U
      have hD : ∀ j ≤ d, #U ≤ j →
          growth d N * weight d (growth d N) (D j) ≤ N * ∏ i ∈ U, node d (growth d N) i :=
        fun j hj hUj => mul_weight_le hK (fun W hW => (h.card_eq j W hW).le.trans hj) (hN j hj)
          fun W hW => h.lt_of_notMem j hj W hW U hUj hUD
      have hcoord : ∀ j, #U ≤ j + 1 → j < d →
          growth d N * |coord x j| ≤ N * ∏ i ∈ U, node d (growth d N) i := fun j hj hjd => by
        obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #U)
        rw [coord_of_lt x hjd]
        exact (mul_le_mul_of_nonneg_left ((hx i hi).1 ⟨j, hjd⟩) (by linarith)).trans
          (hD (j + 1) hjd hj)
      refine false_of_small_values hU le_rfl
        (fun i _ => by linarith [le_node (d := d) hK i]) (monic_monicPoly #U (coord x))
        (natDegree_monicPoly _ _) (fun i hi => ?_) ?_
      · have h1 := abs_eval_monicPoly_le hU (coord x) (z := node d (growth d N) i)
          (by linarith [le_node (d := d) hK i])
        refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans ?_
        rw [mul_add, mul_sum]
        have h2 : growth d N * |(monicPoly d (coord x)).eval (node d (growth d N) i)| ≤
            N * ∏ i ∈ U, node d (growth d N) i :=
          (mul_le_mul_of_nonneg_left (hx i hi).2 (by linarith)).trans
            (mul_weight_le hK (hAd i) (hAN i) fun W hW =>
              h.lt_of_notMem d le_rfl W (h.level_subset i hW) U hU hUD)
        have h3 : ∑ j ∈ Ico #U d, growth d N * |coord x j| ≤
            d * (N * ∏ i ∈ U, node d (growth d N) i) := by
          refine (sum_le_card_nsmul _ _ _ fun j hj => hcoord j ?_ (mem_Ico.1 hj).2).trans ?_
          · have := (mem_Ico.1 hj).1
            omega
          · rw [nsmul_eq_mul, Nat.card_Ico]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d #U) (by positivity)
        linarith
      · rw [hk, eval_zero_monicPoly_succ]
        refine (hcoord k hk.le (by omega)).trans ?_
        have : (0 : ℝ) ≤ d * (N * ∏ i ∈ U, node d (growth d N) i) := by positivity
        linarith
  · rintro (⟨hUd, hU⟩ | ⟨hUd, T, hTU, hTd, hT⟩)
    · exact ⟨_, Set.mem_iInter₂.2 fun i hi =>
        rootPoint_mem_slabSet hK hUd (h.mem_of_subset _ hUd U hU) hi⟩
    · obtain ⟨s, hs⟩ : (U \ T).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hTU]
        omega
      refine ⟨rootPoint d (node d (growth d N)) T, Set.mem_iInter₂.2 fun i hi => ?_⟩
      by_cases hiT : i ∈ T
      · exact rootPoint_mem_slabSet hK hTd.le
          (h.mem_of_subset d le_rfl T (h.level_subset s (hT s hs))) hiT
      · exact rootPoint_mem_slabSet_of_mem_level hK h (hT i (mem_sdiff.2 ⟨hi, hiT⟩))

end TopComb.EckhoffKalai
