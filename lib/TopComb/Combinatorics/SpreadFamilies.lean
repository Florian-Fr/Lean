module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Data.Finset.Slice
public import TopComb.Piercing.EpsilonNets

/-!
# Spread families of bounded VC dimension

A nonempty finite family `𝒢` of finite sets is `q`-*spread* if for every nonempty set `T` at most
`q ^ |T| * |𝒢|` members of `𝒢` contain `T`. The *frequency* `μ x` of an element `x` is the
proportion of the members that contain `x`. For a `q`-spread family of VC dimension at most `d`:

* `TopComb.IsSpread.sum_frequency_le`: `∑ x ∈ E, μ x ≤ d log (e m / d) / log (1 / q)` for every set
  `E` with `m ≥ d` elements;
* `TopComb.IsSpread.sum_frequency_sq_lt`: `∑ x, μ x ^ 2 < 49 d q` if `q ≤ 1 / 2`;
* `TopComb.IsSpread.exists_pairwiseDisjoint`: a family of nonempty sets has more than `1 / (49 d q)`
  pairwise disjoint members if `q ≤ 1 / 2`.

A large uniform family contains a spread family after the removal of a kernel:

* `TopComb.exists_isSpread_familyLink`: if all members of `𝓗` have `ℓ` elements and
  `|𝓗| > q ^ (-ℓ)`, then for some set `C` with less than `ℓ` elements the family of all `H \ C`, for
  the members `H` that contain `C`, is `q`-spread. Its VC dimension is at most that of `𝓗`.

The statement on graphs behind the third result is

* `TopComb.sq_card_le_cliqueNum_mul`: `|V| ^ 2 ≤ ω (|V| ^ 2 - 2 e)` for a graph with `e` edges and
  clique number `ω`. For the complement this is the bound `α ≥ N ^ 2 / (N + 2 e)` for the
  independence number, a form of the theorem of Turán.

## References

* G. Ge, J. Wang, Z. Xu, X. Zhao, *Bounded VC-dimension implies the Erdős–Rado sunflower
  conjecture*, arXiv:2609.18995.
-/

@[expose] public section

open Finset Real

namespace TopComb

variable {α : Type*} [DecidableEq α] {𝒢 𝓗 : Finset (Finset α)} {q : ℝ} {d : ℕ}

/-! ### Definitions -/

/-- A nonempty finite family of finite sets is `q`-*spread* if every nonempty set `T` is contained
in at most `q ^ |T| * |𝒢|` members. -/
def IsSpread (q : ℝ) (𝒢 : Finset (Finset α)) : Prop :=
  𝒢.Nonempty ∧ ∀ T : Finset α, T.Nonempty → (#{G ∈ 𝒢 | T ⊆ G} : ℝ) ≤ q ^ #T * #𝒢

/-- The *frequency* of an element in a finite family of sets: the proportion of the members that
contain it. -/
noncomputable def elementFrequency (𝒢 : Finset (Finset α)) (x : α) : ℝ := #{G ∈ 𝒢 | x ∈ G} / #𝒢

theorem elementFrequency_nonneg (𝒢 : Finset (Finset α)) (x : α) : 0 ≤ elementFrequency 𝒢 x := by
  unfold elementFrequency
  positivity

/-- In a `q`-spread family the frequency of every element is at most `q`. -/
theorem IsSpread.frequency_le (h : IsSpread q 𝒢) (x : α) : elementFrequency 𝒢 x ≤ q := by
  have h0 : (0 : ℝ) < #𝒢 := by exact_mod_cast h.1.card_pos
  rw [elementFrequency, div_le_iff₀ h0]
  simpa using h.2 {x} (singleton_nonempty x)

/-- The sum of the frequencies over a set `E` is the average size of `G ∩ E`. -/
theorem sum_elementFrequency (𝒢 : Finset (Finset α)) (E : Finset α) :
    ∑ x ∈ E, elementFrequency 𝒢 x = (∑ G ∈ 𝒢, (#(G ∩ E) : ℝ)) / #𝒢 := by
  simp only [elementFrequency]
  rw [← Finset.sum_div]
  congr 1
  norm_cast
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := E) (t := 𝒢)
    (fun x G => x ∈ G)
  simp only [bipartiteAbove, bipartiteBelow] at h
  rw [h]
  exact sum_congr rfl fun G _ => by rw [filter_mem_eq_inter, inter_comm]

/-! ### The sum of the frequencies -/

/-- The number of traces on a set with `m ≥ d` elements is at most `(e m / d) ^ d`. -/
theorem card_image_inter_le (hV : 𝒢.vcDim ≤ d) {E : Finset α} (hE : d ≤ #E) :
    (#(𝒢.image (· ∩ E)) : ℝ) ≤ (exp 1 / d * #E) ^ d := by
  have h1 : 𝒢.image (· ∩ E) =
      (Piercing.traces 𝒢 (Subtype.val : E → α)).image (·.map (Function.Embedding.subtype _)) := by
    rw [Piercing.traces, image_image]
    refine image_congr fun G _ => ?_
    ext x
    simp [and_comm]
  have h2 : #(𝒢.image (· ∩ E)) ≤ ∑ i ∈ range (d + 1), (#E).choose i := by
    rw [h1]
    refine card_image_le.trans ((Piercing.card_traces_le hV _).trans_eq ?_)
    rw [Fintype.card_coe]
    congr 1
    ext i
    simp
  refine le_trans ?_ (sum_choose_le_exp_pow hE)
  exact_mod_cast h2

/-- **The sum of the frequencies over a set** (G. Ge, J. Wang, Z. Xu, X. Zhao, arXiv:2609.18995,
Lemma 2.3). For a `q`-spread family of VC dimension at most `d` and a set `E` with `m ≥ d` elements
the sum of the frequencies over `E` is at most `d log (e m / d) / log (1 / q)`. In the proof the
convexity of the exponential function takes the place of the entropy of the trace. -/
theorem IsSpread.sum_frequency_le (h : IsSpread q 𝒢) (hq : 0 < q) (hq1 : q < 1)
    (hV : 𝒢.vcDim ≤ d) {E : Finset α} (hE : d ≤ #E) :
    ∑ x ∈ E, elementFrequency 𝒢 x ≤ d * log (exp 1 * #E / d) / log (1 / q) := by
  have h0 : (0 : ℝ) < #𝒢 := by exact_mod_cast h.1.card_pos
  have hL : 0 < log (1 / q) := log_pos (by rwa [one_div, one_lt_inv₀ hq])
  rw [le_div_iff₀ hL]
  have hJ := convexOn_exp.map_sum_le (t := 𝒢) (w := fun _ => (1 / #𝒢 : ℝ))
    (p := fun G => #(G ∩ E) * log (1 / q)) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  rw [← mul_sum, ← mul_sum, ← sum_mul] at hJ
  have h1 : ∀ G ∈ 𝒢, exp (#(G ∩ E) * log (1 / q)) = (q ^ #(G ∩ E))⁻¹ := fun G _ => by
    rw [mul_comm, exp_mul, exp_log (by positivity), rpow_natCast, one_div, inv_pow]
  have h2 : ∑ G ∈ 𝒢, exp (#(G ∩ E) * log (1 / q)) ≤ #(𝒢.image (· ∩ E)) * #𝒢 := by
    rw [sum_congr rfl h1, ← sum_fiberwise_of_maps_to (g := (· ∩ E))
      (fun G hG => mem_image_of_mem _ hG), ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun A _ => ?_
    rw [sum_congr rfl (g := fun _ => (q ^ #A)⁻¹) fun G hG => by rw [(mem_filter.1 hG).2],
      sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
    have h3 : (#{G ∈ 𝒢 | G ∩ E = A} : ℝ) ≤ #{G ∈ 𝒢 | A ⊆ G} := by
      refine Nat.cast_le.2 (card_le_card fun G hG => ?_)
      obtain ⟨hG, hA⟩ := mem_filter.1 hG
      exact mem_filter.2 ⟨hG, hA ▸ inter_subset_left⟩
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simpa using card_filter_le 𝒢 (fun G => G ∩ E = ∅)
    · exact h3.trans (h.2 A hA)
  have h4 : exp (1 / #𝒢 * ((∑ G ∈ 𝒢, (#(G ∩ E) : ℝ)) * log (1 / q))) ≤ (exp 1 * #E / d) ^ d := by
    refine hJ.trans ?_
    calc 1 / (#𝒢 : ℝ) * ∑ G ∈ 𝒢, exp (#(G ∩ E) * log (1 / q))
        ≤ 1 / (#𝒢 : ℝ) * (#(𝒢.image (· ∩ E)) * #𝒢) := by gcongr
      _ = #(𝒢.image (· ∩ E)) := by field_simp
      _ ≤ (exp 1 / d * #E) ^ d := card_image_inter_le hV hE
      _ = (exp 1 * #E / d) ^ d := by rw [div_mul_eq_mul_div]
  have h5 := log_le_log (exp_pos _) h4
  rw [log_exp, log_pow] at h5
  rw [sum_elementFrequency]
  refine le_trans (le_of_eq ?_) h5
  ring

/-! ### The sum of the squares of the frequencies -/

/-- The elementary estimate for one dyadic class. -/
private theorem dyadic_aux {L u : ℝ} (j : ℕ) (hL : log 2 ≤ L)
    (h : u * L ≤ L + (j + 1) * log 2 + 1 + log u) : u ≤ 4 * (j + 2) := by
  by_contra! hu
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h2 := log_two_gt_d9
  have h3 := log_two_lt_d9
  have hu8 : 8 < u := by linarith
  have h1 : log u ≤ u / 2 * log 2 := by
    have h4 := log_le_sub_one_of_pos (x := u / 8) (by linarith)
    rw [log_div (by linarith) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow] at h4
    push_cast at h4
    nlinarith
  have h5 : (j + 1) * log 2 ≤ (j + 1) * L := by gcongr
  have h6 : u / 2 * log 2 ≤ u / 2 * L := by gcongr
  have h7 : 1 ≤ 2 * L := by linarith
  have h8 : u * L ≤ (j + 4 + u / 2) * L := by linarith
  have h9 := le_of_mul_le_mul_right h8 (by linarith)
  linarith

private theorem sum_dyadic (J : ℕ) :
    ∑ j ∈ range J, ((j : ℝ) + 2) * (1 / 2) ^ j = 6 - (2 * J + 6) * (1 / 2) ^ J := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ, ih, pow_succ]
    push_cast
    ring

private theorem sum_dyadic_sq (J : ℕ) :
    ∑ j ∈ range J, ((1 / 4 : ℝ)) ^ j = 4 / 3 * (1 - (1 / 4) ^ J) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

/-- The contribution of the elements with frequency between `2 ^ (-j - 1) q` and `2 ^ (-j) q`. -/
private theorem dyadic_class (h : IsSpread q 𝒢) (hq : 0 < q) (hq2 : q ≤ 1 / 2) (hd : 1 ≤ d)
    (hV : 𝒢.vcDim ≤ d) (j : ℕ) {E : Finset α}
    (hE : ∀ x ∈ E, (1 / 2) ^ (j + 1) * q ≤ elementFrequency 𝒢 x)
    (hE' : ∀ x ∈ E, elementFrequency 𝒢 x ≤ (1 / 2) ^ j * q) :
    ∑ x ∈ E, elementFrequency 𝒢 x ^ 2 ≤
      8 * d * q * ((j + 2) * (1 / 2) ^ j) + d * q ^ 2 * (1 / 4) ^ j := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∑ x ∈ E, elementFrequency 𝒢 x ^ 2 ≤ #E * ((1 / 4) ^ j * q ^ 2) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    refine (pow_le_pow_left₀ (elementFrequency_nonneg _ _) (hE' x hx) 2).trans_eq ?_
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  refine h1.trans ?_
  rcases le_total d #E with hdE | hdE
  · have hm : (0 : ℝ) < #E := hd0.trans_le (by exact_mod_cast hdE)
    have hL2 : log 2 ≤ log (1 / q) := by
      refine log_le_log (by norm_num) ?_
      rw [le_div_iff₀ hq]
      linarith
    have hL : 0 < log (1 / q) := (log_pos (by norm_num)).trans_le hL2
    have h2 := h.sum_frequency_le hq (by linarith) hV hdE
    rw [le_div_iff₀ hL] at h2
    have h3 : #E * ((1 / 2) ^ (j + 1) * q) ≤ ∑ x ∈ E, elementFrequency 𝒢 x := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ hE
    set u : ℝ := #E * ((1 / 2) ^ (j + 1) * q) / d with hu
    have hu0 : 0 < u := by positivity
    have hEu : exp 1 * #E / d = exp 1 * (u * 2 ^ (j + 1) * (1 / q)) := by
      rw [hu, one_div_pow]
      field_simp
    have h4 : log (exp 1 * #E / d) = 1 + (log u + (j + 1) * log 2 + log (1 / q)) := by
      rw [hEu, log_mul (exp_pos _).ne' (by positivity), log_exp, log_mul (by positivity)
        (by positivity), log_mul hu0.ne' (by positivity), log_pow]
      push_cast
      rfl
    have h5 : u * log (1 / q) ≤ log (1 / q) + (j + 1) * log 2 + 1 + log u := by
      have h6 := (mul_le_mul_of_nonneg_right h3 hL.le).trans h2
      rw [h4] at h6
      refine le_of_mul_le_mul_left ?_ hd0
      calc d * (u * log (1 / q)) = #E * ((1 / 2) ^ (j + 1) * q) * log (1 / q) := by
            rw [hu]; field_simp
        _ ≤ _ := h6
        _ = _ := by ring
    have h7 := dyadic_aux j hL2 h5
    have h8 : #E * ((1 / 4) ^ j * q ^ 2) = 2 * d * q * (1 / 2) ^ j * u := by
      rw [hu, show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow, pow_succ]
      field_simp
      ring
    rw [h8]
    have h9 : 2 * d * q * (1 / 2) ^ j * u ≤ 2 * d * q * (1 / 2) ^ j * (4 * (j + 2)) := by gcongr
    have h10 : 0 ≤ d * q ^ 2 * (1 / 4) ^ j := by positivity
    linarith
  · have h2 : (#E : ℝ) ≤ d := by exact_mod_cast hdE
    have h3 : #E * ((1 / 4) ^ j * q ^ 2) ≤ d * ((1 / 4) ^ j * q ^ 2) := by gcongr
    have h4 : 0 ≤ 8 * d * q * ((j + 2) * (1 / 2) ^ j) := by positivity
    linarith

/-- **The sum of the squares of the frequencies** (G. Ge, J. Wang, Z. Xu, X. Zhao,
arXiv:2609.18995, Lemma 2.4). For `d ≥ 1` and `0 < q ≤ 1 / 2`, the sum of the squares of the
frequencies in a `q`-spread family of VC dimension at most `d` is less than `49 d q`, over every
finite set of elements. -/
theorem IsSpread.sum_frequency_sq_lt (h : IsSpread q 𝒢) (hq : 0 < q) (hq2 : q ≤ 1 / 2)
    (hd : 1 ≤ d) (hV : 𝒢.vcDim ≤ d) (X : Finset α) :
    ∑ x ∈ X, elementFrequency 𝒢 x ^ 2 < 49 * d * q := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  -- the dyadic class of an element
  have hex : ∀ x ∈ X.filter (0 < elementFrequency 𝒢 ·), ∃ j : ℕ,
      (1 / 2) ^ (j + 1) * q ≤ elementFrequency 𝒢 x ∧ elementFrequency 𝒢 x ≤ (1 / 2) ^ j * q := by
    intro x hx
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near_of_lt_one (x := elementFrequency 𝒢 x / q)
      (y := (1 / 2 : ℝ)) (div_pos (mem_filter.1 hx).2 hq)
      ((div_le_one hq).2 (h.frequency_le x)) (by norm_num) (by norm_num)
    exact ⟨j, ((lt_div_iff₀ hq).1 hj).le, (div_le_iff₀ hq).1 hj'⟩
  choose! f hf hf' using hex
  set J := (X.filter (0 < elementFrequency 𝒢 ·)).sup f + 1 with hJ
  have h1 : ∑ x ∈ X, elementFrequency 𝒢 x ^ 2 =
      ∑ x ∈ X with 0 < elementFrequency 𝒢 x, elementFrequency 𝒢 x ^ 2 := by
    refine (sum_filter_of_ne fun x _ hx => ?_).symm
    exact (elementFrequency_nonneg 𝒢 x).lt_of_ne fun h => hx (by simp [← h])
  rw [h1, ← sum_fiberwise_of_maps_to (g := f) (t := range J)
    fun x hx => mem_range.2 (Nat.lt_succ_of_le (le_sup hx))]
  refine (sum_le_sum fun j _ => dyadic_class h hq hq2 hd hV j (fun x hx => ?_)
    fun x hx => ?_).trans_lt ?_
  · obtain ⟨hx, hj⟩ := mem_filter.1 hx
    exact hj ▸ hf x hx
  · obtain ⟨hx, hj⟩ := mem_filter.1 hx
    exact hj ▸ hf' x hx
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_dyadic, sum_dyadic_sq]
    have h2 : 0 ≤ (2 * (J : ℝ) + 6) * (1 / 2) ^ J := by positivity
    have h3 : (0 : ℝ) ≤ (1 / 4) ^ J := by positivity
    calc 8 * d * q * (6 - (2 * J + 6) * (1 / 2) ^ J) + d * q ^ 2 * (4 / 3 * (1 - (1 / 4) ^ J))
        ≤ 8 * d * q * 6 + d * q ^ 2 * (4 / 3) := by
          gcongr <;> linarith
      _ ≤ 8 * d * q * 6 + d * (q * (1 / 2)) * (4 / 3) := by
          rw [pow_two]; gcongr
      _ < 49 * d * q := by nlinarith [mul_pos hd0 hq]

/-! ### Pairwise disjoint members -/

/-- **The theorem of Turán for the clique number**: `|V| ^ 2 ≤ ω (|V| ^ 2 - 2 e)` for a graph with
`e` edges and clique number `ω`. The second factor is stated as the number of the ordered pairs of
vertices that are not adjacent, with the pairs `(v, v)`. -/
theorem sq_card_le_cliqueNum_mul {V : Type*} [Fintype V] (K : SimpleGraph V)
    [DecidableRel K.Adj] :
    Fintype.card V ^ 2 ≤ K.cliqueNum * #{p : V × V | ¬ K.Adj p.1 p.2} := by
  classical
  have h1 : #{p : V × V | K.Adj p.1 p.2} = 2 * #K.edgeFinset := by
    rw [← K.sum_degrees_eq_twice_card_edges, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_filter, ← K.card_neighborFinset_eq_degree, K.neighborFinset_eq_filter]
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (V × V)))
    fun p : V × V => K.Adj p.1 p.2
  rw [h1, card_univ, Fintype.card_prod, ← pow_two] at h2
  have h3 : K.CliqueFree (K.cliqueNum + 1) := fun s hs => by
    have := hs.isClique.card_le_cliqueNum
    have := hs.card_eq
    omega
  have h4 := (Nat.mul_le_mul_left (2 * K.cliqueNum) h3.card_edgeFinset_le).trans
    SimpleGraph.mul_turanNumber_le
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero K.cliqueNum_ne_zero_of_finite
  rw [hw] at h4 ⊢
  simp only [Nat.succ_eq_add_one, add_tsub_cancel_right] at h4 ⊢
  nlinarith

/-- **Pairwise disjoint members** (G. Ge, J. Wang, Z. Xu, X. Zhao, arXiv:2609.18995, Lemma 2.6).
For `d ≥ 1` and `0 < q ≤ 1 / 2`, a `q`-spread family of nonempty sets with VC dimension at most `d`
has more than `1 / (49 d q)` pairwise disjoint members. -/
theorem IsSpread.exists_pairwiseDisjoint (h : IsSpread q 𝒢) (h0 : ∅ ∉ 𝒢) (hq : 0 < q)
    (hq2 : q ≤ 1 / 2) (hd : 1 ≤ d) (hV : 𝒢.vcDim ≤ d) :
    ∃ 𝓜 ⊆ 𝒢, (𝓜 : Set (Finset α)).PairwiseDisjoint id ∧ 1 / (49 * d * q) < #𝓜 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hN : (0 : ℝ) < #𝒢 := by exact_mod_cast h.1.card_pos
  let K : SimpleGraph 𝒢 :=
    { Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have : DecidableRel K.Adj := fun A B => inferInstanceAs (Decidable (A ≠ B ∧ Disjoint A.1 B.1))
  obtain ⟨s, hs⟩ := K.exists_isNClique_cliqueNum
  refine ⟨s.map (Function.Embedding.subtype _), fun G hG => ?_, ?_, ?_⟩
  · obtain ⟨A, -, rfl⟩ := mem_map.1 hG
    exact A.2
  · intro A hA B hB hAB
    obtain ⟨A, hA', rfl⟩ := mem_map.1 (mem_coe.1 hA)
    obtain ⟨B, hB', rfl⟩ := mem_map.1 (mem_coe.1 hB)
    exact (hs.isClique hA' hB' fun h => hAB (congrArg _ h)).2
  rw [card_map, hs.card_eq, div_lt_iff₀ (by positivity)]
  have h1 := sq_card_le_cliqueNum_mul K
  rw [Fintype.card_coe] at h1
  set X := 𝒢.sup id with hX
  have h2 : #{p : 𝒢 × 𝒢 | ¬ K.Adj p.1 p.2} ≤ ∑ p : 𝒢 × 𝒢, #(p.1.1 ∩ p.2.1) := by
    rw [card_filter]
    refine sum_le_sum fun p _ => ?_
    split_ifs with hp
    · exact Nat.zero_le _
    · rw [Nat.one_le_iff_ne_zero, card_ne_zero]
      by_contra! hp'
      refine hp ⟨fun h => ?_, disjoint_iff_inter_eq_empty.2 hp'⟩
      rw [h, inter_self] at hp'
      exact h0 (hp' ▸ p.2.2)
  have h3 : ∑ p : 𝒢 × 𝒢, #(p.1.1 ∩ p.2.1) = ∑ x ∈ X, #{G ∈ 𝒢 | x ∈ G} ^ 2 := by
    rw [Fintype.sum_prod_type, sum_coe_sort 𝒢 fun A => ∑ B : 𝒢, #(A ∩ B.1)]
    rw [sum_congr rfl fun A _ => sum_coe_sort 𝒢 fun B => #(A ∩ B)]
    have h4 : ∀ A ∈ 𝒢, ∀ B, #(A ∩ B) = ∑ x ∈ X, if x ∈ A ∧ x ∈ B then 1 else 0 := by
      intro A hA B
      rw [← card_filter]
      congr 1
      ext x
      simp only [mem_inter, mem_filter, hX, mem_sup, id]
      exact ⟨fun h => ⟨⟨A, hA, h.1⟩, h⟩, fun h => h.2⟩
    rw [sum_congr rfl fun A hA => sum_congr rfl fun B _ => h4 A hA B]
    simp_rw [sum_comm (s := 𝒢) (t := X)]
    refine sum_congr rfl fun x _ => ?_
    rw [pow_two, card_filter, sum_mul_sum]
    refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
    split_ifs <;> simp_all
  have h5 : ((∑ x ∈ X, #{G ∈ 𝒢 | x ∈ G} ^ 2 : ℕ) : ℝ) < 49 * d * q * #𝒢 ^ 2 := by
    have h6 := h.sum_frequency_sq_lt hq hq2 hd hV X
    simp only [elementFrequency, div_pow] at h6
    rw [← Finset.sum_div, div_lt_iff₀ (by positivity)] at h6
    exact_mod_cast h6
  have h6 : (#𝒢 : ℝ) ^ 2 ≤ K.cliqueNum * ((∑ x ∈ X, #{G ∈ 𝒢 | x ∈ G} ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast h1.trans (Nat.mul_le_mul_left _ (h2.trans_eq h3))
  have hK : (0 : ℝ) < K.cliqueNum := by
    by_contra! hK
    have hK : (K.cliqueNum : ℝ) = 0 := le_antisymm hK (Nat.cast_nonneg _)
    rw [hK, zero_mul] at h6
    have : (0 : ℝ) < #𝒢 ^ 2 := by positivity
    linarith
  have h7 := h6.trans_lt (mul_lt_mul_of_pos_left h5 hK)
  refine lt_of_mul_lt_mul_right (a := (#𝒢 : ℝ) ^ 2) ?_ (by positivity)
  linarith

/-! ### The kernel -/

/-- The *link* of a set `C` in a family: the sets `H \ C` for the members `H` that contain `C`. -/
def familyLink (𝓗 : Finset (Finset α)) (C : Finset α) : Finset (Finset α) :=
  {H ∈ 𝓗 | C ⊆ H}.image (· \ C)

theorem mem_familyLink {C G : Finset α} : G ∈ familyLink 𝓗 C ↔ ∃ H ∈ 𝓗, C ⊆ H ∧ H \ C = G := by
  simp [familyLink, and_assoc]

/-- The members of the link are disjoint from `C`, and give members of the family with `C`. -/
theorem mem_familyLink_iff {C G : Finset α} : G ∈ familyLink 𝓗 C ↔ Disjoint C G ∧ C ∪ G ∈ 𝓗 := by
  rw [mem_familyLink]
  constructor
  · rintro ⟨H, hH, hCH, rfl⟩
    exact ⟨disjoint_sdiff, by rwa [union_sdiff_of_subset hCH]⟩
  · rintro ⟨h, h'⟩
    exact ⟨_, h', subset_union_left, by rw [union_sdiff_cancel_left h]⟩

/-- For a set `T` disjoint from `C`, the members of the link that contain `T` correspond to the
members of the family that contain `C ∪ T`. -/
theorem card_filter_familyLink {C T : Finset α} (hT : Disjoint C T) :
    #{G ∈ familyLink 𝓗 C | T ⊆ G} = #{H ∈ 𝓗 | C ∪ T ⊆ H} := by
  symm
  refine card_nbij' (· \ C) (C ∪ ·) ?_ ?_ ?_ ?_
  · intro H hH
    obtain ⟨hH, h⟩ := mem_filter.1 hH
    refine mem_filter.2 ⟨mem_familyLink.2 ⟨H, hH, subset_union_left.trans h, rfl⟩, ?_⟩
    exact subset_sdiff.2 ⟨subset_union_right.trans h, hT.symm⟩
  · intro G hG
    obtain ⟨hG, h⟩ := mem_filter.1 hG
    exact mem_filter.2 ⟨(mem_familyLink_iff.1 hG).2, union_subset_union_right h⟩
  · intro H hH
    exact union_sdiff_of_subset (subset_union_left.trans (mem_filter.1 hH).2)
  · intro G hG
    exact union_sdiff_cancel_left (mem_familyLink_iff.1 (mem_filter.1 hG).1).1

/-- The VC dimension of a link is at most the VC dimension of the family. -/
theorem vcDim_familyLink_le (𝓗 : Finset (Finset α)) (C : Finset α) :
    (familyLink 𝓗 C).vcDim ≤ 𝓗.vcDim := by
  refine Finset.sup_le fun S hS => Shatters.card_le_vcDim fun t ht => ?_
  have hS := mem_shatterer.1 hS
  obtain ⟨G, hG, hSG⟩ := hS Subset.rfl
  have hSC : Disjoint C S :=
    (mem_familyLink_iff.1 hG).1.mono_right (inter_eq_left.1 hSG)
  obtain ⟨G', hG', h⟩ := hS ht
  refine ⟨C ∪ G', (mem_familyLink_iff.1 hG').2, ?_⟩
  rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.1 hSC.symm, empty_union, h]

/-- **The kernel** (G. Ge, J. Wang, Z. Xu, X. Zhao, arXiv:2609.18995, Lemma 2.7). Let `0 < q` and
let `𝓗` be a family of more than `q ^ (-ℓ)` sets with `ℓ` elements. There is a set `C` with less
than `ℓ` elements for which the link of `C` is `q`-spread. All members of the link have `ℓ - |C|`
elements, and by `TopComb.vcDim_familyLink_le` its VC dimension is at most the VC dimension of
`𝓗`. -/
theorem exists_isSpread_familyLink (hq : 0 < q) {ℓ : ℕ} (hs : (𝓗 : Set (Finset α)).Sized ℓ)
    (h : (q ^ ℓ)⁻¹ < #𝓗) :
    ∃ C : Finset α, #C < ℓ ∧ IsSpread q (familyLink 𝓗 C) ∧
      ((familyLink 𝓗 C : Finset (Finset α)) : Set (Finset α)).Sized (ℓ - #C) := by
  have h0 : (0 : ℝ) < #𝓗 := (by positivity : (0 : ℝ) < (q ^ ℓ)⁻¹).trans h
  have hsub : ∀ C : Finset α, #𝓗 * q ^ #C ≤ #{H ∈ 𝓗 | C ⊆ H} → ∃ H ∈ 𝓗, C ⊆ H := by
    intro C hC
    have h1 : (0 : ℝ) < #{H ∈ 𝓗 | C ⊆ H} := (by positivity : (0 : ℝ) < #𝓗 * q ^ #C).trans_le hC
    obtain ⟨H, hH⟩ := card_pos.1 (Nat.cast_pos.1 h1)
    exact ⟨H, mem_filter.1 hH⟩
  obtain ⟨C, hC, hmax⟩ := exists_max_image
    ((𝓗.sup id).powerset.filter fun C => (#𝓗 : ℝ) * q ^ #C ≤ #{H ∈ 𝓗 | C ⊆ H}) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
  have hC := (mem_filter.1 hC).2
  have hmax : ∀ C' : Finset α, (#𝓗 : ℝ) * q ^ #C' ≤ #{H ∈ 𝓗 | C' ⊆ H} → #C' ≤ #C := by
    intro C' hC'
    obtain ⟨H, hH, hCH⟩ := hsub C' hC'
    exact hmax C' (mem_filter.2 ⟨mem_powerset.2 (hCH.trans (le_sup (f := id) hH)), hC'⟩)
  obtain ⟨H, hH, hCH⟩ := hsub C hC
  have hcard : #(familyLink 𝓗 C) = #{H ∈ 𝓗 | C ⊆ H} := by
    simpa using card_filter_familyLink (𝓗 := 𝓗) (disjoint_empty_right C)
  refine ⟨C, ?_, ⟨⟨H \ C, mem_familyLink.2 ⟨H, hH, hCH, rfl⟩⟩, fun T hT => ?_⟩, fun G hG => ?_⟩
  · refine lt_of_le_of_ne ((card_le_card hCH).trans_eq (hs hH)) fun hCl => ?_
    have h1 : #{H ∈ 𝓗 | C ⊆ H} ≤ 1 := by
      refine card_le_one.2 fun A hA B hB => ?_
      obtain ⟨hA, hA'⟩ := mem_filter.1 hA
      obtain ⟨hB, hB'⟩ := mem_filter.1 hB
      rw [← eq_of_subset_of_card_le hA' (by rw [hs hA, hCl]),
        ← eq_of_subset_of_card_le hB' (by rw [hs hB, hCl])]
    rw [hCl] at hC
    rw [inv_lt_iff_one_lt_mul₀ (by positivity), mul_comm] at h
    have h2 : (#{H ∈ 𝓗 | C ⊆ H} : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  · by_cases hCT : Disjoint C T
    · rw [card_filter_familyLink hCT, hcard]
      by_contra! hlt
      have h1 := hmax (C ∪ T) (by
        rw [card_union_of_disjoint hCT, pow_add, ← mul_assoc]
        refine le_trans ?_ hlt.le
        rw [mul_comm (q ^ #T)]
        gcongr)
      rw [card_union_of_disjoint hCT] at h1
      have := hT.card_pos
      omega
    · rw [filter_eq_empty_iff.2 fun G hG hTG =>
        hCT ((mem_familyLink_iff.1 hG).1.mono_right hTG), card_empty, Nat.cast_zero]
      positivity
  · obtain ⟨H, hH, hCH, rfl⟩ := mem_familyLink.1 (mem_coe.1 hG)
    rw [card_sdiff_of_subset hCH, hs hH]

end TopComb
