module

public import TopComb.FacetTransversals.Counting

/-!
# Large transversal ratios in even dimensions

Raise the heights at the odd positions of each block of length `4k-1`, counting
positions from zero. This exposes the `2k` alternating vertices as a facet. If
the blocks are far apart, every choice of a consecutive pair from each of `k`
different blocks gives another facet. These are the two kinds of facets needed
for the lower bound of Lemma 5.2 of arXiv:2407.19693.
-/

@[expose] public section

open Finset

namespace TopComb.FacetTransversals

noncomputable section

variable {m b d k M H : ℕ}

/-- The even positions in a block. -/
def evenEmbedding (hb : b + 1 = 2 * d) (i : Fin m) : Fin d ↪ Fin m × Fin b where
  toFun j := (i, ⟨2 * j.val, by omega⟩)
  inj' := by
    intro j l h
    have he : 2 * j.val = 2 * l.val := congrArg (fun p : Fin m × Fin b => p.2.val) h
    omega

/-- The alternating facet inside a block, with zero-based indexing. -/
def alternatingBlock (hb : b + 1 = 2 * d) (i : Fin m) :=
  univ.map (evenEmbedding hb i)

theorem mem_alternatingBlock (hb : b + 1 = 2 * d) (i : Fin m) (x : Fin m × Fin b) :
    x ∈ alternatingBlock hb i ↔ x.1 = i ∧ Even x.2.val := by
  rw [alternatingBlock, mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩
    exact ⟨rfl, j.val, two_mul _⟩
  rintro ⟨hx, j, hj⟩
  refine ⟨⟨j, by omega⟩, mem_univ _, Prod.ext hx.symm (Fin.ext ?_)⟩
  exact (two_mul j).trans hj.symm

theorem card_alternatingBlock (hb : b + 1 = 2 * d) (i : Fin m) :
    #(alternatingBlock hb i) = d := by simp [alternatingBlock]

/-- An increase of height by `H` at the odd positions of each block. -/
def bump (H : ℕ) (x : Fin m × Fin b) : ℝ := if Even x.2.val then 0 else H

private theorem bump_bound (H : ℕ) (x : Fin m × Fin b) : |bump H x| ≤ H := by
  unfold bump
  split <;> simp

theorem prod_pos_outside {U : Finset (Fin m × Fin b)}
    (hM : b ≤ M) (hc : #U = 2 * k) {i : Fin m} (hu : ∀ u ∈ U, u.1 = i)
    {x : Fin m × Fin b} (hx : x.1 ≠ i) :
    0 < ∏ u ∈ U, (node M x - node M u) := by
  rcases hx.lt_or_gt with h | h
  · have he : ∏ u ∈ U, (node M x - node M u) = ∏ u ∈ U, (node M u - node M x) := by
      simp_rw [← neg_sub (node M _ ) (node M x)]
      rw [prod_neg, hc, Even.neg_one_pow (even_two_mul k), one_mul]
    rw [he]
    exact prod_pos fun u h' => lt_of_lt_of_le (by positivity)
      (node_gap hM (h.trans_eq (hu _ h').symm))
  exact prod_pos fun u h' => lt_of_lt_of_le (by positivity) (node_gap hM ((hu _ h').trans_lt h))

private theorem prod_bound_inside {U : Finset (Fin m × Fin b)}
    (hc : #U = d) (x : Fin m × Fin b) (hu : ∀ u ∈ U, u.1 = x.1) :
    |∏ u ∈ U, (node M x - node M u)| ≤ (b : ℝ) ^ d := by
  rw [abs_prod, ← hc, ← prod_const]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u h => ?_
  unfold node
  rw [hu u h, Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub]
  have h₁ : (x.2.val : ℝ) ≤ b := by exact_mod_cast x.2.isLt.le
  have h₂ : (u.2.val : ℝ) ≤ b := by exact_mod_cast u.2.isLt.le
  exact abs_sub_le_iff.2 ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans h₁,
    (sub_le_self _ (Nat.cast_nonneg _)).trans h₂⟩

/-- The alternating vertices lie on a supporting hyperplane. Only the points
within their own block require a change of height for this test. -/
theorem exposed_alternatingBlock (hb : b + 1 = 2 * (2 * k)) (hH : b ^ (2 * k) < H)
    (hM : b + H * (2 * k + 1) ≤ M) (i : Fin m) :
    ExposedIndices (node M) (fun x => node M x ^ (2 * k) + bump H x)
      (alternatingBlock hb i) := by
  let F := alternatingBlock hb i
  have hc : #F = 2 * k := card_alternatingBlock _ _
  have hM' : b ≤ M := by omega
  have hi (u) (hu : u ∈ F) := (mem_alternatingBlock hb i u).1 hu
  refine ⟨1, fun x hx => ?_⟩
  rw [one_mul]
  have hc' : #(insert x F) = 2 * k + 1 := by rw [card_insert_of_notMem hx, hc]
  have hprod : ∏ j ∈ F, (node M x - node M j) ≠ 0 :=
    prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h =>
      hx ((node_injective hM' h).symm ▸ hj)
  have hw : difference (node M) (bump H) (insert x F) =
      bump H x / ∏ j ∈ F, (node M x - node M j) := by
    rw [difference, sum_insert hx, erase_insert hx, sum_eq_zero (s := F), add_zero]
    intro j hj
    rw [bump, ite_eq_left (hi j hj).2, zero_div]
  change 0 < difference _ _ (insert x F) * ∏ j ∈ F, _
  rw [difference_add, difference_monomial (node_injective hM') hc', hw,
    add_mul, div_mul_cancel₀ _ hprod, one_mul]
  by_cases he : x.1 = i
  · have hodd : ¬ Even x.2.val := fun h => hx ((mem_alternatingBlock _ _ _).2 ⟨he, h⟩)
    rw [bump, ite_eq_right hodd]
    have hbound := prod_bound_inside (M := M) hc x (fun u hu => (hi u hu).1.trans he.symm)
    have hlt : (b : ℝ) ^ (2 * k) < H := by exact_mod_cast hH
    linarith [(abs_le.1 hbound).1]
  exact add_pos_of_pos_of_nonneg (prod_pos_outside hM' hc (fun u hu => (hi u hu).1) he)
    (by unfold bump; split <;> positivity)

/-- The consecutive pairs in different blocks also span a facet. -/
theorem exposed_pairBlocks (hM : b + H * (2 * k + 1) ≤ M)
    (hk : 2 ≤ k) {A : Finset (Fin m)} (ha : #A = k) {u v : Fin m → Fin b}
    (h : ∀ i ∈ A, (u i).val + 1 = (v i).val) :
    ExposedIndices (node M) (fun x => node M x ^ (2 * k) + bump H x) (pairBlocks A u v) := by
  have hm := pairBlocks_mixed (hk.trans_eq ha.symm) u v
  refine ⟨1, fun i hi => ?_⟩
  rw [one_mul]
  exact mul_pos (mixed_positive hM (hm.mono (subset_insert i _))
    (by rw [card_insert_of_notMem hi, card_pairBlocks A h, ha]) (bump H) (bump_bound H))
    (pairBlocks_prod_pos (by omega) A h i hi)

/-- **Even-dimensional examples** for the bounds in Theorems 4.12, 5.5 and 5.6
of arXiv:2407.19693. In dimension `2k`, blocks of `4k-1` vertices give the
transversal bound `2k (m-k+1)` for `m` blocks. -/
theorem even_polytope_examples (hk : 2 ≤ k) (hm : 1 ≤ m) :
    PolytopeExample (2 * k) (m * (4 * k - 1)) (m * (2 * k) - (k - 1) * (2 * k)) := by
  let b := 4 * k - 1
  have hb : b + 1 = 2 * (2 * k) := by dsimp [b]; omega
  let H := b ^ (2 * k) + 1
  let M := b + H * (2 * k + 1)
  let x := node (m := m) (b := b) M
  let z := fun i : Fin m × Fin b => x i ^ (2 * k) + bump H i
  have hn : 2 * k < Fintype.card (Fin m × Fin b) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact lt_of_lt_of_le (by omega : 2 * k < b) (Nat.le_mul_of_pos_left b hm)
  have hx : Function.Injective x := node_injective (Nat.le_add_right _ _)
  have h : ∀ T : Finset (Fin m × Fin b),
      (∀ F : Finset (Fin m × Fin b), #F = 2 * k → ExposedIndices x z F →
        ∃ i ∈ F, i ∈ T) → m * (2 * k) - (k - 1) * (2 * k) ≤ #T := by
    intro T ht
    apply block_lower hb hk
    · intro i
      obtain ⟨⟨j, a⟩, hu, hT⟩ := ht _ (card_alternatingBlock hb i)
        (exposed_alternatingBlock hb (Nat.lt_succ_self _) le_rfl i)
      obtain ⟨hji, ha⟩ := (mem_alternatingBlock hb i _).1 hu
      change j = i at hji
      subst j
      exact ⟨a, ha, hT⟩
    · intro A u v ha hadj
      exact ht _ ((card_pairBlocks _ hadj).trans (by rw [ha]))
        (exposed_pairBlocks le_rfl hk ha hadj)
  have he := polytopeExample_of_lift (d := 2 * k - 1) (r := m * (2 * k) - (k - 1) * (2 * k))
    (by omega) (by omega) hx z (by rw [Nat.sub_add_cancel (by omega)]; exact h)
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 2 * k), Fintype.card_prod, Fintype.card_fin]
    using he

/-- A polytopal version of the block bound of Lemma 5.2 of arXiv:2407.19693. -/
theorem polytopeRatio_even_blocks (hk : 2 ≤ k) :
    PolytopeRatioAtLeast (2 * k) ((↑(2 * k) : ℝ) / ↑(4 * k - 1)) :=
  polytopeRatio_of_blocks (by omega) ((k - 1) * (2 * k)) 1
    (fun _ hm => even_polytope_examples hk hm)

/-- **Even dimensions**, Theorem 4.12 of arXiv:2407.19693. -/
theorem polytopeRatio_even (hk : 2 ≤ k) : PolytopeRatioAtLeast (2 * k) (1 / 2) := by
  have hc : (1 / 2 : ℝ) ≤ (↑(2 * k) : ℝ) / ↑(4 * k - 1) := by
    rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.2 (by omega)), one_mul]
    exact_mod_cast (by omega : 4 * k - 1 ≤ 2 * k * 2)
  intro ε hε N
  obtain ⟨n, hn, hp, r, hr, h⟩ := polytopeRatio_even_blocks hk ε hε N
  exact ⟨n, hn, hp, r, hr, (sub_le_sub hc le_rfl).trans h⟩

/-- The lower bound on `τˢ₄` in Theorem 5.5 of arXiv:2407.19693. -/
theorem sphereRatio_four : SphereRatioAtLeast 4 (4 / 7) := by
  simpa using (polytopeRatio_even_blocks (k := 2) (by decide)).sphere

/-- The lower bound on `τˢ₆` in Theorem 5.6 of arXiv:2407.19693. -/
theorem sphereRatio_six : SphereRatioAtLeast 6 (6 / 11) := by
  simpa using (polytopeRatio_even_blocks (k := 3) (by decide)).sphere

end

end TopComb.FacetTransversals
