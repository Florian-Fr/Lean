module

public import TopComb.TolerantTverberg.Sharp.Corners
public import TopComb.VCDimension.CleanTracesDefs
public import TopComb.VCDimension.Profiles
import TopComb.Piercing.EpsilonNets

/-!
# Clean profiles and deviating words

The profile of a vertex `v` with respect to the words `γ 0, …, γ (l - 1)` is the tuple of its
labels `γ j v`. Let the words be clean on a set `X` of vertices, let `a` be a label and
`B = r ^ (d + 1) J`, `J = Jq d (2 ^ s)`.

* `card_profiles_le_mul_card_monomials`: the vertices in `X` have at most `2 B` times as many
  profiles as there are sets of at most `d` pairs `(j, c)`, `c ≠ a`, with `γ j v = c` for all pairs
  in the set and a common vertex `v ∈ X`.
* `card_profiles_le_pow`: hence at most `2 B (l r + 1) ^ d` profiles.
* `card_profiles_le_add`: only sets of `d` pairs with different words need a common vertex at which
  `d` words differ from `a`; all other sets contribute at most `(l r + 1) ^ (d - 1)`.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 5.1 (counting profiles).
-/

@[expose] public section

open Finset TopComb.VCDimension

namespace TopComb.TolerantTverberg

variable {V : Type} [Fintype V] {r d s l : ℕ} {f : (V → ℝ) → Fin d → ℝ}

open Classical in
/-- **The number of clean profiles, by monomials** (Section 5.1 of arXiv:2612.30206). The tests are
the pairs `(j, c)` with `c ≠ a`, which ask whether `γ j v = c`. -/
theorem card_profiles_le_mul_card_monomials (hs : r ≤ 2 ^ s) (hf : ContinuousOn f (simplex V))
    (X : Finset V) (γ : Fin l → V → Fin r) (hγ : ∀ j, IsClean f (Kq d (2 ^ s)) (γ j) X)
    (a : Fin r) :
    #(X.image fun v j => γ j v) ≤ 2 * (r ^ (d + 1) * Jq d (2 ^ s)) *
      #{M : Finset (Fin l × Fin r) | #M < d + 1 ∧ ∃ v ∈ X, ∀ u ∈ M, γ u.1 v = u.2 ∧ u.2 ≠ a} := by
  -- one vertex for every profile
  obtain ⟨X', hX', hinj, himg⟩ : ∃ X' : Finset V, X' ⊆ X ∧
      Set.InjOn (fun v j => γ j v) (X' : Set V) ∧
        X'.image (fun v j => γ j v) = X.image fun v j => γ j v := by
    obtain ⟨u, hu, h1, h2⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (X : Set V)
      (X.image fun v j => γ j v) (by rw [coe_image]; exact Set.surjOn_image _ _)
    exact ⟨u, mod_cast hu, h1, h2⟩
  let y : X' → Fin l × Fin r → Bool := fun v u => decide (γ u.1 v = u.2 ∧ u.2 ≠ a)
  have hy : ∀ v u, y v u = true ↔ γ u.1 v = u.2 ∧ u.2 ≠ a := fun v u => decide_eq_true_iff
  have hyinj : Function.Injective y := by
    refine fun v v' h => Subtype.ext (hinj v.2 v'.2 (funext fun j => ?_))
    by_cases h1 : γ j v = a
    · by_cases h2 : γ j v' = a
      · exact h1.trans h2.symm
      · have h3 := (hy v' (j, γ j v')).2 ⟨rfl, h2⟩
        rw [← h] at h3
        exact ((hy _ _).1 h3).1
    · have h3 := (hy v (j, γ j v)).2 ⟨rfl, h1⟩
      rw [h] at h3
      exact ((hy _ _).1 h3).1.symm
  have hB : 1 ≤ r ^ (d + 1) * Jq d (2 ^ s) := Nat.mul_pos (pow_pos a.pos _) (Nat.succ_pos _)
  have hmain := card_le_of_two_small_corners (k := d + 1) hB y hyinj fun W j hall => by
    -- the labels of the tests differ from `a`, since the test is true at some vertex
    have hne : ∀ i, (j i).2 ≠ a := fun i => by
      obtain ⟨v, -, hv⟩ := hall fun _ => true
      exact ((hy _ _).1 (hv i)).2
    have hyj : ∀ v i, y v (j i) = decide (γ (j i).1 v = (j i).2) := fun v i => by
      simp only [y, hne i, ne_eq, not_false_eq_true, and_true]
    let W' : Finset V := W.map (Function.Embedding.subtype _)
    have hW' : W' ⊆ X := fun v hv => by
      obtain ⟨w, -, rfl⟩ := mem_map.1 hv
      exact hX' w.2
    have hcard : ∀ e : Fin (d + 1) → Bool, #{v ∈ W | ∀ i, y v (j i) = e i} =
        #{v ∈ W' | ∀ i, decide (γ (j i).1 v = (j i).2) = e i} := fun e => by
      rw [filter_map, card_map]
      simp only [hyj]
      rfl
    obtain ⟨e, e', hee, he, he'⟩ := exists_two_small_corners hs hf W' (fun i => γ (j i).1)
      (fun i => (j i).2) (fun i => (hγ _).mono hW') fun e => by
        obtain ⟨v, hv, hve⟩ := hall e
        exact ⟨v, mem_map_of_mem _ hv, fun i => (hyj v i).symm.trans (hve i)⟩
    exact ⟨e, e', hee, by rwa [hcard], by rwa [hcard]⟩
  rw [← himg, card_image_of_injOn hinj, ← Fintype.card_coe]
  refine hmain.trans (Nat.mul_le_mul_left _ (card_le_card fun M hM => ?_))
  obtain ⟨-, hM1, v, hv⟩ := mem_filter.1 hM
  exact mem_filter.2 ⟨mem_univ _, hM1, v, hX' v.2, fun u hu => (hy v u).1 (hv u hu)⟩

/-- The number of sets of at most `k` elements. -/
private theorem card_filter_card_lt_le {ι : Type*} [Fintype ι] (k : ℕ) :
    #{M : Finset ι | #M < k + 1} ≤ (Fintype.card ι + 1) ^ k := by
  classical
  have h1 : ({M : Finset ι | #M < k + 1} : Finset _) ⊆
      (Iic k).biUnion fun i => powersetCard i univ := fun M hM =>
    mem_biUnion.2 ⟨#M, mem_Iic.2 (Nat.lt_succ_iff.1 (mem_filter.1 hM).2),
      mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  simp only [card_powersetCard, card_univ]
  exact TopComb.Piercing.sum_choose_le_pow _ k

/-- **The number of clean profiles** (Section 5.1 of arXiv:2612.30206): on a set on which `l` words
are clean, the vertices have at most `2 r ^ (d + 1) J (l r + 1) ^ d` profiles, where
`J = Jq d (2 ^ s)`. -/
theorem card_profiles_le_pow (hr : 0 < r) (hs : r ≤ 2 ^ s) (hf : ContinuousOn f (simplex V))
    (X : Finset V) (γ : Fin l → V → Fin r) (hγ : ∀ j, IsClean f (Kq d (2 ^ s)) (γ j) X) :
    #(X.image fun v j => γ j v) ≤ 2 * (r ^ (d + 1) * Jq d (2 ^ s)) * (l * r + 1) ^ d := by
  classical
  have h := card_profiles_le_mul_card_monomials hs hf X γ hγ ⟨0, hr⟩
  convert h.trans (Nat.mul_le_mul_left _ ((card_le_card fun M hM => ?_).trans
    (card_filter_card_lt_le d))) using 3
  · simp
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hM).2.1⟩

open Classical in
/-- **The number of clean profiles, by deviating tuples.** For `d ≥ 1` the sets of fewer than `d`
tests contribute `(l r + 1) ^ (d - 1)`, and the sets of `d` tests are counted by the `d`-tuples of
different words that differ from `a` at a common vertex. -/
theorem card_profiles_le_add (hd : 1 ≤ d) (hs : r ≤ 2 ^ s) (hf : ContinuousOn f (simplex V))
    (X : Finset V) (γ : Fin l → V → Fin r) (hγ : ∀ j, IsClean f (Kq d (2 ^ s)) (γ j) X)
    (a : Fin r) :
    #(X.image fun v j => γ j v) ≤ 2 * (r ^ (d + 1) * Jq d (2 ^ s)) * ((l * r + 1) ^ (d - 1) +
      r ^ d * #{j : Fin d → Fin l | Function.Injective j ∧ ∃ v ∈ X, ∀ i, γ (j i) v ≠ a}) := by
  have h := card_profiles_le_mul_card_monomials hs hf X γ hγ a
  let E : Finset (Fin d → Fin l) := {j | Function.Injective j ∧ ∃ v ∈ X, ∀ i, γ (j i) v ≠ a}
  have h1 : ({M : Finset (Fin l × Fin r) | #M < d + 1 ∧
      ∃ v ∈ X, ∀ u ∈ M, γ u.1 v = u.2 ∧ u.2 ≠ a} : Finset _) ⊆
      ({M | #M < d - 1 + 1} : Finset _) ∪ (E ×ˢ (univ : Finset (Fin d → Fin r))).image
        fun p => univ.image fun i => (p.1 i, p.2 i) := by
    intro M hM
    obtain ⟨-, hM1, v, hvX, hv⟩ := mem_filter.1 hM
    rcases Nat.lt_or_ge (#M) (d - 1 + 1) with h2 | h2
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h2⟩)
    have hMd : #M = d := by omega
    let u : Fin d ≃ M := (M.equivFinOfCardEq hMd).symm
    refine mem_union_right _ (mem_image.2 ⟨(fun i => (u i).1.1, fun i => (u i).1.2),
      mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, fun i i' hii => ?_, v, hvX, fun i => ?_⟩,
        mem_univ _⟩, ?_⟩)
    · refine u.injective (Subtype.ext (Prod.ext hii ?_))
      rw [← (hv _ (u i).2).1, ← (hv _ (u i').2).1]
      exact congrArg (fun j => γ j v) hii
    · have h3 := hv _ (u i).2
      exact h3.1 ▸ h3.2
    · ext w
      simp only [mem_image, mem_univ, true_and, Prod.mk.eta]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (u i).2, fun hw => ⟨u.symm ⟨w, hw⟩, by simp⟩⟩
  refine h.trans (Nat.mul_le_mul_left _ ((card_le_card h1).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_filter_card_lt_le (d - 1)).trans_eq (by simp))
      (card_image_le.trans_eq ?_)))))
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- **Vertices as rows and words as tests** (the end of Section 5.1 of arXiv:2612.30206). For words
`g x` that are clean off `T x`, the tests `(x, a)` ask whether `g x v = a`, and `(x, a)` is marked
for the vertices `v ∈ T x`. The number of tests that are shattered by vertices without marks is
bounded by a number that depends only on `r`, `d` and `s`. The rows are any family `p` of
vertices. -/
theorem exists_partialVC_vertices (d : ℕ) (hr : 0 < r) (hs : r ≤ 2 ^ s) : ∃ v : ℕ,
    ∀ (V G R : Type) [Fintype V] [DecidableEq V] [Fintype R] (f : (V → ℝ) → Fin d → ℝ),
    ContinuousOn f (simplex V) → ∀ (g : G → V → Fin r) (T : G → Finset V),
    (∀ x, ∀ W, Disjoint W (T x) → IsClean f (Kq d (2 ^ s)) (g x) W) → ∀ p : R → V,
    PartialVC (fun i (u : G × Fin r) => decide (g u.1 (p i) = u.2)) (fun i u => p i ∈ T u.1) v := by
  classical
  set A : ℕ := 2 * (r ^ (d + 1) * Jq d (2 ^ s)) * (r + 1) ^ d with hA
  -- a power of two that is larger than the polynomial bound
  obtain ⟨v, hv⟩ : ∃ v : ℕ, A * (v + 1) ^ d < 2 ^ (v + 1) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt d (one_lt_two (α := ℝ))
    have h2 : (0 : ℝ) < 1 / (A + 1) := by positivity
    obtain ⟨n, hn, hn1⟩ := ((h1.eventually_lt_const h2).and (Filter.eventually_ge_atTop 1)).exists
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    refine ⟨v, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hn
    have h3 : (A : ℝ) * (v + 1) ^ d < 2 ^ (v + 1) := by
      refine lt_of_le_of_lt ?_ hn
      push_cast
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact_mod_cast h3
  refine ⟨v, fun V G R _ _ _ f hf g T hT p ω hω => ?_⟩
  let X : Finset V := {w | ∀ j, w ∉ T (ω j).1}
  have h1 := card_profiles_le_pow hr hs hf X (fun j => g (ω j).1) fun j =>
    hT _ _ (disjoint_left.2 fun w hw => (mem_filter.1 hw).2 j)
  have h2 : cleanTraces (fun i (u : G × Fin r) => decide (g u.1 (p i) = u.2))
      (fun i u => p i ∈ T u.1) ω ⊆
      (X.image fun w j => g (ω j).1 w).image fun h j => decide (h j = (ω j).2) := by
    intro t ht
    simp only [cleanTraces, mem_image, mem_filter, mem_univ, true_and] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    exact mem_image.2 ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ (p i), hi⟩), rfl⟩
  have h3 := (card_le_card h2).trans (card_image_le.trans h1)
  rw [hω, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h3
  refine absurd (h3.trans ?_) (not_le.2 hv)
  rw [hA, mul_assoc _ ((r + 1) ^ d), ← mul_pow]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ d)
  nlinarith

end TopComb.TolerantTverberg
