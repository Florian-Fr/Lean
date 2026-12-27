module

public import TopComb.KSets.Counting
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Basic.Sign.Basic
import TauCeti.Analysis.Normed.Affine.AddTorsor.Bases

/-!
# Halving facets with a common ridge

Let `n` points of `ℝ^d` be in general position, `n - d` even, and let `T` be a set of `d - 1` of the
points. A hyperplane `h = 0` that contains the points of `T` and no other point has more points on
one side, the larger side, than on the other side, the smaller side. If `r` of the points `x` for
which `T ∪ {x}` is a halving facet lie on the smaller side, then `r + 1` of these points lie on the
larger side. It follows that `T` is contained in an odd number of halving facets.

For the proof the hyperplanes through `T` are written as `h - s g = 0`, so each point `x` that is
not in `T` has a slope `s x`, and the points have the signs of `h`. A point `x` completes `T` to a
halving facet if and only if the partial sums of the signs in the order of the slopes pass through
one half of the total sum at `x`. The upward steps through this value exceed the downward steps by
one if the total sum is positive.

## Main results

* `TopComb.KSets.sum_eq_of_two_mul_sum_add_eq`: the steps of a walk through a level.
* `TopComb.KSets.mem_halvingFacets_iff_of_form`: halving facets by one equation of the hyperplane.
* `TopComb.KSets.sum_sign_halvingFacets`: the interleaving lemma as a sum of signs.
* `TopComb.KSets.ncard_halvingFacets_pos_eq_add_one`: **the interleaving lemma**.
* `TopComb.KSets.ncard_pos_sub_ncard_neg_halvingFacets`: the two numbers differ by one.
* `TopComb.KSets.odd_ncard_insert_mem_halvingFacets`: **the number of the halving facets that
  contain `T` is odd**.
* `TopComb.KSets.exists_form_forall_ne_zero`: a hyperplane through the points of `T` that contains
  no other point.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Lemma 11.3.1.
-/

public section

open Module Finset EuclideanSpace

namespace TopComb.KSets

/-! ### Steps through a level -/

/-- **Steps of a walk through a level.** Let the steps `ε i = ±1`, `i ∈ A`, be ordered by the
different numbers `s i`, and let `S` be odd. The sum of the steps that lead from one side of the
level `S / 2` to the other side is determined by the positions of `0` and of the end of the walk. -/
theorem sum_eq_of_two_mul_sum_add_eq {κ : Type*} (A : Finset κ) {s : κ → ℝ}
    (hs : Set.InjOn s A) {ε : κ → ℤ} (hε : ∀ i ∈ A, ε i = 1 ∨ ε i = -1) {S : ℤ} (hS : Odd S) :
    ∑ i ∈ A with 2 * ∑ j ∈ A with s j < s i, ε j + ε i = S, ε i =
      (if S < 2 * ∑ i ∈ A, ε i then 1 else 0) - if S < 0 then 1 else 0 := by
  classical
  induction A using Finset.induction_on_max_value s with
  | empty => simp
  | insert a A ha hmax ih =>
    have h1 : ∀ i ∈ A, s i < s a := fun i hi => (hmax i hi).lt_of_ne fun h =>
      ha (hs (mem_insert_of_mem hi) (mem_insert_self a A) h ▸ hi)
    have h2 : ∀ i ∈ A, {j ∈ insert a A | s j < s i} = {j ∈ A | s j < s i} := fun i hi => by
      rw [filter_insert, ite_eq_right (h1 i hi).not_gt]
    have h3 : {j ∈ insert a A | s j < s a} = A := by
      rw [filter_insert, ite_eq_right (lt_irrefl _), filter_true_of_mem h1]
    have h4 : {i ∈ A | 2 * ∑ j ∈ insert a A with s j < s i, ε j + ε i = S} =
        {i ∈ A | 2 * ∑ j ∈ A with s j < s i, ε j + ε i = S} :=
      filter_congr fun i hi => by rw [h2 i hi]
    have h5 := ih (hs.mono (coe_subset.2 (subset_insert a A)))
      fun i hi => hε i (mem_insert_of_mem hi)
    rw [filter_insert, h3, h4, sum_insert ha]
    obtain ⟨m, rfl⟩ := hS
    have h6 : a ∉ {i ∈ A | 2 * ∑ j ∈ A with s j < s i, ε j + ε i = 2 * m + 1} := fun h =>
      ha (mem_filter.1 h).1
    rcases hε a (mem_insert_self a A) with h | h
    all_goals
      rw [h]
      split_ifs at h5 ⊢ with h7
      all_goals first
        | omega
        | (rw [sum_insert h6, h5, h]; omega)

/-- The steps `ε i = ±1`, `i ∈ A`, with an odd sum: the steps with the same sum before and after
them have the sum `1` or `-1`, the sign of the total sum. -/
private theorem sum_eq_sign {κ : Type*} (A : Finset κ) {s : κ → ℝ} (hs : Set.InjOn s A)
    {ε : κ → ℤ} (hε : ∀ i ∈ A, ε i = 1 ∨ ε i = -1) (hS : Odd (∑ i ∈ A, ε i)) :
    ∑ i ∈ A with ∑ j ∈ A with s j < s i, ε j = ∑ j ∈ A with s i < s j, ε j, ε i =
      if 0 < ∑ i ∈ A, ε i then 1 else -1 := by
  classical
  have h1 : ∀ i ∈ A, ∑ j ∈ A with s j < s i, ε j + ε i + ∑ j ∈ A with s i < s j, ε j =
      ∑ i ∈ A, ε i := fun i hi => by
    have h2 : A = insert i ({j ∈ A | s j < s i} ∪ {j ∈ A | s i < s j}) := by
      ext j
      simp only [mem_insert, mem_union, mem_filter]
      refine ⟨fun hj => ?_, ?_⟩
      · rcases lt_trichotomy (s j) (s i) with h | h | h
        exacts [.inr (.inl ⟨hj, h⟩), .inl (hs hj hi h), .inr (.inr ⟨hj, h⟩)]
      · rintro (rfl | h | h)
        exacts [hi, h.1, h.1]
    conv_rhs => rw [h2]
    rw [sum_insert (by simp), sum_union (disjoint_filter.2 fun j _ h h' => lt_asymm h h')]
    ring
  have h2 : {i ∈ A | ∑ j ∈ A with s j < s i, ε j = ∑ j ∈ A with s i < s j, ε j} =
      {i ∈ A | 2 * ∑ j ∈ A with s j < s i, ε j + ε i = ∑ i ∈ A, ε i} :=
    filter_congr fun i hi => by
      have := h1 i hi
      constructor <;> intro <;> omega
  rw [h2, sum_eq_of_two_mul_sum_add_eq A hs hε hS]
  obtain ⟨m, hm⟩ := hS
  split_ifs <;> omega

/-! ### Halving facets by one equation -/

section Forms

variable {ι : Type*} {d : ℕ} {p : ι → EuclideanSpace ℝ (Fin d)} {T : Finset ι}
  {f h : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ}

/-- **Halving facets by one equation.** Let `f = 0` be the hyperplane through `d` points in general
position. These points are a halving facet if and only if as many points are on the side `f > 0` as
on the side `f < 0`. -/
theorem mem_halvingFacets_iff_of_form (hp : InGeneralPosition p) (hT : #T = d) (hf : f.linear ≠ 0)
    (h : ∀ i ∈ T, f (p i) = 0) :
    T ∈ halvingFacets p ↔ {i | 0 < f (p i)}.ncard = {i | f (p i) < 0}.ncard := by
  refine ⟨?_, fun h1 => ⟨hT.trans finrank_euclideanSpace_fin.symm, f, hf, h, h1⟩⟩
  rintro ⟨-, g, hg, h1, h2⟩
  obtain ⟨c, hc, rfl⟩ := exists_eq_smul hp hT hf h hg h1
  rcases hc.lt_or_gt with hc | hc
  · simpa [mul_neg_iff, mul_pos_iff, hc, hc.not_gt, eq_comm] using h2
  · simpa [mul_neg_iff, mul_pos_iff, hc, hc.not_gt] using h2

/-- The sum of the signs is the difference of the numbers of positive and negative terms. -/
private theorem sum_sign {κ : Type*} [Fintype κ] (x : κ → ℝ) :
    ∑ i, ((SignType.sign (x i) : SignType) : ℤ) =
      ({i | 0 < x i}.ncard : ℤ) - {i | x i < 0}.ncard := by
  classical
  have h1 : ∀ i, ((SignType.sign (x i) : SignType) : ℤ) =
      (if 0 < x i then 1 else 0) - if x i < 0 then 1 else 0 := fun i => by
    rcases lt_trichotomy (x i) 0 with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]
  have h2 : ∀ P : κ → Prop, [DecidablePred P] → {i | P i}.ncard = #{i | P i} := fun P _ => by
    rw [← Set.ncard_coe_finset]
    simp
  rw [sum_congr rfl fun i _ => h1 i, sum_sub_distrib, sum_boole, sum_boole, h2, h2]

variable [Finite ι]

/-- **A hyperplane through `d - 1` points in general position that contains no other point**, if
there are other points. -/
theorem exists_form_forall_ne_zero (hp : InGeneralPosition p) (hT : #T + 1 = d) {i₀ : ι}
    (hi₀ : i₀ ∉ T) : ∃ h : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, h.linear ≠ 0 ∧
      (∀ i ∈ T, h (p i) = 0) ∧ ∀ i ∉ T, h (p i) ≠ 0 := by
  classical
  have hcard : ∀ i ∉ T, #(insert i T) = d := fun i hi => (card_insert_of_notMem hi).trans hT
  obtain ⟨g, hg, hg0⟩ := exists_sideForm (by omega) hp (hcard i₀ hi₀)
  obtain ⟨u, hu⟩ : ∃ u, g.linear u ≠ 0 := by
    by_contra! h1
    exact hg (LinearMap.ext h1)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :=
    { carrier := {h | ∀ i ∈ T, h (p i) = 0}
      add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
      zero_mem' := fun i _ => rfl
      smul_mem' := fun c h hh i hi => by simp [hh i hi] }
  let F : Option {i // i ∉ T} → Dual ℝ (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) := fun o => o.elim
    { toFun := fun h => h.linear u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    fun i =>
      { toFun := fun h => h (p i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  obtain ⟨h, h1, h2⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists W F fun o => by
    rcases o with _ | ⟨i, hi⟩
    · exact ⟨g, fun i hi => hg0 i (mem_insert_of_mem hi), hu⟩
    · have hind := hp (insert i T) (by rw [hcard i hi]; omega)
      obtain ⟨c, -, h1, h2⟩ := hind.exists_continuousAffineMap_apply_affineCombination
      refine ⟨(c ⟨i, mem_insert_self i T⟩).toAffineMap, fun j hj => ?_, ?_⟩
      · exact h2 ⟨i, _⟩ ⟨j, mem_insert_of_mem hj⟩ fun h => hi (by cases h; exact hj)
      · change c ⟨i, mem_insert_self i T⟩ (p i) ≠ 0
        rw [h1 ⟨i, mem_insert_self i T⟩]
        exact one_ne_zero
  refine ⟨h, fun h0 => h2 none ?_, h1, fun i hi => h2 (some ⟨i, hi⟩)⟩
  change h.linear u = 0
  rw [h0, LinearMap.zero_apply]

/-! ### The interleaving lemma -/

omit [Finite ι] in
/-- **The interleaving lemma as a sum of signs.** Let `T` be a set of `d - 1` of `n` points in
general position in `ℝ^d`, `n - d` even, and let the affine form `h` vanish exactly at the points of
`T`. The sum of the signs of `h` at the points that complete `T` to a halving facet is `1` or `-1`,
the sign of the sum of the signs of `h` at all points. -/
theorem sum_sign_halvingFacets [Fintype ι] [DecidableEq ι] [DecidablePred (· ∈ halvingFacets p)]
    (hp : InGeneralPosition p) (hT : #T + 1 = d)
    (hn : Even (Nat.card ι + d)) (h0 : ∀ i ∈ T, h (p i) = 0)
    (h1 : ∀ i ∉ T, h (p i) ≠ 0) :
    ∑ i with insert i T ∈ halvingFacets p, ((SignType.sign (h (p i)) : SignType) : ℤ) =
      if 0 < ∑ i, ((SignType.sign (h (p i)) : SignType) : ℤ) then 1 else -1 := by
  have hcard : ∀ i ∉ T, #(insert i T) = d := fun i hi => (card_insert_of_notMem hi).trans hT
  -- the points outside of `T`
  have hA : (univ \ T).card + #T = Nat.card ι := by
    rw [card_sdiff_add_card_eq_card (subset_univ T), card_univ, Nat.card_eq_fintype_card]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ T := by
    by_contra! h2
    have h3 : univ \ T = ∅ := sdiff_eq_empty_iff_subset.2 fun i _ => h2 i
    rw [h3, card_empty] at hA
    obtain ⟨m, hm⟩ := hn
    omega
  obtain ⟨g, hg, hg0⟩ := exists_sideForm (by omega) hp (hcard i₀ hi₀)
  set ε : ι → ℤ := fun i => ((SignType.sign (h (p i)) : SignType) : ℤ) with hεdef
  let s : ι → ℝ := fun i => g (p i) / h (p i)
  have hε : ∀ i ∈ univ \ T, ε i = 1 ∨ ε i = -1 := fun i hi => by
    rcases (h1 i (by simpa using hi)).lt_or_gt with h2 | h2
    · exact .inr (by simp [ε, h2])
    · exact .inl (by simp [ε, h2])
  have hε0 : ∀ i ∈ T, ε i = 0 := fun i hi => by simp [ε, h0 i hi]
  have hsum : ∑ i, ε i = ∑ i ∈ univ \ T, ε i := by
    rw [← sum_sdiff (subset_univ T), sum_eq_zero hε0, add_zero]
  -- the hyperplane through `T` and the point `i`
  let F : ι → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ := fun i => g (p i) • h - h (p i) • g
  have hF : ∀ i j, F i (p j) = g (p i) * h (p j) - h (p i) * g (p j) := fun i j => by simp [F]
  have hF0 : ∀ i, ∀ j ∈ insert i T, F i (p j) = 0 := fun i j hj => by
    rcases mem_insert.1 hj with rfl | hj
    · rw [hF]; ring
    · rw [hF, h0 j hj, hg0 j (mem_insert_of_mem hj)]; ring
  have hFl : ∀ i ∉ T, (F i).linear ≠ 0 := fun i hi h2 => by
    have h3 : ∀ x, F i x = 0 := fun x => by
      have h4 := (F i).linear_apply_vsub x (p i)
      rw [h2, LinearMap.zero_apply, hF0 i i (mem_insert_self i T)] at h4
      simpa using h4.symm
    have h4 : g (p i) = 0 := by
      have := h3 (p i₀)
      rw [hF, hg0 i₀ (mem_insert_self i₀ T), mul_zero, sub_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (h1 i₀ hi₀)
    refine hg (LinearMap.ext fun v => ?_)
    have h5 := LinearMap.congr_fun h2 v
    simp only [F, h4, zero_smul, zero_sub, AffineMap.neg_linear, AffineMap.smul_linear,
      LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      neg_eq_zero] at h5
    exact (mul_eq_zero.1 h5).resolve_left (h1 i hi)
  have hFs : ∀ i ∉ T, ∀ j ∉ T, F i (p j) = h (p i) * h (p j) * (s i - s j) := fun i hi j hj => by
    have h2 := h1 i hi
    have h3 := h1 j hj
    rw [hF]
    simp only [s]
    field_simp
  have hs : Set.InjOn s (univ \ T : Finset ι) := fun i hi j hj hij => by
    have hi : i ∉ T := by simpa using hi
    have hj : j ∉ T := by simpa using hj
    have h2 : F i (p j) = 0 := by rw [hFs i hi j hj, hij, sub_self, mul_zero]
    rcases mem_insert.1 ((apply_eq_zero_iff hp (hcard i hi) (hFl i hi) (hF0 i)).1 h2) with h3 | h3
    exacts [h3.symm, absurd h3 hj]
  have key : ∀ i ∈ univ \ T, insert i T ∈ halvingFacets p ↔
      ∑ j ∈ univ \ T with s j < s i, ε j = ∑ j ∈ univ \ T with s i < s j, ε j := fun i hi => by
    have hi' : i ∉ T := by simpa using hi
    rw [mem_halvingFacets_iff_of_form hp (hcard i hi') (hFl i hi') (hF0 i)]
    have h2 : ∑ j, ((SignType.sign (F i (p j)) : SignType) : ℤ) =
        ε i * (∑ j ∈ univ \ T with s j < s i, ε j - ∑ j ∈ univ \ T with s i < s j, ε j) := by
      rw [← sum_sdiff (subset_univ T), sum_eq_zero (s := T) (fun j hj => by
        rw [hF0 i j (mem_insert_of_mem hj)]; simp), add_zero, sum_filter, sum_filter,
        ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [hFs i hi' j (by simpa using hj), sign_mul, sign_mul]
      rcases lt_trichotomy (s i) (s j) with h3 | h3 | h3
      · simp [ε, sign_neg (sub_neg.2 h3), h3, h3.not_gt]
      · simp [h3]
      · simp [ε, sign_pos (sub_pos.2 h3), h3, h3.not_gt]
    rw [sum_sign] at h2
    constructor
    · intro h3
      rw [h3, sub_self, eq_comm] at h2
      rcases mul_eq_zero.1 h2 with h4 | h4
      · rcases hε i hi with h5 | h5 <;> omega
      · omega
    · intro h3
      rw [h3, sub_self, mul_zero] at h2
      omega
  have h2 : (univ.filter fun i => insert i T ∈ halvingFacets p) = {i ∈ univ \ T |
      ∑ j ∈ univ \ T with s j < s i, ε j = ∑ j ∈ univ \ T with s i < s j, ε j} := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ T
    · refine iff_of_false (fun h2 => ?_) fun h2 => by simp [hi] at h2
      have h3 := h2.1
      rw [insert_eq_of_mem hi, finrank_euclideanSpace_fin] at h3
      omega
    · have hi' : i ∈ univ \ T := by simpa using hi
      rw [key i hi']
      exact ⟨fun h => ⟨hi', h⟩, fun h => h.2⟩
  rw [h2, hsum]
  refine sum_eq_sign _ hs hε ?_
  -- the number of terms is odd
  have h3 : ∀ B : Finset ι, (∀ i ∈ B, ε i = 1 ∨ ε i = -1) →
      ∃ m : ℤ, ∑ i ∈ B, ε i = 2 * m + #B := fun B => by
    induction B using Finset.induction_on with
    | empty => exact fun _ => ⟨0, by simp⟩
    | insert a B ha ih =>
      intro hB
      obtain ⟨m, hm⟩ := ih fun i hi => hB i (mem_insert_of_mem hi)
      rw [sum_insert ha, hm, card_insert_of_notMem ha]
      push_cast
      rcases hB a (mem_insert_self a B) with h3 | h3
      · exact ⟨m, by rw [h3]; ring⟩
      · exact ⟨m - 1, by rw [h3]; ring⟩
  obtain ⟨m, hm⟩ := h3 _ hε
  obtain ⟨l, hl⟩ := hn
  exact ⟨m + l - d, by rw [hm]; omega⟩

variable [DecidableEq ι]

/-- **The two numbers of the interleaving lemma differ by one.** Let `n` points of `ℝ^d` be in
general position, `n - d` even, let `T` consist of `d - 1` of them, and let the hyperplane `h = 0`
contain the points of `T` and no other point. The numbers of the points on the sides `h > 0` and
`h < 0` that complete `T` to a halving facet differ by one, and the larger number belongs to the
side with more points. -/
theorem ncard_pos_sub_ncard_neg_halvingFacets (hp : InGeneralPosition p) (hT : #T + 1 = d)
    (hn : Even (Nat.card ι + d)) (h0 : ∀ i ∈ T, h (p i) = 0)
    (h1 : ∀ i ∉ T, h (p i) ≠ 0) :
    ({i | insert i T ∈ halvingFacets p ∧ 0 < h (p i)}.ncard : ℤ) -
        {i | insert i T ∈ halvingFacets p ∧ h (p i) < 0}.ncard =
      if {i | h (p i) < 0}.ncard < {i | 0 < h (p i)}.ncard then 1 else -1 := by
  classical
  have := Fintype.ofFinite ι
  have h2 := sum_sign_halvingFacets hp hT hn h0 h1
  have h3 : ∑ i with insert i T ∈ halvingFacets p, ((SignType.sign (h (p i)) : SignType) : ℤ) =
      ({i | insert i T ∈ halvingFacets p ∧ 0 < h (p i)}.ncard : ℤ) -
        {i | insert i T ∈ halvingFacets p ∧ h (p i) < 0}.ncard := by
    have h4 := sum_sign fun i => if insert i T ∈ halvingFacets p then h (p i) else 0
    have h5 : ∀ i, (0 < if insert i T ∈ halvingFacets p then h (p i) else 0) ↔
        insert i T ∈ halvingFacets p ∧ 0 < h (p i) := fun i => by
      split_ifs with h5 <;> simp [h5]
    have h6 : ∀ i, (if insert i T ∈ halvingFacets p then h (p i) else 0) < 0 ↔
        insert i T ∈ halvingFacets p ∧ h (p i) < 0 := fun i => by
      split_ifs with h5 <;> simp [h5]
    simp only [h5, h6] at h4
    rw [← h4, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [← h3, h2, sum_sign]
  simp only [sub_pos, Nat.cast_lt]

/-- **The interleaving lemma for halving facets.** Let `n` points of `ℝ^d` be in general position,
`n - d` even, let `T` consist of `d - 1` of them, and let the hyperplane `h = 0` contain the points
of `T` and no other point. Let the side `h > 0` be the one that contains more points. If `r` points
on the smaller side complete `T` to a halving facet, then `r + 1` points on the larger side do. -/
theorem ncard_halvingFacets_pos_eq_add_one (hp : InGeneralPosition p) (hT : #T + 1 = d)
    (hn : Even (Nat.card ι + d)) (h0 : ∀ i ∈ T, h (p i) = 0)
    (h1 : ∀ i ∉ T, h (p i) ≠ 0) (hlt : {i | h (p i) < 0}.ncard < {i | 0 < h (p i)}.ncard) :
    {i | insert i T ∈ halvingFacets p ∧ 0 < h (p i)}.ncard =
      {i | insert i T ∈ halvingFacets p ∧ h (p i) < 0}.ncard + 1 := by
  have := ncard_pos_sub_ncard_neg_halvingFacets hp hT hn h0 h1
  rw [ite_eq_left hlt] at this
  omega

/-- **The number of halving facets that contain `d - 1` given points is odd**, for `n` points in
general position in `ℝ^d` with `n - d` even. -/
theorem odd_ncard_insert_mem_halvingFacets (hp : InGeneralPosition p) (hT : #T + 1 = d)
    (hn : Even (Nat.card ι + d)) : Odd {i | insert i T ∈ halvingFacets p}.ncard := by
  have := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ T := by
    by_contra! h2
    have h3 : #T = Nat.card ι := by
      rw [Nat.card_eq_fintype_card, card_eq_iff_eq_univ]
      exact eq_univ_iff_forall.2 h2
    obtain ⟨m, hm⟩ := hn
    omega
  obtain ⟨h, -, h0, h1⟩ := exists_form_forall_ne_zero hp hT hi₀
  have h2 := ncard_pos_sub_ncard_neg_halvingFacets hp hT hn h0 h1
  have h3 : {i | insert i T ∈ halvingFacets p} =
      {i | insert i T ∈ halvingFacets p ∧ 0 < h (p i)} ∪
        {i | insert i T ∈ halvingFacets p ∧ h (p i) < 0} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨fun h4 => ?_, fun h4 => h4.elim And.left And.left⟩
    have hi : i ∉ T := fun hi => by
      have h5 := h4.1
      rw [insert_eq_of_mem hi, finrank_euclideanSpace_fin] at h5
      omega
    rcases (h1 i hi).lt_or_gt with h5 | h5
    exacts [.inr ⟨h4, h5⟩, .inl ⟨h4, h5⟩]
  have h4 : Disjoint {i | insert i T ∈ halvingFacets p ∧ 0 < h (p i)}
      {i | insert i T ∈ halvingFacets p ∧ h (p i) < 0} :=
    Set.disjoint_left.2 fun i h4 h5 => lt_asymm h4.2 h5.2
  rw [h3, Set.ncard_union_eq h4 (Set.toFinite _) (Set.toFinite _)]
  split_ifs at h2 with h4
  · exact ⟨{i | insert i T ∈ halvingFacets p ∧ h (p i) < 0}.ncard, by omega⟩
  · exact ⟨{i | insert i T ∈ halvingFacets p ∧ 0 < h (p i)}.ncard, by omega⟩

end Forms

end TopComb.KSets
