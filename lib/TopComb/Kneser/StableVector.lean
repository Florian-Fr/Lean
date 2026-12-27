module

public import TopComb.Kneser.Stable
public import TopComb.Kneser.StableVectorInsertion

/-!
# Kneser graphs of sets with prescribed gaps

For a vector `s = (s_1, …, s_k)` a set `X = {x_1 < ⋯ < x_k}` in `[n]` is `s`-stable if
`x_{i+1} - x_i ≥ s_i` for `i < k` and `n + x_1 - x_k ≥ s_k` (`IsVectorStable`). A. Daneshpajouh and
J. Osztényi showed that the Kneser graph of the `s`-stable sets has chromatic number
`n - (s_1 + ⋯ + s_{k-1})` if `s_1, …, s_{k-1} ≥ 2` and `s_k = 2`; for `s_i = 2` this is Schrijver's
theorem. The result is used in arXiv:2607.12912 for the vector `(3, …, 3, 2)`.

* `familyChromatic_isVectorStable`: the chromatic number for all such vectors.
* `not_familyColorable_isVectorStable`: the lower bound, as a statement on colorings.
* `familyChromatic_isVectorStable_three`: the vector `(3, …, 3, 2)`, Theorem 4.2 of
  arXiv:2607.12912.

For the lower bound let `D = n - (s_1 + ⋯ + s_{k-1}) - 2`. By
`StableVector.exists_odd_map_alternating` there is an odd map from `S^D` to `ℝⁿ` such that the
coordinates of every image have `2k` alternating signs in places `p_0 < ⋯ < p_{2k-1}` with
`p_{2i} - p_{2i-1} ≥ s_i - 1`. The places with a positive sign form an `s`-stable set. So the box
complex of the Kneser graph has coindex at least `D` (`Lovasz.coindexGE_boxComplex_of_weights`), and
the chromatic number is at least `D + 2`. For the upper bound a set gets its least element as color.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Examples

namespace TopComb

/-- `σ ⊆ [n]` is `s`-stable for the vector `s = (s_0, …, s_{k-1})` (arXiv:2607.12912, Section 4): it
has `k` elements `x_0 < ⋯ < x_{k-1}` with `x_{i+1} - x_i ≥ s_i` for `i + 1 < k` and
`n + x_0 - x_{k-1} ≥ s_{k-1}`. -/
def IsVectorStable {n k : ℕ} (s : Fin k → ℕ) (σ : Finset (Fin n)) : Prop :=
  ∃ h : σ.card = k,
    (∀ i j : Fin k, (i : ℕ) + 1 = j →
      (σ.orderEmbOfFin h i : ℕ) + s i ≤ σ.orderEmbOfFin h j) ∧
    ∀ i j : Fin k, (i : ℕ) = 0 → (j : ℕ) + 1 = k →
      (σ.orderEmbOfFin h j : ℕ) + s j ≤ n + σ.orderEmbOfFin h i

/-- The `s`-stable sets are the images of the increasing sequences with gaps `s`. -/
theorem isVectorStable_iff {n k : ℕ} {s : Fin k → ℕ} {σ : Finset (Fin n)} :
    IsVectorStable s σ ↔ ∃ a : Fin k → Fin n, StrictMono a ∧ univ.image a = σ ∧
      (∀ i j : Fin k, (i : ℕ) + 1 = j → (a i : ℕ) + s i ≤ a j) ∧
      ∀ i j : Fin k, (i : ℕ) = 0 → (j : ℕ) + 1 = k → (a j : ℕ) + s j ≤ n + a i := by
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨σ.orderEmbOfFin h, (σ.orderEmbOfFin h).strictMono, image_orderEmbOfFin_univ σ h, h1, h2⟩
  · rintro ⟨a, ha, rfl, h1, h2⟩
    have hcard : (univ.image a).card = k := by
      rw [card_image_of_injective _ ha.injective, card_fin]
    have h3 : a = (univ.image a).orderEmbOfFin hcard :=
      orderEmbOfFin_unique hcard (fun i => mem_image_of_mem a (mem_univ i)) ha
    refine ⟨hcard, ?_, ?_⟩
    · rw [← h3]
      exact h1
    · rw [← h3]
      exact h2

theorem IsVectorStable.card_eq {n k : ℕ} {s : Fin k → ℕ} {σ : Finset (Fin n)}
    (h : IsVectorStable s σ) : σ.card = k :=
  h.1

/-- If every member of a family contains one of the first `m` elements of `[n]`, the Kneser graph of
the family has a proper coloring with `m` colors: a set gets one of these elements as color. -/
theorem familyColorable_two_of_exists_lt {n m : ℕ} {F : Set (Finset (Fin n))}
    (h : ∀ σ ∈ F, ∃ x ∈ σ, x.val < m) : FamilyColorable 2 m F := by
  refine (familyColorable_iff_cover (by decide)).2
    ⟨fun i => {σ | ∃ x ∈ σ, x.val = i.val}, fun i σ hσ hd => ?_, fun σ hσ => ?_⟩
  · obtain ⟨x, hx, hxi⟩ := hσ 0
    obtain ⟨y, hy, hyi⟩ := hσ 1
    have hxy : x = y := Fin.ext (hxi.trans hyi.symm)
    exact disjoint_left.1 (hd 0 1 (by decide)) hx (hxy ▸ hy)
  · obtain ⟨x, hx, hxm⟩ := h σ hσ
    exact Set.mem_iUnion.2 ⟨⟨x, hxm⟩, x, hx, rfl⟩

namespace StableVector

/-- The signs of an alternating sequence at the even and at the odd places. -/
theorem IsAlternating.sign {L : ℕ} {d : ℕ → ℕ} {v : ℕ → ℝ} {p : ℕ → ℕ}
    (h : IsAlternating L d v p) {i : ℕ} (hi : 2 * i + 1 < L) :
    0 < v (p 0) * v (p (2 * i)) ∧ v (p 0) * v (p (2 * i + 1)) < 0 := by
  have key {a b c : ℝ} (hab : 0 < a * b) (hbc : b * c < 0) : a * c < 0 := by
    by_contra! h
    nlinarith [mul_nonneg h (mul_self_nonneg b), mul_neg_of_pos_of_neg hab hbc]
  have key' {a b c : ℝ} (hab : a * b < 0) (hbc : b * c < 0) : 0 < a * c := by
    have := key (a := -a) (b := b) (c := c) (by linarith) hbc
    linarith
  induction i with
  | zero =>
    have h1 : 0 < v (p 0) * v (p 0) := mul_self_pos.2 (h.ne_zero (by omega) (by omega))
    exact ⟨h1, key h1 (h 0 hi).2⟩
  | succ i ih =>
    have h1 := key' (ih (by omega)).2 (h (2 * i + 1) (by omega)).2
    exact ⟨h1, key h1 (h (2 * i + 2) hi).2⟩

/-- An alternating sequence of `2 (k + 1)` places before `n`, in which the step from the place
`2 i + 1` to the next one is at least `s i - 1`, has `k + 1` places with positive values whose gaps
are at least `s i` and whose last gap, around the end of `[n]`, is at least two. -/
theorem IsAlternating.exists_pos {n k : ℕ} {s d : ℕ → ℕ} {v : ℕ → ℝ} {p : ℕ → ℕ}
    (hd0 : ∀ i, 1 ≤ d i) (hd : ∀ i, s i ≤ d (2 * i + 1) + 1) (hv : ∀ i, n ≤ i → v i = 0)
    (h : IsAlternating (2 * (k + 1)) d v p) :
    ∃ a : ℕ → ℕ, (∀ i ≤ k, 0 < v (a i)) ∧ (∀ i < k, a i + s i ≤ a (i + 1) ∧ a i < a (i + 1)) ∧
      a k + 2 ≤ n + a 0 := by
  have hlt {i : ℕ} (hi : i < 2 * (k + 1)) : p i < n := by
    by_contra! hle
    exact h.ne_zero (by omega) hi (hv _ hle)
  have hstep {i : ℕ} (hi : i + 1 < 2 * (k + 1)) : p i + 1 ≤ p (i + 1) :=
    (Nat.add_le_add_left (hd0 i) _).trans (h i hi).1
  have h0 : v (p 0) ≠ 0 := h.ne_zero (by omega) (by omega)
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · refine ⟨fun i => p (2 * i + 1), fun i hi => ?_, fun i hi => ?_, ?_⟩
    · exact pos_of_mul_neg_right (h.sign (i := i) (by omega)).2 hneg.le
    · have h1 := (h (2 * i + 1) (by omega)).1
      have h2 := hstep (i := 2 * i + 2) (by omega)
      have h3 := hd i
      have h4 := hd0 (2 * i + 1)
      dsimp only
      rw [show 2 * (i + 1) + 1 = 2 * i + 2 + 1 by ring]
      rw [show 2 * i + 1 + 1 = 2 * i + 2 by ring] at h1
      omega
    · have h1 := hstep (i := 0) (by omega)
      have h2 := hlt (i := 2 * k + 1) (by omega)
      simp only [Nat.mul_zero, Nat.zero_add] at *
      omega
  · refine ⟨fun i => p (2 * i), fun i hi => ?_, fun i hi => ?_, ?_⟩
    · exact pos_of_mul_pos_right (h.sign (i := i) (by omega)).1 hpos.le
    · have h1 := (h (2 * i + 1) (by omega)).1
      have h2 := hstep (i := 2 * i) (by omega)
      have h3 := hd i
      have h4 := hd0 (2 * i + 1)
      simp only [show 2 * (i + 1) = 2 * i + 1 + 1 by ring] at *
      omega
    · have h1 := hstep (i := 2 * k) (by omega)
      have h2 := hlt (i := 2 * k + 1) (by omega)
      dsimp only
      omega

/-- An odd continuous map from `S^D` to `ℝⁿ` for which every image has positive coordinates at the
elements of some member of `F` bounds the number of colors of the Kneser graph of `F` from below by
`D + 2`. -/
theorem le_of_familyColorable_of_odd_map {n D c : ℕ} {F : Set (Finset (Fin n))} (hF : ∅ ∉ F)
    {v : Fin n → Sphere D → ℝ} (hc : ∀ i, Continuous (v i)) (hneg : ∀ i x, v i (-x) = -v i x)
    (hpos : ∀ x, ∃ σ ∈ F, ∀ i ∈ σ, 0 < v i x) (h : FamilyColorable 2 c F) : D + 2 ≤ c := by
  classical
  let w (σ : F) (x : Sphere D) : ℝ := ∏ i ∈ σ.val, max (v i x) 0
  have hw {σ : F} {x} : w σ x ≠ 0 ↔ ∀ i ∈ σ.val, 0 < v i x := by
    refine ⟨fun h i hi => ?_, fun h => (prod_pos fun i hi => lt_max_of_lt_left (h i hi)).ne'⟩
    by_contra! hle
    exact h (prod_eq_zero hi (max_eq_right hle))
  have h1 : Z2.CoindexGE (Lovasz.boxComplex (kneserGraph F)).Realization D := by
    refine Lovasz.coindexGE_boxComplex_of_weights w
      (fun σ => continuous_finsetProd _ fun i _ => (hc i).max continuous_const)
      (fun σ x => prod_nonneg fun _ _ => le_max_right _ _) (fun σ τ x h1 h2 => ?_) fun x => ?_
    · rw [hw] at h1 h2
      have hdisj : Disjoint σ.val τ.val := disjoint_left.2 fun i hi hj => by
        have := h1 i hi
        have := h2 i hj
        rw [hneg] at this
        linarith
      refine ⟨?_, hdisj⟩
      rintro rfl
      have h0 : σ.val = ∅ := disjoint_self.1 hdisj
      exact hF (h0 ▸ σ.property)
    · obtain ⟨σ, hσ, h2⟩ := hpos x
      exact ⟨⟨σ, hσ⟩, hw.2 h2⟩
  obtain ⟨x⟩ : Nonempty (Sphere D) := inferInstance
  obtain ⟨σ, hσ, -⟩ := hpos x
  have : Nonempty F := ⟨⟨σ, hσ⟩⟩
  have h2 := (Lovasz.le_chromaticNumber_of_coindexGE h1).trans
    ((familyColorable_two_iff hF).1 h).chromaticNumber_le
  exact_mod_cast h2

/-- The sum of the additional steps for the gaps `s 0, …, s (k - 1)`. -/
theorem sum_steps {s : ℕ → ℕ} (hs : ∀ i, 2 ≤ s i) (k : ℕ) :
    ∑ j ∈ range (2 * k + 1), ((if j % 2 = 1 then s (j / 2) - 1 else 1) - 1) + 2 * k =
      ∑ i ∈ range k, s i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ (fun i => s i), ← ih]
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    have h3 : ¬ (2 * k + 1 + 1) % 2 = 1 := by omega
    have := hs k
    simp only [h1, h2, h3, ite_true, ite_false]
    omega

end StableVector

open StableVector

variable {n k : ℕ}

/-- **Lower bound for vector-stable sets** (A. Daneshpajouh and J. Osztényi; used in Section 4 of
arXiv:2607.12912). For `s_0, …, s_{k-1} ≥ 2`, `s_k = 2` and `n ≥ s_0 + ⋯ + s_k`, a proper coloring
of the Kneser graph of the `s`-stable `(k + 1)`-subsets of `[n]` has at least
`n - (s_0 + ⋯ + s_{k-1})` colors. -/
theorem not_familyColorable_isVectorStable {s : Fin (k + 1) → ℕ} (hs : ∀ i, 2 ≤ s i)
    (hlast : s (Fin.last k) = 2) (hn : ∑ i, s i ≤ n) {c : ℕ}
    (hc : c < n - ∑ i : Fin k, s i.castSucc) :
    ¬ FamilyColorable 2 c {σ : Finset (Fin n) | IsVectorStable s σ} := by
  intro h
  rw [Fin.sum_univ_castSucc, hlast] at hn
  let s' (i : ℕ) : ℕ := if h : i < k + 1 then s ⟨i, h⟩ else 2
  have hs' (i : ℕ) : 2 ≤ s' i := by
    unfold s'
    split_ifs
    exacts [hs _, le_rfl]
  have hs'i (i : Fin (k + 1)) : s' i = s i := dite_eq_left i.isLt
  have hsum : ∑ i ∈ range k, s' i = ∑ i : Fin k, s i.castSucc := by
    rw [sum_range]
    exact sum_congr rfl fun i _ => hs'i i.castSucc
  let d (j : ℕ) : ℕ := if j % 2 = 1 then s' (j / 2) - 1 else 1
  have hd0 (j : ℕ) : 1 ≤ d j := by
    have := hs' (j / 2)
    simp only [d]
    split_ifs <;> omega
  have hd (i : ℕ) : s' i ≤ d (2 * i + 1) + 1 := by
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp only [d, h1, h2, ite_true]
    omega
  obtain ⟨v, hv, hneg, h0, halt⟩ := exists_odd_map_alternating
    (n - ∑ i : Fin k, s i.castSucc - 2) (L := 2 * (k + 1)) (by omega) hd0
  have hN : n - ∑ i : Fin k, s i.castSucc - 2 + 2 * (k + 1) +
      ∑ j ∈ range (2 * (k + 1) - 1), (d j - 1) = n := by
    have := sum_steps hs' k
    rw [hsum] at this
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    simp only [d]
    omega
  rw [hN] at h0
  have hF : (∅ : Finset (Fin n)) ∉ {σ : Finset (Fin n) | IsVectorStable s σ} := fun h => by
    simpa using IsVectorStable.card_eq h
  have h1 := le_of_familyColorable_of_odd_map hF (v := fun i x => v x i) (fun i => hv i)
    (fun i x => by simp [hneg]) (fun x => ?_) h
  · omega
  obtain ⟨p, hp⟩ := halt x
  obtain ⟨a, ha0, ha, hak⟩ := hp.exists_pos hd0 hd (h0 x)
  have han {i : ℕ} (hi : i ≤ k) : a i < n := by
    by_contra! hle
    exact (ha0 i hi).ne' (h0 x _ hle)
  let b (i : Fin (k + 1)) : Fin n := ⟨a i, han (Nat.lt_succ_iff.1 i.isLt)⟩
  refine ⟨univ.image b, isVectorStable_iff.2 ⟨b, ?_, rfl, ?_, ?_⟩, ?_⟩
  · exact Fin.strictMono_iff_lt_succ.2 fun i => (ha i i.isLt).2
  · intro i j hij
    have := (ha i (by omega)).1
    rw [hs'i, hij] at this
    exact this
  · intro i j hi hj
    obtain rfl : j = Fin.last k := Fin.ext (by simpa using hj)
    simpa [b, hi, hlast] using hak
  · intro i hi
    obtain ⟨j, -, rfl⟩ := mem_image.1 hi
    exact ha0 j (Nat.lt_succ_iff.1 j.isLt)

/-- The upper bound for vector-stable sets: a set gets its least element as color, and the least
element of an `s`-stable set is less than `n - (s_0 + ⋯ + s_{k-1})`. -/
theorem familyColorable_isVectorStable (s : Fin (k + 1) → ℕ) :
    FamilyColorable 2 (n - ∑ i : Fin k, s i.castSucc)
      {σ : Finset (Fin n) | IsVectorStable s σ} := by
  refine familyColorable_two_of_exists_lt fun σ hσ => ?_
  obtain ⟨a, -, rfl, ha, -⟩ := isVectorStable_iff.1 hσ
  refine ⟨a 0, mem_image_of_mem a (mem_univ 0), ?_⟩
  have h1 : ∀ m (hm : m ≤ k), (a 0 : ℕ) +
      ∑ i : Fin m, s (Fin.castLE (by omega) i.castSucc) ≤ a ⟨m, by omega⟩ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have h2 := ih (by omega)
      have h3 := ha ⟨m, by omega⟩ ⟨m + 1, by omega⟩ rfl
      rw [Fin.sum_univ_castSucc, ← add_assoc]
      exact (Nat.add_le_add_right h2 _).trans h3
  have h2 := h1 k le_rfl
  have h3 := (a ⟨k, by omega⟩).isLt
  simp only [Fin.castLE_rfl, id_eq] at h2
  omega

/-- **The chromatic number of vector-stable Kneser graphs** (A. Daneshpajouh and J. Osztényi; used
in Section 4 of arXiv:2607.12912). For `s_0, …, s_{k-1} ≥ 2`, `s_k = 2` and `n ≥ s_0 + ⋯ + s_k`, the
Kneser graph of the `s`-stable `(k + 1)`-subsets of `[n]` has chromatic number
`n - (s_0 + ⋯ + s_{k-1})`. For `s = (2, …, 2)` this is Schrijver's theorem. -/
theorem familyChromatic_isVectorStable {s : Fin (k + 1) → ℕ} (hs : ∀ i, 2 ≤ s i)
    (hlast : s (Fin.last k) = 2) (hn : ∑ i, s i ≤ n) :
    familyChromatic 2 {σ : Finset (Fin n) | IsVectorStable s σ} =
      n - ∑ i : Fin k, s i.castSucc := by
  refine le_antisymm (familyChromatic_le (familyColorable_isVectorStable s)) ?_
  refine le_familyChromatic le_rfl (fun h => by simpa using IsVectorStable.card_eq h) fun c hc => ?_
  by_contra! hlt
  exact not_familyColorable_isVectorStable hs hlast hn hlt hc

/-- The `k`-vector `(3, …, 3, 2)`. -/
def threeVector (k : ℕ) (i : Fin k) : ℕ := if (i : ℕ) + 1 = k then 2 else 3

/-- The lower bound for the vector `(3, …, 3, 2)`: for `k ≥ 1` and `n ≥ 3k - 1` there is no proper
coloring with fewer than `n - 3k + 3` colors. -/
theorem not_familyColorable_isVectorStable_three (hk : 1 ≤ k) (hn : 3 * k ≤ n + 1) {c : ℕ}
    (hc : c + 3 * k < n + 3) :
    ¬ FamilyColorable 2 c {σ : Finset (Fin n) | IsVectorStable (threeVector k) σ} := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have h1 (i : Fin k) : threeVector (k + 1) i.castSucc = 3 := by
    simp [threeVector, i.isLt.ne]
  have h2 : threeVector (k + 1) (Fin.last k) = 2 := by simp [threeVector]
  refine not_familyColorable_isVectorStable (fun i => ?_) h2 ?_ ?_
  · unfold threeVector
    split_ifs <;> omega
  · rw [Fin.sum_univ_castSucc, h2]
    simp only [h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  · simp only [h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega

/-- **The vector `(3, …, 3, 2)`** (Theorem 4.2 of arXiv:2607.12912, due to A. Daneshpajouh and
J. Osztényi): for `k ≥ 1` and `n ≥ 3k - 1` the Kneser graph of the `k`-subsets of `[n]` that are
stable for the `k`-vector `(3, …, 3, 2)` has chromatic number `n - 3k + 3`. -/
theorem familyChromatic_isVectorStable_three (hk : 1 ≤ k) (hn : 3 * k ≤ n + 1) :
    familyChromatic 2 {σ : Finset (Fin n) | IsVectorStable (threeVector k) σ} = n + 3 - 3 * k := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have h1 (i : Fin k) : threeVector (k + 1) i.castSucc = 3 := by
    simp [threeVector, i.isLt.ne]
  have h2 : threeVector (k + 1) (Fin.last k) = 2 := by simp [threeVector]
  rw [familyChromatic_isVectorStable (fun i => ?_) h2 ?_]
  · simp only [h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  · rw [Fin.sum_univ_castSucc, h2]
    simp only [h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  · unfold threeVector
    split_ifs <;> omega

end TopComb
