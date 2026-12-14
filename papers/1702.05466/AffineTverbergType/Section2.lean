module

public import AffineTverbergType.Defs
public import TopComb.Prescribable.Balanced
public import AdmissiblePrescribable.Results.Final

@[expose] public section

/-!
# §2: the Tverberg admissible-prescribable problem

* Theorem 2.7 (`theorem_2_7`): the first half of Conjecture 2.3 (colorful partitions occur,
  `PorStatement`) implies the affine AP conjecture; with Pór's theorem
  (`exists_dense_occurs_of_colorful`) the affine AP conjecture holds (`affAPConjEq`). Theorem 2.5
  (`theorem_2_5`, `d ≤ 3`) is a special case.
* Theorem 2.8 (`theorem_2_8`): prescribable tuples have `dᵢ ≥ (r-1)(d-1)/r`.
* Corollary 2.9: for `d = 3` and every `r ≥ 3`, `(1, 2, 3, …, 3)` is Tverberg admissible and
  affinely prescribable but not prescribable (`corollary_2_9`, `corollary_2_9_tup123`); so the AP
  conjecture fails (`corollary_2_9_not_APConj`), and so does the continuous relaxation of the
  first half of Conjecture 2.3 (`corollary_2_9_not_topBLN`), whose affine form holds
  (`topBLN_affine`).
* Lemma 2.10 (`lemma_2_10`): the constraint map, for every balanced tuple.
* Lemma 2.11 (`lemma_2_11`): Özaydin's theorem, for every `N ≥ (r-1)(d+2)`.
* Theorem 2.12 (`theorem_2_12`): the balanced case of the AP conjecture, at
  `N = (r-1)(d+2)`, with exact dimensions.
* Corollary 2.13 (`corollary_2_13`).

The proofs use the final results of the formalization of arXiv:2612.02152
(`AdmissiblePrescribable.Final`), which prescribe dimensions `≤ dᵢ`, and the library's
equivalence of the exact and `≤`-forms (`topPrescribableEq_iff`, `affPrescribableEq_iff_points`).
-/

noncomputable section

open Finset

namespace AffineTverbergType
open TopComb AdmissiblePrescribable

variable {r d : ℕ}

/-! ### Theorems 2.7 and 2.5: the affine AP conjecture -/

/-- Given the first half of Conjecture 2.3 (`PorStatement r d`), every tuple with
`⌊d/2⌋ ≤ dᵢ ≤ d` and `∑ dᵢ = (r-1)d`, in any order, is affinely Tverberg prescribable. -/
theorem affPrescribableEq_of_porInput (hr : 2 ≤ r) (por : PorStatement r d) {dd : Fin r → ℕ}
    (hdd : ∀ i, d / 2 ≤ dd i ∧ dd i ≤ d) (hsum : ∑ i, dd i = (r - 1) * d) :
    AffPrescribableEq r d dd :=
  affPrescribableEq_iff_points.2 (AdmissiblePrescribable.theorem_9_2 hr por hdd hsum)

/-- **Theorem 2.7**: Conjecture 2.3 (its first half, that colorful partitions occur:
`∀ r d, PorStatement r d`) implies Conjecture 2.2 (the affine AP conjecture). -/
theorem theorem_2_7 (por : ∀ r d, PorStatement r d) : AffAPConjEq :=
  fun r d _ hr _ h => affPrescribableEq_of_porInput hr (por r d) h.2.1 h.2.2

/-- Every tuple with `⌊d/2⌋ ≤ dᵢ ≤ d` and `∑ dᵢ = (r-1)d`, in any order, is affinely Tverberg
prescribable (Theorem 2.7 with Pór's theorem). -/
theorem affPrescribableEq_of_bounds (hr : 2 ≤ r) {dd : Fin r → ℕ}
    (hdd : ∀ i, d / 2 ≤ dd i ∧ dd i ≤ d) (hsum : ∑ i, dd i = (r - 1) * d) :
    AffPrescribableEq r d dd :=
  affPrescribableEq_of_porInput hr (exists_dense_occurs_of_colorful r d) hdd hsum

/-- **Conjecture 2.2 holds** (the affine AP conjecture): Theorem 2.7 with Pór's theorem
(`exists_dense_occurs_of_colorful`), the first half of Conjecture 2.3. -/
theorem affAPConjEq : AffAPConjEq :=
  theorem_2_7 exists_dense_occurs_of_colorful

/-- **Theorem 2.5**: the affine AP conjecture holds in dimensions `d ≤ 3`. -/
theorem theorem_2_5 : ∀ (r d : ℕ) (dd : Fin r → ℕ), 2 ≤ r → 1 ≤ d → d ≤ 3 →
    TvAdmissible r d dd → AffPrescribableEq r d dd :=
  fun r d dd hr hd _ h => affAPConjEq r d dd hr hd h

/-! ### Theorem 2.8 -/

/-- **Theorem 2.8**: if `(d₁, …, d_r)` is Tverberg prescribable for `r` and `d`, then
`dᵢ ≥ (r-1)(d-1)/r` for all `i`. -/
theorem theorem_2_8 {dd : Fin r → ℕ} (h : TopPrescribableEq r d dd) (i : Fin r) :
    (r - 1) * (d - 1) ≤ r * dd i :=
  Final.theorem_4_1 (topPrescribableEq_iff.1 h) i

/-! ### Corollary 2.9 -/

theorem tvAdmissible_tup123 (hr : 2 ≤ r) : TvAdmissible r 3 (tup123 r) := by
  refine ⟨fun i j hij => ?_, fun i => ?_, ?_⟩
  · have : (i : ℕ) ≤ j := hij
    simp only [tup123]
    split_ifs <;> omega
  · simp only [tup123]
    split_ifs <;> norm_num
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [tup123, Fin.val_zero, Fin.val_succ, ite_true, Fin.succ_zero_eq_one, Fin.val_one,
      add_eq_zero, one_ne_zero, and_false, ite_false, Nat.add_eq_right,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega

theorem not_topPrescribable_tup123 (hr : 3 ≤ r) : ¬ TopPrescribable r 3 (tup123 r) := fun h => by
  have := Final.theorem_4_1 h ⟨0, by omega⟩
  simp only [tup123, ite_true] at this
  omega

/-- **Corollary 2.9** for the tuple `(1, 2, 3, …, 3)`: for `d = 3` and `r ≥ 3` it is Tverberg
admissible and affinely Tverberg prescribable, but not Tverberg prescribable. -/
theorem corollary_2_9_tup123 (hr : 3 ≤ r) :
    TvAdmissible r 3 (tup123 r) ∧ AffPrescribableEq r 3 (tup123 r) ∧
      ¬ TopPrescribableEq r 3 (tup123 r) := by
  have h := tvAdmissible_tup123 (r := r) (by omega)
  exact ⟨h, theorem_2_5 r 3 _ (by omega) (by norm_num) le_rfl h,
    fun h' => not_topPrescribable_tup123 hr (topPrescribableEq_iff.1 h')⟩

/-- **Corollary 2.9**: in dimension `d = 3` and for every `r ≥ 3` there is a Tverberg admissible
`r`-tuple that is affinely Tverberg prescribable but not Tverberg prescribable. -/
theorem corollary_2_9 (hr : 3 ≤ r) :
    ∃ dd : Fin r → ℕ, TvAdmissible r 3 dd ∧ AffPrescribableEq r 3 dd ∧
      ¬ TopPrescribableEq r 3 dd :=
  ⟨_, corollary_2_9_tup123 hr⟩

/-- **Corollary 2.9**: Conjecture 2.1 (the AP conjecture) is wrong. For every prime power
`r ≥ 3` its instance at `r` and `d = 3` fails (`corollary_2_9`). -/
theorem corollary_2_9_not_APConj : ¬ APConj := fun h =>
  (corollary_2_9_tup123 le_rfl).2.2
    (h 3 3 _ Nat.prime_three.isPrimePow (by norm_num) (corollary_2_9_tup123 le_rfl).1)

/-- If a partition with classes of sizes `dᵢ + 1` occurs for every continuous map on `Δ_N`,
then `(d₁, …, d_r)` is Tverberg prescribable at `N`. -/
theorem topPrescribableEqAt_of_topOccurs {n N : ℕ} {c : Fin n → Fin r} {dd : Fin r → ℕ}
    (hc : ∀ i, #{k | c k = i} = dd i + 1)
    (h : ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) → TopOccurs c f) :
    TopPrescribableEqAt r d N dd := fun f hf => by
  obtain ⟨e, hm⟩ := h f hf
  refine ⟨_, ⟨fun i => by rw [card_map, hc i], fun i j hij => ?_⟩, hm⟩
  rw [disjoint_map]
  exact disjoint_filter.2 fun k _ h1 h2 => hij (h1.symm.trans h2)

/-- **Corollary 2.9**: the continuous relaxation of Conjecture 2.3 (its first half) is wrong for
every `r ≥ 3`, in dimension `d = 3`. A colorful partition with classes of sizes
`2, 3, 4, …, 4` (`exists_colorful`) occurring for every continuous map would make
`(1, 2, 3, …, 3)` prescribable. -/
theorem corollary_2_9_not_topBLN (hr : 3 ≤ r) : ¬ TopBLN r 3 := fun h => by
  obtain ⟨hadm, -, hnot⟩ := corollary_2_9_tup123 hr
  obtain ⟨c, hc, hcard⟩ := exists_colorful (by omega : 2 ≤ r) hadm.2.1 hadm.2.2
  obtain ⟨N, hN⟩ := h c hc
  exact hnot ⟨N, topPrescribableEqAt_of_topOccurs hcard hN⟩

/-- For an affine map, `TopOccurs` is `Occurs` for the sequence of vertex images. -/
theorem topOccurs_affMap_iff {n N : ℕ} (c : Fin n → Fin r) (p : Fin (N + 1) → Fin d → ℝ) :
    TopOccurs c (affMap p) ↔ Occurs c p := by
  have hset : ∀ (e : Fin n ↪o Fin (N + 1)) (j : Fin r),
      p '' (((univ.filter fun k => c k = j).map e.toEmbedding : Finset (Fin (N + 1))) :
        Set (Fin (N + 1))) = (p ∘ e) '' {k | c k = j} := by
    intro e j
    rw [coe_map, coe_filter_univ, Set.image_image]
    rfl
  simp only [TopOccurs, Occurs, ImagesMeet, affMap_image_face, hset]

/-- The affine form of `TopBLN` holds: every colorful partition occurs for every affine map on a
large simplex (Pór's theorem and the limiting argument). With `corollary_2_9_not_topBLN`, this is
the affine–continuous divide of Corollary 2.9 for Conjecture 2.3. -/
theorem topBLN_affine (c : Fin ((r - 1) * (d + 1) + 1) → Fin r) (hc : Colorful r d c) :
    ∃ N : ℕ, ∀ p : Fin (N + 1) → Fin d → ℝ, TopOccurs c (affMap p) := by
  obtain ⟨M, hM⟩ := exists_dense_occurs_of_colorful r d c hc
  have huniv : {x : Fin M → Fin d → ℝ | Occurs c x} = Set.univ := by
    rw [← (isClosed_occurs c M d).closure_eq, hM.closure_eq]
  have hocc : ∀ x : Fin M → Fin d → ℝ, Occurs c x := fun x => by
    have hx : x ∈ {x : Fin M → Fin d → ℝ | Occurs c x} := huniv ▸ Set.mem_univ x
    exact hx
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := by
    obtain ⟨e, -⟩ := hocc 0
    exact ⟨M - 1, by have := (e 0).2; omega⟩
  exact ⟨N, fun p => (topOccurs_affMap_iff c p).2 (hocc p)⟩

/-! ### Lemma 2.10, Lemma 2.11, Theorem 2.12, Corollary 2.13 -/

/-- **Lemma 2.10** (the constraint map): let `d₁, …, d_r` be balanced with `∑ dᵢ = (r-1)d` and
`N = (r-1)(d+2)`. There is an `𝔖_r`-map `Φ : (Δ_N)^{*r}_Δ → W_r` with
`Φ⁻¹(0) = Σ_{N+1,r}^{d₁+1, …, d_r+1}`. -/
theorem lemma_2_10 (hr : 2 ≤ r) {dd : Fin r → ℕ} (hbal : TopComb.Balanced dd)
    (hsum : ∑ i, dd i = (r - 1) * d) :
    ∃ Φ : (Fin r → Fin ((r - 1) * (d + 2) + 1) → ℝ) → Fin r → Fin 1 → ℝ,
      IsSrMap tupAct tupAct (J r ((r - 1) * (d + 2))) (W r 1) Φ ∧
      ∀ z ∈ J r ((r - 1) * (d + 2)),
        (Φ z = 0 ↔ z ∈ SigmaSet r ((r - 1) * (d + 2)) dd) := by
  rw [SigmaSet_eq_lower_of_balanced hbal, hsum]
  exact Final.lemma_8_2 hr

/-- **Lemma 2.11** (Özaydin): for `r` a prime power and `N ≥ (r-1)(d+2)` there is no
`𝔖_r`-map `(Δ_N)^{*r}_Δ → S(W_r^{⊕(d+2)})`. -/
theorem lemma_2_11 (hpp : IsPrimePow r) {N : ℕ} (hN : (r - 1) * (d + 2) ≤ N) :
    ¬ ∃ f : (Fin r → Fin (N + 1) → ℝ) → Fin r → Fin (d + 2) → ℝ,
      IsSrMap tupAct tupAct (J r N) (SW r (d + 2)) f := by
  rintro ⟨f, hf⟩
  exact not_exists_srMap_of_isPrimePow r (d + 1) hpp
    ⟨f ∘ pushJ (Fin.castLEEmb (Nat.add_le_add_right hN 1)), hf.comp_pushJ _⟩

/-- **Theorem 2.12** (Jojić–Vrećica–Živaljević; the balanced case of the AP conjecture): for `r`
a prime power and `d₁, …, d_r` balanced with `∑ dᵢ = (r-1)d`, every continuous map
`Δ_{(r-1)(d+2)} → ℝ^d` identifies points of `r` pairwise disjoint faces of dimensions
`d₁, …, d_r`. -/
theorem theorem_2_12 (hpp : IsPrimePow r) {dd : Fin r → ℕ} (hbal : TopComb.Balanced dd)
    (hsum : ∑ i, dd i = (r - 1) * d) : TopPrescribableEqAt r d ((r - 1) * (d + 2)) dd := by
  refine (Final.theorem_8_1 hpp hbal hsum.ge).topPrescribableEqAt ?_
  have h2 := hpp.two_le
  rw [sum_add_distrib, hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    mul_add]
  omega

/-- **Theorem 2.12**, first sentence: such a tuple is Tverberg prescribable. -/
theorem theorem_2_12_prescribable (hpp : IsPrimePow r) {dd : Fin r → ℕ}
    (hbal : TopComb.Balanced dd) (hsum : ∑ i, dd i = (r - 1) * d) : TopPrescribableEq r d dd :=
  ⟨_, theorem_2_12 hpp hbal hsum⟩

/-- **Corollary 2.13**: for `r ≥ d`, the `r`-tuple `(d-1, …, d-1, d, …, d)` with `d` entries
`d - 1` is Tverberg prescribable. (The paper also assumes `d ≥ 2`; it is not needed.) -/
theorem corollary_2_13 (hdr : d ≤ r) :
    TopPrescribableEq r d (fun i : Fin r => if (i : ℕ) < d then d - 1 else d) :=
  topPrescribableEq_iff.2 (Final.corollary_8_3 hdr)

end AffineTverbergType

end
