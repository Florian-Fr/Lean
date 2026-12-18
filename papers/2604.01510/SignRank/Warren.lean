module

public import TopComb.RealAlg.Warren
public import TopologicalFLM.SauerShelah

@[expose] public section

/-!
# Warren's theorem

Theorem 33 of arXiv:2604.01510 (F. Frick, K. Hosseini, A. Vasileuski), after H. E. Warren,
*Lower bounds for approximation by nonlinear manifolds* (1968).

* `signPatterns f`: the sign vectors `(sign f_1(x), …, sign f_t(x)) ∈ {−1, 0, 1}^t`, `x ∈ ℝ^m`;
* `theorem_33_explicit`: for real polynomials of degree at most `k ≥ 1` in `m` variables, with
  `t ≥ m`, there are at most `(32 e k t / m)^m` sign vectors; `theorem_33` is the printed form,
  with an absolute constant `c`.

The sign vectors with zeros are distinct strict sign vectors of the `2t` polynomials `f_i ± ε`
for small `ε > 0`, and these are counted by the library's `card_le_of_strictSigns`, with
`∑_{j ≤ m} C(2t + 2m, j) ≤ (e (2t + 2m)/m)^m` (`TopologicalFLM.sum_choose_le_exp_mul_div_pow`).
-/

noncomputable section

open MvPolynomial Finset

namespace SignRank

variable {σ ι : Type*} [Fintype σ] [Fintype ι]

/-- The sign vectors `(sign f_i(x))_i` of a family of real polynomials, `x ∈ ℝ^σ`. -/
def signPatterns (f : ι → MvPolynomial σ ℝ) : Set (ι → SignType) :=
  Set.range fun x : σ → ℝ => fun i => SignType.sign (eval x (f i))

/-- The number of sets of at most `m` elements of a finite type. -/
theorem card_filter_card_le (α : Type*) [Fintype α] (m : ℕ) :
    ((univ : Finset (Finset α)).filter fun S => S.card ≤ m).card =
      ∑ j ∈ range (m + 1), (Fintype.card α).choose j := by
  classical
  have h : ((univ : Finset (Finset α)).filter fun S => S.card ≤ m) =
      (range (m + 1)).biUnion fun j => powersetCard j univ := by
    ext S; simp
  rw [h, card_biUnion]
  · simp [card_powersetCard]
  · intro i _ j _ hij
    exact disjoint_left.mpr fun S hi hj =>
      hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

/-- The sum of `4^{|S|}` over the sets of at most `m` of `n ≥ m ≥ 1` elements is at most
`(4 e n / m)^m`. -/
theorem sum_four_pow_le (α : Type*) [Fintype α] {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ Fintype.card α) :
    ((∑ S ∈ (univ : Finset (Finset α)).filter (fun S => S.card ≤ m), 4 ^ S.card : ℕ) : ℝ) ≤
      (4 * Real.exp 1 * Fintype.card α / m) ^ m := by
  have h1 : (∑ S ∈ (univ : Finset (Finset α)).filter (fun S => S.card ≤ m), 4 ^ S.card : ℕ) ≤
      4 ^ m * ∑ j ∈ range (m + 1), (Fintype.card α).choose j := by
    rw [← card_filter_card_le, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun S hS => Nat.pow_le_pow_right (by norm_num) (mem_filter.mp hS).2
  have h2 := TopologicalFLM.sum_choose_le_exp_mul_div_pow hm hmn
  calc ((∑ S ∈ (univ : Finset (Finset α)).filter (fun S => S.card ≤ m), 4 ^ S.card : ℕ) : ℝ)
      ≤ (4 : ℝ) ^ m * ((∑ j ∈ range (m + 1), (Fintype.card α).choose j : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ (4 : ℝ) ^ m * (Real.exp 1 * Fintype.card α / m) ^ m := by gcongr
    _ = (4 * Real.exp 1 * Fintype.card α / m) ^ m := by rw [← mul_pow]; ring

/-- Signs of `u` agree with those of `u'` if those of `u ∓ ε` do, for `u, u'` zero or of absolute
value at least `2ε`. -/
theorem sign_eq_of_shift {u u' ε : ℝ} (hε : 0 < ε) (hu : u = 0 ∨ 2 * ε ≤ |u|)
    (hu' : u' = 0 ∨ 2 * ε ≤ |u'|) (h1 : 0 < (u - ε) * (u' - ε)) (h2 : 0 < (u + ε) * (u' + ε)) :
    SignType.sign u = SignType.sign u' := by
  have key : ∀ v : ℝ, (v = 0 ∨ 2 * ε ≤ |v|) →
      (0 < v ↔ 0 < v - ε) ∧ (v < 0 ↔ v + ε < 0) := by
    intro v hv
    rcases hv with rfl | hv
    · constructor <;> constructor <;> intro h <;> linarith
    · rcases le_or_gt 0 v with h0 | h0
      · rw [abs_of_nonneg h0] at hv
        constructor <;> constructor <;> intro h <;> linarith
      · rw [abs_of_neg h0] at hv
        constructor <;> constructor <;> intro h <;> linarith
  obtain ⟨hp, hn⟩ := key u hu
  obtain ⟨hp', hn'⟩ := key u' hu'
  have hpos : 0 < u ↔ 0 < u' := by
    rw [hp, hp']
    constructor <;> intro h
    · by_contra h'; push Not at h'; nlinarith
    · by_contra h'; push Not at h'; nlinarith
  have hneg : u < 0 ↔ u' < 0 := by
    rw [hn, hn']
    constructor <;> intro h
    · by_contra h'; push Not at h'; nlinarith
    · by_contra h'; push Not at h'; nlinarith
  rcases lt_trichotomy u 0 with h | h | h
  · rw [sign_neg h, sign_neg (hneg.mp h)]
  · have h0 : u' = 0 := by
      rcases lt_trichotomy u' 0 with h' | h' | h'
      · exact absurd (hneg.mpr h') (by rw [h]; exact lt_irrefl 0)
      · exact h'
      · exact absurd (hpos.mpr h') (by rw [h]; exact lt_irrefl 0)
    rw [h, h0]
  · rw [sign_pos h, sign_pos (hpos.mp h)]

/-- **Theorem 33** (Warren), with an explicit constant: real polynomials `f_1, …, f_t` of degree
at most `k ≥ 1` in `m ≤ t` variables have at most `(32 e k t / m)^m` sign vectors. -/
theorem theorem_33_explicit (k : ℕ) (hk : 1 ≤ k) (f : ι → MvPolynomial σ ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ k) (htm : Fintype.card σ ≤ Fintype.card ι) :
    ((signPatterns f).ncard : ℝ) ≤
      (32 * Real.exp 1 * k * Fintype.card ι / Fintype.card σ) ^ Fintype.card σ := by
  classical
  set m := Fintype.card σ
  set t := Fintype.card ι
  have hfin : (signPatterns f).Finite := Set.toFinite _
  set Pi0 := hfin.toFinset
  have hPi : ∀ π ∈ Pi0, ∃ x : σ → ℝ, (fun i => SignType.sign (eval x (f i))) = π := fun π hπ => by
    simpa [Pi0, signPatterns] using hπ
  choose! x hx using hPi
  -- no variables: one sign vector
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have : (signPatterns f).ncard ≤ 1 := by
      have hsub : Subsingleton (σ → ℝ) := by
        have : IsEmpty σ := Fintype.card_eq_zero_iff.mp hm
        infer_instance
      rw [Set.ncard_le_one_iff_eq]
      by_cases he : signPatterns f = ∅
      · exact Or.inl he
      · right; refine ⟨fun i => SignType.sign (eval 0 (f i)), ?_⟩
        ext π; constructor
        · rintro ⟨y, rfl⟩; simp [Subsingleton.elim y 0]
        · rintro rfl; exact ⟨0, rfl⟩
    rw [hm, pow_zero]; exact_mod_cast this
  -- the shift `ε`
  obtain ⟨η, hη, hηP⟩ := TopComb.RealAlg.exists_pos_le_of_finset
    (s := ((Pi0 ×ˢ univ).filter fun q : (ι → SignType) × ι => eval (x q.1) (f q.2) ≠ 0).image
      fun q => |eval (x q.1) (f q.2)|) (by
      intro a ha
      obtain ⟨q, hq, rfl⟩ := mem_image.mp ha
      exact abs_pos.mpr (mem_filter.mp hq).2)
  set ε := η / 2
  have hε : 0 < ε := by positivity
  have hval : ∀ π ∈ Pi0, ∀ i, eval (x π) (f i) = 0 ∨ 2 * ε ≤ |eval (x π) (f i)| := by
    intro π hπ i
    by_cases h : eval (x π) (f i) = 0
    · exact Or.inl h
    · right
      have := hηP _ (mem_image.mpr ⟨(π, i), mem_filter.mpr
        ⟨mem_product.mpr ⟨hπ, mem_univ _⟩, h⟩, rfl⟩)
      simp only [ε]; linarith
  -- the `2t` shifted polynomials
  set F : ι × Bool → MvPolynomial σ ℝ := fun q => if q.2 then f q.1 - C ε else f q.1 + C ε
  have hFdeg : ∀ q, (F q).totalDegree ≤ k := by
    rintro ⟨i, b⟩
    cases b
    · simp only [F, Bool.false_eq_true, ↓reduceIte]
      exact (totalDegree_add _ _).trans (max_le (hf i) (by simp))
    · simp only [F, ↓reduceIte]
      exact (totalDegree_sub _ _).trans (max_le (hf i) (by simp))
  have hFeval : ∀ y i b, eval y (F (i, b)) = if b then eval y (f i) - ε else eval y (f i) + ε := by
    intro y i b; cases b <;> simp [F]
  set P := Pi0.image x
  have hxinj : Set.InjOn x Pi0 := by
    intro π hπ π' hπ' h
    rw [← hx π hπ, ← hx π' hπ', h]
  have hcard := TopComb.RealAlg.card_le_of_strictSigns F hk hFdeg P (by
      intro y hy q
      obtain ⟨π, hπ, rfl⟩ := mem_image.mp hy
      obtain ⟨i, b⟩ := q
      rw [hFeval]
      rcases hval π hπ i with h | h
      · cases b <;> simp [h, hε.ne']
      · have habs := abs_nonneg (eval (x π) (f i))
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro h0
        · have : eval (x π) (f i) = -ε := by linarith
          rw [this, abs_neg, abs_of_pos hε] at h; linarith
        · have : eval (x π) (f i) = ε := by linarith
          rw [this, abs_of_pos hε] at h; linarith) (by
      intro y hy y' hy' hsign
      obtain ⟨π, hπ, rfl⟩ := mem_image.mp hy
      obtain ⟨π', hπ', rfl⟩ := mem_image.mp hy'
      congr 1
      rw [← hx π hπ, ← hx π' hπ']
      funext i
      have h1 := hsign (i, true)
      have h2 := hsign (i, false)
      rw [hFeval, hFeval] at h1 h2
      simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
      exact sign_eq_of_shift hε (hval π hπ i) (hval π' hπ' i) h1 h2)
  have hPcard : P.card = (signPatterns f).ncard := by
    rw [card_image_of_injOn hxinj, Set.ncard_eq_toFinset_card _ hfin]
  -- the count
  have hκ : Fintype.card ((ι × Bool) ⊕ σ × Bool) = 2 * t + 2 * m := by
    simp [Fintype.card_sum, Fintype.card_prod, t, m]; ring
  have hsum := sum_four_pow_le ((ι × Bool) ⊕ σ × Bool) hm (by rw [hκ]; omega)
  rw [hκ] at hsum
  rw [← hPcard]
  have hcast : (P.card : ℝ) ≤ ((∑ S ∈ (univ : Finset (Finset ((ι × Bool) ⊕ σ × Bool))).filter
      (fun S => S.card ≤ m), 4 ^ S.card : ℕ) : ℝ) * (2 * k) ^ m := by
    have := hcard
    rw [← sum_mul] at this
    exact_mod_cast this
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have htm' : (m : ℝ) ≤ t := by exact_mod_cast htm
  calc (P.card : ℝ) ≤ (4 * Real.exp 1 * ((2 * t + 2 * m : ℕ) : ℝ) / m) ^ m * (2 * k) ^ m :=
        hcast.trans (by gcongr)
    _ ≤ (4 * Real.exp 1 * (4 * t) / m) ^ m * (2 * k) ^ m := by
        gcongr
        push_cast
        linarith
    _ = (32 * Real.exp 1 * k * t / m) ^ m := by
        rw [← mul_pow]; congr 1; field_simp; ring

/-- **Theorem 33** (Warren). There is an absolute constant `c` such that real polynomials
`f_1, …, f_t` of degree at most `k` in `m ≤ t` variables have at most `(c k t / m)^m` sign vectors
in `{−1, 0, 1}^t`. -/
theorem theorem_33 : ∃ c : ℝ, ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (k : ℕ), 1 ≤ k →
    ∀ f : ι → MvPolynomial σ ℝ, (∀ i, (f i).totalDegree ≤ k) →
      Fintype.card σ ≤ Fintype.card ι →
        ((signPatterns f).ncard : ℝ) ≤ (c * k * Fintype.card ι / Fintype.card σ) ^ Fintype.card σ :=
  ⟨32 * Real.exp 1, fun k hk f hf htm => theorem_33_explicit k hk f hf htm⟩

end SignRank
