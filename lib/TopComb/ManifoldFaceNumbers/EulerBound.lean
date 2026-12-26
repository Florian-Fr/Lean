module

public import TopComb.ManifoldFaceNumbers.EulerCharacteristic

/-!
# Kühnel's inequality for the Euler characteristic

Let `K` be a closed homology manifold of dimension `2 m ≥ 2` with `n` vertices that satisfies
Poincaré duality over a field. This file proves
`(2m+1 choose m+1) (-1) ^ m (χ(K) - 2) ≤ binom (n - m - 2) (m + 1)`, without further conditions.

* `TopComb.ManifoldFaceNumbers.succ_mul_pseudopower_le`: the bound of Macaulay satisfies
  `(r + 1) x^{<r>} ≤ (N + 1) x` for `x ≤ binom N r`.
* `TopComb.ManifoldFaceNumbers.novikSwartzNumber_le_mul`: the numbers `b_p = dim H̃_{p-1}(K; k)` of
  a Buchsbaum complex of dimension `d` with `n` vertices lower the bound for `h''_i`: with
  `M = n - d - 2`, `h''_i ≤ binom (M + i) i (1 - ∑_{p ≤ i} (d+1 choose p) b_p / binom (M + p) p)`.
* `TopComb.ManifoldFaceNumbers.IsHomologyManifold.choose_mul_eulerChar_le`: **Kühnel's inequality**.
* `TopComb.ManifoldFaceNumbers.choose_mul_eulerChar_le_of_chartedSpace`: the inequality for all
  triangulations of closed topological manifolds of dimension `2 m`.

The inequality was conjectured by W. Kühnel. I. Novik proved it for `n ≥ 4 m + 3` and for
`n ≤ 3 m + 3`, and I. Novik and E. Swartz (arXiv:0711.0783, Theorem 4.4) proved it for all `n`.

The proof here is numerical. For `n ≤ 3 m + 3` the reduced Betti numbers below degree `m - 1`
vanish. For `n ≥ 3 m + 4` the terms with the lower Betti numbers compensate their contribution to
the Euler characteristic, by the inequality
`2 (2m+1 choose m) binom (M + p) p ≤ binom (M + m) (m + 1) (2m+1 choose p)` for `p < m`,
`M ≥ m + 2`.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.FaceRing TopComb.FaceNumbers TopComb.SimplicialPolytopes
  TopComb.FaceRingLocalCohomology

namespace TopComb.ManifoldFaceNumbers

/-! ### Binomial coefficients -/

/-- **A linear form of the bound of Macaulay**: `(r + 1) x^{<r>} ≤ (N + 1) x` for `x ≤ binom N r`.
Equality holds for `x = binom N r`. -/
theorem succ_mul_pseudopower_le (r : ℕ) : ∀ {N x : ℕ}, x ≤ N.choose r →
    (r + 1) * pseudopower r x ≤ (N + 1) * x := by
  induction r with
  | zero =>
    intro N x _
    rw [pseudopower, mul_zero]
    exact Nat.zero_le _
  | succ r ih =>
    intro N x hx
    rcases eq_or_ne x 0 with rfl | h0
    · rw [pseudopower_zero_right, mul_zero]
      exact Nat.zero_le _
    obtain ⟨t, y, ht, hy, rfl⟩ := exists_cascade r h0
    have h1 : (t + 1) * t.choose (r + 1) = (t + 1).choose (r + 2) * (r + 2) :=
      Nat.add_one_mul_choose_eq t (r + 1)
    rw [pseudopower_add hy]
    rcases Nat.lt_or_ge t N with htN | htN
    · have h2 := ih hy.le
      have h3 : t.choose (r + 1) * (r + 1) = t.choose r * (t - r) := Nat.choose_succ_right_eq t r
      have h4 : pseudopower r y ≤ t.choose (r + 1) + y := by
        refine Nat.le_of_mul_le_mul_left (h2.trans ?_) (Nat.succ_pos r)
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt ht
        rw [show r + s + 1 - r = s + 1 by omega] at h3
        have h5 := Nat.mul_le_mul_right (s + 1) hy.le
        nlinarith
      have h6 := Nat.mul_le_mul_right (t.choose (r + 1) + y) (Nat.succ_le_succ htN)
      nlinarith
    · have h2 := Nat.choose_le_choose (r + 1) htN
      obtain rfl : y = 0 := by omega
      have h3 : t.choose (r + 1) = N.choose (r + 1) := by omega
      rw [pseudopower_zero_right, add_zero, add_zero]
      rcases htN.eq_or_lt with rfl | hlt
      · linarith
      · have h4 : N.choose (r + 1) < t.choose (r + 1) := by
          obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
          have h5 : 0 < u.choose r := Nat.choose_pos (by omega)
          have h6 := Nat.choose_le_choose (r + 1) (show N ≤ u by omega)
          rw [Nat.succ_eq_add_one, Nat.choose_succ_succ' u r]
          omega
        omega

/-- The quotient of `binom (M + p) p` and `binom D p` first decreases and then increases with `p`,
so that an estimate of it for `p = 0` and `p = q` holds for all `p ≤ q`. -/
theorem mul_choose_le_mul_choose_of_le {D M A B q : ℕ} (hq : q ≤ D) (h0 : A ≤ B)
    (h1 : A * (M + q).choose q ≤ B * D.choose q) {p : ℕ} (hp : p ≤ q) :
    A * (M + p).choose p ≤ B * D.choose p := by
  have hD : ∀ p, D.choose (p + 1) * (p + 1) = D.choose p * (D - p) :=
    fun p => Nat.choose_succ_right_eq _ p
  have hE : ∀ p, (M + (p + 1)).choose (p + 1) * (p + 1) = (M + p + 1) * (M + p).choose p :=
    fun p => (Nat.add_one_mul_choose_eq (M + p) p).symm
  rcases Nat.lt_or_ge D (M + 2 * p + 1) with hlt | hge
  · -- the quotient increases from `p` to `q`
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hp
    induction s generalizing p with
    | zero =>
      obtain rfl : q = p := by omega
      exact h1
    | succ s ih =>
      have h2 := ih (p := p + 1) (by omega) (by omega) (by omega)
      refine Nat.le_of_mul_le_mul_right (c := M + p + 1) ?_ (Nat.succ_pos _)
      calc A * (M + p).choose p * (M + p + 1) = A * (M + (p + 1)).choose (p + 1) * (p + 1) := by
            rw [mul_assoc A, mul_assoc A, hE p, mul_comm (M + p + 1)]
        _ ≤ B * D.choose (p + 1) * (p + 1) := Nat.mul_le_mul_right _ h2
        _ = B * D.choose p * (D - p) := by rw [mul_assoc, hD p, ← mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · -- the quotient decreases from `0` to `p`
    clear hp
    induction p with
    | zero => simpa using h0
    | succ p ih =>
      have h2 := ih (by omega)
      refine Nat.le_of_mul_le_mul_right (c := p + 1) ?_ (Nat.succ_pos _)
      calc A * (M + (p + 1)).choose (p + 1) * (p + 1) = A * (M + p).choose p * (M + p + 1) := by
            rw [mul_assoc A, mul_assoc A, hE p, mul_comm (M + p + 1)]
        _ ≤ B * D.choose p * (M + p + 1) := Nat.mul_le_mul_right _ h2
        _ ≤ B * D.choose p * (D - p) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by rw [mul_assoc, ← hD p, ← mul_assoc]

theorem two_mul_choose_mul_choose_le {m M : ℕ} (hM : m + 2 ≤ M) {p : ℕ} (hp : p < m) :
    2 * (2 * m + 1).choose m * (M + p).choose p ≤
      (M + m).choose (m + 1) * (2 * m + 1).choose p := by
  set A := 2 * (2 * m + 1).choose m
  set B := (M + m).choose (m + 1)
  have hD : ∀ p, (2 * m + 1).choose (p + 1) * (p + 1) = (2 * m + 1).choose p * (2 * m + 1 - p) :=
    fun p => Nat.choose_succ_right_eq _ p
  have hE : ∀ p, (M + (p + 1)).choose (p + 1) * (p + 1) = (M + p + 1) * (M + p).choose p :=
    fun p => (Nat.add_one_mul_choose_eq (M + p) p).symm
  -- the first case
  have h0 : A ≤ B := by
    refine le_trans (le_of_eq ?_)
      (Nat.choose_le_choose (m + 1) (show 2 * m + 1 + 1 ≤ M + m by omega))
    rw [Nat.choose_succ_succ', Nat.choose_symm_half m]
    exact two_mul ((2 * m + 1).choose m)
  -- the last case
  have h1 : ∀ q, q + 1 = m → A * (M + q).choose q ≤ B * (2 * m + 1).choose q := by
    rintro q rfl
    have h2 := hD q
    have h3 := hE q
    have h4 : B * (q + 2) = (M + (q + 1)).choose (q + 1) * M := by
      have := Nat.choose_succ_right_eq (M + (q + 1)) (q + 1)
      rwa [Nat.add_sub_cancel] at this
    rw [show 2 * (q + 1) + 1 - q = q + 3 by omega] at h2
    refine Nat.le_of_mul_le_mul_right (c := (q + 1) * (q + 2)) ?_ (by positivity)
    have h5 : (q + 3) * (q + 2) * 2 ≤ (M + q + 1) * M := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hM
      nlinarith
    calc A * (M + q).choose q * ((q + 1) * (q + 2))
        = 2 * (((2 * (q + 1) + 1).choose (q + 1)) * (q + 1)) * (q + 2) * (M + q).choose q := by
          simp only [A]
          ring
      _ = (2 * (q + 1) + 1).choose q * (M + q).choose q * ((q + 3) * (q + 2) * 2) := by
          rw [h2]
          ring
      _ ≤ (2 * (q + 1) + 1).choose q * (M + q).choose q * ((M + q + 1) * M) :=
          Nat.mul_le_mul_left _ h5
      _ = (B * (q + 2)) * (q + 1) * (2 * (q + 1) + 1).choose q := by
          rw [h4, mul_right_comm _ M, h3]
          ring
      _ = _ := by ring
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  exact mul_choose_le_mul_choose_of_le (by omega) h0 (h1 q rfl) (Nat.lt_succ_iff.mp hp)

/-! ### Buchsbaum complexes -/

section Bound

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : Type*} [Field k]
  {K : PreAbstractSimplicialComplex ι}

/-- **The lower Betti numbers lower the bound for `h''_i`.** Let `K` be a Buchsbaum complex of
dimension `d` with `n = M + d + 2` vertices and let `b_p = dim H̃_{p-1}(K; k)`. Then
`h''_i ≤ binom (M + i) i · (1 - ∑_{p ≤ i} (d+1 choose p) b_p / binom (M + p) p)` for `i ≤ d`. -/
theorem novikSwartzNumber_le_mul (h : IsBuchsbaum k K) {d M : ℕ} (hpure : K.IsPure d) (hne : K ≠ ⊥)
    (hM : K.faceCount 0 = M + d + 2) : ∀ i ≤ d,
    (novikSwartzNumber k K (d + 1) i : ℚ) ≤ (M + i).choose i * (1 - ∑ p ∈ Finset.range (i + 1),
      ((d + 1).choose p : ℚ) * Module.finrank k (homologyOfCard k (augFaces K) p) /
        (M + p).choose p) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [novikSwartzNumber_zero hne, Finset.sum_range_one, finrank_homologyOfCard_zero hne]
    simp
  | succ i ih =>
    intro hi
    set S := ∑ p ∈ Finset.range (i + 1),
      ((d + 1).choose p : ℚ) * Module.finrank k (homologyOfCard k (augFaces K) p) /
        (M + p).choose p
    set b := Module.finrank k (homologyOfCard k (augFaces K) (i + 1)) with hb
    have hpos : (0 : ℚ) < (M + (i + 1)).choose (i + 1) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hN : novikSwartzNumber k K (d + 1) (i + 1) =
        schenzelNumber k K (d + 1) (i + 1) - (d + 1).choose (i + 1) * b := by
      rw [novikSwartzNumber, ite_eq_left (by omega)]
    -- the bound for `h'_{i+1}`
    have key : (schenzelNumber k K (d + 1) (i + 1) : ℚ) ≤
        (M + (i + 1)).choose (i + 1) * (1 - S) := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · have h1 : S = 0 := by
          simp only [S]
          rw [Finset.sum_range_one, finrank_homologyOfCard_zero hne]
          simp
        rw [h1, zero_add, schenzelNumber_one hne, hNumber_one (Nat.succ_le_succ (Nat.zero_le d)),
          hM, Nat.choose_one_right]
        push_cast
        linarith
      · have h1 := ih (by omega)
        have h2 := schenzelNumber_succ_le_pseudopower h hpure hne hi0.ne'
        have h3 : schenzelNumber k K (d + 1) i -
            (d + 1).choose i * Module.finrank k (homologyOfCard k (augFaces K) i) =
              novikSwartzNumber k K (d + 1) i := by
          rw [novikSwartzNumber, ite_eq_left (by omega)]
        rw [h3] at h2
        obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (novikSwartzNumber_nonneg h hpure hne i)
        have h4 := novikSwartzNumber_le_choose h hpure hne (by omega) i
        rw [hx] at h1 h2 h4
        rw [Int.toNat_natCast] at h2
        rw [hM, show M + d + 2 - (d + 1) + i - 1 = M + i by omega, Nat.cast_le] at h4
        have h5 := succ_mul_pseudopower_le i h4
        have h6 : (M + i + 1) * (M + i).choose i = (M + (i + 1)).choose (i + 1) * (i + 1) :=
          Nat.add_one_mul_choose_eq (M + i) i
        have h2' : (schenzelNumber k K (d + 1) (i + 1) : ℚ) ≤ pseudopower i x := by
          exact_mod_cast h2
        have h5' : ((i : ℚ) + 1) * pseudopower i x ≤ (M + i + 1) * x := by exact_mod_cast h5
        have h6' : ((M : ℚ) + i + 1) * (M + i).choose i =
            (M + (i + 1)).choose (i + 1) * (i + 1) := by exact_mod_cast h6
        have hi1 : (0 : ℚ) < i + 1 := by positivity
        have hi2 : (0 : ℚ) ≤ M + i + 1 := by positivity
        rw [Int.cast_natCast] at h1
        refine le_of_mul_le_mul_left ?_ hi1
        calc ((i : ℚ) + 1) * schenzelNumber k K (d + 1) (i + 1)
            ≤ (i + 1) * pseudopower i x := mul_le_mul_of_nonneg_left h2' hi1.le
          _ ≤ (M + i + 1) * x := h5'
          _ ≤ (M + i + 1) * ((M + i).choose i * (1 - S)) := mul_le_mul_of_nonneg_left h1 hi2
          _ = _ := by rw [← mul_assoc, h6']; ring
    rw [Finset.sum_range_succ, ← hb, hN]
    push_cast
    have h7 : ((M + (i + 1)).choose (i + 1) : ℚ) * (1 - (S + (d + 1).choose (i + 1) * b /
        (M + (i + 1)).choose (i + 1))) =
          (M + (i + 1)).choose (i + 1) * (1 - S) - (d + 1).choose (i + 1) * b := by
      field_simp
      ring
    rw [h7]
    linarith

/-- For at most `3 m + 3` vertices the numbers `b_p = dim H̃_{p-1}(K; k)`, `p < m`, of a Buchsbaum
complex of dimension `2 m` vanish. -/
theorem finrank_homologyOfCard_eq_zero_of_faceCount_le (h : IsBuchsbaum k K) {m : ℕ}
    (hpure : K.IsPure (2 * m)) (hne : K ≠ ⊥) (hn : K.faceCount 0 ≤ 3 * m + 3) {p : ℕ}
    (hp : p < m) : Module.finrank k (homologyOfCard k (augFaces K) p) = 0 := by
  obtain rfl | ⟨q, rfl⟩ : p = 0 ∨ ∃ q, p = q + 1 := by
    rcases p with _ | q
    · exact Or.inl rfl
    · exact Or.inr ⟨q, rfl⟩
  · exact finrank_homologyOfCard_zero hne
  have h1 := novikSwartzNumber_nonneg h hpure hne (q + 1)
  have h2 := schenzelNumber_le_choose h hpure hne (q + 1)
  rw [novikSwartzNumber, ite_eq_left (by omega)] at h1
  have h3 := Nat.choose_le_choose (q + 1)
    (show K.faceCount 0 - (2 * m + 1) + (q + 1) - 1 ≤ 2 * m by omega)
  have h4 : (2 * m + 1).choose (q + 1) = (2 * m).choose q + (2 * m).choose (q + 1) :=
    Nat.choose_succ_succ' _ _
  have h5 : 0 < (2 * m).choose q := Nat.choose_pos (by omega)
  by_contra hb
  have h6 := Nat.le_mul_of_pos_right ((2 * m + 1).choose (q + 1)) (Nat.pos_of_ne_zero hb)
  zify at h3 h4 h5 h6
  linarith

omit [Fintype ι] in
theorem abs_alternatingBetti_le_sum (i : ℕ) : |alternatingBetti k K i| ≤
    ∑ p ∈ Finset.range i, (Module.finrank k (homologyOfCard k (augFaces K) p) : ℤ) := by
  rw [alternatingBetti]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
  rw [abs_mul, abs_neg_one_pow, one_mul, Nat.abs_cast]

/-- The case of at least `3 m + 4` vertices. -/
private theorem choose_mul_eulerChar_le_aux {m M : ℕ} (hm : m ≠ 0)
    (h : IsHomologyManifold k K (2 * m)) (hb : HasBettiSymmetry k K (2 * m + 1)) (hne : K ≠ ⊥)
    (hn : K.faceCount 0 = M + 2 * m + 2) (hM : m + 2 ≤ M) :
    ((2 * m + 1).choose (m + 1) : ℤ) * ((-1) ^ m * (K.eulerChar - 2)) ≤
      (M + m).choose (m + 1) := by
  set b : ℕ → ℕ := fun p => Module.finrank k (homologyOfCard k (augFaces K) p) with hbdef
  set D := 2 * m + 1 with hD
  set S : ℚ := ∑ p ∈ Finset.range m, (D.choose p : ℚ) * b p / (M + p).choose p with hS
  have h1 := h.isSemiEulerian.neg_one_pow_mul_eulerChar_sub hm hb hne
  have h2 := (le_abs_self _).trans (abs_alternatingBetti_le_sum (k := k) (K := K) m)
  have hchi : (-1) ^ m * (K.eulerChar - 2) ≤
      (b (m + 1) : ℤ) + 2 * ∑ p ∈ Finset.range m, (b p : ℤ) := by
    rw [h1]
    have : (0 : ℤ) ≤ b m := Int.natCast_nonneg _
    simp only [hbdef] at this ⊢
    linarith
  -- the middle Betti number
  have h3 := novikSwartzNumber_le_mul h.isBuchsbaum h.isPure hne hn m (by omega)
  have h4 : novikSwartzNumber k K D (m + 1) = novikSwartzNumber k K D m := by
    have := h.isSemiEulerian.novikSwartzNumber_sub hb hne (Nat.one_le_iff_ne_zero.mpr hm)
      (by omega : m < 2 * m + 1)
    rwa [show 2 * m + 1 - m = m + 1 by omega] at this
  have h5 := schenzelNumber_succ_le_pseudopower h.isBuchsbaum h.isPure hne hm
  have h6 : schenzelNumber k K (2 * m + 1) m -
      (2 * m + 1).choose m * Module.finrank k (homologyOfCard k (augFaces K) m) =
        novikSwartzNumber k K D m := by
    rw [novikSwartzNumber, ite_eq_left (by omega)]
  rw [h6] at h5
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (novikSwartzNumber_nonneg h.isBuchsbaum h.isPure hne m)
  have h7 := novikSwartzNumber_le_choose h.isBuchsbaum h.isPure hne (by omega) m
  rw [hx] at h3 h7
  rw [show novikSwartzNumber k K D m = (x : ℤ) from hx] at h4 h5
  rw [Int.toNat_natCast] at h5
  rw [hn, show M + 2 * m + 2 - (2 * m + 1) + m - 1 = M + m by omega, Nat.cast_le] at h7
  have h8 := succ_mul_pseudopower_le m h7
  rw [novikSwartzNumber, ite_eq_left (by omega)] at h4
  have h9 : (M + m).choose (m + 1) * (m + 1) = (M + m).choose m * M := by
    rw [Nat.choose_succ_right_eq, Nat.add_sub_cancel]
  have hm1 : (0 : ℚ) < m + 1 := by positivity
  have h10 : ((D.choose (m + 1) : ℚ) * b (m + 1)) ≤ (M + m).choose (m + 1) * (1 - S) := by
    have h5' : (D.choose (m + 1) : ℚ) * b (m + 1) ≤ pseudopower m x - x := by
      have : (D.choose (m + 1) : ℤ) * b (m + 1) ≤ pseudopower m x - x := by
        simp only [hbdef]
        linarith
      exact_mod_cast this
    have h8' : ((m : ℚ) + 1) * pseudopower m x ≤ (M + m + 1) * x := by exact_mod_cast h8
    have h9' : ((M + m).choose (m + 1) : ℚ) * (m + 1) = (M + m).choose m * M := by
      exact_mod_cast h9
    have h3' : (x : ℚ) ≤ (M + m).choose m * (1 - S) := by
      rw [Finset.sum_range_succ, Int.cast_natCast] at h3
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : (0 : ℚ) ≤ (D.choose m : ℚ) * b m / (M + m).choose m := by positivity
      simp only [hS, hbdef] at this ⊢
      linarith
    refine le_of_mul_le_mul_left ?_ hm1
    calc ((m : ℚ) + 1) * (D.choose (m + 1) * b (m + 1)) ≤ (m + 1) * (pseudopower m x - x) :=
          mul_le_mul_of_nonneg_left h5' hm1.le
      _ ≤ M * x := by linarith
      _ ≤ M * ((M + m).choose m * (1 - S)) := mul_le_mul_of_nonneg_left h3' (by positivity)
      _ = ((M + m).choose m * M) * (1 - S) := by ring
      _ = _ := by rw [← h9']; ring
  -- the lower Betti numbers
  have h11 : (D.choose m : ℚ) * (2 * ∑ p ∈ Finset.range m, (b p : ℚ)) ≤
      (M + m).choose (m + 1) * S := by
    rw [hS, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have h12 := two_mul_choose_mul_choose_le hM (Finset.mem_range.mp hp)
    have h12' : 2 * (D.choose m : ℚ) * (M + p).choose p ≤
        (M + m).choose (m + 1) * D.choose p := by exact_mod_cast h12
    have hpos : (0 : ℚ) < (M + p).choose p := by exact_mod_cast Nat.choose_pos (by omega)
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    have := mul_le_mul_of_nonneg_right h12' (Nat.cast_nonneg (α := ℚ) (b p))
    linarith
  have h13 : D.choose (m + 1) = D.choose m := Nat.choose_symm_half m
  have hchi' : (((-1) ^ m * (K.eulerChar - 2) : ℤ) : ℚ) ≤
      b (m + 1) + 2 * ∑ p ∈ Finset.range m, (b p : ℚ) := by exact_mod_cast hchi
  have h14 := mul_le_mul_of_nonneg_left hchi' (Nat.cast_nonneg (α := ℚ) (D.choose (m + 1)))
  rw [h13] at h10 h14 ⊢
  have h15 : (D.choose m : ℚ) * (((-1) ^ m * (K.eulerChar - 2) : ℤ) : ℚ) ≤
      (M + m).choose (m + 1) := by linarith
  exact_mod_cast h15

/-- **Kühnel's inequality for the Euler characteristic.** Let `K` be a closed homology manifold of
dimension `2 m ≥ 2` with `n` vertices that satisfies Poincaré duality over a field. Then
`(2m+1 choose m+1) (-1) ^ m (χ(K) - 2) ≤ binom (n - m - 2) (m + 1)`. This is the inequality of
Theorem 4.4 of I. Novik and E. Swartz, *Socles of Buchsbaum modules, complexes and posets*
(arXiv:0711.0783). -/
theorem IsHomologyManifold.choose_mul_eulerChar_le {m : ℕ} (hm : m ≠ 0)
    (h : IsHomologyManifold k K (2 * m)) (hb : HasBettiSymmetry k K (2 * m + 1)) (hne : K ≠ ⊥) :
    ((2 * m + 1).choose (m + 1) : ℤ) * ((-1) ^ m * (K.eulerChar - 2)) ≤
      (K.faceCount 0 - m - 2).choose (m + 1) := by
  rcases Nat.lt_or_ge (3 * m + 3) (K.faceCount 0) with hn | hn
  · obtain ⟨M, hM⟩ : ∃ M, K.faceCount 0 = M + 2 * m + 2 := ⟨K.faceCount 0 - 2 * m - 2, by omega⟩
    have h1 := choose_mul_eulerChar_le_aux hm h hb hne hM (by omega)
    rwa [show K.faceCount 0 - m - 2 = M + m by omega]
  · refine h.choose_mul_eulerChar_le_of_nonneg hm hb hne ?_
    have h1 : alternatingBetti k K m = 0 := Finset.sum_eq_zero fun p hp => by
      rw [finrank_homologyOfCard_eq_zero_of_faceCount_le h.isBuchsbaum h.isPure hne hn
        (Finset.mem_range.mp hp), Nat.cast_zero, mul_zero]
    rw [alternatingBetti_succ, h1, sub_zero]
    exact Int.natCast_nonneg _

end Bound

/-- **Kühnel's inequality for triangulated manifolds.** Let `K` be a triangulation with `n` vertices
of a closed topological manifold of dimension `2 m ≥ 2`. Then
`(2m+1 choose m+1) (-1) ^ m (χ(K) - 2) ≤ binom (n - m - 2) (m + 1)`. -/
theorem choose_mul_eulerChar_le_of_chartedSpace {ι : Type} [Fintype ι] [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} {M : Type} [TopologicalSpace M] [T2Space M] {m : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M] (hm : m ≠ 0) (hne : K ≠ ⊥)
    (e : Nerve.Poly K ≃ₜ M) :
    ((2 * m + 1).choose (m + 1) : ℤ) * ((-1) ^ m * (K.eulerChar - 2)) ≤
      (K.faceCount 0 - m - 2).choose (m + 1) :=
  have h := isHomologyManifold_of_chartedSpace_ringHom (ZMod 2) e
  h.choose_mul_eulerChar_le hm (hasBettiSymmetry_of_charTwo h hne) hne

end TopComb.ManifoldFaceNumbers
