module

public import TopComb.MassPartition.MomentCurve.SignRegions
public import TopComb.Combinatorics.GrayCode

/-!
# The zero structure of `k` polynomials equiparting `j` intervals

Let `I_l = [a_l, b_l]` (`l < j`) be ordered disjoint intervals, `P₁, …, P_k` polynomials of degree
at most `d`, and `Q` a set of points left of all intervals at which `P_{r₀}` vanishes, with
`k d = (2^k − 1) j + |Q|`. The *sign matrix* `signMatrix P a b` records in column `c` of block `l`
the sign pattern of the `Pᵢ` at the midpoint of the gap `c` of the dyadic subdivision of `I_l`
into `2^k` pieces.

`GrayZeros P a b Q r₀ d` is the zero structure of arXiv:1509.02959, Lemma 4.2: every `Pᵢ` has
degree `d` and `d` distinct roots; the roots are the interior dyadic points of the intervals, each
a root of exactly one `Pᵢ`, and the points of `Q`, roots of `P_{r₀}` only.

* `GrayZeros.of_measureReal_signRegion` (**Lemma 4.2**, analytic part): if every region of every
  interval has measure `|I_l|/2^k`, the roots have this structure and the blocks of the sign
  matrix are injective. Every interval needs `2^k − 1` roots, and the root budget
  `k d = (2^k − 1) j + |Q|` leaves no room for more.
* `GrayZeros.isGrayCode_signMatrix`, `GrayZeros.signMatrix_chain`,
  `GrayZeros.isEquipartingCount_transitionCount`: the sign matrix is then an `|Q|`-equiparting
  matrix in the sense of Definition 1.1;
* `GrayZeros.measureReal_signRegion` (**Lemma 4.1**, analytic part): conversely, the zero
  structure with injective blocks equiparts every interval;
* `matrixRoots a b A Q r₀ i`: the roots prescribed by row `i` of a matrix `A`, the dyadic points
  at its bit changes and, for `i = r₀`, the points of `Q`; `GrayZeros.roots_eq`: the roots of
  `Pᵢ` are those prescribed by row `i` of the sign matrix.
-/

@[expose] public section

noncomputable section

open Finset Polynomial MeasureTheory
open TopComb.Products TopComb.GrayCode

namespace TopComb.MassPartition

variable {j k d : ℕ}

/-- The sign matrix of the polynomials `Pᵢ` on the intervals `[a_l, b_l]`: column `c` of block
`l` is the sign pattern at the midpoint of the gap `c` of the dyadic subdivision of `[a_l, b_l]`
into `2^k` pieces. -/
def signMatrix (P : Fin k → ℝ[X]) (a b : Fin j → ℝ) : Fin j → Fin (2 ^ k) → Fin k → ZMod 2 :=
  fun l c => signVec P (dyadicMid (a l) (b l) k c)

/-- The roots prescribed by row `i` of the matrix `A`: the dyadic point `c + 1` of `[a_l, b_l]`
whenever row `i` changes from column `c` to column `c + 1` of block `l`, and, for `i = r₀`, the
points of `Q`. -/
def matrixRoots (a b : Fin j → ℝ) (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) (Q : Finset ℝ)
    (r₀ i : Fin k) : Finset ℝ :=
  ((univ : Finset (Fin j × Fin (2 ^ k))).filter fun p =>
      ∃ h : p.2.1 + 1 < 2 ^ k, A p.1 p.2 i ≠ A p.1 ⟨p.2.1 + 1, h⟩ i).image
    (fun p => dyadicPt (a p.1) (b p.1) k (p.2.1 + 1)) ∪ if i = r₀ then Q else ∅

theorem mem_matrixRoots {a b : Fin j → ℝ} {Q : Finset ℝ} {r₀ : Fin k}
    {A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2} {i : Fin k} {z : ℝ} :
    z ∈ matrixRoots a b A Q r₀ i ↔
      (∃ (l : Fin j) (c : Fin (2 ^ k)) (hc : c.1 + 1 < 2 ^ k),
        A l c i ≠ A l ⟨c.1 + 1, hc⟩ i ∧ dyadicPt (a l) (b l) k (c.1 + 1) = z) ∨
      (i = r₀ ∧ z ∈ Q) := by
  classical
  simp only [matrixRoots, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]
  apply or_congr
  · constructor
    · rintro ⟨l, c, ⟨hc, hne⟩, rfl⟩; exact ⟨l, c, hc, hne, rfl⟩
    · rintro ⟨l, c, hc, hne, rfl⟩; exact ⟨l, c, ⟨hc, hne⟩, rfl⟩
  · split_ifs with hi <;> simp [hi]

/-- **The zero structure** of `k` polynomials equiparting `j` intervals (arXiv:1509.02959,
Lemma 4.2): every `Pᵢ` has degree `d` and `d` distinct roots; every root is an interior dyadic point
of an interval or, for `P_{r₀}`, a point of `Q`; no point is a root of two of the polynomials;
every interior dyadic point is a root; `P_{r₀}` vanishes on `Q`. -/
structure GrayZeros (P : Fin k → ℝ[X]) (a b : Fin j → ℝ) (Q : Finset ℝ) (r₀ : Fin k) (d : ℕ) :
    Prop where
  ne_zero : ∀ i, P i ≠ 0
  natDegree_eq : ∀ i, (P i).natDegree = d
  card_roots : ∀ i, (P i).roots.toFinset.card = d
  root_cases : ∀ i z, (P i).eval z = 0 →
    (∃ l c, 0 < c ∧ c < 2 ^ k ∧ z = dyadicPt (a l) (b l) k c) ∨ (i = r₀ ∧ z ∈ Q)
  root_unique : ∀ i i' z, (P i).eval z = 0 → (P i').eval z = 0 → i = i'
  dyadic_root : ∀ l c, 0 < c → c < 2 ^ k → ∃ i, (P i).eval (dyadicPt (a l) (b l) k c) = 0
  root_of_mem : ∀ z ∈ Q, (P r₀).eval z = 0

namespace GrayZeros

variable {P : Fin k → ℝ[X]} {a b : Fin j → ℝ} {Q : Finset ℝ} {r₀ : Fin k}

/-- The polynomials have simple roots: `Pᵢ` is a multiple of `∏_{z root} (X − z)`. -/
theorem eq_C_mul_rootPoly (h : GrayZeros P a b Q r₀ d) (i : Fin k) :
    P i = C (P i).leadingCoeff * rootPoly (P i).roots.toFinset := by
  have h1 := Multiset.toFinset_card_le (P i).roots
  have h2 := card_roots' (P i)
  have h3 := h.card_roots i
  have h4 := h.natDegree_eq i
  exact _root_.TopComb.MassPartition.eq_C_mul_rootPoly (by omega) (by omega)

theorem eval_dyadicMid_ne_zero (h : GrayZeros P a b Q r₀ d) (hI : Intervals a b)
    (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (l : Fin j) {c : ℕ} (hc : c < 2 ^ k) (i : Fin k) :
    (P i).eval (dyadicMid (a l) (b l) k c) ≠ 0 := by
  intro h0
  have hm := dyadicMid_mem_Ioo (k := k) (hI.lt l) hc
  rcases h.root_cases i _ h0 with ⟨l', c', hc0, hc', he⟩ | ⟨-, hz⟩
  · have hl := hI.eq_of_mem hm (he ▸ dyadicPt_mem_Ioo (hI.lt l') hc0 hc')
    subst hl
    exact dyadicMid_ne_dyadicPt (hI.lt l) c c' he
  · exact (hQa _ hz l).not_gt hm.1

/-- Between the midpoints of the gaps `c` and `c + 1` of `I_l`, only the dyadic point `c + 1` can be
a root. -/
theorem eval_ne_zero_of_mem_window (h : GrayZeros P a b Q r₀ d) (hI : Intervals a b)
    (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (l : Fin j) {c : ℕ} (hc : c + 1 < 2 ^ k) (i : Fin k) {z : ℝ}
    (hz : z ∈ Set.Icc (dyadicMid (a l) (b l) k c) (dyadicMid (a l) (b l) k (c + 1)))
    (hne : z ≠ dyadicPt (a l) (b l) k (c + 1)) : (P i).eval z ≠ 0 := by
  intro h0
  have hst := hI.lt l
  have hm1 := dyadicMid_mem_Ioo (k := k) hst (show c < 2 ^ k by omega)
  have hm2 := dyadicMid_mem_Ioo (k := k) hst hc
  have hzI : z ∈ Set.Ioo (a l) (b l) := ⟨hm1.1.trans_le hz.1, hz.2.trans_lt hm2.2⟩
  rcases h.root_cases i z h0 with ⟨l', c', hc0, hc', rfl⟩ | ⟨-, hzQ⟩
  · have hl := hI.eq_of_mem hzI (dyadicPt_mem_Ioo (hI.lt l') hc0 hc')
    subst hl
    have e1 : c < c' := by
      by_contra hcc
      push Not at hcc
      exact (lt_of_lt_of_le ((dyadicPt_lt_dyadicMid hst).mpr hcc) hz.1).false
    have e2 : c' ≤ c + 1 := by
      by_contra hcc
      push Not at hcc
      exact (lt_of_le_of_lt hz.2 ((dyadicMid_lt_dyadicPt hst).mpr hcc)).false
    exact hne (by rw [show c' = c + 1 by omega])
  · exact (hQa z hzQ l).not_gt hzI.1

/-- Between the last gap of `I_l` and the first gap of `I_{l+1}` there are no roots. -/
theorem eval_ne_zero_of_mem_chain (h : GrayZeros P a b Q r₀ d) (hI : Intervals a b)
    (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (l : Fin j) (hl : l.1 + 1 < j) (i : Fin k) {z : ℝ}
    (hz : z ∈ Set.Icc (dyadicMid (a l) (b l) k (2 ^ k - 1))
      (dyadicMid (a ⟨l.1 + 1, hl⟩) (b ⟨l.1 + 1, hl⟩) k 0)) : (P i).eval z ≠ 0 := by
  intro h0
  set l₁ : Fin j := ⟨l.1 + 1, hl⟩
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hm1 := dyadicMid_mem_Ioo (k := k) (hI.lt l) (show 2 ^ k - 1 < 2 ^ k by omega)
  have hm2 := dyadicMid_mem_Ioo (k := k) (hI.lt l₁) hpos
  rcases h.root_cases i z h0 with ⟨l', c', hc0, hc', rfl⟩ | ⟨-, hzQ⟩
  · have hzI := dyadicPt_mem_Ioo (hI.lt l') hc0 hc'
    rcases lt_trichotomy l'.1 l.1 with h1 | h1 | h1
    · have := hI.ord l' l h1
      linarith [hzI.2, hz.1, hm1.1]
    · have hl' : l' = l := Fin.ext h1
      subst hl'
      have := (dyadicPt_lt_dyadicMid (k := k) (hI.lt l') (c := c') (c' := 2 ^ k - 1)).mpr
        (by omega)
      linarith [hz.1]
    · rcases lt_or_eq_of_le (Nat.succ_le_of_lt h1) with h2 | h2
      · have := hI.ord l₁ l' h2
        linarith [hzI.1, hz.2, hm2.2]
      · have hl' : l' = l₁ := Fin.ext h2.symm
        subst hl'
        have := (dyadicMid_lt_dyadicPt (k := k) (hI.lt l₁) (c := 0) (c' := c')).mpr hc0
        linarith [hz.2]
  · exact (hQa _ hzQ l).not_gt (hm1.1.trans_le hz.1)

/-- **Bit changes are roots.** Row `i` of the sign matrix changes from column `c` to column `c + 1`
of block `l` exactly when the dyadic point `c + 1` of `I_l` is a root of `Pᵢ`. -/
theorem signMatrix_succ_eq_iff (h : GrayZeros P a b Q r₀ d) (hI : Intervals a b)
    (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (l : Fin j) (c : Fin (2 ^ k)) (hc : c.1 + 1 < 2 ^ k)
    (i : Fin k) :
    signMatrix P a b l c i = signMatrix P a b l ⟨c.1 + 1, hc⟩ i ↔
      (P i).eval (dyadicPt (a l) (b l) k (c.1 + 1)) ≠ 0 := by
  have hst := hI.lt l
  set u := dyadicMid (a l) (b l) k c
  set v := dyadicMid (a l) (b l) k (c.1 + 1)
  set g := dyadicPt (a l) (b l) k (c.1 + 1)
  have hu0 := h.eval_dyadicMid_ne_zero hI hQa l c.isLt i
  have hv0 := h.eval_dyadicMid_ne_zero hI hQa l hc i
  have hug : u < g := (dyadicMid_lt_dyadicPt hst).mpr (Nat.lt_succ_self _)
  have hgv : g < v := (dyadicPt_lt_dyadicMid hst).mpr le_rfl
  simp only [signMatrix, signVec]
  rw [signBit_eq_iff_mul_pos hu0 hv0]
  constructor
  · intro hpos hg
    have hroot : g ∈ (P i).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((mem_roots (h.ne_zero i)).mpr hg)
    have hflip := rootPoly_flip hroot hug hgv fun r hr hrg => by
      by_contra hno
      push Not at hno
      have h0 : (P i).eval r = 0 :=
        (mem_roots (h.ne_zero i)).mp (Multiset.mem_toFinset.mp hr)
      exact h.eval_ne_zero_of_mem_window hI hQa l hc i hno hrg h0
    have hP := h.eq_C_mul_rootPoly i
    have hlc : (P i).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (h.ne_zero i)
    have : (P i).eval u * (P i).eval v =
        (P i).leadingCoeff ^ 2 *
          ((rootPoly (P i).roots.toFinset).eval u * (rootPoly (P i).roots.toFinset).eval v) := by
      conv_lhs => rw [hP]
      simp only [eval_mul, eval_C]
      ring
    rw [this] at hpos
    nlinarith [sq_pos_of_ne_zero hlc]
  · intro hg
    refine eval_mul_pos_of_forall_ne (hug.trans hgv).le fun z hz => ?_
    by_cases hzg : z = g
    · rw [hzg]; exact hg
    · exact h.eval_ne_zero_of_mem_window hI hQa l hc i hz hzg

/-- **Chaining**: the last column of block `l` is the first column of block `l + 1`. -/
theorem signMatrix_chain (h : GrayZeros P a b Q r₀ d) (hI : Intervals a b)
    (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (l : Fin j) (hl : l.1 + 1 < j) :
    signMatrix P a b l ⟨2 ^ k - 1, by have := Nat.two_pow_pos k; omega⟩ =
      signMatrix P a b ⟨l.1 + 1, hl⟩ ⟨0, Nat.two_pow_pos k⟩ := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hm1 := dyadicMid_mem_Ioo (k := k) (hI.lt l) (show 2 ^ k - 1 < 2 ^ k by omega)
  have hm2 := dyadicMid_mem_Ioo (k := k) (hI.lt ⟨l.1 + 1, hl⟩) hpos
  have hle : dyadicMid (a l) (b l) k (2 ^ k - 1) ≤
      dyadicMid (a ⟨l.1 + 1, hl⟩) (b ⟨l.1 + 1, hl⟩) k 0 := by
    have := hI.ord l ⟨l.1 + 1, hl⟩ (by simp [Fin.lt_def])
    linarith [hm1.2, hm2.1]
  exact signVec_eq_of_forall_ne hle fun i z hz => h.eval_ne_zero_of_mem_chain hI hQa l hl i hz

/-- Consecutive columns of a block of the sign matrix differ in exactly one bit. -/
theorem hammingDist_signMatrix_succ (h : GrayZeros P a b Q r₀ d) (hI : Intervals a b)
    (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (l : Fin j) (c : Fin (2 ^ k)) (hc : c.1 + 1 < 2 ^ k) :
    hammingDist (signMatrix P a b l c) (signMatrix P a b l ⟨c.1 + 1, hc⟩) = 1 := by
  classical
  obtain ⟨i, hi⟩ := h.dyadic_root l (c.1 + 1) (Nat.succ_pos _) hc
  unfold hammingDist
  rw [Finset.card_eq_one]
  refine ⟨i, Finset.ext fun i' => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [Ne, h.signMatrix_succ_eq_iff hI hQa l c hc i', not_not]
  exact ⟨fun h' => h.root_unique i' i _ h' hi, fun h' => h' ▸ hi⟩

/-- With injective blocks, the blocks of the sign matrix are Gray codes. -/
theorem isGrayCode_signMatrix (h : GrayZeros P a b Q r₀ d) (hI : Intervals a b)
    (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (l : Fin j) (hinj : Function.Injective (signMatrix P a b l)) :
    IsGrayCode (signMatrix P a b l) :=
  ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [ZMod.card]⟩,
    fun c hc => h.hammingDist_signMatrix_succ hI hQa l c hc⟩

/-- **The roots are read off from the sign matrix**: the roots of `Pᵢ` are those prescribed by row
`i` of the sign matrix. -/
theorem roots_eq (h : GrayZeros P a b Q r₀ d) (hI : Intervals a b)
    (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (i : Fin k) :
    (P i).roots.toFinset = matrixRoots a b (signMatrix P a b) Q r₀ i := by
  ext z
  rw [Multiset.mem_toFinset, mem_roots (h.ne_zero i), IsRoot.def, mem_matrixRoots]
  constructor
  · intro h0
    rcases h.root_cases i z h0 with ⟨l, c, hc0, hc, rfl⟩ | hQ
    · left
      refine ⟨l, ⟨c - 1, by omega⟩, by simp; omega, ?_, by simp; congr 1; omega⟩
      rw [Ne, h.signMatrix_succ_eq_iff hI hQa l _ _ i, not_not]
      simpa [show c - 1 + 1 = c by omega] using h0
    · exact Or.inr hQ
  · rintro (⟨l, c, hc, hne, rfl⟩ | ⟨rfl, hz⟩)
    · rw [Ne, h.signMatrix_succ_eq_iff hI hQa l c hc i, not_not] at hne
      exact hne
    · exact h.root_of_mem z hz

end GrayZeros

variable {a b : Fin j → ℝ} {Q : Finset ℝ}

/-! ### Transition counts -/

theorem concatBlocks_apply_mk {n : ℕ} (A : Fin j → Fin n → Fin k → ZMod 2) (l : Fin j)
    (c : Fin n) (h : c.1 + n * l.1 < j * n) : concatBlocks A ⟨c.1 + n * l.1, h⟩ = A l c := by
  have : (⟨c.1 + n * l.1, h⟩ : Fin (j * n)) = finProdFinEquiv (l, c) := rfl
  rw [this, concatBlocks, Equiv.symm_apply_apply]

/-- For a matrix whose blocks are chained (the last column of each block is the first column of
the next), the transition count of a row is the sum of its transition counts in the blocks. -/
theorem transitionCount_eq_sum_transitions {A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2}
    (hchain : ∀ l : Fin j, ∀ h : l.1 + 1 < j,
      A l ⟨2 ^ k - 1, by have := Nat.two_pow_pos k; omega⟩ =
        A ⟨l.1 + 1, h⟩ ⟨0, Nat.two_pow_pos k⟩) (r : Fin k) :
    transitionCount A r = ∑ l, transitions (A l) r := by
  classical
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [transitionCount, transitions]
  rw [← Finset.card_map finProdFinEquiv.symm.toEmbedding, Finset.map_filter]
  simp only [Equiv.symm_symm, Finset.map_univ_equiv]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [transitions, Finset.card_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  apply propext
  have hp : (finProdFinEquiv (l, c) : Fin (j * 2 ^ k)) = ⟨c.1 + 2 ^ k * l.1, by
      have := (finProdFinEquiv (l, c)).isLt; simpa using this⟩ := rfl
  simp only [Function.comp_apply, hp, concatBlocks_apply_mk]
  constructor
  · rintro ⟨h, hne⟩
    by_cases hc : c.1 + 1 < 2 ^ k
    · refine ⟨hc, ?_⟩
      have hlt : (⟨c.1 + 1, hc⟩ : Fin (2 ^ k)).1 + 2 ^ k * l.1 < j * 2 ^ k := by
        have := (finProdFinEquiv (l, (⟨c.1 + 1, hc⟩ : Fin (2 ^ k)))).isLt; simpa using this
      have e : (⟨c.1 + 2 ^ k * l.1 + 1, h⟩ : Fin (j * 2 ^ k)) =
          ⟨(⟨c.1 + 1, hc⟩ : Fin (2 ^ k)).1 + 2 ^ k * l.1, hlt⟩ := Fin.ext (by simp; ring)
      rwa [e, concatBlocks_apply_mk] at hne
    · exfalso
      have hc' : c.1 = 2 ^ k - 1 := by have := c.isLt; omega
      have hval : c.1 + 2 ^ k * l.1 + 1 = 2 ^ k * (l.1 + 1) := by
        rw [hc', mul_add, mul_one]; omega
      have hl : l.1 + 1 < j := by
        by_contra hl
        have hj : j ≤ l.1 + 1 := by omega
        have h1 : j * 2 ^ k ≤ 2 ^ k * (l.1 + 1) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ hj
        omega
      have e1 : A l c = A l ⟨2 ^ k - 1, by omega⟩ := by congr 1; exact Fin.ext hc'
      have hlt : (⟨0, hpos⟩ : Fin (2 ^ k)).1 + 2 ^ k * (⟨l.1 + 1, hl⟩ : Fin j).1 < j * 2 ^ k := by
        have := (finProdFinEquiv ((⟨l.1 + 1, hl⟩ : Fin j), (⟨0, hpos⟩ : Fin (2 ^ k)))).isLt
        simpa using this
      have e3 : (⟨c.1 + 2 ^ k * l.1 + 1, h⟩ : Fin (j * 2 ^ k)) =
          ⟨(⟨0, hpos⟩ : Fin (2 ^ k)).1 + 2 ^ k * (⟨l.1 + 1, hl⟩ : Fin j).1, hlt⟩ :=
        Fin.ext (by simp only; omega)
      rw [e3, concatBlocks_apply_mk, e1, hchain l hl] at hne
      exact hne rfl
  · rintro ⟨hc, hne⟩
    have hlt : (⟨c.1 + 1, hc⟩ : Fin (2 ^ k)).1 + 2 ^ k * l.1 < j * 2 ^ k := by
      have := (finProdFinEquiv (l, (⟨c.1 + 1, hc⟩ : Fin (2 ^ k)))).isLt; simpa using this
    have h' : c.1 + 2 ^ k * l.1 + 1 < j * 2 ^ k := by simp only at hlt; omega
    refine ⟨h', ?_⟩
    have e : (⟨c.1 + 2 ^ k * l.1 + 1, h'⟩ : Fin (j * 2 ^ k)) =
        ⟨(⟨c.1 + 1, hc⟩ : Fin (2 ^ k)).1 + 2 ^ k * l.1, hlt⟩ := Fin.ext (by simp; ring)
    rwa [e, concatBlocks_apply_mk]

/-- The dyadic points at the bit changes of row `i` are as many as the bit changes. -/
theorem card_matrixRoots_image (hI : Intervals a b) (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2)
    (i : Fin k) :
    (((univ : Finset (Fin j × Fin (2 ^ k))).filter fun p =>
      ∃ h : p.2.1 + 1 < 2 ^ k, A p.1 p.2 i ≠ A p.1 ⟨p.2.1 + 1, h⟩ i).image
      (fun p => dyadicPt (a p.1) (b p.1) k (p.2.1 + 1))).card = ∑ l, transitions (A l) i := by
  classical
  rw [Finset.card_image_of_injOn, Finset.card_filter, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [transitions, Finset.card_filter]
  · rintro ⟨l, c⟩ hlc ⟨l', c'⟩ hlc' he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hlc hlc' he
    obtain ⟨hc, -⟩ := hlc
    obtain ⟨hc', -⟩ := hlc'
    have hl : l = l' := hI.eq_of_mem (dyadicPt_mem_Ioo (hI.lt l) (Nat.succ_pos _) hc)
      (he ▸ dyadicPt_mem_Ioo (hI.lt l') (Nat.succ_pos _) hc')
    subst hl
    have := dyadicPt_injective (k := k) (hI.lt l) he
    simp only [Prod.mk.injEq, true_and]
    exact Fin.ext (by omega)

/-- The dyadic points of the intervals are not in `Q`. -/
theorem disjoint_matrixRoots_image (hI : Intervals a b) (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l)
    (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) (i : Fin k) :
    Disjoint (((univ : Finset (Fin j × Fin (2 ^ k))).filter fun p =>
      ∃ h : p.2.1 + 1 < 2 ^ k, A p.1 p.2 i ≠ A p.1 ⟨p.2.1 + 1, h⟩ i).image
      (fun p => dyadicPt (a p.1) (b p.1) k (p.2.1 + 1))) Q := by
  rw [Finset.disjoint_left]
  intro z hz hzQ
  obtain ⟨⟨l, c⟩, hlc, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hc, -⟩ := (Finset.mem_filter.mp hlc).2
  exact (hQa _ hzQ l).not_gt (dyadicPt_mem_Ioo (hI.lt l) (Nat.succ_pos _) hc).1

theorem card_matrixRoots (hI : Intervals a b) (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l)
    (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) (r₀ i : Fin k) :
    (matrixRoots a b A Q r₀ i).card =
      ∑ l, transitions (A l) i + if i = r₀ then Q.card else 0 := by
  rw [matrixRoots, Finset.card_union_of_disjoint, card_matrixRoots_image hI]
  · split_ifs <;> simp
  · split_ifs
    · exact disjoint_matrixRoots_image hI hQa A i
    · exact Finset.disjoint_empty_right _

namespace GrayZeros

variable {P : Fin k → ℝ[X]} {r₀ : Fin k}

/-- The transition counts of the rows of the sign matrix: `d − |Q|` for row `r₀`, `d` for the
others. -/
theorem transitionCount_signMatrix (h : GrayZeros P a b Q r₀ d) (hI : Intervals a b)
    (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (i : Fin k) :
    transitionCount (signMatrix P a b) i = d - if i = r₀ then Q.card else 0 := by
  rw [transitionCount_eq_sum_transitions (h.signMatrix_chain hI hQa)]
  have := card_matrixRoots hI hQa (signMatrix P a b) r₀ i
  rw [← h.roots_eq hI hQa, h.card_roots i] at this
  omega

/-- **The sign matrix is equiparting** (Definition 1.1 of arXiv:1509.02959 with `ℓ = |Q|`), if its
blocks are injective. -/
theorem isEquipartingMatrix_signMatrix (h : GrayZeros P a b Q r₀ d) (hI : Intervals a b)
    (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (hinj : ∀ l, Function.Injective (signMatrix P a b l)) :
    IsEquipartingMatrix d Q.card (signMatrix P a b) :=
  ⟨fun l => h.isGrayCode_signMatrix hI hQa l (hinj l), fun l hl => h.signMatrix_chain hI hQa l hl,
    r₀, by simpa using h.transitionCount_signMatrix hI hQa r₀,
    fun r' hr' => by simpa [hr'] using h.transitionCount_signMatrix hI hQa r'⟩

/-- **Lemma 4.1 of arXiv:1509.02959, analytic part**: the zero structure with injective blocks of
the sign matrix equiparts every interval. -/
theorem measureReal_signRegion (h : GrayZeros P a b Q r₀ d) (hI : Intervals a b)
    (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l) (hinj : ∀ l, Function.Injective (signMatrix P a b l))
    (l : Fin j) (β : Fin k → ZMod 2) :
    volume.real (signRegion P (a l) (b l) β) = (b l - a l) / 2 ^ k := by
  refine measureReal_signRegion_of_dyadic (hI.lt l) (fun i z hz h0 => ?_) (hinj l) β
  rcases h.root_cases i z h0 with ⟨l', c, hc0, hc, rfl⟩ | ⟨-, hzQ⟩
  · have hl := hI.eq_of_mem hz (dyadicPt_mem_Ioo (hI.lt l') hc0 hc)
    subst hl
    exact mem_dyadicSet.mpr ⟨c, hc0, hc, rfl⟩
  · exact absurd hz.1 (hQa z hzQ l).not_gt

/-- **Lemma 4.2 of arXiv:1509.02959, analytic part.** Let `P₁, …, P_k` be nonzero of degree at
most `d`, let `P_{r₀}` vanish on a set `Q` left of the ordered disjoint intervals `I_l`, with
`k d = (2^k − 1) j + |Q|`, and let every region of every interval have measure `|I_l|/2^k`. Then
the roots have the zero structure `GrayZeros` and the blocks of the sign matrix are injective. -/
theorem of_measureReal_signRegion (hI : Intervals a b) (hP : ∀ i, P i ≠ 0)
    (hdeg : ∀ i, (P i).natDegree ≤ d) (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l)
    (hQ : ∀ z ∈ Q, (P r₀).eval z = 0) (hd : k * d = (2 ^ k - 1) * j + Q.card)
    (hreg : ∀ l β, volume.real (signRegion P (a l) (b l) β) = (b l - a l) / 2 ^ k) :
    GrayZeros P a b Q r₀ d ∧ ∀ l, Function.Injective (signMatrix P a b l) := by
  classical
  set R : Fin k → Finset ℝ := fun i => (P i).roots.toFinset with hRdef
  set Z : Fin j → Finset ℝ := fun l => rootsBetween P (a l) (b l) with hZdef
  set U := (univ : Finset (Fin j)).biUnion Z with hUdef
  have hmemR : ∀ i z, z ∈ R i ↔ (P i).eval z = 0 := fun i z => by
    simp [R, mem_roots (hP i)]
  have hRle : ∀ i, (R i).card ≤ d := fun i =>
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hdeg i))
  have hne : ∀ l β, (signRegion P (a l) (b l) β).Nonempty := fun l β => by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have := hreg l β
    rw [hem, measureReal_empty] at this
    have : 0 < (b l - a l) / 2 ^ k := by have := sub_pos.mpr (hI.lt l); positivity
    linarith
  have hZge : ∀ l, 2 ^ k - 1 ≤ (Z l).card := fun l => by
    have := two_pow_le_card_rootsBetween hP (hne l); simp only [Z]; omega
  have hZdisj : ((univ : Finset (Fin j)) : Set (Fin j)).PairwiseDisjoint Z := by
    intro l _ l' _ hll'
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    exact hll' (hI.eq_of_mem ((mem_rootsBetween hP).mp hz).1 ((mem_rootsBetween hP).mp hz').1)
  have hUcard : U.card = ∑ l, (Z l).card := Finset.card_biUnion hZdisj
  have hQU : ∀ z ∈ Q, z ∉ U := fun z hz hzU => by
    obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp hzU
    exact (hQa z hz l).not_gt ((mem_rootsBetween hP).mp hl).1.1
  have hown : ∀ z ∈ U, 1 ≤ ((univ : Finset (Fin k)).filter fun i => z ∈ R i).card := by
    intro z hz
    obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨-, i, hi⟩ := (mem_rootsBetween hP).mp hl
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, (hmemR i z).mpr hi⟩⟩
  have hdc : ∑ i, (U.filter (· ∈ R i)).card =
      ∑ z ∈ U, ((univ : Finset (Fin k)).filter fun i => z ∈ R i).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsplit : ∀ i, (R i).card = (U.filter (· ∈ R i)).card + ((R i).filter (· ∉ U)).card := by
    intro i
    rw [← Finset.card_filter_add_card_filter_not (s := R i) (p := (· ∈ U))]
    congr 1
    rw [Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.inter_comm]
  have hQout : Q ⊆ (R r₀).filter (· ∉ U) := fun z hz =>
    Finset.mem_filter.mpr ⟨(hmemR r₀ z).mpr (hQ z hz), hQU z hz⟩
  have h1 : (2 ^ k - 1) * j ≤ U.card := by
    rw [hUcard]
    calc (2 ^ k - 1) * j = ∑ _l : Fin j, (2 ^ k - 1) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun l _ => hZge l
  have h2 : U.card ≤ ∑ z ∈ U, ((univ : Finset (Fin k)).filter fun i => z ∈ R i).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hown
  have h3 : Q.card ≤ ∑ i, ((R i).filter (· ∉ U)).card :=
    (Finset.card_le_card hQout).trans
      (Finset.single_le_sum (f := fun i => ((R i).filter (· ∉ U)).card)
        (fun i _ => Nat.zero_le _) (mem_univ r₀))
  have h4 : ∑ i, (R i).card ≤ k * d := by
    calc ∑ i, (R i).card ≤ ∑ _i : Fin k, d := Finset.sum_le_sum fun i _ => hRle i
      _ = k * d := by simp
  have hsum : ∑ i, (R i).card =
      ∑ i, (U.filter (· ∈ R i)).card + ∑ i, ((R i).filter (· ∉ U)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hsplit i
  rw [hdc] at hsum
  have e1 : U.card = (2 ^ k - 1) * j := by omega
  have e2 : ∑ z ∈ U, ((univ : Finset (Fin k)).filter fun i => z ∈ R i).card = U.card := by omega
  have e3 : ∑ i, ((R i).filter (· ∉ U)).card = Q.card := by omega
  have e4 : ∑ i, (R i).card = ∑ _i : Fin k, d := by simp; omega
  -- every interval has exactly `2^k − 1` roots
  have hZeq : ∀ l, (Z l).card = 2 ^ k - 1 := by
    have hs : ∑ _l : Fin j, (2 ^ k - 1) = ∑ l, (Z l).card := by
      rw [← hUcard, e1]; simp [mul_comm]
    intro l
    exact ((Finset.sum_eq_sum_iff_of_le fun l _ => hZge l).mp hs l (mem_univ l)).symm
  -- every root in an interval belongs to exactly one polynomial
  have hown1 : ∀ z ∈ U, ((univ : Finset (Fin k)).filter fun i => z ∈ R i).card = 1 := by
    have hs : ∑ _z ∈ U, 1 = ∑ z ∈ U, ((univ : Finset (Fin k)).filter fun i => z ∈ R i).card := by
      rw [e2, Finset.card_eq_sum_ones]
    intro z hz
    exact ((Finset.sum_eq_sum_iff_of_le hown).mp hs z hz).symm
  -- the roots outside the intervals are the points of `Q`, roots of `P_{r₀}` only
  have hout : ((R r₀).filter (· ∉ U)).card = Q.card ∧
      ∀ i, i ≠ r₀ → ((R i).filter (· ∉ U)).card = 0 := by
    rw [← Finset.add_sum_erase _ _ (mem_univ r₀)] at e3
    have hle : Q.card ≤ ((R r₀).filter (· ∉ U)).card := Finset.card_le_card hQout
    refine ⟨by omega, fun i hi => ?_⟩
    have h0 : ∑ i ∈ univ.erase r₀, ((R i).filter (· ∉ U)).card = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_erase.mpr ⟨hi, mem_univ i⟩)
  have hQeq : (R r₀).filter (· ∉ U) = Q :=
    (Finset.eq_of_subset_of_card_le hQout (by rw [hout.1])).symm
  -- every polynomial has `d` distinct roots
  have hRd : ∀ i, (R i).card = d := fun i =>
    (Finset.sum_eq_sum_iff_of_le fun i _ => hRle i).mp e4 i (mem_univ i)
  have hstruct : ∀ l, Z l = dyadicSet (a l) (b l) k ∧
      Function.Injective fun c : Fin (2 ^ k) => signVec P (dyadicMid (a l) (b l) k c) :=
    fun l => rootsBetween_eq_dyadic hP (hI.lt l) (hZeq l).le (hreg l)
  have hout' : ∀ i z, (P i).eval z = 0 → z ∉ U → i = r₀ ∧ z ∈ Q := by
    intro i z h0 hzU
    have hz : z ∈ (R i).filter (· ∉ U) := Finset.mem_filter.mpr ⟨(hmemR i z).mpr h0, hzU⟩
    by_cases hi : i = r₀
    · subst hi; exact ⟨rfl, hQeq ▸ hz⟩
    · exact absurd (Finset.card_eq_zero.mp (hout.2 i hi) ▸ hz) (Finset.notMem_empty z)
  refine ⟨⟨hP, fun i => ?_, hRd, fun i z h0 => ?_, fun i i' z hi hi' => ?_, fun l c hc0 hc => ?_,
    hQ⟩, fun l => (hstruct l).2⟩
  · have := (Multiset.toFinset_card_le (P i).roots).trans (card_roots' (P i))
    have := hdeg i
    have := hRd i
    simp only [R] at this
    omega
  · by_cases hzU : z ∈ U
    · left
      obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp hzU
      rw [(hstruct l).1] at hl
      obtain ⟨c, hc0, hc, rfl⟩ := mem_dyadicSet.mp hl
      exact ⟨l, c, hc0, hc, rfl⟩
    · exact Or.inr (hout' i z h0 hzU)
  · by_cases hzU : z ∈ U
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hown1 z hzU)
      have m1 : i ∈ (univ : Finset (Fin k)).filter fun i => z ∈ R i :=
        Finset.mem_filter.mpr ⟨mem_univ _, (hmemR i z).mpr hi⟩
      have m2 : i' ∈ (univ : Finset (Fin k)).filter fun i => z ∈ R i :=
        Finset.mem_filter.mpr ⟨mem_univ _, (hmemR i' z).mpr hi'⟩
      rw [hi₀, Finset.mem_singleton] at m1 m2
      exact m1.trans m2.symm
    · exact (hout' i z hi hzU).1.trans (hout' i' z hi' hzU).1.symm
  · have hz : dyadicPt (a l) (b l) k c ∈ Z l := by
      rw [(hstruct l).1]; exact mem_dyadicSet.mpr ⟨c, hc0, hc, rfl⟩
    exact ((mem_rootsBetween hP).mp hz).2

end GrayZeros

/-! ### Polynomials from a matrix -/

theorem dyadicPt_mem_matrixRoots_iff (hI : Intervals a b) (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l)
    {A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2} {r₀ i : Fin k} (l : Fin j) (c : Fin (2 ^ k))
    (hc : c.1 + 1 < 2 ^ k) :
    dyadicPt (a l) (b l) k (c.1 + 1) ∈ matrixRoots a b A Q r₀ i ↔
      A l c i ≠ A l ⟨c.1 + 1, hc⟩ i := by
  have hmem := dyadicPt_mem_Ioo (k := k) (hI.lt l) (Nat.succ_pos c.1) hc
  rw [mem_matrixRoots]
  constructor
  · rintro (⟨l', c', hc', hne, he⟩ | ⟨-, hz⟩)
    · have hl : l' = l := hI.eq_of_mem (dyadicPt_mem_Ioo (hI.lt l') (Nat.succ_pos _) hc')
        (he ▸ hmem)
      subst hl
      have := dyadicPt_injective (k := k) (hI.lt l') he
      have hcc : c' = c := Fin.ext (by omega)
      subst hcc
      exact hne
    · exact absurd hmem.1 (hQa _ hz l).not_gt
  · intro hne
    exact Or.inl ⟨l, c, hc, hne, rfl⟩

/-- The sign of the polynomial of row `i`: it makes the first column of the first block the sign
pattern at the midpoint of the first gap. -/
def rowSign (a b : Fin j → ℝ) (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) (Q : Finset ℝ)
    (r₀ i : Fin k) : ℝ :=
  if h : 0 < j then
    if signBit ((rootPoly (matrixRoots a b A Q r₀ i)).eval
        (dyadicMid (a ⟨0, h⟩) (b ⟨0, h⟩) k 0)) = A ⟨0, h⟩ ⟨0, Nat.two_pow_pos k⟩ i then 1 else -1
  else 1

/-- The polynomials of a matrix: `Pᵢ = ± ∏ (X − z)` over the roots prescribed by row `i`. -/
def matrixPoly (a b : Fin j → ℝ) (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2) (Q : Finset ℝ)
    (r₀ : Fin k) : Fin k → ℝ[X] :=
  fun i => C (rowSign a b A Q r₀ i) * rootPoly (matrixRoots a b A Q r₀ i)

theorem rowSign_ne_zero (a b : Fin j → ℝ) (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2)
    (Q : Finset ℝ) (r₀ i : Fin k) : rowSign a b A Q r₀ i ≠ 0 := by
  unfold rowSign; split_ifs <;> norm_num

theorem eval_matrixPoly_eq_zero_iff (a b : Fin j → ℝ) (A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2)
    (Q : Finset ℝ) (r₀ i : Fin k) (z : ℝ) :
    (matrixPoly a b A Q r₀ i).eval z = 0 ↔ z ∈ matrixRoots a b A Q r₀ i :=
  eval_C_mul_rootPoly_eq_zero_iff (rowSign_ne_zero a b A Q r₀ i) _ z

theorem zmod_two_eq_of_iff {x y x' y' : ZMod 2} (h : x = y ↔ x' = y') (hx : x = x') : y = y' := by
  subst hx
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y' with rfl | rfl <;> simp_all

/-- **Lemma 4.1 of arXiv:1509.02959, polynomial part.** The polynomials of an `|Q|`-equiparting
matrix `A` (with `|Q| ≤ d`) have the zero structure, and their sign matrix is `A`. -/
theorem grayZeros_matrixPoly (hI : Intervals a b) (hQa : ∀ z ∈ Q, ∀ l, z ≤ a l)
    {A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2} {r₀ : Fin k} (hgray : ∀ l, IsGrayCode (A l))
    (hchain : ∀ l : Fin j, ∀ h : l.1 + 1 < j,
      A l ⟨2 ^ k - 1, by have := Nat.two_pow_pos k; omega⟩ =
        A ⟨l.1 + 1, h⟩ ⟨0, Nat.two_pow_pos k⟩)
    (hcount : ∀ i, transitionCount A i + (if i = r₀ then Q.card else 0) = d) :
    GrayZeros (matrixPoly a b A Q r₀) a b Q r₀ d ∧ signMatrix (matrixPoly a b A Q r₀) a b = A := by
  classical
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  set P := matrixPoly a b A Q r₀ with hPdef
  have hσ := rowSign_ne_zero a b A Q r₀
  have hcard : ∀ i, (matrixRoots a b A Q r₀ i).card = d := fun i => by
    rw [card_matrixRoots hI hQa, ← transitionCount_eq_sum_transitions hchain]
    exact hcount i
  have hroots : ∀ i, (P i).roots.toFinset = matrixRoots a b A Q r₀ i := fun i => by
    simp only [P, matrixPoly, roots_C_mul _ (hσ i), roots_rootPoly, Finset.val_toFinset]
  have hzero := eval_matrixPoly_eq_zero_iff a b A Q r₀
  -- a dyadic point is a bit change of exactly one row
  have hgray1 : ∀ (l : Fin j) (c : Fin (2 ^ k)) (hc : c.1 + 1 < 2 ^ k) (i i' : Fin k),
      A l c i ≠ A l ⟨c.1 + 1, hc⟩ i → A l c i' ≠ A l ⟨c.1 + 1, hc⟩ i' → i = i' := by
    intro l c hc i i' hi hi'
    have h1 := (hgray l).2 c hc
    unfold hammingDist at h1
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have m1 : i ∈ (univ.filter fun r => A l c r ≠ A l ⟨c.1 + 1, hc⟩ r) :=
      Finset.mem_filter.mpr ⟨mem_univ _, hi⟩
    have m2 : i' ∈ (univ.filter fun r => A l c r ≠ A l ⟨c.1 + 1, hc⟩ r) :=
      Finset.mem_filter.mpr ⟨mem_univ _, hi'⟩
    rw [hi₀, Finset.mem_singleton] at m1 m2
    exact m1.trans m2.symm
  have hG : GrayZeros P a b Q r₀ d := by
    refine ⟨fun i => mul_ne_zero (C_ne_zero.mpr (hσ i)) (rootPoly_ne_zero _), fun i => ?_,
      fun i => (hroots i).symm ▸ hcard i, fun i z h0 => ?_, fun i i' z hi hi' => ?_,
      fun l c hc0 hc => ?_, fun z hz => ?_⟩
    · rw [show P i = C (rowSign a b A Q r₀ i) * rootPoly (matrixRoots a b A Q r₀ i) from rfl,
        natDegree_C_mul (hσ i), natDegree_rootPoly, hcard i]
    · rcases mem_matrixRoots.mp ((hzero i z).mp h0) with ⟨l, c, hc, -, rfl⟩ | hQ
      · exact Or.inl ⟨l, c.1 + 1, Nat.succ_pos _, hc, rfl⟩
      · exact Or.inr hQ
    · rcases mem_matrixRoots.mp ((hzero i z).mp hi) with ⟨l, c, hc, hne, rfl⟩ |
        ⟨rfl, hz⟩
      · have hne' := (dyadicPt_mem_matrixRoots_iff hI hQa l c hc).mp ((hzero i' _).mp hi')
        exact hgray1 l c hc i i' hne hne'
      · rcases mem_matrixRoots.mp ((hzero i' z).mp hi') with ⟨l, c, hc, -, rfl⟩ |
          ⟨rfl, -⟩
        · exact absurd (dyadicPt_mem_Ioo (hI.lt l) (Nat.succ_pos _) hc).1 (hQa _ hz l).not_gt
        · rfl
    · have h1 := (hgray l).2 ⟨c - 1, by omega⟩ (by simp; omega)
      unfold hammingDist at h1
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      have m : i₀ ∈ (univ.filter fun r =>
          A l ⟨c - 1, by omega⟩ r ≠ A l ⟨(c - 1) + 1, by omega⟩ r) := by
        rw [hi₀]; exact Finset.mem_singleton_self _
      refine ⟨i₀, (hzero i₀ _).mpr ?_⟩
      have := (dyadicPt_mem_matrixRoots_iff (A := A) (r₀ := r₀) (i := i₀) hI hQa l
        ⟨c - 1, by omega⟩ (by simp; omega)).mpr (Finset.mem_filter.mp m).2
      simpa [show c - 1 + 1 = c by omega] using this
    · exact (hzero r₀ z).mpr (mem_matrixRoots.mpr (Or.inr ⟨rfl, hz⟩))
  refine ⟨hG, ?_⟩
  -- the sign matrix is `A`, column by column
  have hcol : ∀ l : Fin j, signMatrix P a b l ⟨0, hpos⟩ = A l ⟨0, hpos⟩ →
      ∀ c : Fin (2 ^ k), signMatrix P a b l c = A l c := by
    intro l h0 c
    obtain ⟨c, hc⟩ := c
    induction c with
    | zero => exact h0
    | succ c ih =>
      have ih' := ih (by omega)
      funext i
      have e1 := hG.signMatrix_succ_eq_iff hI hQa l ⟨c, by omega⟩ hc i
      have e2 : (P i).eval (dyadicPt (a l) (b l) k (c + 1)) ≠ 0 ↔
          A l ⟨c, by omega⟩ i = A l ⟨c + 1, hc⟩ i := by
        rw [Ne, hzero, dyadicPt_mem_matrixRoots_iff hI hQa l ⟨c, by omega⟩ hc, not_not]
      exact zmod_two_eq_of_iff (e1.trans e2) (congrFun ih' i)
  have hfirst : ∀ l : Fin j, signMatrix P a b l ⟨0, hpos⟩ = A l ⟨0, hpos⟩ := by
    intro l
    obtain ⟨l, hl⟩ := l
    induction l with
    | zero =>
      funext i
      have hs := hσ i
      simp only [signMatrix, signVec, P, matrixPoly, eval_mul, eval_C]
      have hroot : (rootPoly (matrixRoots a b A Q r₀ i)).eval
          (dyadicMid (a ⟨0, hl⟩) (b ⟨0, hl⟩) k 0) ≠ 0 := by
        intro h0
        have h0' : (P i).eval (dyadicMid (a ⟨0, hl⟩) (b ⟨0, hl⟩) k 0) = 0 := by
          simp only [P, matrixPoly, eval_mul, eval_C, h0, mul_zero]
        exact hG.eval_dyadicMid_ne_zero hI hQa ⟨0, hl⟩ hpos i h0'
      rw [signBit_mul hs hroot]
      simp only [rowSign, hl, ↓reduceDIte]
      split_ifs with hA
      · rw [signBit_of_pos one_pos, zero_add, hA]
      · rw [signBit_of_neg (by norm_num)]
        have key : ∀ x y : ZMod 2, x ≠ y → 1 + x = y := by decide
        exact key _ _ hA
    | succ l ih =>
      have hl' : l < j := by omega
      have hprev := hcol ⟨l, hl'⟩ (ih hl') ⟨2 ^ k - 1, by omega⟩
      rw [← hchain ⟨l, hl'⟩ hl, ← hprev]
      exact (hG.signMatrix_chain hI hQa ⟨l, hl'⟩ hl).symm
  funext l c
  exact hcol l (hfirst l) c

end TopComb.MassPartition
