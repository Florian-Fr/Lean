module

public import TopComb.MassPartition.MomentCurve.Zeros

/-!
# Normal forms of the zeros of the reference map

A polynomial of degree at most `|A|` vanishing on the finite set `A` is a multiple of
`rootPoly A = ∏_{r ∈ A} (X − r)` (`eq_C_mul_rootPoly`). For `m` ordered intervals and a set `S` of
intervals, `cutSet a b S` is the set of the midpoints of the intervals in `S` and the outer quarter
points of the others. Let `2c = 3m`. By `zero_structure`, a zero `x` of the reference map has
polynomials `P = λ rootPoly (cutSet S)` and `Q = μ rootPoly (cutSet Sᶜ)` with `|S| = m/2`, `S` the
intervals whose midpoint is a root of `P` (`zero_normalForm`), and conversely the unit multiples
of these polynomials are zeros (`exists_zero_of_card`); this is Lemma 4.5 of arXiv:1509.02959
for two hyperplanes.

The coordinates `0` of the zero of `S` are `± cutVal c (cutSet S)` and `± cutVal c (cutSet Sᶜ)`
(`zero_abs_coord`), where `cutVal c A = |π_A(0)| / |π_A|` for the coefficient vector `π_A` of
`rootPoly A`. Hence:

* `ncard_zeroSet_inter_region₀`: the zeros in `region₀ = {0 < x₀ < y₀}` correspond to the sets
  `S` of `lowerSets`, those with `cutVal (cutSet S) < cutVal (cutSet Sᶜ)`;
* `ref_not_mem_zeroSet_wall`: if `cutVal (cutSet S) ≠ cutVal (cutSet Sᶜ)` for every `S` with
  `|S| = m/2`, no zero lies on the walls `x₀ = 0` and `x₀ = y₀` of `region₀`;
* `two_mul_card_lowerSets`, `odd_card_lowerSets`: under the same condition complementation shows
  `2 |lowerSets| = C(m, m/2)`, which is `2` times an odd number for `m = 2^{s+1}`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial MeasureTheory
open TopComb.Dihedral TopComb.Products

namespace TopComb.MassPartition

variable {c e m : ℕ}

/-! ### Polynomials with prescribed simple roots -/

/-- The monic polynomial `∏_{r ∈ A} (X − r)`. -/
def rootPoly (A : Finset ℝ) : ℝ[X] := ∏ r ∈ A, (X - C r)

theorem rootPoly_monic (A : Finset ℝ) : (rootPoly A).Monic :=
  monic_prod_of_monic _ _ fun r _ => monic_X_sub_C r

theorem rootPoly_ne_zero (A : Finset ℝ) : rootPoly A ≠ 0 := (rootPoly_monic A).ne_zero

theorem roots_rootPoly (A : Finset ℝ) : (rootPoly A).roots = A.val := roots_prod_X_sub_C A

theorem natDegree_rootPoly (A : Finset ℝ) : (rootPoly A).natDegree = A.card := by
  rw [rootPoly, natDegree_prod_of_monic _ _ fun r _ => monic_X_sub_C r]
  simp

theorem eval_rootPoly (A : Finset ℝ) (t : ℝ) : (rootPoly A).eval t = ∏ r ∈ A, (t - r) := by
  simp [rootPoly, eval_prod]

theorem eval_rootPoly_eq_zero_iff (A : Finset ℝ) (t : ℝ) : (rootPoly A).eval t = 0 ↔ t ∈ A := by
  rw [eval_rootPoly, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- A nonzero polynomial whose roots form the set `A`, with as many roots (counted with
multiplicity) as its degree and none repeated, is a multiple of `rootPoly A`. -/
theorem eq_C_mul_rootPoly {P : ℝ[X]} (hcard : P.roots.card = P.natDegree)
    (hnodup : P.roots.toFinset.card = P.roots.card) :
    P = C P.leadingCoeff * rootPoly P.roots.toFinset := by
  have hnd : P.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp hnodup
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
  rw [rootPoly, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]

/-! ### Quarter points and cut sets -/

/-- Ordered disjoint intervals. -/
structure Intervals (a b : Fin m → ℝ) : Prop where
  lt : ∀ l, a l < b l
  ord : ∀ l l', l < l' → b l ≤ a l'

theorem Intervals.quarter_mem {a b : Fin m → ℝ} (h : Intervals a b) (l : Fin m) {k : ℕ}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) : quarter a b l k ∈ Set.Ioo (a l) (b l) := by
  have := h.lt l
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk3' : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
  constructor <;> simp only [quarter] <;> nlinarith

theorem Intervals.eq_of_mem {a b : Fin m → ℝ} (h : Intervals a b) {l l' : Fin m} {z : ℝ}
    (hz : z ∈ Set.Ioo (a l) (b l)) (hz' : z ∈ Set.Ioo (a l') (b l')) : l = l' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · linarith [h.ord l l' hl, hz.2, hz'.1]
  · linarith [h.ord l' l hl, hz.1, hz'.2]

theorem quarter_injective {a b : Fin m → ℝ} {l : Fin m} (hab : a l < b l) {k k' : ℕ}
    (h : quarter a b l k = quarter a b l k') : k = k' := by
  simp only [quarter, add_right_inj] at h
  have hL : b l - a l ≠ 0 := (sub_pos.mpr hab).ne'
  have : (k : ℝ) = k' := by field_simp at h; linarith
  exact_mod_cast this

theorem Intervals.quarter_eq_quarter {a b : Fin m → ℝ} (h : Intervals a b) {l l' : Fin m}
    {k k' : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hk1' : 1 ≤ k') (hk3' : k' ≤ 3)
    (heq : quarter a b l k = quarter a b l' k') : l = l' ∧ k = k' := by
  have hl := h.eq_of_mem (h.quarter_mem l hk1 hk3) (heq ▸ h.quarter_mem l' hk1' hk3')
  subst hl
  exact ⟨rfl, quarter_injective (h.lt l) heq⟩

/-- The midpoints of the intervals in `S` and the outer quarter points of the others. -/
def cutSet (a b : Fin m → ℝ) (S : Finset (Fin m)) : Finset ℝ :=
  S.image (fun l => quarter a b l 2) ∪
    (Sᶜ.image (fun l => quarter a b l 1) ∪ Sᶜ.image (fun l => quarter a b l 3))

theorem mem_cutSet {a b : Fin m → ℝ} {S : Finset (Fin m)} {z : ℝ} :
    z ∈ cutSet a b S ↔ ∃ l, (l ∈ S ∧ z = quarter a b l 2) ∨
      (l ∉ S ∧ (z = quarter a b l 1 ∨ z = quarter a b l 3)) := by
  simp only [cutSet, Finset.mem_union, Finset.mem_image, Finset.mem_compl]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact ⟨l, Or.inl ⟨hl, rfl⟩⟩
    · exact ⟨l, Or.inr ⟨hl, Or.inl rfl⟩⟩
    · exact ⟨l, Or.inr ⟨hl, Or.inr rfl⟩⟩
  · rintro ⟨l, ⟨hl, rfl⟩ | ⟨hl, rfl | rfl⟩⟩
    · exact Or.inl ⟨l, hl, rfl⟩
    · exact Or.inr (Or.inl ⟨l, hl, rfl⟩)
    · exact Or.inr (Or.inr ⟨l, hl, rfl⟩)

theorem Intervals.card_cutSet {a b : Fin m → ℝ} (h : Intervals a b) (S : Finset (Fin m)) :
    (cutSet a b S).card = S.card + 2 * Sᶜ.card := by
  have hinj : ∀ k, 1 ≤ k → k ≤ 3 → Function.Injective fun l => quarter a b l k :=
    fun k h1 h3 l l' hll' => (h.quarter_eq_quarter h1 h3 h1 h3 hll').1
  have hd : ∀ k k', 1 ≤ k → k ≤ 3 → 1 ≤ k' → k' ≤ 3 → k ≠ k' → ∀ T T' : Finset (Fin m),
      Disjoint (T.image fun l => quarter a b l k) (T'.image fun l => quarter a b l k') := by
    intro k k' h1 h3 h1' h3' hkk' T T'
    rw [Finset.disjoint_left]
    rintro z hz hz'
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨l', -, hl'⟩ := Finset.mem_image.mp hz'
    exact hkk' (h.quarter_eq_quarter h1' h3' h1 h3 hl').2.symm
  rw [cutSet, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (hinj 2 (by norm_num) (by norm_num)),
    Finset.card_image_of_injective _ (hinj 1 (by norm_num) (by norm_num)),
    Finset.card_image_of_injective _ (hinj 3 (by norm_num) (by norm_num))]
  · ring
  · exact hd 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _
  · exact Finset.disjoint_union_right.mpr
      ⟨hd 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _,
        hd 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _⟩

theorem Intervals.mem_cutSet_of_mem {a b : Fin m → ℝ} (h : Intervals a b) {S : Finset (Fin m)}
    {l : Fin m} {z : ℝ} (hz : z ∈ Set.Ioo (a l) (b l)) :
    z ∈ cutSet a b S ↔ (l ∈ S ∧ z = quarter a b l 2) ∨
      (l ∉ S ∧ (z = quarter a b l 1 ∨ z = quarter a b l 3)) := by
  rw [mem_cutSet]
  constructor
  · rintro ⟨l', hl'⟩
    have hq : ∀ k, 1 ≤ k → k ≤ 3 → z = quarter a b l' k → l' = l := fun k h1 h3 hk =>
      h.eq_of_mem (hk ▸ h.quarter_mem l' h1 h3) hz
    rcases hl' with ⟨hS, hk⟩ | ⟨hS, hk | hk⟩
    · obtain rfl := hq 2 (by norm_num) (by norm_num) hk
      exact Or.inl ⟨hS, hk⟩
    · obtain rfl := hq 1 (by norm_num) (by norm_num) hk
      exact Or.inr ⟨hS, Or.inl hk⟩
    · obtain rfl := hq 3 (by norm_num) (by norm_num) hk
      exact Or.inr ⟨hS, Or.inr hk⟩
  · intro h'
    exact ⟨l, h'⟩

theorem Intervals.cutSet_pos {a b : Fin m → ℝ} (h : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    {S : Finset (Fin m)} {z : ℝ} (hz : z ∈ cutSet a b S) : 0 < z := by
  obtain ⟨l, hl⟩ := mem_cutSet.mp hz
  have hq : ∀ k, 1 ≤ k → k ≤ 3 → 0 < quarter a b l k := fun k h1 h3 =>
    (ha l).trans_lt (h.quarter_mem l h1 h3).1
  rcases hl with ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩
  · exact hq 2 (by norm_num) (by norm_num)
  · exact hq 1 (by norm_num) (by norm_num)
  · exact hq 3 (by norm_num) (by norm_num)

/-- The intervals whose midpoint is a root of `P`. -/
def midSet (a b : Fin m → ℝ) (P : ℝ[X]) : Finset (Fin m) :=
  Finset.univ.filter fun l => P.eval (quarter a b l 2) = 0

/-- **Root sets of equipartitioning polynomials.** Under the hypotheses of `zero_structure`, the
roots of `P` form the cut set of `S = midSet a b P`, those of `Q` the cut set of `Sᶜ`, and `P`,
`Q` are multiples of the corresponding `rootPoly`. -/
theorem roots_eq_cutSet {a b : Fin m → ℝ} (hI : Intervals a b) {P Q : ℝ[X]} (hP : P ≠ 0)
    (hQ : Q ≠ 0) {dP dQ : ℕ} (hdP : P.natDegree ≤ dP) (hdQ : Q.natDegree ≤ dQ)
    (hd : dP + dQ ≤ 3 * m)
    (hreg : ∀ l β, volume.real (refRegion a b P Q l β) = (b l - a l) / 4) :
    P.roots.toFinset = cutSet a b (midSet a b P) ∧
      Q.roots.toFinset = cutSet a b (midSet a b P)ᶜ ∧
      P = C P.leadingCoeff * rootPoly (cutSet a b (midSet a b P)) ∧
      Q = C Q.leadingCoeff * rootPoly (cutSet a b (midSet a b P)ᶜ) ∧
      (cutSet a b (midSet a b P)).card = dP ∧ (cutSet a b (midSet a b P)ᶜ).card = dQ := by
  obtain ⟨hstr, hdisj, hcP, hcQ, hrP, hnP, hrQ, hnQ, hin⟩ :=
    zero_structure hI.lt hI.ord hP hQ hdP hdQ hd hreg
  set S := midSet a b P
  have hmemS : ∀ l, l ∈ S ↔ P.eval (quarter a b l 2) = 0 := fun l => by simp [S, midSet]
  have hcom : ∀ z, P.eval z = 0 → Q.eval z = 0 → False := fun z h1 h2 =>
    Finset.disjoint_left.mp hdisj (Multiset.mem_toFinset.mpr ((mem_roots hP).mpr h1))
      (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h2))
  have hq : ∀ l, ∀ z ∈ Set.Ioo (a l) (b l), (P.eval z = 0 ∨ Q.eval z = 0) →
      z = quarter a b l 1 ∨ z = quarter a b l 2 ∨ z = quarter a b l 3 := by
    intro l z hz h
    rcases (hstr l).1.roots z hz h with h | h | h <;> rw [h] <;> norm_num
  -- the structure of each interval, by membership of `l` in `S`
  have hS : ∀ l ∈ S, P.eval (quarter a b l 2) = 0 ∧ Q.eval (quarter a b l 1) = 0 ∧
      Q.eval (quarter a b l 3) = 0 := fun l hl => by
    rcases (hstr l).2 with h | h
    · exact h
    · exact absurd h.1 fun h' => hcom _ ((hmemS l).mp hl) h'
  have hSc : ∀ l ∉ S, Q.eval (quarter a b l 2) = 0 ∧ P.eval (quarter a b l 1) = 0 ∧
      P.eval (quarter a b l 3) = 0 := fun l hl => by
    rcases (hstr l).2 with h | h
    · exact absurd h.1 fun h' => hl ((hmemS l).mpr h')
    · exact h
  have hrootsP : P.roots.toFinset = cutSet a b S := by
    ext z
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
    constructor
    · intro hz
      obtain ⟨l, hl⟩ := hin z (by rw [eval_mul, hz, zero_mul])
      rw [hI.mem_cutSet_of_mem hl]
      rcases hq l z hl (Or.inl hz) with rfl | rfl | rfl
      · by_cases hlS : l ∈ S
        · exact absurd (hS l hlS).2.1 (hcom _ hz)
        · exact Or.inr ⟨hlS, Or.inl rfl⟩
      · exact Or.inl ⟨(hmemS l).mpr hz, rfl⟩
      · by_cases hlS : l ∈ S
        · exact absurd (hS l hlS).2.2 (hcom _ hz)
        · exact Or.inr ⟨hlS, Or.inr rfl⟩
    · intro hz
      obtain ⟨l, ⟨hl, rfl⟩ | ⟨hl, rfl | rfl⟩⟩ := mem_cutSet.mp hz
      · exact (hmemS l).mp hl
      · exact (hSc l hl).2.1
      · exact (hSc l hl).2.2
  have hrootsQ : Q.roots.toFinset = cutSet a b Sᶜ := by
    ext z
    rw [Multiset.mem_toFinset, mem_roots hQ, IsRoot.def]
    constructor
    · intro hz
      obtain ⟨l, hl⟩ := hin z (by rw [eval_mul, hz, mul_zero])
      rw [hI.mem_cutSet_of_mem hl, Finset.mem_compl, not_not]
      rcases hq l z hl (Or.inr hz) with rfl | rfl | rfl
      · by_cases hlS : l ∈ S
        · exact Or.inr ⟨hlS, Or.inl rfl⟩
        · exact absurd hz (hcom _ (hSc l hlS).2.1)
      · by_cases hlS : l ∈ S
        · exact absurd hz (hcom _ ((hmemS l).mp hlS))
        · exact Or.inl ⟨hlS, rfl⟩
      · by_cases hlS : l ∈ S
        · exact Or.inr ⟨hlS, Or.inr rfl⟩
        · exact absurd hz (hcom _ (hSc l hlS).2.2)
    · intro hz
      obtain ⟨l, ⟨hl, rfl⟩ | ⟨hl, rfl | rfl⟩⟩ := mem_cutSet.mp hz
      · exact (hSc l (Finset.mem_compl.mp hl)).1
      · exact (hS l (not_not.mp (Finset.mem_compl.not.mp hl))).2.1
      · exact (hS l (not_not.mp (Finset.mem_compl.not.mp hl))).2.2
  refine ⟨hrootsP, hrootsQ, ?_, ?_, hrootsP ▸ hcP, hrootsQ ▸ hcQ⟩
  · rw [← hrootsP]
    exact eq_C_mul_rootPoly (by omega) (by omega)
  · rw [← hrootsQ]
    exact eq_C_mul_rootPoly (by omega) (by omega)

/-! ### Points of the sphere with prescribed polynomial -/

/-- The point of `ℝ^{c+1} × ℝ^e` with polynomial part the coefficients `P_0, …, P_c` and
vanishing part `ℝ^e`. -/
def embedPoly (c e : ℕ) (P : ℝ[X]) : EuclideanSpace ℝ (Fin (c + e + 1)) :=
  WithLp.toLp 2 fun i => if (i : ℕ) ≤ c then P.coeff i else 0

@[simp] theorem embedPoly_uIdx (P : ℝ[X]) (j : Fin (c + 1)) :
    embedPoly c e P (uIdx c e j) = P.coeff j := by
  simp [embedPoly, Nat.lt_succ_iff.mp j.isLt]

@[simp] theorem embedPoly_vIdx (P : ℝ[X]) (k : Fin e) : embedPoly c e P (vIdx c e k) = 0 := by
  have : ¬((vIdx c e k : ℕ) ≤ c) := by rw [vIdx_val]; omega
  simp only [embedPoly, PiLp.toLp_apply, this, ite_false]

theorem embedPoly_zero_coord (P : ℝ[X]) : embedPoly c e P 0 = P.coeff 0 :=
  embedPoly_uIdx (c := c) (e := e) P 0

theorem refPoly_embedPoly {P : ℝ[X]} (hP : P.natDegree ≤ c) :
    refPoly c e (embedPoly c e P) = P := by
  ext j
  by_cases hj : j ≤ c
  · have := coeff_refPoly (c := c) (e := e) (embedPoly c e P) ⟨j, Nat.lt_succ_of_le hj⟩
    simpa using this
  · rw [coeff_refPoly_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem embedPoly_C_mul (r : ℝ) (P : ℝ[X]) :
    embedPoly c e (C r * P) = r • embedPoly c e P := by
  ext i
  simp only [embedPoly, coeff_C_mul, PiLp.smul_apply, WithLp.ofLp_toLp]
  split_ifs <;> simp

/-- A point with vanishing part `ℝ^e` is the point of its polynomial. -/
theorem eq_embedPoly_refPoly {x : EuclideanSpace ℝ (Fin (c + e + 1))}
    (hv : ∀ k, x (vIdx c e k) = 0) : x = embedPoly c e (refPoly c e x) := by
  ext i
  simp only [embedPoly, WithLp.ofLp_toLp]
  split_ifs with h
  · exact (coeff_refPoly (c := c) (e := e) x ⟨i, Nat.lt_succ_of_le h⟩).symm
  · have := hv ⟨i - (c + 1), by omega⟩
    rw [← this]
    refine congrArg (fun j => x j) (Fin.ext ?_)
    rw [vIdx_val]
    simp only
    omega

/-- The Euclidean norm of the coefficients `P_0, …, P_c`. -/
def coefNorm (c : ℕ) (P : ℝ[X]) : ℝ := √(∑ j : Fin (c + 1), P.coeff j ^ 2)

theorem uNorm_embedPoly (P : ℝ[X]) : uNorm c e (embedPoly c e P) = coefNorm c P := by
  simp [uNorm, coefNorm]

theorem norm_embedPoly (P : ℝ[X]) : ‖embedPoly c e P‖ = coefNorm c P := by
  have h := uNorm_sq_add (c := c) (e := e) (embedPoly c e P)
  simp only [embedPoly_vIdx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero, add_zero, uNorm_embedPoly] at h
  have h1 : 0 ≤ coefNorm c P := Real.sqrt_nonneg _
  nlinarith [norm_nonneg (embedPoly c e P), sq_nonneg (‖embedPoly c e P‖ - coefNorm c P),
    sq_nonneg (‖embedPoly c e P‖ + coefNorm c P)]

theorem coefNorm_pos {P : ℝ[X]} (hP : P ≠ 0) (hd : P.natDegree ≤ c) : 0 < coefNorm c P := by
  refine Real.sqrt_pos.mpr ?_
  obtain ⟨j, hj⟩ : ∃ j : Fin (c + 1), P.coeff j ≠ 0 :=
    ⟨⟨P.natDegree, Nat.lt_succ_of_le hd⟩, by simpa using hP⟩
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j : Fin (c + 1) =>
    P.coeff j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-! ### Zeros of the reference map -/

theorem zeroSet_v {a b : Fin m → ℝ} {x : Pt (c + e)}
    (hx : x ∈ zeroSet (refF c e a b) (refG c e)) (i : Fin 2) (k : Fin e) :
    (x i : EuclideanSpace ℝ (Fin (c + e + 1))) (vIdx c e k) = 0 :=
  congrFun (congrFun hx.2 i) k

theorem zeroSet_uNorm {a b : Fin m → ℝ} {x : Pt (c + e)}
    (hx : x ∈ zeroSet (refF c e a b) (refG c e)) (i : Fin 2) :
    uNorm c e (x i : EuclideanSpace ℝ (Fin (c + e + 1))) = 1 :=
  uNorm_eq_one (by simp) (zeroSet_v hx i)

theorem zeroSet_measure {a b : Fin m → ℝ} (hab : ∀ l, a l < b l) {x : Pt (c + e)}
    (hx : x ∈ zeroSet (refF c e a b) (refG c e)) (l : Fin m) (β : Fin 2 → ZMod 2) :
    volume.real (refRegion a b (refPoly c e (x 0)) (refPoly c e (x 1)) l β) =
      (b l - a l) / 4 := by
  have h := congrFun (congrFun hx.1 l) β
  simp only [refF, zeroSet_uNorm hx, one_mul, Pi.zero_apply] at h
  have hL := sub_pos.mpr (hab l)
  field_simp at h
  linarith

/-- **Normal form of the zeros** (Lemma 4.5 of arXiv:1509.02959 for two hyperplanes). If
`2c = 3m`, a zero `x` of the reference map has `|S| = m/2` for the set `S` of intervals whose
midpoint is a root of `P = p_{x₀}`, and `x₀`, `x₁` are multiples of the points of
`rootPoly (cutSet S)`, `rootPoly (cutSet Sᶜ)`. -/
theorem zero_normalForm {a b : Fin m → ℝ} (hI : Intervals a b) (hc : 2 * c = 3 * m)
    {x : Pt (c + e)} (hx : x ∈ zeroSet (refF c e a b) (refG c e)) :
    2 * (midSet a b (refPoly c e (x 0))).card = m ∧
      (x 0 : EuclideanSpace ℝ (Fin (c + e + 1))) = (refPoly c e (x 0)).leadingCoeff •
        embedPoly c e (rootPoly (cutSet a b (midSet a b (refPoly c e (x 0))))) ∧
      (x 1 : EuclideanSpace ℝ (Fin (c + e + 1))) = (refPoly c e (x 1)).leadingCoeff •
        embedPoly c e (rootPoly (cutSet a b (midSet a b (refPoly c e (x 0)))ᶜ)) := by
  have hP := refPoly_ne_zero (c := c) (e := e) (x := (x 0 : EuclideanSpace ℝ (Fin (c + e + 1))))
    (by rw [zeroSet_uNorm hx]; norm_num)
  have hQ := refPoly_ne_zero (c := c) (e := e) (x := (x 1 : EuclideanSpace ℝ (Fin (c + e + 1))))
    (by rw [zeroSet_uNorm hx]; norm_num)
  obtain ⟨-, -, hPe, hQe, hcard, -⟩ := roots_eq_cutSet hI hP hQ (natDegree_refPoly_le _)
    (natDegree_refPoly_le _) (by omega) (zeroSet_measure hI.lt hx)
  refine ⟨?_, ?_, ?_⟩
  · rw [hI.card_cutSet] at hcard
    have := Finset.card_compl_add_card (midSet a b (refPoly c e (x 0)))
    simp only [Fintype.card_fin] at this
    omega
  · conv_lhs => rw [eq_embedPoly_refPoly (zeroSet_v hx 0), hPe]
    rw [embedPoly_C_mul]
  · conv_lhs => rw [eq_embedPoly_refPoly (zeroSet_v hx 1), hQe]
    rw [embedPoly_C_mul]

/-! ### The zeros with given cut sets -/

/-- `rootPoly A` changes sign across a root `q` if no other root lies in `[u, v]`. -/
theorem rootPoly_flip {A : Finset ℝ} {q u v : ℝ} (hq : q ∈ A) (hu : u < q) (hv : q < v)
    (hA : ∀ r ∈ A, r ≠ q → r < u ∨ v < r) :
    (rootPoly A).eval u * (rootPoly A).eval v < 0 := by
  have hR : 0 < (rootPoly (A.erase q)).eval u * (rootPoly (A.erase q)).eval v :=
    eval_mul_pos_of_forall_ne (hu.trans hv).le fun z hz h0 => by
      have hz' := (eval_rootPoly_eq_zero_iff _ z).mp h0
      rcases hA z (Finset.mem_of_mem_erase hz') (Finset.ne_of_mem_erase hz') with h | h
      · linarith [hz.1]
      · linarith [hz.2]
  have hsplit : ∀ t, (rootPoly A).eval t = (t - q) * (rootPoly (A.erase q)).eval t := fun t => by
    rw [eval_rootPoly, eval_rootPoly, Finset.mul_prod_erase A (fun r => t - r) hq]
  rw [hsplit, hsplit]
  have h1 : (u - q) * (v - q) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  nlinarith

theorem gapMid_quarter (a b : Fin m → ℝ) (l : Fin m) (k : Fin 4) :
    gapMid a b l (fun k : Fin 3 => quarter a b l (k + 1)) k =
      a l + (2 * k + 1) * (b l - a l) / 8 := by
  fin_cases k <;> simp [gapMid, gapLo, gapHi, quarter] <;> ring

/-- The points of a cut set other than the quarter point `q_{k+1}` of `I_l` avoid the interval
between the midpoints of the adjacent gaps. -/
theorem Intervals.cutSet_outside {a b : Fin m → ℝ} (h : Intervals a b) {S : Finset (Fin m)}
    {l : Fin m} (k : Fin 3) {z : ℝ} (hz : z ∈ cutSet a b S) (hne : z ≠ quarter a b l (k + 1)) :
    z < a l + (2 * k + 1) * (b l - a l) / 8 ∨ a l + (2 * k + 3) * (b l - a l) / 8 < z := by
  have hL := sub_pos.mpr (h.lt l)
  by_contra hno
  push Not at hno
  have hk : (k : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have hzI : z ∈ Set.Ioo (a l) (b l) := by
    constructor <;> nlinarith [hno.1, hno.2, (Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ k)]
  rcases (h.mem_cutSet_of_mem hzI).mp hz with ⟨-, rfl⟩ | ⟨-, rfl | rfl⟩ <;>
    fin_cases k <;> simp_all [quarter] <;> nlinarith

theorem eval_C_mul_rootPoly_eq_zero_iff {s : ℝ} (hs : s ≠ 0) (A : Finset ℝ) (t : ℝ) :
    (C s * rootPoly A).eval t = 0 ↔ t ∈ A := by
  rw [eval_mul, eval_C, mul_eq_zero, eval_rootPoly_eq_zero_iff]
  simp [hs]

/-- **The zeros with given cut sets** (the converse of `roots_eq_cutSet`): for nonzero `s`,
`s'` the polynomials `s rootPoly (cutSet S)` and `s' rootPoly (cutSet Sᶜ)` equipart every
interval. -/
theorem measureReal_refRegion_cutSet {a b : Fin m → ℝ} (hI : Intervals a b) (S : Finset (Fin m))
    {s s' : ℝ} (hs : s ≠ 0) (hs' : s' ≠ 0) (l : Fin m) (β : Fin 2 → ZMod 2) :
    volume.real (refRegion a b (C s * rootPoly (cutSet a b S)) (C s' * rootPoly (cutSet a b Sᶜ))
      l β) = (b l - a l) / 4 := by
  set P := C s * rootPoly (cutSet a b S)
  set Q := C s' * rootPoly (cutSet a b Sᶜ)
  have hP : P ≠ 0 := mul_ne_zero (C_ne_zero.mpr hs) (rootPoly_ne_zero _)
  have hQ : Q ≠ 0 := mul_ne_zero (C_ne_zero.mpr hs') (rootPoly_ne_zero _)
  have hPz : ∀ t, P.eval t = 0 ↔ t ∈ cutSet a b S := eval_C_mul_rootPoly_eq_zero_iff hs _
  have hQz : ∀ t, Q.eval t = 0 ↔ t ∈ cutSet a b Sᶜ := eval_C_mul_rootPoly_eq_zero_iff hs' _
  have hL := sub_pos.mpr (hI.lt l)
  have hT : ThreeRoots a b P Q l (fun k => quarter a b l (k + 1)) := by
    refine ⟨?_, ?_, ?_, ?_, fun z hz hz0 => ?_⟩
    · simp only [quarter]; norm_num; linarith
    · simp only [quarter]; norm_num; linarith
    · simp only [quarter]; norm_num; linarith
    · simp only [quarter]; norm_num; linarith
    · rw [hPz, hQz, hI.mem_cutSet_of_mem hz, hI.mem_cutSet_of_mem hz] at hz0
      norm_num
      rcases hz0 with (⟨-, h⟩ | ⟨-, h | h⟩) | (⟨-, h⟩ | ⟨-, h | h⟩) <;> simp [h]
  have hcommon : ∀ z ∈ Set.Ioo (a l) (b l), P.eval z = 0 → Q.eval z ≠ 0 := by
    intro z hz h1 h2
    rw [hPz, hI.mem_cutSet_of_mem hz] at h1
    rw [hQz, hI.mem_cutSet_of_mem hz] at h2
    have q12 : quarter a b l 1 ≠ quarter a b l 2 := fun h => by
      have := quarter_injective (hI.lt l) h; omega
    have q32 : quarter a b l 3 ≠ quarter a b l 2 := fun h => by
      have := quarter_injective (hI.lt l) h; omega
    rcases h1 with ⟨h1, rfl⟩ | ⟨h1, rfl | rfl⟩ <;> rcases h2 with ⟨h2, h⟩ | ⟨h2, h | h⟩ <;>
      simp_all
  have hq : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → quarter a b l k ∈ Set.Ioo (a l) (b l) :=
    fun k h1 h3 => hI.quarter_mem l h1 h3
  have hown : (P.eval (quarter a b l 2) = 0 ∧ Q.eval (quarter a b l 1) = 0 ∧
        Q.eval (quarter a b l 3) = 0) ∨
      (Q.eval (quarter a b l 2) = 0 ∧ P.eval (quarter a b l 1) = 0 ∧
        P.eval (quarter a b l 3) = 0) := by
    simp only [hPz, hQz, hI.mem_cutSet_of_mem (hq 1 le_rfl (by norm_num)),
      hI.mem_cutSet_of_mem (hq 2 (by norm_num) (by norm_num)),
      hI.mem_cutSet_of_mem (hq 3 (by norm_num) le_rfl), Finset.mem_compl]
    by_cases hl : l ∈ S <;> simp [hl]
  have hflip : ∀ (A : Finset ℝ) {σ : ℝ}, σ ≠ 0 → (∀ z ∈ A, ∃ T, z ∈ cutSet a b T) →
      ∀ k : Fin 3, (C σ * rootPoly A).eval (quarter a b l (k + 1)) = 0 →
      (C σ * rootPoly A).eval (gapMid a b l (fun k => quarter a b l (k + 1)) k.castSucc) *
        (C σ * rootPoly A).eval (gapMid a b l (fun k => quarter a b l (k + 1)) k.succ) < 0 := by
    intro A σ hσ hA k hk
    rw [eval_C_mul_rootPoly_eq_zero_iff hσ] at hk
    simp only [eval_mul, eval_C, gapMid_quarter, Fin.val_castSucc, Fin.val_succ]
    have := rootPoly_flip (A := A) (q := quarter a b l (k + 1))
      (u := a l + (2 * k + 1) * (b l - a l) / 8) (v := a l + (2 * ((k + 1 : ℕ) : ℝ) + 1) *
        (b l - a l) / 8) hk (by simp only [quarter]; push_cast; nlinarith)
      (by simp only [quarter]; push_cast; nlinarith) fun r hr hne => by
        obtain ⟨T, hT⟩ := hA r hr
        have := hI.cutSet_outside k hT hne
        push_cast
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
    nlinarith [sq_pos_of_ne_zero hσ]
  refine measureReal_refRegion_of_threeRoots hP hQ (hI.lt l) hT hown hcommon
    (hflip _ hs fun z hz => ⟨S, hz⟩) (hflip _ hs' fun z hz => ⟨Sᶜ, hz⟩) β

/-- The absolute value `|π_A(0)| / |π_A|` of the coordinate `0` of the unit multiples of
`π_A = rootPoly A`. -/
def cutVal (c : ℕ) (A : Finset ℝ) : ℝ := |(rootPoly A).coeff 0| / coefNorm c (rootPoly A)

theorem rootPoly_coeff_zero_ne_zero {A : Finset ℝ} (hA : ∀ r ∈ A, 0 < r) :
    (rootPoly A).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, Ne, eval_rootPoly_eq_zero_iff]
  exact fun h => (hA 0 h).false

theorem cutVal_pos {A : Finset ℝ} (hA : ∀ r ∈ A, 0 < r) (hc : A.card ≤ c) : 0 < cutVal c A :=
  div_pos (abs_pos.mpr (rootPoly_coeff_zero_ne_zero hA))
    (coefNorm_pos (rootPoly_ne_zero A) (by rw [natDegree_rootPoly]; exact hc))

/-- The unit multiple of `P` with positive coordinate `0` (if `P(0) ≠ 0`). -/
def unitVec (c e : ℕ) (P : ℝ[X]) : EuclideanSpace ℝ (Fin (c + e + 1)) :=
  ((if 0 < P.coeff 0 then 1 else -1) / coefNorm c P) • embedPoly c e P

theorem norm_unitVec {P : ℝ[X]} (hP : P ≠ 0) (hd : P.natDegree ≤ c) : ‖unitVec c e P‖ = 1 := by
  have hpos := coefNorm_pos hP hd
  rw [unitVec, norm_smul, norm_embedPoly, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  split_ifs <;> simp [hpos.ne']

theorem unitVec_zero (P : ℝ[X]) : unitVec c e P 0 = |P.coeff 0| / coefNorm c P := by
  rw [unitVec, PiLp.smul_apply, embedPoly_zero_coord, smul_eq_mul]
  split_ifs with h
  · rw [abs_of_pos h]; ring
  · rw [abs_of_nonpos (not_lt.mp h)]; ring

theorem refPoly_unitVec {P : ℝ[X]} (hd : P.natDegree ≤ c) :
    refPoly c e (unitVec c e P) =
      C ((if 0 < P.coeff 0 then 1 else -1) / coefNorm c P) * P := by
  rw [unitVec, ← embedPoly_C_mul, refPoly_embedPoly]
  exact (natDegree_C_mul_le _ _).trans hd

/-- The coordinates `0` of a zero are `± cutVal` of its cut sets. -/
theorem zero_abs_coord {a b : Fin m → ℝ} (hI : Intervals a b) (hc : 2 * c = 3 * m)
    {x : Pt (c + e)} (hx : x ∈ zeroSet (refF c e a b) (refG c e)) (i : Fin 2) :
    |(x i : EuclideanSpace ℝ (Fin (c + e + 1))) 0| = cutVal c (cutSet a b
      (if i = 0 then midSet a b (refPoly c e (x 0)) else (midSet a b (refPoly c e (x 0)))ᶜ)) := by
  obtain ⟨hcard, h0, h1⟩ := zero_normalForm hI hc hx
  set S := midSet a b (refPoly c e (x 0))
  have key : ∀ (y : EuclideanSpace ℝ (Fin (c + e + 1))) (T : Finset (Fin m)) (r : ℝ),
      ‖y‖ = 1 → 2 * T.card = m → y = r • embedPoly c e (rootPoly (cutSet a b T)) →
      |y 0| = cutVal c (cutSet a b T) := by
    intro y T r hy hT hyr
    have hdeg : (rootPoly (cutSet a b T)).natDegree ≤ c := by
      rw [natDegree_rootPoly, hI.card_cutSet]
      have := Finset.card_compl_add_card T
      simp only [Fintype.card_fin] at this
      omega
    have hpos := coefNorm_pos (rootPoly_ne_zero (cutSet a b T)) hdeg
    have hn : |r| * coefNorm c (rootPoly (cutSet a b T)) = 1 := by
      rw [← hy, hyr, norm_smul, norm_embedPoly, Real.norm_eq_abs]
    rw [hyr, PiLp.smul_apply, embedPoly_zero_coord, smul_eq_mul, abs_mul, cutVal,
      eq_div_iff hpos.ne']
    calc |r| * |(rootPoly (cutSet a b T)).coeff 0| * coefNorm c (rootPoly (cutSet a b T))
        = (|r| * coefNorm c (rootPoly (cutSet a b T))) * |(rootPoly (cutSet a b T)).coeff 0| := by
          ring
      _ = _ := by rw [hn, one_mul]
  fin_cases i
  · exact key _ S _ (by simp) hcard h0
  · refine key _ Sᶜ _ (by simp) ?_ h1
    have := Finset.card_compl_add_card S
    simp only [Fintype.card_fin] at this
    omega

theorem midSet_C_mul_rootPoly {a b : Fin m → ℝ} (hI : Intervals a b) (S : Finset (Fin m))
    {s : ℝ} (hs : s ≠ 0) : midSet a b (C s * rootPoly (cutSet a b S)) = S := by
  ext l
  simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and,
    eval_C_mul_rootPoly_eq_zero_iff hs,
    hI.mem_cutSet_of_mem (hI.quarter_mem l (by norm_num : 1 ≤ 2) (by norm_num : 2 ≤ 3))]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h | h⟩)
    · exact h
    · exact absurd (quarter_injective (hI.lt l) h) (by norm_num)
    · exact absurd (quarter_injective (hI.lt l) h) (by norm_num)
  · exact fun h => by simp [h]

/-- **Existence of the zeros**: for `|S| = m/2` the unit multiples of `rootPoly (cutSet S)` and
`rootPoly (cutSet Sᶜ)` with positive coordinates `0` form a zero of the reference map. -/
theorem exists_zero_of_card {a b : Fin m → ℝ} (hI : Intervals a b) (hc : 2 * c = 3 * m)
    {S : Finset (Fin m)} (hS : 2 * S.card = m) :
    ∃ x ∈ zeroSet (refF c e a b) (refG c e), midSet a b (refPoly c e (x 0)) = S ∧
      (x 0 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 = cutVal c (cutSet a b S) ∧
      (x 1 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 = cutVal c (cutSet a b Sᶜ) := by
  have hdeg : ∀ T : Finset (Fin m), 2 * T.card = m ∨ 2 * Tᶜ.card = m →
      (rootPoly (cutSet a b T)).natDegree ≤ c := by
    intro T hT
    rw [natDegree_rootPoly, hI.card_cutSet]
    have := Finset.card_compl_add_card T
    simp only [Fintype.card_fin] at this
    omega
  have hA := hdeg S (Or.inl hS)
  have hB := hdeg Sᶜ (Or.inr (by rw [compl_compl]; exact hS))
  have hP := rootPoly_ne_zero (cutSet a b S)
  have hQ := rootPoly_ne_zero (cutSet a b Sᶜ)
  let x : Pt (c + e) :=
    ![⟨unitVec c e (rootPoly (cutSet a b S)), mem_sphere_zero_iff_norm.mpr (norm_unitVec hP hA)⟩,
      ⟨unitVec c e (rootPoly (cutSet a b Sᶜ)), mem_sphere_zero_iff_norm.mpr (norm_unitVec hQ hB)⟩]
  have hx0 : (x 0 : EuclideanSpace ℝ (Fin (c + e + 1))) =
      unitVec c e (rootPoly (cutSet a b S)) := rfl
  have hx1 : (x 1 : EuclideanSpace ℝ (Fin (c + e + 1))) =
      unitVec c e (rootPoly (cutSet a b Sᶜ)) := rfl
  have hs : ∀ R : ℝ[X], R ≠ 0 → R.natDegree ≤ c →
      (if 0 < R.coeff 0 then (1 : ℝ) else -1) / coefNorm c R ≠ 0 := fun R hR hd =>
    div_ne_zero (by split_ifs <;> norm_num) (coefNorm_pos hR hd).ne'
  have hu : ∀ R : ℝ[X], R ≠ 0 → R.natDegree ≤ c → uNorm c e (unitVec c e R) = 1 :=
    fun R hR hd => uNorm_eq_one (norm_unitVec hR hd) fun k => by simp [unitVec]
  refine ⟨x, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · funext l β
    simp only [refF, hx0, hx1, hu _ hP hA, hu _ hQ hB, refPoly_unitVec hA, refPoly_unitVec hB,
      measureReal_refRegion_cutSet hI S (hs _ hP hA) (hs _ hQ hB) l β, one_mul, Pi.zero_apply]
    have := sub_pos.mpr (hI.lt l)
    field_simp
    ring
  · funext i k
    fin_cases i <;> simp [refG, x, unitVec]
  · rw [hx0, refPoly_unitVec hA]
    exact midSet_C_mul_rootPoly hI S (hs _ hP hA)
  · rw [hx0, unitVec_zero, cutVal]
  · rw [hx1, unitVec_zero, cutVal]

/-! ### The zeros over `region₀` -/

/-- The sets `S` of `m/2` intervals whose zero lies in `region₀`: those with
`cutVal (cutSet S) < cutVal (cutSet Sᶜ)`. -/
def lowerSets (c : ℕ) (a b : Fin m → ℝ) : Finset (Finset (Fin m)) :=
  (Finset.univ.powersetCard (m / 2)).filter fun S =>
    cutVal c (cutSet a b S) < cutVal c (cutSet a b Sᶜ)

theorem Intervals.rootPoly_coeff_zero_ne_zero {a b : Fin m → ℝ} (hI : Intervals a b)
    (ha : ∀ l, 0 ≤ a l) (S : Finset (Fin m)) : (rootPoly (cutSet a b S)).coeff 0 ≠ 0 :=
  _root_.TopComb.MassPartition.rootPoly_coeff_zero_ne_zero fun _ hr => hI.cutSet_pos ha hr

theorem two_mul_card_compl {S : Finset (Fin m)} (hS : 2 * S.card = m) : 2 * Sᶜ.card = m := by
  have := Finset.card_compl_add_card S
  simp only [Fintype.card_fin] at this
  omega

/-- Two zeros with the same set `S` and the same signs of the coordinates `0` agree. -/
theorem zero_eq_of_midSet_eq {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    (hc : 2 * c = 3 * m) {x y : Pt (c + e)} (hx : x ∈ zeroSet (refF c e a b) (refG c e))
    (hy : y ∈ zeroSet (refF c e a b) (refG c e))
    (hS : midSet a b (refPoly c e (x 0)) = midSet a b (refPoly c e (y 0)))
    (h0 : 0 < (x 0 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 ↔
      0 < (y 0 : EuclideanSpace ℝ (Fin (c + e + 1))) 0)
    (h1 : 0 < (x 1 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 ↔
      0 < (y 1 : EuclideanSpace ℝ (Fin (c + e + 1))) 0) : x = y := by
  have key : ∀ (u v : EuclideanSpace ℝ (Fin (c + e + 1))) (r r' : ℝ) (T : Finset (Fin m)),
      u 0 = v 0 → u = r • embedPoly c e (rootPoly (cutSet a b T)) →
      v = r' • embedPoly c e (rootPoly (cutSet a b T)) → u = v := by
    intro u v r r' T h0 hu hv
    have hne := hI.rootPoly_coeff_zero_ne_zero ha T
    rw [hu, hv, PiLp.smul_apply, PiLp.smul_apply, embedPoly_zero_coord, smul_eq_mul,
      smul_eq_mul] at h0
    rw [hu, hv, mul_right_cancel₀ hne h0]
  have hcoord : ∀ i, (x i : EuclideanSpace ℝ (Fin (c + e + 1))) 0 =
      (y i : EuclideanSpace ℝ (Fin (c + e + 1))) 0 := by
    intro i
    have hxa := zero_abs_coord hI hc hx i
    have hya := zero_abs_coord hI hc hy i
    rw [← hS] at hya
    rw [← hya] at hxa
    have hpos : 0 < |(x i : EuclideanSpace ℝ (Fin (c + e + 1))) 0| := by
      rw [zero_abs_coord hI hc hx i]
      obtain ⟨hcard, -⟩ := zero_normalForm hI hc hx
      refine cutVal_pos (fun _ hr => hI.cutSet_pos ha hr) ?_
      rw [hI.card_cutSet]
      have h' := two_mul_card_compl hcard
      have := Finset.card_compl_add_card (midSet a b (refPoly c e (x 0)))
      simp only [Fintype.card_fin] at this
      fin_cases i <;> simp <;> omega
    have hsgn : 0 < (x i : EuclideanSpace ℝ (Fin (c + e + 1))) 0 ↔
        0 < (y i : EuclideanSpace ℝ (Fin (c + e + 1))) 0 := by
      fin_cases i
      · exact h0
      · exact h1
    rcases lt_or_gt_of_ne (abs_pos.mp hpos) with hn | hp
    · have hn' : (y i : EuclideanSpace ℝ (Fin (c + e + 1))) 0 < 0 := by
        rcases lt_trichotomy ((y i : EuclideanSpace ℝ (Fin (c + e + 1))) 0) 0 with h | h | h
        · exact h
        · rw [h, abs_zero] at hxa; rw [hxa] at hpos; exact absurd hpos (lt_irrefl 0)
        · exact absurd (hsgn.mpr h) (not_lt.mpr hn.le)
      rw [abs_of_neg hn, abs_of_neg hn'] at hxa
      linarith
    · rw [abs_of_pos hp, abs_of_pos (hsgn.mp hp)] at hxa
      exact hxa
  obtain ⟨-, hx0, hx1⟩ := zero_normalForm hI hc hx
  obtain ⟨-, hy0, hy1⟩ := zero_normalForm hI hc hy
  rw [← hS] at hy0 hy1
  funext i
  apply Subtype.ext
  fin_cases i
  · exact key _ _ _ _ _ (hcoord 0) hx0 hy0
  · exact key _ _ _ _ _ (hcoord 1) hx1 hy1

theorem zero_coord_pos_eq {a b : Fin m → ℝ} (hI : Intervals a b) (hc : 2 * c = 3 * m)
    {x : Pt (c + e)} (hx : x ∈ zeroSet (refF c e a b) (refG c e)) (i : Fin 2)
    (hpos : 0 < (x i : EuclideanSpace ℝ (Fin (c + e + 1))) 0) :
    (x i : EuclideanSpace ℝ (Fin (c + e + 1))) 0 = cutVal c (cutSet a b
      (if i = 0 then midSet a b (refPoly c e (x 0)) else (midSet a b (refPoly c e (x 0)))ᶜ)) := by
  rw [← zero_abs_coord hI hc hx i, abs_of_pos hpos]

theorem zero_coord_ne_zero {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    (hc : 2 * c = 3 * m) {x : Pt (c + e)} (hx : x ∈ zeroSet (refF c e a b) (refG c e))
    (i : Fin 2) : (x i : EuclideanSpace ℝ (Fin (c + e + 1))) 0 ≠ 0 := by
  rw [← abs_pos, zero_abs_coord hI hc hx i]
  obtain ⟨hcard, -⟩ := zero_normalForm hI hc hx
  refine cutVal_pos (fun _ hr => hI.cutSet_pos ha hr) ?_
  rw [hI.card_cutSet]
  have h' := two_mul_card_compl hcard
  have := Finset.card_compl_add_card (midSet a b (refPoly c e (x 0)))
  simp only [Fintype.card_fin] at this
  fin_cases i <;> simp <;> omega

/-- **The zeros over `region₀`** are in bijection with `lowerSets`. -/
theorem ncard_zeroSet_inter_region₀ {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    (hc : 2 * c = 3 * m) :
    (zeroSet (refF c e a b) (refG c e) ∩ region₀ (c + e)).ncard = (lowerSets c a b).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun x _ => midSet a b (refPoly c e (x 0))) ?_ ?_ ?_
  · rintro x ⟨hx, h0, h01⟩
    obtain ⟨hcard, -⟩ := zero_normalForm hI hc hx
    have e0 := zero_coord_pos_eq hI hc hx 0 h0
    have e1 := zero_coord_pos_eq hI hc hx 1 (h0.trans h01)
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at e0 e1
    simp only [lowerSets, Finset.coe_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Set.mem_ofPred_eq]
    exact ⟨by omega, e0 ▸ e1 ▸ h01⟩
  · rintro x y ⟨hx, hx0, hx01⟩ ⟨hy, hy0, hy01⟩ hS
    exact zero_eq_of_midSet_eq hI ha hc hx hy hS (iff_of_true hx0 hy0)
      (iff_of_true (hx0.trans hx01) (hy0.trans hy01))
  · intro S hS
    simp only [lowerSets, Finset.coe_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Set.mem_ofPred_eq] at hS
    have hm : 2 * S.card = m := by omega
    obtain ⟨x, hx, hxS, hx0, hx1⟩ := exists_zero_of_card (e := e) hI hc hm
    refine ⟨x, ⟨hx, ?_, ?_⟩, hxS⟩
    · rw [hx0]
      refine cutVal_pos (fun _ hr => hI.cutSet_pos ha hr) ?_
      rw [hI.card_cutSet]
      have := Finset.card_compl_add_card S
      simp only [Fintype.card_fin] at this
      omega
    · rw [hx0, hx1]
      exact hS.2

/-- **The walls**: if no `S` with `|S| = m/2` has `cutVal (cutSet S) = cutVal (cutSet Sᶜ)`, no
zero lies on `{x₀ = 0}` or on `{x₀ = y₀}` (with `0 ≤ x₀ ≤ y₀`). -/
theorem ref_not_mem_zeroSet_wall {a b : Fin m → ℝ} (hI : Intervals a b) (ha : ∀ l, 0 ≤ a l)
    (hc : 2 * c = 3 * m)
    (hwall : ∀ S : Finset (Fin m), 2 * S.card = m →
      cutVal c (cutSet a b S) ≠ cutVal c (cutSet a b Sᶜ))
    (p : Pt (c + e)) (h0 : 0 ≤ (p 0 : EuclideanSpace ℝ (Fin (c + e + 1))) 0)
    (h : (p 0 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 = 0 ∨
      (p 0 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 = (p 1 : EuclideanSpace ℝ (Fin (c + e + 1))) 0) :
    p ∉ zeroSet (refF c e a b) (refG c e) := by
  intro hp
  have hne := zero_coord_ne_zero hI ha hc hp 0
  rcases h with h | h
  · exact hne h
  have hpos : 0 < (p 0 : EuclideanSpace ℝ (Fin (c + e + 1))) 0 := lt_of_le_of_ne h0 (Ne.symm hne)
  have e0 := zero_coord_pos_eq hI hc hp 0 hpos
  have e1 := zero_coord_pos_eq hI hc hp 1 (h ▸ hpos)
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at e0 e1
  obtain ⟨hcard, -⟩ := zero_normalForm hI hc hp
  exact hwall _ hcard (e0 ▸ e1 ▸ h)

/-! ### Counting -/

/-- Under the wall condition, complementation pairs the `S` with `|S| = m/2` off: half of them
lie in `lowerSets`. -/
theorem two_mul_card_lowerSets {a b : Fin m → ℝ} (hm : 2 ∣ m)
    (hwall : ∀ S : Finset (Fin m), 2 * S.card = m →
      cutVal c (cutSet a b S) ≠ cutVal c (cutSet a b Sᶜ)) :
    2 * (lowerSets c a b).card = m.choose (m / 2) := by
  have hcomp : ∀ S : Finset (Fin m), S ∈ Finset.univ.powersetCard (m / 2) →
      Sᶜ ∈ Finset.univ.powersetCard (m / 2) := by
    intro S hS
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    have := Finset.card_compl_add_card S
    simp only [Fintype.card_fin] at this
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ.powersetCard (m / 2))
    (fun S => cutVal c (cutSet a b S) < cutVal c (cutSet a b Sᶜ))
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hsplit
  rw [← hsplit, lowerSets, two_mul]
  congr 1
  refine Finset.card_nbij' (fun S => Sᶜ) (fun S => Sᶜ) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hS ⊢
    refine ⟨hcomp S hS.1, ?_⟩
    rw [compl_compl]
    exact not_lt.mpr hS.2.le
  · intro S hS
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hS ⊢
    refine ⟨hcomp S hS.1, ?_⟩
    have hS' := hS.1
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS'
    rw [compl_compl]
    exact lt_of_le_of_ne (not_lt.mp hS.2) (hwall S (by omega)).symm
  · intro S _
    simp
  · intro S _
    simp

theorem odd_choose_two_pow_sub_one (t : ℕ) {k : ℕ} (hk : k ≤ 2 ^ t - 1) :
    Odd ((2 ^ t - 1).choose k) := by
  induction t generalizing k with
  | zero => simp_all
  | succ t ih =>
    have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2 ^ (t + 1) - 1)
      (k := k)
    have h1 : (2 ^ (t + 1) - 1) % 2 = 1 := by
      have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have h2 : (2 ^ (t + 1) - 1) / 2 = 2 ^ t - 1 := by
      have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have h3 : Nat.choose 1 (k % 2) = 1 := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
    rw [h1, h2, h3, one_mul] at hl
    have hk' : k / 2 ≤ 2 ^ t - 1 := by rw [pow_succ] at hk; omega
    have := ih hk'
    rw [Nat.odd_iff] at this ⊢
    exact Eq.trans hl this

theorem choose_two_pow_succ (s : ℕ) :
    (2 ^ (s + 1)).choose (2 ^ s) = 2 * (2 ^ (s + 1) - 1).choose (2 ^ s - 1) := by
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ s = N + 1 := ⟨2 ^ s - 1, by have := Nat.one_le_two_pow (n := s); omega⟩
  have h2 : 2 ^ (s + 1) = 2 * N + 1 + 1 := by rw [pow_succ, hN]; ring
  rw [h2, hN, Nat.choose_succ_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.succ_eq_add_one,
    Nat.choose_symm_half]
  ring

/-- **The odd count** for `m = 2^{s+1}`: `|lowerSets| = C(m, m/2)/2 = C(m − 1, m/2 − 1)` is odd. -/
theorem odd_card_lowerSets {a b : Fin m → ℝ} (s : ℕ) (hm : m = 2 ^ (s + 1))
    (hwall : ∀ S : Finset (Fin m), 2 * S.card = m →
      cutVal c (cutSet a b S) ≠ cutVal c (cutSet a b Sᶜ)) :
    Odd (lowerSets c a b).card := by
  subst hm
  have h := two_mul_card_lowerSets ⟨2 ^ s, by ring⟩ hwall
  have hhalf : 2 ^ (s + 1) / 2 = 2 ^ s := by rw [pow_succ]; omega
  rw [hhalf, choose_two_pow_succ] at h
  have := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h
  rw [this]
  exact odd_choose_two_pow_sub_one (s + 1)
    (by have := Nat.one_le_two_pow (n := s); rw [pow_succ]; omega)

end TopComb.MassPartition
