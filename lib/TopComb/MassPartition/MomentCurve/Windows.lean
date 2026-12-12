module

public import TopComb.MassPartition.MomentCurve.Walls

/-!
# Polynomials with one root in each window

Near a zero of the reference map with set `S`, the polynomial `P` keeps one simple root in each
window around the points of `cutSet S`. The windows are the intervals between the *test points*
`testPt l k = a_l + (2k+1)|I_l|/8`, `k ≤ 3`, the midpoints of the gaps between the quarter points;
the root positions are indexed by `own S ⊆ Fin m × Fin 3`, the position `(l, j)` standing for the
quarter point `a_l + (j+1)|I_l|/4`.

* `InChart a b S σ P`: `P` has the sign of `σ rootPoly (cutSet S)` at every test point;
* `exists_roots_of_inChart`: then `P` has exactly one root in each window of `own S`, no other
  root, and is a multiple of `rootsPoly ρ (own S) = ∏_{(l,j) ∈ own S} (X − ρ_{l,j})`;
* `measureReal_refRegion_of_inChart`: for such `P`, `Q` (with `Sᶜ`), the region of `I_l` with
  the sign pattern `refPat l k` of the reference zero at the test point `k` is the `k`-th gap
  between the roots.
-/

@[expose] public section

noncomputable section

open Finset Polynomial MeasureTheory

namespace TopComb.MassPartition

variable {c m : ℕ}

/-! ### Test points and windows -/

/-- The test points `a_l + (2k+1)|I_l|/8`. -/
def testPt (a b : Fin m → ℝ) (l : Fin m) (k : ℕ) : ℝ := a l + (2 * k + 1) * (b l - a l) / 8

/-- The window `(testPt l j, testPt l (j+1))` around the quarter point `a_l + (j+1)|I_l|/4`. -/
def window (a b : Fin m → ℝ) (p : Fin m × Fin 3) : Set ℝ :=
  Set.Ioo (testPt a b p.1 p.2) (testPt a b p.1 (p.2 + 1))

/-- The quarter points `a_l + (j+1)|I_l|/4`, `j < 3`. -/
def quarterRoots (a b : Fin m → ℝ) (l : Fin m) (j : Fin 3) : ℝ := quarter a b l (j + 1)

/-- The positions of the roots of `rootPoly (cutSet S)`. -/
def own (S : Finset (Fin m)) : Finset (Fin m × Fin 3) :=
  Finset.univ.filter fun p => (p.1 ∈ S ↔ p.2 = 1)

/-- The monic polynomial with roots `ρ_{l,j}`, `(l, j) ∈ O`. -/
def rootsPoly (ρ : Fin m → Fin 3 → ℝ) (O : Finset (Fin m × Fin 3)) : ℝ[X] :=
  ∏ p ∈ O, (X - C (ρ p.1 p.2))

theorem mem_own {S : Finset (Fin m)} {p : Fin m × Fin 3} : p ∈ own S ↔ (p.1 ∈ S ↔ p.2 = 1) := by
  simp [own]

theorem own_compl (S : Finset (Fin m)) : own Sᶜ = (own S)ᶜ := by
  ext p
  simp only [mem_own, Finset.mem_compl]
  tauto

theorem testPt_mono {a b : Fin m → ℝ} {l : Fin m} (hab : a l < b l) {k k' : ℕ} (h : k < k') :
    testPt a b l k < testPt a b l k' := by
  have hk : (k : ℝ) < k' := by exact_mod_cast h
  have := sub_pos.mpr hab
  simp only [testPt]
  nlinarith

theorem testPt_le {a b : Fin m → ℝ} {l : Fin m} (hab : a l < b l) {k k' : ℕ} (h : k ≤ k') :
    testPt a b l k ≤ testPt a b l k' := by
  have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
  have := sub_pos.mpr hab
  simp only [testPt]
  nlinarith

theorem Intervals.testPt_mem {a b : Fin m → ℝ} (hI : Intervals a b) (l : Fin m) {k : ℕ}
    (hk : k ≤ 3) : testPt a b l k ∈ Set.Ioo (a l) (b l) := by
  have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have := sub_pos.mpr (hI.lt l)
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  constructor <;> simp only [testPt] <;> nlinarith

theorem Intervals.window_sub {a b : Fin m → ℝ} (hI : Intervals a b) (p : Fin m × Fin 3) :
    window a b p ⊆ Set.Ioo (a p.1) (b p.1) := fun z hz =>
  ⟨(hI.testPt_mem p.1 (by omega)).1.trans hz.1,
    hz.2.trans (hI.testPt_mem p.1 (by have := p.2.isLt; omega)).2⟩

theorem Intervals.quarterRoots_mem {a b : Fin m → ℝ} (hI : Intervals a b) (p : Fin m × Fin 3) :
    quarterRoots a b p.1 p.2 ∈ window a b p := by
  have := sub_pos.mpr (hI.lt p.1)
  constructor <;> simp only [quarterRoots, quarter, testPt] <;> push_cast <;> nlinarith

theorem Intervals.window_disjoint {a b : Fin m → ℝ} (hI : Intervals a b) {p p' : Fin m × Fin 3}
    {z : ℝ} (hz : z ∈ window a b p) (hz' : z ∈ window a b p') : p = p' := by
  have hl := hI.eq_of_mem (hI.window_sub p hz) (hI.window_sub p' hz')
  obtain ⟨l, j⟩ := p
  obtain ⟨l', j'⟩ := p'
  simp only at hl
  subst hl
  have hab := hI.lt l
  refine Prod.ext rfl (Fin.ext ?_)
  by_contra hne
  change (j : ℕ) ≠ j' at hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := testPt_le (a := a) (b := b) hab (k := j + 1) (k' := j') (by omega)
    have := hz.2; have := hz'.1
    simp only at *
    linarith
  · have := testPt_le (a := a) (b := b) hab (k := j' + 1) (k' := j) (by omega)
    have := hz.1; have := hz'.2
    simp only at *
    linarith

/-- Every test point lies weakly below or above a window. -/
theorem Intervals.testPt_le_or_le {a b : Fin m → ℝ} (hI : Intervals a b) (p : Fin m × Fin 3)
    (l : Fin m) {k : ℕ} (hk : k ≤ 3) :
    testPt a b l k ≤ testPt a b p.1 p.2 ∨ testPt a b p.1 (p.2 + 1) ≤ testPt a b l k := by
  have h1 := hI.testPt_mem l hk
  have h2 := hI.testPt_mem p.1 (k := p.2) (by omega)
  have h3 := hI.testPt_mem p.1 (k := p.2 + 1) (by have := p.2.isLt; omega)
  rcases lt_trichotomy l p.1 with hl | rfl | hl
  · exact Or.inl (h1.2.le.trans ((hI.ord l p.1 hl).trans h2.1.le))
  · rcases le_or_gt k p.2 with h | h
    · exact Or.inl (testPt_le (hI.lt _) h)
    · exact Or.inr (testPt_le (hI.lt _) h)
  · exact Or.inr (h3.2.le.trans ((hI.ord p.1 l hl).trans h1.1.le))

/-- All points of a window lie on the same side of each test point. -/
theorem Intervals.testPt_lt_iff {a b : Fin m → ℝ} (hI : Intervals a b) {p : Fin m × Fin 3}
    {z z' : ℝ} (hz : z ∈ window a b p) (hz' : z' ∈ window a b p) (l : Fin m) {k : ℕ}
    (hk : k ≤ 3) : testPt a b l k < z ↔ testPt a b l k < z' := by
  rcases hI.testPt_le_or_le p l hk with h | h
  · exact iff_of_true (h.trans_lt hz.1) (h.trans_lt hz'.1)
  · exact iff_of_false (not_lt.mpr (hz.2.le.trans h)) (not_lt.mpr (hz'.2.le.trans h))

theorem Intervals.testPt_not_mem_window {a b : Fin m → ℝ} (hI : Intervals a b)
    (p : Fin m × Fin 3) (l : Fin m) {k : ℕ} (hk : k ≤ 3) : testPt a b l k ∉ window a b p := by
  intro h
  rcases hI.testPt_le_or_le p l hk with h' | h'
  · exact absurd h.1 (not_lt.mpr h')
  · exact absurd h.2 (not_lt.mpr h')

/-! ### The polynomials `rootsPoly` -/

theorem eval_rootsPoly (ρ : Fin m → Fin 3 → ℝ) (O : Finset (Fin m × Fin 3)) (t : ℝ) :
    (rootsPoly ρ O).eval t = ∏ p ∈ O, (t - ρ p.1 p.2) := by
  simp [rootsPoly, eval_prod]

theorem rootsPoly_monic (ρ : Fin m → Fin 3 → ℝ) (O : Finset (Fin m × Fin 3)) :
    (rootsPoly ρ O).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_rootsPoly (ρ : Fin m → Fin 3 → ℝ) (O : Finset (Fin m × Fin 3)) :
    (rootsPoly ρ O).natDegree = O.card := by
  rw [rootsPoly, natDegree_prod_of_monic _ _ fun p _ => monic_X_sub_C _]
  simp

theorem rootsPoly_eq_rootPoly {ρ : Fin m → Fin 3 → ℝ} {O : Finset (Fin m × Fin 3)}
    (hinj : Set.InjOn (fun p : Fin m × Fin 3 => ρ p.1 p.2) O) :
    rootsPoly ρ O = rootPoly (O.image fun p => ρ p.1 p.2) := by
  rw [rootPoly, prod_image hinj]
  rfl

theorem cutSet_eq_image (a b : Fin m → ℝ) (S : Finset (Fin m)) :
    cutSet a b S = (own S).image fun p => quarterRoots a b p.1 p.2 := by
  ext z
  simp only [mem_cutSet, Finset.mem_image, mem_own, quarterRoots, Prod.exists]
  constructor
  · rintro ⟨l, ⟨hl, rfl⟩ | ⟨hl, rfl | rfl⟩⟩
    · exact ⟨l, 1, by simp [hl], by norm_num⟩
    · exact ⟨l, 0, by simp [hl], by norm_num⟩
    · exact ⟨l, 2, by simp [hl], by norm_num⟩
  · rintro ⟨l, j, hj, rfl⟩
    fin_cases j
    · exact ⟨l, Or.inr ⟨by simpa using hj, Or.inl (by norm_num)⟩⟩
    · exact ⟨l, Or.inl ⟨by simpa using hj, by norm_num⟩⟩
    · exact ⟨l, Or.inr ⟨by simpa using hj, Or.inr (by norm_num)⟩⟩

theorem Intervals.quarterRoots_injective {a b : Fin m → ℝ} (hI : Intervals a b) :
    Function.Injective fun p : Fin m × Fin 3 => quarterRoots a b p.1 p.2 := by
  rintro ⟨l, j⟩ ⟨l', j'⟩ h
  obtain ⟨hl, hj⟩ := hI.quarter_eq_quarter (by omega) (by have := j.isLt; omega) (by omega)
    (by have := j'.isLt; omega) h
  exact Prod.ext hl (Fin.ext (by omega))

theorem Intervals.rootPoly_cutSet {a b : Fin m → ℝ} (hI : Intervals a b) (S : Finset (Fin m)) :
    rootPoly (cutSet a b S) = rootsPoly (quarterRoots a b) (own S) := by
  rw [cutSet_eq_image, rootsPoly_eq_rootPoly hI.quarterRoots_injective.injOn]

theorem Intervals.card_own {a b : Fin m → ℝ} (hI : Intervals a b) (hc : 2 * c = 3 * m)
    {S : Finset (Fin m)} (hS : 2 * S.card = m) : (own S).card = c := by
  have h := hI.card_cutSet S
  rw [cutSet_eq_image, card_image_of_injective _ hI.quarterRoots_injective] at h
  rw [h]
  have := Finset.card_compl_add_card S
  simp only [Fintype.card_fin] at this
  omega

/-- Two families of roots in the same windows give polynomials of the same sign at the test
points. -/
theorem Intervals.eval_rootsPoly_mul_pos {a b : Fin m → ℝ} (hI : Intervals a b)
    {ρ ρ' : Fin m → Fin 3 → ℝ} {O : Finset (Fin m × Fin 3)}
    (hρ : ∀ p ∈ O, ρ p.1 p.2 ∈ window a b p) (hρ' : ∀ p ∈ O, ρ' p.1 p.2 ∈ window a b p)
    (l : Fin m) {k : ℕ} (hk : k ≤ 3) :
    0 < (rootsPoly ρ O).eval (testPt a b l k) * (rootsPoly ρ' O).eval (testPt a b l k) := by
  rw [eval_rootsPoly, eval_rootsPoly, ← prod_mul_distrib]
  refine prod_pos fun p hp => ?_
  have hiff := hI.testPt_lt_iff (hρ p hp) (hρ' p hp) l hk
  have hne : testPt a b l k ≠ ρ p.1 p.2 := fun h =>
    hI.testPt_not_mem_window p l hk (h ▸ hρ p hp)
  rcases lt_or_gt_of_ne hne with h | h
  · have h' := hiff.mp h
    nlinarith
  · have h' : ρ' p.1 p.2 < testPt a b l k := by
      by_contra h''
      push Not at h''
      have hne' : testPt a b l k ≠ ρ' p.1 p.2 := fun h => hI.testPt_not_mem_window p l hk
        (h ▸ hρ' p hp)
      exact absurd (hiff.mpr (lt_of_le_of_ne h'' hne')) (not_lt.mpr h.le)
    nlinarith

theorem Intervals.eval_ref_ne_zero {a b : Fin m → ℝ} (hI : Intervals a b) (S : Finset (Fin m))
    (l : Fin m) {k : ℕ} (hk : k ≤ 3) :
    (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b l k) ≠ 0 := by
  rw [eval_rootsPoly, prod_ne_zero_iff]
  intro p _ h
  exact hI.testPt_not_mem_window p l hk (sub_eq_zero.mp h ▸ hI.quarterRoots_mem p)

/-- The reference polynomial changes sign across each of its windows. -/
theorem Intervals.ref_flip {a b : Fin m → ℝ} (hI : Intervals a b) {S : Finset (Fin m)}
    {p : Fin m × Fin 3} (hp : p ∈ own S) :
    (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b p.1 p.2) *
      (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b p.1 (p.2 + 1)) < 0 := by
  rw [← hI.rootPoly_cutSet]
  have hq := hI.quarterRoots_mem p
  refine rootPoly_flip (q := quarterRoots a b p.1 p.2) ?_ hq.1 hq.2 fun r hr hne => ?_
  · rw [cutSet_eq_image]; exact Finset.mem_image_of_mem _ hp
  · rw [cutSet_eq_image, Finset.mem_image] at hr
    obtain ⟨p', -, rfl⟩ := hr
    by_contra hno
    push Not at hno
    have hp' := hI.quarterRoots_mem p'
    have h1 : testPt a b p.1 p.2 ≠ quarterRoots a b p'.1 p'.2 := fun h =>
      hI.testPt_not_mem_window p' p.1 (by omega) (h ▸ hp')
    have h2 : testPt a b p.1 (p.2 + 1) ≠ quarterRoots a b p'.1 p'.2 := fun h =>
      hI.testPt_not_mem_window p' p.1 (by have := p.2.isLt; omega) (h ▸ hp')
    have hmem : quarterRoots a b p'.1 p'.2 ∈ window a b p :=
      ⟨lt_of_le_of_ne hno.1 h1, lt_of_le_of_ne hno.2 h2.symm⟩
    exact hne (by rw [hI.window_disjoint hmem hp'])

/-! ### Polynomials near the reference -/

/-- `P` has the sign of `σ rootPoly (cutSet S)` at every test point. -/
def InChart (a b : Fin m → ℝ) (S : Finset (Fin m)) (σ : ℝ) (P : ℝ[X]) : Prop :=
  ∀ (l : Fin m) (k : Fin 4),
    0 < σ * (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b l k) * P.eval (testPt a b l k)

theorem InChart.eval_ne_zero {a b : Fin m → ℝ} {S : Finset (Fin m)} {σ : ℝ} {P : ℝ[X]}
    (h : InChart a b S σ P) (l : Fin m) (k : Fin 4) : P.eval (testPt a b l k) ≠ 0 := fun h0 => by
  have := h l k
  rw [h0, mul_zero] at this
  exact lt_irrefl 0 this

/-- **Roots near the reference.** A polynomial of degree at most `|own S|` with the signs of
`σ rootPoly (cutSet S)` at the test points has exactly one root in each window of `own S` and no
other root, all simple. -/
theorem Intervals.exists_roots_of_inChart {a b : Fin m → ℝ} (hI : Intervals a b) (hm : 0 < m)
    {S : Finset (Fin m)} {σ : ℝ} {P : ℝ[X]} (h : InChart a b S σ P)
    (hd : P.natDegree ≤ (own S).card) :
    P ≠ 0 ∧ ∃ ρ : Fin m → Fin 3 → ℝ, (∀ p ∈ own S, ρ p.1 p.2 ∈ window a b p ∧
      P.eval (ρ p.1 p.2) = 0) ∧ (∀ z, P.eval z = 0 → ∃ p ∈ own S, z = ρ p.1 p.2) ∧
      P = C P.leadingCoeff * rootsPoly ρ (own S) := by
  have hP : P ≠ 0 := fun h0 => h.eval_ne_zero ⟨0, hm⟩ 0 (by rw [h0, eval_zero])
  refine ⟨hP, ?_⟩
  have hex : ∀ p ∈ own S, ∃ z ∈ window a b p, P.eval z = 0 := by
    intro p hp
    have k1 : (p.2 : ℕ) < 4 := by omega
    have k2 : (p.2 : ℕ) + 1 < 4 := by have := p.2.isLt; omega
    have h1 := h p.1 ⟨p.2, k1⟩
    have h2 := h p.1 ⟨p.2 + 1, k2⟩
    have hf := hI.ref_flip hp
    simp only at h1 h2
    have hneg : P.eval (testPt a b p.1 p.2) * P.eval (testPt a b p.1 (p.2 + 1)) < 0 := by
      set A := (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b p.1 p.2)
      set B := (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b p.1 (p.2 + 1))
      set u := P.eval (testPt a b p.1 p.2)
      set v := P.eval (testPt a b p.1 (p.2 + 1))
      by_contra hpos
      push Not at hpos
      have h3 := mul_pos h1 h2
      have h4 : σ * A * u * (σ * B * v) = σ ^ 2 * ((A * B) * (u * v)) := by ring
      have h5 : σ ^ 2 * ((A * B) * (u * v)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) (by nlinarith)
      linarith
    by_contra hno
    push Not at hno
    refine absurd (eval_mul_pos_of_forall_ne (testPt_le (hI.lt p.1) (by omega)) fun z hz => ?_)
      (not_lt.mpr hneg.le)
    intro hz0
    have e1 := h.eval_ne_zero p.1 ⟨p.2, k1⟩
    have e2 := h.eval_ne_zero p.1 ⟨p.2 + 1, k2⟩
    simp only at e1 e2
    rcases hz.1.lt_or_eq with hz1 | hz1
    · rcases hz.2.lt_or_eq with hz2 | hz2
      · exact hno z ⟨hz1, hz2⟩ hz0
      · exact e2 (hz2 ▸ hz0)
    · exact e1 (hz1 ▸ hz0)
  classical
  let ρ : Fin m → Fin 3 → ℝ := fun l j =>
    if hp : (l, j) ∈ own S then (hex (l, j) hp).choose else 0
  have hρ : ∀ p ∈ own S, ρ p.1 p.2 ∈ window a b p ∧ P.eval (ρ p.1 p.2) = 0 := by
    intro p hp
    simp only [ρ, Prod.mk.eta, hp, dite_true]
    exact (hex p hp).choose_spec
  have hinj : Set.InjOn (fun p : Fin m × Fin 3 => ρ p.1 p.2) (own S) := by
    intro p hp p' hp' hpp'
    simp only at hpp'
    exact hI.window_disjoint (hρ p hp).1 (hpp' ▸ (hρ p' hp').1)
  set R := (own S).image fun p => ρ p.1 p.2
  have hRsub : R ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (hρ p hp).2)
  have hRcard : R.card = (own S).card := card_image_of_injOn hinj
  have h1 := Multiset.toFinset_card_le P.roots
  have h2 := card_roots' P
  have hReq : R = P.roots.toFinset := Finset.eq_of_subset_of_card_le hRsub (by omega)
  refine ⟨ρ, hρ, fun z hz => ?_, ?_⟩
  · have : z ∈ R := hReq ▸ Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hz)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp this
    exact ⟨p, hp, rfl⟩
  · have hc1 : P.roots.toFinset.card = P.roots.card := by
      have := card_le_card hRsub; omega
    have hc2 : P.roots.card = P.natDegree := by
      have := card_le_card hRsub; omega
    rw [eq_C_mul_rootPoly hc2 hc1, ← hReq, ← rootsPoly_eq_rootPoly hinj]
    congr 1
    rw [leadingCoeff_mul, leadingCoeff_C, (rootsPoly_monic _ _).leadingCoeff, mul_one]

/-! ### Regions near the reference -/

/-- The sign pattern of the reference pair `σ₀ rootPoly (cutSet S)`, `σ₁ rootPoly (cutSet Sᶜ)`
at the test point `k` of `I_l`. -/
def refPat (a b : Fin m → ℝ) (S : Finset (Fin m)) (σ₀ σ₁ : ℝ) (l : Fin m) (k : Fin 4) :
    Fin 2 → ZMod 2 :=
  signPattern (C σ₀ * rootsPoly (quarterRoots a b) (own S))
    (C σ₁ * rootsPoly (quarterRoots a b) (own Sᶜ)) (testPt a b l k)

theorem eval_C_mul_rootsPoly_eq_zero {ρ : Fin m → Fin 3 → ℝ} {O : Finset (Fin m × Fin 3)}
    {s z : ℝ} (hs : s ≠ 0) (h : (C s * rootsPoly ρ O).eval z = 0) : ∃ p ∈ O, z = ρ p.1 p.2 := by
  rw [eval_mul, eval_C, eval_rootsPoly] at h
  obtain ⟨p, hp, h0⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hs)
  exact ⟨p, hp, sub_eq_zero.mp h0⟩

/-- Root families: one root in each window, `P = λ rootsPoly ρ (own S)` and
`Q = μ rootsPoly ρ (own Sᶜ)`. -/
structure RootFamily (a b : Fin m → ℝ) (S : Finset (Fin m)) (P Q : ℝ[X])
    (ρ : Fin m → Fin 3 → ℝ) : Prop where
  mem : ∀ p, ρ p.1 p.2 ∈ window a b p
  lc_P : P.leadingCoeff ≠ 0
  lc_Q : Q.leadingCoeff ≠ 0
  eq_P : P = C P.leadingCoeff * rootsPoly ρ (own S)
  eq_Q : Q = C Q.leadingCoeff * rootsPoly ρ (own Sᶜ)

theorem RootFamily.lt {a b : Fin m → ℝ} (hI : Intervals a b) {S : Finset (Fin m)} {P Q : ℝ[X]}
    {ρ : Fin m → Fin 3 → ℝ} (h : RootFamily a b S P Q ρ) (l : Fin m) :
    a l < ρ l 0 ∧ ρ l 0 < ρ l 1 ∧ ρ l 1 < ρ l 2 ∧ ρ l 2 < b l ∧
      (∀ k : Fin 4, gapLo a l (ρ l) k < testPt a b l k ∧ testPt a b l k < gapHi b l (ρ l) k) := by
  have hab := sub_pos.mpr (hI.lt l)
  have h0 := h.mem (l, 0)
  have h1 := h.mem (l, 1)
  have h2 := h.mem (l, 2)
  simp only [window, testPt, Set.mem_Ioo] at h0 h1 h2
  norm_num at h0 h1 h2
  refine ⟨by nlinarith, by linarith, by linarith, by nlinarith, fun k => ?_⟩
  fin_cases k <;> simp [gapLo, gapHi, testPt] <;> constructor <;> nlinarith

theorem RootFamily.threeRoots {a b : Fin m → ℝ} (hI : Intervals a b) {S : Finset (Fin m)}
    {P Q : ℝ[X]} {ρ : Fin m → Fin 3 → ℝ} (h : RootFamily a b S P Q ρ) (l : Fin m) :
    ThreeRoots a b P Q l (ρ l) := by
  obtain ⟨h0, h1, h2, h3, -⟩ := h.lt hI l
  refine ⟨h0, h1, h2, h3, fun z hz hz0 => ?_⟩
  have key : ∀ O : Finset (Fin m × Fin 3), (∃ p ∈ O, z = ρ p.1 p.2) →
      z = ρ l 0 ∨ z = ρ l 1 ∨ z = ρ l 2 := by
    rintro O ⟨p, -, rfl⟩
    have hl := hI.eq_of_mem (hI.window_sub p (h.mem p)) hz
    obtain ⟨l', j⟩ := p
    simp only at hl
    subst hl
    fin_cases j <;> simp
  rcases hz0 with hz0 | hz0
  · rw [h.eq_P] at hz0
    exact key _ (eval_C_mul_rootsPoly_eq_zero h.lc_P hz0)
  · rw [h.eq_Q] at hz0
    exact key _ (eval_C_mul_rootsPoly_eq_zero h.lc_Q hz0)

/-- Near the reference, the sign patterns at the test points are those of the reference. -/
theorem RootFamily.signPattern_testPt {a b : Fin m → ℝ} (hI : Intervals a b)
    {S : Finset (Fin m)} {P Q : ℝ[X]} {ρ : Fin m → Fin 3 → ℝ} (h : RootFamily a b S P Q ρ)
    {σ₀ σ₁ : ℝ} (h₀ : 0 < P.leadingCoeff * σ₀) (h₁ : 0 < Q.leadingCoeff * σ₁) (l : Fin m)
    (k : Fin 4) : signPattern P Q (testPt a b l k) = refPat a b S σ₀ σ₁ l k := by
  have hk : (k : ℕ) ≤ 3 := by omega
  have key : ∀ (R : ℝ[X]) (O : Finset (Fin m × Fin 3)) (σ : ℝ), 0 < R.leadingCoeff * σ →
      R = C R.leadingCoeff * rootsPoly ρ O →
      (0 < R.eval (testPt a b l k) ↔
        0 < (C σ * rootsPoly (quarterRoots a b) O).eval (testPt a b l k)) := by
    intro R O σ hσ hR
    have hpos := hI.eval_rootsPoly_mul_pos (O := O) (fun p _ => h.mem p)
      (fun p _ => hI.quarterRoots_mem p) l hk
    refine pos_iff_of_mul_pos ?_
    rw [hR, eval_mul, eval_mul, eval_C, eval_C]
    have : R.leadingCoeff * (rootsPoly ρ O).eval (testPt a b l k) *
        (σ * (rootsPoly (quarterRoots a b) O).eval (testPt a b l k)) =
        (R.leadingCoeff * σ) * ((rootsPoly ρ O).eval (testPt a b l k) *
          (rootsPoly (quarterRoots a b) O).eval (testPt a b l k)) := by ring
    rw [this]
    exact mul_pos hσ hpos
  simp only [refPat, signPattern, key P (own S) σ₀ h₀ h.eq_P, key Q (own Sᶜ) σ₁ h₁ h.eq_Q]

/-- The reference pair is a root family at the quarter points. -/
theorem Intervals.rootFamily_ref {a b : Fin m → ℝ} (hI : Intervals a b) (S : Finset (Fin m))
    {σ₀ σ₁ : ℝ} (h₀ : σ₀ ≠ 0) (h₁ : σ₁ ≠ 0) :
    RootFamily a b S (C σ₀ * rootsPoly (quarterRoots a b) (own S))
      (C σ₁ * rootsPoly (quarterRoots a b) (own Sᶜ)) (quarterRoots a b) := by
  have hl : ∀ (σ : ℝ) (O : Finset (Fin m × Fin 3)),
      (C σ * rootsPoly (quarterRoots a b) O).leadingCoeff = σ := fun σ O => by
    rw [leadingCoeff_mul, leadingCoeff_C, (rootsPoly_monic _ _).leadingCoeff, mul_one]
  refine ⟨hI.quarterRoots_mem, ?_, ?_, ?_, ?_⟩
  · rw [hl]; exact h₀
  · rw [hl]; exact h₁
  · rw [hl]
  · rw [hl]

theorem refPat_bijective {a b : Fin m → ℝ} (hI : Intervals a b) (S : Finset (Fin m))
    {σ₀ σ₁ : ℝ} (h₀ : σ₀ ≠ 0) (h₁ : σ₁ ≠ 0) (l : Fin m) :
    Function.Bijective (refPat a b S σ₀ σ₁ l) := by
  have hT := (hI.rootFamily_ref S h₀ h₁).threeRoots hI l
  have hsurj : Function.Surjective (refPat a b S σ₀ σ₁ l) := by
    intro β
    have hmeas := measureReal_refRegion_cutSet hI S h₀ h₁ l β
    rw [hI.rootPoly_cutSet, hI.rootPoly_cutSet] at hmeas
    obtain ⟨k, hk⟩ := hT.exists_pat_eq (by rw [hmeas]; linarith [sub_pos.mpr (hI.lt l)])
    refine ⟨k, ?_⟩
    rw [← hk, refPat]
    congr 1
    have := gapMid_quarter a b l k
    rw [testPt, ← this]
    rfl
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, by simp [ZMod.card]⟩

/-- **Regions near the reference.** For a root family with the signs of the reference, the
region of `I_l` with pattern `refPat l k` is, up to measure zero, the `k`-th gap. -/
theorem RootFamily.measureReal_refRegion {a b : Fin m → ℝ} (hI : Intervals a b)
    {S : Finset (Fin m)} {P Q : ℝ[X]} {ρ : Fin m → Fin 3 → ℝ} (h : RootFamily a b S P Q ρ)
    {σ₀ σ₁ : ℝ} (h₀ : 0 < P.leadingCoeff * σ₀) (h₁ : 0 < Q.leadingCoeff * σ₁) (l : Fin m)
    (k : Fin 4) :
    volume.real (refRegion a b P Q l (refPat a b S σ₀ σ₁ l k)) =
      gapHi b l (ρ l) k - gapLo a l (ρ l) k := by
  have hσ₀ : σ₀ ≠ 0 := fun h0 => by rw [h0, mul_zero] at h₀; exact lt_irrefl 0 h₀
  have hσ₁ : σ₁ ≠ 0 := fun h0 => by rw [h0, mul_zero] at h₁; exact lt_irrefl 0 h₁
  have hT := h.threeRoots hI l
  have hP : P ≠ 0 := fun h0 => h.lc_P (by rw [h0, leadingCoeff_zero])
  have hQ : Q ≠ 0 := fun h0 => h.lc_Q (by rw [h0, leadingCoeff_zero])
  have hbij := refPat_bijective hI S hσ₀ hσ₁ l
  have hlow : ∀ k : Fin 4, gapHi b l (ρ l) k - gapLo a l (ρ l) k ≤
      volume.real (refRegion a b P Q l (refPat a b S σ₀ σ₁ l k)) := by
    intro k
    have ht := (h.lt hI l).2.2.2.2 k
    have hpat : signPattern P Q (gapMid a b l (ρ l) k) = refPat a b S σ₀ σ₁ l k := by
      rw [← h.signPattern_testPt hI h₀ h₁ l k]
      exact (hT.signPattern_eq ht).symm
    rw [← Real.volume_real_Ioo_of_le (hT.lo_lt_hi k).le, ← hpat]
    exact measureReal_mono (hT.gap_sub_refRegion k)
      ((measure_mono (μ := volume) (s := refRegion a b P Q l _)
        (t := Set.Ioo (a l) (b l)) fun t ht => ht.1).trans_lt measure_Ioo_lt_top).ne
  have hsum := sum_measureReal_refRegion a b hP hQ l (hI.lt l)
  rw [← (Equiv.ofBijective _ hbij).sum_comp] at hsum
  simp only [Equiv.ofBijective_apply] at hsum
  have hlen : ∑ k : Fin 4, (gapHi b l (ρ l) k - gapLo a l (ρ l) k) = b l - a l := by
    simp [Fin.sum_univ_four, gapHi, gapLo]
    ring
  have hz : ∀ k ∈ (Finset.univ : Finset (Fin 4)),
      volume.real (refRegion a b P Q l (refPat a b S σ₀ σ₁ l k)) -
        (gapHi b l (ρ l) k - gapLo a l (ρ l) k) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.mpr (hlow k)).mp ?_
    rw [Finset.sum_sub_distrib, hsum, hlen, sub_self]
  linarith [hz k (Finset.mem_univ k)]

/-! ### Charts of polynomials -/

theorem InChart.lc_mul_pos {a b : Fin m → ℝ} (hI : Intervals a b) (hm : 0 < m)
    {S : Finset (Fin m)} {σ : ℝ} {P : ℝ[X]} (h : InChart a b S σ P) {ρ : Fin m → Fin 3 → ℝ}
    (hρ : ∀ p, ρ p.1 p.2 ∈ window a b p) (hP : P = C P.leadingCoeff * rootsPoly ρ (own S)) :
    0 < P.leadingCoeff * σ := by
  have h0 := h ⟨0, hm⟩ 0
  have hpos := hI.eval_rootsPoly_mul_pos (O := own S) (fun p _ => hρ p)
    (fun p _ => hI.quarterRoots_mem p) ⟨0, hm⟩ (k := 0) (by norm_num)
  rw [hP, eval_mul, eval_C] at h0
  simp only [Fin.val_zero] at h0 hpos
  have : σ * (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b ⟨0, hm⟩ 0) *
      (P.leadingCoeff * (rootsPoly ρ (own S)).eval (testPt a b ⟨0, hm⟩ 0)) =
      (P.leadingCoeff * σ) * ((rootsPoly ρ (own S)).eval (testPt a b ⟨0, hm⟩ 0) *
        (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b ⟨0, hm⟩ 0)) := by ring
  rw [this] at h0
  rcases lt_or_ge 0 (P.leadingCoeff * σ) with h' | h'
  · exact h'
  · exact absurd h0 (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h' hpos.le))

/-- **Polynomials near the reference** form root families, for polynomials of degrees at most
`|own S|` and `|own Sᶜ|`. -/
theorem Intervals.rootFamily_of_inChart_card {a b : Fin m → ℝ} (hI : Intervals a b) (hm : 0 < m)
    {S : Finset (Fin m)} {σ₀ σ₁ : ℝ} {P Q : ℝ[X]}
    (hP : InChart a b S σ₀ P) (hQ : InChart a b Sᶜ σ₁ Q) (hdP : P.natDegree ≤ (own S).card)
    (hdQ : Q.natDegree ≤ (own Sᶜ).card) :
    ∃ ρ, RootFamily a b S P Q ρ ∧ 0 < P.leadingCoeff * σ₀ ∧ 0 < Q.leadingCoeff * σ₁ := by
  classical
  obtain ⟨hP0, ρP, hρP, -, hPeq⟩ := hI.exists_roots_of_inChart hm hP hdP
  obtain ⟨hQ0, ρQ, hρQ, -, hQeq⟩ := hI.exists_roots_of_inChart hm hQ hdQ
  let ρ : Fin m → Fin 3 → ℝ := fun l j => if (l, j) ∈ own S then ρP l j else ρQ l j
  have hmem : ∀ p, ρ p.1 p.2 ∈ window a b p := by
    intro p
    by_cases hp : p ∈ own S
    · simp only [ρ, Prod.mk.eta, hp, ite_true]; exact (hρP p hp).1
    · have hp' : p ∈ own Sᶜ := by rw [own_compl]; exact Finset.mem_compl.mpr hp
      simp only [ρ, Prod.mk.eta, hp, ite_false]; exact (hρQ p hp').1
  have eP : rootsPoly ρP (own S) = rootsPoly ρ (own S) :=
    prod_congr rfl fun p hp => by simp only [ρ, Prod.mk.eta, hp, ite_true]
  have eQ : rootsPoly ρQ (own Sᶜ) = rootsPoly ρ (own Sᶜ) :=
    prod_congr rfl fun p hp => by
      have : p ∉ own S := by rw [own_compl] at hp; exact Finset.mem_compl.mp hp
      simp only [ρ, Prod.mk.eta, this, ite_false]
  rw [eP] at hPeq
  rw [eQ] at hQeq
  refine ⟨ρ, ⟨hmem, leadingCoeff_ne_zero.mpr hP0, leadingCoeff_ne_zero.mpr hQ0, hPeq, hQeq⟩,
    hP.lc_mul_pos hI hm hmem hPeq, hQ.lc_mul_pos hI hm hmem hQeq⟩

/-- **Polynomials near the reference** form root families. -/
theorem Intervals.rootFamily_of_inChart {a b : Fin m → ℝ} (hI : Intervals a b) (hm : 0 < m)
    (hc : 2 * c = 3 * m) {S : Finset (Fin m)} (hS : 2 * S.card = m) {σ₀ σ₁ : ℝ} {P Q : ℝ[X]}
    (hP : InChart a b S σ₀ P) (hQ : InChart a b Sᶜ σ₁ Q) (hdP : P.natDegree ≤ c)
    (hdQ : Q.natDegree ≤ c) :
    ∃ ρ, RootFamily a b S P Q ρ ∧ 0 < P.leadingCoeff * σ₀ ∧ 0 < Q.leadingCoeff * σ₁ :=
  hI.rootFamily_of_inChart_card hm hP hQ (by rw [hI.card_own hc hS]; exact hdP)
    (by rw [hI.card_own hc (two_mul_card_compl hS)]; exact hdQ)

theorem RootFamily.inChart_P {a b : Fin m → ℝ} (hI : Intervals a b) {S : Finset (Fin m)}
    {P Q : ℝ[X]} {ρ : Fin m → Fin 3 → ℝ} (h : RootFamily a b S P Q ρ) {σ : ℝ}
    (hσ : 0 < P.leadingCoeff * σ) : InChart a b S σ P := by
  intro l k
  have hpos := hI.eval_rootsPoly_mul_pos (O := own S) (fun p _ => h.mem p)
    (fun p _ => hI.quarterRoots_mem p) l (k := k) (by omega)
  rw [h.eq_P, eval_mul, eval_C]
  have : σ * (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b l k) *
      (P.leadingCoeff * (rootsPoly ρ (own S)).eval (testPt a b l k)) =
      (P.leadingCoeff * σ) * ((rootsPoly ρ (own S)).eval (testPt a b l k) *
        (rootsPoly (quarterRoots a b) (own S)).eval (testPt a b l k)) := by ring
  rw [this]
  exact mul_pos hσ hpos

theorem RootFamily.inChart_Q {a b : Fin m → ℝ} (hI : Intervals a b) {S : Finset (Fin m)}
    {P Q : ℝ[X]} {ρ : Fin m → Fin 3 → ℝ} (h : RootFamily a b S P Q ρ) {σ : ℝ}
    (hσ : 0 < Q.leadingCoeff * σ) : InChart a b Sᶜ σ Q := by
  have h' : RootFamily a b Sᶜ Q P ρ :=
    ⟨h.mem, h.lc_Q, h.lc_P, h.eq_Q, by rw [compl_compl]; exact h.eq_P⟩
  exact h'.inChart_P hI hσ

end TopComb.MassPartition
