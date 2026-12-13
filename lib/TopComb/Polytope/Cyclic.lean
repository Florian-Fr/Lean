module

public import TopComb.Polytope.BoundaryCx
public import TopComb.Convex.MomentCurve
public import TopComb.Kneser.Stable
public import TopComb.Kneser.Complex
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Cyclic polytopes

The cyclic polytope `C_D(N + 1)` is the convex hull of the points `γ(t₀), …, γ(t_N)` of the
moment curve `γ(s) = (s, s², …, s^D)`, for strictly increasing parameters `t`
(`cyclicPts D t`). Polynomials of degree at most `D` are affine functionals along the moment
curve (`eval_eq_coeff_zero_add`, `eval_functionalPoly`); this gives the facts used in Section 5 of
arXiv:1607.01003.

* `isSimplicialConfig_cyclicPts`, `interior_hull_cyclicPts_nonempty`: cyclic polytopes are
  simplicial and full-dimensional (a hyperplane meets the moment curve in at most `D` points);
* `isStable_two_iff`: a set is `2`-stable iff it contains no cyclically consecutive pair
  `i, i + 1`;
* `exists_stable_poly`: every proper subset `σ` of the vertices contains a stable subset `ρ` such
  that a polynomial of degree at most `2 |ρ|`, nonnegative on the parameters, vanishes exactly at
  the parameters of `σ` (a product of factors `(X - tₐ)²` and `±(X - tₐ)(X - t_{a+1})`);
* `isExactFace_cyclicPts_of_stable_card_le`: in `C_{2d}(N + 1)`, a proper vertex set without a
  stable `(d + 1)`-subset determines a face; in particular cyclic `2d`-polytopes are neighborly
  (`isNeighborly_cyclicPts`), and so is every cyclic interval of `2d` vertices
  (`isExactFace_cyclicPts_interval`);
* `not_mem_boundaryCx_cyclicPts_of_stable`: a stable `(d + 1)`-set is not a face of `C_{2d}(N + 1)`
  (Lagrange interpolation: the leading coefficient of the interpolant of a polynomial of degree at
  most `2d` at the `2d + 2` parameters of the stable set and its successors vanishes, and the
  successors carry weights of one sign);
* `minNonfaces_boundaryCx_cyclicPts`: for `N + 1 ≥ 2d + 2` the missing faces of `C_{2d}(N + 1)` are
  the stable `(d + 1)`-sets; `mem_boundaryCx_cyclicPts_iff`: a `(d + 1)`-set is a face iff it
  contains a cyclically consecutive pair;
* `gale_evenness`: Gale's evenness criterion for the facets of `C_D(N + 1)` (the sign of
  `∏_{k ∈ σ} (X - t_k)` at the remaining parameters, and Lagrange interpolation for the converse).
-/

@[expose] public section

noncomputable section

open Finset Polynomial Fin.NatCast

namespace TopComb.Polytope

variable {N D : ℕ}

/-- The point `(s, s², …, s^D)` of the moment curve, `MomentCurve.point D s` as a vector of
`EuclideanSpace ℝ (Fin D)`. -/
def momentPt (D : ℕ) (s : ℝ) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (MomentCurve.point D s)

/-- The vertices of the cyclic polytope `C_D(N + 1)` with parameters `t`. -/
def cyclicPts (D : ℕ) (t : Fin (N + 1) → ℝ) : Fin (N + 1) → EuclideanSpace ℝ (Fin D) :=
  fun v => momentPt D (t v)

@[simp] theorem momentPt_apply (s : ℝ) (i : Fin D) : momentPt D s i = s ^ (i.val + 1) := rfl

/-! ### Polynomials along the moment curve -/

/-- The linear part of a polynomial of degree at most `D` along the moment curve. -/
def polyFunctional (D : ℕ) (q : ℝ[X]) : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ :=
  ∑ i : Fin D, q.coeff (i.val + 1) • EuclideanSpace.proj i

theorem polyFunctional_apply (q : ℝ[X]) (y : EuclideanSpace ℝ (Fin D)) :
    polyFunctional D q y = ∑ i : Fin D, q.coeff (i.val + 1) * y i := by
  simp [polyFunctional]

/-- A polynomial of degree at most `D` is an affine functional along the moment curve. -/
theorem eval_eq_coeff_zero_add {q : ℝ[X]} (hq : q.natDegree ≤ D) (s : ℝ) :
    q.eval s = q.coeff 0 + polyFunctional D q (momentPt D s) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.sum_range_succ', polyFunctional_apply,
    ← Fin.sum_univ_eq_sum_range (fun i => q.coeff (i + 1) * s ^ (i + 1)) D]
  simp [add_comm]

theorem map_eq_sum_single (ℓ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin D)) :
    ℓ y = ∑ i, y i * ℓ (EuclideanSpace.single i 1) := by
  have hy : y = ∑ i, y i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hy]
  simp [map_sum, map_smul]

/-- The polynomial `s ↦ ℓ(γ(s)) - c` of a functional along the moment curve. -/
def functionalPoly (D : ℕ) (ℓ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) (c : ℝ) : ℝ[X] :=
  ∑ i : Fin D, C (ℓ (EuclideanSpace.single i 1)) * Polynomial.X ^ (i.val + 1) - C c

theorem eval_functionalPoly (ℓ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) (c s : ℝ) :
    (functionalPoly D ℓ c).eval s = ℓ (momentPt D s) - c := by
  rw [functionalPoly, eval_sub, eval_finsetSum, eval_C, map_eq_sum_single ℓ (momentPt D s)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, momentPt_apply]
  ring

theorem natDegree_functionalPoly_le (ℓ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) (c : ℝ) :
    (functionalPoly D ℓ c).natDegree ≤ D := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans i.isLt

theorem coeff_functionalPoly_succ (ℓ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) (c : ℝ) (i : Fin D) :
    (functionalPoly D ℓ c).coeff (i.val + 1) = ℓ (EuclideanSpace.single i 1) := by
  simp only [functionalPoly, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_C,
    Nat.add_one_ne_zero, ite_false, sub_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
    simp [this]
  · simp

theorem functionalPoly_ne_zero {ℓ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (c : ℝ) :
    functionalPoly D ℓ c ≠ 0 := by
  intro h0
  apply hℓ
  ext y
  rw [map_eq_sum_single, zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := coeff_functionalPoly_succ ℓ c i
  rw [h0, coeff_zero] at this
  rw [← this, mul_zero]

/-! ### Simplicial and full-dimensional -/

/-- A vanishing affine combination of at most `D + 1` points of the moment curve is trivial. -/
theorem eq_zero_of_moment_dependence {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℝ}
    (hs : Function.Injective s) {σ : Finset ι} (hσ : σ.card ≤ D + 1) (w : ι → ℝ)
    (hw : ∀ i ∉ σ, w i = 0) (hsum : ∑ i, w i = 0) (hdep : ∑ i, w i • momentPt D (s i) = 0) :
    w = 0 := by
  funext u
  by_cases hu : u ∈ σ
  · let q : ℝ[X] := Lagrange.nodal (σ.erase u) s
    have hqdeg : q.natDegree ≤ D := by
      rw [Lagrange.natDegree_nodal, card_erase_of_mem hu]
      omega
    have hzero : ∑ v, w v * q.eval (s v) = 0 := by
      simp_rw [eval_eq_coeff_zero_add hqdeg]
      simp only [mul_add, sum_add_distrib, ← sum_mul, hsum, zero_mul, zero_add]
      have := congrArg (polyFunctional D q) hdep
      simpa [map_sum, map_smul, smul_eq_mul, mul_comm] using this
    rw [Finset.sum_eq_single u] at hzero
    · have hne : q.eval (s u) ≠ 0 := by
        rw [Lagrange.eval_nodal]
        exact prod_ne_zero_iff.mpr fun x hx =>
          sub_ne_zero.mpr fun h => (ne_of_mem_erase hx) (hs h).symm
      exact (mul_eq_zero.mp hzero).resolve_right hne
    · intro v _ hvu
      by_cases hv : v ∈ σ
      · have : q.eval (s v) = 0 := Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨hvu, hv⟩)
        rw [this, mul_zero]
      · rw [hw v hv, zero_mul]
    · simp
  · exact hw u hu

theorem affIndepOn_cyclicPts {t : Fin (N + 1) → ℝ} (ht : Function.Injective t)
    {σ : Finset (Fin (N + 1))} (hσ : σ.card ≤ D + 1) : AffIndepOn (cyclicPts D t) σ :=
  fun w hw hsum hdep => eq_zero_of_moment_dependence ht hσ w hw hsum hdep

/-- A face of the boundary complex of a cyclic polytope has at most `D` vertices. -/
theorem card_le_of_mem_boundaryCx_cyclicPts {t : Fin (N + 1) → ℝ} (ht : Function.Injective t)
    {σ : Finset (Fin (N + 1))} (hσ : σ ∈ (boundaryCx (cyclicPts D t)).faces) : σ.card ≤ D := by
  classical
  obtain ⟨ℓ, hℓ, c, -, heq⟩ := exists_level hσ
  have hQ := functionalPoly_ne_zero hℓ c
  have hsub : (σ.image t).val ⊆ (functionalPoly D ℓ c).roots := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    rw [mem_roots hQ, IsRoot, eval_functionalPoly]
    simp [heq v hv, cyclicPts] at *
  have := card_le_degree_of_subset_roots hsub
  rw [card_image_of_injective _ ht] at this
  exact this.trans (natDegree_functionalPoly_le ℓ c)

/-- **Cyclic polytopes are simplicial.** -/
theorem isSimplicialConfig_cyclicPts {t : Fin (N + 1) → ℝ} (ht : Function.Injective t) :
    IsSimplicialConfig (cyclicPts D t) := fun _ hσ =>
  affIndepOn_cyclicPts ht ((card_le_of_mem_boundaryCx_cyclicPts ht hσ).trans (Nat.le_succ D))

/-- A cyclic polytope `C_D(N + 1)` with `D ≤ N` is full-dimensional. -/
theorem interior_hull_cyclicPts_nonempty {t : Fin (N + 1) → ℝ} (ht : Function.Injective t)
    (hD : D ≤ N) : (interior (hull (cyclicPts D t))).Nonempty := by
  classical
  rw [hull, interior_convexHull_nonempty_iff_affineSpan_eq_top]
  let e : Fin (D + 1) → Fin (N + 1) := Fin.castLE (by omega)
  have he : Function.Injective e := Fin.castLE_injective _
  let f : Fin (D + 1) → EuclideanSpace ℝ (Fin D) := fun i => cyclicPts D t (e i)
  have hf : AffineIndependent ℝ f := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hv i
    have hv' : ∑ j, w j • momentPt D ((t ∘ e) j) = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw 0,
        Finset.weightedVSubOfPoint_apply] at hv
      simpa [f, cyclicPts] using hv
    have := eq_zero_of_moment_dependence (ht.comp he) (σ := univ) (by simp) w
      (fun j hj => absurd (mem_univ j) hj) hw hv'
    exact congrFun this i
  have htop : affineSpan ℝ (Set.range f) = ⊤ :=
    hf.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  rw [eq_top_iff, ← htop]
  apply affineSpan_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, rfl⟩

/-- A polynomial of degree at most `D`, nonnegative at the parameters and vanishing exactly at the
parameters of a proper nonempty vertex set, exhibits it as a face of the cyclic polytope. -/
theorem isExactFace_cyclicPts_of_poly {t : Fin (N + 1) → ℝ} {σ : Finset (Fin (N + 1))}
    {q : ℝ[X]} (hq : q.natDegree ≤ D) (hpos : ∀ v, 0 ≤ q.eval (t v))
    (hzero : ∀ v, q.eval (t v) = 0 ↔ v ∈ σ) (hne : σ.Nonempty) (hnu : ∃ v, v ∉ σ) :
    IsExactFace (cyclicPts D t) σ := by
  refine ⟨-polyFunctional D q, ?_, q.coeff 0, fun v => ?_⟩
  · intro h
    obtain ⟨a, ha⟩ := hne
    obtain ⟨b, hb⟩ := hnu
    have hpf : polyFunctional D q = 0 := neg_eq_zero.mp h
    have e1 := eval_eq_coeff_zero_add hq (t a)
    have e2 := eval_eq_coeff_zero_add hq (t b)
    rw [hpf, zero_apply, add_zero] at e1 e2
    have h1 := (hzero a).mpr ha
    exact hb ((hzero b).mp (by rw [e2, ← e1, h1]))
  · have e := eval_eq_coeff_zero_add hq (t v)
    simp only [neg_apply, cyclicPts]
    refine ⟨by linarith [hpos v], ?_⟩
    rw [← hzero v]
    constructor <;> intro h <;> linarith

/-! ### Stable sets -/

theorem add_one_ne_self (h1 : 1 ≤ N) (i : Fin (N + 1)) : i + 1 ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add_one] at this
  split_ifs at this with hl
  · have : i.val = N := by simp [hl]
    omega
  · omega

theorem cycDist_lt_two_iff (h1 : 1 ≤ N) {i j : Fin (N + 1)} (hij : i ≠ j) :
    (j.val + (N + 1) - i.val) % (N + 1) < 2 ↔ j = i + 1 := by
  have hi := i.isLt
  have hj := j.isLt
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rw [Fin.ext_iff, Fin.val_add_one]
  split_ifs with hl
  · have hiN : i.val = N := by simp [hl]
    rw [hiN, show j.val + (N + 1) - N = j.val + 1 by omega]
    rcases Nat.lt_or_ge (j.val + 1) (N + 1) with h | h
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [show j.val + 1 = N + 1 by omega, Nat.mod_self]
      omega
  · have hiN : i.val < N := Fin.val_lt_last hl
    rcases Nat.lt_or_ge j.val i.val with h | h
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show j.val + (N + 1) - i.val = (j.val - i.val) + (N + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega

/-- A set of vertices is `2`-stable iff it contains no cyclically consecutive pair. -/
theorem isStable_two_iff (h1 : 1 ≤ N) {ρ : Finset (Fin (N + 1))} :
    IsStable 2 ρ ↔ ∀ i ∈ ρ, i + 1 ∉ ρ := by
  constructor
  · intro hρ i hi hi1
    have hne : i ≠ i + 1 := (add_one_ne_self h1 i).symm
    have := hρ i hi (i + 1) hi1 hne
    have := (cycDist_lt_two_iff h1 hne).mpr rfl
    omega
  · intro hρ i hi j hj hij
    by_contra h
    push Not at h
    exact hρ i hi ((cycDist_lt_two_iff h1 hij).mp h ▸ hj)

theorem IsStable.mono {n s : ℕ} {ρ ρ' : Finset (Fin n)} (h : IsStable s ρ) (h' : ρ' ⊆ ρ) :
    IsStable s ρ' := fun i hi j hj hij => h i (h' hi) j (h' hj) hij

/-- A proper nonempty set of vertices has an element whose predecessor is not in it. -/
theorem exists_mem_sub_one_notMem {σ : Finset (Fin (N + 1))} (hne : σ.Nonempty)
    (hnu : σ ≠ univ) : ∃ a ∈ σ, a - 1 ∉ σ := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := hne
  have hall : ∀ k : ℕ, a - (Nat.cast k : Fin (N + 1)) ∈ σ := by
    intro k
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      have := h _ ih
      rwa [Nat.cast_succ, ← sub_sub]
  apply hnu
  ext x
  simp only [mem_univ, iff_true]
  have := hall (a - x).val
  rwa [Fin.cast_val_eq_self, sub_sub_cancel] at this

/-! ### Faces of cyclic polytopes -/

/-- The factor vanishing at the parameters of the cyclically consecutive pair `a, a + 1`. -/
def pairFactor (t : Fin (N + 1) → ℝ) (a : Fin (N + 1)) : ℝ[X] :=
  (if a = Fin.last N then -1 else 1) * ((Polynomial.X - C (t a)) * (Polynomial.X - C (t (a + 1))))

theorem natDegree_pairFactor_le (t : Fin (N + 1) → ℝ) (a : Fin (N + 1)) :
    (pairFactor t a).natDegree ≤ 2 := by
  unfold pairFactor
  refine (natDegree_mul_le).trans ?_
  have h1 : (if a = Fin.last N then (-1 : ℝ[X]) else 1).natDegree = 0 := by
    split_ifs <;> simp
  have h2 : ((Polynomial.X - C (t a)) * (Polynomial.X - C (t (a + 1)))).natDegree ≤ 2 :=
    (natDegree_mul_le).trans (by simp)
  omega

theorem eval_pairFactor_nonneg {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (a v : Fin (N + 1)) :
    0 ≤ (pairFactor t a).eval (t v) := by
  unfold pairFactor
  by_cases hl : a = Fin.last N
  · subst hl
    have h0 : Fin.last N + 1 = 0 := Fin.last_add_one N
    simp only [ite_true, h0, eval_mul, eval_neg, eval_sub, eval_X, eval_C, neg_mul,
      one_mul, neg_nonneg]
    apply mul_nonpos_of_nonpos_of_nonneg
    · exact sub_nonpos.mpr (ht.monotone (Fin.le_last v))
    · exact sub_nonneg.mpr (ht.monotone (Fin.zero_le v))
  · have hval : (a + 1).val = a.val + 1 := by rw [Fin.val_add_one]; simp [hl]
    simp only [hl, ite_false, eval_mul, eval_sub, eval_X, eval_C, one_mul]
    rcases le_or_gt v a with h | h
    · apply mul_nonneg_of_nonpos_of_nonpos
      · exact sub_nonpos.mpr (ht.monotone h)
      · refine sub_nonpos.mpr (ht.monotone (h.trans ?_))
        rw [Fin.le_def, hval]
        omega
    · apply mul_nonneg
      · exact sub_nonneg.mpr (ht.monotone h.le)
      · refine sub_nonneg.mpr (ht.monotone ?_)
        rw [Fin.le_def, hval]
        rw [Fin.lt_def] at h
        omega

theorem eval_pairFactor_eq_zero_iff {t : Fin (N + 1) → ℝ} (ht : Function.Injective t)
    (a v : Fin (N + 1)) : (pairFactor t a).eval (t v) = 0 ↔ v = a ∨ v = a + 1 := by
  unfold pairFactor
  have hs : (if a = Fin.last N then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  simp only [eval_mul, eval_sub, eval_X, eval_C, apply_ite (eval (t v)), eval_neg, eval_one]
  rw [mul_eq_zero, or_iff_right hs, mul_eq_zero, sub_eq_zero, sub_eq_zero, ht.eq_iff,
    ht.eq_iff]

/-- **Faces of cyclic polytopes.** Every proper subset `σ` of the vertices contains a `2`-stable
subset `ρ` and has a polynomial of degree at most `2 |ρ|` that is nonnegative at the parameters
and vanishes exactly at the parameters of `σ`. -/
theorem exists_stable_poly {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (h1 : 1 ≤ N) :
    ∀ σ : Finset (Fin (N + 1)), σ ≠ univ → ∃ ρ ⊆ σ, IsStable 2 ρ ∧ ∃ q : ℝ[X],
      q.natDegree ≤ 2 * ρ.card ∧ (∀ v, 0 ≤ q.eval (t v)) ∧
        ∀ v, q.eval (t v) = 0 ↔ v ∈ σ := by
  classical
  intro σ
  induction hk : σ.card using Nat.strong_induction_on generalizing σ with
  | _ k ih =>
  intro hnu
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, empty_subset _, by simp [IsStable], 1, by simp, by simp, by simp⟩
  obtain ⟨a, ha, ha'⟩ := exists_mem_sub_one_notMem hne hnu
  have hstab : ∀ ρ' ⊆ σ.erase a, IsStable 2 ρ' → a + 1 ∉ ρ' → IsStable 2 (insert a ρ') := by
    intro ρ' hρ' hst hb
    rw [isStable_two_iff h1] at hst ⊢
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rw [mem_insert, not_or]
      exact ⟨add_one_ne_self h1 i, hb⟩
    · rw [mem_insert, not_or]
      refine ⟨fun h => ha' ?_, hst i hi⟩
      rw [← h, add_sub_cancel_right]
      exact mem_of_mem_erase (hρ' hi)
  have haρ : ∀ ρ' ⊆ σ.erase a, a ∉ ρ' := fun ρ' h hmem => by simpa using h hmem
  by_cases hb : a + 1 ∈ σ
  · -- the pair `a, a + 1`
    have hba : a + 1 ≠ a := add_one_ne_self h1 a
    set σ' := (σ.erase a).erase (a + 1) with hσ'
    have hcard : σ'.card < k := by
      rw [← hk, hσ', card_erase_of_mem (mem_erase.mpr ⟨hba, hb⟩), card_erase_of_mem ha]
      have := card_pos.mpr hne
      omega
    have hnu' : σ' ≠ univ := fun h => by
      have : a ∈ σ' := h ▸ mem_univ a
      simp [hσ'] at this
    obtain ⟨ρ', hρ'σ, hρ'st, q', hdeg, hpos, hzero⟩ := ih _ hcard σ' rfl hnu'
    have hρ'σa : ρ' ⊆ σ.erase a := hρ'σ.trans (erase_subset _ _)
    have hbρ : a + 1 ∉ ρ' := fun h => by simpa [hσ'] using hρ'σ h
    refine ⟨insert a ρ', insert_subset ha (hρ'σa.trans (erase_subset _ _)),
      hstab ρ' hρ'σa hρ'st hbρ, pairFactor t a * q', ?_, fun v => ?_, fun v => ?_⟩
    · rw [card_insert_of_notMem (haρ ρ' hρ'σa)]
      refine natDegree_mul_le.trans ?_
      have := natDegree_pairFactor_le t a
      omega
    · rw [eval_mul]
      exact mul_nonneg (eval_pairFactor_nonneg ht a v) (hpos v)
    · rw [eval_mul, mul_eq_zero, eval_pairFactor_eq_zero_iff ht.injective, hzero v, hσ']
      simp only [mem_erase]
      constructor
      · rintro ((rfl | rfl) | ⟨-, -, h⟩)
        · exact ha
        · exact hb
        · exact h
      · intro hv
        by_cases h1' : v = a
        · exact Or.inl (Or.inl h1')
        · by_cases h2' : v = a + 1
          · exact Or.inl (Or.inr h2')
          · exact Or.inr ⟨h2', h1', hv⟩
  · -- the single vertex `a`
    set σ' := σ.erase a with hσ'
    have hcard : σ'.card < k := by
      rw [← hk, hσ', card_erase_of_mem ha]
      have := card_pos.mpr hne
      omega
    have hnu' : σ' ≠ univ := fun h => by
      have : a ∈ σ' := h ▸ mem_univ a
      simp [hσ'] at this
    obtain ⟨ρ', hρ'σ, hρ'st, q', hdeg, hpos, hzero⟩ := ih _ hcard σ' rfl hnu'
    have hbρ : a + 1 ∉ ρ' := fun h => hb (mem_of_mem_erase (hρ'σ h))
    refine ⟨insert a ρ', insert_subset ha (hρ'σ.trans (erase_subset _ _)),
      hstab ρ' hρ'σ hρ'st hbρ, (Polynomial.X - C (t a)) ^ 2 * q', ?_, fun v => ?_, fun v => ?_⟩
    · rw [card_insert_of_notMem (haρ ρ' hρ'σ)]
      refine natDegree_mul_le.trans ?_
      have : ((Polynomial.X - C (t a)) ^ 2).natDegree ≤ 2 := natDegree_pow_le.trans (by simp)
      omega
    · rw [eval_mul]
      exact mul_nonneg (by simp [sq_nonneg]) (hpos v)
    · rw [eval_mul, mul_eq_zero, hzero v, hσ']
      simp only [eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff two_ne_zero, sub_eq_zero,
        ht.injective.eq_iff, mem_erase]
      constructor
      · rintro (rfl | ⟨-, h⟩)
        · exact ha
        · exact h
      · intro hv
        by_cases h' : v = a
        · exact Or.inl h'
        · exact Or.inr ⟨h', hv⟩

/-- In the cyclic `2d`-polytope, a proper nonempty vertex set without a `2`-stable subset of more
than `d` elements determines a face. -/
theorem isExactFace_cyclicPts_of_stable_card_le {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (h1 : 1 ≤ N) {d : ℕ} {σ : Finset (Fin (N + 1))} (hne : σ.Nonempty) (hnu : σ ≠ univ)
    (hst : ∀ ρ ⊆ σ, IsStable 2 ρ → ρ.card ≤ d) : IsExactFace (cyclicPts (2 * d) t) σ := by
  obtain ⟨ρ, hρσ, hρ, q, hdeg, hpos, hzero⟩ := exists_stable_poly ht h1 σ hnu
  obtain ⟨v, hv⟩ : ∃ v, v ∉ σ := by
    by_contra h
    push Not at h
    exact hnu (eq_univ_of_forall h)
  exact isExactFace_cyclicPts_of_poly (by have := hst ρ hρσ hρ; omega) hpos hzero hne ⟨v, hv⟩

/-- **Cyclic `2d`-polytopes are neighborly.** -/
theorem isNeighborly_cyclicPts {t : Fin (N + 1) → ℝ} (ht : StrictMono t) {d : ℕ} (hd : d ≤ N) :
    IsNeighborly (cyclicPts (2 * d) t) d := by
  intro σ hne hcard
  have h1 : 1 ≤ N := by
    have := card_pos.mpr hne
    omega
  refine isExactFace_cyclicPts_of_stable_card_le ht h1 hne (fun h => ?_)
    (fun ρ hρ _ => (card_le_card hρ).trans hcard)
  have := card_univ (α := Fin (N + 1))
  rw [← h, Fintype.card_fin] at this
  omega

/-- A stable set of a cyclic interval of `2m` vertices has at most `m` elements. -/
theorem card_le_of_isStable_interval (h1 : 1 ≤ N) {m : ℕ} (a : Fin (N + 1))
    {ρ : Finset (Fin (N + 1))} (hρ : IsStable 2 ρ)
    (hsub : ρ ⊆ (range (2 * m)).image fun k => a + (Nat.cast k : Fin (N + 1))) : ρ.card ≤ m := by
  classical
  rw [isStable_two_iff h1] at hρ
  -- the position of an element in the interval, halved
  have hpos : ∀ v ∈ ρ, ∃ k < 2 * m, v = a + (Nat.cast k : Fin (N + 1)) := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := mem_image.mp (hsub hv)
    exact ⟨k, mem_range.mp hk, rfl⟩
  choose! pos hpos_lt hpos_eq using hpos
  have hmaps : ∀ v ∈ ρ, pos v / 2 ∈ range m := fun v hv => by
    have := hpos_lt v hv
    exact mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun v => pos v / 2) ρ := by
    intro v hv w hw hvw
    simp only at hvw
    by_contra hne
    have hk : pos v ≠ pos w := fun h => hne (by rw [hpos_eq v hv, hpos_eq w hw, h])
    rcases lt_or_gt_of_ne hk with h | h
    · have : pos w = pos v + 1 := by omega
      have hc : (Nat.cast (pos v) : Fin (N + 1)) + 1 = Nat.cast (pos w) := by
        rw [this, Nat.cast_succ]
      have hv' := hpos_eq v hv
      exact hρ v hv (by rw [hv', add_assoc, hc, ← hpos_eq w hw]; exact hw)
    · have : pos v = pos w + 1 := by omega
      have hc : (Nat.cast (pos w) : Fin (N + 1)) + 1 = Nat.cast (pos v) := by
        rw [this, Nat.cast_succ]
      have hw' := hpos_eq w hw
      exact hρ w hw (by rw [hw', add_assoc, hc, ← hpos_eq v hv]; exact hv)
  have := card_le_card_of_injOn _ hmaps hinj
  simpa using this

/-- A cyclic interval of `2d` vertices is a face of the cyclic `2d`-polytope on more vertices. -/
theorem isExactFace_cyclicPts_interval {t : Fin (N + 1) → ℝ} (ht : StrictMono t) {d : ℕ}
    (hd : 1 ≤ d) (hN : 2 * d ≤ N) (a : Fin (N + 1)) :
    IsExactFace (cyclicPts (2 * d) t)
      ((range (2 * d)).image fun k => a + (Nat.cast k : Fin (N + 1))) := by
  have h1 : 1 ≤ N := by omega
  refine isExactFace_cyclicPts_of_stable_card_le ht h1
    ⟨a, mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩⟩ (fun h => ?_)
    fun ρ hρ hst => card_le_of_isStable_interval h1 a hst hρ
  have := card_image_le (s := range (2 * d)) (f := fun k => a + (Nat.cast k : Fin (N + 1)))
  rw [h, card_univ, Fintype.card_fin, card_range] at this
  omega

/-! ### Stable sets are missing faces -/

/-- The sign of a nodal product: `∏_{j ∈ T, j ≠ i} (tᵢ - tⱼ)` is `(-1)^{#{j ∈ T | i < j}}`
times a positive number. -/
theorem exists_prod_sub_eq {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (T : Finset (Fin (N + 1)))
    (i : Fin (N + 1)) :
    ∃ P > 0, ∏ j ∈ T.erase i, (t i - t j) = (-1) ^ (T.filter (i < ·)).card * P := by
  classical
  refine ⟨(∏ j ∈ (T.erase i).filter (· < i), (t i - t j)) *
    ∏ j ∈ T.filter (i < ·), (t j - t i), ?_, ?_⟩
  · apply mul_pos
    · exact prod_pos fun j hj => sub_pos.mpr (ht (mem_filter.mp hj).2)
    · exact prod_pos fun j hj => sub_pos.mpr (ht (mem_filter.mp hj).2)
  · rw [← prod_filter_mul_prod_filter_not (T.erase i) (· < i)]
    have hf : (T.erase i).filter (fun j => ¬ j < i) = T.filter (i < ·) := by
      ext j
      simp only [mem_filter, mem_erase, not_lt]
      constructor
      · rintro ⟨⟨hji, hj⟩, hle⟩
        exact ⟨hj, lt_of_le_of_ne hle (Ne.symm hji)⟩
      · rintro ⟨hj, hlt⟩
        exact ⟨⟨ne_of_gt hlt, hj⟩, hlt.le⟩
    rw [hf]
    have : ∏ j ∈ T.filter (i < ·), (t i - t j) =
        (-1) ^ (T.filter (i < ·)).card * ∏ j ∈ T.filter (i < ·), (t j - t i) := by
      rw [← prod_neg]
      exact prod_congr rfl fun j _ => (neg_sub _ _).symm
    rw [this]
    ring

/-- The parity of the number of later nodes at a successor of a stable set. -/
theorem card_filter_lt_union_image {σ : Finset (Fin (N + 1))}
    (hst : ∀ i ∈ σ, i + 1 ∉ σ) {i : Fin (N + 1)} (hi : i ∈ σ.image (· + 1)) :
    ((σ ∪ σ.image (· + 1)).filter (i < ·)).card =
      2 * (σ.filter fun j => i < j ∧ j ≠ Fin.last N).card +
        (if Fin.last N ∈ σ then 1 else 0) := by
  classical
  have hiσ : i ∉ σ := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    exact hst u hu
  have hdisj : Disjoint σ (σ.image (· + 1)) := by
    rw [disjoint_left]
    intro v hv hvτ
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hvτ
    exact hst u hu hv
  set S := σ.filter fun j => i < j ∧ j ≠ Fin.last N with hS
  have himg : (σ.image (· + 1)).filter (i < ·) = S.image (· + 1) := by
    ext j'
    simp only [mem_filter, mem_image, hS]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hlt⟩
      have hul : u ≠ Fin.last N := by
        rintro rfl
        rw [Fin.last_add_one] at hlt
        exact Fin.not_lt_zero _ hlt
      have hval : (u + 1).val = u.val + 1 := by rw [Fin.val_add_one]; simp [hul]
      have hiu : i ≠ u := fun h => hiσ (h ▸ hu)
      refine ⟨u, ⟨hu, ?_, hul⟩, rfl⟩
      rw [Fin.lt_def] at hlt ⊢
      have : i.val ≠ u.val := fun h => hiu (Fin.ext h)
      omega
    · rintro ⟨a, ⟨ha, hia, hal⟩, rfl⟩
      have hval : (a + 1).val = a.val + 1 := by rw [Fin.val_add_one]; simp [hal]
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      rw [Fin.lt_def] at hia ⊢
      omega
  have hcardimg : (S.image (· + 1)).card = S.card :=
    card_image_of_injective _ (add_left_injective 1)
  have hσf : (σ.filter (i < ·)).card = S.card + (if Fin.last N ∈ σ then 1 else 0) := by
    rw [← card_filter_add_card_filter_not (s := σ.filter (i < ·))
      (fun j => j ≠ Fin.last N), filter_filter]
    congr 1
    have : (σ.filter (i < ·)).filter (fun j => ¬ j ≠ Fin.last N) =
        if Fin.last N ∈ σ then {Fin.last N} else ∅ := by
      ext j
      simp only [mem_filter, ne_eq, not_not]
      split_ifs with hl
      · simp only [mem_singleton]
        constructor
        · rintro ⟨-, rfl⟩
          rfl
        · rintro rfl
          refine ⟨⟨hl, ?_⟩, rfl⟩
          exact lt_of_le_of_ne (Fin.le_last i) (fun h => hiσ (h ▸ hl))
      · simp only [notMem_empty, iff_false, not_and]
        rintro ⟨hj, -⟩ rfl
        exact hl hj
    rw [this]
    split_ifs <;> simp
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj), hσf, himg,
    hcardimg]
  ring

/-- **A stable `(d + 1)`-set is not a face of the cyclic `2d`-polytope.** -/
theorem not_mem_boundaryCx_cyclicPts_of_stable {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    {d : ℕ} (hd : 1 ≤ d) {σ : Finset (Fin (N + 1))} (hst : IsStable 2 σ)
    (hcard : σ.card = d + 1) : σ ∉ (boundaryCx (cyclicPts (2 * d) t)).faces := by
  classical
  intro hσ
  have h1 : 1 ≤ N := by
    have := card_le_univ σ
    simp only [Fintype.card_fin] at this
    omega
  rw [isStable_two_iff h1] at hst
  obtain ⟨ℓ, hℓ, c, hle, heq⟩ := exists_level hσ
  set Q := functionalPoly (2 * d) ℓ c with hQ
  have hQdeg : Q.natDegree ≤ 2 * d := natDegree_functionalPoly_le ℓ c
  have hQv : ∀ v, Q.eval (t v) ≤ 0 := fun v => by
    rw [hQ, eval_functionalPoly]
    have := hle v
    simp only [cyclicPts] at this
    linarith
  have hQσ : ∀ v ∈ σ, Q.eval (t v) = 0 := fun v hv => by
    rw [hQ, eval_functionalPoly]
    have := heq v hv
    simp only [cyclicPts] at this
    linarith
  set τ := σ.image (· + 1) with hτ
  have hdisj : Disjoint σ τ := by
    rw [disjoint_left]
    intro v hv hvτ
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hvτ
    exact hst u hu hv
  have hτcard : τ.card = d + 1 := by
    rw [hτ, card_image_of_injective _ (add_left_injective 1), hcard]
  set T := σ ∪ τ with hT
  have hTcard : T.card = 2 * d + 2 := by
    rw [hT, card_union_of_disjoint hdisj, hcard, hτcard]
    ring
  have hdeg : Q.degree < T.card := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [hTcard]
    exact_mod_cast (by omega : Q.natDegree < 2 * d + 2)
  have hcoeff := Lagrange.coeff_eq_sum (s := T) (v := t) ht.injective.injOn hdeg
  have hc0 : Q.coeff (T.card - 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hc0, hT, sum_union hdisj, sum_eq_zero (fun i hi => by rw [hQσ i hi, zero_div]),
    zero_add, ← hT] at hcoeff
  -- the weights at the successors have one sign
  set ε : ℝ := if Fin.last N ∈ σ then -1 else 1 with hε
  have hεε : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
  have hsign : ∀ i ∈ τ, 0 < ε * ∏ j ∈ T.erase i, (t i - t j) := by
    intro i hi
    obtain ⟨P, hP, hprod⟩ := exists_prod_sub_eq ht T i
    have hpar : (-1 : ℝ) ^ (T.filter (i < ·)).card = ε := by
      rw [hT, hτ, card_filter_lt_union_image hst hi, pow_add, pow_mul, hε]
      split_ifs <;> norm_num
    rw [hprod, hpar, ← mul_assoc, hεε, one_mul]
    exact hP
  have hτzero : ∀ i ∈ τ, Q.eval (t i) = 0 := by
    have hsum : ∑ i ∈ τ, Q.eval (t i) / (ε * ∏ j ∈ T.erase i, (t i - t j)) = 0 := by
      have : ∀ i ∈ τ, Q.eval (t i) / (ε * ∏ j ∈ T.erase i, (t i - t j)) =
          ε * (Q.eval (t i) / ∏ j ∈ T.erase i, (t i - t j)) := by
        intro i _
        rw [hε]
        split_ifs <;> simp [div_neg]
      rw [sum_congr rfl this, ← mul_sum, ← hcoeff, mul_zero]
    have hnp : ∀ i ∈ τ, Q.eval (t i) / (ε * ∏ j ∈ T.erase i, (t i - t j)) ≤ 0 :=
      fun i hi => div_nonpos_of_nonpos_of_nonneg (hQv _) (hsign i hi).le
    have hz := (sum_eq_zero_iff_of_nonpos hnp).mp hsum
    intro i hi
    rcases div_eq_zero_iff.mp (hz i hi) with h | h
    · exact h
    · exact absurd h (hsign i hi).ne'
  have hQ0 : Q = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q (T.image t)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      rcases mem_union.mp hi with h | h
      · exact hQσ i h
      · exact hτzero i h
    · rw [card_image_of_injective _ ht.injective, hTcard]
      omega
  exact functionalPoly_ne_zero hℓ c hQ0

/-- If `N + 1 ≥ 2d + 2`, the vertex set of `Δ_N` has a stable `(d + 1)`-subset. -/
theorem exists_stable_card {d : ℕ} (hN : 2 * d + 2 ≤ N + 1) :
    ∃ ρ : Finset (Fin (N + 1)), ρ.card = d + 1 ∧ IsStable 2 ρ := by
  classical
  have h1 : 1 ≤ N := by omega
  let f : Fin (d + 1) → Fin (N + 1) := fun k => ⟨2 * k.val, by omega⟩
  have hf : Function.Injective f := fun a b h => Fin.ext (by
    have := congrArg Fin.val h
    simp only [f] at this
    omega)
  refine ⟨univ.image f, by rw [card_image_of_injective _ hf]; simp, ?_⟩
  rw [isStable_two_iff h1]
  intro i hi hi1
  obtain ⟨a, -, rfl⟩ := mem_image.mp hi
  obtain ⟨b, -, hb⟩ := mem_image.mp hi1
  have hv := congrArg Fin.val hb
  rw [Fin.val_add_one] at hv
  split_ifs at hv with hl
  · have : (f a).val = N := by rw [hl]; simp
    simp only [f] at this
    have := a.isLt
    omega
  · simp only [f] at hv
    omega

/-- **The missing faces of the cyclic `2d`-polytope** on `N + 1 ≥ 2d + 2` vertices are the
stable `(d + 1)`-sets (Section 5 of arXiv:1607.01003). -/
theorem minNonfaces_boundaryCx_cyclicPts {t : Fin (N + 1) → ℝ} (ht : StrictMono t) {d : ℕ}
    (hd : 1 ≤ d) (hN : 2 * d + 2 ≤ N + 1) :
    (boundaryCx (cyclicPts (2 * d) t)).minNonfaces (Cx.full N) =
      {σ | σ.card = d + 1 ∧ IsStable 2 σ} := by
  classical
  have h1 : 1 ≤ N := by omega
  ext σ
  constructor
  · rintro ⟨hne, hnot, hmin⟩
    have hρ : ∃ ρ ⊆ σ, ρ.card = d + 1 ∧ IsStable 2 ρ := by
      by_cases hnu : σ = univ
      · obtain ⟨ρ, hc, hs⟩ := exists_stable_card hN
        exact ⟨ρ, hnu ▸ subset_univ ρ, hc, hs⟩
      · by_contra hcon
        push Not at hcon
        apply hnot
        refine (isExactFace_cyclicPts_of_stable_card_le ht h1 hne hnu
          fun ρ hρσ hρ => ?_).mem_boundaryCx hne
        by_contra hlt
        push Not at hlt
        obtain ⟨ρ', hρ'ρ, hρ'c⟩ := exists_subset_card_eq (show d + 1 ≤ ρ.card by omega)
        exact hcon ρ' (hρ'ρ.trans hρσ) hρ'c (IsStable.mono hρ hρ'ρ)
    obtain ⟨ρ, hρσ, hρc, hρs⟩ := hρ
    by_cases heq : ρ = σ
    · exact heq ▸ ⟨hρc, hρs⟩
    · exfalso
      have := hmin ρ (Finset.ssubset_iff_subset_ne.mpr ⟨hρσ, heq⟩) (card_pos.mp (by omega))
      exact not_mem_boundaryCx_cyclicPts_of_stable ht hd hρs hρc this
  · rintro ⟨hc, hs⟩
    have hne : σ.Nonempty := card_pos.mp (by omega)
    refine ⟨hne, not_mem_boundaryCx_cyclicPts_of_stable ht hd hs hc, fun τ hτ hτne => ?_⟩
    have hτc : τ.card ≤ d := by
      have := card_lt_card hτ
      omega
    exact (isNeighborly_cyclicPts ht (by omega) τ hτne hτc).mem_boundaryCx hτne

/-- **The `d`-faces of the cyclic `2d`-polytope** (Section 5 of arXiv:1607.01003): for
`N + 1 ≥ 2d + 2`, a `(d + 1)`-set of vertices is a face of `C_{2d}(N + 1)` if and only if it
contains a cyclically consecutive pair `i, i + 1`. -/
theorem mem_boundaryCx_cyclicPts_iff {t : Fin (N + 1) → ℝ} (ht : StrictMono t) {d : ℕ}
    (hd : 1 ≤ d) (hN : 2 * d + 2 ≤ N + 1) {σ : Finset (Fin (N + 1))} (hcard : σ.card = d + 1) :
    σ ∈ (boundaryCx (cyclicPts (2 * d) t)).faces ↔ ∃ i ∈ σ, i + 1 ∈ σ := by
  classical
  have h1 : 1 ≤ N := by omega
  constructor
  · intro hσ
    by_contra hcon
    push Not at hcon
    exact not_mem_boundaryCx_cyclicPts_of_stable ht hd ((isStable_two_iff h1).mpr hcon) hcard hσ
  · rintro ⟨i, hi, hi1⟩
    have hne : σ.Nonempty := ⟨i, hi⟩
    have hnu : σ ≠ univ := by
      intro h
      have := card_univ (α := Fin (N + 1))
      rw [← h, Fintype.card_fin] at this
      omega
    refine (isExactFace_cyclicPts_of_stable_card_le ht h1 hne hnu fun ρ hρσ hρ => ?_).mem_boundaryCx
      hne
    by_contra hlt
    have hρc : ρ.card = σ.card := le_antisymm (card_le_card hρσ) (by omega)
    have := eq_of_subset_of_card_le hρσ hρc.ge
    subst this
    exact (isStable_two_iff h1).mp hρ i hi hi1

/-- For `j ∉ σ`, the members of `σ` after `i < j` split at `j`. -/
theorem card_filter_lt_eq_add {σ : Finset (Fin (N + 1))} {i j : Fin (N + 1)} (hij : i < j)
    (hj : j ∉ σ) :
    (σ.filter (i < ·)).card =
      (σ.filter fun k => i < k ∧ k < j).card + (σ.filter (j < ·)).card := by
  classical
  rw [← card_filter_add_card_filter_not (s := σ.filter (i < ·)) (· < j), filter_filter,
    filter_filter]
  congr 2
  ext k
  simp only [mem_filter, not_lt]
  constructor
  · rintro ⟨hk, -, hjk⟩
    exact ⟨hk, lt_of_le_of_ne hjk fun h => hj (h ▸ hk)⟩
  · rintro ⟨hk, hjk⟩
    exact ⟨hk, hij.trans hjk, hjk.le⟩

/-- The sign of `∏_{k ∈ σ} (s - t_k)` at a parameter `s = t_j`, `j ∉ σ`. -/
theorem exists_prod_sub_eq_of_notMem {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    {σ : Finset (Fin (N + 1))} {j : Fin (N + 1)} (hj : j ∉ σ) :
    ∃ P > 0, ∏ k ∈ σ, (t j - t k) = (-1) ^ (σ.filter (j < ·)).card * P := by
  classical
  obtain ⟨P, hP, h⟩ := exists_prod_sub_eq ht (insert j σ) j
  refine ⟨P, hP, ?_⟩
  rw [erase_insert hj, filter_insert] at h
  simpa only [lt_irrefl, ↓reduceIte] using h

/-- **Gale's evenness criterion.** A set `σ` of `D ≥ 1` vertices of the cyclic polytope
`C_D(N + 1)`, `D ≤ N`, is a facet if and only if between any two vertices outside `σ` there is an
even number of vertices of `σ`. -/
theorem gale_evenness {t : Fin (N + 1) → ℝ} (ht : StrictMono t) {D : ℕ} (hD1 : 1 ≤ D)
    (hD : D ≤ N) {σ : Finset (Fin (N + 1))} (hcard : σ.card = D) :
    σ ∈ (boundaryCx (cyclicPts D t)).faces ↔
      ∀ i j, i ∉ σ → j ∉ σ → i < j → Even (σ.filter fun k => i < k ∧ k < j).card := by
  classical
  have hne : σ.Nonempty := card_pos.mp (by omega)
  obtain ⟨j₀, hj₀⟩ : ∃ v, v ∉ σ := by
    by_contra h
    push Not at h
    have := card_le_card (show (univ : Finset (Fin (N + 1))) ⊆ σ from fun v _ => h v)
    rw [card_univ, Fintype.card_fin] at this
    omega
  -- Gale evenness is equality of the parities of the numbers of later members
  have hpar : (∀ i j, i ∉ σ → j ∉ σ → i < j → Even (σ.filter fun k => i < k ∧ k < j).card) ↔
      ∀ i j, i ∉ σ → j ∉ σ →
        Even ((σ.filter (i < ·)).card + (σ.filter (j < ·)).card) := by
    constructor
    · intro h i j hi hj
      rcases lt_trichotomy i j with hij | rfl | hij
      · rw [card_filter_lt_eq_add hij hj, add_assoc, ← two_mul]
        exact (h i j hi hj hij).add (even_two_mul _)
      · rw [← two_mul]
        exact even_two_mul _
      · rw [card_filter_lt_eq_add hij hi, add_comm, add_assoc, ← two_mul]
        exact (h j i hj hi hij).add (even_two_mul _)
    · intro h i j hi hj hij
      have := h i j hi hj
      rw [card_filter_lt_eq_add hij hj, add_assoc, ← two_mul] at this
      exact (Nat.even_add.mp this).mpr (even_two_mul _)
  rw [hpar]
  constructor
  · intro hσ i j hi hj
    obtain ⟨ℓ, hℓ, c, hle, heq⟩ := exists_level hσ
    set Q := functionalPoly D ℓ c with hQ
    have hQdeg : Q.natDegree ≤ D := natDegree_functionalPoly_le ℓ c
    have hQv : ∀ v, Q.eval (t v) ≤ 0 := fun v => by
      rw [hQ, eval_functionalPoly]
      have := hle v
      simp only [cyclicPts] at this
      linarith
    have hQσ : ∀ v ∈ σ, Q.eval (t v) = 0 := fun v hv => by
      rw [hQ, eval_functionalPoly]
      have := heq v hv
      simp only [cyclicPts] at this
      linarith
    have hQ0 : Q ≠ 0 := functionalPoly_ne_zero hℓ c
    -- `Q` is negative off `σ` and its top coefficient is `Q(t_v) / ∏_{k ∈ σ} (t_v - t_k)`
    have key : ∀ v, v ∉ σ → Q.eval (t v) < 0 ∧
        Q.coeff D = Q.eval (t v) / ∏ k ∈ σ, (t v - t k) := by
      intro v hv
      refine ⟨lt_of_le_of_ne (hQv v) fun h0 => hQ0 ?_, ?_⟩
      · apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q ((insert v σ).image t)
        · intro x hx
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
          rcases mem_insert.mp hw with rfl | hw
          · exact h0
          · exact hQσ w hw
        · rw [card_image_of_injective _ ht.injective, card_insert_of_notMem hv, hcard]
          omega
      · have hdeg : Q.degree < (insert v σ).card := by
          refine lt_of_le_of_lt degree_le_natDegree ?_
          rw [card_insert_of_notMem hv, hcard]
          exact_mod_cast Nat.lt_succ_of_le hQdeg
        have := Lagrange.coeff_eq_sum (s := insert v σ) (v := t) ht.injective.injOn hdeg
        rw [card_insert_of_notMem hv, hcard, Nat.add_sub_cancel, sum_insert hv,
          sum_eq_zero (fun w hw => by rw [hQσ w hw, zero_div]), add_zero, erase_insert hv] at this
        exact this
    obtain ⟨hi0, hic⟩ := key i hi
    obtain ⟨hj0, hjc⟩ := key j hj
    obtain ⟨Pi, hPi, hpi⟩ := exists_prod_sub_eq_of_notMem ht hi
    obtain ⟨Pj, hPj, hpj⟩ := exists_prod_sub_eq_of_notMem ht hj
    rw [hic, hpi, hpj] at hjc
    have hx : Q.eval (t i) / Pi < 0 := div_neg_of_neg_of_pos hi0 hPi
    have hy : Q.eval (t j) / Pj < 0 := div_neg_of_neg_of_pos hj0 hPj
    rcases Nat.even_or_odd (σ.filter (i < ·)).card with ha | ha <;>
      rcases Nat.even_or_odd (σ.filter (j < ·)).card with hb | hb
    · exact ha.add hb
    · rw [ha.neg_one_pow, hb.neg_one_pow, one_mul, neg_one_mul, div_neg] at hjc
      linarith
    · rw [ha.neg_one_pow, hb.neg_one_pow, one_mul, neg_one_mul, div_neg] at hjc
      linarith
    · exact ha.add_odd hb
  · intro h
    set ε : ℝ := (-1) ^ (σ.filter (j₀ < ·)).card with hε
    set q : ℝ[X] := C ε * ∏ k ∈ σ, (Polynomial.X - C (t k)) with hq
    have heval : ∀ v, q.eval (t v) = ε * ∏ k ∈ σ, (t v - t k) := fun v => by
      simp [hq, eval_prod]
    have hpos : ∀ v, v ∉ σ → 0 < q.eval (t v) := fun v hv => by
      obtain ⟨P, hP, hp⟩ := exists_prod_sub_eq_of_notMem ht hv
      rw [heval, hp, hε, ← mul_assoc, ← pow_add, (h j₀ v hj₀ hv).neg_one_pow, one_mul]
      exact hP
    have hzero : ∀ v, v ∈ σ → q.eval (t v) = 0 := fun v hv => by
      rw [heval, prod_eq_zero hv (sub_self _), mul_zero]
    have hdeg : q.natDegree ≤ D := by
      refine natDegree_C_mul_le _ _ |>.trans ((natDegree_prod_le _ _).trans ?_)
      rw [← hcard, card_eq_sum_ones]
      exact sum_le_sum fun k _ => by rw [natDegree_X_sub_C]
    refine (isExactFace_cyclicPts_of_poly hdeg (fun v => ?_) (fun v => ?_) hne ⟨j₀, hj₀⟩)
      |>.mem_boundaryCx hne
    · by_cases hv : v ∈ σ
      · exact (hzero v hv).ge
      · exact (hpos v hv).le
    · refine ⟨fun h0 => ?_, hzero v⟩
      by_contra hv
      exact (hpos v hv).ne' h0

end TopComb.Polytope
