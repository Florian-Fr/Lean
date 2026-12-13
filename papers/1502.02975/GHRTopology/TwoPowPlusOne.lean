module

public import TopComb.MassPartition.Masses
public import TopComb.MassPartition.Reductions
public import TopComb.MassPartition.MomentCurve.SliceZeros
public import TopComb.MassPartition.MomentCurve.Standard
public import Mathlib.Data.Nat.Multiplicity

@[expose] public section

/-!
# Section 5: `Δ(2^t + 1, 2) = 3·2^{t−1} + 2`

Section 5 of arXiv:1502.02975. The paper proves Theorem 5.1 by degrees of maps on
`S^{d−1} × S^{d−1}` (Lemma 5.2, the theorem of Kushkuley and Balanov (Theorem 5.3), Corollary 5.4,
Lemmas 5.5–5.7). Here it is the library's `massDelta_two_pow_add_one`, which rests on the `D₄`
theorem of the library (`TopComb.Dihedral`), a different argument.

* `theorem_5_1`: `Δ(2^t + 1, 2) = 3·2^{t−1} + 2` for `t ≥ 2`;
* `remark_5_1`: `Δ(2^t, 2) ≤ 3·2^{t−1} + 1` for `t ≥ 2` (the remark after Theorem 5.1; the library
  gives the exact value `3·2^{t−1}`, `remark_5_1_exact`);
* `lemma_5_7`: Kummer's theorem, in the form "the largest `e` with `p^e ∣ C(n, m)` is the number of
  carries when `m` and `n − m` are added in base `p`";
* `not_eight_dvd_two_mul_choose`: `2·C(2^t + 1, 2^{t−1})` is not divisible by `8` for `t ≥ 2`, the
  arithmetic fact used in the proof of Theorem 5.1;
* `lemma_5_5`: for `2d = 3j + 1` the `j` masses of the standard configuration (`stdMass d j`, on
  the arcs `γ([2, 3]), …, γ([2j, 2j+1])` of the moment curve) have exactly `C(j, (j−1)/2)`
  equipartitions by pairs `(H₁, H₂)` of unoriented hyperplanes with `H₂` through the origin (from
  the library's classification `roots_eq_cutSet` of the equipartitioning polynomials and its
  converse `measureReal_refRegion_cutSet`).
-/

noncomputable section

open Finset TopComb.MassPartition

namespace GHRTopology

/-- **Theorem 5.1** of arXiv:1502.02975: `Δ(2^t + 1, 2) = 3·2^{t−1} + 2` for `t ≥ 2`. -/
theorem theorem_5_1 {t : ℕ} (ht : 2 ≤ t) : massDelta (2 ^ t + 1) 2 = 3 * 2 ^ (t - 1) + 2 := by
  rw [massDelta_two_pow_add_one, ramosBound_two]
  have hp : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
  omega

/-- The exact value `Δ(2^t, 2) = 3·2^{t−1}` for `t ≥ 1` (the library's `massDelta_two_pow`). -/
theorem remark_5_1_exact {t : ℕ} (ht : 1 ≤ t) : massDelta (2 ^ t) 2 = 3 * 2 ^ (t - 1) := by
  rw [massDelta_two_pow, ramosBound_two]
  have hp : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
  omega

/-- The remark after Theorem 5.1 of arXiv:1502.02975: `Δ(2^t, 2) ≤ 3·2^{t−1} + 1` for `t ≥ 2`. The
paper derives it from Theorem 5.1 and Matschke's reduction (3.2); here it follows from the exact
value `remark_5_1_exact`. -/
theorem remark_5_1 {t : ℕ} (ht : 2 ≤ t) : massDelta (2 ^ t) 2 ≤ 3 * 2 ^ (t - 1) + 1 := by
  rw [remark_5_1_exact (by omega)]
  omega

/-- The number of carries when `a` and `b` are added in base `p`: the number of digit positions
`i ≥ 1` receiving a carry, that is, with `p^i ≤ (a mod p^i) + (b mod p^i)`. -/
def carries (p a b : ℕ) : ℕ :=
  #{i ∈ Ico 1 (Nat.log p (a + b) + 1) | p ^ i ≤ a % p ^ i + b % p ^ i}

/-- **Lemma 5.7** of arXiv:1502.02975 (Kummer): for a prime `p` and `m ≤ n`, `p^e` divides
`C(n, m)` exactly when `e` is at most the number of carries when `m` and `n − m` are added in
base `p`. -/
theorem lemma_5_7 {p n m : ℕ} (hp : p.Prime) (hmn : m ≤ n) (e : ℕ) :
    p ^ e ∣ n.choose m ↔ e ≤ carries p m (n - m) := by
  rw [pow_dvd_iff_le_emultiplicity, hp.emultiplicity_choose hmn
    (b := Nat.log p (m + (n - m)) + 1) (by rw [Nat.add_sub_cancel' hmn]; omega)]
  exact Nat.cast_le

/-- Adding `2^{t−1}` and `2^{t−1} + 1` in base `2` has exactly one carry, for `t ≥ 2`. -/
theorem carries_two_pow {t : ℕ} (ht : 2 ≤ t) : carries 2 (2 ^ (t - 1)) (2 ^ (t - 1) + 1) = 1 := by
  have hp : 2 ^ (t - 1) + (2 ^ (t - 1) + 1) = 2 ^ t + 1 := by
    have : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hlog : Nat.log 2 (2 ^ t + 1) = t := by
    refine Nat.log_eq_of_pow_le_of_lt_pow (by omega) ?_
    have : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
    have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    omega
  unfold carries
  rw [hp, hlog, card_eq_one]
  refine ⟨t, ?_⟩
  ext i
  simp only [mem_filter, mem_Ico, mem_singleton]
  constructor
  · rintro ⟨⟨hi1, hit⟩, h⟩
    by_contra hne
    have hi : i ≤ t - 1 := by omega
    have h0 : 2 ^ (t - 1) % 2 ^ i = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hi)
    have h2 : 2 ≤ 2 ^ i := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi1
    have h1 : (2 ^ (t - 1) + 1) % 2 ^ i = 1 := by
      rw [Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro hi
    rw [hi]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hlt : 2 ^ (t - 1) < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
    have h3 : 2 ^ 1 ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
    omega

/-- `C(2^t + 1, 2^{t−1})` is divisible by `2` but not by `4`, for `t ≥ 2` (Lemma 5.7). -/
theorem two_dvd_choose_and_not_four_dvd {t : ℕ} (ht : 2 ≤ t) :
    2 ∣ (2 ^ t + 1).choose (2 ^ (t - 1)) ∧ ¬ 4 ∣ (2 ^ t + 1).choose (2 ^ (t - 1)) := by
  have hle : 2 ^ (t - 1) ≤ 2 ^ t + 1 := by
    have : 2 ^ (t - 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsub : 2 ^ t + 1 - 2 ^ (t - 1) = 2 ^ (t - 1) + 1 := by
    have : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h := lemma_5_7 Nat.prime_two hle
  rw [hsub, carries_two_pow ht] at h
  exact ⟨by simpa using (h 1).mpr le_rfl, fun h4 => by
    have := (h 2).mp (by simpa using h4)
    omega⟩

/-- `2·C(2^t + 1, 2^{t−1})` is not divisible by `8` for `t ≥ 2`: the arithmetic step of the proof
of Theorem 5.1 of arXiv:1502.02975 (with `j = 2^t + 1`, `(j − 1)/2 = 2^{t−1}`). -/
theorem not_eight_dvd_two_mul_choose {t : ℕ} (ht : 2 ≤ t) :
    ¬ 8 ∣ 2 * (2 ^ t + 1).choose (2 ^ (t - 1)) := by
  have := (two_dvd_choose_and_not_four_dvd ht).2
  omega

/-! ### Lemma 5.5 -/

section LemmaFiveFive

open MeasureTheory Polynomial TopComb.Products

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The (unoriented) affine hyperplane `⟪u, y⟫ = a`. -/
def hyperplane {d : ℕ} (u : E d) (a : ℝ) : Set (E d) := {y | ⟪u, y⟫ = a}

/-- The pairs `(H₁, H₂)` of unoriented affine hyperplanes, `H₂` through the origin, that equipart
the `j` masses `stdMass d j` of the standard configuration on `γ([2, 3]), …, γ([2j, 2j+1])` (the
mass of index `l : Fin j` lies on `γ([2l + 2, 2l + 3])`). -/
def unorientedPairsThroughOrigin (d j : ℕ) : Set (Set (E d) × Set (E d)) :=
  {H | (0 : E d) ∈ H.2 ∧ ∃ (u : Fin 2 → E d) (a : Fin 2 → ℝ),
    H = (hyperplane (u 0) (a 0), hyperplane (u 1) (a 1)) ∧
      ∀ l : Fin j, IsEquipartitionK (stdMass d j l) u a}

/-- The measure of an orthant of a mass of the standard configuration is the length of the
corresponding region of the parameter interval. -/
theorem stdMass_affineOrthant {d j : ℕ} (u : Fin 2 → E d) (a : Fin 2 → ℝ) (l : Fin j)
    (β : Fin 2 → ZMod 2) :
    stdMass d j l (affineOrthant u a β) = volume (refRegion (stdLo j) (stdHi j)
      (curvePoly (u 0) (a 0)) (curvePoly (u 1) (a 1)) l β) := by
  rw [stdMass, Measure.map_apply (continuous_momentCurve d).measurable
      (measurableSet_affineOrthant u a β),
    ← Measure.restrict_congr_set Ioo_ae_eq_Icc, Measure.restrict_apply' measurableSet_Ioo]
  set A : Set ℝ := {t | 0 < walshSign (β 0) * (curvePoly (u 0) (a 0)).eval t ∧
    0 < walshSign (β 1) * (curvePoly (u 1) (a 1)).eval t}
  have hpre : momentCurve d ⁻¹' affineOrthant u a β = A := by
    ext t
    simp [A, affineOrthant, Fin.forall_fin_two, eval_curvePoly]
  have hreg : refRegion (stdLo j) (stdHi j) (curvePoly (u 0) (a 0)) (curvePoly (u 1) (a 1)) l β =
      A ∩ Set.Ioo (stdLo j l) (stdHi j l) := by
    ext t
    simp only [refRegion, A, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [hpre, hreg]

theorem refRegion_std_lt_top {j : ℕ} (P Q : ℝ[X]) (l : Fin j) (β : Fin 2 → ZMod 2) :
    volume (refRegion (stdLo j) (stdHi j) P Q l β) < ⊤ :=
  (measure_mono (μ := volume) (t := Set.Ioo (stdLo j l) (stdHi j l))
    fun _ (ht : _ ∈ refRegion _ _ _ _ _ _) => ht.1).trans_lt
    measure_Ioo_lt_top

/-- An equipartition of the masses of the standard configuration is a pair of polynomials
equiparting each parameter interval. -/
theorem isEquipartitionK_stdMass_iff {d j : ℕ} {u : Fin 2 → E d} {a : Fin 2 → ℝ}
    (hu : ∀ i, u i ≠ 0) :
    (∀ l : Fin j, IsEquipartitionK (stdMass d j l) u a) ↔
      ∀ l β, volume.real (refRegion (stdLo j) (stdHi j)
        (curvePoly (u 0) (a 0)) (curvePoly (u 1) (a 1)) l β) = 1 / 4 := by
  have hP := curvePoly_ne_zero (a := a 0) (Or.inl (hu 0))
  have hQ := curvePoly_ne_zero (a := a 1) (Or.inl (hu 1))
  constructor
  · intro h l β
    have heq : ∀ γ, volume.real (refRegion (stdLo j) (stdHi j)
        (curvePoly (u 0) (a 0)) (curvePoly (u 1) (a 1)) l γ) = volume.real (refRegion (stdLo j)
        (stdHi j) (curvePoly (u 0) (a 0)) (curvePoly (u 1) (a 1)) l β) := fun γ => by
      simp only [measureReal_def, ← stdMass_affineOrthant, (h l).2 γ β]
    have hsum := sum_measureReal_refRegion (stdLo j) (stdHi j) hP hQ l ((intervals_std j).lt l)
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul, stdLo, stdHi] at hsum
    norm_num at hsum
    linarith
  · intro h l
    refine ⟨hu, fun β γ => ?_⟩
    rw [stdMass_affineOrthant, stdMass_affineOrthant, ← ofReal_measureReal
      (refRegion_std_lt_top _ _ l β).ne, ← ofReal_measureReal (refRegion_std_lt_top _ _ l γ).ne,
      h, h]

/-- The normal `(R₁, …, R_d)` of the hyperplane of a polynomial `R = ∑ Rᵢ Xⁱ` of degree `≤ d`. -/
def polyNormal (d : ℕ) (R : ℝ[X]) : E d := WithLp.toLp 2 fun i : Fin d => R.coeff (i + 1)

/-- The offset `−R₀` of the hyperplane of a polynomial `R = ∑ Rᵢ Xⁱ`. -/
def polyOffset (R : ℝ[X]) : ℝ := -R.coeff 0

theorem curvePoly_polyNormal {d : ℕ} {R : ℝ[X]} (hR : R.natDegree ≤ d) :
    curvePoly (polyNormal d R) (polyOffset R) = R := by
  ext n
  rcases n with _ | n
  · simp [coeff_curvePoly_zero, polyOffset]
  · by_cases hn : n < d
    · have := coeff_curvePoly_succ (polyNormal d R) (polyOffset R) ⟨n, hn⟩
      simpa [polyNormal] using this
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_curvePoly_le _ _) (by omega)),
        coeff_eq_zero_of_natDegree_lt (by omega)]

theorem polyNormal_ne_zero {d : ℕ} {R : ℝ[X]} (h1 : 1 ≤ R.natDegree) (hR : R.natDegree ≤ d) :
    polyNormal d R ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ : ∃ n, R.natDegree = n + 1 := ⟨R.natDegree - 1, by omega⟩
  have hc : R.coeff R.natDegree = 0 := by
    have := congrArg (fun v : E d => v ⟨n, by omega⟩) h
    simp only [polyNormal, PiLp.toLp_apply, PiLp.zero_apply] at this
    rw [hn]
    exact this
  have h0 : R = 0 := leadingCoeff_eq_zero.mp hc
  rw [h0, natDegree_zero] at h1
  omega

theorem hyperplane_eq_of_curvePoly {d : ℕ} {u u' : E d} {a a' c : ℝ} (hc : c ≠ 0)
    (h : curvePoly u a = C c * curvePoly u' a') : hyperplane u a = hyperplane u' a' := by
  have hu : u = c • u' := by
    ext i
    have := congrArg (fun P : ℝ[X] => P.coeff (i + 1)) h
    simpa [coeff_C_mul, coeff_curvePoly_succ] using this
  have ha : a = c * a' := by
    have := congrArg (fun P : ℝ[X] => P.coeff 0) h
    simp only [coeff_C_mul, coeff_curvePoly_zero] at this
    linarith
  ext y
  simp only [hyperplane, Set.mem_ofPred_eq, hu, ha, real_inner_smul_left]
  exact mul_right_inj' hc

theorem momentCurve_mem_hyperplane {d : ℕ} (u : E d) (a t : ℝ) :
    momentCurve d t ∈ hyperplane u a ↔ (curvePoly u a).eval t = 0 := by
  simp [hyperplane, eval_curvePoly, sub_eq_zero]

/-- The pair of hyperplanes of the cut sets of `Sᶜ` and `S`: `H₁` with polynomial
`rootPoly (cutSet Sᶜ)`, `H₂` with polynomial `X · rootPoly (cutSet S)`. -/
def pairOf (d j : ℕ) (S : Finset (Fin j)) : Set (E d) × Set (E d) :=
  (hyperplane (polyNormal d (rootPoly (cutSet (stdLo j) (stdHi j) Sᶜ)))
      (polyOffset (rootPoly (cutSet (stdLo j) (stdHi j) Sᶜ))),
    hyperplane (polyNormal d (X * rootPoly (cutSet (stdLo j) (stdHi j) S)))
      (polyOffset (X * rootPoly (cutSet (stdLo j) (stdHi j) S))))

section Count

variable {d j : ℕ}

theorem card_cutSet_compl_std (hd : 2 * d = 3 * j + 1) {S : Finset (Fin j)}
    (hS : 2 * S.card = j + 1) : (cutSet (stdLo j) (stdHi j) Sᶜ).card = d := by
  rw [(intervals_std j).card_cutSet, compl_compl, card_compl, Fintype.card_fin]
  have := S.card_le_univ
  rw [Fintype.card_fin] at this
  omega

theorem card_cutSet_std (hd : 2 * d = 3 * j + 1) {S : Finset (Fin j)}
    (hS : 2 * S.card = j + 1) : (cutSet (stdLo j) (stdHi j) S).card + 1 = d := by
  rw [(intervals_std j).card_cutSet, card_compl, Fintype.card_fin]
  have := S.card_le_univ
  rw [Fintype.card_fin] at this
  omega

theorem natDegree_rootPoly_compl_std (hd : 2 * d = 3 * j + 1) {S : Finset (Fin j)}
    (hS : 2 * S.card = j + 1) : (rootPoly (cutSet (stdLo j) (stdHi j) Sᶜ)).natDegree = d := by
  rw [natDegree_rootPoly, card_cutSet_compl_std hd hS]

theorem natDegree_X_mul_rootPoly_std (hd : 2 * d = 3 * j + 1) {S : Finset (Fin j)}
    (hS : 2 * S.card = j + 1) : (X * rootPoly (cutSet (stdLo j) (stdHi j) S)).natDegree = d := by
  rw [natDegree_X_mul (rootPoly_ne_zero _), natDegree_rootPoly, card_cutSet_std hd hS]

theorem pairOf_mem (hd : 2 * d = 3 * j + 1) {S : Finset (Fin j)} (hS : 2 * S.card = j + 1) :
    pairOf d j S ∈ unorientedPairsThroughOrigin d j := by
  have h0 := natDegree_rootPoly_compl_std hd hS
  have h1 := natDegree_X_mul_rootPoly_std hd hS
  have hoff : polyOffset (X * rootPoly (cutSet (stdLo j) (stdHi j) S)) = 0 := by
    simp [polyOffset]
  refine ⟨by simpa [pairOf, hyperplane] using hoff.symm,
    ![polyNormal d (rootPoly (cutSet (stdLo j) (stdHi j) Sᶜ)),
      polyNormal d (X * rootPoly (cutSet (stdLo j) (stdHi j) S))],
    ![polyOffset (rootPoly (cutSet (stdLo j) (stdHi j) Sᶜ)),
      polyOffset (X * rootPoly (cutSet (stdLo j) (stdHi j) S))], rfl, ?_⟩
  have hu : ∀ i, ![polyNormal d (rootPoly (cutSet (stdLo j) (stdHi j) Sᶜ)),
      polyNormal d (X * rootPoly (cutSet (stdLo j) (stdHi j) S))] i ≠ 0 := by
    rw [Fin.forall_fin_two]
    exact ⟨polyNormal_ne_zero (by rw [h0]; omega) h0.le,
      polyNormal_ne_zero (by rw [h1]; omega) h1.le⟩
  rw [isEquipartitionK_stdMass_iff hu]
  intro l β
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, curvePoly_polyNormal h0.le,
    curvePoly_polyNormal h1.le]
  rw [refRegion_swap, refRegion_X_mul (stdLo_nonneg j)]
  have := measureReal_refRegion_cutSet (intervals_std j) S one_ne_zero one_ne_zero l
    (β ∘ Equiv.swap 0 1)
  simp only [map_one, one_mul] at this
  rw [this]
  simp only [stdLo, stdHi]
  ring

theorem pairOf_injOn (hd : 2 * d = 3 * j + 1) :
    Set.InjOn (pairOf d j) {S | 2 * S.card = j + 1} := by
  intro S hS S' hS' h
  have hcut : cutSet (stdLo j) (stdHi j) Sᶜ = cutSet (stdLo j) (stdHi j) S'ᶜ := by
    ext t
    have := Set.ext_iff.mp (congrArg Prod.fst h) (momentCurve d t)
    simp only [pairOf, momentCurve_mem_hyperplane,
      curvePoly_polyNormal (natDegree_rootPoly_compl_std hd hS).le,
      curvePoly_polyNormal (natDegree_rootPoly_compl_std hd hS').le,
      eval_rootPoly_eq_zero_iff] at this
    exact this
  have e := midSet_C_mul_rootPoly (intervals_std j) Sᶜ (one_ne_zero (α := ℝ))
  have e' := midSet_C_mul_rootPoly (intervals_std j) S'ᶜ (one_ne_zero (α := ℝ))
  rw [hcut, e'] at e
  exact compl_injective e.symm

theorem exists_pairOf_eq (hd : 2 * d = 3 * j + 1) {H : Set (E d) × Set (E d)}
    (hH : H ∈ unorientedPairsThroughOrigin d j) :
    ∃ S : Finset (Fin j), 2 * S.card = j + 1 ∧ pairOf d j S = H := by
  obtain ⟨h0, u, a, rfl, heq⟩ := hH
  have hj : 0 < j := by omega
  have hu : ∀ i, u i ≠ 0 := (heq ⟨0, hj⟩).1
  have ha1 : a 1 = 0 := (by simpa [hyperplane] using h0 : 0 = a 1).symm
  set R₀ := curvePoly (u 0) (a 0)
  set R₁ := curvePoly (u 1) (a 1)
  have hR₁ : R₁ = X * R₁.divX := eq_X_mul_divX (by rw [coeff_curvePoly_zero, ha1, neg_zero])
  have hP : R₁.divX ≠ 0 := fun h => curvePoly_ne_zero (u := u 1) (a := a 1) (Or.inl (hu 1))
    (by change R₁ = 0; rw [hR₁, h, mul_zero])
  have hQ : R₀ ≠ 0 := curvePoly_ne_zero (Or.inl (hu 0))
  have hreg0 := (isEquipartitionK_stdMass_iff hu).mp heq
  have hreg : ∀ l β, volume.real (refRegion (stdLo j) (stdHi j) R₁.divX R₀ l β) =
      (stdHi j l - stdLo j l) / 4 := by
    intro l β
    rw [← refRegion_X_mul (stdLo_nonneg j), ← hR₁, refRegion_swap, hreg0]
    simp only [stdLo, stdHi]
    ring
  obtain ⟨-, -, hPe, hQe, hcP, -⟩ := roots_eq_cutSet (intervals_std j) hP hQ (dP := d - 1)
    (dQ := d) (natDegree_divX_le (by
      have : R₁.natDegree ≤ d := natDegree_curvePoly_le (u 1) (a 1)
      omega))
    (natDegree_curvePoly_le _ _) (by omega) hreg
  set S := midSet (stdLo j) (stdHi j) R₁.divX
  have hS : 2 * S.card = j + 1 := by
    rw [(intervals_std j).card_cutSet, card_compl, Fintype.card_fin] at hcP
    have := S.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  refine ⟨S, hS, Prod.ext ?_ ?_⟩
  · refine (hyperplane_eq_of_curvePoly (c := R₀.leadingCoeff)
      (leadingCoeff_ne_zero.mpr hQ) ?_).symm
    rw [curvePoly_polyNormal (natDegree_rootPoly_compl_std hd hS).le]
    exact hQe
  · refine (hyperplane_eq_of_curvePoly (c := R₁.divX.leadingCoeff)
      (leadingCoeff_ne_zero.mpr hP) ?_).symm
    rw [curvePoly_polyNormal (natDegree_X_mul_rootPoly_std hd hS).le]
    change R₁ = _
    conv_lhs => rw [hR₁, hPe]
    ring

/-- **Lemma 5.5** of arXiv:1502.02975: for `2d = 3j + 1` and the `j` masses `stdMass d j` on the
arcs `γ([2, 3]), …, γ([2j, 2j+1])` of the moment curve (uniform in the curve parameter), the pairs
`(H₁, H₂)` of unoriented affine hyperplanes with `H₂` through the origin that equipart them number
`C(j, (j−1)/2)`. -/
theorem lemma_5_5 (hd : 2 * d = 3 * j + 1) :
    Nat.card (unorientedPairsThroughOrigin d j) = j.choose ((j - 1) / 2) := by
  have hT : unorientedPairsThroughOrigin d j = pairOf d j '' {S | 2 * S.card = j + 1} := by
    ext H
    constructor
    · intro h
      obtain ⟨S, hS, rfl⟩ := exists_pairOf_eq hd h
      exact ⟨S, hS, rfl⟩
    · rintro ⟨S, hS, rfl⟩
      exact pairOf_mem hd hS
  rw [hT, Nat.card_coe_set_eq, (pairOf_injOn hd).ncard_image]
  have hU : {S : Finset (Fin j) | 2 * S.card = j + 1} =
      ↑(powersetCard ((j + 1) / 2) (univ : Finset (Fin j))) := by
    ext S
    rw [mem_coe, mem_powersetCard]
    simp only [Set.mem_ofPred_eq, subset_univ, true_and]
    omega
  rw [hU, Set.ncard_coe_finset, card_powersetCard, card_univ, Fintype.card_fin,
    ← Nat.choose_symm (by omega : (j + 1) / 2 ≤ j)]
  congr 1
  omega

end Count

end LemmaFiveFive

end GHRTopology
