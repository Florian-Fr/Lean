module

public import TopComb.Index.Products.RamosDegreeComparison
public import TopComb.Obstruction.LocalIndex
public import StiefelBU.Products
public import StiefelBU.Stiefel

@[expose] public section

/-!
# The degree invariant for products of spheres

The boundary-degree statements in Section 2 of arXiv:1902.00935, together with the degree
forms of its recursion, examples and Stiefel criterion. A linear identification `L` writes
the target in the coordinates of the product of hemispheres; its choice does not affect
degree parity. Zero-dimensional sphere factors are allowed.
-/

noncomputable section

open Set Metric Finset TauCeti TopComb TopComb.Products

namespace StiefelBU

private theorem dimension_of_targetEquiv {k N : ℕ} {n : Fin k → ℕ}
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n) : N = ∑ i, n i := by
  simpa only [finrank_euclideanSpace_fin, finrank_degreeSpace] using L.toLinearEquiv.finrank_eq

/-- Lemma 2.1 of arXiv:1902.00935: Brouwer degree on a ball is the degree of the normalized
boundary map. The statement uses any finite-dimensional real normed space of positive dimension. -/
theorem lemma_2_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (f : E → E) {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall (0 : E) R))
    (hne : ∀ x ∈ sphere (0 : E) R, f x ≠ 0) :
    brouwerDegree f (ball 0 R) 0 =
      (normalizedBoundaryMap f hR (hf.mono sphere_subset_closedBall) hne).sphereDegree :=
  brouwerDegree_ball_eq_normalizedBoundaryDegree f hR hf hne

/-- Lemma 2.1 of arXiv:1902.00935 for the product of upper hemispheres. -/
theorem lemma_2_1_B {k N : ℕ} (n : Fin k → ℕ) [Nontrivial (DegreeSpace n)]
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N)) (hF : Continuous F)
    (hne : ∀ x ∈ boundaryBset n, F x ≠ 0) :
    brouwerDegree (degreeMap n L F) (ball 0 1) 0 =
      (boundaryDegreeMap n L F hF hne).sphereDegree :=
  brouwerDegree_chartB_eq_sphereDegree n L F hF hne

/-- Lemma 2.1 of arXiv:1902.00935 on a ball: the normalized boundary degree is the sum
of local degrees at the finitely many zeros. No regularity of the zeros is assumed. -/
theorem lemma_2_1_localDegrees {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (f : E → E) {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall (0 : E) R))
    (hne : ∀ x ∈ sphere (0 : E) R, f x ≠ 0)
    (hfin : {x ∈ closedBall (0 : E) R | f x = 0}.Finite) :
    (normalizedBoundaryMap f hR (hf.mono sphere_subset_closedBall) hne).sphereDegree =
      ∑ x ∈ hfin.toFinset,
        brouwerLocalIndex (Ω := ball (0 : E) R) isOpen_ball
          (hf.mono ball_subset_closedBall) x := by
  have hz : {x ∈ closedBall (0 : E) R | f x = 0} = {x ∈ ball (0 : E) R | f x = 0} := by
    ext x
    constructor
    · rintro ⟨hx, hzero⟩
      refine ⟨mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx) ?_),
        hzero⟩
      exact fun he => hne x (mem_sphere_zero_iff_norm.mpr he) hzero
    · rintro ⟨hx, hzero⟩
      exact ⟨ball_subset_closedBall hx, hzero⟩
  have hfin' : {x ∈ ball (0 : E) R | f x = 0}.Finite := hz ▸ hfin
  have hs : hfin.toFinset = hfin'.toFinset := by
    ext x
    simpa only [Finite.mem_toFinset] using Set.ext_iff.mp hz x
  rw [hs, ← lemma_2_1 f hR hf hne]
  exact brouwerDegree_eq_sum_localIndex isOpen_ball (hf.mono ball_subset_closedBall) hfin'

/-- Lemma 2.1 of arXiv:1902.00935 for the closed product of upper hemispheres: the
normalized boundary degree is the sum of local degrees at its finitely many zeros. -/
theorem lemma_2_1_B_localDegrees {k N : ℕ} (n : Fin k → ℕ)
    [Nontrivial (DegreeSpace n)]
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N)) (hF : Continuous F)
    (hne : ∀ x ∈ boundaryBset n, F x ≠ 0)
    (hfin : {x ∈ closedBset n | F x = 0}.Finite) :
    (boundaryDegreeMap n L F hF hne).sphereDegree =
      ∑ x ∈ hfin.toFinset,
        brouwerLocalIndex (Ω := ball (0 : DegreeSpace n) 1) isOpen_ball
          (continuous_degreeMap n L hF).continuousOn
          (projectionB n x) := by
  have hc := zeros_closedBset_eq_Bset n F hne
  have hz : {w ∈ ball (0 : DegreeSpace n) 1 | degreeMap n L F w = 0} =
      {w ∈ ball (0 : DegreeSpace n) 1 | F (chartB n w) = 0} := by
    ext w
    simp [degreeMap]
  have hfinW : {w ∈ ball (0 : DegreeSpace n) 1 | degreeMap n L F w = 0}.Finite := by
    rw [hz]
    exact (chartB_bijOn_zeros n F).finite_iff_finite.mpr (hc ▸ hfin)
  rw [← lemma_2_1_B n L F hF hne,
    brouwerDegree_eq_sum_localIndex isOpen_ball (continuous_degreeMap n L hF).continuousOn hfinW]
  refine sum_bij (fun w _ => chartB n w) ?_ ?_ ?_ ?_
  · intro w hw
    rw [Finite.mem_toFinset] at hw ⊢
    exact ⟨chartB_mem_closedBset n w, L.map_eq_zero_iff.mp hw.2⟩
  · intro w hw v hv h
    rw [Finite.mem_toFinset] at hw hv
    have hp := congrArg (projectionB n) h
    rwa [projectionB_chartB n (mem_ball_zero_iff.mp hw.1).le,
      projectionB_chartB n (mem_ball_zero_iff.mp hv.1).le] at hp
  · intro x hx
    rw [Finite.mem_toFinset] at hx
    have hxo : x ∈ Bset n := ((Set.ext_iff.mp hc x).mp hx).1
    refine ⟨projectionB n x, ?_, chartB_projectionB n hx.1⟩
    rw [Finite.mem_toFinset]
    refine ⟨mem_ball_zero_iff.mpr ((projectionB_norm_lt_iff n hx.1).mpr hxo), ?_⟩
    change L (F (chartB n (projectionB n x))) = 0
    rw [chartB_projectionB n hx.1, hx.2, map_zero]
  · intro w hw
    rw [Finite.mem_toFinset] at hw
    rw [projectionB_chartB n (mem_ball_zero_iff.mp hw.1).le]

/-- Lemma 2.3 of arXiv:1902.00935: the degree parity is independent of the admissible map. -/
theorem lemma_2_3 {k N : ℕ} (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F G : SphereProduct n → EuclideanSpace ℝ (Fin N)) (hN : N = ∑ i, n i)
    (hF : IsAdmissible n χ F) (hG : IsAdmissible n χ G) :
    degParity n L F = degParity n L G := by
  rw [degParity_eq_ramosParity n χ L F hN hF, degParity_eq_ramosParity n χ L G hN hG]

/-- Lemma 2.4, first sentence, of arXiv:1902.00935. A map which is a local homeomorphism
at each of its finitely many zeros has degree parity one exactly when their number is odd. -/
theorem lemma_2_4_odd_iff {k N : ℕ} (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k))
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N)) (hF : IsAdmissible n χ F)
    (hfin : {x ∈ closedBset n | F x = 0}.Finite)
    (hloc : IsLocalHomeomorphOn (degreeMap n L F)
      {w ∈ ball (0 : DegreeSpace n) 1 | F (chartB n w) = 0}) :
    degParity n L F = 1 ↔ Odd {x ∈ closedBset n | F x = 0}.ncard := by
  have heq := zeros_closedBset_eq_Bset n F hF.boundary_ne
  rw [heq] at hfin ⊢
  exact degParity_eq_one_iff_odd_zeros n L F hF.continuous hfin hloc

/-- The degree and coefficient forms of the invariant in Section 2 of arXiv:1902.00935 agree. -/
theorem degree_eq_coefficient {k N : ℕ} (n : Fin k → ℕ) (χ : Fin N → Finset (Fin k))
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N)) (hF : IsAdmissible n χ F) :
    degParity n L F = ramosParity n χ :=
  degParity_eq_ramosParity n χ L F (dimension_of_targetEquiv L) hF

/-- Theorem 2.5 of arXiv:1902.00935 for degree parity. The maps on the smaller products
may be any admissible maps. Terms with zero sphere dimension contribute zero. -/
theorem theorem_2_5_degree {k N : ℕ} (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) (c : Finset (Fin k))
    (L : EuclideanSpace ℝ (Fin (N + 1)) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin (N + 1)))
    (hF : IsAdmissible n (Fin.snoc χ c) F)
    (Lr : ∀ i, n i ≠ 0 → EuclideanSpace ℝ (Fin N) ≃L[ℝ]
      DegreeSpace (Function.update n i (n i - 1)))
    (G : ∀ i, n i ≠ 0 → SphereProduct (Function.update n i (n i - 1)) →
      EuclideanSpace ℝ (Fin N))
    (hG : ∀ i hi, IsAdmissible (Function.update n i (n i - 1)) χ (G i hi)) :
    degParity n L F = ∑ i ∈ c, if hi : n i = 0 then 0 else
      degParity (Function.update n i (n i - 1)) (Lr i hi) (G i hi) := by
  classical
  rw [degree_eq_coefficient n (Fin.snoc χ c) L F hF, theorem_2_5, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : n i = 0
  · simp [hi]
  · rw [ite_eq_left hi, dite_eq_right hi]
    exact (degree_eq_coefficient (Function.update n i (n i - 1)) χ (Lr i hi) (G i hi)
        (hG i hi)).symm

/-- Remark 2.6 of arXiv:1902.00935: a zero-dimensional final factor is removed by
restricting characters, for the degree invariant. -/
theorem remark_2_6_zero_degree {k N : ℕ} (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin (k + 1)))
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace (Fin.snoc n 0))
    (Lr : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct (Fin.snoc n 0) → EuclideanSpace ℝ (Fin N))
    (G : SphereProduct n → EuclideanSpace ℝ (Fin N))
    (hF : IsAdmissible (Fin.snoc n 0) χ F)
    (hG : IsAdmissible n (fun j => restrictCharacter (χ j)) G) :
    degParity (Fin.snoc n 0) L F = degParity n Lr G := by
  rw [degree_eq_coefficient _ χ L F hF, degree_eq_coefficient _ _ Lr G hG]
  exact remark_2_6_zero n χ

/-- The one-dimensional generator has degree parity one, as in Remark 2.6 of
arXiv:1902.00935. -/
theorem remark_2_6_one_degree
    (L : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] DegreeSpace (fun _ : Fin 1 => 1))
    (F : SphereProduct (fun _ : Fin 1 => 1) → EuclideanSpace ℝ (Fin 1))
    (hF : IsAdmissible (fun _ : Fin 1 => 1) (fun _ : Fin 1 => {0}) F) :
    degParity (fun _ : Fin 1 => 1) L F = 1 := by
  rw [degree_eq_coefficient _ _ L F hF]
  exact remark_2_6_one

/-- Equation (2) in Remark 2.7 of arXiv:1902.00935 for the degree invariant. -/
theorem remark_2_7_eq_degree {k N : ℕ} (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) (i : Fin k) (hi : 0 < n i)
    (L : EuclideanSpace ℝ (Fin (N + 1)) ≃L[ℝ] DegreeSpace n)
    (Lr : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace (Function.update n i (n i - 1)))
    (F : SphereProduct n → EuclideanSpace ℝ (Fin (N + 1)))
    (G : SphereProduct (Function.update n i (n i - 1)) → EuclideanSpace ℝ (Fin N))
    (hF : IsAdmissible n (Fin.snoc χ {i}) F)
    (hG : IsAdmissible (Function.update n i (n i - 1)) χ G) :
    degParity n L F = degParity (Function.update n i (n i - 1)) Lr G := by
  rw [degree_eq_coefficient _ _ L F hF, degree_eq_coefficient _ _ Lr G hG]
  exact remark_2_7_eq n χ i hi

/-- Equation (2) in Remark 2.7 of arXiv:1902.00935 at a zero sphere dimension. -/
theorem remark_2_7_zero_degree {k N : ℕ} (n : Fin k → ℕ)
    (χ : Fin N → Finset (Fin k)) (i : Fin k) (hi : n i = 0)
    (L : EuclideanSpace ℝ (Fin (N + 1)) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin (N + 1)))
    (hF : IsAdmissible n (Fin.snoc χ {i}) F) : degParity n L F = 0 := by
  rw [degree_eq_coefficient _ _ L F hF]
  exact remark_2_7_zero n χ i hi

/-- The singleton-character degree value in Remark 2.7 of arXiv:1902.00935. -/
theorem remark_2_7_one_degree {k N : ℕ} (n : Fin k → ℕ)
    (e : Fin N ≃ Σ i : Fin k, Fin (n i))
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace n)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin N))
    (hF : IsAdmissible n (fun j => {(e j).1}) F) : degParity n L F = 1 := by
  rw [degree_eq_coefficient _ _ L F hF]
  have he := ramosParity_reindex n
    (fun p : Σ i : Fin k, Fin (n i) => ({p.1} : Finset (Fin k))) e
  exact he.trans (remark_2_7_one n)

/-- Equation (3) in Remark 2.8 of arXiv:1902.00935 for degree parity. -/
theorem remark_2_8_rec_degree {N : ℕ} (p q : ℕ) (χ : Fin N → Finset (Fin 2))
    (L : EuclideanSpace ℝ (Fin (N + 1)) ≃L[ℝ] DegreeSpace ![p, q])
    (F : SphereProduct ![p, q] → EuclideanSpace ℝ (Fin (N + 1)))
    (hF : IsAdmissible ![p, q] (Fin.snoc χ univ) F)
    (Lp : p ≠ 0 → EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace ![p - 1, q])
    (Lq : q ≠ 0 → EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace ![p, q - 1])
    (Gp : p ≠ 0 → SphereProduct ![p - 1, q] → EuclideanSpace ℝ (Fin N))
    (Gq : q ≠ 0 → SphereProduct ![p, q - 1] → EuclideanSpace ℝ (Fin N))
    (hp : ∀ h, IsAdmissible ![p - 1, q] χ (Gp h))
    (hq : ∀ h, IsAdmissible ![p, q - 1] χ (Gq h)) :
    degParity ![p, q] L F =
      (if h : p = 0 then 0 else degParity ![p - 1, q] (Lp h) (Gp h)) +
      (if h : q = 0 then 0 else degParity ![p, q - 1] (Lq h) (Gq h)) := by
  rw [degree_eq_coefficient _ _ L F hF, remark_2_8_rec]
  congr 1
  · split_ifs with h
    · rfl
    · exact (degree_eq_coefficient _ _ (Lp h) (Gp h) (hp h)).symm
  · split_ifs with h
    · rfl
    · exact (degree_eq_coefficient _ _ (Lq h) (Gq h) (hq h)).symm

/-- The binomial degree formula in Remark 2.8 of arXiv:1902.00935. -/
theorem remark_2_8_binomial_degree (p q : ℕ)
    (L : EuclideanSpace ℝ (Fin (p + q)) ≃L[ℝ] DegreeSpace ![p, q])
    (F : SphereProduct ![p, q] → EuclideanSpace ℝ (Fin (p + q)))
    (hF : IsAdmissible ![p, q] (fun _ => univ) F) :
    degParity ![p, q] L F = ((p + q).choose p : ZMod 2) := by
  rw [degree_eq_coefficient _ _ L F hF]
  exact remark_2_8_binomial p q

/-- The degree parity in Remark 2.8 of arXiv:1902.00935 is one exactly for an odd binomial
coefficient, equivalently for disjoint nonzero binary digits. -/
theorem remark_2_8_degree (p q : ℕ)
    (L : EuclideanSpace ℝ (Fin (p + q)) ≃L[ℝ] DegreeSpace ![p, q])
    (F : SphereProduct ![p, q] → EuclideanSpace ℝ (Fin (p + q)))
    (hF : IsAdmissible ![p, q] (fun _ => univ) F) :
    (degParity ![p, q] L F = 1 ↔ Odd ((p + q).choose p)) ∧
      (Odd ((p + q).choose p) ↔ DisjointBits p q) := by
  rw [degree_eq_coefficient _ _ L F hF]
  exact remark_2_8 p q

/-- The Mani-Levitska–Vrećica–Živaljević degree value in Remark 2.9 of arXiv:1902.00935. -/
theorem remark_2_9_degree (t : ℕ)
    (L : EuclideanSpace ℝ
      (Fin ((2 ^ (t + 1) - 1) + (2 ^ (t + 1) - 1) + (2 ^ (t + 1) - 1))) ≃L[ℝ]
      DegreeSpace ![3 * 2 ^ t - 1, 3 * 2 ^ t - 2])
    (F : SphereProduct ![3 * 2 ^ t - 1, 3 * 2 ^ t - 2] → EuclideanSpace ℝ
      (Fin ((2 ^ (t + 1) - 1) + (2 ^ (t + 1) - 1) + (2 ^ (t + 1) - 1))))
    (hF : IsAdmissible ![3 * 2 ^ t - 1, 3 * 2 ^ t - 2]
      (twoChars (2 ^ (t + 1) - 1) (2 ^ (t + 1) - 1) (2 ^ (t + 1) - 1)) F) :
    degParity ![3 * 2 ^ t - 1, 3 * 2 ^ t - 2] L F = 1 := by
  rw [degree_eq_coefficient _ _ L F hF]
  exact remark_2_9 t

/-- Lemma 3.2 of arXiv:1902.00935 for the degree invariant. -/
theorem lemma_3_2_degree {k N : ℕ} (e : Fin N ≃ PairIndex k)
    (L : EuclideanSpace ℝ (Fin N) ≃L[ℝ] DegreeSpace (fun i : Fin k => k - (i + 1)))
    (F : SphereProduct (fun i : Fin k => k - (i + 1)) → EuclideanSpace ℝ (Fin N))
    (hF : IsAdmissible (fun i : Fin k => k - (i + 1)) (pairChars k ∘ e) F) :
    degParity (fun i : Fin k => k - (i + 1)) L F = 1 := by
  rw [degree_eq_coefficient _ _ L F hF, ramosParity_reindex]
  exact lemma_3_2 k

/-- Theorem 3.3 of arXiv:1902.00935 with the parity premise expressed by an admissible
representative of the printed degree invariant. -/
theorem theorem_3_3_degree {k m N M : ℕ} (hk : k ≤ m + 1)
    (hdim : N + k.choose 2 = k * m) (χ : Fin N → Finset (Fin k))
    (e : Fin M ≃ Fin N ⊕ PairIndex k)
    (L : EuclideanSpace ℝ (Fin M) ≃L[ℝ] DegreeSpace (fun _ : Fin k => m))
    (G : SphereProduct (fun _ : Fin k => m) → EuclideanSpace ℝ (Fin M))
    (hG : IsAdmissible (fun _ : Fin k => m) (Sum.elim χ (pairChars k) ∘ e) G)
    (hr : degParity (fun _ : Fin k => m) L G = 1)
    (F : Z2.Stiefel k (m + 1) → Fin N → ℝ) (hF : Continuous F)
    (heq : ∀ f i j, F (f.negAt i) j = (if i ∈ χ j then -1 else 1) * F f j) :
    ∃ f, F f = 0 := by
  apply theorem_3_3 hk hdim χ ?_ F hF heq
  rwa [degree_eq_coefficient _ _ L G hG, ramosParity_reindex] at hr

end StiefelBU
