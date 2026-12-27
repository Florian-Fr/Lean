module

public import TopComb.Polytopes.IrrationalConfigurations
public import TopComb.Polytopes.PascalRealizations
public import TopComb.Polytopes.GaleAffineDiagrams
public import TopComb.Polytopes.RationalPolars

/-!
# A polytope without rational realizations

Let `a = (√5 - 1) / 2`, so that `a ^ 2 + a = 1`. The twelve vectors `perlesGale i` in `ℝ³` have
coordinates `m + n a` with integers `m`, `n`.

* `TopComb.Polytopes.perles_dependence`: thirteen dependences with positive coefficients, whose
  supports are the sets `perlesTriples k`.
* `TopComb.Polytopes.exists_perles`: **the vectors are a Gale diagram of the vertices of a polytope
  of dimension eight with twelve vertices.**
* `TopComb.Polytopes.exists_sq_add_eq_one_of_coordinates`: **let `K` be a field in the real numbers.
  If a polytope has a face lattice that is isomorphic to that of this polytope, and its vertices
  have coordinates in `K`, then `K` contains a root of `s ^ 2 + s = 1`.**
* `TopComb.Polytopes.not_hasRationalVertices_of_orderIso`: **so no polytope with this face lattice
  has rational vertices.**

The sets `perlesTriples k` are complements of vertex sets of faces. A polytope with vertices in
`K ^ n` has a Gale diagram over `K`, where these sets are supports of dependences again.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 6.21.
-/

@[expose] public section

open Set Convex TopComb.VectorConfiguration TopComb.OrientedMatroid Module

namespace TopComb.Polytopes

/-! ### The vectors -/

/-- The number `a = (√5 - 1) / 2`. -/
noncomputable def goldenRoot : ℝ := (√5 - 1) / 2

theorem goldenRoot_sq_add : goldenRoot ^ 2 + goldenRoot = 1 := by
  have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [goldenRoot]
  linear_combination h / 4

theorem goldenRoot_pos : 0 < goldenRoot := by
  have h : 1 < √5 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  rw [goldenRoot]
  linarith

theorem goldenRoot_lt_one : goldenRoot < 1 := by
  nlinarith [goldenRoot_sq_add, goldenRoot_pos]

/-- The real number `m + n a` of a pair of integers. -/
noncomputable def goldenEval (z : ℤ × ℤ) : ℝ := z.1 + z.2 * goldenRoot

/-- The product of `m + n a` and `m' + n' a`. -/
def goldenMul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 + z.2 * w.2, z.1 * w.2 + z.2 * w.1 - z.2 * w.2)

theorem goldenEval_mul (z w : ℤ × ℤ) :
    goldenEval (goldenMul z w) = goldenEval z * goldenEval w := by
  simp only [goldenEval, goldenMul]
  push_cast
  linear_combination (-(z.2 : ℝ) * w.2) * goldenRoot_sq_add

/-- Evaluation as a homomorphism of additive groups. -/
noncomputable def goldenEvalHom : ℤ × ℤ →+ ℝ where
  toFun := goldenEval
  map_zero' := by simp [goldenEval]
  map_add' z w := by
    simp only [goldenEval, Prod.fst_add, Prod.snd_add]
    push_cast
    ring

@[simp] theorem goldenEvalHom_apply (z : ℤ × ℤ) : goldenEvalHom z = goldenEval z := rfl

@[simp] theorem goldenEval_zero : goldenEval 0 = 0 := goldenEvalHom.map_zero

theorem goldenEval_pos {z : ℤ × ℤ} (h1 : 0 ≤ z.1) (h2 : 0 ≤ z.2) (h : z ≠ 0) :
    0 < goldenEval z := by
  have h1' : (0 : ℝ) ≤ z.1 := Int.cast_nonneg h1
  have h2' : (0 : ℝ) ≤ z.2 := Int.cast_nonneg h2
  rcases h1.eq_or_lt with h3 | h3
  · have h4 : 0 < z.2 := h2.lt_of_ne fun h' => h (Prod.ext h3.symm h'.symm)
    exact add_pos_of_nonneg_of_pos h1' (mul_pos (Int.cast_pos.2 h4) goldenRoot_pos)
  · exact add_pos_of_pos_of_nonneg (Int.cast_pos.2 h3) (mul_nonneg h2' goldenRoot_pos.le)

/-- The coordinates of the twelve vectors. -/
def perlesCoord : Fin 12 → Fin 3 → ℤ × ℤ :=
  ![![(1, 0), (-1, 0), (0, 0)], ![(1, 0), (1, 0), (0, 0)], ![(1, 0), (0, -1), (-1, 0)],
    ![(1, 0), (0, 1), (-1, 0)], ![(1, 0), (1, -2), (0, 0)], ![(1, 0), (-1, 2), (0, 0)],
    ![(1, 0), (-1, 1), (-1, 1)], ![(1, 0), (1, -1), (-1, 1)], ![(-1, 0), (1, -2), (0, 0)],
    ![(-1, 0), (1, -1), (1, -1)], ![(-1, 0), (-1, 1), (1, -1)], ![(-5, 0), (0, 0), (2, -1)]]

/-- **The vectors of the Gale diagram.** -/
noncomputable def perlesGale (i : Fin 12) (j : Fin 3) : ℝ := goldenEval (perlesCoord i j)

/-- The coefficients of the thirteen dependences. -/
def perlesCoeff : Fin 13 → Fin 12 → ℤ × ℤ :=
  ![![0, 0, 0, 0, 0, (1, 0), 0, 0, (1, 0), 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, (1, 0), 0, 0, (1, 0), 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, (1, 0), 0, 0, (1, 0), 0],
    ![(0, 1), (1, 0), 0, 0, 0, 0, 0, 0, (1, 1), 0, 0, 0],
    ![(1, 0), 0, 0, (0, 1), 0, 0, 0, 0, 0, (1, 1), 0, 0],
    ![(1, 2), 0, 0, 0, 0, 0, 0, (4, 3), 0, 0, 0, (1, 1)],
    ![0, (1, 0), (0, 1), 0, 0, 0, 0, 0, 0, 0, (1, 1), 0],
    ![0, (0, 1), 0, 0, (1, 0), 0, 0, 0, (1, 1), 0, 0, 0],
    ![0, (1, 2), 0, 0, 0, 0, (4, 3), 0, 0, 0, 0, (1, 1)],
    ![0, 0, (0, 1), 0, (1, 0), 0, 0, 0, 0, (1, 1), 0, 0],
    ![0, 0, (1, 2), 0, 0, (4, 3), 0, 0, 0, 0, 0, (1, 1)],
    ![0, 0, 0, (1, 2), (4, 3), 0, 0, 0, 0, 0, 0, (1, 1)],
    ![0, 0, 0, (0, 1), 0, (1, 0), 0, 0, 0, 0, (1, 1), 0]]

private theorem sum_goldenMul_perles :
    ∀ k j, ∑ i, goldenMul (perlesCoeff k i) (perlesCoord i j) = 0 := by decide +kernel

/-- **The dependences**: thirteen dependences of the vectors. -/
theorem perles_dependence (k : Fin 13) :
    ∑ i, goldenEval (perlesCoeff k i) • perlesGale i = 0 := by
  funext j
  rw [Finset.sum_apply, Pi.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => (goldenEval_mul _ _).symm) ?_
  exact (map_sum goldenEvalHom _ _).symm.trans (by rw [sum_goldenMul_perles, map_zero])

theorem perlesCoeff_eq_zero_iff : ∀ k i, perlesCoeff k i = 0 ↔ i ∉ perlesTriples k := by
  decide +kernel

theorem perlesCoeff_nonneg : ∀ k i, 0 ≤ (perlesCoeff k i).1 ∧ 0 ≤ (perlesCoeff k i).2 := by
  decide +kernel

theorem goldenEval_perlesCoeff_pos {k : Fin 13} {i : Fin 12} (h : i ∈ perlesTriples k) :
    0 < goldenEval (perlesCoeff k i) :=
  goldenEval_pos (perlesCoeff_nonneg k i).1 (perlesCoeff_nonneg k i).2
    fun h' => (perlesCoeff_eq_zero_iff k i).1 h' h

/-- Sums of the thirteen dependences: every union of the sets `perlesTriples k` is the support of a
dependence with positive coefficients. -/
theorem exists_pos_dependence (A : Finset (Fin 13)) :
    ∃ c : Fin 12 → ℝ, (∀ i, (∀ k ∈ A, i ∉ perlesTriples k) → c i = 0) ∧
      (∀ i, (∃ k ∈ A, i ∈ perlesTriples k) → 0 < c i) ∧ ∑ i, c i • perlesGale i = 0 := by
  refine ⟨fun i => ∑ k ∈ A, goldenEval (perlesCoeff k i), fun i hi => ?_, fun i hi => ?_, ?_⟩
  · refine Finset.sum_eq_zero fun k hk => ?_
    rw [(perlesCoeff_eq_zero_iff k i).2 (hi k hk), goldenEval_zero]
  · obtain ⟨k, hk, hik⟩ := hi
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k, hk, goldenEval_perlesCoeff_pos hik⟩
    by_cases h : i ∈ perlesTriples k
    · exact (goldenEval_perlesCoeff_pos h).le
    · rw [(perlesCoeff_eq_zero_iff k i).2 h, goldenEval_zero]
  · simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => perles_dependence k

/-- The vectors span the space. -/
theorem span_perlesGale : Submodule.span ℝ (range perlesGale) = ⊤ := by
  have h : ∀ i, perlesGale i ∈ Submodule.span ℝ (range perlesGale) := fun i =>
    Submodule.subset_span ⟨i, rfl⟩
  have h0 : perlesGale 0 = ![1, -1, 0] := by
    funext j; fin_cases j <;> simp [perlesGale, perlesCoord, goldenEval]
  have h1 : perlesGale 1 = ![1, 1, 0] := by
    funext j; fin_cases j <;> simp [perlesGale, perlesCoord, goldenEval]
  have h2 : perlesGale 2 = ![1, -goldenRoot, -1] := by
    funext j; fin_cases j <;> simp [perlesGale, perlesCoord, goldenEval]
  refine Submodule.eq_top_iff'.2 fun w => ?_
  have h3 : w = ((w 0 + w 2 - (w 1 - goldenRoot * w 2)) / 2) • perlesGale 0 +
      ((w 0 + w 2 + (w 1 - goldenRoot * w 2)) / 2) • perlesGale 1 + (-w 2) • perlesGale 2 := by
    rw [h0, h1, h2]
    funext j
    fin_cases j <;> simp <;> ring
  rw [h3]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (h 0))
    (Submodule.smul_mem _ _ (h 1))) (Submodule.smul_mem _ _ (h 2))

/-! ### The polytope -/

private theorem forall_exists_perlesTriples : ∀ i : Fin 12, ∃ k, i ∈ perlesTriples k := by
  decide +kernel

private theorem exists_perlesTriples_iff : ∀ i₀ i : Fin 12,
    (∃ k ∈ Finset.univ.filter fun k => i₀ ∉ perlesTriples k, i ∈ perlesTriples k) ↔ i ≠ i₀ := by
  decide +kernel

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Fin 12 → E}

/-- The complements of the thirteen sets belong to faces. -/
theorem isFaceSet_compl_perlesTriples (hg : IsGaleDiagram x perlesGale) (k : Fin 13) :
    (pointMatroid x).IsFaceSet (perlesTriples k : Set (Fin 12))ᶜ :=
  hg.isFaceSet_iff_exists_pos.2 ⟨fun i => goldenEval (perlesCoeff k i), fun i hi =>
    (congrArg goldenEval ((perlesCoeff_eq_zero_iff k i).2 hi)).trans goldenEval_zero,
    fun _ hi => goldenEval_perlesCoeff_pos (not_not.1 hi), perles_dependence k⟩

/-- Points with this Gale diagram are the vertices of a polytope of dimension eight. -/
theorem convexIndependent_perles (hg : IsGaleDiagram x perlesGale) :
    ConvexIndependent ℝ x := by
  rw [convexIndependent_iff_isFaceSet_singleton]
  intro i₀
  obtain ⟨c, h0, h1, h2⟩ := exists_pos_dependence (Finset.univ.filter fun k => i₀ ∉ perlesTriples k)
  refine hg.isFaceSet_iff_exists_pos.2 ⟨c, fun i hi => h0 i fun k hk hik => ?_, fun i hi => h1 i ?_,
    h2⟩
  · exact (exists_perlesTriples_iff i₀ i).1 ⟨k, hk, hik⟩ hi
  · exact (exists_perlesTriples_iff i₀ i).2 hi

theorem affineDim_perles (hg : IsGaleDiagram x perlesGale) :
    affineDim (convexHull ℝ (range x)) = 8 := by
  have h := hg.finrank_span_add
  rw [span_perlesGale, finrank_top, finrank_fin_fun, Fintype.card_fin] at h
  omega

theorem ncard_extremePoints_perles [FiniteDimensional ℝ E] (hg : IsGaleDiagram x perlesGale) :
    ((convexHull ℝ (range x)).extremePoints ℝ).ncard = 12 := by
  obtain ⟨hinj, hext⟩ := convexIndependent_iff_extremePoints.1 (convexIndependent_perles hg)
  rw [hext, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin]

end

/-- **The polytope of Perles**: the vectors are a Gale diagram of twelve points in `ℝ⁸`, which are
the vertices of a polytope of dimension eight. -/
theorem exists_perles : ∃ x : Fin 12 → EuclideanSpace ℝ (Fin 8), ConvexIndependent ℝ x ∧
    affineSpan ℝ (range x) = ⊤ ∧ IsGaleDiagram x perlesGale := by
  obtain ⟨c, -, h1, h2⟩ := exists_pos_dependence Finset.univ
  obtain ⟨x, hx, hg⟩ := exists_isGaleDiagram_of_pos (g := perlesGale) (d := 8)
    (by rw [span_perlesGale, finrank_top, finrank_fin_fun, Fintype.card_fin])
    (fun i => h1 i (by simpa using forall_exists_perlesTriples i)) h2
  exact ⟨x, convexIndependent_perles hg, hx, hg⟩

/-! ### Coordinates in a small field -/

section Coordinates

variable {K : Type*} [Field K] [Algebra K ℝ]

/-- **Realizations over a field.** Twelve points with coordinates in `K`, whose convex hull has
dimension at most eight, have faces with the index sets `(perlesTriples k)ᶜ`. Then `K` contains a
root of `s ^ 2 + s = 1`. -/
theorem exists_sq_add_eq_one_of_isFaceSet {n : ℕ} {y : Fin 12 → EuclideanSpace ℝ (Fin n)}
    (hdim : affineDim (convexHull ℝ (range y)) ≤ 8)
    (hface : ∀ k, (pointMatroid y).IsFaceSet (perlesTriples k : Set (Fin 12))ᶜ)
    (hK : ∀ i j, ∃ q : K, y i j = algebraMap K ℝ q) : ∃ s : K, s ^ 2 + s = 1 := by
  classical
  have : CharZero K := (algebraMap K ℝ).charZero
  have : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  choose q hq using hK
  -- the vectors `(1, y i)` over `K`
  let w : Fin 12 → Option (Fin n) → K := fun i j => j.elim 1 (q i)
  have hw : ∀ i (b : Option (Fin n) → ℝ), ∑ j, b j * algebraMap K ℝ (w i j) =
      b none + ∑ j, b (some j) * y i j := fun i b => by
    rw [Fintype.sum_option]
    simp [w, hq]
  refine exists_sq_add_eq_one_of_dependences (v := dualConfiguration K w) ?_ fun k => ?_
  · have h1 : finrank K (Submodule.span K (range w)) ≤ 9 := by
      let S := Submodule.span K (range w)
      let b := Module.finBasis K S
      have hb : LinearIndependent K fun i => (b i : Option (Fin n) → K) :=
        b.linearIndependent.map' S.subtype S.ker_subtype
      have hb' := linearIndependent_algebraMap (L := ℝ) hb
      let T : ℝ × EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Option (Fin n) → ℝ :=
        LinearMap.pi fun j => j.elim (LinearMap.fst ℝ _ _)
          fun j => (EuclideanSpace.proj j).toLinearMap ∘ₗ LinearMap.snd ℝ _ _
      let U := (Submodule.span ℝ (range fun i => ((1 : ℝ), y i))).map T
      have hT : ∀ i, T (1, y i) = fun j => algebraMap K ℝ (w i j) := fun i => by
        funext j
        cases j with
        | none => simp [T, w]
        | some j => simp [T, w, hq]
      have hmem : ∀ u ∈ S, (fun j => algebraMap K ℝ (u j)) ∈ U := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨i, rfl⟩ := hu
          exact ⟨(1, y i), Submodule.subset_span ⟨i, rfl⟩, hT i⟩
        | zero =>
          simp only [Pi.zero_apply, map_zero]
          exact U.zero_mem
        | add u u' _ _ h h' => simpa using! U.add_mem h h'
        | smul t u _ h =>
          simp only [Pi.smul_apply, smul_eq_mul, map_mul]
          exact U.smul_mem (algebraMap K ℝ t) h
      have h2 : LinearIndependent ℝ fun i =>
          (⟨fun j => algebraMap K ℝ ((b i : Option (Fin n) → K) j), hmem _ (b i).2⟩ : U) :=
        LinearIndependent.of_comp U.subtype hb'
      have h3 := h2.fintype_card_le_finrank
      rw [Fintype.card_fin] at h3
      refine h3.trans ((Submodule.finrank_map_le T _).trans ?_)
      rw [finrank_span_one_prod, ← direction_affineSpan, ← affineSpan_convexHull,
        ← affineDim_eq_finrank_direction_affineSpan]
      omega
    have h2 := finrank_dependences_add (K := K) w
    rw [Fintype.card_fin] at h2
    rw [span_dualConfiguration, finrank_top, Subspace.dual_finrank_eq]
    omega
  · obtain ⟨f, hf⟩ := mem_covectors_pointMatroid.1 (isFaceSet_iff_indicator.1 (hface k))
    let a : Option (Fin n) → ℝ := fun j =>
      j.elim (f 0) fun j => f.linear (EuclideanSpace.single j 1)
    have ha : ∀ i, ∑ j, a j * algebraMap K ℝ (w i j) = f (y i) := fun i => by
      have h1 : f (y i) = f.linear (y i) + f 0 := by simpa using f.map_vadd 0 (y i)
      have h2 : y i = ∑ j, y i j • EuclideanSpace.single j (1 : ℝ) := by
        ext l
        simp [Pi.single_apply]
      rw [hw, h1, add_comm]
      conv_rhs => rw [h2, map_sum]
      simp [a, mul_comm]
    obtain ⟨b, hb⟩ := exists_values_of_algebra (K := K) (L := ℝ) w (a := a)
      (J := (perlesTriples k : Set (Fin 12))ᶜ) fun i => by
        rw [ha, ← sign_eq_zero_iff, hf i]
        split_ifs with h1 <;> simp [h1]
    have h1 : (fun i => ∑ j, b j * w i j) ∈ values K w :=
      mem_values.2 ⟨∑ j, b j • LinearMap.proj j, fun i => by simp⟩
    rw [← dependences_dualConfiguration, mem_dependences] at h1
    exact ⟨_, fun i => (not_congr (hb i)).trans (by simp), h1⟩

/-- **The polytope determines a field** (G. M. Ziegler, *Lectures on Polytopes*, Example 6.21). Let
`P` be a polytope with the Gale diagram `perlesGale`, and let `P'` be a polytope with an isomorphic
face lattice whose vertices have coordinates in a field `K` in the real numbers. Then `K` contains a
root of `s ^ 2 + s = 1`. -/
theorem exists_sq_add_eq_one_of_coordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : Fin 12 → E} (hg : IsGaleDiagram x perlesGale) {n : ℕ}
    {P' : Set (EuclideanSpace ℝ (Fin n))} (hP' : IsPolytope P')
    (e : FaceLattice (convexHull ℝ (range x)) ≃o FaceLattice P')
    (hK : ∀ v ∈ P'.extremePoints ℝ, ∀ j, ∃ q : K, v j = algebraMap K ℝ q) :
    ∃ s : K, s ^ 2 + s = 1 := by
  obtain ⟨y, hy, hyP, hye⟩ := exists_labelling_of_orderIso (convexIndependent_perles hg) hP' e
  refine exists_sq_add_eq_one_of_isFaceSet (y := y) ?_ (fun k => ?_) fun i => hK _ ?_
  · rw [hyP, ← affineDim_eq_of_orderIso (isPolytope_convexHull_range x) hP' e, affineDim_perles hg]
  · obtain ⟨F, hF, hFk⟩ := isFaceSet_pointMatroid_iff.1 (isFaceSet_compl_perlesTriples hg k)
    refine isFaceSet_pointMatroid_iff.2 ⟨(e ⟨F, hF⟩).1, hyP ▸ (e ⟨F, hF⟩).2, ?_⟩
    rw [← hFk]
    exact ext fun i => hye ⟨F, hF⟩ i
  · rw [← hyP, (convexIndependent_iff_extremePoints.1 hy).2]
    exact ⟨i, rfl⟩

end Coordinates

/-- No rational number is a root of `s ^ 2 + s = 1`. -/
theorem rat_sq_add_ne_one (s : ℚ) : s ^ 2 + s ≠ 1 := by
  intro h
  have h5 : IsSquare (5 : ℚ) := ⟨2 * s + 1, by linear_combination -4 * h⟩
  have h6 : IsSquare (5 : ℕ) := by
    exact_mod_cast (Rat.isSquare_natCast_iff (n := 5)).1 (by simpa using h5)
  exact absurd h6 (by decide +kernel)

/-- **A polytope without rational realizations** (Perles; G. M. Ziegler, *Lectures on Polytopes*,
Example 6.21): no polytope that is combinatorially equivalent to the polytope with the Gale diagram
`perlesGale` has rational vertices. -/
theorem not_hasRationalVertices_of_orderIso {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : Fin 12 → E} (hg : IsGaleDiagram x perlesGale) {n : ℕ}
    {P' : Set (EuclideanSpace ℝ (Fin n))} (hP' : IsPolytope P')
    (e : FaceLattice (convexHull ℝ (range x)) ≃o FaceLattice P') : ¬ HasRationalVertices P' := by
  intro h
  obtain ⟨s, hs⟩ := exists_sq_add_eq_one_of_coordinates (K := ℚ) hg hP' e fun v hv j => by
    obtain ⟨q, hq⟩ := h v hv j
    exact ⟨q, by rw [hq, eq_ratCast]⟩
  exact rat_sq_add_ne_one s hs

end TopComb.Polytopes
