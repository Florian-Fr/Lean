module

public import TopComb.Polytopes.IrrationalPolytope
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The affine Gale diagram of a polytope without rational realizations

* `TopComb.Polytopes.isAffineGaleDiagram_perles`: the diagram `perlesGale` as a configuration of
  eight positive and four negative points in the plane.
* `TopComb.Polytopes.exists_pos_of_circuits`: the nonnegative circuits of a vector configuration
  determine the supports of the nonnegative dependences.
* `TopComb.Polytopes.perles_coincidences`, `TopComb.Polytopes.perles_lines`: **every configuration
  with the nonnegative circuits of `perlesGale` has the same three pairs of opposite vectors, and
  the vectors that belong to each of nine lines span a space of dimension at most two.**
* `TopComb.Polytopes.exists_sq_add_eq_one_of_circuits`: such a configuration of dimension three
  does not have rational coordinates.
* `TopComb.Polytopes.exists_sq_add_eq_one_of_collinear`: **twelve points in a plane over a field
  `K` coincide in the same pairs and are collinear in the same triples as the points of the diagram.
  Then `K` contains a root of `s ^ 2 + s = 1`.** So the points are not rational.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Example 6.21.
-/

@[expose] public section

open Set TopComb.VectorConfiguration TopComb.OrientedMatroid Module

namespace TopComb.Polytopes

/-! ### The points in the plane -/

/-- The signs of the points of the diagram: eight positive and four negative points. -/
def perlesSign : Fin 12 → SignType := ![1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1]

/-- The points of the diagram, with `a = (√5 - 1) / 2`. -/
noncomputable def perlesPoint : Fin 12 → Fin 2 → ℝ :=
  ![![-1, 0], ![1, 0], ![-goldenRoot, -1], ![goldenRoot, -1], ![1 - 2 * goldenRoot, 0],
    ![2 * goldenRoot - 1, 0], ![goldenRoot - 1, goldenRoot - 1], ![1 - goldenRoot, goldenRoot - 1],
    ![2 * goldenRoot - 1, 0], ![goldenRoot - 1, goldenRoot - 1], ![1 - goldenRoot, goldenRoot - 1],
    ![0, (goldenRoot - 2) / 5]]

/-- The first coordinate of the vectors of the diagram. -/
def perlesHeight : Fin 12 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -5]

theorem perlesHeight_ne_zero : ∀ i, perlesHeight i ≠ 0 := by decide

/-- The vectors of the diagram are multiples of the vectors `(1, p i)` for the points `p i`. -/
theorem perlesGale_eq (i : Fin 12) : perlesGale i 0 = perlesHeight i ∧
    perlesGale i 1 = perlesHeight i * perlesPoint i 0 ∧
      perlesGale i 2 = perlesHeight i * perlesPoint i 1 := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [perlesGale, perlesCoord, goldenEval, perlesHeight, perlesPoint] <;> ring

/-- **The affine Gale diagram**: the signed points are an affine Gale diagram of a family of points
if and only if the vectors `perlesGale` are a Gale diagram of it. -/
theorem isAffineGaleDiagram_perles {E : Type*} [AddCommGroup E] [Module ℝ E] {x : Fin 12 → E} :
    IsAffineGaleDiagram x perlesSign perlesPoint ↔ IsGaleDiagram x perlesGale := by
  let L : (Fin 3 → ℝ) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ) := (Fin.consLinearEquiv ℝ fun _ => ℝ).symm
  have h1 : ∀ v, (L v).1 = v 0 := fun v => rfl
  have h2 : ∀ v j, (L v).2 j = v j.succ := fun v j => rfl
  have h0 : ∀ i, (perlesHeight i : ℝ) ≠ 0 := fun i => Int.cast_ne_zero.2 (perlesHeight_ne_zero i)
  have h3 := isAffineGaleDiagram_iff_of_linearEquiv (x := x) (g := perlesGale) L fun i hi => by
    rw [h1, (perlesGale_eq i).1] at hi
    exact absurd hi (h0 i)
  rw [← h3]
  have h4 : (fun i => SignType.sign (L (perlesGale i)).1) = perlesSign := by
    funext i
    rw [h1, (perlesGale_eq i).1]
    fin_cases i <;> simp [perlesHeight, perlesSign]
  have h5 : (fun i => ((L (perlesGale i)).1)⁻¹ • (L (perlesGale i)).2) = perlesPoint := by
    funext i j
    rw [Pi.smul_apply, h1, h2, (perlesGale_eq i).1, smul_eq_mul]
    fin_cases j
    · exact (congrArg _ (perlesGale_eq i).2.1).trans (inv_mul_cancel_left₀ (h0 i) _)
    · exact (congrArg _ (perlesGale_eq i).2.2).trans (inv_mul_cancel_left₀ (h0 i) _)
  rw [h4, h5]

/-! ### Configurations with the same nonnegative circuits -/

section Circuits

variable {ι W W' : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']

/-- A set is the support of a dependence with positive coefficients if and only if its complement
is a face set of the dual oriented matroid. -/
theorem isFaceSet_dual_ofVectors_iff {g : ι → W} {S : Set ι} :
    (ofVectors ℝ g).dual.IsFaceSet Sᶜ ↔
      ∃ c : ι → ℝ, (∀ i ∉ S, c i = 0) ∧ (∀ i ∈ S, 0 < c i) ∧ ∑ i, c i • g i = 0 := by
  classical
  rw [isFaceSet_iff_indicator, covectors_dual, mem_vectors_ofVectors]
  refine exists_congr fun c => ?_
  rw [and_comm, ← and_assoc]
  refine and_congr_left fun _ => ⟨fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun h i => ?_⟩
  · have := h i
    rwa [ite_eq_left (mem_compl hi), sign_eq_zero_iff] at this
  · have := h i
    rwa [ite_eq_right (notMem_compl_iff.2 hi), sign_eq_one_iff] at this
  · by_cases hi : i ∈ S
    · rw [ite_eq_right (notMem_compl_iff.2 hi), sign_pos (h.2 i hi)]
    · rw [ite_eq_left (mem_compl hi), h.1 i hi, sign_zero]

/-- **Nonnegative circuits determine the nonnegative dependences**: if the nonnegative circuits of
`g` are circuits of `h`, then the support of a nonnegative dependence of `g` is the support of a
nonnegative dependence of `h`. -/
theorem exists_pos_of_circuits {g : ι → W} {h : ι → W'}
    (H : ∀ C ∈ (ofVectors ℝ g).circuits, (∀ i, 0 ≤ C i) → C ∈ (ofVectors ℝ h).circuits) {S : Set ι}
    (hS : ∃ c : ι → ℝ, (∀ i ∉ S, c i = 0) ∧ (∀ i ∈ S, 0 < c i) ∧ ∑ i, c i • g i = 0) :
    ∃ c : ι → ℝ, (∀ i ∉ S, c i = 0) ∧ (∀ i ∈ S, 0 < c i) ∧ ∑ i, c i • h i = 0 := by
  rw [← isFaceSet_dual_ofVectors_iff, isFaceSet_iff_forall_cocircuits, cocircuits_dual] at hS ⊢
  intro e he
  obtain ⟨C, hC, h0, h1⟩ := hS e he
  exact ⟨C, H C hC h0, h0, h1⟩

end Circuits

section Incidences

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {h : Fin 12 → W}

/-- The dependences of a configuration with the nonnegative circuits of `perlesGale`. -/
theorem perles_dependence_of_circuits
    (H : ∀ C ∈ (ofVectors ℝ perlesGale).circuits, (∀ i, 0 ≤ C i) → C ∈ (ofVectors ℝ h).circuits)
    (k : Fin 13) : ∃ c : Fin 12 → ℝ, (∀ i ∉ perlesTriples k, c i = 0) ∧
      (∀ i ∈ perlesTriples k, 0 < c i) ∧ ∑ i, c i • h i = 0 :=
  exists_pos_of_circuits (S := (perlesTriples k : Set (Fin 12))) H
    ⟨fun i => goldenEval (perlesCoeff k i), fun i hi =>
      (congrArg goldenEval ((perlesCoeff_eq_zero_iff k i).2 hi)).trans goldenEval_zero,
      fun _ hi => goldenEval_perlesCoeff_pos hi, perles_dependence k⟩

/-- **The coincidences** in a diagram with the same nonnegative circuits: three pairs of vectors
have opposite directions, so the points of the affine diagram coincide and have opposite signs. -/
theorem perles_coincidences
    (H : ∀ C ∈ (ofVectors ℝ perlesGale).circuits, (∀ i, 0 ≤ C i) → C ∈ (ofVectors ℝ h).circuits) :
    (∃ r : ℝ, 0 < r ∧ h 8 = -(r • h 5)) ∧ (∃ r : ℝ, 0 < r ∧ h 9 = -(r • h 6)) ∧
      ∃ r : ℝ, 0 < r ∧ h 10 = -(r • h 7) := by
  have key : ∀ (k : Fin 13) (i j : Fin 12), i ≠ j → perlesTriples k = {i, j} →
      ∃ r : ℝ, 0 < r ∧ h j = -(r • h i) := by
    intro k i j hij hk
    obtain ⟨c, h0, h1, h2⟩ := perles_dependence_of_circuits H k
    rw [hk] at h0 h1
    rw [← Finset.sum_subset (Finset.subset_univ {i, j}) fun l _ hl => by rw [h0 l hl, zero_smul],
      Finset.sum_pair hij] at h2
    have hi := h1 i (by simp)
    have hj := h1 j (by simp)
    refine ⟨(c j)⁻¹ * c i, mul_pos (inv_pos.2 hj) hi, ?_⟩
    rw [mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right h2, smul_smul, inv_mul_cancel₀ hj.ne',
      one_smul]
  exact ⟨key 0 5 8 (by decide) rfl, key 1 6 9 (by decide) rfl, key 2 7 10 (by decide) rfl⟩

/-- The nine lines of the diagram. -/
def perlesLines : Fin 9 → Finset (Fin 12) :=
  ![{0, 1, 4, 5, 8}, {0, 3, 6, 9}, {1, 2, 7, 10}, {2, 4, 6, 9}, {3, 5, 7, 10}, {0, 7, 10, 11},
    {1, 6, 9, 11}, {2, 5, 8, 11}, {3, 4, 11}]

/-- **The lines** in a diagram with the same nonnegative circuits: the vectors with the indices in
each of the nine sets span a space of dimension at most two, so the points of the affine diagram are
collinear. -/
theorem perles_lines
    (H : ∀ C ∈ (ofVectors ℝ perlesGale).circuits, (∀ i, 0 ≤ C i) → C ∈ (ofVectors ℝ h).circuits)
    (l : Fin 9) : finrank ℝ (Submodule.span ℝ (h '' perlesLines l)) ≤ 2 := by
  classical
  -- a dependence expresses each of its vectors by the others
  have step : ∀ (U : Submodule ℝ W) (k : Fin 13) (i : Fin 12), i ∈ perlesTriples k →
      (∀ j ∈ perlesTriples k, j ≠ i → h j ∈ U) → h i ∈ U := by
    intro U k i hi hU
    obtain ⟨c, h0, h1, h2⟩ := perles_dependence_of_circuits H k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2
    have h3 : c i • h i ∈ U := by
      rw [eq_neg_of_add_eq_zero_left h2]
      refine U.neg_mem (U.sum_mem fun j hj => ?_)
      by_cases hjk : j ∈ perlesTriples k
      · exact U.smul_mem _ (hU j hjk (Finset.ne_of_mem_erase hj))
      · rw [h0 j hjk, zero_smul]
        exact U.zero_mem
    exact (U.smul_mem_iff (h1 i hi).ne').1 h3
  let U : Fin 12 → Fin 12 → Submodule ℝ W := fun a b => Submodule.span ℝ {h a, h b}
  have key : ∀ (a b : Fin 12) (S : Finset (Fin 12)), (∀ i ∈ S, h i ∈ U a b) →
      finrank ℝ (Submodule.span ℝ (h '' S)) ≤ 2 := by
    intro a b S hS
    have : Module.Finite ℝ (Submodule.span ℝ {h a, h b}) :=
      FiniteDimensional.span_of_finite ℝ (by simp)
    have h0 : Submodule.span ℝ (h '' S) ≤ U a b := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact hS i hi
    refine (Submodule.finrank_mono h0).trans ?_
    have h1 := finrank_span_finset_le_card (R := ℝ) ({h a, h b} : Finset W)
    rw [Finset.coe_pair] at h1
    exact h1.trans Finset.card_le_two
  have ma : ∀ a b : Fin 12, h a ∈ U a b := fun a b =>
    Submodule.subset_span (by simp)
  have mb : ∀ a b : Fin 12, h b ∈ U a b := fun a b =>
    Submodule.subset_span (by simp)
  fin_cases l
  · have m8 := step (U 0 1) 3 8 (by decide) (by simp [perlesTriples, ma 0 1, mb 0 1])
    have m5 := step (U 0 1) 0 5 (by decide) (by simp [perlesTriples, m8])
    have m4 := step (U 0 1) 7 4 (by decide) (by simp [perlesTriples, m8, mb 0 1])
    exact key 0 1 _ (by simp [perlesLines, ma 0 1, mb 0 1, m4, m5, m8])
  · have m9 := step (U 0 3) 4 9 (by decide) (by simp [perlesTriples, ma 0 3, mb 0 3])
    have m6 := step (U 0 3) 1 6 (by decide) (by simp [perlesTriples, m9])
    exact key 0 3 _ (by simp [perlesLines, ma 0 3, mb 0 3, m6, m9])
  · have m10 := step (U 1 2) 6 10 (by decide) (by simp [perlesTriples, ma 1 2, mb 1 2])
    have m7 := step (U 1 2) 2 7 (by decide) (by simp [perlesTriples, m10])
    exact key 1 2 _ (by simp [perlesLines, ma 1 2, mb 1 2, m7, m10])
  · have m9 := step (U 2 4) 9 9 (by decide) (by simp [perlesTriples, ma 2 4, mb 2 4])
    have m6 := step (U 2 4) 1 6 (by decide) (by simp [perlesTriples, m9])
    exact key 2 4 _ (by simp [perlesLines, ma 2 4, mb 2 4, m6, m9])
  · have m10 := step (U 3 5) 12 10 (by decide) (by simp [perlesTriples, ma 3 5, mb 3 5])
    have m7 := step (U 3 5) 2 7 (by decide) (by simp [perlesTriples, m10])
    exact key 3 5 _ (by simp [perlesLines, ma 3 5, mb 3 5, m7, m10])
  · have m11 := step (U 0 7) 5 11 (by decide) (by simp [perlesTriples, ma 0 7, mb 0 7])
    have m10 := step (U 0 7) 2 10 (by decide) (by simp [perlesTriples, mb 0 7])
    exact key 0 7 _ (by simp [perlesLines, ma 0 7, mb 0 7, m10, m11])
  · have m11 := step (U 1 6) 8 11 (by decide) (by simp [perlesTriples, ma 1 6, mb 1 6])
    have m9 := step (U 1 6) 1 9 (by decide) (by simp [perlesTriples, mb 1 6])
    exact key 1 6 _ (by simp [perlesLines, ma 1 6, mb 1 6, m9, m11])
  · have m11 := step (U 2 5) 10 11 (by decide) (by simp [perlesTriples, ma 2 5, mb 2 5])
    have m8 := step (U 2 5) 0 8 (by decide) (by simp [perlesTriples, mb 2 5])
    exact key 2 5 _ (by simp [perlesLines, ma 2 5, mb 2 5, m8, m11])
  · have m11 := step (U 3 4) 11 11 (by decide) (by simp [perlesTriples, ma 3 4, mb 3 4])
    exact key 3 4 _ (by simp [perlesLines, ma 3 4, mb 3 4, m11])

end Incidences

/-- **Diagrams over a field.** A configuration of vectors with coordinates in a field `K` in the
real numbers that spans a space of dimension at least three and has the nonnegative circuits of
`perlesGale` exists only if `K` contains a root of `s ^ 2 + s = 1`. So the coordinates are not all
rational. -/
theorem exists_sq_add_eq_one_of_circuits {K : Type*} [Field K] [Algebra K ℝ] {n : ℕ}
    {h : Fin 12 → Fin n → ℝ} (hrank : 3 ≤ finrank ℝ (Submodule.span ℝ (range h)))
    (H : ∀ C ∈ (ofVectors ℝ perlesGale).circuits, (∀ i, 0 ≤ C i) → C ∈ (ofVectors ℝ h).circuits)
    (hK : ∀ i j, ∃ q : K, h i j = algebraMap K ℝ q) : ∃ s : K, s ^ 2 + s = 1 := by
  classical
  have : CharZero K := (algebraMap K ℝ).charZero
  have : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  choose q hq using hK
  refine exists_sq_add_eq_one_of_dependences (v := q) (hrank.trans ?_) fun k => ?_
  · -- a basis over `K` spans the real vectors
    let S := Submodule.span K (range q)
    let b := Module.finBasis K S
    let b' : Fin (finrank K S) → Fin n → ℝ := fun i j => algebraMap K ℝ ((b i : Fin n → K) j)
    have h1 : ∀ i, h i ∈ Submodule.span ℝ (range b') := fun i => by
      have h2 := congrArg S.subtype (b.sum_repr ⟨q i, Submodule.subset_span ⟨i, rfl⟩⟩)
      rw [map_sum] at h2
      have h3 : h i = ∑ l, algebraMap K ℝ (b.repr ⟨q i, Submodule.subset_span ⟨i, rfl⟩⟩ l) •
          b' l := by
        funext j
        have h4 : ∑ l, b.repr ⟨q i, Submodule.subset_span ⟨i, rfl⟩⟩ l * (b l : Fin n → K) j =
            q i j := (Finset.sum_apply _ _ _).symm.trans (congrFun h2 j)
        rw [hq, ← h4, map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun l _ => map_mul _ _ _
      rw [h3]
      exact Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    refine (Submodule.finrank_mono (Submodule.span_le.2 (range_subset_iff.2 h1))).trans ?_
    exact (finrank_range_le_card b').trans (Fintype.card_fin _).le
  · obtain ⟨c, h0, h1, h2⟩ := perles_dependence_of_circuits H k
    obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := K)
      (fun i : perlesTriples k => c i) fun i => (h1 i i.2).ne'
    refine ⟨fun i => φ (c i), fun i => ⟨fun h3 => ?_, fun h3 => hφ ⟨i, h3⟩⟩, ?_⟩
    · by_contra h4
      exact h3 ((congrArg φ (h0 i h4)).trans (map_zero φ))
    · funext j
      have h3 := congrArg φ (congrFun h2 j)
      rw [Finset.sum_apply, map_sum] at h3
      rw [Finset.sum_apply]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans (h3.trans (map_zero φ))
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hq, mul_comm (c i),
        ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-! ### Points with the same coincidences and lines -/

/-- Different integral coordinates give different real numbers. -/
theorem goldenEval_injective : Function.Injective goldenEval := by
  intro z w h
  have h1 : (z.1 : ℝ) - w.1 = ((w.2 : ℝ) - z.2) * goldenRoot := by
    simp only [goldenEval] at h
    linear_combination h
  by_cases h2 : w.2 = z.2
  · rw [h2, sub_self, zero_mul, sub_eq_zero] at h1
    exact Prod.ext (Int.cast_injective h1) h2.symm
  · exfalso
    have h3 : (w.2 : ℝ) - z.2 ≠ 0 := sub_ne_zero.2 fun h' => h2 (Int.cast_injective h')
    have h4 : goldenRoot = (((z.1 - w.1 : ℤ) / (w.2 - z.2 : ℤ) : ℚ) : ℝ) := by
      push_cast
      rw [h1, mul_div_cancel_left₀ _ h3]
    have h5 := goldenRoot_sq_add
    rw [h4] at h5
    exact rat_sq_add_ne_one _ (by exact_mod_cast h5)

/-- The first coordinates of the points, with integral coefficients. -/
private def perlesAbscissa : Fin 12 → ℤ × ℤ :=
  ![(-1, 0), (1, 0), (0, -1), (0, 1), (1, -2), (-1, 2), (-1, 1), (1, -1), (-1, 2), (-1, 1),
    (1, -1), (0, 0)]

private theorem perlesPoint_zero (i : Fin 12) :
    perlesPoint i 0 = goldenEval (perlesAbscissa i) := by
  fin_cases i <;> simp [perlesPoint, perlesAbscissa, goldenEval] <;> ring

private theorem perlesPoint_ne {i j : Fin 12} (h : perlesAbscissa i ≠ perlesAbscissa j) :
    perlesPoint i ≠ perlesPoint j := fun h' =>
  h (goldenEval_injective (by rw [← perlesPoint_zero, ← perlesPoint_zero, h']))

private theorem collinear_of_dependence {V : Type*} [AddCommGroup V] [Module ℝ V] {p q r : V}
    {a b c : ℝ} (hc : c ≠ 0) (h0 : a + b + c = 0) (h1 : a • p + b • q + c • r = 0) :
    Collinear ℝ {p, q, r} := by
  have h2 : r = AffineMap.lineMap p q (-(b / c)) := by
    have h3 : c • (r - AffineMap.lineMap p q (-(b / c))) = 0 := by
      rw [AffineMap.lineMap_apply_module]
      have h4 : a = -b - c := by linear_combination h0
      rw [h4] at h1
      rw [← h1, smul_sub, smul_add, smul_smul, smul_smul]
      have h5 : c * (1 - -(b / c)) = c + b := by field_simp; ring
      have h6 : c * -(b / c) = -b := by field_simp
      rw [h5, h6]
      module
    exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left hc)
  have h3 : r ∈ affineSpan ℝ {p, q} := h2 ▸ AffineMap.lineMap_mem_affineSpan_pair _ p q
  have h4 := collinear_insert_of_mem_affineSpan_pair h3
  rwa [show ({r, p, q} : Set V) = {p, q, r} by grind] at h4

/-- The points of each of the ten triples are collinear. -/
theorem collinear_perlesPoint {k : Fin 13} {i j l : Fin 12} (hk : perlesTriples k = {i, j, l})
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    Collinear ℝ {perlesPoint i, perlesPoint j, perlesPoint l} := by
  have h1 := perles_dependence k
  have h0 : ∀ m ∉ ({i, j, l} : Finset (Fin 12)), goldenEval (perlesCoeff k m) • perlesGale m = 0 :=
    fun m hm => by
      rw [(perlesCoeff_eq_zero_iff k m).2 (hk ▸ hm), goldenEval_zero, zero_smul]
  rw [← Finset.sum_subset (Finset.subset_univ _) fun m _ hm => h0 m hm,
    Finset.sum_insert (by simp [hij, hil]), Finset.sum_pair hjl, ← add_assoc] at h1
  have hc : goldenEval (perlesCoeff k l) ≠ 0 :=
    (goldenEval_perlesCoeff_pos (hk ▸ by simp)).ne'
  refine collinear_of_dependence (a := goldenEval (perlesCoeff k i) * perlesHeight i)
    (b := goldenEval (perlesCoeff k j) * perlesHeight j)
    (c := goldenEval (perlesCoeff k l) * perlesHeight l)
    (mul_ne_zero hc (Int.cast_ne_zero.2 (perlesHeight_ne_zero l))) ?_ ?_
  · have h2 := congrFun h1 0
    simpa [(perlesGale_eq _).1] using h2
  · funext m
    fin_cases m
    · have h2 := congrFun h1 1
      simpa [(perlesGale_eq _).2.1, mul_assoc] using h2
    · have h2 := congrFun h1 2
      simpa [(perlesGale_eq _).2.2, mul_assoc] using h2

private theorem not_collinear_perlesPoint :
    ¬ Collinear ℝ {perlesPoint 0, perlesPoint 1, perlesPoint 2} := by
  intro h
  have h1 : perlesPoint 2 ∈ affineSpan ℝ {perlesPoint 0, perlesPoint 1} :=
    h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (perlesPoint_ne (by decide))
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h1
  have h2 := congrFun ht 1
  simp [perlesPoint, AffineMap.lineMap_apply_module] at h2

/-- **The points determine the field** (G. M. Ziegler, *Lectures on Polytopes*, Example 6.21).
Twelve points in the plane over a field `K` coincide in the same pairs and are collinear in the same
triples as the points `perlesPoint`. Then `K` contains a root of `s ^ 2 + s = 1`. -/
theorem exists_sq_add_eq_one_of_collinear {K : Type*} [Field K] {p : Fin 12 → Fin 2 → K}
    (h2 : ∀ i j, p i = p j ↔ perlesPoint i = perlesPoint j)
    (h3 : ∀ i j l, Collinear K {p i, p j, p l} ↔
      Collinear ℝ {perlesPoint i, perlesPoint j, perlesPoint l}) :
    ∃ s : K, s ^ 2 + s = 1 := by
  classical
  let v : Fin 12 → K × (Fin 2 → K) := fun i => (1, p i)
  -- the three pairs
  have pair : ∀ (k : Fin 13) (i j : Fin 12), i ≠ j → perlesTriples k = {i, j} →
      perlesPoint i = perlesPoint j →
      ∃ c : Fin 12 → K, (∀ l, c l ≠ 0 ↔ l ∈ perlesTriples k) ∧ ∑ l, c l • v l = 0 := by
    intro k i j hij hk hp
    refine ⟨fun l => if l = i then 1 else if l = j then -1 else 0, fun l => ?_, ?_⟩
    · rw [hk, Finset.mem_insert, Finset.mem_singleton]
      dsimp only
      split_ifs with h4 h5 <;> simp [*]
    · rw [← Finset.sum_subset (Finset.subset_univ {i, j}) fun l _ hl => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [hl.1, hl.2], Finset.sum_pair hij]
      simp [hij.symm, v, (h2 i j).2 hp]
  -- the ten triples
  have triple : ∀ (k : Fin 13) (i j l : Fin 12), i ≠ j → i ≠ l → j ≠ l →
      perlesTriples k = {i, j, l} → perlesAbscissa i ≠ perlesAbscissa j →
      perlesAbscissa i ≠ perlesAbscissa l → perlesAbscissa j ≠ perlesAbscissa l →
      ∃ c : Fin 12 → K, (∀ m, c m ≠ 0 ↔ m ∈ perlesTriples k) ∧ ∑ m, c m • v m = 0 := by
    intro k i j l hij hil hjl hk aij ail ajl
    have hc := (h3 i j l).2 (collinear_perlesPoint hk hij hil hjl)
    have hne : ∀ {a b}, perlesAbscissa a ≠ perlesAbscissa b → p a ≠ p b := fun h4 h5 =>
      perlesPoint_ne h4 ((h2 _ _).1 h5)
    have h4 : p l ∈ affineSpan K {p i, p j} :=
      hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (hne aij)
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h4
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [AffineMap.lineMap_apply_zero] at ht
      exact hne ail ht
    have ht1 : 1 - t ≠ 0 := by
      intro h5
      rw [← sub_eq_zero.1 h5, AffineMap.lineMap_apply_one] at ht
      exact hne ajl ht
    rw [AffineMap.lineMap_apply_module] at ht
    refine ⟨fun m => if m = i then 1 - t else if m = j then t else if m = l then -1 else 0,
      fun m => ?_, ?_⟩
    · rw [hk, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      dsimp only
      split_ifs with h5 h6 h7 <;> simp [*]
    · rw [← Finset.sum_subset (Finset.subset_univ {i, j, l}) fun m _ hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [hm.1, hm.2.1, hm.2.2], Finset.sum_insert (by simp [hij, hil]), Finset.sum_pair hjl]
      simp only [hij.symm, hil.symm, hjl.symm, ite_true, ite_false, v, ← ht, Prod.smul_mk,
        Prod.mk_add_mk, smul_eq_mul]
      refine Prod.ext ?_ ?_
      · simp only [mul_one, Prod.fst_zero]
        ring
      · simp only [Prod.snd_zero]
        module
  refine exists_sq_add_eq_one_of_dependences (v := v) ?_ fun k => ?_
  · have h4 : ¬ Collinear K {p 0, p 1, p 2} := mt (h3 0 1 2).1 not_collinear_perlesPoint
    rw [← affineIndependent_iff_not_collinear_set] at h4
    have h5 : LinearIndependent K ![v 0, v 1, v 2] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_three] at hc
      have h6 := congrArg Prod.fst hc
      have h7 := congrArg Prod.snd hc
      simp only [Matrix.cons_val, v, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one,
        Prod.fst_zero, Prod.snd_add, Prod.smul_snd, Prod.snd_zero] at h6 h7
      have h8 := (affineIndependent_iff.1 h4) Finset.univ c (by rw [Fin.sum_univ_three, h6])
        (by rw [Fin.sum_univ_three]; simpa using h7)
      exact fun i => h8 i (Finset.mem_univ i)
    have h6 := linearIndependent_iff_card_eq_finrank_span.1 h5
    rw [Fintype.card_fin] at h6
    refine h6.le.trans (Submodule.finrank_mono (Submodule.span_mono ?_))
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · fin_cases k
    · exact pair 0 5 8 (by decide) rfl rfl
    · exact pair 1 6 9 (by decide) rfl rfl
    · exact pair 2 7 10 (by decide) rfl rfl
    · exact triple 3 0 1 8 (by decide) (by decide) (by decide) rfl (by decide) (by decide)
        (by decide)
    · exact triple 4 0 3 9 (by decide) (by decide) (by decide) rfl (by decide) (by decide)
        (by decide)
    · exact triple 5 0 7 11 (by decide) (by decide) (by decide) rfl (by decide) (by decide)
        (by decide)
    · exact triple 6 1 2 10 (by decide) (by decide) (by decide) rfl (by decide) (by decide)
        (by decide)
    · exact triple 7 1 4 8 (by decide) (by decide) (by decide) rfl (by decide) (by decide)
        (by decide)
    · exact triple 8 1 6 11 (by decide) (by decide) (by decide) rfl (by decide) (by decide)
        (by decide)
    · exact triple 9 2 4 9 (by decide) (by decide) (by decide) rfl (by decide) (by decide)
        (by decide)
    · exact triple 10 2 5 11 (by decide) (by decide) (by decide) rfl (by decide) (by decide)
        (by decide)
    · exact triple 11 3 4 11 (by decide) (by decide) (by decide) rfl (by decide) (by decide)
        (by decide)
    · exact triple 12 3 5 10 (by decide) (by decide) (by decide) rfl (by decide) (by decide)
        (by decide)

end TopComb.Polytopes
