module

public import TopComb.SimplicialPolytopes.BilleraLee
public import TopComb.SimplicialPolytopes.NumericalGTheorem
public import TopComb.SimplicialPolytopes.PolytopeImage

/-!
# The g-theorem for simplicial polytopes

* `TopComb.SimplicialPolytopes.mcMullenConditions_boundaryComplex`: the `h`-numbers of a simplicial
  polytope satisfy McMullen's conditions (R. P. Stanley, 1980).
* `TopComb.SimplicialPolytopes.exists_isSimplicial_of_mcMullenConditions`: integers that satisfy the
  conditions are the `h`-numbers of a simplicial polytope (L. J. Billera and C. W. Lee, 1981).
* `TopComb.SimplicialPolytopes.gTheorem_polytope`, `TopComb.SimplicialPolytopes.gTheorem_faceCount`:
  **the g-theorem for simplicial polytopes**, for `h`-numbers and for face numbers.
* `TopComb.SimplicialPolytopes.exists_isSimplicial_of_sphere`: each simplicial sphere has the face
  numbers of a simplicial polytope.

The sources are P. McMullen, *The numbers of faces of simplicial polytopes*, Israel J. Math. 9
(1971), 559–570, where the characterization is conjectured, R. P. Stanley, *The number of faces of a
simplicial convex polytope*, Adv. Math. 35 (1980), 236–238, and L. J. Billera, C. W. Lee, *A proof
of the sufficiency of McMullen's conditions for f-vectors of simplicial convex polytopes*, J.
Combin. Theory Ser. A 31 (1981), 237–255.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.GTheorem TopComb.Polytope

namespace TopComb.SimplicialPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
  {d : ℕ}

/-- **McMullen's conditions for simplicial polytopes** (R. P. Stanley, 1980). The `h`-numbers of a
simplicial polytope of dimension `d ≥ 1` satisfy `h_{d-i} = h_i`, `h_0 = 1`, `h_i ≤ h_{i+1}` and
`h_{i+1} - h_i ≤ (h_i - h_{i-1})^{<i>}` in the range `i + 1 ≤ d / 2`. -/
theorem mcMullenConditions_boundaryComplex (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : 1 ≤ d) (hdim : Module.finrank ℝ (vectorSpan ℝ P) = d) :
    McMullenConditions d ((boundaryComplex P).hNumber d) := by
  have hsymm : ∀ i ≤ d,
      (boundaryComplex P).hNumber d (d - i) = (boundaryComplex P).hNumber d i := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
    intro i hi
    exact FaceNumbers.hNumber_sub_eq_boundaryComplex hP hsimp hdim hi
  refine mcMullenConditions_iff.mpr ⟨hsymm, hNumber_zero _ _, ?_⟩
  · have hne : P.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      rw [vectorSpan_empty, finrank_bot] at hdim
      omega
    obtain ⟨f, P, hf, rfl, h⟩ := exists_image_eq hne hdim
    replace hP := h hP
    rw [finrank_vectorSpan_image f hf] at hdim
    rw [isSimplicial_image_iff hP f hf] at hsimp
    simp only [hNumber_boundaryComplex_image hP f hf]
    obtain ⟨g, hg, h⟩ := exists_isMSequence_boundaryComplex hP hsimp hd hdim
    refine ⟨g, hg, fun i hi => ?_⟩
    have h1 := h (i + 1)
    rw [ite_eq_left hi, gNumber] at h1
    exact h1.symm

/-- **The theorem of Billera and Lee, numerical form.** Integers `h_0, …, h_d`, `d ≥ 1`, that
satisfy McMullen's conditions are the `h`-numbers of a simplicial polytope of dimension `d` in
`ℝ^d`. -/
theorem exists_isSimplicial_of_mcMullenConditions (hd : 1 ≤ d) {h : ℕ → ℤ}
    (hh : McMullenConditions d h) :
    ∃ P : Set (EuclideanSpace ℝ (Fin d)), Convex.IsPolytope P ∧ IsSimplicial P ∧
      Module.finrank ℝ (vectorSpan ℝ P) = d ∧ ∀ i ≤ d, (boundaryComplex P).hNumber d i = h i := by
  obtain ⟨hsymm, h0, g, hg, hgh⟩ := mcMullenConditions_iff.mp hh
  obtain ⟨P₁, hP₁, hs₁, hd₁, hg₁⟩ := exists_isSimplicial_of_isMSequence hg hd
  have hne : P₁.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at hd₁
    omega
  obtain ⟨f, P, hf, rfl, hP⟩ := exists_image_eq hne hd₁
  replace hP := hP hP₁
  have hs := (isSimplicial_image_iff hP f hf).mp hs₁
  rw [finrank_vectorSpan_image f hf] at hd₁
  refine ⟨P, hP, hs, hd₁, ?_⟩
  have hM := mcMullenConditions_boundaryComplex hP hs hd hd₁
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  refine hNumber_eq_of_gNumber_eq hM.symm hsymm h0 fun i hi => ?_
  have h1 := hg₁ (i + 1) hi
  rw [gNumber, hNumber_boundaryComplex_image hP f hf, hNumber_boundaryComplex_image hP f hf] at h1
  rw [gNumber, h1, hgh i hi]

/-- **The g-theorem for simplicial polytopes** (R. P. Stanley, 1980; L. J. Billera and C. W. Lee,
1981; conjectured by P. McMullen, 1971). Integers `h_0, …, h_d`, `d ≥ 1`, are the `h`-numbers of a
simplicial polytope of dimension `d` if and only if `h_{d-i} = h_i`, `h_0 = 1`, `h_i ≤ h_{i+1}`, and
`h_{i+1} - h_i ≤ (h_i - h_{i-1})^{<i>}` in the range `i + 1 ≤ d / 2`. -/
theorem gTheorem_polytope (hd : 1 ≤ d) (h : ℕ → ℤ) :
    (∃ P : Set (EuclideanSpace ℝ (Fin d)), Convex.IsPolytope P ∧ IsSimplicial P ∧
      Module.finrank ℝ (vectorSpan ℝ P) = d ∧ ∀ i ≤ d, (boundaryComplex P).hNumber d i = h i) ↔
      McMullenConditions d h := by
  refine ⟨?_, exists_isSimplicial_of_mcMullenConditions hd⟩
  rintro ⟨P, hP, hs, hdim, hPh⟩
  obtain ⟨h1, h2, h3, h4⟩ := mcMullenConditions_boundaryComplex hP hs hd hdim
  refine ⟨fun i hi => ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [← hPh i hi, ← hPh _ (Nat.sub_le _ _), h1 i hi]
  · rw [← hPh 0 (Nat.zero_le _), h2]
  · rw [← hPh i (by omega), ← hPh (i + 1) (by omega)]
    exact h3 i hi
  · rw [← hPh i (by omega), ← hPh (i + 1) (by omega), ← hPh (i + 2) (by omega)]
    exact h4 i hi

/-- **The g-theorem for simplicial polytopes, for face numbers.** Natural numbers
`f_{-1}, f_0, …, f_{d-1}` are the face numbers of a simplicial polytope of dimension `d ≥ 1` if and
only if the integers `h_k = ∑_{i ≤ k} (-1)^{k-i} binom (d - i) (k - i) f_{i-1}` satisfy McMullen's
conditions. Here `f i` is the number of faces with `i` vertices. -/
theorem gTheorem_faceCount (hd : 1 ≤ d) (f : ℕ → ℕ) :
    (∃ P : Set (EuclideanSpace ℝ (Fin d)), Convex.IsPolytope P ∧ IsSimplicial P ∧
      Module.finrank ℝ (vectorSpan ℝ P) = d ∧ ∀ i ≤ d, (boundaryComplex P).augFaceCount i = f i) ↔
      McMullenConditions d fun k => ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - i) * ((d - i).choose (k - i) : ℤ) * (f i : ℤ) := by
  rw [← gTheorem_polytope hd]
  refine exists_congr fun P => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun h k hk => ?_, fun h j => ?_⟩
  · rw [hNumber_eq_sum hk]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h i (by have := Finset.mem_range.mp hi; omega)]
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have h1 := h j hj
      rw [hNumber_eq_sum hj, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_congr rfl fun i hi => by
          rw [ih i (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp hi; omega)]] at h1
      have h2 := add_left_cancel h1
      rw [Nat.sub_self, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, one_mul,
        one_mul] at h2
      exact_mod_cast h2

/-- **Simplicial spheres have the face numbers of simplicial polytopes.** For each finite simplicial
complex whose polyhedron is homeomorphic to the sphere `S^d` there is a simplicial polytope of
dimension `d + 1` with the same number of faces of each dimension. -/
theorem exists_isSimplicial_of_sphere {K : PreAbstractSimplicialComplex ℕ} (hK : K.faces.Finite)
    (e : Nonempty (Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    ∃ P : Set (EuclideanSpace ℝ (Fin (d + 1))), Convex.IsPolytope P ∧ IsSimplicial P ∧
      Module.finrank ℝ (vectorSpan ℝ P) = d + 1 ∧
      ∀ i ≤ d + 1, (boundaryComplex P).augFaceCount i = K.augFaceCount i := by
  obtain ⟨P, hP, hs, hdim, h⟩ := exists_isSimplicial_of_mcMullenConditions (Nat.succ_pos d)
    ((gTheorem_sphere _).mp ⟨K, hK, e, fun _ _ => rfl⟩)
  refine ⟨P, hP, hs, hdim, fun i hi => ?_⟩
  rw [← Nat.cast_inj (R := ℤ), augFaceCount_eq_sum_hNumber hi, augFaceCount_eq_sum_hNumber hi]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (by have := Finset.mem_range.mp hk; omega)]

end TopComb.SimplicialPolytopes
