module

public import TopComb.GTheorem.Necessity
public import TopComb.GTheorem.SqueezedBall
public import TopComb.GTheorem.BallBoundary

/-!
# The g-theorem for simplicial spheres

* `TopComb.GTheorem.exists_isCombinatorialSphere_of_isMSequence`: **the sufficiency part**: for
  every M-sequence `g` and every `d` there is a combinatorial sphere of dimension `d` with the
  `g`-numbers `g_i` for `i ≤ (d + 1) / 2`.
* `TopComb.GTheorem.gTheorem`: **the g-theorem for simplicial spheres**: `h_0, …, h_{d+1}` are the
  `h`-numbers of a simplicial sphere of dimension `d` if and only if `h_{d+1-i} = h_i` for all `i`,
  and the numbers `1, h_1 - h_0, h_2 - h_1, …` up to the index `(d + 1) / 2` are the beginning of an
  M-sequence.
* `TopComb.GTheorem.tfae_gNumbers`: the same `g`-numbers occur for combinatorial spheres, for
  simplicial spheres, and for Gorenstein* complexes over the field with two elements.

The characterization was conjectured by P. McMullen (1971). The sufficiency is due to L. J. Billera,
C. W. Lee, *A proof of the sufficiency of McMullen's conditions for f-vectors of simplicial convex
polytopes*, J. Combin. Theory Ser. A 31 (1981), 237–255, who construct simplicial polytopes. The
spheres used here are the squeezed spheres of G. Kalai, *Many triangulated spheres*, Discrete
Comput. Geom. 3 (1988), 1–14: the boundaries of the balls in `TopComb.GTheorem.SqueezedBall`. That
they can be chosen as boundaries of polytopes is not part of the statement.
-/

public section

open PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex

namespace TopComb.GTheorem

/-- **The sufficiency part of the g-theorem, for spheres.** For every M-sequence `g` and every `d`
there is a combinatorial sphere `K` of dimension `d` with `h_0 = 1` and `h_i - h_{i-1} = g_i` for
`1 ≤ i ≤ (d + 1) / 2`. -/
theorem exists_isCombinatorialSphere_of_isMSequence {g : ℕ → ℕ} (hg : IsMSequence g) (d : ℕ) :
    ∃ K : PreAbstractSimplicialComplex ℕ, IsCombinatorialSphere K d ∧
      ∀ i, 2 * i ≤ d + 1 → gNumber K (d + 1) i = g i := by
  classical
  obtain ⟨r, M, hM, h0, hcard⟩ := hg
  set k := (d + 1) / 2 with hk
  obtain ⟨e, he⟩ : ∃ e, 2 * k + e = d + 1 + 1 := ⟨d + 1 + 1 - 2 * k, by omega⟩
  have hfin : {m ∈ M | m.degree ≤ k}.Finite := (Finsupp.finite_of_degree_le k).subset fun m h => h.2
  have hlow : IsLowerSet (hfin.toFinset : Set (Fin r →₀ ℕ)) := by
    rw [Set.Finite.coe_toFinset]
    exact fun m m' hle h => ⟨hM hle h.1, (Finsupp.degree_mono hle).trans h.2⟩
  obtain ⟨N, hN, hs, hc⟩ := exists_isStronglyStable hfin.toFinset hlow
  have hcount : ∀ i, (N.filter fun m => m.degree = i).card = if i ≤ k then g i else 0 := by
    intro i
    rw [hc, ← Set.ncard_coe_finset]
    split_ifs with hi
    · rw [← hcard i]
      congr 1
      ext m
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hi⟩, h.2⟩⟩
    · rw [Finset.filter_eq_empty_iff.mpr, Finset.coe_empty, Set.ncard_empty]
      intro m hm h
      exact hi (h ▸ ((Set.Finite.mem_toFinset _).mp hm).2)
  have hdeg : ∀ m ∈ N, m.degree ≤ k := fun m hm => by
    by_contra h
    have h1 := hcount m.degree
    rw [ite_eq_right h, Finset.card_eq_zero] at h1
    exact Finset.notMem_empty m (h1 ▸ Finset.mem_filter.mpr ⟨hm, rfl⟩)
  have hne : N.Nonempty := by
    have h1 := hcount 0
    rw [ite_eq_left (Nat.zero_le _), IsMSequence.zero ⟨r, M, hM, h0, hcard⟩] at h1
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (h1 ▸ Nat.zero_lt_one)
    exact ⟨m, (Finset.mem_filter.mp hm).1⟩
  have hball := isCombinatorialBall_squeezedBall hN hs hdeg hne (e := e) (by omega)
    (D := d + 1) (by omega) he
  have hh := hNumber_squeezedBall hN hs hdeg hne (e := e) (by omega)
  refine ⟨_, IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hball (by omega),
    fun i hi => ?_⟩
  cases i with
  | zero =>
    rw [gNumber, hNumber_zero, IsMSequence.zero ⟨r, M, hM, h0, hcard⟩, Nat.cast_one]
  | succ i =>
    rw [gNumber, hNumber_boundary_sub hball (by omega) (by omega), ← he, hh, hh, hcount, hcount,
      ite_eq_left (by omega), ite_eq_right (by omega), Nat.cast_zero, sub_zero]

section GTheorem

variable {d : ℕ}

/-- The Dehn–Sommerville equations and the `g`-numbers determine the `h`-numbers. -/
theorem hNumber_eq_of_gNumber_eq {ι : Type*} {K : PreAbstractSimplicialComplex ι} {h : ℕ → ℤ}
    (hK : ∀ i ≤ d + 1, K.hNumber (d + 1) (d + 1 - i) = K.hNumber (d + 1) i)
    (hsymm : ∀ i ≤ d + 1, h (d + 1 - i) = h i) (h0 : h 0 = 1)
    (hg : ∀ i, 2 * (i + 1) ≤ d + 1 → gNumber K (d + 1) (i + 1) = h (i + 1) - h i) :
    ∀ i ≤ d + 1, K.hNumber (d + 1) i = h i := by
  have key : ∀ i, 2 * i ≤ d + 1 → K.hNumber (d + 1) i = h i := fun i => by
    induction i with
    | zero => exact fun _ => (hNumber_zero K _).trans h0.symm
    | succ i ih =>
      intro hi
      have h1 := hg i hi
      rw [gNumber, ih (by omega)] at h1
      linarith
  intro i hi
  by_cases h1 : 2 * i ≤ d + 1
  · exact key i h1
  · rw [← hK i hi, ← hsymm i hi]
    exact key _ (by omega)

/-- **The g-theorem for simplicial spheres** (K. Adiprasito, 2018, and, for the existence, L. J.
Billera and C. W. Lee, 1981). Let `h_0, …, h_{d+1}` be integers. There is a finite
simplicial complex whose polyhedron is homeomorphic to the sphere `S^d` and whose `h`-numbers are
`h_0, …, h_{d+1}` if and only if

* `h_{d+1-i} = h_i` for `0 ≤ i ≤ d + 1` (the Dehn–Sommerville equations), and
* `h_0 = 1`, and there is an M-sequence `g` with `h_i - h_{i-1} = g_i` for `1 ≤ i ≤ (d + 1) / 2`. -/
theorem gTheorem (h : ℕ → ℤ) :
    (∃ K : PreAbstractSimplicialComplex ℕ, K.faces.Finite ∧
      Nonempty (Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
      ∀ i ≤ d + 1, K.hNumber (d + 1) i = h i) ↔
    (∀ i ≤ d + 1, h (d + 1 - i) = h i) ∧ h 0 = 1 ∧
      ∃ g : ℕ → ℕ, IsMSequence g ∧ ∀ i, 2 * (i + 1) ≤ d + 1 → h (i + 1) - h i = g (i + 1) := by
  constructor
  · rintro ⟨K, hK, ⟨e⟩, hh⟩
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · rw [← hh _ (Nat.sub_le _ _), ← hh i hi]
      exact (FaceNumbers.isEulerianSphere_of_homeomorph_sphere hK e).hNumber_sub_eq hi
    · rw [← hh 0 (Nat.zero_le _), hNumber_zero]
    · obtain ⟨g, hg, h1⟩ := exists_isMSequence_of_homeomorph_sphere hK e
      refine ⟨g, hg, fun i hi => ?_⟩
      rw [h1, ite_eq_left hi, gNumber, hh _ (by omega), hh _ (by omega)]
  · rintro ⟨hsymm, h0, g, hg, h1⟩
    obtain ⟨K, hK, h2⟩ := exists_isCombinatorialSphere_of_isMSequence hg d
    refine ⟨K, hK.finite_faces, FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere hK,
      hNumber_eq_of_gNumber_eq (fun i hi => ?_) hsymm h0 fun i hi => ?_⟩
    · exact (FaceNumbers.isEulerianSphere_of_isCombinatorialSphere hK).hNumber_sub_eq hi
    · rw [h2 _ hi, h1 i hi]

open Classical in
/-- **The g-numbers of spheres.** For a sequence `g` of natural numbers with `g_i = 0` for
`i > (d + 1) / 2` the following are equivalent: `g` is an M-sequence; the `g_i` are the `g`-numbers
of a combinatorial sphere of dimension `d`; of a simplicial sphere of dimension `d`; of a complex of
dimension `d` that is Gorenstein* over the field with two elements (a homology sphere modulo two).
-/
theorem tfae_gNumbers {g : ℕ → ℕ} (hg : ∀ i, d + 1 < 2 * i → g i = 0) : List.TFAE [
    IsMSequence g,
    ∃ K : PreAbstractSimplicialComplex ℕ, IsCombinatorialSphere K d ∧
      ∀ i, 2 * i ≤ d + 1 → gNumber K (d + 1) i = g i,
    ∃ K : PreAbstractSimplicialComplex ℕ, K.faces.Finite ∧
      Nonempty (Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
      ∀ i, 2 * i ≤ d + 1 → gNumber K (d + 1) i = g i,
    ∃ (ι : Type) (_ : Finite ι) (K : PreAbstractSimplicialComplex ι),
      TopComb.IsGorensteinStar (ZMod 2) K d ∧
        ∀ i, 2 * i ≤ d + 1 → gNumber K (d + 1) i = g i] := by
  tfae_have 1 → 2 := fun h => exists_isCombinatorialSphere_of_isMSequence h d
  tfae_have 2 → 3 := by
    rintro ⟨K, hK, h⟩
    refine ⟨K, hK.finite_faces, ?_, h⟩
    convert FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere hK
  tfae_have 3 → 4 := by
    rintro ⟨K, hK, ⟨e⟩, h⟩
    obtain ⟨κ, h1, f, L, rfl⟩ := exists_map_eq_of_finite hK
    refine ⟨κ, h1, L, LocalHomology.isGorensteinStar_of_homeomorph_sphere
      ((Nerve.relabelHomeomorph L f).trans e), fun i hi => (h i hi).symm.trans ?_ |>.symm⟩
    cases i <;> simp only [gNumber, FaceNumbers.hNumber_map]
  tfae_have 4 → 1 := by
    rintro ⟨κ, h1, K, hK, h⟩
    obtain ⟨g', h2, h3⟩ := exists_isMSequence_of_isGorensteinStar hK
    convert h2 using 1
    funext i
    have h4 := h3 i
    split_ifs at h4 with hi
    · rw [h i hi] at h4
      exact_mod_cast h4.symm
    · rw [hg i (by omega)]
      exact_mod_cast h4.symm
  tfae_finish

end GTheorem

end TopComb.GTheorem
