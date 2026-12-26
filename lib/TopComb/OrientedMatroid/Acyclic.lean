module

public import TopComb.OrientedMatroid.UnderlyingMatroid

/-!
# Acyclic oriented matroids and convexity

An oriented matroid is *acyclic* if the sign vector with all values `1` is a covector. The oriented
matroid of the vectors `(p e, 1)` for points `p e` of an affine space is acyclic, and acyclic
oriented matroids are a combinatorial model of point configurations.

## Main definitions

* `OrientedMatroid.IsAcyclic`.
* `OrientedMatroid.hull M A`: the elements that are contained in every closed halfspace that
  contains `A`. For a vector configuration this is the set of the elements in the convex cone of
  `A`, and for a point configuration the set of the elements in the convex hull.

## Main results

* `OrientedMatroid.exists_covector_or_vector`, `OrientedMatroid.not_covector_and_vector`: every
  element is positive in a nonnegative covector or in a nonnegative vector, and not in both.
* `OrientedMatroid.isAcyclic_iff_vectors`, `OrientedMatroid.isAcyclic_iff_circuits`: an oriented
  matroid is acyclic if and only if it has no nonnegative circuit.
* `OrientedMatroid.mem_hull_iff`: the hull in terms of circuits.
* `OrientedMatroid.exists_subset_ncard_le_mem_hull`: the **theorem of Carathéodory**: an element of
  the hull of `A` is in the hull of at most `r` elements of `A`, where `r` is the rank.
* `OrientedMatroid.IsAcyclic.exists_radon`: the **theorem of Radon**: any set of more than `r`
  elements of an acyclic oriented matroid contains the support of a circuit with positive and
  negative elements.

## References

* M. Las Vergnas, *Convexity in oriented matroids*, J. Combin. Theory Ser. B 29 (1980), 231–243.
* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

namespace TopComb

open SignVector

variable {E : Type*}

namespace OrientedMatroid

variable {M : OrientedMatroid E} {A B : Set E} {e : E} {X Y : E → SignType}

private theorem mul_nonneg_aux : ∀ a b : SignType, 0 ≤ a → 0 ≤ b → 0 ≤ a * b := by decide

private theorem nonneg_aux : ∀ a : SignType, a = 0 ∨ a = 1 → 0 ≤ a := by decide

/-- An oriented matroid is acyclic if the sign vector with all values `1` is a covector. -/
def IsAcyclic (M : OrientedMatroid E) : Prop := 1 ∈ M.covectors

/-- The elements that are contained in every closed halfspace that contains `A`. -/
def hull (M : OrientedMatroid E) (A : Set E) : Set E :=
  {e | ∀ X ∈ M.covectors, (∀ f ∈ A, 0 ≤ X f) → 0 ≤ X e}

theorem subset_hull (M : OrientedMatroid E) (A : Set E) : A ⊆ M.hull A := fun e he _ _ h => h e he

theorem hull_mono (M : OrientedMatroid E) (h : A ⊆ B) : M.hull A ⊆ M.hull B :=
  fun _ he X hX h1 => he X hX fun f hf => h1 f (h hf)

@[simp]
theorem hull_hull (M : OrientedMatroid E) (A : Set E) : M.hull (M.hull A) = M.hull A :=
  Set.Subset.antisymm (fun _ he X hX h => he X hX fun _ hf => hf X hX h) (M.subset_hull _)

/-- No element is positive both in a nonnegative covector and in a nonnegative vector. -/
theorem not_covector_and_vector (hX : X ∈ M.covectors) (hY : Y ∈ M.vectors) (h : ∀ f, 0 ≤ X f)
    (h' : ∀ f, 0 ≤ Y f) (e : E) : X e = 0 ∨ Y e = 0 :=
  mul_eq_zero.mp ((hY X hX).eq_zero_of_nonneg (fun f => mul_nonneg_aux _ _ (h f) (h' f)) e)

section Finite

variable [Finite E]

/-- Every element is positive in a nonnegative covector or in a nonnegative vector. -/
theorem exists_covector_or_vector (M : OrientedMatroid E) (e : E) :
    (∃ X ∈ M.covectors, (∀ f, 0 ≤ X f) ∧ X e = 1) ∨ ∃ Y ∈ M.vectors, (∀ f, 0 ≤ Y f) ∧ Y e = 1 := by
  rcases M.strongElim_covectors.exists_or_exists (σ := 1) (e := e) (P := Set.univ) (Z := ∅)
    one_ne_zero (fun _ _ => one_ne_zero) (Set.disjoint_empty _) (Set.notMem_empty e)
    with ⟨X, hX, h1, h2, -⟩ | ⟨Y, hY, h1, h2, -⟩
  · exact Or.inl ⟨X, hX, fun f => nonneg_aux _ (h2 f trivial), h1⟩
  · exact Or.inr ⟨Y, hY, fun f => nonneg_aux _ (h2 f trivial), h1⟩

/-- **Acyclic oriented matroids** are those without a nonnegative vector different from `0`. -/
theorem isAcyclic_iff_vectors :
    M.IsAcyclic ↔ ∀ Y ∈ M.vectors, (∀ f, 0 ≤ Y f) → Y = 0 := by
  refine ⟨fun h Y hY h1 => funext fun e => ?_, fun h => ?_⟩
  · exact (not_covector_and_vector h hY (fun _ => nonneg_aux 1 (Or.inr rfl)) h1 e).resolve_left
      one_ne_zero
  · obtain ⟨Z, hZ, h1⟩ := exists_mem_eqOn M.zero_mem M.comp_mem (X := 1) Set.finite_univ
      fun f _ _ => by
        rcases M.exists_covector_or_vector f with ⟨X, hX, h1, h2⟩ | ⟨Y, hY, h1, h2⟩
        · exact ⟨X, hX, h2, fun g _ => aux _ (h1 g)⟩
        · rw [h Y hY h1] at h2
          exact absurd h2 zero_ne_one
    rwa [show Z = 1 from funext fun e => h1 e trivial] at hZ
where
  aux : ∀ a : SignType, 0 ≤ a → a = 0 ∨ a = 1 := by decide

/-- Every vector is composed of circuits that conform to it. -/
theorem exists_circuit_conforms (hY : Y ∈ M.vectors) (he : Y e ≠ 0) :
    ∃ C ∈ M.circuits, C ≤ₛ Y ∧ C e = Y e :=
  M.dual.exists_cocircuit_conforms hY he

/-- An oriented matroid is acyclic if and only if it has no nonnegative circuit. -/
theorem isAcyclic_iff_circuits : M.IsAcyclic ↔ ∀ C ∈ M.circuits, ∃ e, C e = -1 := by
  rw [isAcyclic_iff_vectors]
  refine ⟨fun h C hC => ?_, fun h Y hY h1 => ?_⟩
  · by_contra! hcon
    exact hC.2.1 (h C hC.1 fun f => aux₁ _ (hcon f))
  · by_contra h0
    obtain ⟨e, he⟩ := Function.ne_iff.mp h0
    obtain ⟨C, hC, h2, -⟩ := exists_circuit_conforms hY he
    obtain ⟨f, hf⟩ := h C hC
    exact aux₂ _ (h1 f) (hf ▸ (h2 f (by rw [hf]; decide)).symm)
where
  aux₁ : ∀ a : SignType, a ≠ -1 → 0 ≤ a := by decide
  aux₂ : ∀ a : SignType, 0 ≤ a → a ≠ -1 := by decide

/-- **The hull in terms of circuits**: an element `e` that is not in `A` is in the hull of `A` if
and only if some circuit is negative at `e` only and has its positive elements in `A`. -/
theorem mem_hull_iff (he : e ∉ A) :
    e ∈ M.hull A ↔ ∃ C ∈ M.circuits, C e = -1 ∧ ∀ f, f ≠ e → 0 ≤ C f ∧ (C f ≠ 0 → f ∈ A) := by
  classical
  have hne : ∀ g ∈ A, g ≠ e := fun g hg h => he (h ▸ hg)
  constructor
  · intro h
    rcases M.strongElim_covectors.exists_or_exists (σ := Function.update 1 e (-1)) (e := e)
      (P := A) (Z := ∅) (by rw [Function.update_self]; decide)
      (fun g hg => by
        rw [Function.update_of_ne (hne g hg)]
        exact one_ne_zero)
      (Set.disjoint_empty _) (Set.notMem_empty e) with ⟨X, hX, h1, h2, -⟩ | ⟨Y, hY, h1, h2, h3⟩
    · rw [Function.update_self] at h1
      refine absurd (h X hX fun f hf => nonneg_aux _ ?_) (by rw [h1]; decide)
      have h3 := h2 f hf
      rwa [Function.update_of_ne (hne f hf)] at h3
    · rw [Function.update_self] at h1
      obtain ⟨C, hC, h4, h5⟩ := exists_circuit_conforms hY (e := e) (by rw [h1]; decide)
      refine ⟨C, hC, h5.trans h1, fun f hf => ?_⟩
      by_cases h0 : C f = 0
      · exact ⟨h0.ge, fun h => absurd h0 h⟩
      have h6 : f ∈ A := by
        by_contra hfA
        exact h0 ((h4 f h0).trans (h3 f hfA (Set.notMem_empty f) hf))
      refine ⟨?_, fun _ => h6⟩
      rw [h4 f h0]
      have h7 := h2 f h6
      rw [Function.update_of_ne hf] at h7
      exact nonneg_aux _ h7
  · rintro ⟨C, hC, h1, h2⟩ X hX h3
    by_contra h4
    have h5 := (hC.1 X hX).eq_zero_of_nonneg (fun f => ?_) e
    · rw [h1] at h5
      exact h4 (aux' _ h5).ge
    · by_cases hf : f = e
      · rw [hf, h1]
        exact aux _ h4
      · by_cases h0 : C f = 0
        · rw [h0, mul_zero]
        · exact mul_nonneg_aux _ _ (h3 f ((h2 f hf).2 h0)) (h2 f hf).1
where
  aux : ∀ a : SignType, ¬0 ≤ a → 0 ≤ a * -1 := by decide
  aux' : ∀ a : SignType, a * -1 = 0 → a = 0 := by decide

/-- An independent set has at most as many elements as the rank. -/
theorem ncard_le_rank (h : M.toMatroid.Indep A) : A.ncard ≤ M.rank := by
  have h1 := h.encard_le_eRank
  rw [← coe_rank, ← (Set.toFinite A).cast_ncard_eq] at h1
  exact_mod_cast h1

/-- **The theorem of Carathéodory** for oriented matroids of rank `r`: an element of the hull of `A`
is in the hull of at most `r` elements of `A`. -/
theorem exists_subset_ncard_le_mem_hull (he : e ∈ M.hull A) :
    ∃ B ⊆ A, B.ncard ≤ M.rank ∧ e ∈ M.hull B := by
  by_cases heA : e ∈ A
  · by_cases hl : M.toMatroid.Indep {e}
    · exact ⟨{e}, Set.singleton_subset_iff.mpr heA, ncard_le_rank hl,
        M.subset_hull _ (Set.mem_singleton e)⟩
    · refine ⟨∅, Set.empty_subset A, by simp, fun X hX _ => ?_⟩
      by_contra h
      refine hl (indep_toMatroid.mpr ?_)
      rintro _ rfl
      exact ⟨X, hX, fun h0 => h h0.ge, fun f hf hne => absurd hf hne⟩
  · obtain ⟨C, hC, h1, h2⟩ := (mem_hull_iff heA).mp he
    have h3 : M.toMatroid.IsCircuit (zeros C)ᶜ := isCircuit_toMatroid_iff.mpr ⟨C, hC, rfl⟩
    have h4 : e ∈ (zeros C)ᶜ := fun h => absurd (h1.symm.trans h) (by decide)
    refine ⟨(zeros C)ᶜ \ {e}, fun f hf => (h2 f hf.2).2 hf.1,
      ncard_le_rank (h3.sdiff_singleton_indep h4), ?_⟩
    have h5 : e ∉ (zeros C)ᶜ \ {e} := fun h => h.2 rfl
    exact (mem_hull_iff h5).mpr
      ⟨C, hC, h1, fun f hf => ⟨(h2 f hf).1, fun h => ⟨h, hf⟩⟩⟩

/-- **The theorem of Radon** for oriented matroids: a set of more than `r` elements of an acyclic
oriented matroid of rank `r` contains the support of a circuit with positive and negative elements.
For points in an affine space of dimension `d = r - 1` the convex hulls of the positive elements and
of the negative elements have a common point. -/
theorem IsAcyclic.exists_radon (hM : M.IsAcyclic) (hA : M.rank < A.ncard) :
    ∃ C ∈ M.circuits, (∀ f, C f ≠ 0 → f ∈ A) ∧ (∃ e, C e = 1) ∧ ∃ e, C e = -1 := by
  have h1 : M.toMatroid.Dep A := by
    rw [Matroid.dep_iff, ground_toMatroid, and_iff_left (Set.subset_univ A)]
    exact fun h => absurd (ncard_le_rank h) (not_le.mpr hA)
  obtain ⟨Y, hY, hY0, h2⟩ := dep_toMatroid_iff.mp h1
  obtain ⟨e, he⟩ := Function.ne_iff.mp hY0
  obtain ⟨C, hC, h3, -⟩ := exists_circuit_conforms hY he
  refine ⟨C, hC, fun f hf => ?_, ?_, isAcyclic_iff_circuits.mp hM C hC⟩
  · by_contra hfA
    exact hf ((h3 f hf).trans (h2 f hfA))
  · obtain ⟨f, hf⟩ := isAcyclic_iff_circuits.mp hM (-C) (M.dual.neg_mem_cocircuits hC)
    exact ⟨f, neg_injective hf⟩

end Finite

end OrientedMatroid

end TopComb
