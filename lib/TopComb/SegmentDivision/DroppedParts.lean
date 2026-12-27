module

public import TopComb.FairDivision.KKM

/-!
# Divisions in which parts may be dropped

There are `n` persons and divisions of a segment, or of another resource, into `n` parts whose sizes
are the coordinates of a point of the simplex. For every division each person is satisfied with some
part, which may be an empty part. If unwanted parts may be dropped, then all persons can be
satisfied: some persons receive nonempty parts, different persons receive different parts, and the
other persons are satisfied with nothing. No symmetry of the preferences and no condition on `n` is
required. This is Corollary 3.1 of S. Avvakumov, R. Karasev, *Envy-free division using mapping
degree*, arXiv:1907.11183.

* `AllowingEmpty A i`: the divisions for which the person is satisfied with part `i` or with some
  empty part; `isKKMCover_allowingEmpty`: these sets form a KKM cover;
* `exists_perm_forall_mem_or_exists_eq_zero`: Corollary 3.1;
* `exists_forall_equiv_mem_or_exists_eq_zero`: the division can be chosen without knowledge of the
  preferences of one person.

The proof in the paper removes from the set of part `i` the divisions for which part `i` is smaller
than `ε`, enlarges the remaining sets to a cover, and passes to the limit `ε → 0`. Here the closed
sets `AllowingEmpty A i` are used. In a division for which the person is satisfied with an empty
part they allow all parts, so that the theorem of Gale (`FairDivision.colorful_kkm`) applies without
a limit.
-/

@[expose] public section

open Set

namespace TopComb.SegmentDivision

variable {n : ℕ}

/-- For the preference sets `A` of one person, the divisions for which the person is satisfied with
part `i` or with some empty part. -/
def AllowingEmpty (A : Fin n → Set (Fin n → ℝ)) (i : Fin n) : Set (Fin n → ℝ) :=
  A i ∪ {x | ∃ k, x k = 0 ∧ x ∈ A k}

theorem isClosed_allowingEmpty {A : Fin n → Set (Fin n → ℝ)} (hA : ∀ i, IsClosed (A i))
    (i : Fin n) : IsClosed (AllowingEmpty A i) := by
  have h : {x | ∃ k, x k = 0 ∧ x ∈ A k} = ⋃ k, ({x : Fin n → ℝ | x k = 0} ∩ A k) := by
    ext x
    simp
  rw [AllowingEmpty, h]
  exact (hA i).union (isClosed_iUnion_of_finite fun k =>
    (isClosed_eq (continuous_apply k) continuous_const).inter (hA k))

theorem exists_mem_allowingEmpty_pos {A : Fin n → Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ simplex (Fin n)) (hA : ∃ i, x ∈ A i) : ∃ i, x ∈ AllowingEmpty A i ∧ 0 < x i := by
  obtain ⟨i, hi⟩ := hA
  rcases (hx.1 i).eq_or_lt with h | h
  · obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, 0 < x k := by
      by_contra! hle
      have := Finset.sum_nonpos hle
      linarith [hx.2]
    exact ⟨k, Or.inr ⟨i, h.symm, hi⟩, hk⟩
  · exact ⟨i, Or.inl hi, h⟩

/-- If closed sets cover the simplex, then the sets `AllowingEmpty A i` form a KKM cover. -/
theorem isKKMCover_allowingEmpty {d : ℕ} {A : Fin (d + 1) → Set (Fin (d + 1) → ℝ)}
    (hA : ∀ i, IsClosed (A i)) (hcover : ∀ x ∈ simplex (Fin (d + 1)), ∃ i, x ∈ A i) :
    FairDivision.IsKKMCover (AllowingEmpty A) :=
  (FairDivision.isKKMCover_iff _).2
    ⟨isClosed_allowingEmpty hA, fun x hx => exists_mem_allowingEmpty_pos hx (hcover x hx)⟩

theorem mem_or_exists_of_mem_allowingEmpty {A : Fin n → Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ simplex (Fin n)) {i : Fin n} (h : x ∈ AllowingEmpty A i) :
    (0 < x i ∧ x ∈ A i) ∨ ∃ k, x k = 0 ∧ x ∈ A k := by
  rcases h with h | h
  · rcases (hx.1 i).eq_or_lt with h0 | h0
    · exact Or.inr ⟨i, h0.symm, h⟩
    · exact Or.inl ⟨h0, h⟩
  · exact Or.inr h

/-- **Corollary 3.1 of arXiv:1907.11183** (S. Avvakumov, R. Karasev): divisions in which parts may
be dropped. Let `A j i` be the closed set of divisions for which person `j` is satisfied with part
`i`, where part `i` may be empty, and suppose that for every division each person is satisfied with
some part. Then there are a division `x` and a bijection `σ` from persons to parts such that every
person `j` is satisfied with the part `σ j`, which is not empty, or with an empty part. In the
second case the person receives nothing and the part `σ j` is dropped. -/
theorem exists_perm_forall_mem_or_exists_eq_zero (hn : 0 < n)
    {A : Fin n → Fin n → Set (Fin n → ℝ)} (hA : ∀ j i, IsClosed (A j i))
    (hcover : ∀ j, ∀ x ∈ simplex (Fin n), ∃ i, x ∈ A j i) :
    ∃ x ∈ simplex (Fin n), ∃ σ : Equiv.Perm (Fin n), ∀ j,
      (0 < x (σ j) ∧ x ∈ A j (σ j)) ∨ ∃ i, x i = 0 ∧ x ∈ A j i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨x, hx, σ, hσ⟩ := FairDivision.colorful_kkm (fun j => AllowingEmpty (A j))
    fun j => isKKMCover_allowingEmpty (hA j) (hcover j)
  exact ⟨x, hx, σ, fun j => mem_or_exists_of_mem_allowingEmpty hx (hσ j)⟩

/-- Corollary 3.1 of arXiv:1907.11183 without knowledge of the preferences of one person. For the
preferences of `d` persons there is a division into `d + 1` parts such that, whichever part `i₀` is
set aside for a further person, the other parts can be assigned bijectively to the `d` persons, and
each of them is satisfied with the assigned part, which is not empty, or with an empty part. -/
theorem exists_forall_equiv_mem_or_exists_eq_zero {d : ℕ}
    {A : Fin d → Fin (d + 1) → Set (Fin (d + 1) → ℝ)} (hA : ∀ j i, IsClosed (A j i))
    (hcover : ∀ j, ∀ x ∈ simplex (Fin (d + 1)), ∃ i, x ∈ A j i) :
    ∃ x ∈ simplex (Fin (d + 1)), ∀ i₀ : Fin (d + 1), ∃ σ : Fin d ≃ {i // i ≠ i₀}, ∀ j,
      (0 < x (σ j) ∧ x ∈ A j (σ j)) ∨ ∃ i, x i = 0 ∧ x ∈ A j i := by
  obtain ⟨x, hx, h⟩ := FairDivision.strong_colorful_kkm (fun j => AllowingEmpty (A j))
    fun j => isKKMCover_allowingEmpty (hA j) (hcover j)
  refine ⟨x, hx, fun i₀ => ?_⟩
  obtain ⟨σ, hσ⟩ := h i₀
  exact ⟨σ, fun j => mem_or_exists_of_mem_allowingEmpty hx (hσ j)⟩

end TopComb.SegmentDivision
