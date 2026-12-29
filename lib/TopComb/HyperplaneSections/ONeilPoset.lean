module

public import Mathlib.Data.Finset.Grade
public import TopComb.HyperplaneSections.CubeGraph
public import TopComb.HyperplaneSections.SlicingPoset

/-!
# O'Neil's poset and the slicing poset of the cube

A vertex of the cube `[0, 1]^d` is given by the set of its entries that are equal to one. The
elements of the extended poset of O'Neil are the vertices and the edges of the cube, given by the
pairs `(S, T)` with `S = T` or `T = S ∪ {i}`, `i ∉ S`, and `(S, T)` is smaller than another element
`(S', T')` if `T ⊆ S'`.

* `TopComb.HyperplaneSections.ONeilPoset d`: the extended poset.
* `TopComb.HyperplaneSections.oneilIso`: **it is isomorphic to the slicing poset of the cube** for
  every linear functional without zero coefficients (arXiv:2412.12419, Corollary 4.3.1).
* `TopComb.HyperplaneSections.coe_lower_oneilIso`, `TopComb.HyperplaneSections.coe_upper_oneilIso`:
  if the coefficients are positive, then the isomorphism is the identity on the vertices and edges
  of the cube (arXiv:2412.12419, Proposition 4.3).

## References

* J. A. De Loera, G. Lopez-Campos, A. J. Torres, *On the number of vertices in hyperplane
  cross-sections of convex polytopes*, arXiv:2412.12419v3, Section 4.
* P. E. O'Neil, *Hyperplane cuts of an n-cube*, Discrete Math. 1 (1971), 193–195.
-/

@[expose] public section

open Set Convex Relation TopComb.Polytopes

namespace TopComb.HyperplaneSections

variable {d : ℕ} {l : (Fin d → ℝ) →ₗ[ℝ] ℝ} {S T N : Finset (Fin d)} {i : Fin d}

/-- The elements of **the extended poset of O'Neil**: the pairs `(S, S)`, which are the vertices of
the `d`-cube, and the pairs `(S, S ∪ {i})` with `i ∉ S`, which are the edges. A set `S` stands for
the vertex with entries one at the elements of `S`. -/
def ONeilPoset (d : ℕ) : Type := {p : Finset (Fin d) × Finset (Fin d) // p.1 ⩿ p.2}

namespace ONeilPoset

/-- The lower end of an element. -/
def lower (p : ONeilPoset d) : Finset (Fin d) := p.1.1

/-- The upper end of an element. -/
def upper (p : ONeilPoset d) : Finset (Fin d) := p.1.2

@[ext] theorem ext {p q : ONeilPoset d} (h1 : p.lower = q.lower) (h2 : p.upper = q.upper) :
    p = q := Subtype.ext (Prod.ext h1 h2)

theorem lower_subset_upper (p : ONeilPoset d) : p.lower ⊆ p.upper := p.2.le

/-- An element is a vertex, or it is an edge. -/
theorem eq_or_covBy (p : ONeilPoset d) : p.lower = p.upper ∨ p.lower ⋖ p.upper :=
  (wcovBy_iff_eq_or_covBy.1 p.2)

/-- **The extended order of O'Neil** (arXiv:2412.12419, Remark 4.1): two different elements `p` and
`q` satisfy `p < q` if the lower end of `q` has entries one wherever the upper end of `p` has. -/
instance : PartialOrder (ONeilPoset d) where
  le p q := p = q ∨ p.upper ⊆ q.lower
  le_refl p := Or.inl rfl
  le_trans p q r := by
    rintro (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr ((h1.trans q.lower_subset_upper).trans h2)
  le_antisymm p q := by
    rintro (h | h1) (h' | h2)
    · exact h
    · exact h
    · exact h'.symm
    · have h3 := p.lower_subset_upper
      have h4 := q.lower_subset_upper
      exact ext ((h3.trans h1).antisymm (h4.trans h2)) ((h1.trans h4).antisymm (h2.trans h3))

theorem le_def {p q : ONeilPoset d} : p ≤ q ↔ p = q ∨ p.upper ⊆ q.lower := Iff.rfl

theorem lt_iff {p q : ONeilPoset d} : p < q ↔ p ≠ q ∧ p.upper ⊆ q.lower := by
  rw [lt_iff_le_and_ne, le_def]
  exact ⟨fun h => ⟨h.2, h.1.resolve_left h.2⟩, fun h => ⟨Or.inr h.2, h.1⟩⟩

instance : Finite (ONeilPoset d) := inferInstanceAs (Finite {p : _ × _ // p.1 ⩿ p.2})

end ONeilPoset

/-! ### The vertices of the cube and the values of a functional -/

/-- The set of the coordinates with negative coefficients. -/
noncomputable def negativeSet (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) : Finset (Fin d) :=
  {i | l (Pi.single i 1) < 0}

/-- The vertex of the cube with entries one at the elements of the symmetric difference of `S` and
`N`: the vertex of the set `S` after the reflections of the coordinates in `N`. -/
noncomputable def cubeVertex (N S : Finset (Fin d)) : (Icc (0 : Fin d → ℝ) 1).extremePoints ℝ :=
  cubeIso d fun i => decide (i ∈ symmDiff S N)

theorem coe_cubeVertex (N S : Finset (Fin d)) : (cubeVertex N S : Fin d → ℝ) =
    boolPoint fun i => decide (i ∈ symmDiff S N) := rfl

theorem cubeVertex_empty_apply (S : Finset (Fin d)) (i : Fin d) :
    (cubeVertex ∅ S : Fin d → ℝ) i = if i ∈ S then 1 else 0 := by
  rw [coe_cubeVertex, ← Finset.bot_eq_empty, symmDiff_bot]
  simp [boolPoint]

theorem cubeVertex_bijective (N : Finset (Fin d)) : Function.Bijective (cubeVertex N) := by
  refine (cubeIso d).bijective.comp ⟨fun S T h => ?_, fun v => ?_⟩
  · refine symmDiff_left_injective N (Finset.ext fun i => ?_)
    have h1 := congrFun h i
    simpa using h1
  · refine ⟨symmDiff (Finset.univ.filter fun i => v i = true) N, ?_⟩
    funext i
    change decide (i ∈ symmDiff (symmDiff _ N) N) = v i
    rw [symmDiff_symmDiff_cancel_right]
    simp

private theorem symmDiff_singleton_of_notMem (hi : i ∉ S) : symmDiff S {i} = insert i S := by
  ext j
  by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hi]

private theorem flipAt_decide (N S : Finset (Fin d)) (i : Fin d) :
    flipAt (fun j => decide (j ∈ symmDiff S N)) i =
      fun j => decide (j ∈ symmDiff (symmDiff S {i}) N) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [flipAt_same]
    by_cases h1 : j ∈ S <;> by_cases h2 : j ∈ N <;> simp [Finset.mem_symmDiff, h1, h2]
  · rw [flipAt_of_ne _ hj]
    simp [Finset.mem_symmDiff, hj]

theorem adj_cubeVertex_iff : (graph (Icc (0 : Fin d → ℝ) 1)).Adj (cubeVertex N S) (cubeVertex N T) ↔
    ∃ i, T = symmDiff S {i} := by
  rw [cubeVertex, cubeVertex, (cubeIso d).map_adj_iff, boolCube_adj]
  refine exists_congr fun i => ?_
  rw [flipAt_decide]
  constructor
  · intro h
    refine symmDiff_left_injective N (Finset.ext fun j => ?_)
    simpa using congrFun h j
  · rintro rfl
    rfl

private theorem apply_boolPoint (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (v : Fin d → Bool) :
    l (boolPoint v) = ∑ i, if v i then l (Pi.single i 1) else 0 := by
  have h : boolPoint v = ∑ i, if v i then Pi.single i (1 : ℝ) else 0 := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · by_cases h : v j <;> simp [boolPoint, h]
    · intro i _ hij
      by_cases h : v i <;> simp [h, hij.symm]
    · simp
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- The insertion of an element increases the value by the absolute value of the coefficient. -/
theorem apply_cubeVertex_insert (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (hi : i ∉ S) :
    l (cubeVertex (negativeSet l) (insert i S)) =
      l (cubeVertex (negativeSet l) S) + |l (Pi.single i 1)| := by
  rw [coe_cubeVertex, coe_cubeVertex, apply_boolPoint, apply_boolPoint,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => if decide (j ∈ symmDiff S (negativeSet l)) = true then
      l (Pi.single j 1) else 0) (Finset.mem_univ i)]
  have h1 : ∑ j ∈ Finset.univ.erase i, (if decide (j ∈ symmDiff (insert i S) (negativeSet l)) = true
      then l (Pi.single j 1) else 0) = ∑ j ∈ Finset.univ.erase i,
      if decide (j ∈ symmDiff S (negativeSet l)) = true then l (Pi.single j 1) else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.ne_of_mem_erase hj
    simp [Finset.mem_symmDiff, hj]
  rw [h1]
  generalize ∑ j ∈ Finset.univ.erase i,
    (if decide (j ∈ symmDiff S (negativeSet l)) = true then l (Pi.single j 1) else 0) = s
  have h2 : i ∈ negativeSet l ↔ l (Pi.single i 1) < 0 := by simp [negativeSet]
  rcases lt_or_ge (l (Pi.single i 1)) 0 with h | h
  · simp [Finset.mem_symmDiff, hi, h2, h, abs_of_neg h]
  · simp [Finset.mem_symmDiff, hi, h2, h.not_gt, abs_of_nonneg h, add_comm]

/-- An edge of the cube is increasing if and only if one element is inserted. -/
theorem adj_and_lt_iff (hl : ∀ i, l (Pi.single i 1) ≠ 0) :
    (graph (Icc (0 : Fin d → ℝ) 1)).Adj (cubeVertex (negativeSet l) S)
        (cubeVertex (negativeSet l) T) ∧
      l (cubeVertex (negativeSet l) S) < l (cubeVertex (negativeSet l) T) ↔ S ⋖ T := by
  rw [adj_cubeVertex_iff, Finset.covBy_iff_exists_insert]
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩
    by_cases hi : i ∈ S
    · have h1 : insert i (symmDiff S {i}) = S := by
        ext j
        by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hi]
      have h2 := apply_cubeVertex_insert l (i := i) (S := symmDiff S {i})
        (by simp [Finset.mem_symmDiff, hi])
      rw [h1] at h2
      exact absurd h2 (h.trans_le (le_add_of_nonneg_right (abs_nonneg _))).ne
    · exact ⟨i, hi, (symmDiff_singleton_of_notMem hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, (symmDiff_singleton_of_notMem hi).symm⟩, ?_⟩
    rw [apply_cubeVertex_insert l hi]
    exact lt_add_of_pos_right _ (abs_pos.2 (hl i))

/-- There is an increasing path between two vertices if and only if the sets are contained in each
other. -/
theorem increasingPath_cubeVertex_iff (hl : ∀ i, l (Pi.single i 1) ≠ 0) :
    IncreasingPath (Icc (0 : Fin d → ℝ) 1) l (cubeVertex (negativeSet l) S)
      (cubeVertex (negativeSet l) T) ↔ S ⊆ T := by
  constructor
  · intro h
    generalize hu : cubeVertex (negativeSet l) T = u at h
    induction h generalizing T with
    | refl => exact ((cubeVertex_bijective _).1 hu).ge
    | @tail b _ _ h ih =>
      subst hu
      obtain ⟨R, rfl⟩ := (cubeVertex_bijective (negativeSet l)).2 b
      exact (ih rfl).trans ((adj_and_lt_iff hl).1 h).le
  · intro h
    obtain ⟨R, hR, rfl⟩ : ∃ R, Disjoint S R ∧ T = S ∪ R :=
      ⟨T \ S, Finset.disjoint_sdiff, (Finset.union_sdiff_of_subset h).symm⟩
    clear h
    induction R using Finset.induction_on with
    | empty =>
      rw [Finset.union_empty]
      exact .refl
    | insert i R hi ih =>
      rw [Finset.disjoint_insert_right] at hR
      refine ReflTransGen.tail (ih hR.2) ((adj_and_lt_iff hl).2 ?_)
      rw [Finset.covBy_iff_exists_insert]
      exact ⟨i, by simp [hi, hR.1], (Finset.union_insert i S R).symm⟩

/-- The bijection between the elements of O'Neil's poset and the elements of the slicing poset. -/
noncomputable def oneilEquiv (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ i, l (Pi.single i 1) ≠ 0) :
    ONeilPoset d ≃ SlicingPoset (Icc (0 : Fin d → ℝ) 1) l :=
  Equiv.subtypeEquiv
    ((Equiv.ofBijective _ (cubeVertex_bijective (negativeSet l))).prodCongr
      (Equiv.ofBijective _ (cubeVertex_bijective (negativeSet l)))) fun _ =>
    wcovBy_iff_eq_or_covBy.trans (or_congr (cubeVertex_bijective (negativeSet l)).1.eq_iff.symm
      (adj_and_lt_iff hl).symm)

/-- **O'Neil's poset is the slicing poset of the cube** (arXiv:2412.12419, Corollary 4.3.1). Let `l`
be a linear functional without zero coefficients. After the reflections of the coordinates with
negative coefficients the vertices and edges of the cube with the order of O'Neil are the elements
of the slicing poset of the cube for `l`. -/
noncomputable def oneilIso (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ i, l (Pi.single i 1) ≠ 0) :
    ONeilPoset d ≃o SlicingPoset (Icc (0 : Fin d → ℝ) 1) l where
  toEquiv := oneilEquiv l hl
  map_rel_iff' {p q} := by
    rw [ONeilPoset.le_def, SlicingPoset.le_def, (oneilEquiv l hl).apply_eq_iff_eq]
    exact or_congr_right (increasingPath_cubeVertex_iff hl)

theorem lower_oneilIso (hl : ∀ i, l (Pi.single i 1) ≠ 0) (p : ONeilPoset d) :
    (oneilIso l hl p).lower = cubeVertex (negativeSet l) p.lower := rfl

theorem upper_oneilIso (hl : ∀ i, l (Pi.single i 1) ≠ 0) (p : ONeilPoset d) :
    (oneilIso l hl p).upper = cubeVertex (negativeSet l) p.upper := rfl

private theorem negativeSet_eq_empty (hl : ∀ i, 0 < l (Pi.single i 1)) : negativeSet l = ∅ := by
  simp [negativeSet, fun i => (hl i).not_gt]

/-- **Positive coefficients** (arXiv:2412.12419, Proposition 4.3): the isomorphism sends a pair of
sets to the pair of the vertices with entries one at the elements of the sets. This is the statement
for the lower ends. -/
theorem coe_lower_oneilIso (hl : ∀ i, 0 < l (Pi.single i 1)) (p : ONeilPoset d) (i : Fin d) :
    ((oneilIso l (fun i => (hl i).ne') p).lower : Fin d → ℝ) i = if i ∈ p.lower then 1 else 0 := by
  rw [lower_oneilIso, negativeSet_eq_empty hl, cubeVertex_empty_apply]

/-- **Positive coefficients** (arXiv:2412.12419, Proposition 4.3): the statement for the upper
ends. -/
theorem coe_upper_oneilIso (hl : ∀ i, 0 < l (Pi.single i 1)) (p : ONeilPoset d) (i : Fin d) :
    ((oneilIso l (fun i => (hl i).ne') p).upper : Fin d → ℝ) i = if i ∈ p.upper then 1 else 0 := by
  rw [upper_oneilIso, negativeSet_eq_empty hl, cubeVertex_empty_apply]

end TopComb.HyperplaneSections
