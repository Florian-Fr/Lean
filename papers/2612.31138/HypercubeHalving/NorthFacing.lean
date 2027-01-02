module

public import HypercubeHalving.Defs

/-!
# North-facing frames

* `theorem_2`: the theorem of Chan, Chen, Frick and Hull, Theorem 2 of arXiv:2612.31138.
* `northFacing d`: the set of the orthonormal frames `(v₀, …, v_d)` of `ℝ^{d+1}` with
  `N ∈ span {v₀, v_d}`, `N = (0, …, 0, 1)` (Definition 1 of arXiv:2612.31138).
* `exists_zero_northFacing`, `lemma_1`: Lemma 1 of arXiv:2612.31138. A continuous map
  `f : northFacing d → ℝ^d` that is odd in `v₀` and invariant under the signs of `v₁, …, v_d` has a
  zero `p` such that `q_i ∈ span {p_d, p₀, …, p_{i+1}}` for given vectors `q₀, …, q_d`.
* `lemma_1_succ`: for `i ≥ 1` the zero can be chosen with `q_i ∈ span {p_d, p₀, …, p_i}`.

Two examples for the hypotheses and the index in Lemma 1 are in `HypercubeHalving.Examples`.
-/

@[expose] public section

noncomputable section

open Set Module
open TopComb
open scoped Matrix

namespace HypercubeHalving

variable {k d n : ℕ}

/-! ### The theorem of Chan, Chen, Frick and Hull -/

/-- **Theorem 2 of arXiv:2612.31138** (Y. H. Chan, S. Chen, F. Frick, J. T. Hull, arXiv:1902.00935,
Theorem 1.1). Let `(ℤ/2)^k` act on `V_k(ℝ^d)` by the signs of the vectors of a frame, and on
`R_{d,k} = ℝ^{d-k} × ℝ^{d-k+1} × ⋯ × ℝ^{d-1}` by the signs of the `k` components. Every continuous
equivariant map `g : V_k(ℝ^d) → R_{d,k}` has a zero. The component `i = 0, …, k - 1` is in
`ℝ^{d-k+i}`. -/
theorem theorem_2 (hkd : k ≤ d) (g : Stiefel k d → ∀ i : Fin k, Fin (d - k + i) → ℝ)
    (hg : Continuous g) (heq : ∀ v i j, g (v.negAt i) j = if j = i then -g v j else g v j) :
    ∃ v, g v = 0 := by
  obtain ⟨v, hv⟩ := Products.exists_zero_stiefel_perm Fin.revPerm (fun i : Fin k => d - k + i)
    (fun j => by rw [Fin.revPerm_apply, Fin.val_rev]; omega) (fun v p => g v p.1 p.2)
    (continuous_pi fun p => (continuous_apply p.2).comp ((continuous_apply p.1).comp hg))
    (fun v i p => by
      rw [heq]
      by_cases h : p.1 = i
      · simp [h]
      · simp [h, Ne.symm h])
  exact ⟨v, funext fun i => funext fun l => congrFun hv ⟨i, l⟩⟩

/-! ### Expansions in an orthonormal basis -/

theorem vec_dotProduct_vec (p : Stiefel k d) (i j : Fin k) :
    p.vec i ⬝ᵥ p.vec j = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.1 p.orthonormal i j
  rw [← h, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- The expansion of a vector in an orthonormal basis of `ℝ^n`. -/
theorem sum_dotProduct_smul_vec (p : Stiefel n n) (x : Fin n → ℝ) :
    ∑ i, (p.vec i ⬝ᵥ x) • p.vec i = x := by
  have h : Matrix.of p.vec * (Matrix.of p.vec)ᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply', Matrix.one_apply, ← vec_dotProduct_vec p i j]
    rfl
  have h' := congrArg (· *ᵥ x) (mul_eq_one_comm.1 h)
  simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h'
  refine Eq.trans ?_ h'
  rw [Matrix.mulVec_eq_sum]
  exact Finset.sum_congr rfl fun i _ => funext fun t => mul_comm _ _

/-- For an orthonormal basis, `x` is in the span of the vectors with indices in `T` if it is
orthogonal to all other vectors. -/
theorem mem_span_image_iff (p : Stiefel n n) (T : Set (Fin n)) (x : Fin n → ℝ) :
    x ∈ Submodule.span ℝ (p.vec '' T) ↔ ∀ i ∉ T, p.vec i ⬝ᵥ x = 0 := by
  refine ⟨fun h i hi => ?_, fun h => ?_⟩
  · refine Submodule.span_induction (p := fun x _ => p.vec i ⬝ᵥ x = 0) ?_ (dotProduct_zero _)
      (fun x y _ _ hx hy => by rw [dotProduct_add, hx, hy, add_zero])
      (fun a x _ hx => by rw [dotProduct_smul, hx, smul_zero]) h
    rintro _ ⟨j, hj, rfl⟩
    rw [vec_dotProduct_vec, ite_eq_right (fun e : i = j => hi (e ▸ hj))]
  · rw [← sum_dotProduct_smul_vec p x]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ T
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ hi))
    · rw [h i hi, zero_smul]; exact Submodule.zero_mem _

/-! ### North-facing frames -/

/-- The north direction `N = (0, …, 0, 1) ∈ ℝ^{d+1}`. -/
def north (d : ℕ) : Fin (d + 1) → ℝ := Pi.single (Fin.last d) 1

theorem dotProduct_north (x : Fin (d + 1) → ℝ) : x ⬝ᵥ north d = x (Fin.last d) := by
  simp [north]

/-- **Definition 1 of arXiv:2612.31138.** The set `N_{d+1}` of the *north-facing* frames, the
orthonormal frames `(v₀, …, v_d)` of `ℝ^{d+1}` with `N ∈ span {v₀, v_d}`. -/
def northFacing (d : ℕ) : Set (Stiefel (d + 1) (d + 1)) :=
  {p | north d ∈ Submodule.span ℝ {p.vec 0, p.vec (Fin.last d)}}

/-- A frame is north-facing if and only if the vectors `v₁, …, v_{d-1}` are orthogonal to `N`. -/
theorem mem_northFacing_iff {p : Stiefel (d + 1) (d + 1)} :
    p ∈ northFacing d ↔ ∀ i, i ≠ 0 → i ≠ Fin.last d → p.vec i (Fin.last d) = 0 := by
  have h := mem_span_image_iff p {0, Fin.last d} (north d)
  rw [image_pair] at h
  refine Iff.trans (show p ∈ northFacing d ↔ _ from h) ?_
  simp [dotProduct_north]

theorem isClosed_northFacing (d : ℕ) : IsClosed (northFacing d) := by
  have h : northFacing d = ⋂ i, ⋂ (_ : i ≠ 0), ⋂ (_ : i ≠ Fin.last d),
      {p | p.vec i (Fin.last d) = 0} := by
    ext p
    simp [mem_northFacing_iff]
  rw [h]
  refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq ?_ continuous_const
  exact (continuous_apply _).comp ((continuous_apply i).comp (Z2.Stiefel.continuous_vec _ _))

/-- The change of the sign of one vector of a north-facing frame. -/
def negAt (i : Fin (d + 1)) (p : northFacing d) : northFacing d :=
  ⟨p.1.negAt i, mem_northFacing_iff.2 fun j h0 h1 => by
    have h := mem_northFacing_iff.1 p.2 j h0 h1
    by_cases hj : j = i
    · subst hj; rw [Z2.Stiefel.negAt_vec_self, Pi.neg_apply, h, neg_zero]
    · rw [Z2.Stiefel.negAt_vec_of_ne _ hj, h]⟩

/-- The order of the vectors `v₀, …, v_d`, from the one with the most coordinates to the one with
none: `v₀, v_{d-1}, …, v₁, v_d`. -/
def northPerm (d : ℕ) : Equiv.Perm (Fin (d + 1)) :=
  Function.Involutive.toPerm
    (fun i => if h : i = 0 ∨ i = Fin.last d then i else
      ⟨d - i, by have := i.isLt; omega⟩) fun i => by
    by_cases h : i = 0 ∨ i = Fin.last d
    · simp only [h, ↓reduceDIte]
    · have h1 : ¬(i : ℕ) = 0 := fun e => h (Or.inl (Fin.ext e))
      have h2 : ¬(i : ℕ) = d := fun e => h (Or.inr (Fin.ext e))
      have hi := i.isLt
      have h' : ¬((⟨d - i, by omega⟩ : Fin (d + 1)) = 0 ∨
          (⟨d - i, by omega⟩ : Fin (d + 1)) = Fin.last d) := by
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
        omega
      simp only [h, ↓reduceDIte, h']
      exact Fin.ext (by simp; omega)

theorem northPerm_apply_of_ne {i : Fin (d + 1)} (h0 : i ≠ 0) (h1 : i ≠ Fin.last d) :
    (northPerm d i : ℕ) = d - i := by
  simp [northPerm, h0, h1]

/-- The numbers of linear conditions on `v₁, …, v_d`: there are `i` conditions on `v_i` for
`1 ≤ i < d`, and none on `v_d`. -/
def condCount (d : ℕ) (j : Fin d) : ℕ := if (j : ℕ) + 1 = d then 0 else j + 1

/-- **Borsuk–Ulam for north-facing frames.** A continuous map `f` from the north-facing frames of
`ℝ^{d+1}` to `ℝ^d` that is odd in `v₀` and invariant under the signs of `v₁, …, v_d` has a zero
`(v₀, …, v_d)` such that, for `1 ≤ i < d`, the vector `v_i` is orthogonal to `q_j` for `j ≤ i - 2`.
-/
theorem exists_zero_northFacing (q : ℕ → Fin (d + 1) → ℝ) (f : northFacing d → Fin d → ℝ)
    (hf : Continuous f) (hodd : ∀ p, f (negAt 0 p) = -f p)
    (hinv : ∀ p, ∀ i ≠ 0, f (negAt i p) = f p) :
    ∃ p, f p = 0 ∧ ∀ (i : Fin (d + 1)) (j : ℕ), i ≠ Fin.last d → j + 1 < i →
      p.1.vec i ⬝ᵥ q j = 0 := by
  have key (i : Fin (d + 1)) (h0 : i ≠ 0) (h1 : i ≠ Fin.last d) :
      (Fin.cons d (condCount d) : Fin (d + 1) → ℕ) i = i := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 h0
    have : ¬(j : ℕ) + 1 = d := fun e => h1 (Fin.ext (by simpa using e))
    simp [condCount, this]
  obtain ⟨p, hp, hc⟩ := Products.exists_zero_stiefel_orthogonal (northPerm d)
    (Fin.cons d (condCount d)) (fun i => by
      by_cases h0 : i = 0
      · subst h0; simp [northPerm]
      · by_cases h1 : i = Fin.last d
        · subst h1
          obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 h0
          have : (j : ℕ) + 1 = d := by simpa using congrArg Fin.val hj
          rw [← hj, Fin.cons_succ, condCount, ite_eq_left this]
          have := (northPerm d j.succ).isLt
          omega
        · rw [key i h0 h1, northPerm_apply_of_ne h0 h1]
          have := i.isLt
          omega)
    0 (fun _ l => if (l : ℕ) = 0 then north d else q (l - 1)) (isClosed_northFacing d)
    (fun p hp i => (negAt i ⟨p, hp⟩).2)
    (fun p hp => mem_northFacing_iff.2 fun i h0 h1 => by
      have h := hp i h0 ⟨0, by rw [key i h0 h1]; exact Nat.pos_of_ne_zero fun e => h0 (Fin.ext e)⟩
      simpa [dotProduct_north] using h)
    f hf (fun p i j => by
      change f (negAt i p) j = _
      by_cases h0 : i = 0
      · subst h0; rw [hodd]; simp; rfl
      · simp [h0, hinv p i h0])
  refine ⟨p, hp, fun i j h1 hj => ?_⟩
  have h0 : i ≠ 0 := fun h => by subst h; simp at hj
  simpa using hc i h0 ⟨j + 1, by rw [key i h0 h1]; exact hj⟩

/-- **Lemma 1 of arXiv:2612.31138.** Let `q₀, …, q_d` be vectors in `ℝ^{d+1}`. Let `f` be a
continuous map from the set `N_{d+1}` of north-facing frames to `ℝ^d` that is odd in `v₀`, that is
`f (-v₀, v₁, …, v_d) = -f (v₀, …, v_d)`, and invariant under the signs of `v₁, …, v_d`. Then there
is a `p ∈ N_{d+1}` with `f p = 0` and `q_i ∈ span {p_d, p₀, …, p_{i+1}}` for all `0 ≤ i ≤ d`.

The invariance cannot be left out (`lemma_1_invariance_needed`), and `p_{i+1}` cannot be left out of
the span (`lemma_1_index_sharp`). -/
theorem lemma_1 (q : Fin (d + 1) → Fin (d + 1) → ℝ) (f : northFacing d → Fin d → ℝ)
    (hf : Continuous f) (hodd : ∀ p, f (negAt 0 p) = -f p)
    (hinv : ∀ p, ∀ i ≠ 0, f (negAt i p) = f p) :
    ∃ p : northFacing d, f p = 0 ∧ ∀ i : Fin (d + 1),
      q i ∈ Submodule.span ℝ (p.1.vec '' {j | j = Fin.last d ∨ (j : ℕ) ≤ i + 1}) := by
  obtain ⟨p, hp, h⟩ := exists_zero_northFacing
    (fun j => if hj : j < d + 1 then q ⟨j, hj⟩ else 0) f hf hodd hinv
  refine ⟨p, hp, fun i => (mem_span_image_iff _ _ _).2 fun j hj => ?_⟩
  simp only [mem_ofPred_eq, not_or, not_le] at hj
  simpa [i.isLt] using h j i hj.1 hj.2

/-- **Lemma 1 of arXiv:2612.31138, the vectors `q₁, …, q_d`.** Under the hypotheses of `lemma_1`,
there is a `p ∈ N_{d+1}` with `f p = 0` and `q_i ∈ span {p_d, p₀, …, p_i}` for all `1 ≤ i ≤ d`. For
`i = 0` and `d ≥ 2` this cannot be added (`lemma_1_index_sharp`). -/
theorem lemma_1_succ (q : Fin (d + 1) → Fin (d + 1) → ℝ) (f : northFacing d → Fin d → ℝ)
    (hf : Continuous f) (hodd : ∀ p, f (negAt 0 p) = -f p)
    (hinv : ∀ p, ∀ i ≠ 0, f (negAt i p) = f p) :
    ∃ p : northFacing d, f p = 0 ∧ ∀ i : Fin (d + 1), i ≠ 0 →
      q i ∈ Submodule.span ℝ (p.1.vec '' {j | j = Fin.last d ∨ j ≤ i}) := by
  -- `lemma_1` for the vectors `q₁, …, q_d, 0`
  obtain ⟨p, hp, h⟩ := lemma_1 (Fin.snoc (fun i : Fin d => q i.succ) 0) f hf hodd hinv
  refine ⟨p, hp, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
  have hj := h j.castSucc
  rw [Fin.snoc_castSucc] at hj
  have hsub : {l : Fin (d + 1) | l = Fin.last d ∨ (l : ℕ) ≤ (j.castSucc : ℕ) + 1} ⊆
      {l | l = Fin.last d ∨ l ≤ j.succ} := fun l hl => hl
  exact Submodule.span_mono (Set.image_mono hsub) hj

end HypercubeHalving
