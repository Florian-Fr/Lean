module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UrysohnsLemma
public import TauCeti.AlgebraicTopology.JamesReducedProduct.Filtration
public import TopComb.LoopHomology.James.CoherentProduct

@[expose] public section

/-!
# The James reduced product of a compact Hausdorff space is a Hausdorff topological monoid

Let `X` be a compact Hausdorff space with a point `x₀`.

* `TauCeti.JamesReducedProduct.t2Space`: `J(X)` is a Hausdorff space. For functions
  `φ₀, φ₁, …` on `X` with value `0` at `x₀`, the matrices `T(x) = 1 + ∑ φᵢ(x) E_{i, i + 1}` define a
  continuous homomorphism of `J(X)` to a monoid of matrices. The entry in the upper right corner of
  the image of a word of length `m` is `φ₀(x₁) ⋯ φ_{m - 1}(x_m)`, and it is zero for shorter words.
  So these homomorphisms separate the words.
* `TauCeti.JamesReducedProduct.isCoherentWith_filtration`: the topology of `J(X)` is coherent with
  the compact subsets `J_r(X)`.
* `TauCeti.JamesReducedProduct.continuousMul`: the multiplication of `J(X)` is continuous for the
  product topology of `J(X) × J(X)`.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. 62 (1955), 170–197.
-/

noncomputable section

open Set Topology

universe u

namespace TauCeti.JamesReducedProduct

variable {X : Type u} {x₀ : X}

section Matrices

variable (φ : ℕ → X → ℝ) (m : ℕ)

/-- The matrix `1 + ∑ᵢ φᵢ(x) E_{i, i + 1}` of size `m + 1`. -/
def letterMatrix (x : X) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j ↦ if j = i then 1 else if (j : ℕ) = i + 1 then φ i x else 0

/-- The product `φ_a(x₁) φ_{a + 1}(x₂) ⋯` for a list `x₁, x₂, …`. -/
def coeffProd (a : ℕ) : List X → ℝ
  | [] => 1
  | x :: l => φ a x * coeffProd (a + 1) l

variable {φ m}

theorem letterMatrix_mul_apply_last (x : X) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {a : ℕ}
    (ha : a < m) (j : Fin (m + 1)) :
    (letterMatrix φ m x * M) ⟨a, by omega⟩ j =
      M ⟨a, by omega⟩ j + φ a x * M ⟨a + 1, by omega⟩ j := by
  have hne : (⟨a, by omega⟩ : Fin (m + 1)) ≠ ⟨a + 1, by omega⟩ := by simp
  rw [Matrix.mul_apply, Finset.sum_eq_add_of_mem _ _ (Finset.mem_univ _) (Finset.mem_univ _) hne]
  · simp [letterMatrix]
  · intro c _ hc
    have h₁ : c ≠ ⟨a, by omega⟩ := hc.1
    have h₂ : (c : ℕ) ≠ a + 1 := fun h ↦ hc.2 (Fin.ext h)
    simp [letterMatrix, h₁, h₂]

theorem prod_letterMatrix_apply_of_lt (l : List X) {a : ℕ} (h : a + l.length < m) :
    (l.map (letterMatrix φ m)).prod ⟨a, by omega⟩ (Fin.last m) = 0 := by
  induction l generalizing a with
  | nil =>
    rw [List.map_nil, List.prod_nil, Matrix.one_apply_ne]
    exact fun e ↦ by simp [Fin.ext_iff] at e h; omega
  | cons x l ih =>
    rw [List.length_cons] at h
    rw [List.map_cons, List.prod_cons, letterMatrix_mul_apply_last x _ (by omega),
      ih (by omega), ih (by omega), mul_zero, add_zero]

theorem prod_letterMatrix_apply (l : List X) {a : ℕ} (h : a + l.length = m) :
    (l.map (letterMatrix φ m)).prod ⟨a, by omega⟩ (Fin.last m) = coeffProd φ a l := by
  induction l generalizing a with
  | nil =>
    have e : (⟨a, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simpa using h)
    rw [List.map_nil, List.prod_nil, e, Matrix.one_apply_eq, coeffProd]
  | cons x l ih =>
    rw [List.length_cons] at h
    rw [List.map_cons, List.prod_cons, letterMatrix_mul_apply_last x _ (by omega),
      prod_letterMatrix_apply_of_lt l (a := a) (by omega), ih (a := a + 1) (by omega), zero_add,
      coeffProd]

theorem coeffProd_eq_one {a : ℕ} {l : List X}
    (h : ∀ (i : ℕ) (hi : i < l.length), φ (a + i) l[i] = 1) : coeffProd φ a l = 1 := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    have h₀ : φ a x = 1 := h 0 (by simp)
    rw [coeffProd, h₀, one_mul]
    refine ih fun i hi ↦ ?_
    have hi' := h (i + 1) (by simpa using hi)
    rwa [List.getElem_cons_succ, show a + (i + 1) = a + 1 + i by omega] at hi'

theorem coeffProd_eq_zero {a : ℕ} {l : List X} {i : ℕ} (hi : i < l.length)
    (h : φ (a + i) l[i] = 0) : coeffProd φ a l = 0 := by
  induction l generalizing a i with
  | nil => simp at hi
  | cons x l ih =>
    rw [coeffProd]
    cases i with
    | zero => rw [show φ a x = 0 from h, zero_mul]
    | succ i =>
      rw [ih (i := i) (by simpa using hi) (by simpa [add_assoc, add_comm 1 i] using h), mul_zero]

end Matrices

variable [TopologicalSpace X]

/-- The homomorphism of `J(X)` to matrices given by functions `φᵢ` with `φᵢ(x₀) = 0`. -/
def matrixHom (φ : ℕ → C(X, ℝ)) (hφ : ∀ i, φ i x₀ = 0) (m : ℕ) :
    JamesReducedProduct X x₀ →ₜ* Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  lift ⟨letterMatrix (fun i ↦ φ i) m, by
    refine continuous_matrix fun i j ↦ ?_
    unfold letterMatrix
    split_ifs <;> fun_prop⟩ (by
      ext i j
      simp [letterMatrix, hφ, Matrix.one_apply, eq_comm])

theorem matrixHom_mk (φ : ℕ → C(X, ℝ)) (hφ : ∀ i, φ i x₀ = 0) (m : ℕ) {n : ℕ} (v : Fin n → X) :
    matrixHom φ hφ m (mk v) = ((List.ofFn v).map (letterMatrix (fun i ↦ φ i) m)).prod := by
  rw [matrixHom, lift_mk, List.map_ofFn]
  rfl

omit [TopologicalSpace X] in
/-- Every element of `J(X)` is represented by a word without the letter `x₀`. -/
theorem exists_mk_eq_forall_ne (w : JamesReducedProduct X x₀) :
    ∃ (n : ℕ) (v : Fin n → X), (∀ i, v i ≠ x₀) ∧ mk v = w := by
  classical
  obtain ⟨v, hv⟩ := exists_mk_eq_of_length_le (le_refl (length w))
  refine ⟨_, v, ?_, hv⟩
  have h : (Finset.univ.filter fun i ↦ v i ≠ x₀).card =
      (Finset.univ : Finset (Fin (length w))).card := by
    rw [Finset.card_fin, ← length_mk, hv]
  exact fun i ↦ Finset.card_filter_eq_iff.1 h i (Finset.mem_univ i)

variable [CompactSpace X] [T2Space X]

/-- Two different words, the first of which is not longer than the second one, are separated by a
continuous function. -/
theorem exists_separating {n m : ℕ} (hnm : n ≤ m) {v : Fin n → X} {v' : Fin m → X}
    (hv' : ∀ i, v' i ≠ x₀) (hne : (mk v : JamesReducedProduct X x₀) ≠ mk v') :
    ∃ f : JamesReducedProduct X x₀ → ℝ, Continuous f ∧ f (mk v) ≠ f (mk v') := by
  have key (i : ℕ) : ∃ g : C(X, ℝ), g x₀ = 0 ∧ ∀ hi : i < m, g (v' ⟨i, hi⟩) = 1 ∧
      ∀ hi' : i < n, v ⟨i, hi'⟩ ≠ v' ⟨i, hi⟩ → g (v ⟨i, hi'⟩) = 0 := by
    by_cases hi : i < m
    · let s : Set X := insert x₀ {y | y ≠ v' ⟨i, hi⟩ ∧ ∃ hi' : i < n, v ⟨i, hi'⟩ = y}
      have hs : s.Finite := by
        refine Set.Finite.insert _ (Set.Subsingleton.finite ?_)
        rintro _ ⟨-, _, rfl⟩ _ ⟨-, _, rfl⟩
        rfl
      obtain ⟨g, h₀, h₁, -⟩ := exists_continuous_zero_one_of_isClosed hs.isClosed
        (isClosed_singleton (x := v' ⟨i, hi⟩)) (disjoint_singleton_right.2 (by
          rintro (h | h)
          · exact hv' _ h
          · exact h.1 rfl))
      exact ⟨g, h₀ (mem_insert _ _), fun _ ↦ ⟨h₁ rfl, fun hi' h ↦ h₀ (.inr ⟨h, hi', rfl⟩)⟩⟩
    · exact ⟨0, rfl, fun h ↦ absurd h hi⟩
  choose φ h₀ h using key
  refine ⟨fun w ↦ matrixHom φ h₀ m w 0 (Fin.last m),
    (matrixHom φ h₀ m).continuous_toFun.matrix_elem _ _, ?_⟩
  have h₁ : matrixHom φ h₀ m (mk v') 0 (Fin.last m) = 1 := by
    rw [matrixHom_mk]
    refine (prod_letterMatrix_apply (a := 0) _ (by simp)).trans (coeffProd_eq_one fun i hi ↦ ?_)
    rw [List.length_ofFn] at hi
    simpa using (h i hi).1
  have h₂ : matrixHom φ h₀ m (mk v) 0 (Fin.last m) = 0 := by
    rw [matrixHom_mk]
    rcases hnm.lt_or_eq with hlt | rfl
    · exact prod_letterMatrix_apply_of_lt (a := 0) _ (by simpa using hlt)
    · obtain ⟨i, hi⟩ : ∃ i, v i ≠ v' i := by
        by_contra! hall
        exact hne (congrArg mk (funext hall))
      refine (prod_letterMatrix_apply (a := 0) _ (by simp)).trans
        (coeffProd_eq_zero (i := i) (by simp) ?_)
      simpa using (h i i.2).2 i.2 hi
  simp only [h₁, h₂]
  exact zero_ne_one

/-- **The James reduced product of a compact Hausdorff space is a Hausdorff space.** -/
instance t2Space : T2Space (JamesReducedProduct X x₀) := by
  refine ⟨fun w w' hne ↦ ?_⟩
  obtain ⟨n, v, hv, rfl⟩ := exists_mk_eq_forall_ne w
  obtain ⟨m, v', hv', rfl⟩ := exists_mk_eq_forall_ne w'
  rcases le_total n m with h | h
  · obtain ⟨f, hf, hf'⟩ := exists_separating h hv' hne
    exact separated_by_continuous hf hf'
  · obtain ⟨f, hf, hf'⟩ := exists_separating h hv hne.symm
    exact separated_by_continuous hf hf'.symm

variable (X x₀) in
omit [CompactSpace X] [T2Space X] in
/-- The topology of `J(X)` is coherent with the subsets `J_r(X)`. -/
theorem isCoherentWith_filtration : IsCoherentWith (range (filtration X x₀)) := by
  refine .of_isClosed fun t ht ↦ isClosed_iff.2 fun n S g ↦ ?_
  exact (ht _ (mem_range_self n)).preimage
    (f := fun s ↦ (⟨mk (g s), mk_mem_filtration _⟩ : filtration X x₀ n))
    ((continuous_mk g.continuous).subtype_mk _)

/-- **The multiplication of the James reduced product of a compact Hausdorff space is
continuous.** -/
instance continuousMul : ContinuousMul (JamesReducedProduct X x₀) := by
  have hc := isCoherentWith_filtration X x₀
  refine ⟨(hc.prod_of_isCompact filtration_monotone filtration_monotone isCompact_filtration
    isCompact_filtration hc iUnion_filtration iUnion_filtration).continuous_iff.2
      (forall_mem_range.2 fun n ↦ ?_)⟩
  let p : (Fin n → X) × (Fin n → X) → JamesReducedProduct X x₀ × JamesReducedProduct X x₀ :=
    fun q ↦ (mk q.1, mk q.2)
  have hp : Continuous p := (continuous_mk continuous_fst).prodMk (continuous_mk continuous_snd)
  have hr : filtration X x₀ n ×ˢ filtration X x₀ n = range p := by
    rw [← range_mk, ← range_prodMap]
    rfl
  rw [hr, continuousOn_iff_continuous_domRestrict]
  have hq : IsQuotientMap (rangeFactorization p) :=
    (hp.subtype_mk _).isClosedMap.isQuotientMap (hp.subtype_mk _) rangeFactorization_surjective
  refine hq.continuous_iff.2 ?_
  have h : Continuous fun q : (Fin n → X) × (Fin n → X) ↦
      (mk (Fin.append q.1 q.2) : JamesReducedProduct X x₀) :=
    continuous_mk (Fin.continuous_append n n)
  convert h using 2 with q
  exact (mk_append q.1 q.2).symm

end TauCeti.JamesReducedProduct
