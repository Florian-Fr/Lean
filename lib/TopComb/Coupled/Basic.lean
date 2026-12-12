module

public import TopComb.Prescribable.Complex
public import TauCeti.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Coupled embeddings and coupled almost-embeddings

We use the rectangular-difference formulation of arXiv:2107.09816, Sections 1 and 2:
the four values satisfy the parallelogram equation exactly when their rectangular difference
vanishes. This includes flat parallelograms. Continuity is imposed on witnesses of
`CoupledEmbeddable` and `CoupledAlmostEmbeddable`, separately from the algebraic predicates.

The printed Definition 1.1 asks instead for a decomposition `V = A ⊕ B` with two parallel edges
in `B` and the other two in `A` (`IsAxisAlignedParallelogram`). Such a parallelogram satisfies the
equation, so every coupled embedding in the equation sense is one in the printed sense
(`IsCoupledEmbedding.isDecompositionCoupledEmbedding`), and existence results carry over.
-/

noncomputable section

namespace TopComb.Coupled

variable {X Y X' Y' V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- The rectangular difference of four values, used throughout arXiv:2107.09816. -/
def rectangularDifference (f : X × Y → V) (x₁ x₂ : X) (y₁ y₂ : Y) : V :=
  f (x₁, y₁) + f (x₂, y₂) - f (x₁, y₂) - f (x₂, y₁)

/-- Vanishing rectangular difference is the parallelogram equation of Lemma 2.3 of
arXiv:2107.09816. -/
theorem rectangularDifference_eq_zero_iff (f : X × Y → V) (x₁ x₂ : X) (y₁ y₂ : Y) :
    rectangularDifference f x₁ x₂ y₁ y₂ = 0 ↔
      f (x₁, y₁) + f (x₂, y₂) = f (x₁, y₂) + f (x₂, y₁) := by
  rw [rectangularDifference, sub_sub, sub_eq_zero]

/-- Interchanging the first pair negates the rectangular difference. -/
theorem rectangularDifference_swap_left (f : X × Y → V) (x₁ x₂ : X) (y₁ y₂ : Y) :
    rectangularDifference f x₂ x₁ y₁ y₂ = -rectangularDifference f x₁ x₂ y₁ y₂ := by
  simp only [rectangularDifference]
  abel

/-- Interchanging the second pair negates the rectangular difference. -/
theorem rectangularDifference_swap_right (f : X × Y → V) (x₁ x₂ : X) (y₁ y₂ : Y) :
    rectangularDifference f x₁ x₂ y₂ y₁ = -rectangularDifference f x₁ x₂ y₁ y₂ := by
  simp only [rectangularDifference]
  abel

/-- Coupled injectivity, in the equation-based sense of arXiv:2107.09816, Section 2.2. -/
def IsCoupledEmbedding (f : X × Y → V) : Prop :=
  ∀ x₁ x₂ y₁ y₂, x₁ ≠ x₂ → y₁ ≠ y₂ → rectangularDifference f x₁ x₂ y₁ y₂ ≠ 0

/-- The disjoint-face version of coupled injectivity, used in Section 4.2 of
arXiv:2107.09816. -/
def IsCoupledAlmostEmbedding {N M : ℕ} (K : Cx N) (L : Cx M)
    (f : K.space × L.space → V) : Prop :=
  ∀ x₁ x₂ y₁ y₂, Disjoint (supp x₁.val) (supp x₂.val) →
    Disjoint (supp y₁.val) (supp y₂.val) → rectangularDifference f x₁ x₂ y₁ y₂ ≠ 0

/-- Coupled injectivity is preserved by injective maps on the factors.
The composition step of Corollary 2.4 of arXiv:2107.09816. -/
theorem IsCoupledEmbedding.comp {f : X × Y → V} (hf : IsCoupledEmbedding f)
    {g : X' → X} {h : Y' → Y} (hg : Function.Injective g) (hh : Function.Injective h) :
    IsCoupledEmbedding (fun z => f (g z.1, h z.2)) := by
  intro x₁ x₂ y₁ y₂ hx hy
  exact hf _ _ _ _ (hg.ne hx) (hh.ne hy)

/-- Distinct points are forced by disjoint nonempty supports in a complex. -/
theorem ne_of_disjoint_supports {N : ℕ} (K : Cx N) {x y : K.space}
    (h : Disjoint (supp x.val) (supp y.val)) : x ≠ y := by
  rintro rfl
  obtain ⟨v, hv⟩ := K.nonempty_of_mem _ x.property.2.2
  exact Finset.disjoint_left.mp h hv hv

/-- Every coupled embedding is a coupled almost-embedding, as used in Section 4.2 of
arXiv:2107.09816. -/
theorem IsCoupledEmbedding.isCoupledAlmostEmbedding {N M : ℕ} {K : Cx N} {L : Cx M}
    {f : K.space × L.space → V} (hf : IsCoupledEmbedding f) :
    IsCoupledAlmostEmbedding K L f := by
  intro x₁ x₂ y₁ y₂ hx hy
  exact hf _ _ _ _ (ne_of_disjoint_supports K hx) (ne_of_disjoint_supports L hy)

/-- Additive maps preserve rectangular differences. -/
theorem rectangularDifference_map (A : V →+ W) (f : X × Y → V)
    (x₁ x₂ : X) (y₁ y₂ : Y) :
    rectangularDifference (fun z => A (f z)) x₁ x₂ y₁ y₂ =
      A (rectangularDifference f x₁ x₂ y₁ y₂) := by
  simp [rectangularDifference]

/-- Injective additive maps preserve coupled injectivity. -/
theorem IsCoupledEmbedding.map {f : X × Y → V} (hf : IsCoupledEmbedding f)
    (A : V →+ W) (hA : Function.Injective A) : IsCoupledEmbedding (fun z => A (f z)) := by
  intro x₁ x₂ y₁ y₂ hx hy hz
  apply hf _ _ _ _ hx hy
  apply hA
  simpa only [rectangularDifference_map, map_zero] using hz

/-- Injective additive maps preserve coupled almost-injectivity. -/
theorem IsCoupledAlmostEmbedding.map {N M : ℕ} {K : Cx N} {L : Cx M}
    {f : K.space × L.space → V} (hf : IsCoupledAlmostEmbedding K L f)
    (A : V →+ W) (hA : Function.Injective A) :
    IsCoupledAlmostEmbedding K L (fun z => A (f z)) := by
  intro x₁ x₂ y₁ y₂ hx hy hz
  apply hf _ _ _ _ hx hy
  apply hA
  simpa only [rectangularDifference_map, map_zero] using hz

/-- For `y₁ ≠ y₂`, the slice difference `x ↦ f(x,y₁) - f(x,y₂)` of a coupled embedding is
injective. Remark 2.10 of arXiv:2107.09816. -/
theorem IsCoupledEmbedding.injective_sub_left {f : X × Y → V} (hf : IsCoupledEmbedding f)
    {y₁ y₂ : Y} (hy : y₁ ≠ y₂) : Function.Injective (fun x => f (x, y₁) - f (x, y₂)) := by
  intro x₁ x₂ h
  by_contra hx
  apply hf x₁ x₂ y₁ y₂ hx hy
  have h' : f (x₁, y₁) - f (x₁, y₂) = f (x₂, y₁) - f (x₂, y₂) := h
  rw [sub_eq_sub_iff_add_eq_add] at h'
  rw [rectangularDifference_eq_zero_iff, h', add_comm]

/-- For `x₁ ≠ x₂`, the slice difference `y ↦ f(x₁,y) - f(x₂,y)` of a coupled embedding is
injective. Remark 2.10 of arXiv:2107.09816. -/
theorem IsCoupledEmbedding.injective_sub_right {f : X × Y → V} (hf : IsCoupledEmbedding f)
    {x₁ x₂ : X} (hx : x₁ ≠ x₂) : Function.Injective (fun y => f (x₁, y) - f (x₂, y)) := by
  intro y₁ y₂ h
  by_contra hy
  apply hf x₁ x₂ y₁ y₂ hx hy
  have h' : f (x₁, y₁) - f (x₂, y₁) = f (x₁, y₂) - f (x₂, y₂) := h
  rw [sub_eq_sub_iff_add_eq_add] at h'
  rw [rectangularDifference_eq_zero_iff, h']

section Decomposition

variable [Module ℝ V]

/-- The axis-aligned parallelogram of Definition 1.1 of arXiv:2107.09816, as printed: for some
decomposition `V = A ⊕ B`, not necessarily orthogonal, the edges `f(x₁,yⱼ) - f(x₂,yⱼ)` lie in `B`
and the edges `f(xᵢ,y₁) - f(xᵢ,y₂)` lie in `A`. -/
def IsAxisAlignedParallelogram (f : X × Y → V) (x₁ x₂ : X) (y₁ y₂ : Y) : Prop :=
  ∃ A B : Submodule ℝ V, IsCompl A B ∧
    f (x₁, y₁) - f (x₂, y₁) ∈ B ∧ f (x₁, y₂) - f (x₂, y₂) ∈ B ∧
    f (x₁, y₁) - f (x₁, y₂) ∈ A ∧ f (x₂, y₁) - f (x₂, y₂) ∈ A

/-- An axis-aligned parallelogram satisfies the parallelogram equation: its rectangular
difference lies in `A` and in `B`. -/
theorem IsAxisAlignedParallelogram.rectangularDifference_eq_zero {f : X × Y → V}
    {x₁ x₂ : X} {y₁ y₂ : Y} (h : IsAxisAlignedParallelogram f x₁ x₂ y₁ y₂) :
    rectangularDifference f x₁ x₂ y₁ y₂ = 0 := by
  obtain ⟨A, B, hAB, hB₁, hB₂, hA₁, hA₂⟩ := h
  have hA : rectangularDifference f x₁ x₂ y₁ y₂ ∈ A := by
    convert A.sub_mem hA₁ hA₂ using 1
    rw [rectangularDifference]
    abel
  have hB : rectangularDifference f x₁ x₂ y₁ y₂ ∈ B := by
    convert B.sub_mem hB₁ hB₂ using 1
    rw [rectangularDifference]
    abel
  exact Submodule.disjoint_def.mp hAB.disjoint _ hA hB

/-- Coupled embedding in the printed sense of Definition 1.1 of arXiv:2107.09816: no two
distinct pairs form an axis-aligned parallelogram. -/
def IsDecompositionCoupledEmbedding (f : X × Y → V) : Prop :=
  ∀ x₁ x₂ y₁ y₂, x₁ ≠ x₂ → y₁ ≠ y₂ → ¬ IsAxisAlignedParallelogram f x₁ x₂ y₁ y₂

/-- Coupled almost-embedding in the printed sense of Definition 4.1 of arXiv:2107.09816: no
two pairs with disjoint supports form an axis-aligned parallelogram. -/
def IsDecompositionCoupledAlmostEmbedding {N M : ℕ} (K : Cx N) (L : Cx M)
    (f : K.space × L.space → V) : Prop :=
  ∀ x₁ x₂ y₁ y₂, Disjoint (supp x₁.val) (supp x₂.val) →
    Disjoint (supp y₁.val) (supp y₂.val) → ¬ IsAxisAlignedParallelogram f x₁ x₂ y₁ y₂

/-- A coupled embedding in the equation sense is one in the printed sense of Definition 1.1 of
arXiv:2107.09816. -/
theorem IsCoupledEmbedding.isDecompositionCoupledEmbedding {f : X × Y → V}
    (hf : IsCoupledEmbedding f) : IsDecompositionCoupledEmbedding f :=
  fun x₁ x₂ y₁ y₂ hx hy h => hf x₁ x₂ y₁ y₂ hx hy h.rectangularDifference_eq_zero

/-- A coupled almost-embedding in the equation sense is one in the printed sense of
Definition 4.1 of arXiv:2107.09816. -/
theorem IsCoupledAlmostEmbedding.isDecompositionCoupledAlmostEmbedding {N M : ℕ} {K : Cx N}
    {L : Cx M} {f : K.space × L.space → V} (hf : IsCoupledAlmostEmbedding K L f) :
    IsDecompositionCoupledAlmostEmbedding K L f :=
  fun x₁ x₂ y₁ y₂ hx hy h => hf x₁ x₂ y₁ y₂ hx hy h.rectangularDifference_eq_zero

end Decomposition

section Continuous

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Existence of a continuous coupled embedding into the stated Euclidean dimension.
This records the upper-bound side of Problem 1.4 of arXiv:2107.09816. -/
def CoupledEmbeddable (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (d : ℕ) : Prop :=
  ∃ f : C(X × Y, EuclideanSpace ℝ (Fin d)), IsCoupledEmbedding f

/-- Existence of a continuous coupled almost-embedding in the sense of Section 4.2 of
arXiv:2107.09816. -/
def CoupledAlmostEmbeddable {N M : ℕ} (K : Cx N) (L : Cx M) (d : ℕ) : Prop :=
  ∃ f : C(K.space × L.space, EuclideanSpace ℝ (Fin d)), IsCoupledAlmostEmbedding K L f

/-- A coupled embedding is a witness for coupled almost-embeddability. -/
theorem CoupledEmbeddable.coupledAlmostEmbeddable {N M d : ℕ} {K : Cx N} {L : Cx M}
    (h : CoupledEmbeddable K.space L.space d) : CoupledAlmostEmbeddable K L d := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.isCoupledAlmostEmbedding⟩

/-- Adding target coordinates preserves coupled embeddability, including dimension zero.
This is the dimension monotonicity used in Theorem 1.9 of arXiv:2107.09816. -/
theorem CoupledEmbeddable.mono {d e : ℕ} (h : CoupledEmbeddable X Y d) (hde : d ≤ e) :
    CoupledEmbeddable X Y e := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨A⟩ : Nonempty (EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin e)) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hde)
  exact ⟨⟨fun z => A (f z), A.continuous.comp f.continuous⟩,
    hf.map A.toLinearMap.toAddMonoidHom A.injective⟩

/-- Adding target coordinates preserves coupled almost-embeddability, including dimension zero.
This is the dimension monotonicity used in Theorem 1.9 of arXiv:2107.09816. -/
theorem CoupledAlmostEmbeddable.mono {N M d e : ℕ} {K : Cx N} {L : Cx M}
    (h : CoupledAlmostEmbeddable K L d) (hde : d ≤ e) : CoupledAlmostEmbeddable K L e := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨A⟩ : Nonempty (EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin e)) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hde)
  exact ⟨⟨fun z => A (f z), A.continuous.comp f.continuous⟩,
    hf.map A.toLinearMap.toAddMonoidHom A.injective⟩

/-- Existence results for coupled embeddings hold for the printed Definition 1.1 of
arXiv:2107.09816. -/
theorem CoupledEmbeddable.exists_decomposition {d : ℕ} (h : CoupledEmbeddable X Y d) :
    ∃ f : C(X × Y, EuclideanSpace ℝ (Fin d)), IsDecompositionCoupledEmbedding f := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.isDecompositionCoupledEmbedding⟩

/-- Existence results for coupled almost-embeddings hold for the printed Definition 4.1 of
arXiv:2107.09816. -/
theorem CoupledAlmostEmbeddable.exists_decomposition {N M d : ℕ} {K : Cx N} {L : Cx M}
    (h : CoupledAlmostEmbeddable K L d) :
    ∃ f : C(K.space × L.space, EuclideanSpace ℝ (Fin d)),
      IsDecompositionCoupledAlmostEmbedding K L f := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.isDecompositionCoupledAlmostEmbedding⟩

end Continuous

end TopComb.Coupled
