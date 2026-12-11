module

public import TopComb.PLMfd.Polyhedron

@[expose] public section

/-!
# Polyhedral collapses: prisms collapsed from the top

This file sets up the collapse vocabulary for Zeeman's proof that a ball pair `(B^q, B^m)` of
codimension `≥ 3` has `B^q ↘ B^m` (Zeeman, *Seminar on combinatorial topology*, IHES 1963, Ch. IV,
Lemma 20).

**The model move.** Let `Δ = modelSimplex k` (the standard `k`-simplex in `ℝ^(k+1)`) and let `a ≤ b` be affine functions on
`Δ`, with `a < b` on the open simplex. The **prism**
`prism a b = {(x, t) | x ∈ Δ, a x ≤ t ≤ b x}` collapses from its top onto its **kept part**
`prismKept a b`: the bottom `t = a x` together with the walls over `∂Δ` (some coordinate
`x i = 0`). An **elementary collapse** `X ↘ Y` is the image of this model under an affine map
injective on the prism: `X = Y ∪ φ(prism)` and `φ(prism) ∩ Y = φ(prismKept)`.

* Every move in Zeeman's proof of Lemma 20 is of this form. "Collapse prismwise from the top"
  uses prisms over the simplices of a triangulated base. Zeeman's step "collapse `bA` from `bB`"
  is a simplicial elementary collapse.
* A simplicial elementary collapse is the degenerate case. With `a = 0` and `b` affine, positive
  at the vertex `0` and zero at the other vertices, the prism is the simplex
  `conv(e₀, …, e_k, (e₀, b e₀))`, its top is the facet opposite `e₀`, and the kept part is the
  union of the facets through `e₀` (`prism_eq_simplex` will record this).
* No notion of the boundary of a PL ball (invariance of domain) and no relative interiors are
  needed: the kept part is given by explicit coordinates.

## Main definitions

* `TopComb.prism a b`, `TopComb.prismKept a b`: the model prism and its kept part.
* `TopComb.ElemCollapse X Y`: `X ↘ Y` is an elementary collapse.
* `TopComb.Collapses X Y`: `X ↘ Y`, the reflexive–transitive closure.

## Main results

* `TopComb.prismKept_subset_prism`, `TopComb.isCompact_prism`.
* `TopComb.Collapses.subset`, `TopComb.Collapses.trans`.
* `TopComb.ElemCollapse.union_right`, `TopComb.Collapses.union_right`: a collapse `X ↘ Y` stays a
  collapse after adding a closed set that meets `X` only inside `Y` (Zeeman uses this when he
  collapses the base `I^{q-1}` of the cube in the presence of `X`).

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHES (1963), Ch. III–IV.
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), Ch. 3.
-/

noncomputable section

open Set

namespace TopComb

/-! ### The model prism -/

section Model

/-- The standard `k`-simplex `{x ∈ ℝ^(k+1) | x ≥ 0, ∑ xᵢ = 1}` (the model for the base of a
prism; we avoid the deprecated `stdSimplex`). -/
def modelSimplex (k : ℕ) : Set (Fin (k + 1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem isClosed_modelSimplex (k : ℕ) : IsClosed (modelSimplex k) := by
  have : modelSimplex k = (⋂ i, {x : Fin (k + 1) → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1} := by
    ext x
    simp [modelSimplex]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem modelSimplex_subset_Icc (k : ℕ) :
    modelSimplex k ⊆ Set.Icc (0 : Fin (k + 1) → ℝ) 1 := by
  intro x ⟨h0, h1⟩
  refine ⟨h0, fun i => ?_⟩
  show x i ≤ 1
  rw [← h1]
  exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)

theorem isCompact_modelSimplex (k : ℕ) : IsCompact (modelSimplex k) :=
  isCompact_Icc.of_isClosed_subset (isClosed_modelSimplex k) (modelSimplex_subset_Icc k)

variable {k : ℕ}

/-- The model **prism** over the standard `k`-simplex between the affine functions `a` and
`b`. -/
def prism (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) : Set ((Fin (k + 1) → ℝ) × ℝ) :=
  {p | p.1 ∈ modelSimplex k ∧ a p.1 ≤ p.2 ∧ p.2 ≤ b p.1}

/-- The **kept part** of the model prism under a collapse from the top: the bottom `t = a x`
and the walls over the boundary of the simplex. -/
def prismKept (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) : Set ((Fin (k + 1) → ℝ) × ℝ) :=
  {p | p ∈ prism a b ∧ (p.2 = a p.1 ∨ ∃ i, p.1 i = 0)}

/-- The prism is **admissible** if `a ≤ b` on the simplex and `a < b` on the open simplex. -/
def PrismAdmissible (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) : Prop :=
  (∀ x ∈ modelSimplex k, a x ≤ b x) ∧
    ∀ x ∈ modelSimplex k, (∀ i, 0 < x i) → a x < b x

theorem prismKept_subset_prism (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) :
    prismKept a b ⊆ prism a b :=
  fun _ h => h.1

theorem mem_prism {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ} {p : (Fin (k + 1) → ℝ) × ℝ} :
    p ∈ prism a b ↔ p.1 ∈ modelSimplex k ∧ a p.1 ≤ p.2 ∧ p.2 ≤ b p.1 :=
  Iff.rfl

/-- A point of the prism that is not kept lies over the open simplex, strictly above the
bottom. -/
theorem mem_prism_diff_prismKept {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ}
    {p : (Fin (k + 1) → ℝ) × ℝ} :
    p ∈ prism a b \ prismKept a b ↔
      p.1 ∈ modelSimplex k ∧ (∀ i, 0 < p.1 i) ∧ a p.1 < p.2 ∧ p.2 ≤ b p.1 := by
  constructor
  · rintro ⟨hp, hk⟩
    have h0 : ∀ i, p.1 i ≠ 0 := fun i hi => hk ⟨hp, Or.inr ⟨i, hi⟩⟩
    refine ⟨hp.1, fun i => lt_of_le_of_ne (hp.1.1 i) (h0 i).symm, ?_, hp.2.2⟩
    exact lt_of_le_of_ne hp.2.1 fun h => hk ⟨hp, Or.inl h.symm⟩
  · rintro ⟨hx, hpos, hlt, hle⟩
    refine ⟨⟨hx, hlt.le, hle⟩, ?_⟩
    rintro ⟨-, h | ⟨i, hi⟩⟩
    · exact hlt.ne' h
    · exact (hpos i).ne' hi

theorem isClosed_prism (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) : IsClosed (prism a b) := by
  have ha : Continuous fun p : (Fin (k + 1) → ℝ) × ℝ => a p.1 :=
    a.continuous_of_finiteDimensional.comp continuous_fst
  have hb : Continuous fun p : (Fin (k + 1) → ℝ) × ℝ => b p.1 :=
    b.continuous_of_finiteDimensional.comp continuous_fst
  exact ((isClosed_modelSimplex k).preimage continuous_fst).inter
    ((isClosed_le ha continuous_snd).inter (isClosed_le continuous_snd hb))

theorem isCompact_prism (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) : IsCompact (prism a b) := by
  have hΔ := isCompact_modelSimplex k
  obtain ⟨A, hA⟩ := (hΔ.image a.continuous_of_finiteDimensional).isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ := (hΔ.image b.continuous_of_finiteDimensional).isBounded.subset_closedBall 0
  refine (hΔ.prod (isCompact_Icc (a := -A) (b := B))).of_isClosed_subset (isClosed_prism a b) ?_
  rintro ⟨x, t⟩ ⟨hx, hat, htb⟩
  have h1 := hA (mem_image_of_mem a hx)
  have h2 := hB (mem_image_of_mem b hx)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1 h2
  exact ⟨hx, by linarith [neg_abs_le (a x)], by linarith [le_abs_self (b x)]⟩

theorem isClosed_prismKept (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) : IsClosed (prismKept a b) := by
  have ha : Continuous fun p : (Fin (k + 1) → ℝ) × ℝ => a p.1 :=
    a.continuous_of_finiteDimensional.comp continuous_fst
  have : prismKept a b =
      prism a b ∩ ({p | p.2 = a p.1} ∪ ⋃ i, {p : (Fin (k + 1) → ℝ) × ℝ | p.1 i = 0}) := by
    ext p
    simp only [prismKept, mem_ofPred_eq, mem_inter_iff, mem_union, mem_iUnion]
  rw [this]
  refine (isClosed_prism a b).inter ((isClosed_eq continuous_snd ha).union ?_)
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_const

end Model

/-! ### Elementary collapses and collapses -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Elementary collapse** `X ↘ Y`: `X = Y ∪ φ(prism a b)` for an admissible model prism and an
affine map `φ` injective on it, with `φ(prism a b) ∩ Y = φ(prismKept a b)`. -/
def ElemCollapse (X Y : Set E) : Prop :=
  ∃ (k : ℕ) (φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E) (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ),
    PrismAdmissible a b ∧ InjOn φ (prism a b) ∧ IsClosed Y ∧ X = Y ∪ φ '' prism a b ∧
      φ '' prism a b ∩ Y = φ '' prismKept a b

/-- **Collapse** `X ↘ Y`: a finite sequence of elementary collapses. -/
def Collapses : Set E → Set E → Prop :=
  Relation.ReflTransGen ElemCollapse

theorem ElemCollapse.subset {X Y : Set E} (h : ElemCollapse X Y) : Y ⊆ X := by
  obtain ⟨k, φ, a, b, -, -, -, rfl, -⟩ := h
  exact subset_union_left

theorem ElemCollapse.isClosed {X Y : Set E} (h : ElemCollapse X Y) : IsClosed Y := by
  obtain ⟨k, φ, a, b, -, -, hY, -⟩ := h
  exact hY

theorem ElemCollapse.collapses {X Y : Set E} (h : ElemCollapse X Y) : Collapses X Y :=
  Relation.ReflTransGen.single h

@[refl]
theorem Collapses.refl (X : Set E) : Collapses X X :=
  Relation.ReflTransGen.refl

theorem Collapses.trans {X Y Z : Set E} (h₁ : Collapses X Y) (h₂ : Collapses Y Z) :
    Collapses X Z :=
  Relation.ReflTransGen.trans h₁ h₂

theorem Collapses.subset {X Y : Set E} (h : Collapses X Y) : Y ⊆ X := by
  induction h with
  | refl => exact subset_rfl
  | tail _ hYZ ih => exact hYZ.subset.trans ih

/-- Adding a closed set `W` that meets `X` only inside `Y` preserves an elementary collapse. -/
theorem ElemCollapse.union_right {X Y W : Set E} (h : ElemCollapse X Y) (hW : IsClosed W)
    (hWX : W ∩ X ⊆ Y) : ElemCollapse (X ∪ W) (Y ∪ W) := by
  obtain ⟨k, φ, a, b, had, hinj, hY, rfl, hCY⟩ := h
  refine ⟨k, φ, a, b, had, hinj, hY.union hW, by rw [union_right_comm], ?_⟩
  rw [inter_union_distrib_left, hCY, union_eq_left]
  intro x ⟨hxC, hxW⟩
  rw [← hCY]
  exact ⟨hxC, hWX ⟨hxW, Or.inr hxC⟩⟩

/-- A collapse `X ↘ Y` stays a collapse after adding a closed set `W` that meets `X` only in
`Y`. -/
theorem Collapses.union_right {X Y W : Set E} (h : Collapses X Y) (hW : IsClosed W)
    (hWX : W ∩ X ⊆ Y) : Collapses (X ∪ W) (Y ∪ W) := by
  revert hWX
  induction h with
  | refl => exact fun _ => Collapses.refl _
  | @tail Z Z' hXZ hZZ' ih =>
    intro hWX
    have hZ'Z : Z' ⊆ Z := hZZ'.subset
    have hZX : Z ⊆ X := Collapses.subset hXZ
    refine (ih fun x hx => hZ'Z (hWX hx)).trans (hZZ'.union_right hW fun x hx => ?_).collapses
    exact hWX ⟨hx.1, hZX hx.2⟩

end TopComb
