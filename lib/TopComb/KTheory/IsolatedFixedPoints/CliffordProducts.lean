module

public import TopComb.KTheory.IsolatedFixedPoints.CliffordMatrices

/-!
# Gradings of the Clifford module and their traces

Let `c(v)`, `v ∈ ℂⁿ`, be the Clifford matrices of
`TopComb.KTheory.IsolatedFixedPoints.CliffordMatrices` and let `T` be a real subspace of `ℂⁿ`. A
*grading* for `T` is a matrix `Ω` with `Ω² = 1` which commutes with `c(v)` for `v ∈ T` and
anticommutes with `c(v)` for `v` orthogonal to `T` (`TopComb.Clifford.IsGrading`).

* A grading is determined by `T` up to its sign (`IsGrading.eq_or_eq_neg`).
* If `v₁, …, v_{2k}` is an orthonormal basis of `T`, then `Γ c(v₁) ⋯ c(v_{2k})` is, up to a factor
  `1` or `i`, a grading for `T` (`isGrading_smul_gam_mul_cprod`).
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped Kronecker ComplexConjugate InnerProductSpace

namespace TopComb.Clifford

variable {n : ℕ}

/-! ### Products of Clifford matrices -/

/-- The product of the Clifford matrices of the vectors of a list. -/
def cprod (L : List (EuclideanSpace ℂ (Fin n))) : Matrix (Index n) (Index n) ℂ := (L.map cl).prod

theorem cprod_nil : cprod ([] : List (EuclideanSpace ℂ (Fin n))) = 1 := rfl

theorem cprod_cons (v : EuclideanSpace ℂ (Fin n)) (L : List (EuclideanSpace ℂ (Fin n))) :
    cprod (v :: L) = cl v * cprod L := by rw [cprod, List.map_cons, List.prod_cons, cprod]

theorem cprod_mul_cl {v : EuclideanSpace ℂ (Fin n)} : ∀ {L : List (EuclideanSpace ℂ (Fin n))},
    (∀ w ∈ L, ⟪w, v⟫_ℝ = 0) → cprod L * cl v = (-1 : ℂ) ^ L.length • (cl v * cprod L)
  | [], _ => by rw [cprod_nil, Matrix.one_mul, Matrix.mul_one, List.length_nil, pow_zero, one_smul]
  | w :: L, h => by
    rw [cprod_cons, Matrix.mul_assoc, cprod_mul_cl fun x hx ↦ h x (List.mem_cons_of_mem _ hx),
      Matrix.mul_smul, ← Matrix.mul_assoc, cl_mul_eq_neg (h w List.mem_cons_self), Matrix.neg_mul,
      Matrix.mul_assoc, List.length_cons, pow_succ]
    module

theorem cprod_mul_cl_of_mem {v : EuclideanSpace ℂ (Fin n)} :
    ∀ {L : List (EuclideanSpace ℂ (Fin n))}, L.Pairwise (fun v w ↦ ⟪v, w⟫_ℝ = 0) → v ∈ L →
      cprod L * cl v = -((-1 : ℂ) ^ L.length • (cl v * cprod L))
  | w :: L, hL, hv => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hL
    rcases List.mem_cons.1 hv with rfl | hv
    · rw [cprod_cons, Matrix.mul_assoc,
        cprod_mul_cl fun x hx ↦ (real_inner_comm _ _).trans (h1 x hx),
        Matrix.mul_smul, List.length_cons, pow_succ]
      module
    · rw [cprod_cons, Matrix.mul_assoc, cprod_mul_cl_of_mem h2 hv, Matrix.mul_neg, Matrix.mul_smul,
        ← Matrix.mul_assoc, cl_mul_eq_neg (h1 v hv), Matrix.neg_mul, Matrix.mul_assoc,
        List.length_cons, pow_succ]
      module

theorem gam_mul_cprod : ∀ L : List (EuclideanSpace ℂ (Fin n)),
    gam n * cprod L = (-1 : ℂ) ^ L.length • (cprod L * gam n)
  | [] => by rw [cprod_nil, Matrix.one_mul, Matrix.mul_one, List.length_nil, pow_zero, one_smul]
  | w :: L => by
    rw [cprod_cons, ← Matrix.mul_assoc, gam_mul_cl, Matrix.neg_mul, Matrix.mul_assoc,
      gam_mul_cprod L, Matrix.mul_smul, ← Matrix.mul_assoc, List.length_cons, pow_succ]
    module

/-- The exponent of the sign in the square of a product of `k` Clifford matrices. -/
def squareSign : ℕ → ℕ
  | 0 => 0
  | k + 1 => k + squareSign k

theorem cprod_mul_self : ∀ {L : List (EuclideanSpace ℂ (Fin n))},
    L.Pairwise (fun v w ↦ ⟪v, w⟫_ℝ = 0) → (∀ v ∈ L, ‖v‖ = 1) →
      cprod L * cprod L = (-1 : ℂ) ^ squareSign L.length • 1
  | [], _, _ => by
    rw [cprod_nil, Matrix.one_mul, List.length_nil, squareSign, pow_zero, one_smul]
  | w :: L, hL, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hL
    have hs := cprod_mul_self h2 fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have h3 : cl w * cl w = 1 := by
      rw [cl_mul_self, h w List.mem_cons_self, one_pow, ofReal_one, one_smul]
    rw [cprod_cons, Matrix.mul_assoc, ← Matrix.mul_assoc (cprod L),
      cprod_mul_cl fun x hx ↦ (real_inner_comm _ _).trans (h1 x hx), Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, h3, Matrix.one_mul, smul_smul,
      ← pow_add, List.length_cons, squareSign]

/-! ### Gradings -/

/-- **A grading of the Clifford module for the subspace `T`**: a matrix `Ω` with `Ω² = 1` which
commutes with the Clifford matrices of the vectors in `T` and anticommutes with those of the vectors
orthogonal to `T`. -/
structure IsGrading (T : Submodule ℝ (EuclideanSpace ℂ (Fin n)))
    (Ω : Matrix (Index n) (Index n) ℂ) : Prop where
  mul_self : Ω * Ω = 1
  mul_cl : ∀ v ∈ T, Ω * cl v = cl v * Ω
  mul_cl_orthogonal : ∀ v ∈ Tᗮ, Ω * cl v = -(cl v * Ω)

theorem eq_one_or_neg_one_of_smul {ι : Type*} [DecidableEq ι] [Nonempty ι] {a : ℂ}
    (h : (a * a) • (1 : Matrix ι ι ℂ) = 1) : a = 1 ∨ a = -1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 := congrFun (congrFun h i) i
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
  exact mul_self_eq_one_iff.1 h1

instance Index.instNonempty : ∀ n, Nonempty (Index n)
  | 0 => inferInstanceAs (Nonempty Unit)
  | n + 1 => @instNonemptyProd _ _ (Index.instNonempty n) _

/-- **A grading is determined by the subspace up to its sign.** -/
theorem IsGrading.eq_or_eq_neg {T : Submodule ℝ (EuclideanSpace ℂ (Fin n))}
    {Ω Ω' : Matrix (Index n) (Index n) ℂ} (h : IsGrading T Ω) (h' : IsGrading T Ω') :
    Ω = Ω' ∨ Ω = -Ω' := by
  obtain ⟨a, ha⟩ := exists_eq_smul_one (X := Ω * Ω') fun v ↦ by
    obtain ⟨t, ht, s, hs, rfl⟩ := T.exists_add_mem_mem_orthogonal v
    rw [cl_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      h'.mul_cl t ht, h'.mul_cl_orthogonal s hs, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h.mul_cl t ht, h.mul_cl_orthogonal s hs, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have h1 : Ω = a • Ω' := by
    rw [← Matrix.mul_one Ω, ← h'.mul_self, ← Matrix.mul_assoc, ha, Matrix.smul_mul, Matrix.one_mul]
  have h2 : (a * a) • (1 : Matrix (Index n) (Index n) ℂ) = 1 := by
    rw [← h'.mul_self, ← smul_mul_smul_comm, ← h1, h.mul_self]
    exact h'.mul_self.symm
  rcases eq_one_or_neg_one_of_smul h2 with rfl | rfl
  · exact Or.inl (h1.trans (one_smul _ _))
  · exact Or.inr (h1.trans (neg_one_smul _ _))

/-- The vectors whose Clifford matrix commutes with `X` up to the factor `ε` form a subspace. -/
def commSubmodule (X : Matrix (Index n) (Index n) ℂ) (ε : ℂ) :
    Submodule ℝ (EuclideanSpace ℂ (Fin n)) where
  carrier := {v | X * cl v = ε • (cl v * X)}
  add_mem' {v w} hv hw := by
    change _ = _ at hv hw ⊢
    rw [cl_add, Matrix.mul_add, hv, hw, Matrix.add_mul, smul_add]
  zero_mem' := by
    change _ = _
    rw [cl_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  smul_mem' a v hv := by
    change _ = _ at hv ⊢
    rw [cl_real_smul, Matrix.mul_smul, hv, Matrix.smul_mul, smul_comm]

theorem mem_commSubmodule {X : Matrix (Index n) (Index n) ℂ} {ε : ℂ}
    {v : EuclideanSpace ℂ (Fin n)} : v ∈ commSubmodule X ε ↔ X * cl v = ε • (cl v * X) := Iff.rfl

/-- **The product of the Clifford matrices of an orthonormal family of even length** anticommutes
with the Clifford matrices of the vectors in the span and commutes with those of the vectors
orthogonal to it. -/
theorem cprod_mul_cl_of_mem_span {L : List (EuclideanSpace ℂ (Fin n))}
    (hL : L.Pairwise fun v w ↦ ⟪v, w⟫_ℝ = 0) (he : Even L.length) {v : EuclideanSpace ℂ (Fin n)}
    (hv : v ∈ Submodule.span ℝ {v | v ∈ L}) : cprod L * cl v = -(cl v * cprod L) := by
  have h : Submodule.span ℝ {v | v ∈ L} ≤ commSubmodule (cprod L) (-1) := by
    refine Submodule.span_le.2 fun w hw ↦ ?_
    refine mem_commSubmodule.2 ((cprod_mul_cl_of_mem hL hw).trans ?_)
    rw [he.neg_one_pow, one_smul, neg_one_smul]
  exact (mem_commSubmodule.1 (h hv)).trans (neg_one_smul _ _)

theorem cprod_mul_cl_of_mem_orthogonal {L : List (EuclideanSpace ℂ (Fin n))}
    (he : Even L.length) {v : EuclideanSpace ℂ (Fin n)}
    (hv : v ∈ (Submodule.span ℝ {v | v ∈ L})ᗮ) : cprod L * cl v = cl v * cprod L := by
  rw [cprod_mul_cl fun w hw ↦ hv w (Submodule.subset_span hw), he.neg_one_pow, one_smul]

theorem exists_mul_self_mul_neg_one_pow (s : ℕ) : ∃ μ : ℂ, μ * μ * (-1) ^ s = 1 := by
  rcases Nat.even_or_odd s with h | h
  · exact ⟨1, by rw [h.neg_one_pow, one_mul, one_mul]⟩
  · exact ⟨I, by rw [h.neg_one_pow, I_mul_I, neg_one_mul, neg_neg]⟩

/-- **Existence of gradings.** A multiple of `Γ c(v₁) ⋯ c(v_{2k})` is a grading for the span of the
orthonormal vectors `v₁, …, v_{2k}`. The factor depends only on the square of the product. -/
theorem isGrading_smul_gam_mul_cprod {L : List (EuclideanSpace ℂ (Fin n))}
    (hL : L.Pairwise fun v w ↦ ⟪v, w⟫_ℝ = 0) (he : Even L.length) {s : ℕ}
    (hs : cprod L * cprod L = (-1 : ℂ) ^ s • 1) {μ : ℂ} (hμ : μ * μ * (-1) ^ s = 1) :
    IsGrading (Submodule.span ℝ {v | v ∈ L}) (μ • (gam n * cprod L)) where
  mul_self := by
    have h := gam_mul_cprod L
    rw [he.neg_one_pow, one_smul] at h
    rw [smul_mul_smul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc (cprod L), ← h, Matrix.mul_assoc,
      hs, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, gam_mul_self, smul_smul, hμ, one_smul]
  mul_cl v hv := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, cprod_mul_cl_of_mem_span hL he hv, Matrix.mul_neg,
      ← Matrix.mul_assoc, gam_mul_cl, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.mul_assoc]
  mul_cl_orthogonal v hv := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, cprod_mul_cl_of_mem_orthogonal he hv,
      ← Matrix.mul_assoc, gam_mul_cl, Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_neg]

end TopComb.Clifford
