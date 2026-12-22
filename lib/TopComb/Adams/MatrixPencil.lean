module

public import TopComb.Adams.OddGL
import TopComb.BorsukUlam

/-!
# Real subspaces of nonsingular complex matrices

For the complex case of Adams, Lax and Phillips, *On matrices whose real
linear combinations are nonsingular* (1965), write `v` for the exponent of
two in the size of the matrices. Restricting a real pencil to coefficient
spheres of odd dimension bounds its dimension by `2v + 3`, hence by `2v + 2`
for pencils of even dimension. For matrices of odd size the determinant
gives an odd complex-valued function and the bound is two.
-/

@[expose] public section

noncomputable section

namespace TopComb.Adams

open Examples Matrix Module

/-- A real-linear pencil of size `a` with `m` parameters, nonsingular
on every nonzero real parameter vector. -/
def HasComplexPencil (a m : ℕ) : Prop :=
  ∃ L : (Fin m → ℝ) →ₗ[ℝ] Matrix (Fin a) (Fin a) ℂ, ∀ x, x ≠ 0 → (L x).det ≠ 0

variable {a m n : ℕ}

/-- The parameter map of a nonsingular pencil of positive size is injective. -/
theorem pencil_injective (ha : 0 < a)
    {L : (Fin m → ℝ) →ₗ[ℝ] Matrix (Fin a) (Fin a) ℂ}
    (h : ∀ x, x ≠ 0 → (L x).det ≠ 0) : Function.Injective L := by
  let _ : NeZero a := ⟨ha.ne'⟩
  intro x y hxy
  by_contra hne
  exact h _ (sub_ne_zero.mpr hne) (by rw [map_sub, hxy, sub_self, det_zero])

/-- A pencil amounts to a subspace of the same real dimension all of whose
nonzero matrices are invertible. -/
theorem hasComplexPencil_iff_subspace (ha : 0 < a) :
    HasComplexPencil a m ↔
      ∃ V : Submodule ℝ (Matrix (Fin a) (Fin a) ℂ), finrank ℝ V = m ∧
        ∀ A ∈ V, A ≠ 0 → A.det ≠ 0 := by
  constructor
  · rintro ⟨L, h⟩
    refine ⟨L.range, ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj (pencil_injective ha h), finrank_pi, Fintype.card_fin]
    · rintro _ ⟨x, rfl⟩ hx
      exact h x (fun e => hx (e ▸ map_zero L))
  · rintro ⟨V, hdim, h⟩
    let e := LinearEquiv.ofFinrankEq (R := ℝ) (Fin m → ℝ) V
      (by rw [hdim, finrank_pi, Fintype.card_fin])
    refine ⟨V.subtype.comp e.toLinearMap, fun x hx => h _ (e x).property ?_⟩
    exact fun hzero => hx (e.map_eq_zero_iff.mp (Subtype.ext hzero))

/-- Restriction to a subspace of the parameter space. -/
theorem HasComplexPencil.restrict (h : HasComplexPencil a m) (hn : n ≤ m) :
    HasComplexPencil a n := by
  obtain ⟨L, hL⟩ := h
  let e := LinearEquiv.ofFinrankEq (R := ℝ) ((Fin n → ℝ) × (Fin (m - n) → ℝ))
    (Fin m → ℝ) (by simp only [finrank_prod, finrank_pi, Fintype.card_fin]; omega)
  let i := LinearMap.inl ℝ (Fin n → ℝ) (Fin (m - n) → ℝ)
  refine ⟨(L.comp e.toLinearMap).comp i, fun x hx => hL (e (i x)) ?_⟩
  intro hz
  exact hx (congrArg Prod.fst (e.map_eq_zero_iff.mp hz))

/-- Restricting a pencil to the unit sphere gives a continuous odd family. -/
theorem HasComplexPencil.oddGL (h : HasComplexPencil a (n + 1)) :
    Nonempty (OddGL ℂ n a) := by
  obtain ⟨L, hL⟩ := h
  let e := EuclideanSpace.equiv (Fin (n + 1)) ℝ
  refine ⟨⟨⟨fun x => L (e x.val),
    L.continuous_of_finiteDimensional.comp (e.continuous.comp continuous_subtype_val)⟩,
    fun x => hL _ (fun hz => ne_zero_of_mem_unit_sphere x (e.map_eq_zero_iff.mp hz)), ?_⟩⟩
  intro x
  change L (e (-x.val)) = -L (e x.val)
  rw [map_neg, map_neg]

/-- Divisibility obstruction for an even number of parameters. -/
theorem HasComplexPencil.two_pow_dvd (h : HasComplexPencil a m)
    {k : ℕ} (hm : 2 * k + 2 ≤ m) : 2 ^ k ∣ a := by
  obtain ⟨M⟩ := (h.restrict hm).oddGL
  exact two_pow_dvd_of_oddGL_complex M

/-- Dimension bound from odd-dimensional coefficient spheres. -/
theorem HasComplexPencil.dim_le (h : HasComplexPencil a m) (ha : 0 < a) :
    m ≤ 2 * a.factorization 2 + 3 := by
  by_contra! hlt
  have hdiv := h.two_pow_dvd (k := a.factorization 2 + 1) (by omega)
  exact Nat.not_succ_le_self _ ((Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp hdiv)

/-- Sharp upper bound for pencils with an even number of parameters. -/
theorem HasComplexPencil.dim_le_of_even (h : HasComplexPencil a m) (ha : 0 < a)
    (hm : Even m) : m ≤ 2 * a.factorization 2 + 2 := by
  obtain ⟨k, hk⟩ := hm
  have := h.dim_le ha
  omega

/-- For odd size the complex determinant excludes even a three-parameter pencil. -/
theorem HasComplexPencil.dim_le_two_of_odd_size (h : HasComplexPencil a m) (ha : Odd a) :
    m ≤ 2 := by
  by_contra! hlt
  obtain ⟨M⟩ := (h.restrict (show 2 + 1 ≤ m by omega)).oddGL
  obtain ⟨x, hx⟩ := BorsukUlam.exists_zero_of_odd_finrank (n := 2)
    (f := fun x => (M.toFun x).det) Complex.finrank_real_complex.le
    M.toFun.continuous.matrix_det (by
      intro x
      rw [M.map_neg, det_neg, Fintype.card_fin, ha.neg_one_pow, neg_one_mul])
  exact M.det_ne_zero x hx

end TopComb.Adams
