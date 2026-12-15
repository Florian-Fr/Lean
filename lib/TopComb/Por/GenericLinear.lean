module

public import TopComb.Por.Generic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# A generic affine map puts the lifts of points in general position

Let `x i ∈ ℝ^d` (`i < N`) be points such that any at most `d + 1` of them are affinely
independent. Then there is an invertible affine map `y ↦ A y + b` after which the lifted points
`(1, A x i + b)` are in general position in the sense of `GP`: for every `p ≤ d + 1`, the first
`p` coordinates of any `p` of them are linearly independent (`exists_affine_GP`).

Each condition is a nonzero determinant whose entries are affine in `(A, b)`; such a condition
defines an open dense set (`dense_det_ne_zero`, by the argument of `Generic`: along a line the
determinant is a polynomial). It is not empty: for affinely independent `x (s 0), …, x (s (p - 1))`,
an affine map sending `x (s 0)` to `0` and `x (s a)` to the unit vector `e_{a - 1}` makes the
matrix lower triangular with unit diagonal. The finitely many open dense sets meet.
-/

noncomputable section

open Finset Polynomial
open scoped Matrix

namespace TopComb

namespace GenericLinear

/-- A determinant whose entries are affine functions of a parameter, nonzero somewhere, is
nonzero on an open dense set of parameters. -/
theorem dense_det_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℕ}
    (M : V → Matrix (Fin p) (Fin p) ℝ) (hc : Continuous M)
    (hM : ∀ a b : V, ∀ τ : ℝ, ∀ i j, M (a + τ • (b - a)) i j = M a i j + τ * (M b i j - M a i j))
    (h : ∃ a, (M a).det ≠ 0) : IsOpen {a | (M a).det ≠ 0} ∧ Dense {a | (M a).det ≠ 0} := by
  have hdc : Continuous fun a => (M a).det := hc.matrix_det
  refine ⟨isOpen_ne_fun hdc continuous_const, ?_⟩
  rw [dense_iff_inter_open]
  rintro U hU ⟨a₀, ha₀⟩
  by_contra hne
  obtain ⟨a₁, h1⟩ := h
  set P : ℝ[X] := (Matrix.of fun i j => C (M a₀ i j) + X * C (M a₁ i j - M a₀ i j)).det with hP
  have heval : ∀ τ : ℝ, P.eval τ = (M (a₀ + τ • (a₁ - a₀))).det := fun τ => by
    rw [hP, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [hM]
  have hcl : Continuous fun τ : ℝ => a₀ + τ • (a₁ - a₀) := by fun_prop
  have hmem : (fun τ : ℝ => a₀ + τ • (a₁ - a₀)) ⁻¹' U ∈ nhds (0 : ℝ) :=
    hcl.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds ha₀)
  have hP0 : P = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((infinite_of_mem_nhds _ hmem).mono fun τ hτ => ?_)
    simp only [Set.mem_ofPred_eq, IsRoot.def, heval]
    by_contra hd
    exact hne ⟨_, hτ, hd⟩
  have := heval 1
  rw [hP0, eval_zero, one_smul, add_sub_cancel] at this
  exact h1 this.symm

variable {d : ℕ}

/-- The parameters `(A, b)` of an affine map of `ℝ^d`. -/
abbrev Prm (d : ℕ) := (Fin d → Fin d → ℝ) × (Fin d → ℝ)

/-- The affine map `y ↦ A y + b`. -/
def aff (a : Prm d) (y : Fin d → ℝ) : Fin d → ℝ := fun j => ∑ k, a.1 j k * y k + a.2 j

theorem aff_line (a b : Prm d) (τ : ℝ) (y : Fin d → ℝ) (j : Fin d) :
    aff (a + τ • (b - a)) y j = aff a y j + τ * (aff b y j - aff a y j) := by
  simp only [aff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have : ∀ k, (a.1 j k + τ * (b.1 j k - a.1 j k)) * y k =
      a.1 j k * y k + τ * (b.1 j k * y k - a.1 j k * y k) := fun k => by ring
  rw [sum_congr rfl fun k _ => this k, sum_add_distrib, ← mul_sum, sum_sub_distrib]
  ring

theorem continuous_aff {N : ℕ} (x : Fin N → Fin d → ℝ) (i : Fin N) (j : Fin d) :
    Continuous fun a : Prm d => aff a (x i) j := by
  unfold aff
  fun_prop

/-- The prefix matrix of the lifted images. -/
def affMat {N p : ℕ} (x : Fin N → Fin d → ℝ) (s : Fin p → Fin N) (a : Prm d) :
    Matrix (Fin p) (Fin p) ℝ :=
  prefMat (lift fun i => aff a (x i)) s

theorem affMat_line {N p : ℕ} (x : Fin N → Fin d → ℝ) (s : Fin p → Fin N) (a b : Prm d)
    (τ : ℝ) (i j : Fin p) : affMat x s (a + τ • (b - a)) i j =
      affMat x s a i j + τ * (affMat x s b i j - affMat x s a i j) := by
  simp only [affMat, prefMat, lift]
  split_ifs with h1 h2
  · ring
  · exact aff_line a b τ _ _
  · ring

theorem continuous_affMat {N p : ℕ} (x : Fin N → Fin d → ℝ) (s : Fin p → Fin N) :
    Continuous (affMat x s) := by
  refine continuous_pi fun i => continuous_pi fun t => ?_
  simp only [affMat, prefMat, lift]
  split_ifs
  · exact continuous_const
  · exact continuous_aff x _ _
  · exact continuous_const

/-- For affinely independent points, some affine map makes the prefix matrix lower triangular
with unit diagonal. -/
theorem exists_affMat_det_ne_zero {N p : ℕ} (hp : p ≤ d + 1) (x : Fin N → Fin d → ℝ)
    (s : Fin p → Fin N) (hs : AffineIndependent ℝ (x ∘ s)) : ∃ a, (affMat x s a).det ≠ 0 := by
  rcases p with _ | p
  · exact ⟨0, by simp⟩
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ (x ∘ s) 0).1 hs
  set v : {i : Fin (p + 1) // i ≠ 0} → Fin d → ℝ := fun i => x (s i) - x (s 0) with hv
  have hli' : LinearIndependent ℝ v := hli
  set tgt : {i : Fin (p + 1) // i ≠ 0} → Fin d → ℝ := fun i =>
    Pi.single (⟨(i : Fin (p + 1)) - 1, by have := i.1.2; omega⟩ : Fin d) 1 with htgt
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend
    ((Finsupp.linearCombination ℝ tgt).comp hli'.repr)
  have hφv : ∀ i, φ (v i) = tgt i := fun i => by
    have := congrArg (fun g => g ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩) hφ
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [this, hli'.repr_eq_single i _ rfl, Finsupp.linearCombination_single, one_smul]
  refine ⟨(fun j k => LinearMap.toMatrix' φ j k, -φ (x (s 0))), ?_⟩
  have haff : ∀ y, aff (fun j k => LinearMap.toMatrix' φ j k, -φ (x (s 0))) y =
      φ (y - x (s 0)) := fun y => by
    funext j
    have := congrFun (LinearMap.toMatrix'_mulVec φ y) j
    simp only [Matrix.mulVec, dotProduct] at this
    simp only [aff, this, map_sub, Pi.sub_apply, Pi.neg_apply]
    ring
  have hentry : ∀ a t : Fin (p + 1), affMat x s
      (fun j k => LinearMap.toMatrix' φ j k, -φ (x (s 0))) a t =
        if (t : ℕ) = 0 then 1 else if a = t then 1 else 0 := by
    intro a t
    simp only [affMat, prefMat, lift, haff]
    by_cases ht : (t : ℕ) = 0
    · simp [ht]
    · have htd : (t : ℕ) - 1 < d := by omega
      simp only [ht, ↓reduceIte, htd, dite_true]
      by_cases ha : a = 0
      · subst ha
        simp only [sub_self, map_zero, Pi.zero_apply]
        rw [ite_eq_right]
        intro h
        exact ht (by rw [← h]; rfl)
      · have := hφv ⟨a, ha⟩
        simp only [hv] at this
        rw [this, htgt]
        have ha' : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
        by_cases hat : a = t
        · subst hat
          simp
        · have h1 : (t : ℕ) - 1 ≠ (a : ℕ) - 1 := fun h => hat (Fin.ext (by omega))
          simp [Fin.ext_iff, h1, hat]
  rw [Matrix.det_of_isLowerTriangular]
  · rw [prod_eq_one fun i _ => by rw [hentry]; split_ifs <;> simp_all]
    exact one_ne_zero
  · intro a t hat
    rw [hentry]
    have : a < t := hat
    have h1 : (t : ℕ) ≠ 0 := by have := Fin.lt_def.1 this; omega
    simp [h1, ne_of_lt this]

/-- **A generic affine map.** If any at most `d + 1` of the points are affinely independent,
some invertible affine map `y ↦ A y + b` puts their lifts in general position. -/
theorem exists_affine_GP {N : ℕ} (x : Fin N → Fin d → ℝ)
    (hx : ∀ k ≤ d + 1, ∀ s : Fin k ↪ Fin N, AffineIndependent ℝ (x ∘ s)) :
    ∃ (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ), A.det ≠ 0 ∧
      ∀ p ≤ d + 1, GP p (lift fun i => A *ᵥ x i + b) := by
  let W : Option (Σ p : ℕ, Fin p → Fin N) → Set (Prm d) := fun o => match o with
    | none => {a | (Matrix.of a.1).det ≠ 0}
    | some i => {a | i.1 ≤ d + 1 → Function.Injective i.2 → (affMat x i.2 a).det ≠ 0}
  have hW : ∀ o, IsOpen (W o) ∧ Dense (W o) := by
    rintro (_ | ⟨p, s⟩)
    · refine dense_det_ne_zero (fun a : Prm d => Matrix.of a.1)
        (continuous_pi fun i => continuous_pi fun j => by simp only [Matrix.of_apply]; fun_prop)
        (fun a b τ i j => ?_) ⟨((fun j k => (1 : Matrix (Fin d) (Fin d) ℝ) j k, 0) : Prm d), ?_⟩
      · simp only [Matrix.of_apply, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Pi.add_apply,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [show (Matrix.of fun j k => (1 : Matrix (Fin d) (Fin d) ℝ) j k) = 1 from rfl]
      simp
    · by_cases h : p ≤ d + 1 ∧ Function.Injective s
      · have := dense_det_ne_zero (affMat x s) (continuous_affMat x s) (affMat_line x s)
          (exists_affMat_det_ne_zero h.1 x s (hx p h.1 ⟨s, h.2⟩))
        simpa [W, h.1, h.2] using this
      · rw [not_and_or] at h
        rcases h with h | h <;> simp [W, h]
  obtain ⟨a, ha⟩ := (dense_iInter_of_isOpen (fun o => (hW o).1) (fun o => (hW o).2)).nonempty
  rw [Set.mem_iInter] at ha
  refine ⟨Matrix.of a.1, a.2, ha none, fun p hp s hs => ?_⟩
  have := ha (some ⟨p, s⟩) hp hs
  have heq : (fun i => Matrix.of a.1 *ᵥ x i + a.2) = fun i => aff a (x i) := by
    funext i j
    simp [aff, Matrix.mulVec, dotProduct]
  rw [heq]
  exact this

end GenericLinear

end TopComb
