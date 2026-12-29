module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Orthonormal frames adapted to a flag

Let `a₁, …, a_k` be vectors of a Hermitian space `X` and let `V ⊆ X` be a subspace of dimension `k`
on which the functionals `⟨a_j, ·⟩` are linearly independent. They define the flag of the subspaces
`V_i = {y ∈ V : ⟨a_j, y⟩ = 0 for all j > i}` with `dim V_i = i`.

* `SymRestr.IsFlagFrame a V z`: the vectors `z₁, …, z_k ∈ V` are orthonormal, with `z_i ∈ V_i`;
* `SymRestr.exists_isFlagFrame`: there is such a frame;
* `SymRestr.IsFlagFrame.exists_smul_eq`: it is unique up to multiplication of the `z_i` by complex
  numbers of absolute value `1`;
* `SymRestr.exists_separates`: for countably many subspaces `V` of dimension `k` there are
  `a₁, …, a_k` which are linearly independent on all of them.
-/

@[expose] public section

noncomputable section

open Module Topology Set
open scoped InnerProductSpace

namespace SymRestr

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {k : ℕ}

/-- The functionals `⟨a_j, ·⟩` separate the points of `V`. -/
def Separates (a : Fin k → X) (V : Submodule ℂ X) : Prop :=
  ∀ y ∈ V, (∀ j, ⟪a j, y⟫_ℂ = 0) → y = 0

/-- The vectors `z₁, …, z_k` form an orthonormal frame of `V` with `⟨a_j, z_i⟩ = 0` for `i < j`. -/
structure IsFlagFrame (a : Fin k → X) (V : Submodule ℂ X) (z : Fin k → X) : Prop where
  orthonormal : Orthonormal ℂ z
  mem : ∀ i, z i ∈ V
  inner_eq_zero : ∀ i j, i < j → ⟪a j, z i⟫_ℂ = 0

namespace IsFlagFrame

variable {a z : Fin k → X} {V : Submodule ℂ X}

theorem span_eq [FiniteDimensional ℂ V] (h : IsFlagFrame a V z) (hV : finrank ℂ V = k) :
    Submodule.span ℂ (range z) = V := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 h.mem)) ?_
  rw [finrank_span_eq_card h.orthonormal.linearIndependent, Fintype.card_fin, hV]

theorem sum_inner_smul [FiniteDimensional ℂ V] (h : IsFlagFrame a V z) (hV : finrank ℂ V = k)
    {y : X} (hy : y ∈ V) : ∑ i, ⟪z i, y⟫_ℂ • z i = y := by
  rw [← h.span_eq hV, Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨c, rfl⟩ := hy
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h.orthonormal.inner_right_fintype]

/-- The diagonal numbers `⟨a_i, z_i⟩` are not zero. -/
theorem inner_self_ne_zero (h : IsFlagFrame a V z) (ha : Separates a V) (i : Fin k) :
    ⟪a i, z i⟫_ℂ ≠ 0 := by
  let B : Matrix (Fin k) (Fin k) ℂ := .of fun p i ↦ ⟪a p, z i⟫_ℂ
  have hB : B.det ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hv (funext fun j ↦ ?_)
    have h1 := ha (∑ i, v i • z i) (V.sum_mem fun i _ ↦ V.smul_mem _ (h.mem i)) fun p ↦ by
      have h2 := congrFun hBv p
      simpa [B, Matrix.mulVec, dotProduct, inner_sum, inner_smul_right, mul_comm] using h2
    have h2 := h.orthonormal.inner_right_fintype v j
    rw [h1, inner_zero_right] at h2
    exact h2.symm
  have hB' : B.IsUpperTriangular := fun p i hip ↦ h.inner_eq_zero i p hip
  rw [Matrix.det_of_isUpperTriangular hB', Finset.prod_ne_zero_iff] at hB
  exact hB i (Finset.mem_univ i)

/-- The space `V_j` is spanned by `z₁, …, z_j`. -/
theorem inner_eq_zero_of_lt [FiniteDimensional ℂ V] (h : IsFlagFrame a V z) (ha : Separates a V)
    (hV : finrank ℂ V = k) {y : X} (hy : y ∈ V) {j : Fin k} (hj : ∀ p, j < p → ⟪a p, y⟫_ℂ = 0)
    {i : Fin k} (hi : j < i) : ⟪z i, y⟫_ℂ = 0 := by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have h1 := hj i hi
    rw [← h.sum_inner_smul hV hy, inner_sum, Finset.sum_eq_single i] at h1
    · rw [inner_smul_right] at h1
      exact (mul_eq_zero.1 h1).resolve_right (h.inner_self_ne_zero ha i)
    · intro l _ hl
      rw [inner_smul_right]
      rcases hl.lt_or_gt with hl | hl
      · rw [h.inner_eq_zero l i hl, mul_zero]
      · rw [ih l hl (hi.trans hl), zero_mul]
    · simp

theorem eq_zero [FiniteDimensional ℂ V] (h : IsFlagFrame a V z) (ha : Separates a V)
    (hV : finrank ℂ V = k) {y : X} (hy : y ∈ V) {j : Fin k} (hj : ∀ p, j < p → ⟪a p, y⟫_ℂ = 0)
    (hj' : ∀ i ≤ j, ⟪z i, y⟫_ℂ = 0) : y = 0 := by
  rw [← h.sum_inner_smul hV hy]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases le_or_gt i j with hi | hi
  · rw [hj' i hi, zero_smul]
  · rw [h.inner_eq_zero_of_lt ha hV hy hj hi, zero_smul]

/-- **Uniqueness of the adapted frame.** -/
theorem exists_smul_eq [FiniteDimensional ℂ V] (h : IsFlagFrame a V z) (ha : Separates a V)
    (hV : finrank ℂ V = k) {z' : Fin k → X} (h' : IsFlagFrame a V z') :
    ∃ t : Fin k → Circle, z' = t • z := by
  have h1 (j : Fin k) : z' j = ⟪z j, z' j⟫_ℂ • z j := by
    conv_lhs => rw [← h.sum_inner_smul hV (h'.mem j)]
    refine Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp)
    rcases hij.lt_or_gt with hij | hij
    · have h2 := h'.inner_eq_zero_of_lt ha hV (h.mem i) (fun p ↦ h.inner_eq_zero i p) hij
      rw [← inner_conj_symm, h2, map_zero, zero_smul]
    · rw [h.inner_eq_zero_of_lt ha hV (h'.mem j) (fun p ↦ h'.inner_eq_zero j p) hij, zero_smul]
  have h2 (j : Fin k) : ‖⟪z j, z' j⟫_ℂ‖ = 1 := by
    have h3 := congrArg norm (h1 j)
    rwa [norm_smul, h.orthonormal.1, h'.orthonormal.1, mul_one, eq_comm] at h3
  exact ⟨fun j ↦ ⟨⟪z j, z' j⟫_ℂ, mem_sphere_zero_iff_norm.2 (h2 j)⟩, funext h1⟩

end IsFlagFrame

/-- **Existence of the adapted frame.** -/
theorem exists_isFlagFrame {a : Fin k → X} {V : Submodule ℂ X} [FiniteDimensional ℂ V]
    (ha : Separates a V) (hV : finrank ℂ V = k) : ∃ z, IsFlagFrame a V z := by
  let T : V →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun j ↦ (innerₛₗ ℂ (a j)) ∘ₗ V.subtype
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun y hy ↦
    Subtype.ext (ha y y.2 (congrFun hy))
  have hT' : Function.Surjective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hV, finrank_fin_fun])).1 hT
  choose u hu using fun i : Fin k ↦ hT' (Pi.single i 1)
  have hu' (i p : Fin k) : ⟪a p, u i⟫_ℂ = if p = i then 1 else 0 := by
    rw [← Pi.single_apply, ← hu i]
    rfl
  have hli : LinearIndependent ℂ fun i ↦ (u i : X) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrArg (fun y ↦ ⟪a i, y⟫_ℂ) hc
    simpa [inner_sum, inner_smul_right, hu'] using h1
  have hmem (i : Fin k) : InnerProductSpace.gramSchmidtNormed ℂ (fun i ↦ (u i : X)) i ∈
      Submodule.span ℂ ((fun i ↦ (u i : X)) '' Iic i) :=
    Submodule.smul_mem _ _ (InnerProductSpace.gramSchmidt_mem_span ℂ _ le_rfl)
  refine ⟨_, InnerProductSpace.gramSchmidtNormed_orthonormal hli, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · refine Submodule.span_le.2 ?_ (hmem i)
    rintro _ ⟨l, -, rfl⟩
    exact (u l).2
  · refine (Submodule.span_le (p := LinearMap.ker (innerₛₗ ℂ (a j)))).2 ?_ (hmem i)
    rintro _ ⟨l, hl, rfl⟩
    exact (hu' l j).trans (ite_eq_right (hl.trans_lt hij).ne')

/-- The tuples `a` which are linearly independent on `V` form an open dense set. -/
theorem isOpen_dense_separates {V : Submodule ℂ X} [FiniteDimensional ℂ V] (hV : finrank ℂ V = k) :
    IsOpen {a : Fin k → X | Separates a V} ∧ Dense {a : Fin k → X | Separates a V} := by
  let b := (stdOrthonormalBasis ℂ V).reindex (finCongr hV)
  let D (a : Fin k → X) : Matrix (Fin k) (Fin k) ℂ := .of fun p i ↦ ⟪a p, (b i : X)⟫_ℂ
  have hD (a : Fin k → X) : Separates a V ↔ (D a).det ≠ 0 := by
    have h1 (v : Fin k → ℂ) (p : Fin k) :
        (D a).mulVec v p = ⟪a p, ((∑ i, v i • b i : V) : X)⟫_ℂ := by
      simp [D, Matrix.mulVec, dotProduct, inner_sum, inner_smul_right, mul_comm]
    rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff, not_exists]
    constructor
    · rintro h v ⟨hv, hv'⟩
      refine hv ?_
      have h2 := h _ (Subtype.prop (∑ i, v i • b i)) fun p ↦ (h1 v p).symm.trans (congrFun hv' p)
      have h3 := Fintype.linearIndependent_iff.1 b.orthonormal.linearIndependent v
        (Subtype.ext h2)
      exact funext h3
    · intro h y hy hya
      by_contra hy0
      refine h (b.repr ⟨y, hy⟩).ofLp ⟨fun h2 ↦ hy0 ?_, funext fun p ↦ ?_⟩
      · have h3 := b.sum_repr ⟨y, hy⟩
        rw [h2] at h3
        simpa using (congrArg Subtype.val h3).symm
      · rw [h1, b.sum_repr]
        exact hya p
  simp only [hD]
  refine ⟨isOpen_ne_fun ?_ continuous_const, fun a ↦ ?_⟩
  · refine Continuous.matrix_det (continuous_matrix fun p i ↦ ?_)
    exact (continuous_apply p).inner continuous_const
  let P := (-(D a)).charpoly
  have h1 (s : ℝ) : (D (a + s • fun i ↦ (b i : X))).det = P.eval (s : ℂ) := by
    rw [Matrix.eval_charpoly]
    congr 1
    ext p i
    have h2 : ⟪(b p : X), (b i : X)⟫_ℂ = if p = i then 1 else 0 :=
      orthonormal_iff_ite.1 b.orthonormal p i
    have h3 : ⟪(s • (b p : X)), (b i : X)⟫_ℂ = (s : ℂ) * ⟪(b p : X), (b i : X)⟫_ℂ := by
      rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
    simp [D, inner_add_left, h3, h2, Matrix.diagonal_apply, add_comm]
  have h2 : {s : ℝ | P.eval (s : ℂ) = 0}.Finite := by
    refine ((Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-(D a))).ne_zero).preimage
      Complex.ofReal_injective.injOn).subset fun s hs ↦ hs
  have h3 : Continuous fun s : ℝ ↦ a + s • fun i ↦ (b i : X) := by fun_prop
  have h4 := map_mem_closure h3 (h2.countable.dense_compl ℝ (0 : ℝ))
    (t := {a | (D a).det ≠ 0}) fun s hs ↦ (h1 s).trans_ne hs
  simpa using h4

/-- For countably many subspaces of dimension `k` there are `k` functionals which are linearly
independent on all of them. -/
theorem exists_separates [CompleteSpace X] {𝒱 : Set (Submodule ℂ X)} (h𝒱 : 𝒱.Countable)
    [∀ V : Submodule ℂ X, FiniteDimensional ℂ V] (hV : ∀ V ∈ 𝒱, finrank ℂ V = k) :
    ∃ a : Fin k → X, ∀ V ∈ 𝒱, Separates a V := by
  have h := dense_biInter_of_isOpen (f := fun V ↦ {a : Fin k → X | Separates a V})
    (fun V hV' ↦ (isOpen_dense_separates (hV V hV')).1) h𝒱
    fun V hV' ↦ (isOpen_dense_separates (hV V hV')).2
  obtain ⟨a, ha⟩ := h.nonempty
  exact ⟨a, fun V hV' ↦ mem_iInter₂.1 ha V hV'⟩

end SymRestr
