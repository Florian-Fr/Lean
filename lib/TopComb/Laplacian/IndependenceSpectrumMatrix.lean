module

public import TopComb.Laplacian.MissingFaces
public import TopComb.LinearAlgebra.AdditiveCompound
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Real.Sqrt

/-!
# The matrix of the vertex weighted Laplacian of a complex

Let `S` be a finite complex on a linearly ordered vertex set and let `w ≥ 0` be weights of the
vertices. The matrix `vertexLaplacian S w n` is indexed by the faces of `S` with `n` vertices, that
is, of dimension `n - 1`. Its entries are

* `∑_{v ∈ σ} w v + ∑_u w u` on the diagonal, where `u` ranges over the vertices outside of `σ` with
  `σ ∪ {u} ∈ S`;
* `(-1)^ε w v` for `σ ∖ τ = {u}` and `τ ∖ σ = {v}` with `σ ∪ τ ∉ S`, where `ε` is the number of
  elements of `σ ∩ τ` between `u` and `v`;
* `0` otherwise.

The results are:

* `toMatrix_laplacian`: for positive weights this is the matrix of the combinatorial Laplacian in
  the basis of the characteristic functions of the faces, where the weight of a face is the
  product of the weights of its vertices;
* `charpoly_vertexLaplacian`: for all `w ≥ 0` the matrix has the characteristic polynomial of the
  symmetric matrix `symVertexLaplacian S w n` with `√(w u w v)` in place of `w v`. In particular its
  eigenvalues are real.

This is Section 2.3 of A. Lew, *Laplacian eigenvalues of independence complexes via additive
compound matrices* (arXiv:2307.14496); for arbitrary weights of the faces see D. Horak, J. Jost,
*Spectra of combinatorial Laplace operators on simplicial complexes* (arXiv:1105.2712).
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.Laplacian

open SetChain AdditiveCompound

variable {α : Type*} [LinearOrder α] [Fintype α]

/-! ### The matrices -/

open Classical in
/-- The matrix indexed by the faces of `S` with `n` vertices whose diagonal entry at `σ` is the sum
of the weights of the vertices of `σ` and of the vertices `u ∉ σ` with `σ ∪ {u} ∈ S`, whose entry at
`(σ, τ)` is `(-1)^ε c u v` for `σ ∖ τ = {u}`, `τ ∖ σ = {v}` and `σ ∪ τ ∉ S`, where `ε` is the number
of elements of `σ ∩ τ` between `u` and `v`, and whose other entries are zero. -/
def faceMatrix (S : Set (Finset α)) (w : α → ℝ) (c : α → α → ℝ) (n : ℕ) :
    Matrix (facesFin S n) (facesFin S n) ℝ :=
  Matrix.of fun σ τ =>
    if σ.1 = τ.1 then ∑ v ∈ σ.1, w v + ∑ u ∈ σ.1ᶜ with insert u σ.1 ∈ S, w u
    else if #(σ.1 \ τ.1) = 1 ∧ σ.1 ∪ τ.1 ∉ S then
      (-1) ^ betweenCard σ.1 τ.1 * ∑ u ∈ σ.1 \ τ.1, ∑ v ∈ τ.1 \ σ.1, c u v
    else 0

/-- **The matrix of the vertex weighted Laplacian** of the complex `S` on the faces with `n`
vertices, for weights `w ≥ 0` of the vertices. Lemma 2.8 of arXiv:2307.14496. -/
def vertexLaplacian (S : Set (Finset α)) (w : α → ℝ) (n : ℕ) :
    Matrix (facesFin S n) (facesFin S n) ℝ := faceMatrix S w (fun _ v => w v) n

/-- The symmetric form of the vertex weighted Laplacian, with the entries `± √(w u w v)` outside the
diagonal. -/
def symVertexLaplacian (S : Set (Finset α)) (w : α → ℝ) (n : ℕ) :
    Matrix (facesFin S n) (facesFin S n) ℝ := faceMatrix S w (fun u v => √(w u * w v)) n

variable {S : Set (Finset α)} {w : α → ℝ} {c : α → α → ℝ} {n : ℕ}

/-- A face with `n` vertices as a set with `n` elements. -/
def faceToPowersetCard (S : Set (Finset α)) (n : ℕ) : facesFin S n ↪ Set.powersetCard α n where
  toFun σ := ⟨σ.1, (mem_facesFin.1 σ.2).2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun s : Set.powersetCard α n => s.1) h)

omit [LinearOrder α] in
@[simp] theorem faceToPowersetCard_val (σ : facesFin S n) :
    (faceToPowersetCard S n σ).1 = σ.1 := rfl

open Classical in
theorem faceMatrix_apply_self (σ : facesFin S n) : faceMatrix S w c n σ σ =
    ∑ v ∈ σ.1, w v + ∑ u ∈ σ.1ᶜ with insert u σ.1 ∈ S, w u := ite_eq_left rfl

open Classical in
theorem faceMatrix_apply_of_sdiff {σ τ : facesFin S n} {ρ : Finset α} {u v : α} (hu : u ∉ ρ)
    (hv : v ∉ ρ) (huv : u ≠ v) (hσ : σ.1 = insert u ρ) (hτ : τ.1 = insert v ρ) :
    faceMatrix S w c n σ τ = if σ.1 ∪ τ.1 ∈ S then 0 else
      sgn ℝ σ.1 u * sgn ℝ τ.1 v * c u v := by
  have h1 : σ.1 \ τ.1 = {u} := by rw [hσ, hτ, sdiff_insert_insert hu huv]
  have h2 : τ.1 \ σ.1 = {v} := by rw [hσ, hτ, sdiff_insert_insert hv huv.symm]
  have h3 : σ.1 ≠ τ.1 := fun h => by simp [h] at h1
  have h4 : σ.1 ∩ τ.1 = ρ := by rw [hσ, hτ, inter_insert_insert huv]
  rw [faceMatrix, Matrix.of_apply, ite_eq_right h3]
  by_cases h : σ.1 ∪ τ.1 ∈ S
  · rw [ite_eq_right (by tauto), ite_eq_left h]
  · rw [ite_eq_left ⟨by simp [h1], h⟩, ite_eq_right h, betweenCard, h1, h2, h4, hσ, hτ,
      sgn_insert_mul_sgn_insert ℝ hu hv]
    simp

theorem faceMatrix_apply_of_card_sdiff_ne {σ τ : facesFin S n} (h : σ ≠ τ)
    (h1 : #(σ.1 \ τ.1) ≠ 1) : faceMatrix S w c n σ τ = 0 := by
  rw [faceMatrix, Matrix.of_apply, ite_eq_right fun h' => h (Subtype.ext h'),
    ite_eq_right (by tauto)]

/-- Two faces with `n` vertices are equal, or differ in one vertex, or in more than one. -/
theorem face_trichotomy (σ τ : facesFin S n) :
    σ = τ ∨ (∃ (ρ : Finset α) (u v : α), u ∉ ρ ∧ v ∉ ρ ∧ u ≠ v ∧ σ.1 = insert u ρ ∧
      τ.1 = insert v ρ) ∨ (σ ≠ τ ∧ #(σ.1 \ τ.1) ≠ 1) := by
  rcases trichotomy (faceToPowersetCard S n σ) (faceToPowersetCard S n τ) with h | h | h
  · exact Or.inl ((faceToPowersetCard S n).injective h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨fun h' => h.1 (h' ▸ rfl), h.2⟩)

theorem isHermitian_faceMatrix (hc : ∀ u v, c u v = c v u) : (faceMatrix S w c n).IsHermitian := by
  classical
  ext σ τ
  rw [Matrix.conjTranspose_apply, star_trivial]
  rcases face_trichotomy σ τ with rfl | ⟨ρ, u, v, hu, hv, huv, hσ, hτ⟩ | ⟨h, h1⟩
  · rfl
  · rw [faceMatrix_apply_of_sdiff hu hv huv hσ hτ, faceMatrix_apply_of_sdiff hv hu huv.symm hτ hσ,
      Finset.union_comm, hc, mul_comm (sgn ℝ _ v)]
  · rw [faceMatrix_apply_of_card_sdiff_ne h h1, faceMatrix_apply_of_card_sdiff_ne h.symm]
    exact (card_sdiff_symm (faceToPowersetCard S n σ) (faceToPowersetCard S n τ)).trans_ne h1

theorem isHermitian_symVertexLaplacian (S : Set (Finset α)) (w : α → ℝ) (n : ℕ) :
    (symVertexLaplacian S w n).IsHermitian := isHermitian_faceMatrix fun u v => by rw [mul_comm]

/-! ### The matrix of the Laplace operator -/

section Operator

variable {W : FaceWeight S}

omit [Fintype α] in
theorem mem_cochainSubmodule_extend [Fintype α] (f : facesFin S n → ℝ) :
    (fun s => if h : s ∈ facesFin S n then f ⟨s, h⟩ else 0) ∈ cochainSubmodule S n :=
  fun _ hs => dite_eq_right fun h => hs (mem_facesFin.1 h)

/-- The basis of the space of cochains given by the characteristic functions of the faces. -/
def faceBasis (W : FaceWeight S) (n : ℕ) : Basis (facesFin S n) ℝ (Cochain W n) :=
  Basis.ofEquivFun
    { toFun := fun φ σ => φ σ.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => Cochain.mk _ (mem_cochainSubmodule_extend f)
      left_inv := fun _ => Cochain.ext fun _ h1 h2 => dite_eq_left (mem_facesFin.2 ⟨h1, h2⟩)
      right_inv := fun _ => funext fun σ => dite_eq_left σ.2 }

@[simp] theorem faceBasis_repr (φ : Cochain W n) (σ : facesFin S n) :
    (faceBasis W n).repr φ σ = φ σ.1 := rfl

theorem faceBasis_apply (τ : facesFin S n) (s : Finset α) :
    faceBasis W n τ s = if s = τ.1 then 1 else 0 := by
  by_cases h : s ∈ facesFin S n
  · have h1 := faceBasis_repr (faceBasis W n τ) ⟨s, h⟩
    rw [Basis.repr_self, Finsupp.single_apply] at h1
    rw [← h1]
    by_cases h2 : s = τ.1
    · rw [ite_eq_left h2, ite_eq_left (Subtype.ext h2.symm)]
    · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 (congrArg Subtype.val h3).symm]
  · rw [(faceBasis W n τ).mem s fun h' => h (mem_facesFin.2 h'), ite_eq_right]
    rintro rfl
    exact h τ.2

open Classical in
/-- The Laplacian on a complex differs from the multiplication by `∑_v w v` by the contribution of
the sets `s ∪ {v}` that are not faces. -/
theorem laplacian_apply_of_isProduct (hW : W.IsProduct w) (φ : Cochain W n) {s : Finset α}
    (hs : s ∈ S) : laplacian W n φ s = (∑ v, w v) * φ s -
      ∑ v ∈ sᶜ with insert v s ∉ S, sgn ℝ (insert v s) v * (w v * cobd φ (insert v s)) := by
  have h1 : up W n φ s =
      ∑ v ∈ sᶜ with insert v s ∈ S, sgn ℝ (insert v s) v * (w v * cobd φ (insert v s)) := by
    rw [up, LinearMap.comp_apply, Cochain.coe_adjoint_d, adj_eq_vertexAdj hW, vertexAdj,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rw [Cochain.d_apply_of_mem φ h]
    · rw [Cochain.apply_of_notMem _ h, mul_zero, mul_zero]
  have h2 : down W n φ s = cobd (vertexAdj w φ) s := by
    cases n with
    | zero =>
      by_cases h : s = ∅
      · subst h; simp [down, cobd]
      · rw [Cochain.apply_of_card_ne _ (by simpa using h), cobd, Finset.sum_eq_zero]
        intro v hv
        rw [vertexAdj, Finset.sum_eq_zero, mul_zero]
        intro u _
        rw [φ.apply_of_card_ne (by simp), mul_zero, mul_zero]
    | succ n =>
      rw [down, LinearMap.comp_apply, Cochain.d_apply_of_mem _ hs, Cochain.coe_adjoint_d]
      exact cobd_congr fun v _ => adj_eq_vertexAdj hW φ _
  have h3 := cobd_vertexAdj_add w φ s
  rw [vertexAdj, ← Finset.sum_filter_add_sum_filter_not _ fun v => insert v s ∈ S] at h3
  rw [laplacian, LinearMap.add_apply, Cochain.coe_add, Pi.add_apply, h1, h2]
  linarith

/-- **The matrix of the Laplacian** for products of positive vertex weights, in the basis of the
characteristic functions of the faces. Lemma 2.8 of arXiv:2307.14496. -/
theorem toMatrix_laplacian (hW : W.IsProduct w) :
    LinearMap.toMatrix (faceBasis W n) (faceBasis W n) (laplacian W n) =
      vertexLaplacian S w n := by
  classical
  ext σ τ
  have hσS := (mem_facesFin.1 σ.2).1
  rw [LinearMap.toMatrix_apply, faceBasis_repr, laplacian_apply_of_isProduct hW _ hσS,
    vertexLaplacian]
  -- the coboundary of a characteristic function at a set with one more vertex
  have h1 : ∀ v ∈ σ.1ᶜ, cobd (faceBasis W n τ) (insert v σ.1) =
      (if σ.1 = τ.1 then sgn ℝ (insert v σ.1) v else 0) +
        ∑ u ∈ σ.1, if (insert v σ.1).erase u = τ.1 then sgn ℝ (insert v σ.1) u else 0 := by
    intro v hv
    rw [Finset.mem_compl] at hv
    rw [cobd, Finset.sum_insert hv, Finset.erase_insert hv]
    simp only [faceBasis_apply, mul_ite, mul_one, mul_zero]
  have h2 : ∀ v ∈ σ.1ᶜ, ∀ u ∈ σ.1, (insert v σ.1).erase u = τ.1 →
      v ∉ σ.1.erase u ∧ u ≠ v ∧ τ.1 = insert v (σ.1.erase u) := by
    intro v hv u hu h
    rw [Finset.mem_compl] at hv
    have huv : u ≠ v := fun h => hv (h ▸ hu)
    exact ⟨fun h => hv (Finset.mem_of_mem_erase h), huv, by
      rw [← h, Finset.erase_insert_of_ne huv.symm]⟩
  rcases face_trichotomy σ τ with rfl | ⟨ρ, u, v, hu, hv, huv, hσ, hτ⟩ | ⟨h, h3⟩
  · rw [faceMatrix_apply_self, faceBasis_apply, ite_eq_left rfl, mul_one]
    have h3 : ∑ v ∈ σ.1ᶜ with insert v σ.1 ∉ S, sgn ℝ (insert v σ.1) v *
        (w v * cobd (faceBasis W n σ) (insert v σ.1)) =
        ∑ v ∈ σ.1ᶜ with insert v σ.1 ∉ S, w v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' := (Finset.mem_filter.1 hv).1
      rw [h1 v hv', ite_eq_left rfl, Finset.sum_eq_zero, add_zero, mul_left_comm, sgn_sq, mul_one]
      intro u hu
      refine ite_eq_right fun h => ?_
      obtain ⟨-, -, h5⟩ := h2 v hv' u hu h
      exact Finset.mem_compl.1 hv' (h5 ▸ Finset.mem_insert_self _ _)
    rw [h3, ← Finset.sum_add_sum_compl σ.1 w, ← Finset.sum_filter_add_sum_filter_not σ.1ᶜ
      fun v => insert v σ.1 ∈ S]
    ring
  · have hne : σ.1 ≠ τ.1 := fun h => by
      have h3 := h ▸ hσ
      have h4 := Finset.ext_iff.1 (hτ.symm.trans h3) v
      simp only [Finset.mem_insert, true_or, true_iff] at h4
      rcases h4 with h4 | h4
      · exact huv h4.symm
      · exact hv h4
    have hvσ : v ∉ σ.1 := by simp [hσ, hv, huv.symm]
    have hu' : u ∈ σ.1 := by simp [hσ]
    have hρ : σ.1.erase u = ρ := by rw [hσ, Finset.erase_insert hu]
    have hun : σ.1 ∪ τ.1 = insert v σ.1 := by
      rw [hσ, hτ]; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hdet : (insert v σ.1).erase u = τ.1 := by
      rw [Finset.erase_insert_of_ne huv.symm, hρ, hτ]
    rw [faceMatrix_apply_of_sdiff hu hv huv hσ hτ, faceBasis_apply, ite_eq_right hne, mul_zero,
      zero_sub, hun, Finset.sum_filter]
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_compl.2 hvσ)]
    · by_cases h : insert v σ.1 ∈ S
      · simp [h]
      · rw [ite_eq_left h, ite_eq_right h, h1 v (Finset.mem_compl.2 hvσ), ite_eq_right hne,
          zero_add, Finset.sum_eq_single_of_mem u hu', ite_eq_left hdet]
        · have h4 := sgn_mul_sgn_erase ℝ (Finset.mem_insert_self v σ.1)
            (Finset.mem_insert_of_mem hu') huv.symm
          rw [Finset.erase_insert hvσ, hdet] at h4
          have h5 := sgn_sq ℝ (insert v σ.1) u
          have h6 := sgn_sq ℝ σ.1 u
          linear_combination (-w v * sgn ℝ (insert v σ.1) u * sgn ℝ σ.1 u) * h4 +
            (w v * sgn ℝ σ.1 u * sgn ℝ τ.1 v) * h5 +
            (w v * sgn ℝ (insert v σ.1) v * sgn ℝ (insert v σ.1) u) * h6
        · intro u' hu'' hne'
          refine ite_eq_right fun h => hne' ?_
          by_contra h5
          have h6 := Finset.ext_iff.1 (h.trans hdet.symm) u'
          simp [h5, hu''] at h6
    · intro v' hv' hne'
      split_ifs with h
      · rfl
      · rw [h1 v' hv', ite_eq_right hne, zero_add, Finset.sum_eq_zero, mul_zero, mul_zero]
        intro u' hu'
        refine ite_eq_right fun h => ?_
        obtain ⟨-, -, h5⟩ := h2 v' hv' u' hu' h
        have h6 : v' ∈ τ.1 := h5 ▸ Finset.mem_insert_self _ _
        rw [hτ, Finset.mem_insert] at h6
        rcases h6 with h6 | h6
        · exact hne' h6
        · exact Finset.mem_compl.1 hv' (hσ ▸ Finset.mem_insert_of_mem h6)
  · have hne : σ.1 ≠ τ.1 := fun h' => h (Subtype.ext h')
    rw [faceMatrix_apply_of_card_sdiff_ne h h3, faceBasis_apply, ite_eq_right hne, mul_zero,
      zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hv' := (Finset.mem_filter.1 hv).1
    rw [h1 v hv', ite_eq_right hne, zero_add, Finset.sum_eq_zero, mul_zero, mul_zero]
    intro u hu
    refine ite_eq_right fun h' => h3 ?_
    obtain ⟨h4, h5, h6⟩ := h2 v hv' u hu h'
    have h7 := sdiff_insert_insert (Finset.notMem_erase u σ.1) h5
    rw [Finset.insert_erase hu, ← h6] at h7
    rw [h7, Finset.card_singleton]

end Operator

/-! ### Symmetrization -/

/-- If `t` has no zeros and `t i A i j = B i j t j`, then `A` and `B` have the same characteristic
polynomial. -/
theorem charpoly_eq_of_diagonal_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (t : ι → ℝ) (ht : ∀ i, t i ≠ 0) (h : ∀ i j, t i * A i j = B i j * t j) :
    A.charpoly = B.charpoly := by
  let T : (Matrix ι ι ℝ)ˣ :=
    ⟨Matrix.diagonal t, Matrix.diagonal fun i => (t i)⁻¹, by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg _ (funext fun i => mul_inv_cancel₀ (ht i)), by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg _ (funext fun i => inv_mul_cancel₀ (ht i))⟩
  have h1 : T.val * A = B * T.val := by
    ext i j
    change (Matrix.diagonal t * A) i j = (B * Matrix.diagonal t) i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, h]
  rw [← Matrix.charpoly_units_conj T A, h1, Matrix.mul_assoc, ← Matrix.coe_units_inv, Units.mul_inv,
    Matrix.mul_one]

omit [LinearOrder α] [Fintype α] in
/-- An identity between the characteristic polynomials of two matrices that depend continuously on
vertex weights holds for nonnegative weights if it holds for positive weights. -/
theorem charpoly_eq_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : (α → ℝ) → Matrix ι ι ℝ}
    (hA : Continuous A) (hB : Continuous B)
    (h : ∀ w, (∀ v, 0 < w v) → (A w).charpoly = (B w).charpoly) {w : α → ℝ} (hw : ∀ v, 0 ≤ w v) :
    (A w).charpoly = (B w).charpoly := by
  refine Polynomial.funext fun x => ?_
  have key : ∀ {A : (α → ℝ) → Matrix ι ι ℝ}, Continuous A →
      Filter.Tendsto (fun ε : ℝ => (A fun v => w v + ε).charpoly.eval x) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((A w).charpoly.eval x)) := by
    intro A hA
    simp only [Matrix.eval_charpoly]
    have h1 : Continuous fun ε : ℝ => (Matrix.scalar ι x - A fun v => w v + ε).det :=
      (continuous_const.sub (hA.comp (by fun_prop))).matrix_det
    have h2 := h1.tendsto 0
    simp only [add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (key hA) ((key hB).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [h _ fun v => add_pos_of_nonneg_of_pos (hw v) hε]

theorem continuous_faceMatrix (c : (α → ℝ) → α → α → ℝ) (hc : ∀ u v, Continuous fun w => c w u v) :
    Continuous fun w => faceMatrix S w (c w) n := by
  refine continuous_matrix fun σ τ => ?_
  simp only [faceMatrix, Matrix.of_apply]
  split_ifs
  · fun_prop
  · fun_prop
  · fun_prop

theorem continuous_symVertexLaplacian :
    Continuous fun w : α → ℝ => symVertexLaplacian S w n :=
  continuous_faceMatrix (fun w u v => √(w u * w v)) fun u v => by fun_prop

/-- **Symmetrization**: for `w ≥ 0` the vertex weighted Laplacian has the same characteristic
polynomial as the symmetric matrix with the entries `± √(w u w v)`. -/
theorem charpoly_vertexLaplacian (hw : ∀ v, 0 ≤ w v) :
    (vertexLaplacian S w n).charpoly = (symVertexLaplacian S w n).charpoly := by
  classical
  refine charpoly_eq_of_pos (A := fun w => vertexLaplacian S w n)
    (continuous_faceMatrix (fun w _ v => w v) fun u v => by fun_prop)
    continuous_symVertexLaplacian (fun w hw => ?_) hw
  refine charpoly_eq_of_diagonal_conj (fun σ => ∏ v ∈ σ.1, √(w v))
    (fun σ => (Finset.prod_pos fun v _ => Real.sqrt_pos.2 (hw v)).ne') fun σ τ => ?_
  rw [vertexLaplacian, symVertexLaplacian]
  rcases face_trichotomy σ τ with rfl | ⟨ρ, u, v, hu, hv, huv, hσ, hτ⟩ | ⟨h, h1⟩
  · rw [faceMatrix_apply_self, faceMatrix_apply_self, mul_comm]
  · rw [faceMatrix_apply_of_sdiff hu hv huv hσ hτ, faceMatrix_apply_of_sdiff hu hv huv hσ hτ]
    split_ifs
    · rw [mul_zero, zero_mul]
    · rw [Real.sqrt_mul (hw u).le]
      conv_lhs => rw [← Real.mul_self_sqrt (hw v).le]
      have h1 : ∏ x ∈ σ.1, √(w x) = √(w u) * ∏ x ∈ ρ, √(w x) := by rw [hσ, Finset.prod_insert hu]
      have h2 : ∏ x ∈ τ.1, √(w x) = √(w v) * ∏ x ∈ ρ, √(w x) := by rw [hτ, Finset.prod_insert hv]
      rw [h1, h2]
      ring
  · rw [faceMatrix_apply_of_card_sdiff_ne h h1, faceMatrix_apply_of_card_sdiff_ne h h1, mul_zero,
      zero_mul]

end TopComb.Laplacian
