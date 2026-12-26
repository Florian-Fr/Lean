module

public import TopComb.Laplacian.Cochains
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The Laplacian of the simplex and the nonfaces of a complex

Let `a` be nonnegative weights on the vertices and give a face the product of the weights of its
vertices. On the full simplex the Laplacian is then the multiplication by `A = ∑_v a v` in every
degree (`cobd_vertexAdj_add`, `laplacian_simplex`; for the weight `1` this is the number of
vertices). For a complex `S` the quadratic form of the Laplacian is therefore

`⟨Δ φ, φ⟩ = A ‖φ‖² - ∑_{t ∉ S} a(t) (δφ)(t)²`   (`sqNorm_add_sqNorm`),

where the sum is over the nonfaces of `S` and only the nonfaces with one more vertex than the degree
contribute. In particular the eigenvalues of the Laplacian are at most `A`
(`eigenvalue_le_sum`).

The value for the simplex is in A. Duval, C. Klivans, J. Martin, *Simplicial matrix-tree theorems*
(arXiv:0802.2576), after G. Kalai, *Enumeration of ℚ-acyclic simplicial complexes* (1983); the upper
bound for the eigenvalues is in A. Duval, V. Reiner, *Shifted simplicial complexes are Laplacian
integral* (2002).
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.Laplacian

open SetChain

variable {α : Type*} [LinearOrder α] [Fintype α]

/-! ### The full simplex -/

/-- The adjoint of the coboundary of the full simplex for the products of the vertex weights `a`. -/
def vertexAdj (a : α → ℝ) (φ : Finset α → ℝ) (s : Finset α) : ℝ :=
  ∑ v ∈ sᶜ, sgn ℝ (insert v s) v * (a v * φ (insert v s))

/-- `δ δ* + δ* δ = ∑_v a v` on the full simplex. -/
theorem cobd_vertexAdj_add (a : α → ℝ) (φ : Finset α → ℝ) (s : Finset α) :
    cobd (vertexAdj a φ) s + vertexAdj a (cobd φ) s = (∑ v, a v) * φ s := by
  have h1 : cobd (vertexAdj a φ) s = (∑ v ∈ s, a v) * φ s +
      ∑ v ∈ s, ∑ u ∈ sᶜ, sgn ℝ s v * (sgn ℝ (insert u (s.erase v)) u *
        (a u * φ (insert u (s.erase v)))) := by
    rw [cobd, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have h2 : (s.erase v)ᶜ = insert v sᶜ := by
      ext u
      by_cases h : u = v <;> simp [h]
    rw [vertexAdj, h2, Finset.sum_insert (by simp [hv]), Finset.insert_erase hv, mul_add,
      Finset.mul_sum, ← mul_assoc, SetChain.sgn_sq, one_mul]
  have h2 : vertexAdj a (cobd φ) s = (∑ u ∈ sᶜ, a u) * φ s +
      ∑ u ∈ sᶜ, ∑ v ∈ s, sgn ℝ (insert u s) u * (a u * (sgn ℝ (insert u s) v *
        φ ((insert u s).erase v))) := by
    rw [vertexAdj, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hus : u ∉ s := Finset.mem_compl.1 hu
    rw [cobd, Finset.sum_insert hus, Finset.erase_insert hus, mul_add, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    linear_combination a u * φ s * SetChain.sgn_sq ℝ (insert u s) u
  rw [h1, h2, Finset.sum_comm (s := sᶜ)]
  have h3 : ∀ v ∈ s, ∀ u ∈ sᶜ, sgn ℝ s v * (sgn ℝ (insert u (s.erase v)) u *
      (a u * φ (insert u (s.erase v)))) = -(sgn ℝ (insert u s) u * (a u * (sgn ℝ (insert u s) v *
        φ ((insert u s).erase v)))) := by
    intro v hv u hu
    have hus : u ∉ s := Finset.mem_compl.1 hu
    have huv : u ≠ v := fun h => hus (h ▸ hv)
    have h4 : (insert u s).erase v = insert u (s.erase v) := Finset.erase_insert_of_ne huv
    have h5 := SetChain.sgn_mul_sgn_erase ℝ (Finset.mem_insert_of_mem hv : v ∈ insert u s)
      (Finset.mem_insert_self u s) huv.symm
    rw [Finset.erase_insert hus, h4] at h5
    rw [h4]
    have h6 := SetChain.sgn_sq ℝ (insert u s) v
    have h7 := SetChain.sgn_sq ℝ s v
    linear_combination (a u * φ (insert u (s.erase v))) * (sgn ℝ (insert u s) v * sgn ℝ s v * h5 -
      sgn ℝ s v * sgn ℝ (insert u (s.erase v)) u * h6 - sgn ℝ (insert u s) u *
        sgn ℝ (insert u s) v * h7)
  rw [Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun u hu => h3 v hv u hu]
  simp only [Finset.sum_neg_distrib]
  rw [← Finset.sum_add_sum_compl s a]
  ring

/-- The adjunction for products of vertex weights. -/
theorem sum_prod_cobd_mul (a : α → ℝ) (φ ψ : Finset α → ℝ) :
    ∑ t, (∏ v ∈ t, a v) * (cobd φ t * ψ t) =
      ∑ s, (∏ v ∈ s, a v) * (φ s * vertexAdj a ψ s) := by
  have h1 : ∀ t, (∏ v ∈ t, a v) * (cobd φ t * ψ t) =
      ∑ v ∈ t, sgn ℝ t v * φ (t.erase v) * ((∏ v ∈ t, a v) * ψ t) := fun t => by
    rw [cobd, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  simp_rw [h1]
  rw [sum_sum_mem_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [vertexAdj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.erase_insert (Finset.mem_compl.1 hv), Finset.prod_insert (Finset.mem_compl.1 hv)]
  ring

/-- `‖δ* φ‖² + ‖δ φ‖² = (∑_v a v) ‖φ‖²` on the full simplex. -/
theorem sum_prod_sq_add (a : α → ℝ) (φ : Finset α → ℝ) :
    ∑ s, (∏ v ∈ s, a v) * vertexAdj a φ s ^ 2 + ∑ t, (∏ v ∈ t, a v) * cobd φ t ^ 2 =
      (∑ v, a v) * ∑ s, (∏ v ∈ s, a v) * φ s ^ 2 := by
  have h1 := sum_prod_cobd_mul a φ (cobd φ)
  have h2 := sum_prod_cobd_mul a (vertexAdj a φ) φ
  simp_rw [sq]
  rw [h1, ← h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  linear_combination (∏ v ∈ s, a v) * φ s * cobd_vertexAdj_add a φ s

/-! ### Complexes with products of vertex weights -/

variable {S : Set (Finset α)}

/-- The weight `W` on the faces is the product of the nonnegative weights `a` of the vertices. -/
structure FaceWeight.IsProduct (W : FaceWeight S) (a : α → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ a v
  eq_prod : ∀ s ∈ S, W s = ∏ v ∈ s, a v

omit [LinearOrder α] [Fintype α] in
theorem FaceWeight.isProduct_vertexProduct (hS : IsLowerSet S) (a : α → ℝ) (ha : ∀ v, 0 < a v) :
    (FaceWeight.vertexProduct hS a ha).IsProduct a :=
  ⟨fun v => (ha v).le, fun _ hs => FaceWeight.vertexProduct_of_mem hS a ha hs⟩

omit [LinearOrder α] [Fintype α] in
theorem FaceWeight.isProduct_counting (hS : IsLowerSet S) :
    (FaceWeight.counting hS).IsProduct fun _ => 1 := FaceWeight.isProduct_vertexProduct hS _ _

open Classical in
/-- The contribution of the nonfaces: `∑_{t ∉ S} a(t) (δφ)(t)²`. -/
def nonfaceForm (S : Set (Finset α)) (a : α → ℝ) (φ : Finset α → ℝ) : ℝ :=
  ∑ t ∈ univ.filter (· ∉ S), (∏ v ∈ t, a v) * cobd φ t ^ 2

theorem nonfaceForm_nonneg {a : α → ℝ} (ha : ∀ v, 0 ≤ a v) (φ : Finset α → ℝ) :
    0 ≤ nonfaceForm S a φ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun v _ => ha v) (sq_nonneg _)

variable {W : FaceWeight S} {a : α → ℝ} {n : ℕ}

omit [LinearOrder α] in
theorem sqNorm_eq_sum_prod (hW : W.IsProduct a) (φ : Cochain W n) :
    W.sqNorm φ = ∑ s, (∏ v ∈ s, a v) * φ s ^ 2 := by
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ S
  · rw [hW.eq_prod s hs]
  · rw [φ.apply_of_notMem hs]; simp

theorem vertexAdj_eq_zero (φ : Cochain W n) {s : Finset α} (hs : s ∉ S) :
    vertexAdj a φ s = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [φ.apply_of_notMem fun h => hs (W.mem_of_subset h (Finset.subset_insert _ _)), mul_zero,
    mul_zero]

theorem adj_eq_vertexAdj (hW : W.IsProduct a) (φ : Cochain W n) (s : Finset α) :
    W.adj φ s = vertexAdj a φ s := by
  by_cases hs : s ∈ S
  · refine mul_left_cancel₀ (W.pos hs).ne' ?_
    rw [W.weight_mul_adj, vertexAdj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    by_cases h : insert v s ∈ S
    · rw [hW.eq_prod _ h, hW.eq_prod _ hs, Finset.prod_insert (Finset.mem_compl.1 hv)]
      ring
    · rw [φ.apply_of_notMem h]; simp
  · rw [vertexAdj_eq_zero φ hs, FaceWeight.adj, W.eq_zero hs, div_zero]

/-- The quadratic form of the Laplacian of a complex in terms of its nonfaces:
`‖δ* φ‖² + ‖δ φ‖² = (∑_v a v) ‖φ‖² - ∑_{t ∉ S} a(t) (δφ)(t)²`. -/
theorem sqNorm_add_sqNorm (hW : W.IsProduct a) (φ : Cochain W n) :
    W.sqNorm (W.adj φ) + W.sqNorm (cobd φ) = (∑ v, a v) * W.sqNorm φ - nonfaceForm S a φ := by
  classical
  rw [sqNorm_eq_sum_prod hW φ, ← sum_prod_sq_add a φ]
  have h1 : W.sqNorm (W.adj φ) = ∑ s, (∏ v ∈ s, a v) * vertexAdj a φ s ^ 2 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [adj_eq_vertexAdj hW φ]
    by_cases hs : s ∈ S
    · rw [hW.eq_prod s hs]
    · rw [vertexAdj_eq_zero φ hs]; simp
  have h2 : W.sqNorm (cobd φ) = ∑ t ∈ univ.filter (· ∈ S), (∏ v ∈ t, a v) * cobd φ t ^ 2 := by
    rw [FaceWeight.sqNorm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ S
    · rw [hW.eq_prod s hs, ite_eq_left hs]
    · rw [W.eq_zero hs, ite_eq_right hs, zero_mul]
  have h3 := Finset.sum_filter_add_sum_filter_not univ (· ∈ S)
    (fun t => (∏ v ∈ t, a v) * cobd φ t ^ 2)
  rw [h1, h2, nonfaceForm]
  linarith

/-- The eigenvalues of the Laplacian are at most `∑_v a v`; for the weight `1` they are at most the
number of vertices. -/
theorem eigenvalue_le_sum (hW : W.IsProduct a) {ν : ℝ}
    (hν : End.HasEigenvalue (laplacian W n) ν) : ν ≤ ∑ v, a v := by
  obtain ⟨φ, hφ⟩ := hν.exists_hasEigenvector
  have h1 := inner_laplacian_self φ
  rw [hφ.apply_eq_smul, inner_smul_left, real_inner_self_eq_norm_sq, Cochain.norm_sq_eq,
    sqNorm_add_sqNorm hW, conj_trivial] at h1
  have h2 := nonfaceForm_nonneg (S := S) hW.nonneg φ
  have h3 : 0 < W.sqNorm φ := by
    rw [← Cochain.norm_sq_eq]; have := norm_pos_iff.2 hφ.2; positivity
  exact le_of_mul_le_mul_right (by linarith) h3

/-- **The Laplacian of the full simplex** is the multiplication by `∑_v a v` in every degree. For
the weight `1` this is the number of vertices. -/
theorem laplacian_simplex {W : FaceWeight (Set.univ : Set (Finset α))} (hW : W.IsProduct a) :
    laplacian W n = (∑ v, a v) • LinearMap.id := by
  classical
  have h : (laplacian W n - (∑ v, a v) • LinearMap.id).IsSymmetric :=
    (isSymmetric_laplacian W n).sub (LinearMap.IsSymmetric.id.smul (conj_trivial _))
  refine sub_eq_zero.1 (h.inner_map_self_eq_zero.1 fun φ => ?_)
  rw [LinearMap.sub_apply, inner_sub_left, inner_laplacian_self, sqNorm_add_sqNorm hW,
    LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, real_inner_self_eq_norm_sq,
    Cochain.norm_sq_eq, conj_trivial, nonfaceForm]
  simp

end TopComb.Laplacian
