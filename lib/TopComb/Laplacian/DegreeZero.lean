module

public import TopComb.Laplacian.Links
public import TopComb.Expansion.Graph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# The Laplacian in degree zero

On the vertices the Laplacian of a complex is governed by its graph.

* `sqNorm_cobd_vertex`: `‖δ φ‖²` is the energy of `φ` on the weighted graph of the vertices and
  edges;
* `sqNorm_adj_vertex`: `‖δ* φ‖² = (∑_v W v φ v)² / W ∅`;
* `up_vertex`: for the weight `1` the up-Laplacian in degree `0` is the Laplacian matrix
  `SimpleGraph.lapMatrix` of the graph of the vertices and edges;
* `laplacian_vertex`: the Laplacian in degree `0` is `L + J`, where all entries of `J` are `1`;
* `hasSpectralBound_vertex_iff`: the eigenvalues of the Laplacian in degree `0` of a complex with
  `N ≥ 1` vertices are all at least `μ` if and only if `μ ≤ N` and `μ ∑ f² ≤ ⟨L f, f⟩` for all
  functions `f` on the vertices with `∑ f = 0`; for `N ≥ 2` the largest such `μ` is the second
  eigenvalue `λ₂` of `L`.
-/

@[expose] public section

noncomputable section

open Module Finset Matrix

namespace TopComb.Laplacian

open SetChain Expansion Cochain

variable {α : Type*} [Fintype α]

/-! ### Sums over vertices and edges -/

theorem sum_eq_sum_singleton [DecidableEq α] {M : Type*} [AddCommMonoid M] {F : Finset α → M}
    (hF : ∀ s, #s ≠ 1 → F s = 0) : ∑ s, F s = ∑ v, F {v} := by
  have h1 : ∀ s, F s = ∑ _v ∈ s, F s := fun s => by
    by_cases hs : #s = 1
    · rw [Finset.sum_const, hs, one_smul]
    · rw [hF s hs, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun s _ => h1 s, sum_sum_mem_eq (fun s _ => F s),
    Finset.sum_eq_single ∅]
  · simp
  · intro s _ hs
    refine Finset.sum_eq_zero fun v hv => hF _ ?_
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv)]
    have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hs)
    omega
  · simp

theorem two_mul_sum_eq_sum_pair [DecidableEq α] {F : Finset α → ℝ} (hF : ∀ t, #t ≠ 2 → F t = 0) :
    2 * ∑ t, F t = ∑ u, ∑ v, if u ≠ v then F {u, v} else 0 := by
  have h1 : ∀ t, 2 * F t = ∑ _v ∈ t, F t := fun t => by
    by_cases ht : #t = 2
    · rw [Finset.sum_const, ht, nsmul_eq_mul]; norm_num
    · rw [hF t ht, Finset.sum_const_zero, mul_zero]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun t _ => h1 t, sum_sum_mem_eq (fun t _ => F t),
    sum_eq_sum_singleton (F := fun s => ∑ v ∈ sᶜ, F (insert v s))]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun v _ => by rw [Finset.pair_comm]
    ext v
    simp [eq_comm]
  · intro s hs
    refine Finset.sum_eq_zero fun v hv => hF _ ?_
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv)]
    omega

/-! ### The quadratic forms -/

variable [LinearOrder α] {S : Set (Finset α)} {W : FaceWeight S}

omit [Fintype α] in
@[simp] theorem sgn_singleton (v : α) : sgn ℝ {v} v = 1 := by
  simp [sgn, SetChain.pos, Finset.filter_singleton]

theorem sqNorm_vertex (φ : Cochain W 1) : W.sqNorm φ = ∑ v, W {v} * φ {v} ^ 2 :=
  sum_eq_sum_singleton fun s hs => by rw [φ.apply_of_card_ne hs, sq, zero_mul, mul_zero]

theorem adj_vertex (φ : Cochain W 1) : W.adj φ ∅ = (∑ v, W {v} * φ {v}) / W ∅ := by
  rw [FaceWeight.adj]
  simp

theorem sqNorm_adj_vertex (φ : Cochain W 1) :
    W.sqNorm (W.adj φ) = (∑ v, W {v} * φ {v}) ^ 2 / W ∅ := by
  rw [FaceWeight.sqNorm, Finset.sum_eq_single ∅, adj_vertex]
  · by_cases h : W ∅ = 0
    · simp [h]
    · field_simp
  · intro s _ hs
    rw [FaceWeight.adj, Finset.sum_eq_zero, zero_div, sq, zero_mul, mul_zero]
    intro v hv
    rw [φ.apply_of_card_ne, mul_zero, mul_zero]
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv)]
    have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hs)
    omega
  · simp

/-- `‖δ φ‖²` is the energy of `φ` on the weighted graph of the vertices and edges. -/
theorem sqNorm_cobd_vertex (φ : Cochain W 1) :
    W.sqNorm (cobd φ) = WeightedGraph.energy (linkWeight W ∅) fun v => φ {v} := by
  have h1 := sum_energy_localize_eq (k := 0) φ
  rw [Nat.cast_zero, zero_mul, zero_add] at h1
  rw [← h1, Finset.sum_eq_single ∅]
  · congr 1
    funext v
    rw [localize_apply, ite_eq_right (Finset.notMem_empty v)]
    simp
  · intro s _ hs
    have h2 : ∀ v, localize φ v s = 0 :=
      localize_eq_zero φ fun h => hs (Finset.card_eq_zero.1 h.2)
    simp [WeightedGraph.energy, h2]
  · simp

omit [Fintype α] in
/-- The coboundary of a function on the vertices is, up to the sign, the difference of the values at
the ends of an edge. -/
theorem cobd_pair (φ : Finset α → ℝ) {u v : α} (h : u ≠ v) :
    cobd φ {u, v} = sgn ℝ {u, v} v * (φ {u} - φ {v}) := by
  have h1 : ({u, v} : Finset α).erase u = {v} := by
    rw [Finset.erase_insert (by simpa using h)]
  have h2 : ({u, v} : Finset α).erase v = {u} := by
    rw [Finset.pair_comm, Finset.erase_insert (by simpa using h.symm)]
  have h3 := sgn_mul_sgn_erase ℝ (Finset.mem_insert_self u {v} : u ∈ ({u, v} : Finset α))
    (by simp : v ∈ ({u, v} : Finset α)) h
  rw [h1, h2, sgn_singleton, sgn_singleton, mul_one, mul_one] at h3
  rw [cobd, Finset.sum_pair h, h1, h2, h3]
  ring

/-! ### The graph Laplacian -/

/-- The up-Laplacian of the weight `1` in degree `0` is the Laplacian matrix of the graph of the
vertices and edges. -/
theorem up_vertex (hS : IsLowerSet S) [DecidableRel (skeletonGraph S).Adj]
    (φ : Cochain (FaceWeight.counting hS) 1) {v : α} (hv : {v} ∈ S) :
    up (FaceWeight.counting hS) 1 φ {v} =
      ((skeletonGraph S).lapMatrix ℝ *ᵥ fun u => φ {u}) v := by
  classical
  have h1 : up (FaceWeight.counting hS) 1 φ {v} =
      (FaceWeight.counting hS).adj (d (FaceWeight.counting hS) 1 φ) {v} := by
    rw [up, LinearMap.comp_apply, coe_adjoint_d]
  have h2 := (FaceWeight.counting hS).weight_mul_adj (d (FaceWeight.counting hS) 1 φ) {v}
  rw [FaceWeight.counting_of_mem hS hv, one_mul] at h2
  rw [h1, h2, SimpleGraph.lapMatrix_mulVec_apply', SimpleGraph.neighborFinset_eq_filter,
    Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ ({v} : Finset α)ᶜ)]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have huv : u ≠ v := by simpa using hu
    by_cases h : insert u {v} ∈ S
    · rw [d_apply_of_mem φ h, FaceWeight.counting_of_mem hS h, Finset.pair_comm u v,
        cobd_pair _ huv.symm, ite_eq_left (skeletonGraph_adj.2 ⟨huv.symm, by
          rwa [Finset.pair_comm]⟩)]
      linear_combination (φ {v} - φ {u}) * SetChain.sgn_sq ℝ {v, u} u
    · rw [(FaceWeight.counting hS).eq_zero h, zero_mul, mul_zero, ite_eq_right]
      rintro ⟨-, h1⟩
      exact h (by rwa [Finset.pair_comm])
  · intro u _ hu
    have huv : u = v := by simpa using hu
    rw [huv]
    simp

/-- The Laplacian of the weight `1` in degree `0` is `L + J`, where `L` is the Laplacian matrix of
the graph of the vertices and edges and all entries of `J` are `1`. -/
theorem laplacian_vertex (hS : IsLowerSet S) [DecidableRel (skeletonGraph S).Adj]
    (φ : Cochain (FaceWeight.counting hS) 1) {v : α} (hv : {v} ∈ S) :
    laplacian (FaceWeight.counting hS) 1 φ {v} =
      ((skeletonGraph S).lapMatrix ℝ *ᵥ fun u => φ {u}) v + ∑ u, φ {u} := by
  classical
  have h0 : ∅ ∈ S := hS (Finset.empty_subset {v}) hv
  have h1 : d (FaceWeight.counting hS) 0 ((d (FaceWeight.counting hS) 0).adjoint φ) {v} =
      ∑ u, φ {u} := by
    rw [d_apply_of_mem _ hv, cobd, Finset.sum_singleton, sgn_singleton, one_mul, coe_adjoint_d,
      show ({v} : Finset α).erase v = ∅ by simp, adj_vertex, FaceWeight.counting_of_mem hS h0,
      div_one]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : {u} ∈ S
    · rw [FaceWeight.counting_of_mem hS hu, one_mul]
    · rw [φ.apply_of_notMem hu, mul_zero]
  have h2 := up_vertex hS φ hv
  rw [up, LinearMap.comp_apply] at h2
  rw [laplacian_succ, hodge_apply, coe_add, Pi.add_apply, h1, h2, add_comm]

/-- `μ` is a lower bound for the eigenvalues of the Laplacian matrix of `G` on the functions with
sum zero: `μ ∑_v f(v)² ≤ ∑_{uv ∈ E} (f u - f v)²` if `∑_v f v = 0`. For a graph with at least two
vertices this says that `μ` is at most the second eigenvalue `λ₂` of the Laplacian matrix. -/
def LapGap (G : SimpleGraph α) (μ : ℝ) : Prop :=
  ∀ f : α → ℝ, ∑ v, f v = 0 → μ * ∑ v, f v ^ 2 ≤ Spectral.energy G f

theorem dotProduct_lapMatrix (G : SimpleGraph α) [DecidableRel G.Adj] (f : α → ℝ) :
    f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) = Spectral.energy G f := by
  classical
  have h1 := G.lapMatrix_toLinearMap₂' ℝ f
  rw [Matrix.toLinearMap₂'_apply'] at h1
  rw [h1, Spectral.energy]
  congr 1
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by congr

/-- For the weight `1` on a complex on the vertex set `α`, `‖δ φ‖²` is the energy of `φ` on the
simple graph of the vertices and edges. -/
theorem sqNorm_cobd_counting (hS : IsLowerSet S) (φ : Cochain (FaceWeight.counting hS) 1) :
    (FaceWeight.counting hS).sqNorm (cobd φ) =
      Spectral.energy (skeletonGraph S) fun v => φ {v} := by
  rw [sqNorm_cobd_vertex, ← linkGraph_empty, ← WeightedGraph.energy_ofGraph]
  congr 1
  funext u v
  by_cases h2 : (linkGraph S ∅).Adj u v
  · rw [WeightedGraph.ofGraph, ite_eq_left h2, linkWeight, ite_eq_left ⟨h2.1, h2.2.1, h2.2.2.1⟩,
      FaceWeight.counting_of_mem hS h2.2.2.2]
  · rw [WeightedGraph.ofGraph, ite_eq_right h2]
    by_contra h3
    exact h2 (linkWeight_ne_zero_iff.1 h3)

/-- `‖φ‖² = ∑_v φ(v)²` for the weight `1` on a complex on the vertex set `α`. -/
theorem sqNorm_counting (hS : IsLowerSet S) (hv : ∀ v, {v} ∈ S)
    (φ : Cochain (FaceWeight.counting hS) 1) :
    (FaceWeight.counting hS).sqNorm φ = ∑ v, φ {v} ^ 2 := by
  rw [sqNorm_vertex]
  exact Finset.sum_congr rfl fun v _ => by rw [FaceWeight.counting_of_mem hS (hv v), one_mul]

/-- `‖δ* φ‖² = (∑_v φ(v))²` for the weight `1` on a complex on the vertex set `α`. -/
theorem sqNorm_adj_counting (hS : IsLowerSet S) (hv : ∀ v, {v} ∈ S)
    (φ : Cochain (FaceWeight.counting hS) 1) :
    (FaceWeight.counting hS).sqNorm ((FaceWeight.counting hS).adj φ) = (∑ v, φ {v}) ^ 2 := by
  rw [sqNorm_adj_vertex]
  rcases isEmpty_or_nonempty α with h0 | ⟨⟨v₀⟩⟩
  · simp
  · have h1 : ∅ ∈ S := hS (Finset.empty_subset {v₀}) (hv v₀)
    simp only [FaceWeight.counting_of_mem hS (hv _), FaceWeight.counting_of_mem hS h1, one_mul,
      div_one]

/-- If all elements of `α` are vertices and `μ ≤ N = |α|`, `LapGap (skeletonGraph S) μ` implies that
the eigenvalues of the Laplacian in degree `0` are at least `μ`. -/
theorem hasSpectralBound_vertex (hS : IsLowerSet S) (hv : ∀ v, {v} ∈ S) {μ : ℝ}
    (hμ : μ ≤ Fintype.card α) (h : LapGap (skeletonGraph S) μ) :
    HasSpectralBound (FaceWeight.counting hS) 1 μ := by
  classical
  refine hasSpectralBound_iff.2 fun φ => ?_
  rw [sqNorm_counting hS hv, sqNorm_adj_counting hS hv, sqNorm_cobd_counting]
  rcases isEmpty_or_nonempty α with h0 | ⟨⟨v₀⟩⟩
  · simp [Spectral.energy, Finset.univ_eq_empty]
  set f : α → ℝ := fun v => φ {v} with hf
  set N : ℝ := (Fintype.card α : ℝ) with hN
  have hN0 : 0 < N := by
    rw [hN]; exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨v₀⟩)
  set m := ∑ v, f v with hm
  have h2 := h (fun v => f v - m / N) (by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, ← hm,
      mul_div_cancel₀ _ hN0.ne', sub_self])
  have h3 : Spectral.energy (skeletonGraph S) (fun v => f v - m / N) =
      Spectral.energy (skeletonGraph S) f := by
    simp only [Spectral.energy, sub_sub_sub_cancel_right]
  have h4 : ∑ v, (f v - m / N) ^ 2 = ∑ v, f v ^ 2 - m ^ 2 / N := by
    have h5 : ∑ v, (f v - m / N) ^ 2 = ∑ v, f v ^ 2 - 2 * (m / N) * m + N * (m / N) ^ 2 := by
      rw [hm, Finset.mul_sum, ← Finset.sum_sub_distrib, hN, ← Finset.card_univ, ← nsmul_eq_mul,
        ← Finset.sum_const, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [h5]; field_simp; ring
  rw [h3, h4] at h2
  have h5 : μ * (m ^ 2 / N) ≤ N * (m ^ 2 / N) := mul_le_mul_of_nonneg_right hμ (by positivity)
  rw [mul_div_cancel₀ _ hN0.ne'] at h5
  linarith

/-- For a complex on the vertex set `α` with `N ≥ 1` elements, all eigenvalues of the Laplacian in
degree `0` are at least `μ` if and only if `μ ≤ N` and `μ` is a lower bound for the Laplacian matrix
of the graph of the vertices and edges on the functions with sum zero. -/
theorem hasSpectralBound_vertex_iff [Nonempty α] (hS : IsLowerSet S) (hv : ∀ v, {v} ∈ S) {μ : ℝ} :
    HasSpectralBound (FaceWeight.counting hS) 1 μ ↔
      μ ≤ Fintype.card α ∧ LapGap (skeletonGraph S) μ := by
  refine ⟨fun h => ?_, fun h => hasSpectralBound_vertex hS hv h.1 h.2⟩
  have h1 : ∀ f : α → ℝ, μ * ∑ v, f v ^ 2 ≤ (∑ v, f v) ^ 2 +
      Spectral.energy (skeletonGraph S) f := by
    intro f
    have h2 := hasSpectralBound_iff.1 h
      (restrict (FaceWeight.counting hS) 1 fun s => ∑ v ∈ s, f v)
    rw [sqNorm_counting hS hv, sqNorm_adj_counting hS hv, sqNorm_cobd_counting] at h2
    simpa only [restrict_apply_of_mem _ (hv _) (Finset.card_singleton _),
      Finset.sum_singleton] using h2
  constructor
  · have h2 := h1 fun _ => 1
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Spectral.energy, sub_self] at h2
    have h3 : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
    refine le_of_mul_le_mul_right ?_ h3
    refine h2.trans (le_of_eq ?_)
    simp [sq]
  · intro f hf
    have h2 := h1 f
    rwa [hf, sq, zero_mul, zero_add] at h2

end TopComb.Laplacian
