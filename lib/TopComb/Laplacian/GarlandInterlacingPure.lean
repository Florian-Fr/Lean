module

public import TopComb.Laplacian.GarlandInterlacing

/-!
# Garland's method for all eigenvalues: pure complexes and the weight one

The inequalities of `TopComb.Laplacian.GarlandInterlacing` for two choices of the weight.

**Pure complexes.** Let `S` be a pure complex of dimension `d`: every face is contained in a face
with `d + 1` vertices (`forall_exists_facet_iff`: all maximal faces have `d + 1` vertices). The
weight `facetWeight` of a face is the number of the faces with `d + 1` vertices that contain it. The
weight `W.link η` is the weight of the same kind on the link of `η` (`link_facetWeight`), and the
degrees `∑_v W (σ ∪ v) / W σ` are equal to `d - k` for all faces `σ` of dimension `k`
(`upDegree_facetWeight`). For `0 ≤ ℓ < k`:

* `sub_le_mul_increasingEigenvalues_facetWeight`: in increasing order
  `(k - ℓ) λ_i(L_k(S)) ≥ (k + 1) λ_i(⨁_η L_{k-ℓ-1}(lk η)) - (ℓ + 1) (d - k)`;
* `mul_eigenvalues_up_facetWeight_le`: the upper bound for the up Laplacians;
* `finrank_redHom_le_sum_eigenvalueCount_facetWeight`: `dim H̃_k(S; ℝ)` is at most the number of
  eigenvalues `λ ≤ (ℓ + 1) (d - k) / (k + 1)` of the Laplacians of the links;
* `hasSpectralBound_facetWeight_of_links`, `hZero_of_links_facetWeight`: **Garland's theorem** for
  the links of the faces of any dimension `ℓ < k`.

**The weight one.** The standard Laplacians belong to `FaceWeight.counting`. The degree of a face
`σ` is the number `cofaceDegree S σ` of the faces that contain `σ` and have one more vertex:

* `sub_le_mul_increasingEigenvalues_counting`, `mul_eigenvalues_up_counting_le`,
  `finrank_redHom_le_sum_eigenvalueCount_counting`.

These are Theorems 1.1 and 1.3, Corollaries 1.2 and 1.4 and the inequalities of Section 4.2 of
A. Lew, *An eigenvalue interlacing approach to Garland's method* (arXiv:2508.17279). Theorem 1.1 and
Corollary 1.2 are due to H. Garland, *p-adic curvature and the cohomology of discrete subgroups of
p-adic groups*, Ann. of Math. 97 (1973).
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.Laplacian

open SetChain

variable {α : Type*} [LinearOrder α] {S : Set (Finset α)}

omit [LinearOrder α] in
/-- Two weights with the same values are equal. -/
theorem FaceWeight.ext_apply {W W' : FaceWeight S} (h : ∀ s, W s = W' s) : W = W' := by
  cases W; cases W'
  congr
  exact funext h

/-! ### Transport along an equality of weights -/

section Transport

variable [Fintype α] {W : FaceWeight S} {k ℓ : ℕ}
  {V : ∀ η : Finset α, FaceWeight (Leray.link S η)}

private theorem finrank_le_of_eq (hV : ∀ η, V η = W.link η) (h : ℓ < k) :
    finrank ℝ (Cochain W (k + 1)) ≤
      finrank ℝ (PiLp 2 fun η : facesFin S (ℓ + 1) => Cochain (V η) (k - ℓ)) := by
  obtain rfl : V = fun η => W.link η := funext hV
  exact finrank_cochain_le W (sub_add_succ_eq h)

private theorem lower_of_eq (hV : ∀ η, V η = W.link η) (h : ℓ < k) {D : ℝ}
    (hD : ∀ s ∈ S, #s = k + 1 → upDegree W s ≤ D * W s) (i : Fin (finrank ℝ (Cochain W (k + 1)))) :
    ((k : ℝ) + 1) * increasingEigenvalues
      (isSymmetric_directSum fun η : facesFin S (ℓ + 1) => isSymmetric_laplacian (V η) (k - ℓ))
        (Fin.castLE (finrank_le_of_eq hV h) i) - (ℓ + 1) * D ≤
          (k - ℓ) * increasingEigenvalues (isSymmetric_laplacian W (k + 1)) i := by
  obtain rfl : V = fun η => W.link η := funext hV
  have h1 := sub_le_mul_increasingEigenvalues_laplacian_of_le (sub_add_succ_eq h) hD i
  rwa [Nat.cast_sub h.le, Nat.cast_add, Nat.cast_one] at h1

private theorem upper_of_eq (hV : ∀ η, V η = W.link η) (h : ℓ < k) {D : ℝ}
    (hD : ∀ s ∈ S, #s = k + 1 → D * W s ≤ upDegree W s) (i : Fin (finrank ℝ (Cochain W (k + 1)))) :
    (k - ℓ) * (isSymmetric_up W (k + 1)).eigenvalues rfl i ≤ ((k : ℝ) + 1) *
      (isSymmetric_directSum fun η : facesFin S (ℓ + 1) => isSymmetric_up (V η) (k - ℓ)).eigenvalues
        rfl (Fin.castLE (finrank_le_of_eq hV h) i) - (ℓ + 1) * D := by
  obtain rfl : V = fun η => W.link η := funext hV
  have h1 := mul_eigenvalues_up_le_of_le (sub_add_succ_eq h) hD i
  rwa [Nat.cast_sub h.le, Nat.cast_add, Nat.cast_one] at h1

end Transport

/-! ### The weight of the facets of a pure complex -/

section Facets

omit [LinearOrder α] in
/-- In the finite complex `S` every face is contained in a face with `N` vertices if and only if
all maximal faces have `N` vertices, that is, if `S` is pure of dimension `N - 1`. -/
theorem forall_exists_facet_iff [Finite α] {N : ℕ} :
    (∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ #t = N) ↔ ∀ s, Maximal (· ∈ S) s → #s = N := by
  constructor
  · intro h s hs
    obtain ⟨t, ht, hst, hc⟩ := h s hs.prop
    rwa [hst.antisymm (hs.le_of_ge ht hst)]
  · intro h s hs
    obtain ⟨t, hst, ht⟩ := (Set.toFinite S).exists_le_maximal hs
    exact ⟨t, ht.prop, hst, h t ht⟩

/-- The links of a pure complex are pure. -/
theorem exists_facet_link {N : ℕ} (hN : ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ #t = N) (η : Finset α) :
    ∀ τ ∈ Leray.link S η, ∃ t ∈ Leray.link S η, τ ⊆ t ∧ #t = N - #η := by
  rintro τ ⟨h1, h2⟩
  obtain ⟨t, ht, hst, hc⟩ := hN _ h2
  have h3 : η ⊆ t := subset_union_right.trans hst
  refine ⟨t \ η, ⟨sdiff_disjoint, by rwa [sdiff_union_of_subset h3]⟩,
    subset_sdiff.2 ⟨subset_union_left.trans hst, h1⟩, ?_⟩
  rw [card_sdiff_of_subset h3, hc]

variable [Fintype α]

/-- The weight of the faces of a pure complex whose facets have `N` vertices: the weight of `s` is
the number of facets that contain `s`. -/
def facetWeight (hS : IsLowerSet S) {N : ℕ} (hN : ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ #t = N) :
    FaceWeight S where
  toFun s := #((facesFin S N).filter fun t => s ⊆ t)
  isLowerSet' := hS
  pos' s hs := by
    obtain ⟨t, ht, hst, hc⟩ := hN s hs
    exact Nat.cast_pos.2 (card_pos.2 ⟨t, mem_filter.2 ⟨mem_facesFin.2 ⟨ht, hc⟩, hst⟩⟩)
  zero' s hs := by
    rw [Nat.cast_eq_zero, card_eq_zero]
    exact filter_eq_empty_iff.2 fun t ht hst => hs (hS hst (mem_facesFin.1 ht).1)

variable (hS : IsLowerSet S) {N : ℕ} (hN : ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ #t = N)

theorem facetWeight_apply (s : Finset α) :
    facetWeight hS hN s = #((facesFin S N).filter fun t => s ⊆ t) := rfl

/-- The weight induced on the link of a face `η` by the number of the facets is the number of the
facets of the link. -/
theorem link_facetWeight (η : Finset α) : (facetWeight hS hN).link η =
    facetWeight (Leray.isLowerSet_link hS η) (exists_facet_link hN η) := by
  refine FaceWeight.ext_apply fun τ => ?_
  by_cases hτ : Disjoint τ η
  · rw [FaceWeight.link_of_disjoint _ hτ, facetWeight_apply, facetWeight_apply]
    refine congrArg _ (card_bij' (fun t _ => t \ η) (fun t _ => t ∪ η) ?_ ?_ ?_ ?_)
    · intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨h1, hc⟩ := mem_facesFin.1 h1
      have h3 : η ⊆ t := subset_union_right.trans h2
      refine mem_filter.2 ⟨mem_facesFin.2 ⟨⟨sdiff_disjoint, by rwa [sdiff_union_of_subset h3]⟩, ?_⟩,
        subset_sdiff.2 ⟨subset_union_left.trans h2, hτ⟩⟩
      rw [card_sdiff_of_subset h3, hc]
    · intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨⟨h1, h3⟩, hc⟩ := mem_facesFin.1 h1
      refine mem_filter.2 ⟨mem_facesFin.2 ⟨h3, ?_⟩, union_subset_union_left h2⟩
      obtain ⟨t', -, ht', hc'⟩ := hN _ h3
      have h4 := card_le_card (subset_union_right.trans ht')
      rw [card_union_of_disjoint h1, hc]
      omega
    · intro t ht
      exact sdiff_union_of_subset (subset_union_right.trans (mem_filter.1 ht).2)
    · intro t ht
      exact union_sdiff_cancel_right (mem_facesFin.1 (mem_filter.1 ht).1).1.1
  · have h : τ ∉ Leray.link S η := fun h => hτ h.1
    rw [FaceWeight.eq_zero _ h, FaceWeight.eq_zero _ h]

/-- The sum of the weights of the faces that contain `s` and have one more vertex is
`(N - #s) W(s)`. -/
theorem upDegree_facetWeight {s : Finset α} (hs : s ∈ S) :
    upDegree (facetWeight hS hN) s = ((N : ℝ) - #s) * facetWeight hS hN s := by
  have h1 : ∑ v ∈ sᶜ, #((facesFin S N).filter fun t => insert v s ⊆ t) =
      ∑ t ∈ (facesFin S N).filter (fun t => s ⊆ t), (N - #s) := by
    simp_rw [card_filter]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun t ht => ?_
    split_ifs with hst
    · rw [← card_filter, ← (mem_facesFin.1 ht).2, ← card_sdiff_of_subset hst]
      congr 1
      ext v
      rw [mem_filter, mem_compl, insert_subset_iff, mem_sdiff]
      tauto
    · exact sum_eq_zero fun v _ => ite_eq_right fun h => hst ((subset_insert v s).trans h)
  obtain ⟨t, -, hst, hc⟩ := hN s hs
  have h2 := card_le_card hst
  rw [hc] at h2
  simp_rw [upDegree, facetWeight_apply]
  rw [← Nat.cast_sum, h1, sum_const, smul_eq_mul, Nat.cast_mul, Nat.cast_sub h2, mul_comm]

end Facets

/-! ### Pure complexes -/

section Pure

variable [Fintype α] {d k ℓ : ℕ} (hS : IsLowerSet S)
  (hd : ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ #t = d + 1)

private theorem upDegree_facetWeight_eq {s : Finset α} (hs : s ∈ S) (hc : #s = k + 1) :
    upDegree (facetWeight hS hd) s = ((d : ℝ) - k) * facetWeight hS hd s := by
  rw [upDegree_facetWeight hS hd hs, hc]
  push_cast
  ring

/-- The number of the faces of dimension `k` is at most the sum of the numbers of faces of dimension
`k - ℓ - 1` in the links of the faces of dimension `ℓ`. -/
theorem finrank_cochain_facetWeight_le (h : ℓ < k) :
    finrank ℝ (Cochain (facetWeight hS hd) (k + 1)) ≤
      finrank ℝ (PiLp 2 fun η : facesFin S (ℓ + 1) => Cochain
        (facetWeight (Leray.isLowerSet_link hS η) (exists_facet_link hd η)) (k - ℓ)) :=
  finrank_le_of_eq (W := facetWeight hS hd) (V := fun η =>
    facetWeight (Leray.isLowerSet_link hS η) (exists_facet_link hd η))
    (fun η => (link_facetWeight hS hd η).symm) h

/-- **Garland's method for all eigenvalues** (Theorem 1.3 of arXiv:2508.17279): let `S` be a pure
complex of dimension `d` with the weights given by the numbers of facets, and let `0 ≤ ℓ < k`. The
eigenvalues in increasing order satisfy
`(k - ℓ) λ_i(L_k(S)) ≥ (k + 1) λ_i(⨁_η L_{k-ℓ-1}(lk η)) - (ℓ + 1) (d - k)`
for all `i`, where `η` ranges over the faces of dimension `ℓ`. -/
theorem sub_le_mul_increasingEigenvalues_facetWeight (h : ℓ < k)
    (i : Fin (finrank ℝ (Cochain (facetWeight hS hd) (k + 1)))) :
    ((k : ℝ) + 1) * increasingEigenvalues
      (isSymmetric_directSum fun η : facesFin S (ℓ + 1) => isSymmetric_laplacian
        (facetWeight (Leray.isLowerSet_link hS η) (exists_facet_link hd η)) (k - ℓ))
      (Fin.castLE (finrank_cochain_facetWeight_le hS hd h) i) - (ℓ + 1) * (d - k) ≤
        (k - ℓ) * increasingEigenvalues (isSymmetric_laplacian (facetWeight hS hd) (k + 1)) i :=
  lower_of_eq (W := facetWeight hS hd) (V := fun η =>
    facetWeight (Leray.isLowerSet_link hS η) (exists_facet_link hd η))
    (fun η => (link_facetWeight hS hd η).symm) h
    (fun _ hs hc => (upDegree_facetWeight_eq hS hd hs hc).le) i

/-- The upper bound for the up Laplacians of a pure complex of dimension `d` (Section 4.2 of
arXiv:2508.17279): for `0 ≤ ℓ < k` the eigenvalues in decreasing order satisfy
`(k - ℓ) λ_i(L⁺_k(S)) ≤ (k + 1) λ_i(⨁_η L⁺_{k-ℓ-1}(lk η)) - (ℓ + 1) (d - k)`. -/
theorem mul_eigenvalues_up_facetWeight_le (h : ℓ < k)
    (i : Fin (finrank ℝ (Cochain (facetWeight hS hd) (k + 1)))) :
    (k - ℓ) * (isSymmetric_up (facetWeight hS hd) (k + 1)).eigenvalues rfl i ≤ ((k : ℝ) + 1) *
      (isSymmetric_directSum fun η : facesFin S (ℓ + 1) => isSymmetric_up
        (facetWeight (Leray.isLowerSet_link hS η) (exists_facet_link hd η)) (k - ℓ)).eigenvalues
      rfl (Fin.castLE (finrank_cochain_facetWeight_le hS hd h) i) - (ℓ + 1) * (d - k) :=
  upper_of_eq (W := facetWeight hS hd) (V := fun η =>
    facetWeight (Leray.isLowerSet_link hS η) (exists_facet_link hd η))
    (fun η => (link_facetWeight hS hd η).symm) h
    (fun _ hs hc => (upDegree_facetWeight_eq hS hd hs hc).ge) i

/-- **The bound for the Betti numbers of a pure complex** (Corollary 1.4 of arXiv:2508.17279): let
`S` be a pure complex of dimension `d` and let `0 ≤ ℓ < k`. The dimension of `H̃_k(S; ℝ)` is at most
the sum over the faces `η` of dimension `ℓ` of the numbers of eigenvalues
`λ ≤ (ℓ + 1) (d - k) / (k + 1)` of the Laplacian of the link of `η` in degree `k - ℓ - 1`. The case
`ℓ = k - 1` is due to M. Hino and S. Kanazawa. -/
theorem finrank_redHom_le_sum_eigenvalueCount_facetWeight (h : ℓ < k) :
    finrank ℝ (RedHom ℝ S k) ≤ ∑ η ∈ facesFin S (ℓ + 1), eigenvalueCount
      (laplacian (facetWeight (Leray.isLowerSet_link hS η) (exists_facet_link hd η)) (k - ℓ))
        ((ℓ + 1) * (d - k) / (k + 1)) := by
  have h1 := finrank_redHom_le_sum_eigenvalueCount_of_le (W := facetWeight hS hd) h
    fun _ hs hc => (upDegree_facetWeight_eq hS hd hs hc).le
  refine h1.trans_eq (sum_congr rfl fun η _ => ?_)
  rw [link_facetWeight, div_mul_eq_mul_div]

/-- **Garland's theorem for the smallest eigenvalue** (Theorem 1.1 of arXiv:2508.17279): let `S` be
a pure complex of dimension `d` and let `0 ≤ ℓ < k`. If all eigenvalues of the Laplacians in degree
`k - ℓ - 1` of the links of the faces of dimension `ℓ` are at least `μ`, then all eigenvalues of the
Laplacian of `S` in degree `k` are at least `((k + 1) μ - (ℓ + 1) (d - k)) / (k - ℓ)`. -/
theorem hasSpectralBound_facetWeight_of_links (h : ℓ < k) {μ : ℝ}
    (hμ : ∀ η ∈ S, #η = ℓ + 1 → HasSpectralBound
      (facetWeight (Leray.isLowerSet_link hS η) (exists_facet_link hd η)) (k - ℓ) μ) :
    HasSpectralBound (facetWeight hS hd) (k + 1)
      (((k + 1) * μ - (ℓ + 1) * (d - k)) / (k - ℓ)) :=
  hasSpectralBound_of_links h (fun _ hs hc => (upDegree_facetWeight_eq hS hd hs hc).le)
    fun η h1 h2 => by rw [link_facetWeight]; exact hμ η h1 h2

/-- **Garland's vanishing theorem** (Corollary 1.2 of arXiv:2508.17279): let `S` be a pure complex
of dimension `d` and let `0 ≤ ℓ < k`. If all eigenvalues of the Laplacians in degree `k - ℓ - 1` of
the links of the faces of dimension `ℓ` are greater than `(ℓ + 1) (d - k) / (k + 1)`, then
`H̃_k(S; ℝ) = 0`. -/
theorem hZero_of_links_facetWeight (h : ℓ < k)
    (hμ : ∀ η ∈ S, #η = ℓ + 1 → ∀ ν, End.HasEigenvalue (laplacian
      (facetWeight (Leray.isLowerSet_link hS η) (exists_facet_link hd η)) (k - ℓ)) ν →
        ((ℓ : ℝ) + 1) * (d - k) / (k + 1) < ν) : HZero ℝ S k :=
  hZero_of_links (W := facetWeight hS hd) h
    (fun _ hs hc => (upDegree_facetWeight_eq hS hd hs hc).le)
    fun η h1 h2 => by
      rw [link_facetWeight, div_mul_eq_mul_div]
      exact hμ η h1 h2

end Pure

/-! ### The weight one -/

section Counting

variable [Fintype α]

/-- The degree of a set `s`: the number of faces that contain `s` and have one more vertex. -/
def cofaceDegree (S : Set (Finset α)) (s : Finset α) : ℕ :=
  #((facesFin S (#s + 1)).filter fun t => s ⊆ t)

/-- The maximal degree of a face with `n` vertices. It is `0` if there is no such face. -/
def maxCofaceDegree (S : Set (Finset α)) (n : ℕ) : ℕ := (facesFin S n).sup (cofaceDegree S)

/-- The minimal degree of a face with `n` vertices. It is `0` if there is no such face. -/
def minCofaceDegree (S : Set (Finset α)) (n : ℕ) : ℕ := ⨅ s : facesFin S n, cofaceDegree S s

variable (hS : IsLowerSet S) {k ℓ : ℕ}

theorem upDegree_counting (s : Finset α) :
    upDegree (FaceWeight.counting hS) s = cofaceDegree S s := by
  classical
  have h1 : ∀ v ∈ sᶜ, FaceWeight.counting hS (insert v s) = if insert v s ∈ S then 1 else 0 := by
    intro v _
    split_ifs with h
    · exact FaceWeight.counting_of_mem hS h
    · exact FaceWeight.eq_zero _ h
  rw [upDegree, sum_congr rfl h1, sum_boole, cofaceDegree]
  refine congrArg _ (card_bij (fun v _ => insert v s) ?_ ?_ ?_)
  · intro v hv
    obtain ⟨h2, h3⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨mem_facesFin.2 ⟨h3, card_insert_of_notMem (mem_compl.1 h2)⟩,
      subset_insert v s⟩
  · intro v hv w _ hvw
    have h2 := mem_compl.1 (mem_filter.1 hv).1
    have h3 : v ∈ insert w s := hvw ▸ mem_insert_self v s
    exact (mem_insert.1 h3).resolve_right h2
  · intro t ht
    obtain ⟨h2, h3⟩ := mem_filter.1 ht
    obtain ⟨h4, h5⟩ := mem_facesFin.1 h2
    obtain ⟨v, hv⟩ : (t \ s).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset h3]; omega
    have h6 : insert v s = t := eq_of_subset_of_card_le
      (insert_subset (mem_sdiff.1 hv).1 h3)
      (by rw [card_insert_of_notMem (mem_sdiff.1 hv).2, h5])
    exact ⟨v, mem_filter.2 ⟨mem_compl.2 (mem_sdiff.1 hv).2, h6 ▸ h4⟩, h6⟩

omit [Fintype α] in
theorem link_counting (η : Finset α) : (FaceWeight.counting hS).link η =
    FaceWeight.counting (Leray.isLowerSet_link hS η) := by
  refine FaceWeight.ext_apply fun τ => ?_
  by_cases hτ : τ ∈ Leray.link S η
  · rw [FaceWeight.counting_of_mem _ hτ, FaceWeight.link_of_disjoint _ hτ.1,
      FaceWeight.counting_of_mem hS hτ.2]
  · rw [FaceWeight.eq_zero _ hτ, FaceWeight.eq_zero _ hτ]

private theorem upDegree_counting_le {s : Finset α} (hs : s ∈ S) (hc : #s = k + 1) :
    upDegree (FaceWeight.counting hS) s ≤
      (maxCofaceDegree S (k + 1) : ℝ) * FaceWeight.counting hS s := by
  rw [upDegree_counting, FaceWeight.counting_of_mem hS hs, mul_one, Nat.cast_le]
  exact le_sup (f := cofaceDegree S) (mem_facesFin.2 ⟨hs, hc⟩)

private theorem le_upDegree_counting {s : Finset α} (hs : s ∈ S) (hc : #s = k + 1) :
    (minCofaceDegree S (k + 1) : ℝ) * FaceWeight.counting hS s ≤
      upDegree (FaceWeight.counting hS) s := by
  rw [upDegree_counting, FaceWeight.counting_of_mem hS hs, mul_one, Nat.cast_le]
  exact ciInf_le (OrderBot.bddBelow _) (⟨s, mem_facesFin.2 ⟨hs, hc⟩⟩ : facesFin S (k + 1))

theorem finrank_cochain_counting_le (h : ℓ < k) :
    finrank ℝ (Cochain (FaceWeight.counting hS) (k + 1)) ≤
      finrank ℝ (PiLp 2 fun η : facesFin S (ℓ + 1) => Cochain
        (FaceWeight.counting (Leray.isLowerSet_link hS η)) (k - ℓ)) :=
  finrank_le_of_eq (W := FaceWeight.counting hS)
    (V := fun η => FaceWeight.counting (Leray.isLowerSet_link hS η))
    (fun η => (link_counting hS η).symm) h

/-- Garland's method for all eigenvalues of the standard Laplacians (Section 4.2 of
arXiv:2508.17279): for `0 ≤ ℓ < k` the eigenvalues in increasing order satisfy
`(k - ℓ) λ_i(L_k(S)) ≥ (k + 1) λ_i(⨁_η L_{k-ℓ-1}(lk η)) - (ℓ + 1) Δ_k(S)`, where `Δ_k(S)` is the
maximal degree of a face of dimension `k`. -/
theorem sub_le_mul_increasingEigenvalues_counting (h : ℓ < k)
    (i : Fin (finrank ℝ (Cochain (FaceWeight.counting hS) (k + 1)))) :
    ((k : ℝ) + 1) * increasingEigenvalues
      (isSymmetric_directSum fun η : facesFin S (ℓ + 1) => isSymmetric_laplacian
        (FaceWeight.counting (Leray.isLowerSet_link hS η)) (k - ℓ))
      (Fin.castLE (finrank_cochain_counting_le hS h) i) - (ℓ + 1) * maxCofaceDegree S (k + 1) ≤
        (k - ℓ) *
          increasingEigenvalues (isSymmetric_laplacian (FaceWeight.counting hS) (k + 1)) i :=
  lower_of_eq (W := FaceWeight.counting hS)
    (V := fun η => FaceWeight.counting (Leray.isLowerSet_link hS η))
    (fun η => (link_counting hS η).symm) h (fun _ => upDegree_counting_le hS) i

/-- The upper bound for the standard up Laplacians (Section 4.2 of arXiv:2508.17279): for
`0 ≤ ℓ < k` the eigenvalues in decreasing order satisfy
`(k - ℓ) λ_i(L⁺_k(S)) ≤ (k + 1) λ_i(⨁_η L⁺_{k-ℓ-1}(lk η)) - (ℓ + 1) δ_k(S)`, where `δ_k(S)` is the
minimal degree of a face of dimension `k`. -/
theorem mul_eigenvalues_up_counting_le (h : ℓ < k)
    (i : Fin (finrank ℝ (Cochain (FaceWeight.counting hS) (k + 1)))) :
    (k - ℓ) * (isSymmetric_up (FaceWeight.counting hS) (k + 1)).eigenvalues rfl i ≤
      ((k : ℝ) + 1) * (isSymmetric_directSum fun η : facesFin S (ℓ + 1) => isSymmetric_up
        (FaceWeight.counting (Leray.isLowerSet_link hS η)) (k - ℓ)).eigenvalues
      rfl (Fin.castLE (finrank_cochain_counting_le hS h) i) -
        (ℓ + 1) * minCofaceDegree S (k + 1) :=
  upper_of_eq (W := FaceWeight.counting hS)
    (V := fun η => FaceWeight.counting (Leray.isLowerSet_link hS η))
    (fun η => (link_counting hS η).symm) h (fun _ => le_upDegree_counting hS) i

/-- The bound for the Betti numbers by the standard Laplacians of the links (Section 4.2 of
arXiv:2508.17279): for `0 ≤ ℓ < k` the dimension of `H̃_k(S; ℝ)` is at most the sum over the faces
`η` of dimension `ℓ` of the numbers of eigenvalues `λ ≤ (ℓ + 1) / (k + 1) * Δ_k(S)` of the Laplacian
of the link of `η` in degree `k - ℓ - 1`. -/
theorem finrank_redHom_le_sum_eigenvalueCount_counting (h : ℓ < k) :
    finrank ℝ (RedHom ℝ S k) ≤ ∑ η ∈ facesFin S (ℓ + 1),
      eigenvalueCount (laplacian (FaceWeight.counting (Leray.isLowerSet_link hS η)) (k - ℓ))
        ((ℓ + 1) / (k + 1) * maxCofaceDegree S (k + 1)) := by
  have h1 := finrank_redHom_le_sum_eigenvalueCount_of_le (W := FaceWeight.counting hS) h
    fun _ => upDegree_counting_le hS
  refine h1.trans_eq (sum_congr rfl fun η _ => ?_)
  rw [link_counting]

end Counting

end TopComb.Laplacian
