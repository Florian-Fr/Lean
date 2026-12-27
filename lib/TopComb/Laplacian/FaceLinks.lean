module

public import TopComb.Laplacian.Links

/-!
# Localization of cochains at the faces with a given number of vertices

Let `W` be a positive weight on the faces of a finite complex `S`, and let `η` be a face. The link
of `η` has the weight `W.link η` with `(W.link η) τ = W (τ ∪ η)`. A cochain `φ` on the faces of `S`
has the localization `φ_η(τ) = ± φ(τ ∪ η)`, a cochain on the link; the sign is that of the shuffle
of `η` and `τ`. For the cochains `φ` of degree `k`, on the faces with `k + 1` vertices, and the
faces `η` with `l` vertices the following identities hold.

* `sum_sqNorm_faceLocalize`: `∑_η ‖φ_η‖² = C(k + 1, l) ‖φ‖²`;
* `sum_sqNorm_adj_faceLocalize`: `∑_η ‖δ* φ_η‖² = C(k, l) ‖δ* φ‖²`;
* `sum_sqNorm_cobd_faceLocalize`:
  `∑_η ‖δ φ_η‖² = C(k, l) ‖δ φ‖² + (C(k + 1, l) - C(k, l)) ∑_σ deg(σ) φ(σ)²`, where `deg(σ)` is the
  sum of the weights of the faces that contain `σ` and have one more vertex (`upDegree`).

The weights are arbitrary. These are Propositions 4.3 and 4.4 of A. Lew, *An eigenvalue interlacing
approach to Garland's method* (arXiv:2508.17279), written as identities of quadratic forms. The
signs are those of Lemma 4.5 there: `δ φ_η(τ)` is up to the sign of the shuffle the partial sum of
`δ φ(τ ∪ η)` over the vertices of `τ`.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.Laplacian

open SetChain

variable {α : Type*} [LinearOrder α] {S : Set (Finset α)}

/-- The weight `τ ↦ W (τ ∪ η)` on the link of `η`. -/
def FaceWeight.link (W : FaceWeight S) (η : Finset α) : FaceWeight (Leray.link S η) where
  toFun τ := if Disjoint τ η then W (τ ∪ η) else 0
  isLowerSet' := Leray.isLowerSet_link W.isLowerSet η
  pos' τ hτ := by rw [ite_eq_left hτ.1]; exact W.pos hτ.2
  zero' τ hτ := by
    split_ifs with h
    · exact W.eq_zero fun h' => hτ ⟨h, h'⟩
    · rfl

theorem FaceWeight.link_apply (W : FaceWeight S) (η τ : Finset α) :
    W.link η τ = if Disjoint τ η then W (τ ∪ η) else 0 := rfl

theorem FaceWeight.link_of_disjoint (W : FaceWeight S) {η τ : Finset α} (h : Disjoint τ η) :
    W.link η τ = W (τ ∪ η) := ite_eq_left h

/-! ### Signs -/

theorem sgn_union {s t : Finset α} (h : Disjoint s t) (v : α) :
    sgn ℝ (s ∪ t) v = sgn ℝ s v * sgn ℝ t v := by
  rw [sgn, sgn, sgn, ← pow_add, pos, pos, pos, filter_union,
    card_union_of_disjoint (disjoint_filter_filter h)]

theorem sgn_insert_self (s : Finset α) (v : α) : sgn ℝ (insert v s) v = sgn ℝ s v := by
  rw [sgn, sgn, pos, pos, filter_insert, ite_eq_right (lt_irrefl v)]

/-- The sign `(-1) ^ #{(i, j) | i ∈ τ, j ∈ η, j < i}` of the shuffle of `η` and `τ`. -/
def shuffleSign (η τ : Finset α) : ℝ := ∏ v ∈ τ, sgn ℝ η v

theorem shuffleSign_sq (η τ : Finset α) : shuffleSign η τ ^ 2 = 1 := by
  rw [shuffleSign, ← prod_pow]
  exact prod_eq_one fun v _ => sgn_sq_real η v

theorem shuffleSign_erase {η τ : Finset α} {v : α} (hv : v ∈ τ) :
    shuffleSign η τ = sgn ℝ η v * shuffleSign η (τ.erase v) := (mul_prod_erase τ _ hv).symm

theorem shuffleSign_insert {η τ : Finset α} {v : α} (hv : v ∉ τ) :
    shuffleSign η (insert v τ) = sgn ℝ η v * shuffleSign η τ := prod_insert hv

/-! ### The localization at a face -/

/-- The function `τ ↦ ± φ(τ ∪ η)` on the sets disjoint from `η`, extended by zero. -/
def shuffleLocalize (η : Finset α) (φ : Finset α → ℝ) (τ : Finset α) : ℝ :=
  if Disjoint τ η then shuffleSign η τ * φ (τ ∪ η) else 0

theorem shuffleLocalize_of_disjoint {η τ : Finset α} (h : Disjoint τ η) (φ : Finset α → ℝ) :
    shuffleLocalize η φ τ = shuffleSign η τ * φ (τ ∪ η) := ite_eq_left h

/-- The coboundary of the localization at `η` is, up to sign, the part of the coboundary of the
cochain that belongs to the vertices outside of `η`. -/
theorem cobd_shuffleLocalize {η τ : Finset α} (h : Disjoint τ η) (φ : Finset α → ℝ) :
    cobd (shuffleLocalize η φ) τ =
      shuffleSign η τ * ∑ v ∈ τ, sgn ℝ (τ ∪ η) v * φ ((τ ∪ η).erase v) := by
  rw [cobd, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have h1 : v ∉ η := disjoint_left.1 h hv
  rw [shuffleLocalize_of_disjoint (h.mono_left (erase_subset v τ)), shuffleSign_erase hv,
    sgn_union h, erase_union_distrib, erase_eq_of_notMem h1]
  linear_combination (-sgn ℝ τ v * shuffleSign η (τ.erase v) * φ (τ.erase v ∪ η)) *
    sgn_sq_real η v

variable [Fintype α] {W : FaceWeight S}

/-- The adjoint of the coboundary commutes with the localization at `η`, up to the sign. -/
theorem adj_shuffleLocalize {η τ : Finset α} (h : Disjoint τ η) (φ : Finset α → ℝ) :
    (W.link η).adj (shuffleLocalize η φ) τ = shuffleSign η τ * W.adj φ (τ ∪ η) := by
  rw [FaceWeight.adj, FaceWeight.adj, W.link_of_disjoint h, mul_div_assoc', mul_sum]
  congr 1
  symm
  refine sum_subset_zero_on_sdiff (compl_subset_compl.2 subset_union_left) ?_ ?_
  · intro v hv
    rw [mem_sdiff, mem_compl, mem_compl, not_not, mem_union] at hv
    have h1 : ¬ Disjoint (insert v τ) η := fun h' =>
      disjoint_left.1 h' (mem_insert_self v τ) (hv.2.resolve_left hv.1)
    rw [FaceWeight.link_apply, ite_eq_right h1, zero_mul, mul_zero]
  · intro v hv
    rw [mem_compl, mem_union, not_or] at hv
    have h1 : Disjoint (insert v τ) η := disjoint_insert_left.2 ⟨hv.2, h⟩
    rw [W.link_of_disjoint h1, shuffleLocalize_of_disjoint h1, shuffleSign_insert hv.1,
      insert_union, sgn_insert_self, sgn_insert_self, sgn_union h]
    ring

/-! ### Counting -/

omit [LinearOrder α] [Fintype α] in
/-- The number of `l`-subsets of `t` that are disjoint from a subset `s` of `t`. -/
theorem card_filter_powersetCard_disjoint [DecidableEq α] (s t : Finset α) (l : ℕ) :
    #((t.powersetCard l).filter fun η => Disjoint s η) = (#(t \ s)).choose l := by
  rw [← card_powersetCard]
  congr 1
  ext η
  rw [mem_filter, mem_powersetCard, mem_powersetCard, subset_sdiff, disjoint_comm]
  tauto

omit [LinearOrder α] [Fintype α] in
/-- `∑_η (∑_{v ∈ t \ η} a v)² = C(k, l) (∑_v a v)² + (C(k + 1, l) - C(k, l)) ∑_v (a v)²`, where `η`
ranges over the `l`-subsets of a set `t` with `k + 2` elements. -/
theorem sum_powersetCard_sum_sdiff_sq [DecidableEq α] {t : Finset α} {k : ℕ} (ht : #t = k + 2)
    (l : ℕ) (a : α → ℝ) :
    ∑ η ∈ t.powersetCard l, (∑ v ∈ t \ η, a v) ^ 2 = k.choose l * (∑ v ∈ t, a v) ^ 2 +
      ((k + 1).choose l - k.choose l) * ∑ v ∈ t, a v ^ 2 := by
  have h1 : ∀ η, (∑ v ∈ t \ η, a v) ^ 2 =
      ∑ u ∈ t, ∑ v ∈ t, if Disjoint {u, v} η then a u * a v else 0 := by
    intro η
    rw [sq, ← filter_notMem_eq_sdiff, sum_filter, sum_mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases hu : u ∈ η <;> by_cases hv : v ∈ η <;> simp [hu, hv]
  have h2 : ∀ u ∈ t, ∀ v ∈ t, ∑ η ∈ t.powersetCard l,
      (if Disjoint {u, v} η then a u * a v else 0) = k.choose l * (a u * a v) +
        if u = v then ((k + 1).choose l - k.choose l) * a u ^ 2 else 0 := by
    intro u hu v hv
    rw [← sum_filter, sum_const, card_filter_powersetCard_disjoint, nsmul_eq_mul,
      card_sdiff_of_subset (insert_subset hu (singleton_subset_iff.2 hv)), ht]
    split_ifs with huv
    · subst huv
      rw [pair_eq_singleton, card_singleton, show k + 2 - 1 = k + 1 from rfl]
      ring
    · rw [card_pair huv, Nat.add_sub_cancel, add_zero]
  simp_rw [h1]
  rw [sum_comm, sum_congr rfl fun u _ => sum_comm,
    sum_congr rfl fun u hu => sum_congr rfl fun v hv => h2 u hu v hv]
  simp_rw [sum_add_distrib]
  congr 1
  · rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun u _ => (mul_sum _ _ _).symm
  · rw [mul_sum]
    exact sum_congr rfl fun u hu => by rw [sum_ite_eq, ite_eq_left hu]

/-- Sums over the faces `η` with `l` vertices and the sets disjoint from `η`, by the union. -/
theorem sum_facesFin_sum_union (W : FaceWeight S) (l : ℕ) (F : Finset α → Finset α → ℝ) :
    ∑ η ∈ facesFin S l, ∑ τ, (if Disjoint τ η then W (τ ∪ η) * F η (τ ∪ η) else 0) =
      ∑ t, W t * ∑ η ∈ t.powersetCard l, F η t := by
  have h1 : ∀ η, ∑ τ, (if Disjoint τ η then W (τ ∪ η) * F η (τ ∪ η) else 0) =
      ∑ t, if η ⊆ t then W t * F η t else 0 := by
    intro η
    rw [← sum_filter, ← sum_filter]
    refine sum_bij' (fun τ _ => τ ∪ η) (fun t _ => t \ η) ?_ ?_ ?_ ?_ ?_
    · exact fun τ _ => mem_filter.2 ⟨mem_univ _, subset_union_right⟩
    · exact fun t _ => mem_filter.2 ⟨mem_univ _, sdiff_disjoint⟩
    · exact fun τ hτ => union_sdiff_cancel_right (mem_filter.1 hτ).2
    · exact fun t ht => sdiff_union_of_subset (mem_filter.1 ht).2
    · exact fun _ _ => rfl
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t ∈ S
  · rw [← sum_filter, mul_sum]
    refine sum_congr ?_ fun _ _ => rfl
    ext η
    rw [mem_filter, mem_facesFin, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨W.mem_of_subset ht h.1, h.2⟩, h.1⟩⟩
  · rw [W.eq_zero ht, zero_mul]
    exact sum_eq_zero fun η _ => by rw [zero_mul, ite_self]

/-! ### The three identities -/

variable {k l m : ℕ}

omit [Fintype α] in
theorem shuffleLocalize_mem (φ : Cochain W (k + 1)) (hk : m + l = k + 1) {η : Finset α}
    (hη : #η = l) : shuffleLocalize η φ ∈ cochainSubmodule (Leray.link S η) m := by
  intro τ hτ
  by_cases h : Disjoint τ η
  · rw [shuffleLocalize_of_disjoint h, φ.mem (τ ∪ η), mul_zero]
    rintro ⟨h1, h2⟩
    rw [card_union_of_disjoint h] at h2
    exact hτ ⟨⟨h, h1⟩, by omega⟩
  · exact ite_eq_right h

/-- **The localization of a cochain at a face** `η`: the cochain `φ_η(τ) = ± φ(τ ∪ η)` on the link
of `η`. The degrees are such that `m + l = k + 1`, where `η` has `l` vertices. -/
def faceLocalize (W : FaceWeight S) (hk : m + l = k + 1) {η : Finset α} (hη : #η = l) :
    Cochain W (k + 1) →ₗ[ℝ] Cochain (W.link η) m where
  toFun φ := Cochain.mk (shuffleLocalize η φ) (shuffleLocalize_mem φ hk hη)
  map_add' φ ψ := by
    refine Cochain.ext fun τ h _ => ?_
    simp only [Cochain.mk_apply, Cochain.coe_add, Pi.add_apply, shuffleLocalize_of_disjoint h.1]
    ring
  map_smul' c φ := by
    refine Cochain.ext fun τ h _ => ?_
    simp only [Cochain.mk_apply, Cochain.coe_smul, Pi.smul_apply, shuffleLocalize_of_disjoint h.1,
      smul_eq_mul, RingHom.id_apply]
    ring

omit [Fintype α] in
@[simp] theorem coe_faceLocalize (hk : m + l = k + 1) {η : Finset α} (hη : #η = l)
    (φ : Cochain W (k + 1)) : ⇑(faceLocalize W hk hη φ) = shuffleLocalize η φ := rfl

/-- The square sums on the links, collected by the faces of the complex. -/
private theorem sum_sqNorm_link (l : ℕ) (G F : Finset α → Finset α → ℝ)
    (h : ∀ η τ, Disjoint τ η → G η τ ^ 2 = F η (τ ∪ η)) :
    ∑ η ∈ facesFin S l, (W.link η).sqNorm (G η) =
      ∑ t, W t * ∑ η ∈ t.powersetCard l, F η t := by
  rw [← sum_facesFin_sum_union]
  refine sum_congr rfl fun η _ => sum_congr rfl fun τ _ => ?_
  rw [FaceWeight.link_apply]
  split_ifs with h1
  · rw [h η τ h1]
  · rw [zero_mul]

/-- `∑_η ‖φ_η‖² = C(k + 1, l) ‖φ‖²` for the cochains of degree `k` and the faces `η` with `l`
vertices. -/
theorem sum_sqNorm_faceLocalize (φ : Cochain W (k + 1)) (l : ℕ) :
    ∑ η ∈ facesFin S l, (W.link η).sqNorm (shuffleLocalize η φ) =
      (k + 1).choose l * W.sqNorm φ := by
  rw [sum_sqNorm_link l _ (fun _ t => φ t ^ 2) fun η τ h => by
    rw [shuffleLocalize_of_disjoint h, mul_pow, shuffleSign_sq, one_mul]]
  rw [FaceWeight.sqNorm, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_const, card_powersetCard, nsmul_eq_mul]
  by_cases ht : #t = k + 1
  · rw [ht]; ring
  · rw [φ.apply_of_card_ne ht]; simp

/-- `∑_η ‖δ* φ_η‖² = C(k, l) ‖δ* φ‖²` for the cochains of degree `k` and the faces `η` with `l`
vertices. -/
theorem sum_sqNorm_adj_faceLocalize (φ : Cochain W (k + 1)) (l : ℕ) :
    ∑ η ∈ facesFin S l, (W.link η).sqNorm ((W.link η).adj (shuffleLocalize η φ)) =
      k.choose l * W.sqNorm (W.adj φ) := by
  rw [sum_sqNorm_link l _ (fun _ t => W.adj φ t ^ 2) fun η τ h => by
    rw [adj_shuffleLocalize h, mul_pow, shuffleSign_sq, one_mul]]
  rw [FaceWeight.sqNorm, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_const, card_powersetCard, nsmul_eq_mul]
  by_cases ht : #t = k
  · rw [ht]; ring
  · rw [← Cochain.coe_adjoint_d, Cochain.apply_of_card_ne _ ht]; simp

/-- `∑_t W(t) ∑_{v ∈ t} φ(t \ v)² = ∑_s deg(s) φ(s)²`. -/
theorem sum_weight_mul_sum_erase_sq (W : FaceWeight S) (φ : Finset α → ℝ) :
    ∑ t, W t * ∑ v ∈ t, φ (t.erase v) ^ 2 = ∑ s, upDegree W s * φ s ^ 2 := by
  simp_rw [mul_sum]
  rw [sum_sum_mem_eq fun t v => W t * φ (t.erase v) ^ 2]
  refine sum_congr rfl fun s _ => ?_
  rw [upDegree, sum_mul]
  exact sum_congr rfl fun v hv => by rw [erase_insert (mem_compl.1 hv)]

/-- `∑_η ‖δ φ_η‖² = C(k, l) ‖δ φ‖² + (C(k + 1, l) - C(k, l)) ∑_σ deg(σ) φ(σ)²` for the cochains of
degree `k` and the faces `η` with `l` vertices. -/
theorem sum_sqNorm_cobd_faceLocalize (φ : Cochain W (k + 1)) (l : ℕ) :
    ∑ η ∈ facesFin S l, (W.link η).sqNorm (cobd (shuffleLocalize η φ)) =
      k.choose l * W.sqNorm (cobd φ) +
        ((k + 1).choose l - k.choose l) * ∑ s, upDegree W s * φ s ^ 2 := by
  rw [sum_sqNorm_link l _ (fun η t => (∑ v ∈ t \ η, sgn ℝ t v * φ (t.erase v)) ^ 2) fun η τ h => by
    rw [cobd_shuffleLocalize h, mul_pow, shuffleSign_sq, one_mul, union_sdiff_cancel_right h]]
  rw [← sum_weight_mul_sum_erase_sq, FaceWeight.sqNorm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : #t = k + 2
  · rw [sum_powersetCard_sum_sdiff_sq ht, ← cobd]
    simp only [mul_pow, sgn_sq_real, one_mul]
    ring
  · have h1 : ∀ v ∈ t, φ (t.erase v) = 0 := fun v hv => φ.apply_of_card_ne (by
      rw [card_erase_of_mem hv]
      have := card_pos.2 ⟨v, hv⟩
      omega)
    rw [Cochain.cobd_eq_zero_of_card_ne φ ht, sum_eq_zero fun η _ => ?_, sum_eq_zero fun v hv => ?_]
    · simp
    · rw [h1 v hv, sq, zero_mul]
    · rw [sum_eq_zero fun v hv => ?_, sq, zero_mul]
      rw [h1 v (sdiff_subset hv), mul_zero]

end TopComb.Laplacian
