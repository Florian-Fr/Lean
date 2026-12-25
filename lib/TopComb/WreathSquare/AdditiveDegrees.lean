module

public import TopComb.WreathSquare.Additive
public import TopComb.WreathSquare.PowerOperation
public import TopComb.Cohomology.ModTwo.HomogeneousBasis

@[expose] public section

/-!
# The additive basis of `H*((X × X × S^k)/±)` and the dimensions of the cohomology groups

Let `W = WreathSquare X k`, `f ∈ H¹(W; 𝔽₂)` the class of the double cover `X × X × S^k → W`, and let
`P : Hʲ(X) → H²ʲ(W)` be the power operation `powerOp k`.

* `powerBasis`: let `v_i ∈ H^{d_i}(X; 𝔽₂)`, `i ∈ I`, be classes that form a basis of `H*(X; 𝔽₂)`,
  with a linear order on `I`. For `k ≥ 1` and a space `X` with finite dimensional cohomology groups
  the classes
  1. `P(v_i) f^j`, `i ∈ I`, `0 ≤ j ≤ k`, of degree `2 d_i + j`,
  2. `T(v_i × v_j)`, `i < j`, of degree `d_i + d_j`,
  3. `T'(v_i × v_j)`, `i < j`, of degree `d_i + d_j + k`,

  form a basis of `H*(W; 𝔽₂)`. This is Theorem 3.6 of arXiv:2004.12350, with `d = k + 1`.
* `finrank_cohomology`: the dimension of `Hⁿ(W; 𝔽₂)` for all `k ≥ 0`, in terms of the dimensions of
  the groups `Hⁱ(X; 𝔽₂)`. Here `pairDim X m` is the number of pairs `i < j` with `d_i + d_j = m`
  (`card_pairs`).

P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

noncomputable section

namespace TopComb.WreathSquare

open Topology Examples Module Height Height.DoubleCover IsSwapSequence
open TopComb.Postnikov (pull pull_comp)

variable {X : Type} [TopologicalSpace X] {k : ℕ}

/-- The pullback of `P(a)` to `X × X × S^k` is the pullback of `a × a`. -/
theorem pullRing_mk_powerOp {j : ℕ} (a : H X j) :
    pullRing mk (cls (2 * j) (powerOp k a)) =
      pullRing Cover.toProd (crossRing (cls j a) (cls j a)) := by
  rw [pullRing_cls, pull_mk_powerOp, crossRing_cls (two_mul j).symm, pullRing_cls]

/-- The class `T(b)` of a class `b` of degree `n`. -/
theorem transferProd_cls {n : ℕ} (b : H (X × X) n) : transferProd X k (cls n b) =
    cls n (transfer isQuotientCoveringMap_mk n (pull Cover.toProd R n b)) := by
  change transferRing _ (coverClass X k 0 _) = _
  rw [coverClass_zero, pullRing_cls, transferRing_cls]

/-- The class `T(b)` of a class `b` of degree `n` has degree `n`, and `T'(b)` has degree `n + k`. -/
theorem exists_transferClass_cls (e : Fin 2) {n : ℕ} (b : H (X × X) n) :
    ∃ a, transferClass X k e (cls n b) = cls (n + e * k) a := by
  fin_cases e
  · refine ⟨(transferProd X k (cls n b) : HRing _) (n + 0 * k), ?_⟩
    change transferProd X k _ = cls (n + 0 * k) _
    rw [transferProd_cls, ← cls_congr (show n = n + 0 * k by omega), cls_apply_same]
  · change ∃ a, transferRing _ (coverClass X k 1 _) = cls (n + 1 * k) a
    rw [coverClass_one, pullRing_cls, pullRing_cls, cls_mul (show n + k = n + 1 * k by omega),
      transferRing_cls]
    exact ⟨_, rfl⟩

/-! ### The basis -/

section Basis

variable {I : Type*} [LinearOrder I]

/-- The degrees of the elements of the basis. -/
def basisDegree (d : I → ℕ) (k : ℕ) : (I × Fin (k + 1)) ⊕ (Pairs I × Fin 2) → ℕ :=
  Sum.elim (fun s ↦ 2 * d s.1 + s.2) fun s ↦ d s.1.1.1 + d s.1.1.2 + s.2 * k

variable (hk : 1 ≤ k) (hX : ∀ p, Module.Finite F (H X p)) {d : I → ℕ} {v : ∀ i, H X (d i)}
  (b : Basis I F (HRing X)) (hb : ∀ i, b i = cls (d i) (v i))

/-- **The additive basis of `H*((X × X × S^k)/±; 𝔽₂)`** (Theorem 3.6 of arXiv:2004.12350): the
classes `P(v_i) f^j`, `0 ≤ j ≤ k`, and `T(v_i × v_j)`, `T'(v_i × v_j)`, `i < j`, for a homogeneous
basis `v_i` of `H*(X; 𝔽₂)`; see `powerBasis_inl`, `powerBasis_inr`, `exists_powerBasis_eq_cls`. -/
def powerBasis : Basis ((I × Fin (k + 1)) ⊕ (Pairs I × Fin 2)) F (HRing (WreathSquare X k)) :=
  additiveBasis hk hX b (fun i ↦ cls (2 * d i) (powerOp k (v i))) fun i ↦ by
    rw [pullRing_mk_powerOp, hb]

@[simp] theorem powerBasis_inl (i : I) (j : Fin (k + 1)) :
    powerBasis hk hX b hb (.inl (i, j)) =
      cls (2 * d i) (powerOp k (v i)) * cls 1 (firstClass X k) ^ (j : ℕ) :=
  additiveBasis_inl hk hX b _ _ i j

@[simp] theorem powerBasis_inr (q : Pairs I) (e : Fin 2) : powerBasis hk hX b hb (.inr (q, e)) =
    transferClass X k e (crossRing (cls _ (v q.1.1)) (cls _ (v q.1.2))) := by
  rw [← hb, ← hb]
  exact additiveBasis_inr hk hX b _ _ q e

/-- The elements of the basis are homogeneous. -/
theorem exists_powerBasis_eq_cls (s : (I × Fin (k + 1)) ⊕ (Pairs I × Fin 2)) :
    ∃ a, powerBasis hk hX b hb s = cls (basisDegree d k s) a := by
  obtain ⟨i, j⟩ | ⟨q, e⟩ := s
  · rw [powerBasis_inl, ← cls_mono, cls_mul rfl]
    exact ⟨_, rfl⟩
  · rw [powerBasis_inr, crossRing_cls rfl]
    exact exists_transferClass_cls e _

end Basis

/-! ### Dimensions -/

/-- The number of pairs `i < j` with `d_i + d_j = m`, for a homogeneous basis
`v_i ∈ H^{d_i}(X; 𝔽₂)`: half of the difference of `dim Hᵐ(X × X)` and, for even `m`, of
`dim H^{m/2}(X)`. -/
def pairDim (X : Type) [TopologicalSpace X] (m : ℕ) : ℕ :=
  (finrank F (H (X × X) m) - if Even m then finrank F (H X (m / 2)) else 0) / 2

section Count

variable {I : Type*} [LinearOrder I] {d : I → ℕ} (b : Basis I F (HRing X))
  (hb : ∀ i, ∃ a, b i = cls (d i) a) (hX : ∀ p, Module.Finite F (H X p))

include b hb hX

omit [LinearOrder I] in
theorem finite_degree (m : ℕ) : Finite {i // d i = m} :=
  have := hX m
  Module.Finite.finite_basis (degreeBasis b hb m)

omit [LinearOrder I] in
theorem exists_crossBasis_eq_cls (s : I × I) :
    ∃ a, crossBasis hX b b s = cls (d s.1 + d s.2) a := by
  obtain ⟨i, j⟩ := s
  obtain ⟨a, ha⟩ := hb i
  obtain ⟨a', ha'⟩ := hb j
  rw [crossBasis_apply, ha, ha', crossRing_cls rfl]
  exact ⟨_, rfl⟩

omit [LinearOrder I] in
theorem finite_pairs (m : ℕ) : Finite {s : I × I // d s.1 + d s.2 = m} :=
  have := finite_prod hX hX m
  Module.Finite.finite_basis (degreeBasis (crossBasis hX b b) (exists_crossBasis_eq_cls b hb hX) m)

/-- The number of the pairs `i < j` with `d_i + d_j = m`. -/
theorem two_mul_card_pairs (m : ℕ) :
    2 * Nat.card {q : Pairs I // d q.1.1 + d q.1.2 = m} +
      (if Even m then finrank F (H X (m / 2)) else 0) = finrank F (H (X × X) m) := by
  have := finite_pairs b hb hX m
  rw [finrank_eq_card_degree (crossBasis hX b b) (exists_crossBasis_eq_cls b hb hX) m]
  let L := {q : Pairs I // d q.1.1 + d q.1.2 = m}
  let D := {i : I // d i + d i = m}
  let e : (L ⊕ L) ⊕ D → {s : I × I // d s.1 + d s.2 = m} := Sum.elim
    (Sum.elim (fun q ↦ ⟨q.1.1, q.2⟩) fun q ↦ ⟨q.1.1.swap, (add_comm _ _).trans q.2⟩)
    fun i ↦ ⟨(i.1, i.1), i.2⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ((⟨⟨⟨i, j⟩, h⟩, hm⟩ | ⟨⟨⟨i, j⟩, h⟩, hm⟩) | ⟨i, hm⟩)
        ((⟨⟨⟨i', j'⟩, h'⟩, hm'⟩ | ⟨⟨⟨i', j'⟩, h'⟩, hm'⟩) | ⟨i', hm'⟩) heq <;>
      · simp only [e, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.swap_prod_mk,
          Prod.mk.injEq] at heq
        obtain ⟨h1, h2⟩ := heq
        subst h1
        try subst h2
        try change _ < _ at h
        try change _ < _ at h'
        first
        | rfl
        | exact absurd h (lt_asymm h')
        | exact absurd h (lt_irrefl _)
        | exact absurd h' (lt_irrefl _)
    · rintro ⟨⟨i, j⟩, hm⟩
      rcases lt_trichotomy i j with h | h | h
      · exact ⟨.inl (.inl ⟨⟨(i, j), h⟩, hm⟩), rfl⟩
      · obtain rfl : i = j := h
        exact ⟨.inr ⟨i, hm⟩, rfl⟩
      · exact ⟨.inl (.inr ⟨⟨(j, i), h⟩, (add_comm _ _).trans hm⟩), rfl⟩
  have hf : Finite ((L ⊕ L) ⊕ D) := Finite.of_injective e he.1
  have : Finite (L ⊕ L) := Finite.of_injective (Sum.inl : L ⊕ L → (L ⊕ L) ⊕ D) Sum.inl_injective
  have : Finite D := Finite.of_injective (Sum.inr : D → (L ⊕ L) ⊕ D) Sum.inr_injective
  have : Finite L := Finite.of_injective (Sum.inl : L → L ⊕ L) Sum.inl_injective
  rw [← Nat.card_eq_of_bijective e he, Nat.card_sum, Nat.card_sum, two_mul]
  congr 1
  split_ifs with hm
  · rw [finrank_eq_card_degree b hb]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
    obtain ⟨r, rfl⟩ := hm
    omega
  · have : IsEmpty D := ⟨fun i ↦ hm ⟨_, i.2.symm⟩⟩
    exact Nat.card_of_isEmpty.symm

theorem card_pairs (m : ℕ) :
    Nat.card {q : Pairs I // d q.1.1 + d q.1.2 = m} = pairDim X m := by
  rw [pairDim, ← two_mul_card_pairs b hb hX m]
  omega

end Count

/-- `dim Hᵐ(X × X)` is twice the number of pairs `i < j` with `d_i + d_j = m`, plus, for even `m`,
the dimension of `H^{m/2}(X)`. -/
theorem two_mul_pairDim_add (hX : ∀ p, Module.Finite F (H X p)) (m : ℕ) :
    2 * pairDim X m + (if Even m then finrank F (H X (m / 2)) else 0) =
      finrank F (H (X × X) m) := by
  let B := homogeneousBasis (X := X) fun p ↦ finBasis F (H X p)
  let := IsWellOrder.linearOrder
    (WellOrderingRel (α := Σ p, Fin (finrank F (H X p))))
  rw [← card_pairs B (d := Sigma.fst) (fun s ↦ ⟨_, homogeneousBasis_apply _ s⟩) hX,
    two_mul_card_pairs B (fun s ↦ ⟨_, homogeneousBasis_apply _ s⟩) hX]

/-- The dimensions of the cohomology groups, computed with a homogeneous basis. -/
theorem finrank_cohomology_of_basis {I : Type*} [LinearOrder I] (hk : 1 ≤ k)
    (hX : ∀ p, Module.Finite F (H X p)) {d : I → ℕ} {v : ∀ i, H X (d i)}
    (B : Basis I F (HRing X)) (hB : ∀ i, B i = cls (d i) (v i)) (n : ℕ) :
    finrank F (H (WreathSquare X k) n) =
      (∑ j ∈ Finset.range (k + 1),
        if j ≤ n ∧ Even (n - j) then finrank F (H X ((n - j) / 2)) else 0) +
      pairDim X n + if k ≤ n then pairDim X (n - k) else 0 := by
  have hB' (i : I) : ∃ a, B i = cls (d i) a := ⟨_, hB i⟩
  let W := powerBasis hk hX B hB
  have hW := exists_powerBasis_eq_cls hk hX B hB
  rw [finrank_eq_card_degree W hW n]
  have hfin : Finite {s // basisDegree d k s = n} :=
    have := finite_cohomology (k := k) hX n
    Module.Finite.finite_basis (degreeBasis W hW n)
  let A (j : Fin (k + 1)) := {i : I // 2 * d i + j = n}
  let L := {q : Pairs I // d q.1.1 + d q.1.2 = n}
  let L' := {q : Pairs I // d q.1.1 + d q.1.2 + k = n}
  let e : (Σ j, A j) ⊕ (L ⊕ L') → {s // basisDegree d k s = n} := Sum.elim
    (fun s ↦ ⟨.inl (s.2.1, s.1), s.2.2⟩) (Sum.elim
      (fun q ↦ ⟨.inr (q.1, 0), by simpa [basisDegree] using q.2⟩)
      fun q ↦ ⟨.inr (q.1, 1), by simpa [basisDegree] using q.2⟩)
  have he : Function.Bijective e := by
    constructor
    · rintro (⟨j, i, hi⟩ | q | q) (⟨j', i', hi'⟩ | q' | q') h <;>
        have h1 := congrArg Subtype.val h <;> simp only [e, Sum.elim_inl, Sum.elim_inr,
          Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, Fin.zero_eq_one_iff,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, and_false, and_true] at h1
      · obtain ⟨rfl, rfl⟩ := h1
        rfl
      · rw [Subtype.ext h1]
      · rw [Subtype.ext h1]
    · rintro ⟨⟨i, j⟩ | ⟨q, e⟩, h⟩
      · exact ⟨.inl ⟨j, i, h⟩, rfl⟩
      · fin_cases e
        · exact ⟨.inr (.inl ⟨q, by simpa [basisDegree] using h⟩), rfl⟩
        · exact ⟨.inr (.inr ⟨q, by simpa [basisDegree] using h⟩), rfl⟩
  have h0 : Finite ((Σ j, A j) ⊕ (L ⊕ L')) := Finite.of_injective e he.1
  have h1 : Finite (Σ j, A j) :=
    Finite.of_injective (Sum.inl : _ → (Σ j, A j) ⊕ (L ⊕ L')) Sum.inl_injective
  have h2 : Finite (L ⊕ L') :=
    Finite.of_injective (Sum.inr : _ → (Σ j, A j) ⊕ (L ⊕ L')) Sum.inr_injective
  have h3 : Finite L := Finite.of_injective (Sum.inl : L → L ⊕ L') Sum.inl_injective
  have h4 : Finite L' := Finite.of_injective (Sum.inr : L' → L ⊕ L') Sum.inr_injective
  have h5 (j) : Finite (A j) := Finite.of_injective (Sigma.mk (β := A) j) sigma_mk_injective
  rw [← Nat.card_eq_of_bijective e he, Nat.card_sum, Nat.card_sum, Nat.card_sigma, add_assoc,
    ← Fin.sum_univ_eq_sum_range
      (fun j ↦ if j ≤ n ∧ Even (n - j) then finrank F (H X ((n - j) / 2)) else 0)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (congrArg₂ (· + ·)
    (card_pairs B hB' hX n) ?_)
  · split_ifs with h
    · rw [finrank_eq_card_degree B hB']
      refine Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
      obtain ⟨h, r, hr⟩ := h
      omega
    · have : IsEmpty (A j) := ⟨fun i ↦ h ⟨by have := i.2; omega, d i.1, by have := i.2; omega⟩⟩
      exact Nat.card_of_isEmpty
  · split_ifs with h
    · rw [← card_pairs B hB' hX (n - k)]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ by omega)
    · have : IsEmpty L' := ⟨fun q ↦ h (by have := q.2; omega)⟩
      exact Nat.card_of_isEmpty

/-- **The dimensions of the cohomology groups of `(X × X × S^k)/±`**, for a space `X` with finite
dimensional cohomology groups:
`dim Hⁿ = ∑_{j ≤ k, 2q + j = n} dim H^q(X) + π(n) + π(n - k)`, where `π = pairDim X`. -/
theorem finrank_cohomology (hX : ∀ p, Module.Finite F (H X p)) (k n : ℕ) :
    finrank F (H (WreathSquare X k) n) =
      (∑ j ∈ Finset.range (k + 1),
        if j ≤ n ∧ Even (n - j) then finrank F (H X ((n - j) / 2)) else 0) +
      pairDim X n + if k ≤ n then pairDim X (n - k) else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨s⟩ := sphere_nonempty 0
    rw [(pullEquiv (homeomorphZero X s) n).finrank_eq, ← two_mul_pairDim_add hX n]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.zero_le, true_and, ite_true,
      Nat.sub_zero]
    omega
  exact @finrank_cohomology_of_basis X _ k _ (IsWellOrder.linearOrder WellOrderingRel) hk hX
    Sigma.fst _ (homogeneousBasis fun p ↦ finBasis F (H X p)) (homogeneousBasis_apply _) n

end TopComb.WreathSquare
