module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Order.Antichain
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.UpperLower.Basic

/-!
# Raising operators and the strong Sperner property

Let `P` be a finite poset. A matrix `X` indexed by `P` acts on the functions `P → K`, and `X y x` is
the coefficient of `y` in the image of the basis vector of `x`. The matrix is *strictly raising* if
this coefficient is zero unless `x < y`.

* `TopComb.PeckPosets.card_le_finrank_ker_pow`: if a set `F` of elements of `P` contains no chain of
  `k + 1` elements, then `|F| ≤ dim ker X ^ k` for every strictly raising matrix `X`.

Let `r : P → ℕ` be a function with values at most `N`, the rank. A strictly raising matrix that
raises the rank by one has the *Lefschetz property* if `X ^ (N - 2 i)` is a bijection of the span of
the elements of rank `i` with the span of the elements of rank `N - i`, for `2 i ≤ N`.

* `TopComb.PeckPosets.HasLefschetzProperty.isPeck`: if there is such a matrix, then `P` is
  rank-symmetric, rank-unimodal and strongly Sperner.
* `TopComb.PeckPosets.HasLefschetzProperty.card_le_sum_middle`: a set without chains of `k + 1`
  elements has at most as many elements as the `k` middle ranks together.

The criterion is due to R. P. Stanley, *Weyl groups, the hard Lefschetz theorem, and the Sperner
property* (1980). The proof here does not construct chains: it compares the kernel of `X ^ k` with
the subspaces spanned by upper sets.
-/

@[expose] public section

open Finset Module

namespace TopComb.PeckPosets

variable {K P : Type*} [Field K]

/-! ### Functions supported on a set -/

variable (K) in
/-- The functions on `P` that vanish outside of `s`. -/
def supportedOn (s : Set P) : Submodule K (P → K) where
  carrier := {φ | ∀ x, x ∉ s → φ x = 0}
  add_mem' ha hb x hx := by simp [ha x hx, hb x hx]
  zero_mem' _ _ := rfl
  smul_mem' c a ha x hx := by simp [ha x hx]

theorem mem_supportedOn {s : Set P} {φ : P → K} :
    φ ∈ supportedOn K s ↔ ∀ x, x ∉ s → φ x = 0 := Iff.rfl

theorem supportedOn_mono {s t : Set P} (h : s ⊆ t) : supportedOn K s ≤ supportedOn K t :=
  fun _ hφ x hx => hφ x fun hs => hx (h hs)

variable (K) in
/-- The functions supported on `s` are the functions on `s`. -/
noncomputable def supportedOnEquiv (s : Set P) : supportedOn K s ≃ₗ[K] (s → K) where
  toFun φ x := φ.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := ⟨fun x => by classical exact if h : x ∈ s then ψ ⟨x, h⟩ else 0,
    fun x hx => by simp [hx]⟩
  left_inv φ := by
    ext x
    by_cases h : x ∈ s
    · simp [h]
    · simp [h, φ.2 x h]
  right_inv ψ := by
    ext x
    simp

theorem finrank_supportedOn (s : Finset P) : finrank K (supportedOn K (s : Set P)) = s.card := by
  rw [(supportedOnEquiv K (s : Set P)).finrank_eq, finrank_fintype_fun_eq_card]
  simp

theorem disjoint_supportedOn {s t : Set P} (h : Disjoint s t) :
    Disjoint (supportedOn K s) (supportedOn K t) := by
  rw [Submodule.disjoint_def]
  intro φ hs ht
  ext x
  by_cases hx : x ∈ s
  · exact ht x (Set.disjoint_left.1 h hx)
  · exact hs x hx

/-! ### Strictly raising matrices -/

variable [Fintype P] [DecidableEq P]

/-- One step of the dimension count: if `T` maps `M` into `M'`, then the part of the kernel of
`T ^ (k + 1)` in `M` exceeds the part of the kernel of `T ^ k` in `M'` by at least
`dim M - dim M'`. -/
theorem finrank_add_finrank_ker_pow_le {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) {M M' : Submodule K V} (h : ∀ v ∈ M, T v ∈ M') (k : ℕ) :
    finrank K M + finrank K (LinearMap.ker (T ^ k) ⊓ M' : Submodule K V) ≤
      finrank K M' + finrank K (LinearMap.ker (T ^ (k + 1)) ⊓ M : Submodule K V) := by
  let g : M →ₗ[K] M' := T.restrict h
  let W : Submodule K M' := (LinearMap.ker (T ^ k)).comap M'.subtype
  have h1 : finrank K W = finrank K (LinearMap.ker (T ^ k) ⊓ M' : Submodule K V) := by
    rw [← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype, inf_comm]
  have h2 : finrank K (W.comap g) =
      finrank K (LinearMap.ker (T ^ (k + 1)) ⊓ M : Submodule K V) := by
    rw [← Submodule.finrank_map_subtype_eq]
    have h3 : W.comap g = (LinearMap.ker (T ^ (k + 1))).comap M.subtype := by
      ext v
      simp [W, g, pow_succ]
    rw [h3, Submodule.map_comap_subtype, inf_comm]
  have h4 := LinearMap.finrank_range_add_finrank_ker (W.mkQ.comp g)
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at h4
  have h5 := Submodule.finrank_le (LinearMap.range (W.mkQ.comp g))
  have h6 := Submodule.finrank_quotient_add_finrank W
  omega

section Order

variable [PartialOrder P]

/-- A matrix is strictly raising if the image of the basis vector of `x` is a combination of the
basis vectors of elements larger than `x`. -/
def IsStrictlyRaising (X : Matrix P P K) : Prop :=
  ∀ x y, X y x ≠ 0 → x < y

theorem IsStrictlyRaising.apply_mem {X : Matrix P P K} (hX : IsStrictlyRaising X) {s t : Set P}
    (h : ∀ x ∈ s, ∀ y, x < y → y ∈ t) {φ : P → K} (hφ : φ ∈ supportedOn K s) :
    Matrix.toLin' X φ ∈ supportedOn K t := by
  intro y hy
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ s
  · by_cases hne : X y x = 0
    · rw [hne, zero_mul]
    · exact absurd (h x hx y (hX x y hne)) hy
  · rw [hφ x hx, mul_zero]

/-- The form of `card_le_finrank_ker_pow` that is proved by induction: the kernel is taken in the
span of an upper set that contains `F`. -/
theorem card_le_finrank_ker_pow_inf {X : Matrix P P K} (hX : IsStrictlyRaising X) (k : ℕ) :
    ∀ F U : Finset P, F ⊆ U → IsUpperSet (U : Set P) →
      (∀ C ⊆ F, IsChain (· ≤ ·) (C : Set P) → C.card ≤ k) →
      F.card ≤ finrank K
        (LinearMap.ker (Matrix.toLin' X ^ k) ⊓ supportedOn K (U : Set P) : Submodule K (P → K)) := by
  classical
  induction k with
  | zero =>
    intro F U _ _ hF
    have : F = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
      simpa using hF {x} (by simpa using hx) (by simp)
    simp [this]
  | succ k ih =>
    intro F U hFU hU hF
    let A := F.filter fun x => ∀ a ∈ F, ¬ a < x
    let W := U.filter fun x => ∃ a ∈ F, a ≤ x
    let W' := U.filter fun x => ∃ a ∈ F, a < x
    have hW : W = W' ∪ A := by
      ext x
      simp only [W, W', A, mem_filter, mem_union]
      constructor
      · rintro ⟨hx, a, ha, hax⟩
        by_cases h : ∃ b ∈ F, b < x
        · exact Or.inl ⟨hx, h⟩
        · push Not at h
          rcases hax.lt_or_eq with h' | rfl
          · exact absurd h' (h a ha)
          · exact Or.inr ⟨ha, h⟩
      · rintro (⟨hx, a, ha, hax⟩ | ⟨hx, -⟩)
        · exact ⟨hx, a, ha, hax.le⟩
        · exact ⟨hFU hx, x, hx, le_rfl⟩
    have hdis : Disjoint W' A := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨-, a, ha, hax⟩ := mem_filter.1 hx
      exact (mem_filter.1 hx').2 a ha hax
    have hcard : W.card = W'.card + A.card := by rw [hW, card_union_of_disjoint hdis]
    have hup : IsUpperSet (W' : Set P) := by
      intro x y hxy hx
      obtain ⟨hx, a, ha, hax⟩ := mem_filter.1 (Finset.mem_coe.1 hx)
      exact Finset.mem_coe.2 (mem_filter.2 ⟨hU hxy hx, a, ha, hax.trans_le hxy⟩)
    have hsub : F \ A ⊆ W' := by
      intro x hx
      obtain ⟨hx, hx'⟩ := mem_sdiff.1 hx
      simp only [A, mem_filter, not_and, not_forall, not_not] at hx'
      obtain ⟨a, ha, hax⟩ := hx' hx
      exact mem_filter.2 ⟨hFU hx, a, ha, hax⟩
    have hch : ∀ C ⊆ F \ A, IsChain (· ≤ ·) (C : Set P) → C.card ≤ k := by
      intro C hC hchain
      rcases C.eq_empty_or_nonempty with rfl | hne
      · simp
      obtain ⟨c, hc, hmin⟩ := C.exists_minimal hne
      have hle : ∀ x ∈ C, c ≤ x := fun x hx =>
        (hchain.total (Finset.mem_coe.2 hc) (Finset.mem_coe.2 hx)).elim id fun h => hmin hx h
      obtain ⟨hcF, hcA⟩ := mem_sdiff.1 (hC hc)
      simp only [A, mem_filter, not_and, not_forall, not_not] at hcA
      obtain ⟨a, ha, hac⟩ := hcA hcF
      have haC : a ∉ C := fun h => (hle a h).not_gt hac
      have h1 := hF (insert a C)
        (insert_subset ha (hC.trans sdiff_subset)) (by
          rw [coe_insert]
          exact hchain.insert fun x hx _ => Or.inl (hac.le.trans (hle x hx)))
      rw [card_insert_of_notMem haC] at h1
      omega
    have h1 := ih (F \ A) W' hsub hup hch
    have h2 := finrank_add_finrank_ker_pow_le (Matrix.toLin' X)
      (M := supportedOn K (W : Set P)) (M' := supportedOn K (W' : Set P))
      (fun φ hφ => hX.apply_mem (fun x hx y hxy => by
        obtain ⟨hx, a, ha, hax⟩ := mem_filter.1 (Finset.mem_coe.1 hx)
        exact Finset.mem_coe.2 (mem_filter.2 ⟨hU hxy.le hx, a, ha, hax.trans_lt hxy⟩)) hφ) k
    rw [finrank_supportedOn, finrank_supportedOn] at h2
    have h3 : finrank K (LinearMap.ker (Matrix.toLin' X ^ (k + 1)) ⊓ supportedOn K (W : Set P) :
        Submodule K (P → K)) ≤ finrank K (LinearMap.ker (Matrix.toLin' X ^ (k + 1)) ⊓
          supportedOn K (U : Set P) : Submodule K (P → K)) :=
      Submodule.finrank_mono (inf_le_inf_left _ (supportedOn_mono
        (Finset.coe_subset.2 (filter_subset _ _))))
    have h4 := card_sdiff_add_card_eq_card (show A ⊆ F from filter_subset _ _)
    omega

/-- **Kernels of raising matrices bound families without long chains.** If `F` contains no chain of
`k + 1` elements, then `|F| ≤ dim ker X ^ k` for every strictly raising matrix `X`. -/
theorem card_le_finrank_ker_pow {X : Matrix P P K} (hX : IsStrictlyRaising X) {k : ℕ}
    {F : Finset P} (hF : ∀ C ⊆ F, IsChain (· ≤ ·) (C : Set P) → C.card ≤ k) :
    F.card ≤ finrank K (LinearMap.ker (Matrix.toLin' X ^ k)) :=
  (card_le_finrank_ker_pow_inf hX k F univ (subset_univ _) (by simp [isUpperSet_univ]) hF).trans
    (Submodule.finrank_mono inf_le_left)

omit [Fintype P] [DecidableEq P] in
/-- A union of `k` antichains contains no chain of `k + 1` elements. -/
theorem card_le_of_isChain_of_iUnion {k : ℕ} {A : Fin k → Set P}
    (hA : ∀ i, IsAntichain (· ≤ ·) (A i)) {C : Finset P} (hC : (C : Set P) ⊆ ⋃ i, A i)
    (hchain : IsChain (· ≤ ·) (C : Set P)) : C.card ≤ k := by
  classical
  have h : ∀ x ∈ C, ∃ i, x ∈ A i := fun x hx => Set.mem_iUnion.1 (hC hx)
  by_contra hlt
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < C.card)
    exact (h x hx).choose.elim0
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  choose! f hf using h
  obtain ⟨x, hx, y, hy, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := C) (t := (univ : Finset (Fin k))) (by simpa using hlt) (f := f) (by simp)
  rcases hchain hx hy hne with h | h
  · exact hA (f x) (hf x hx) (hxy ▸ hf y hy) hne h
  · exact hA (f x) (hxy ▸ hf y hy) (hf x hx) hne.symm h

end Order

/-! ### Ranks -/

/-- The number of elements of rank `i`. -/
def rankNumber (r : P → ℕ) (i : ℕ) : ℕ := (univ.filter fun x => r x = i).card

omit [DecidableEq P] in
theorem rankNumber_eq_zero {r : P → ℕ} {N i : ℕ} (hr : ∀ x, r x ≤ N) (hi : N < i) :
    rankNumber r i = 0 := by
  rw [rankNumber, card_eq_zero, filter_eq_empty_iff]
  intro x _ hx
  have := hr x
  omega

/-- The numbers of elements of rank `i` and of rank `N - i` agree. -/
def IsRankSymmetric (r : P → ℕ) (N : ℕ) : Prop :=
  ∀ i ≤ N, rankNumber r i = rankNumber r (N - i)

/-- The numbers of elements of rank `i` first increase and then decrease (weakly). -/
def IsRankUnimodal (r : P → ℕ) : Prop :=
  ∃ m, MonotoneOn (rankNumber r) (Set.Iic m) ∧ AntitoneOn (rankNumber r) (Set.Ici m)

/-- The **strong Sperner property**: for every `k`, a union of `k` antichains has at most as many
elements as some `k` ranks together, hence at most as many as the `k` largest ranks. -/
def IsStronglySperner [PartialOrder P] (r : P → ℕ) : Prop :=
  ∀ (k : ℕ) (F : Finset P), (∃ A : Fin k → Set P, (∀ i, IsAntichain (· ≤ ·) (A i)) ∧
    (F : Set P) = ⋃ i, A i) → ∃ I : Finset ℕ, I.card = k ∧ F.card ≤ ∑ i ∈ I, rankNumber r i

/-- A poset with a rank function is a **Peck poset** if it is rank-symmetric, rank-unimodal and
strongly Sperner. -/
structure IsPeck [PartialOrder P] (r : P → ℕ) (N : ℕ) : Prop where
  /-- The poset is rank-symmetric. -/
  isRankSymmetric : IsRankSymmetric r N
  /-- The poset is rank-unimodal. -/
  isRankUnimodal : IsRankUnimodal r
  /-- The poset is strongly Sperner. -/
  isStronglySperner : IsStronglySperner r

/-- The span of the elements of rank `i`. -/
abbrev rankSpace (K : Type*) [Field K] (r : P → ℕ) (i : ℕ) : Submodule K (P → K) :=
  supportedOn K {x | r x = i}

omit [DecidableEq P] in
theorem finrank_rankSpace (r : P → ℕ) (i : ℕ) :
    finrank K (rankSpace K r i) = rankNumber r i := by
  have h : {x | r x = i} = ((univ.filter fun x => r x = i : Finset P) : Set P) := by
    ext x
    simp
  rw [rankNumber, rankSpace, h, finrank_supportedOn]

/-- The matrix `X` maps the basis vector of `x` to a combination of elements that are larger than
`x` and have the rank `r x + 1`. -/
def IsRankRaising [PartialOrder P] (r : P → ℕ) (X : Matrix P P K) : Prop :=
  ∀ x y, X y x ≠ 0 → x < y ∧ r y = r x + 1

/-- The part of a function on the elements of rank `i`. -/
def rankPart (r : P → ℕ) (i : ℕ) (φ : P → K) : P → K := fun x => if r x = i then φ x else 0

omit [Fintype P] [DecidableEq P] in
theorem rankPart_mem (r : P → ℕ) (i : ℕ) (φ : P → K) : rankPart r i φ ∈ rankSpace K r i :=
  fun _ hx => ite_eq_right hx

theorem toLin'_rankPart {r : P → ℕ} {X : Matrix P P K} (hX : ∀ x y, X y x ≠ 0 → r y = r x + 1)
    (i : ℕ) (φ : P → K) :
    Matrix.toLin' X (rankPart r i φ) = rankPart r (i + 1) (Matrix.toLin' X φ) := by
  ext y
  simp only [rankPart, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  split_ifs with h
  · refine sum_congr rfl fun x _ => ?_
    by_cases hne : X y x = 0
    · simp [hne]
    · rw [ite_eq_left (by have := hX x y hne; omega)]
  · refine sum_eq_zero fun x _ => ?_
    by_cases hne : X y x = 0
    · simp [hne]
    · rw [ite_eq_right (by have := hX x y hne; omega), mul_zero]

theorem toLin'_pow_rankPart {r : P → ℕ} {X : Matrix P P K}
    (hX : ∀ x y, X y x ≠ 0 → r y = r x + 1) (k i : ℕ) (φ : P → K) :
    (Matrix.toLin' X ^ k) (rankPart r i φ) = rankPart r (i + k) ((Matrix.toLin' X ^ k) φ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, toLin'_rankPart hX,
      add_assoc]

omit [Fintype P] [DecidableEq P] in
theorem rankPart_eq_self {r : P → ℕ} {i : ℕ} {φ : P → K} (h : φ ∈ rankSpace K r i) :
    rankPart r i φ = φ := by
  ext x
  by_cases hx : r x = i
  · exact ite_eq_left hx
  · rw [h x hx]
    exact ite_eq_right hx

theorem toLin'_pow_mem {r : P → ℕ} {X : Matrix P P K} (hX : ∀ x y, X y x ≠ 0 → r y = r x + 1)
    (k : ℕ) {i : ℕ} {φ : P → K} (h : φ ∈ rankSpace K r i) :
    (Matrix.toLin' X ^ k) φ ∈ rankSpace K r (i + k) := by
  rw [← rankPart_eq_self h, toLin'_pow_rankPart hX]
  exact rankPart_mem _ _ _

/-- The **Lefschetz property** of a matrix that raises the rank by one: for `2 i ≤ N` its power
`X ^ (N - 2 i)` is a bijection of the span of the elements of rank `i` with the span of the elements
of rank `N - i`. -/
structure HasLefschetzProperty [PartialOrder P] (r : P → ℕ) (N : ℕ) (X : Matrix P P K) : Prop where
  /-- The ranks are at most `N`. -/
  rank_le : ∀ x, r x ≤ N
  /-- The matrix raises the rank by one. -/
  isRankRaising : IsRankRaising r X
  /-- The powers of the matrix are bijections of opposite ranks. -/
  bijOn : ∀ i, 2 * i ≤ N → Set.BijOn (Matrix.toLin' X ^ (N - 2 * i)) (rankSpace K r i)
    (rankSpace K r (N - i))

namespace HasLefschetzProperty

variable [PartialOrder P] {r : P → ℕ} {N : ℕ} {X : Matrix P P K}

theorem rank_eq (h : HasLefschetzProperty r N X) (x y : P) (hxy : X y x ≠ 0) : r y = r x + 1 :=
  (h.isRankRaising x y hxy).2

theorem eq_zero_of_pow_eq_zero (h : HasLefschetzProperty r N X) {i k : ℕ} (hk : 2 * i + k ≤ N)
    {φ : P → K} (hφ : φ ∈ rankSpace K r i) (h0 : (Matrix.toLin' X ^ k) φ = 0) : φ = 0 := by
  refine (h.bijOn i (by omega)).injOn hφ (Submodule.zero_mem _) ?_
  rw [show N - 2 * i = (N - 2 * i - k) + k by omega, pow_add, mul_apply_eq_comp, h0, map_zero,
    map_zero]

/-- The kernel of `X ^ k` has at most the dimension of the `k` middle ranks together. -/
theorem finrank_ker_pow_le (h : HasLefschetzProperty r N X) (k : ℕ) :
    finrank K (LinearMap.ker (Matrix.toLin' X ^ k)) ≤
      ∑ i ∈ Ico ((N + 2 - k) / 2) ((N + 2 - k) / 2 + k), rankNumber r i := by
  classical
  set s := (N + 2 - k) / 2 with hs
  set T := Matrix.toLin' X
  let low : Finset P := univ.filter fun x => r x < s
  let high : Finset P := univ.filter fun x => s + k ≤ r x
  have hlow : Function.Injective ((T ^ k).domRestrict (supportedOn K (low : Set P))) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨φ, hφ⟩ h0
    replace h0 : (T ^ k) φ = 0 := h0
    ext x
    change φ x = 0
    by_cases hx : x ∈ (low : Set P)
    · have hx' : r x < s := by simpa [low] using hx
      have h1 : rankPart r (r x) φ = 0 := by
        refine h.eq_zero_of_pow_eq_zero (k := k) (by omega) (rankPart_mem _ _ _) ?_
        rw [toLin'_pow_rankPart h.rank_eq]
        change rankPart r _ ((T ^ k) φ) = 0
        rw [h0]
        ext y
        simp [rankPart]
      have h2 := congrFun h1 x
      simpa [rankPart] using h2
    · exact hφ x hx
  have h1 : finrank K ((supportedOn K (low : Set P)).map (T ^ k)) = low.card := by
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hlow, finrank_supportedOn]
  have hhigh : supportedOn K (high : Set P) ≤ LinearMap.range (T ^ k) := by
    intro φ hφ
    have hsum : φ = ∑ j ∈ range (N + 1), rankPart r j φ := by
      ext x
      rw [Finset.sum_apply]
      simp only [rankPart]
      rw [Finset.sum_ite_eq, ite_eq_left (mem_range.2 (Nat.lt_succ_of_le (h.rank_le x)))]
    rw [hsum]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hj)
    by_cases hjs : s + k ≤ j
    · obtain ⟨ψ, -, hψ⟩ := (h.bijOn (N - j) (by omega)).surjOn
        (show rankPart r j φ ∈ (rankSpace K r (N - (N - j)) : Set (P → K)) by
          rw [show N - (N - j) = j by omega]; exact rankPart_mem _ _ _)
      rw [← hψ, show N - 2 * (N - j) = k + (N - 2 * (N - j) - k) by omega, pow_add,
        mul_apply_eq_comp]
      exact LinearMap.mem_range_self _ _
    · have : rankPart r j φ = 0 := by
        ext x
        by_cases hx : r x = j
        · have : φ x = 0 := hφ x fun hm => by
            have := (mem_filter.1 (Finset.mem_coe.1 hm)).2
            omega
          simp [rankPart, this]
        · simp [rankPart, hx]
      rw [this]
      exact Submodule.zero_mem _
  have hdis : Disjoint ((supportedOn K (low : Set P)).map (T ^ k))
      (supportedOn K (high : Set P)) := by
    refine Disjoint.mono_left ?_ (disjoint_supportedOn (s := {x | r x < s + k}) ?_)
    · rintro _ ⟨φ, hφ, rfl⟩ y hy
      have h2 := congrFun (toLin'_pow_rankPart h.rank_eq k (r y - k) φ) y
      have hy' : s + k ≤ r y := by simpa using hy
      rw [show r y - k + k = r y by omega] at h2
      have h3 : rankPart r (r y - k) φ = 0 := by
        ext x
        by_cases hx : r x = r y - k
        · have : φ x = 0 := hφ x fun hm => by
            have := (mem_filter.1 (Finset.mem_coe.1 hm)).2
            omega
          simp [rankPart, this]
        · simp [rankPart, hx]
      rw [h3, map_zero] at h2
      simpa [rankPart] using h2.symm
    · rw [Set.disjoint_left]
      intro x hx hx'
      have h2 : r x < s + k := hx
      have h3 : s + k ≤ r x := by simpa [high] using hx'
      omega
  have h2 : low.card + high.card ≤ finrank K (LinearMap.range (T ^ k)) := by
    rw [← h1, ← finrank_supportedOn (K := K) high, ← Submodule.finrank_sup_add_finrank_inf_eq,
      hdis.eq_bot, finrank_bot, add_zero]
    refine Submodule.finrank_mono (sup_le ?_ hhigh)
    rintro _ ⟨φ, -, rfl⟩
    exact LinearMap.mem_range_self _ _
  have h3 := LinearMap.finrank_range_add_finrank_ker (T ^ k)
  rw [finrank_fintype_fun_eq_card] at h3
  have h4 : Fintype.card P = low.card + high.card +
      ∑ i ∈ Ico s (s + k), rankNumber r i := by
    have h5 : ∑ i ∈ Ico s (s + k), rankNumber r i =
        (univ.filter fun x => r x ∈ Ico s (s + k)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := r) (t := Ico s (s + k))
        (fun x hx => by simpa using hx)]
      refine sum_congr rfl fun i hi => ?_
      rw [rankNumber]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro rfl
        exact ⟨hi, rfl⟩
      · exact fun h => h.2
    rw [h5, ← card_univ, ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [low, high, mem_univ, mem_union, mem_filter, true_and, mem_Ico, true_iff]
      omega
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [low, high, mem_union, mem_filter, mem_univ, true_and, mem_Ico] at hx hx'
      omega
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [low, high, mem_filter, mem_univ, true_and] at hx hx'
      omega
  omega

/-- **The strong Sperner property, with the middle ranks.** If some matrix has the Lefschetz
property, then a set without chains of `k + 1` elements has at most as many elements as the `k`
middle ranks together. -/
theorem card_le_sum_middle (h : HasLefschetzProperty r N X) {k : ℕ} {F : Finset P}
    (hF : ∀ C ⊆ F, IsChain (· ≤ ·) (C : Set P) → C.card ≤ k) :
    F.card ≤ ∑ i ∈ Ico ((N + 2 - k) / 2) ((N + 2 - k) / 2 + k), rankNumber r i :=
  (card_le_finrank_ker_pow (fun x y hxy => (h.isRankRaising x y hxy).1) hF).trans
    (h.finrank_ker_pow_le k)

theorem isRankSymmetric (h : HasLefschetzProperty r N X) : IsRankSymmetric r N := by
  have h1 : ∀ i, 2 * i ≤ N → rankNumber r i = rankNumber r (N - i) := by
    intro i hi
    rw [← finrank_rankSpace (K := K), ← finrank_rankSpace (K := K)]
    have hb := h.bijOn i hi
    exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      ((Matrix.toLin' X ^ (N - 2 * i)).restrict (p := rankSpace K r i) (q := rankSpace K r (N - i))
        fun φ hφ => hb.mapsTo hφ)
      ⟨fun a b hab => Subtype.ext (hb.injOn a.2 b.2 (congrArg Subtype.val hab)), fun b => by
        obtain ⟨a, ha, hab⟩ := hb.surjOn b.2
        exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩)
  intro i hi
  rcases le_total (2 * i) N with h2 | h2
  · exact h1 i h2
  · rw [h1 (N - i) (by omega)]
    congr 1
    omega

theorem rankNumber_le_succ (h : HasLefschetzProperty r N X) {i : ℕ} (hi : 2 * i + 1 ≤ N) :
    rankNumber r i ≤ rankNumber r (i + 1) := by
  rw [← finrank_rankSpace (K := K), ← finrank_rankSpace (K := K)]
  refine LinearMap.finrank_le_finrank_of_injective (f := (Matrix.toLin' X ^ 1).restrict
    (p := rankSpace K r i) (q := rankSpace K r (i + 1))
    fun φ hφ => toLin'_pow_mem h.rank_eq 1 hφ) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  exact Subtype.ext (h.eq_zero_of_pow_eq_zero (k := 1) hi φ.2 (congrArg Subtype.val hφ))

theorem rankNumber_succ_le (h : HasLefschetzProperty r N X) {i : ℕ} (hi : N ≤ 2 * i + 1) :
    rankNumber r (i + 1) ≤ rankNumber r i := by
  rcases Nat.lt_or_ge N (i + 1) with h1 | h1
  · rw [rankNumber_eq_zero h.rank_le h1]
    exact Nat.zero_le _
  · rw [h.isRankSymmetric (i + 1) h1, h.isRankSymmetric i (by omega),
      show N - i = N - (i + 1) + 1 by omega]
    exact h.rankNumber_le_succ (by omega)

/-- The rank numbers increase up to the upper middle rank. -/
theorem monotoneOn_rankNumber (h : HasLefschetzProperty r N X) :
    MonotoneOn (rankNumber r) (Set.Iic ((N + 1) / 2)) := by
  intro i _ j hj hij
  have hj' : j ≤ (N + 1) / 2 := hj
  clear hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h.rankNumber_le_succ (by omega))

/-- The rank numbers decrease from the lower middle rank on. -/
theorem antitoneOn_rankNumber (h : HasLefschetzProperty r N X) :
    AntitoneOn (rankNumber r) (Set.Ici (N / 2)) := by
  intro i hi j _ hij
  have hi' : N / 2 ≤ i := hi
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (h.rankNumber_succ_le (by omega)).trans (ih (by simp; omega))

/-- **Stanley's criterion.** A finite poset with a matrix that has the Lefschetz property is
rank-symmetric, rank-unimodal and strongly Sperner. -/
theorem isPeck (h : HasLefschetzProperty r N X) : IsPeck r N where
  isRankSymmetric := h.isRankSymmetric
  isRankUnimodal := ⟨N / 2, h.monotoneOn_rankNumber.mono
    (Set.Iic_subset_Iic.2 (Nat.div_le_div_right N.le_succ)), h.antitoneOn_rankNumber⟩
  isStronglySperner := by
    rintro k F ⟨A, hA, hF⟩
    refine ⟨Ico ((N + 2 - k) / 2) ((N + 2 - k) / 2 + k), by simp, h.card_le_sum_middle ?_⟩
    intro C hC hchain
    exact card_le_of_isChain_of_iUnion hA (hF ▸ Finset.coe_subset.2 hC) hchain

/-- An antichain has at most as many elements as the middle rank. -/
theorem card_le_of_isAntichain (h : HasLefschetzProperty r N X) {F : Finset P}
    (hF : IsAntichain (· ≤ ·) (F : Set P)) : F.card ≤ rankNumber r (N / 2) := by
  have h1 := h.card_le_sum_middle (k := 1) (F := F) fun C hC hchain =>
    card_le_of_isChain_of_iUnion (A := fun _ : Fin 1 => (F : Set P)) (fun _ => hF)
      (by rw [Set.iUnion_const]; exact Finset.coe_subset.2 hC) hchain
  rw [Nat.Ico_succ_singleton, sum_singleton, h.isRankSymmetric _ (by omega)] at h1
  rwa [show N - (N + 2 - 1) / 2 = N / 2 by omega] at h1

end HasLefschetzProperty

end TopComb.PeckPosets
