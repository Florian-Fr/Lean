module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Leading indices and the pairing of a linear map between ordered bases

Let the basis vectors of two finite-dimensional vector spaces be ordered. For a subspace `W` of the
second space, `TopComb.IsLeading` describes the indices that are the last index of some vector of
`W`. The number of leading indices in an initial segment is the dimension of the subspace of the
vectors of `W` that are supported there (`TopComb.finrank_inf_supported`).

For a linear map `D` from the first to the second space, `TopComb.IsPaired D i j` says that `i`
becomes a leading index of the image of an initial segment when the basis vector `j` is added.
This is a partial matching (`TopComb.IsPaired.unique_left`, `TopComb.IsPaired.unique_right`), and
`TopComb.isPaired_iff_of_reduced` shows that it is found by the reduction of columns: if every
column is changed by linear combinations of earlier columns until the last indices of the nonzero
columns are distinct, then these last indices are the partners.
-/

@[expose] public section

open Set Submodule Finsupp Module

namespace TopComb

variable {F ι κ P : Type*} [Field F] [LinearOrder P] {p : ι → P} {q : κ → P}

/-- The index `i` is the last index at which `c` is not zero. -/
def IsTop (p : ι → P) (c : ι →₀ F) (i : ι) : Prop := c i ≠ 0 ∧ ∀ i', p i < p i' → c i' = 0

/-- The index `i` is the last index of some vector of the subspace. -/
def IsLeading (p : ι → P) (W : Submodule F (ι →₀ F)) (i : ι) : Prop := ∃ c ∈ W, IsTop p c i

/-- An initial segment for the order given by `p`. -/
def IsInitial (p : ι → P) (A : Set ι) : Prop := ∀ i ∈ A, ∀ i', p i' ≤ p i → i' ∈ A

theorem IsLeading.mono {W W' : Submodule F (ι →₀ F)} (h : W ≤ W') {i : ι}
    (hi : IsLeading p W i) : IsLeading p W' i := by
  obtain ⟨c, hc, ht⟩ := hi
  exact ⟨c, h hc, ht⟩

theorem not_isLeading_bot (i : ι) : ¬ IsLeading p (⊥ : Submodule F (ι →₀ F)) i := by
  rintro ⟨c, hc, h, -⟩
  exact h (by simp [(mem_bot F).1 hc])

theorem IsTop.unique (hp : Function.Injective p) {c : ι →₀ F} {i i' : ι} (h : IsTop p c i)
    (h' : IsTop p c i') : i = i' := by
  refine hp (le_antisymm (not_lt.1 fun hlt ↦ ?_) (not_lt.1 fun hlt ↦ ?_))
  · exact h.1 (h'.2 _ hlt)
  · exact h'.1 (h.2 _ hlt)

theorem exists_isTop {c : ι →₀ F} (hc : c ≠ 0) : ∃ i, IsTop p c i := by
  obtain ⟨i, hi, hmax⟩ := c.support.exists_max_image p (support_nonempty_iff.2 hc)
  refine ⟨i, mem_support_iff.1 hi, fun i' h ↦ ?_⟩
  by_contra h0
  exact (hmax i' (mem_support_iff.2 h0)).not_gt h

/-- The dimension of the space of vectors of `W` that are supported in an initial segment is the
number of the leading indices of `W` in this segment. -/
theorem finrank_inf_supported [Finite ι] (hp : Function.Injective p) (W : Submodule F (ι →₀ F))
    {A : Set ι} (hA : IsInitial p A) :
    finrank F ↥(W ⊓ supported F F A) = {i ∈ A | IsLeading p W i}.ncard := by
  classical
  obtain ⟨s, rfl⟩ := A.toFinite.exists_finset_coe
  induction s using Finset.induction_on_max_value p with
  | empty => simp
  | insert a s has hmax ih =>
    have hs : IsInitial p (s : Set ι) := by
      intro i hi i' hii'
      have h1 := hA i (by simp [Finset.mem_coe.1 hi]) i' hii'
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 h1) with rfl | h1
      · obtain rfl := hp (le_antisymm (hmax i hi) hii')
        exact hi
      · exact h1
    -- The coefficient at the last index.
    let φ : ↥(W ⊓ supported F F (insert a s : Finset ι)) →ₗ[F] F :=
      (lapply a).comp (Submodule.subtype _)
    have hker : (LinearMap.ker φ).map (Submodule.subtype _) = W ⊓ supported F F (s : Set ι) := by
      ext c
      simp only [Submodule.mem_map, LinearMap.mem_ker, mem_inf, mem_supported]
      constructor
      · rintro ⟨⟨c, hc, hcs⟩, h0, rfl⟩
        refine ⟨hc, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 (hcs hi)) with rfl | h
        · exact absurd h0 (mem_support_iff.1 hi)
        · exact h
      · rintro ⟨hc, hcs⟩
        refine ⟨⟨c, hc, hcs.trans (by simp)⟩, ?_, rfl⟩
        by_contra h0
        exact has (Finset.mem_coe.1 (hcs (mem_support_iff.2 h0)))
    have hdim := LinearMap.finrank_range_add_finrank_ker (K := F)
      (V := ↥(W ⊓ supported F F (insert a s : Finset ι))) (V₂ := F) φ
    have hkerdim : finrank F ↥(LinearMap.ker φ) = finrank F ↥(W ⊓ supported F F (s : Set ι)) := by
      rw [← hker, Submodule.finrank_map_subtype_eq]
    rw [hkerdim, ih hs] at hdim
    by_cases hlead : IsLeading p W a
    · have hrange : finrank F ↥(LinearMap.range φ) = 1 := by
        obtain ⟨c, hc, hca, htop⟩ := hlead
        have hcs : c ∈ supported F F (insert a s : Finset ι) := by
          refine (mem_supported F c).2 fun i hi ↦ hA a (by simp) i (not_lt.1 fun h ↦ ?_)
          exact mem_support_iff.1 hi (htop i h)
        have hne : φ ⟨c, hc, hcs⟩ ≠ 0 := hca
        have htop' : LinearMap.range φ = ⊤ :=
          (eq_bot_or_eq_top (α := Ideal F) (LinearMap.range φ)).resolve_left fun h ↦
            hne ((mem_bot F).1 (h ▸ LinearMap.mem_range_self φ _))
        rw [htop', finrank_top, finrank_self]
      have hset : {i ∈ ((insert a s : Finset ι) : Set ι) | IsLeading p W i} =
          insert a {i ∈ (s : Set ι) | IsLeading p W i} := by
        ext i
        simp only [Finset.coe_insert, mem_insert_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨rfl | h, h'⟩
          exacts [.inl rfl, .inr ⟨h, h'⟩]
        · rintro (rfl | ⟨h, h'⟩)
          exacts [⟨.inl rfl, hlead⟩, ⟨.inr h, h'⟩]
      have hnot : a ∉ {i ∈ (s : Set ι) | IsLeading p W i} := fun h ↦ has (Finset.mem_coe.1 h.1)
      rw [hset, ncard_insert_of_notMem hnot (toFinite _), ← hdim, hrange, add_comm]
    · have hrange : LinearMap.range φ = ⊥ := by
        refine LinearMap.range_eq_bot.2 (LinearMap.ext fun ⟨c, hc, hcs⟩ ↦ ?_)
        by_contra h0
        refine hlead ⟨c, hc, h0, fun i hi ↦ ?_⟩
        by_contra hci
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 ((mem_supported F c).1 hcs
          (mem_support_iff.2 hci))) with rfl | h
        · exact lt_irrefl _ hi
        · exact (hmax i h).not_gt hi
      have hset : {i ∈ ((insert a s : Finset ι) : Set ι) | IsLeading p W i} =
          {i ∈ (s : Set ι) | IsLeading p W i} := by
        ext i
        simp only [Finset.coe_insert, mem_insert_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨rfl | h, h'⟩
          exacts [absurd h' hlead, ⟨h, h'⟩]
        · rintro ⟨h, h'⟩
          exact ⟨.inr h, h'⟩
      rw [hset, ← hdim, hrange, finrank_bot, zero_add]

/-- The dimension of a subspace is the number of its leading indices. -/
theorem finrank_eq_ncard_isLeading [Finite ι] (hp : Function.Injective p)
    (W : Submodule F (ι →₀ F)) : finrank F W = {i | IsLeading p W i}.ncard := by
  have h := finrank_inf_supported hp W (A := univ) fun _ _ _ _ ↦ trivial
  rwa [supported_univ, inf_top_eq, show {i ∈ univ | IsLeading p W i} = {i | IsLeading p W i} by
    simp] at h

/-! ### The pairing -/

variable (D : (κ →₀ F) →ₗ[F] (ι →₀ F))

/-- The image of the vectors that are supported in a set of indices. -/
noncomputable def segmentImage (T : Set κ) : Submodule F (ι →₀ F) := (supported F F T).map D

/-- The index `i` is paired with `j` if it becomes a leading index of the image when the basis
vector `j` is added to the vectors before it. -/
def IsPaired (p : ι → P) (q : κ → P) (i : ι) (j : κ) : Prop :=
  IsLeading p (segmentImage D {j' | q j' ≤ q j}) i ∧
    ¬ IsLeading p (segmentImage D {j' | q j' < q j}) i

variable {D}

theorem segmentImage_mono {T T' : Set κ} (h : T ⊆ T') : segmentImage D T ≤ segmentImage D T' :=
  Submodule.map_mono (supported_mono h)

theorem isInitial_setOf_le (j : κ) : IsInitial q {j' | q j' ≤ q j} :=
  fun _ ha _ hb ↦ le_trans hb ha

theorem isInitial_setOf_lt (j : κ) : IsInitial q {j' | q j' < q j} :=
  fun _ ha _ hb ↦ lt_of_le_of_lt hb ha

theorem segmentImage_lt_le (j : κ) :
    segmentImage D {j' | q j' < q j} ≤ segmentImage D {j' | q j' ≤ q j} :=
  segmentImage_mono fun _ ha ↦ le_of_lt ha

theorem segmentImage_le_lt {j j' : κ} (h : q j < q j') :
    segmentImage D {a | q a ≤ q j} ≤ segmentImage D {a | q a < q j'} :=
  segmentImage_mono fun _ ha ↦ lt_of_le_of_lt ha h

theorem IsInitial.segmentImage_le {T : Set κ} (hT : IsInitial q T) {j : κ} (hj : j ∈ T) :
    segmentImage D {a | q a ≤ q j} ≤ segmentImage D T :=
  segmentImage_mono fun a ha ↦ hT j hj a ha

theorem map_single_mem_segmentImage {T : Set κ} {j : κ} (hj : j ∈ T) :
    D (single j 1) ∈ segmentImage D T :=
  mem_map_of_mem (single_mem_supported F 1 hj)

/-- The leading indices of the image of an initial segment are the indices that are paired with an
index of this segment. -/
theorem isLeading_segmentImage_iff [Finite κ] {T : Set κ} (hT : IsInitial q T) {i : ι} :
    IsLeading p (segmentImage D T) i ↔ ∃ j ∈ T, IsPaired D p q i j := by
  constructor
  · intro h
    -- Every nonempty initial segment has a last element.
    have key (T : Set κ) (hT : IsInitial q T) (h : IsLeading p (segmentImage D T) i) :
        ∃ m ∈ T, IsLeading p (segmentImage D {j' | q j' ≤ q m}) i := by
      rcases T.eq_empty_or_nonempty with rfl | hne
      · rw [segmentImage, supported_empty, Submodule.map_bot] at h
        exact absurd h (not_isLeading_bot i)
      · obtain ⟨m, hm, hmax⟩ := T.exists_max_image q T.toFinite hne
        exact ⟨m, hm, h.mono (segmentImage_mono fun j hj ↦ hmax j hj)⟩
    obtain ⟨m, hm, hlead⟩ := key T hT h
    obtain ⟨j, hj, hmin⟩ := {j | IsLeading p (segmentImage D {j' | q j' ≤ q j}) i}.exists_min_image
      q (toFinite _) ⟨m, hlead⟩
    refine ⟨j, hT m hm j (hmin m hlead), hj, fun hlt ↦ ?_⟩
    obtain ⟨m', hm', hlead'⟩ := key _ (isInitial_setOf_lt j) hlt
    exact (hmin m' hlead').not_gt hm'
  · rintro ⟨j, hj, h, -⟩
    exact h.mono (hT.segmentImage_le hj)

/-- An index has at most one partner in the second basis. -/
theorem IsPaired.unique_right (hq : Function.Injective q) {i : ι} {j j' : κ}
    (h : IsPaired D p q i j) (h' : IsPaired D p q i j') : j = j' := by
  refine hq (le_antisymm (not_lt.1 fun hlt ↦ ?_) (not_lt.1 fun hlt ↦ ?_))
  · exact h.2 (h'.1.mono (segmentImage_le_lt hlt))
  · exact h'.2 (h.1.mono (segmentImage_le_lt hlt))

theorem segmentImage_le_sup (hq : Function.Injective q) (j : κ) :
    segmentImage D {j' | q j' ≤ q j} ≤
      segmentImage D {j' | q j' < q j} ⊔ span F {D (single j 1)} := by
  rw [segmentImage, supported_eq_span_single, Submodule.map_span, span_le]
  rintro - ⟨-, ⟨j', hj', rfl⟩, rfl⟩
  rcases (show q j' ≤ q j from hj').lt_or_eq with h | h
  · exact mem_sup_left (map_single_mem_segmentImage h)
  · rw [hq h]
    exact mem_sup_right (mem_span_singleton_self _)

/-- An index of the second basis has at most one partner. -/
theorem IsPaired.unique_left [Finite ι] (hp : Function.Injective p) (hq : Function.Injective q)
    {i i' : ι} {j : κ} (h : IsPaired D p q i j) (h' : IsPaired D p q i' j) : i = i' := by
  let A := {i | IsLeading p (segmentImage D {j' | q j' < q j}) i}
  let B := {i | IsLeading p (segmentImage D {j' | q j' ≤ q j}) i}
  have hAB : A ⊆ B := fun a ha ↦ IsLeading.mono (segmentImage_lt_le j) ha
  have hcard : B.ncard ≤ A.ncard + 1 := by
    rw [← finrank_eq_ncard_isLeading hp, ← finrank_eq_ncard_isLeading hp]
    refine (Submodule.finrank_mono (segmentImage_le_sup hq j)).trans
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_)
    gcongr
    exact (finrank_span_le_card _).trans (by simp)
  have hdiff : (B \ A).ncard ≤ 1 := by
    have := ncard_sdiff_add_ncard_of_subset hAB
    omega
  exact (ncard_le_one (toFinite _)).1 hdiff i h i' h'

/-- An index of the second basis has a partner if and only if its image is not in the image of the
vectors before it. -/
theorem exists_isPaired_iff [Finite ι] (hp : Function.Injective p) (hq : Function.Injective q)
    (j : κ) : (∃ i, IsPaired D p q i j) ↔ D (single j 1) ∉ segmentImage D {j' | q j' < q j} := by
  constructor
  · rintro ⟨i, h1, h2⟩ hmem
    refine h2 (h1.mono ((segmentImage_le_sup hq j).trans (sup_le le_rfl ?_)))
    exact (span_singleton_le_iff_mem _ _).2 hmem
  · intro h
    by_contra! hno
    have hle : segmentImage D {j' | q j' < q j} ≤ segmentImage D {j' | q j' ≤ q j} :=
      segmentImage_lt_le j
    have heq : segmentImage D {j' | q j' < q j} = segmentImage D {j' | q j' ≤ q j} := by
      refine Submodule.eq_of_le_of_finrank_le hle ?_
      rw [finrank_eq_ncard_isLeading hp, finrank_eq_ncard_isLeading hp]
      refine ncard_le_ncard (fun i hi ↦ ?_)
      by_contra hi'
      exact hno i ⟨hi, hi'⟩
    exact h (heq ▸ map_single_mem_segmentImage (show q j ≤ q j from le_rfl))

/-- An index of the second basis is a leading index of the kernel if and only if its image is in the
image of the vectors before it. -/
theorem isLeading_ker_iff (hq : Function.Injective q) (j : κ) :
    IsLeading q (LinearMap.ker D) j ↔ D (single j 1) ∈ segmentImage D {j' | q j' < q j} := by
  constructor
  · rintro ⟨c, hc, hcj, htop⟩
    have hrest : c - single j (c j) ∈ supported F F {j' | q j' < q j} := by
      refine (mem_supported F _).2 fun a ha ↦ lt_of_le_of_ne (not_lt.1 fun h ↦ ?_) fun h ↦ ?_
      · have hne : j ≠ a := fun h' ↦ lt_irrefl _ (h' ▸ h)
        exact mem_support_iff.1 ha (by simp [htop a h, hne])
      · exact mem_support_iff.1 ha (by simp [hq h])
    have h1 := mem_map_of_mem (f := D) hrest
    rw [map_sub, LinearMap.mem_ker.1 hc, zero_sub] at h1
    have h2 := smul_mem _ (-(c j)⁻¹) h1
    rwa [neg_smul_neg, ← map_smul, smul_single, smul_eq_mul, inv_mul_cancel₀ hcj] at h2
  · rintro ⟨c, hc, hcD⟩
    have hsup := (mem_supported F c).1 hc
    have hnot (a : κ) (ha : q j ≤ q a) : c a = 0 := by
      by_contra h0
      exact (show q a < q j from hsup (mem_support_iff.2 h0)).not_ge ha
    refine ⟨single j 1 - c, by simp [hcD], ?_, fun a ha ↦ ?_⟩
    · simp [hnot j le_rfl]
    · have hne : j ≠ a := fun h' ↦ lt_irrefl _ (h' ▸ ha)
      simp [hnot a ha.le, hne]

/-- If `i` and `j` are paired, then `i` is the last index of some vector in the coset of the image
of `j` modulo the image of the vectors before it. -/
theorem IsPaired.exists_isTop (hq : Function.Injective q) {i : ι} {j : κ}
    (h : IsPaired D p q i j) :
    ∃ b ∈ segmentImage D {j' | q j' < q j}, IsTop p (D (single j 1) + b) i := by
  obtain ⟨⟨c, hc, htop⟩, hno⟩ := h
  obtain ⟨b, hb, d, hd, rfl⟩ := mem_sup.1 (segmentImage_le_sup hq j hc)
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 hd
  have ha : a ≠ 0 := by
    rintro rfl
    exact hno ⟨b, hb, by simpa using htop⟩
  refine ⟨a⁻¹ • b, smul_mem _ _ hb, ?_⟩
  have heq : D (single j 1) + a⁻¹ • b = a⁻¹ • (b + a • D (single j 1)) := by
    rw [smul_add, inv_smul_smul₀ ha, add_comm]
  rw [heq]
  exact ⟨by rw [Finsupp.smul_apply]; exact smul_ne_zero (inv_ne_zero ha) htop.1, fun i' hi' ↦ by
    rw [Finsupp.smul_apply, htop.2 i' hi', smul_zero]⟩

/-- The partner of `j` comes first among the last indices of the vectors in the coset of the image
of `j` modulo the image of the vectors before it. -/
theorem IsPaired.le_of_isTop (hq : Function.Injective q) {i : ι} {j : κ}
    (h : IsPaired D p q i j) {b : ι →₀ F} (hb : b ∈ segmentImage D {j' | q j' < q j}) {i' : ι}
    (hi' : IsTop p (D (single j 1) + b) i') : p i ≤ p i' := by
  by_contra! hlt
  obtain ⟨b', hb', htop⟩ := h.exists_isTop hq
  refine h.2 ⟨b' - b, sub_mem hb' hb, ?_, fun a ha ↦ ?_⟩
  · have h1 := hi'.2 i hlt
    have h2 := htop.1
    simp only [Finsupp.add_apply] at h1 h2
    rw [Finsupp.sub_apply]
    intro h0
    rw [sub_eq_zero.1 h0] at h2
    exact h2 h1
  · have h1 := hi'.2 a (hlt.trans ha)
    have h2 := htop.2 a ha
    simp only [Finsupp.add_apply] at h1 h2
    rw [Finsupp.sub_apply]
    rw [← add_sub_add_left_eq_sub _ _ (D (single j 1) a), h1, h2, sub_zero]

/-! ### Reduction of columns -/

/-- Columns that differ from the columns of the map by combinations of earlier columns span the same
images. -/
theorem segmentImage_le_span [Finite κ] {R : κ → ι →₀ F}
    (hR : ∀ j, R j - D (single j 1) ∈ segmentImage D {j' | q j' < q j}) {T : Set κ}
    (hT : IsInitial q T) : segmentImage D T ≤ span F (R '' T) := by
  rw [segmentImage, supported_eq_span_single, Submodule.map_span, span_le]
  rintro - ⟨-, ⟨j, hj, rfl⟩, rfl⟩
  -- Induction along the order of the columns.
  have hwf : WellFounded fun a b : κ ↦ q a < q b :=
    Finite.wellFounded_of_trans_of_irrefl fun a b : κ ↦ q a < q b
  induction j using hwf.induction with
  | h j ih =>
    have h1 : segmentImage D {j' | q j' < q j} ≤ span F (R '' T) := by
      rw [segmentImage, supported_eq_span_single, Submodule.map_span, span_le]
      rintro - ⟨-, ⟨j', hj', rfl⟩, rfl⟩
      exact ih j' hj' (hT j hj j' (le_of_lt hj'))
    have h2 := sub_mem (subset_span (mem_image_of_mem R hj)) (h1 (hR j))
    rwa [sub_sub_cancel] at h2

/-- The columns of a map can be changed by combinations of earlier columns such that the last indices
of the nonzero columns are distinct. -/
theorem exists_reduced [Finite ι] (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ R : κ → ι →₀ F, (∀ j, R j - D (single j 1) ∈ segmentImage D {j' | q j' < q j}) ∧
      ∀ i j j', IsTop p (R j) i → IsTop p (R j') i → j = j' := by
  have h (j : κ) : ∃ r : ι →₀ F, r - D (single j 1) ∈ segmentImage D {j' | q j' < q j} ∧
      ∀ i, IsTop p r i → IsPaired D p q i j := by
    by_cases hj : ∃ i, IsPaired D p q i j
    · obtain ⟨i, hi⟩ := hj
      obtain ⟨b, hb, htop⟩ := hi.exists_isTop hq
      exact ⟨_, by rwa [add_sub_cancel_left], fun i' hi' ↦ hi'.unique hp htop ▸ hi⟩
    · rw [exists_isPaired_iff hp hq, not_not] at hj
      exact ⟨0, by rw [zero_sub]; exact neg_mem hj, fun i hi ↦ absurd rfl hi.1⟩
  choose R hR hpair using h
  exact ⟨R, hR, fun i j j' hj hj' ↦ (hpair j i hj).unique_right hq (hpair j' i hj')⟩

/-- **The reduction of columns computes the pairing.** If every column of the map is changed by a
combination of earlier columns such that the last indices of the nonzero columns are distinct, then
the partner of an index `j` is the last index of its reduced column. -/
theorem isPaired_iff_of_reduced [Finite ι] [Finite κ] (hp : Function.Injective p)
    (hq : Function.Injective q) {R : κ → ι →₀ F}
    (hR : ∀ j, R j - D (single j 1) ∈ segmentImage D {j' | q j' < q j})
    (hred : ∀ i j j', IsTop p (R j) i → IsTop p (R j') i → j = j') {i : ι} {j : κ} :
    IsPaired D p q i j ↔ IsTop p (R j) i := by
  have hmem (j : κ) : R j ∈ segmentImage D {j' | q j' ≤ q j} := by
    have h1 := add_mem (segmentImage_lt_le j (hR j))
      (map_single_mem_segmentImage (D := D) (T := {j' | q j' ≤ q j}) (j := j) le_rfl)
    rwa [sub_add_cancel] at h1
  -- The leading indices of the image of a segment are the last indices of its reduced columns.
  have key (T : Set κ) (hT : IsInitial q T) (i : ι) (hi : IsLeading p (segmentImage D T) i) :
      ∃ j ∈ T, IsTop p (R j) i := by
    let N := {j ∈ T | R j ≠ 0}
    have hex (j : κ) (hj : j ∈ N) : ∃ i, IsTop p (R j) i := exists_isTop hj.2
    let S := {i | ∃ j ∈ T, IsTop p (R j) i}
    have hsub : S ⊆ {i | IsLeading p (segmentImage D T) i} := by
      rintro i ⟨j, hj, hi⟩
      exact ⟨R j, hT.segmentImage_le hj (hmem j), hi⟩
    have hNS : N.ncard ≤ S.ncard := by
      have : Nonempty ι := ⟨i⟩
      choose! t ht using hex
      refine ncard_le_ncard_of_injOn t (fun j hj ↦ ⟨j, hj.1, ht j hj⟩) fun j hj j' hj' h ↦ ?_
      exact hred (t j) j j' (ht j hj) (h ▸ ht j' hj')
    have hcard : {i | IsLeading p (segmentImage D T) i}.ncard ≤ N.ncard := by
      rw [← finrank_eq_ncard_isLeading hp]
      have h1 : segmentImage D T ≤ span F (R '' N) := by
        refine (segmentImage_le_span hR hT).trans (span_le.2 ?_)
        rintro - ⟨j, hj, rfl⟩
        rcases eq_or_ne (R j) 0 with h0 | h0
        · rw [h0]
          exact zero_mem _
        · exact subset_span (mem_image_of_mem R ⟨hj, h0⟩)
      refine (Submodule.finrank_mono h1).trans ?_
      refine le_trans ?_ (ncard_image_le (f := R) N.toFinite)
      have := (N.toFinite.image R).fintype
      rw [ncard_eq_toFinset_card']
      exact finrank_span_le_card _
    have heq := eq_of_subset_of_ncard_le hsub (hcard.trans hNS)
    exact heq.ge hi
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j', hj', htop⟩ := key _ (isInitial_setOf_le j) i h1
    rcases (show q j' ≤ q j from hj').lt_or_eq with hlt | heq
    · exact absurd ⟨R j', segmentImage_le_lt hlt (hmem j'), htop⟩ h2
    · exact hq heq ▸ htop
  · intro h
    refine ⟨⟨R j, hmem j, h⟩, fun h2 ↦ ?_⟩
    obtain ⟨j', hj', htop⟩ := key _ (isInitial_setOf_lt j) i h2
    obtain rfl := hred i j j' h htop
    exact lt_irrefl _ hj'

end TopComb
