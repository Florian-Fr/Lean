module

public import TopComb.Arrangement.FaceCounts.DeletionRestriction
public import TopComb.OrientedMatroid.SignVector

/-!
# Lowest vertices of the faces of a simple arrangement

Let `f i` be `n` affine forms in general position on a space of dimension `d`, and let `l` be a
linear form, the height, that is not constant on any flat of positive dimension. Then the height has
a unique lowest point on every closed face on which it is bounded from below, and this point is a
vertex. Every vertex is the lowest point of exactly one region. So there are `C(n, d)` regions on
which the height is bounded from below, and the other regions are those that meet a hyperplane
`l = c` that lies below all vertices.

## Main definitions

* `AffineArrangement.closedFace f σ`: the points whose sign vector conforms to `σ`; for a face `σ`
  of a real arrangement this is the closure of the face.
* `AffineArrangement.IsGenericHeight f l`: the condition on the height.

## Main results

* `AffineArrangement.isGenericHeight_of_injOn`: for at least `d + 1` hyperplanes the height is
  generic if all vertices have different heights.
* `AffineArrangement.IsGenericHeight.existsUnique_lowest`: the lowest point of a closed face.
* `AffineArrangement.IsGenericHeight.existsUnique_region`: **every vertex is the lowest point of
  exactly one region**.
* `AffineArrangement.IsGenericHeight.ncard_regions_bddBelow`: `C(n, d)` regions are bounded from
  below.
* `AffineArrangement.IsGenericHeight.not_bddBelow_iff`: the other regions meet every low level of
  the height.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  second proof of Proposition 6.1.1.
-/

@[expose] public section

open Module
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {f : ι → V →ᵃ[K] K} {l : V →ₗ[K] K} {σ σ' : ι → SignType} {x y v w : V}

/-! ### Closed faces -/

/-- The closed face of a sign vector `σ`: every form vanishes or has the sign prescribed by `σ`. -/
def closedFace (f : ι → V →ᵃ[K] K) (σ : ι → SignType) : Set V := {x | signVector f x ≤ₛ σ}

theorem mem_closedFace_iff :
    x ∈ closedFace f σ ↔ ∀ i, f i x ≠ 0 → SignType.sign (f i x) = σ i :=
  forall_congr' fun _ => imp_congr_left (not_congr signVector_eq_zero_iff)

theorem faceSet_subset_closedFace : faceSet f σ ⊆ closedFace f σ := by
  rintro x rfl
  exact SignVector.Conforms.refl _

theorem eq_zero_of_mem_closedFace (hx : x ∈ closedFace f σ) {i : ι} (hi : σ i = 0) :
    f i x = 0 := by
  by_contra h
  rw [← mem_closedFace_iff.1 hx i h, sign_eq_zero_iff] at hi
  exact h hi

section OrderedField

variable [IsStrictOrderedRing K]

/-- The open segment from a point of a face to a point of the closed face lies in the face. -/
theorem add_smul_sub_mem_faceSet (hx : x ∈ faceSet f σ) (hy : y ∈ closedFace f σ) {t : K}
    (h0 : 0 < t) (h1 : t ≤ 1) : y + t • (x - y) ∈ faceSet f σ := by
  rw [mem_closedFace_iff] at hy
  subst hx
  funext i
  rw [signVector, map_add_smul, linear_sub]
  by_cases h : f i y = 0
  · rw [h, sub_zero, zero_add, sign_mul, sign_pos h0, one_mul]
    rfl
  · rw [sign_add_mul_sub (hy i h) h0.le h1, hy i h]

/-- A lower bound for a linear form on a face is a lower bound on the closed face. -/
theorem le_of_mem_closedFace {c : K} (hσ : σ ∈ faces f) (h : ∀ x ∈ faceSet f σ, c ≤ l x)
    (hy : y ∈ closedFace f σ) : c ≤ l y := by
  obtain ⟨x, hx⟩ := hσ
  by_contra! h1
  have h2 := h x hx
  have hd : 0 < l x - l y := by linarith
  have h3 := h _ (add_smul_sub_mem_faceSet hx hy (t := (c - l y) / (2 * (l x - l y)))
    (div_pos (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith)))
  rw [map_add, map_smul, map_sub, smul_eq_mul, div_mul_eq_mul_div, mul_comm (2 : K), ← div_div,
    mul_div_cancel_right₀ _ hd.ne'] at h3
  linarith

/-- The midpoint of two points of a closed face lies in the closed face, and a form vanishes at the
midpoint only if it vanishes at both points. -/
theorem midpoint_mem_closedFace (hx : x ∈ closedFace f σ) (hy : y ∈ closedFace f σ) :
    x + (2 : K)⁻¹ • (y - x) ∈ closedFace f σ ∧
      ∀ i, f i (x + (2 : K)⁻¹ • (y - x)) = 0 → f i x = 0 ∧ f i y = 0 := by
  rw [mem_closedFace_iff] at hx hy
  have key : ∀ i, f i (x + (2 : K)⁻¹ • (y - x)) = (2 : K)⁻¹ * (f i x + f i y) := fun i => by
    rw [map_add_smul, linear_sub]
    ring
  have h2 : (0 : K) < 2⁻¹ := by norm_num
  have h3 : ∀ i, (f i x = 0 ∧ f i y = 0) ∨
      (f i (x + (2 : K)⁻¹ • (y - x)) ≠ 0 ∧
        SignType.sign (f i (x + (2 : K)⁻¹ • (y - x))) = σ i) := fun i => by
    rw [key, sign_mul, sign_pos h2, one_mul]
    rcases lt_trichotomy (f i x) 0 with h | h | h <;>
      rcases lt_trichotomy (f i y) 0 with h' | h' | h'
    · right
      rw [← hx i h.ne, sign_neg h, sign_neg (by linarith)]
      exact ⟨mul_ne_zero h2.ne' (by linarith), rfl⟩
    · right
      rw [← hx i h.ne, h', add_zero]
      exact ⟨mul_ne_zero h2.ne' h.ne, rfl⟩
    · have := (hx i h.ne).trans (hy i h'.ne').symm
      rw [sign_neg h, sign_pos h'] at this
      exact absurd this (by decide)
    · right
      rw [← hy i h'.ne, h, zero_add]
      exact ⟨mul_ne_zero h2.ne' h'.ne, rfl⟩
    · exact Or.inl ⟨h, h'⟩
    · right
      rw [← hy i h'.ne', h, zero_add]
      exact ⟨mul_ne_zero h2.ne' h'.ne', rfl⟩
    · have := (hx i h.ne').trans (hy i h'.ne).symm
      rw [sign_pos h, sign_neg h'] at this
      exact absurd this (by decide)
    · right
      rw [← hx i h.ne', h', add_zero]
      exact ⟨mul_ne_zero h2.ne' h.ne', rfl⟩
    · right
      rw [← hx i h.ne', sign_pos h, sign_pos (by linarith)]
      exact ⟨mul_ne_zero h2.ne' (by linarith), rfl⟩
  refine ⟨mem_closedFace_iff.2 fun i hi => ?_, fun i hi => ?_⟩
  · rcases h3 i with h | h
    · rw [key, h.1, h.2, add_zero, mul_zero] at hi
      exact absurd rfl hi
    · exact h.2
  · exact (h3 i).resolve_right fun h => h.1 hi

end OrderedField

/-! ### Generic heights -/

variable [Fintype ι]

/-- The indices of the hyperplanes through a point. -/
def zeroIndices (f : ι → V →ᵃ[K] K) (x : V) : Finset ι := Finset.univ.filter fun i => f i x = 0

@[simp] theorem mem_zeroIndices {i : ι} : i ∈ zeroIndices f x ↔ f i x = 0 := by
  simp [zeroIndices]

theorem mem_flat_zeroIndices : x ∈ flat f ⊤ (zeroIndices f x) :=
  mem_flat.2 ⟨AffineSubspace.mem_top K V x, fun _ hi => mem_zeroIndices.1 hi⟩

/-- **A generic height** for an arrangement in dimension `d`: a linear form that is not constant on
the intersection of any `k < d` of the hyperplanes. For arrangements in general position this means
that no line of the arrangement is horizontal. -/
def IsGenericHeight (f : ι → V →ᵃ[K] K) (l : V →ₗ[K] K) : Prop :=
  ∀ t : Finset ι, t.card < finrank K V → ∃ v, (∀ i ∈ t, (f i).linear v = 0) ∧ l v ≠ 0

omit [LinearOrder K] [Fintype ι] in
theorem IsGenericHeight.neg (hl : IsGenericHeight f l) : IsGenericHeight f (-l) := fun t ht => by
  obtain ⟨v, hv, h⟩ := hl t ht
  exact ⟨v, hv, by simpa using h⟩

omit [LinearOrder K] [Fintype ι] in
/-- If a form with the linear part `l` is in general position with the hyperplanes of the
arrangement, then `l` is a generic height. -/
theorem isGenericHeight_of_option [FiniteDimensional K V] {g : Option ι → V →ᵃ[K] K}
    (hg : IsGeneralPosition g) : IsGenericHeight (fun i => g (some i)) (g none).linear := by
  classical
  intro t ht
  have h1 := hg.linearIndepOn (t := insert none (t.map Function.Embedding.some)) (by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
    omega)
  obtain ⟨v, hv⟩ := exists_forall_linear_eq h1 (Pi.single none 1)
  refine ⟨v, fun i hi => ?_, ?_⟩
  · rw [hv (some i) (by simp [hi]), Pi.single_eq_of_ne (by simp)]
  · rw [hv none (by simp), Pi.single_eq_same]
    exact one_ne_zero

/-- **Heights that separate the vertices are generic**: if a simple arrangement in dimension `d` has
at least `d + 1` hyperplanes and all its vertices have different heights, then the height is
generic. -/
theorem isGenericHeight_of_injOn (hf : IsGeneralPosition f)
    (hn : finrank K V + 1 ≤ Fintype.card ι)
    (hl : Set.InjOn l {v | (zeroIndices f v).card = finrank K V}) : IsGenericHeight f l := by
  classical
  intro t ht
  obtain ⟨s, hts, -, hs⟩ := Finset.exists_subsuperset_card_eq (n := finrank K V - 1)
    (Finset.subset_univ t) (by omega) (by rw [Finset.card_univ]; omega)
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (show 1 < sᶜ.card by
    rw [Finset.card_compl]
    omega)
  rw [Finset.mem_compl] at hi hj
  have key : ∀ i ∉ s, ∃ v, zeroIndices f v = insert i s := fun i hi => by
    have hc : (insert i s).card = finrank K V := by
      rw [Finset.card_insert_of_notMem hi]
      omega
    obtain ⟨v, hv⟩ := ((hf (insert i s)).1 hc.le).1
    refine ⟨v, (Finset.eq_of_subset_of_card_le (fun j hj => mem_zeroIndices.2
      ((mem_flat.1 hv).2 j hj)) ?_).symm⟩
    rw [hc]
    exact hf.card_le mem_flat_zeroIndices
  obtain ⟨v, hv⟩ := key i hi
  obtain ⟨w, hw⟩ := key j hj
  refine ⟨v - w, fun k hk => ?_, fun h => ?_⟩
  · rw [linear_sub, mem_zeroIndices.1 (hv ▸ Finset.mem_insert_of_mem (hts hk)),
      mem_zeroIndices.1 (hw ▸ Finset.mem_insert_of_mem (hts hk)), sub_zero]
  · have h1 : ∀ i ∉ s, (insert i s).card = finrank K V := fun i hi => by
      rw [Finset.card_insert_of_notMem hi]
      omega
    have h2 : v = w := hl (by rw [Set.mem_ofPred_eq, hv, h1 i hi])
      (by rw [Set.mem_ofPred_eq, hw, h1 j hj]) (by rwa [map_sub, sub_eq_zero] at h)
    have h3 : i ∈ insert j s := by
      rw [← hw, ← h2, hv]
      exact Finset.mem_insert_self i s
    exact (Finset.mem_insert.1 h3).elim hij hi

/-- Two vertices of a simple arrangement on the same `d` hyperplanes are equal. -/
theorem IsGeneralPosition.eq_of_zeroIndices [FiniteDimensional K V] (hf : IsGeneralPosition f)
    (hv : (zeroIndices f v).card = finrank K V) (hw : ∀ i, f i v = 0 → f i w = 0) : v = w := by
  have h1 := ((hf (zeroIndices f v)).1 hv.le).2
  have h2 : (flat f ⊤ (zeroIndices f v)).direction = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have h3 := AffineSubspace.vsub_mem_direction (mem_flat_zeroIndices (f := f) (x := v))
    (mem_flat.2 ⟨AffineSubspace.mem_top K V w, fun i hi => hw i (mem_zeroIndices.1 hi)⟩)
  rw [h2, Submodule.mem_bot] at h3
  exact vsub_eq_zero_iff_eq.1 h3

variable [IsStrictOrderedRing K]

namespace IsGenericHeight

/-- From a point of a closed face that is not a vertex one can go down to a point on more
hyperplanes. -/
theorem exists_lower (hl : IsGenericHeight f l) {c : K} (hb : ∀ y ∈ closedFace f σ, c ≤ l y)
    (hx : x ∈ closedFace f σ) (hd : (zeroIndices f x).card < finrank K V) :
    ∃ y ∈ closedFace f σ, l y < l x ∧ (zeroIndices f x).card < (zeroIndices f y).card := by
  classical
  obtain ⟨v, hv, hlv⟩ : ∃ v, (∀ i ∈ zeroIndices f x, (f i).linear v = 0) ∧ l v < 0 := by
    obtain ⟨v, hv, h⟩ := hl _ hd
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨v, hv, h⟩
    · exact ⟨-v, fun i hi => by rw [map_neg, hv i hi, neg_zero], by
        rw [map_neg]
        linarith⟩
  rw [mem_closedFace_iff] at hx
  -- the hyperplanes that are met in the direction `v`
  let A : Finset ι := Finset.univ.filter fun i => f i x * (f i).linear v < 0
  have hA : A.Nonempty := by
    by_contra hA
    rw [Finset.not_nonempty_iff_eq_empty] at hA
    have h1 : ∀ i, 0 ≤ f i x * (f i).linear v := fun i => by
      by_contra! h
      have : i ∈ A := by simpa [A] using h
      simp [hA] at this
    have h2 : ∀ t : K, 0 ≤ t → x + t • v ∈ closedFace f σ := fun t ht => by
      rw [mem_closedFace_iff]
      intro i hi
      by_cases h0 : f i x = 0
      · rw [map_add_smul, h0, hv i (mem_zeroIndices.2 h0), mul_zero, add_zero] at hi
        exact absurd rfl hi
      · rw [← hx i h0, map_add_smul]
        refine sign_add_of_mul_nonneg h0 ?_
        have h3 := h1 i
        rw [mul_left_comm]
        refine mul_nonneg ht ?_
        rcases lt_or_gt_of_ne h0 with h | h
        · rw [sign_neg h]
          have : (f i).linear v ≤ 0 := by
            by_contra! h4
            linarith [mul_neg_of_neg_of_pos h h4]
          simpa using this
        · rw [sign_pos h]
          simpa using nonneg_of_mul_nonneg_right h3 h
    have h3 := hb _ (h2 ((l x - c + 1) / -l v) (div_nonneg (by
      have := hb x (mem_closedFace_iff.2 hx)
      linarith) (by linarith)))
    rw [map_add, map_smul, smul_eq_mul, div_neg, neg_mul, div_mul_cancel₀ _ hlv.ne] at h3
    linarith
  obtain ⟨j, hj, hmin⟩ := A.exists_min_image (fun i => -f i x / (f i).linear v) hA
  have hneg : ∀ i ∈ A, f i x * (f i).linear v < 0 := fun i hi => by simpa [A] using hi
  have hpos : ∀ i ∈ A, 0 < -f i x / (f i).linear v := fun i hi => by
    have h1 := hneg i hi
    have h2 : (f i).linear v ≠ 0 := fun h => by simp [h] at h1
    rw [show -f i x / (f i).linear v =
      -(f i x * (f i).linear v) / ((f i).linear v * (f i).linear v) by field_simp]
    exact div_pos (by linarith) (mul_self_pos.2 h2)
  set t : K := -f j x / (f j).linear v with ht
  have htpos : 0 < t := hpos j hj
  have hlj : (f j).linear v ≠ 0 := fun h => by simpa [h] using hneg j hj
  have hjx : f j x ≠ 0 := fun h => by simpa [h] using hneg j hj
  have hjy : f j (x + t • v) = 0 := by
    rw [map_add_smul, ht, div_mul_cancel₀ _ hlj, add_neg_cancel]
  refine ⟨x + t • v, mem_closedFace_iff.2 fun i hi => ?_, ?_, Finset.card_lt_card ?_⟩
  · by_cases h0 : f i x = 0
    · rw [map_add_smul, h0, hv i (mem_zeroIndices.2 h0), mul_zero, add_zero] at hi
      exact absurd rfl hi
    · rw [← hx i h0]
      by_cases hiA : i ∈ A
      · have h1 := hmin i hiA
        have h2 := hpos i hiA
        have h3 : (f i).linear v ≠ 0 := fun h => by simpa [h] using hneg i hiA
        have h4 : f i (x + t • v) = f i x * (1 - t / (-f i x / (f i).linear v)) := by
          rw [map_add_smul]
          field_simp
          ring
        have h5 : 0 ≤ 1 - t / (-f i x / (f i).linear v) := sub_nonneg.2 ((div_le_one h2).2 h1)
        have h6 : 1 - t / (-f i x / (f i).linear v) ≠ 0 := fun h => hi (by rw [h4, h, mul_zero])
        rw [h4, sign_mul, sign_pos (lt_of_le_of_ne h5 h6.symm), mul_one]
      · have h1 : 0 ≤ f i x * (f i).linear v := by simpa [A] using hiA
        rw [map_add_smul]
        refine sign_add_of_mul_nonneg h0 ?_
        rw [mul_left_comm]
        refine mul_nonneg htpos.le ?_
        rcases lt_or_gt_of_ne h0 with h | h
        · rw [sign_neg h]
          have : (f i).linear v ≤ 0 := by
            by_contra! h4
            linarith [mul_neg_of_neg_of_pos h h4]
          simpa using this
        · rw [sign_pos h]
          simpa using nonneg_of_mul_nonneg_right h1 h
  · rw [map_add, map_smul, smul_eq_mul]
    linarith [mul_neg_of_pos_of_neg htpos hlv]
  · refine Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.2 ⟨j, mem_zeroIndices.2 hjy, fun h =>
      hjx (mem_zeroIndices.1 h)⟩
    rw [mem_zeroIndices] at hi ⊢
    rw [map_add_smul, hi, hv i (mem_zeroIndices.2 hi), mul_zero, add_zero]

/-- Below every point of a closed face on which the height is bounded from below there is a vertex
of this closed face. -/
theorem exists_vertex_le (hf : IsGeneralPosition f) (hl : IsGenericHeight f l) {c : K}
    (hb : ∀ y ∈ closedFace f σ, c ≤ l y) (hx : x ∈ closedFace f σ) :
    ∃ v ∈ closedFace f σ, (zeroIndices f v).card = finrank K V ∧ l v ≤ l x := by
  induction hk : finrank K V - (zeroIndices f x).card using Nat.strong_induction_on
    generalizing x with
  | _ k ih =>
    have h1 := hf.card_le (mem_flat_zeroIndices (f := f) (x := x))
    rcases h1.eq_or_lt with h | h
    · exact ⟨x, hx, h, le_rfl⟩
    · obtain ⟨y, hy, hyx, hc⟩ := hl.exists_lower hb hx h
      obtain ⟨v, hv, h2, h3⟩ := ih _ (by omega) hy rfl
      exact ⟨v, hv, h2, h3.trans hyx.le⟩

variable [FiniteDimensional K V]

/-- **The lowest point of a face** of a simple arrangement: if a generic height is bounded from
below on a face, then it has a unique lowest point on the closed face, and this point is a
vertex. -/
theorem existsUnique_lowest (hf : IsGeneralPosition f) (hl : IsGenericHeight f l)
    (hσ : σ ∈ faces f) {c : K} (hb : ∀ y ∈ faceSet f σ, c ≤ l y) :
    ∃ v ∈ closedFace f σ, (zeroIndices f v).card = finrank K V ∧
      ∀ y ∈ closedFace f σ, y ≠ v → l v < l y := by
  classical
  have hb' : ∀ y ∈ closedFace f σ, c ≤ l y := fun y hy => le_of_mem_closedFace hσ hb hy
  let S : Set V := {v ∈ closedFace f σ | (zeroIndices f v).card = finrank K V}
  have hS : S.Finite := Set.Finite.of_injOn (f := zeroIndices f) (t := Set.univ)
    (fun _ _ => Set.mem_univ _) (fun v hv w hw h => hf.eq_of_zeroIndices hv.2 fun i hi => by
      rwa [← mem_zeroIndices, ← h, mem_zeroIndices]) Set.finite_univ
  obtain ⟨x, hx⟩ := hσ
  obtain ⟨v₀, hv₀, h₀, -⟩ := hl.exists_vertex_le hf hb' (faceSet_subset_closedFace hx)
  obtain ⟨v, hv, hmin⟩ := Set.exists_min_image S l hS ⟨v₀, hv₀, h₀⟩
  have hle : ∀ y ∈ closedFace f σ, l v ≤ l y := fun y hy => by
    obtain ⟨w, hw, h1, h2⟩ := hl.exists_vertex_le hf hb' hy
    exact (hmin w ⟨hw, h1⟩).trans h2
  refine ⟨v, hv.1, hv.2, fun y hy hyv => lt_of_le_of_ne (hle y hy) fun h => ?_⟩
  -- the midpoint of two lowest points lies on fewer hyperplanes and is not lowest
  obtain ⟨hm, hz⟩ := midpoint_mem_closedFace hv.1 hy
  have hsub : zeroIndices f (v + (2 : K)⁻¹ • (y - v)) ⊆ zeroIndices f v := fun i hi =>
    mem_zeroIndices.2 (hz i (mem_zeroIndices.1 hi)).1
  have hlt : (zeroIndices f (v + (2 : K)⁻¹ • (y - v))).card < finrank K V := by
    refine lt_of_le_of_ne ((Finset.card_le_card hsub).trans hv.2.le) fun h1 => hyv ?_
    have h2 := Finset.eq_of_subset_of_card_le hsub (by rw [h1, hv.2])
    refine (hf.eq_of_zeroIndices hv.2 fun i hi => (hz i ?_).2).symm
    rwa [← mem_zeroIndices, h2, mem_zeroIndices]
  obtain ⟨w, hw, h1, -⟩ := hl.exists_lower hb' hm hlt
  have h2 := hle w hw
  rw [map_add, map_smul, map_sub, ← h, sub_self, smul_zero, add_zero] at h1
  exact absurd h1 (not_lt.2 h2)

omit [IsStrictOrderedRing K] in
/-- The height as a combination of the forms through a vertex: all coefficients are different from
zero. -/
theorem exists_dual_vectors (hf : IsGeneralPosition f) (hl : IsGenericHeight f l)
    (hv : (zeroIndices f v).card = finrank K V) : ∃ u : ι → V,
      (∀ i ∈ zeroIndices f v, (f i).linear (u i) = 1 ∧
        ∀ j ∈ zeroIndices f v, j ≠ i → (f j).linear (u i) = 0) ∧
      (∀ i ∈ zeroIndices f v, l (u i) ≠ 0) ∧
      ∀ w, l w = ∑ i ∈ zeroIndices f v, (f i).linear w * l (u i) := by
  classical
  have hB := hf.linearIndepOn hv.le
  choose u hu using fun i => exists_forall_linear_eq hB (Pi.single i 1)
  have hu1 : ∀ i ∈ zeroIndices f v, (f i).linear (u i) = 1 := fun i hi => by
    rw [hu i i hi, Pi.single_eq_same]
  have hu0 : ∀ i, ∀ j ∈ zeroIndices f v, j ≠ i → (f j).linear (u i) = 0 := fun i j hj hji => by
    rw [hu i j hj, Pi.single_eq_of_ne hji]
  have h0 : ∀ w, (∀ i ∈ zeroIndices f v, (f i).linear w = 0) → w = 0 := fun w hw => by
    have h1 := (mem_direction_flat (mem_flat_zeroIndices (f := f) (x := v)) (v := w)).2
      ⟨by simp, hw⟩
    have h2 := ((hf (zeroIndices f v)).1 hv.le).2
    rwa [Submodule.finrank_eq_zero.1 (show finrank K (flat f ⊤ (zeroIndices f v)).direction = 0 by
      omega), Submodule.mem_bot] at h1
  have hw : ∀ w, w = ∑ i ∈ zeroIndices f v, (f i).linear w • u i := fun w => by
    refine sub_eq_zero.1 (h0 _ fun j hj => ?_)
    rw [map_sub, map_sum, Finset.sum_eq_single j (fun i _ hij => by
      rw [map_smul, hu0 i j hj hij.symm, smul_zero]) (fun h => absurd hj h), map_smul, hu1 j hj,
      smul_eq_mul, mul_one, sub_self]
  have hlw : ∀ w, l w = ∑ i ∈ zeroIndices f v, (f i).linear w * l (u i) := fun w => by
    conv_lhs => rw [hw w]
    simp
  refine ⟨u, fun i hi => ⟨hu1 i hi, hu0 i⟩, fun i hi hli => ?_, hlw⟩
  have hc := Finset.card_erase_of_mem hi
  have hp := Finset.card_pos.2 ⟨i, hi⟩
  obtain ⟨w, hw1, hw2⟩ := hl ((zeroIndices f v).erase i) (by omega)
  refine hw2 ?_
  rw [hlw, Finset.sum_eq_zero fun j hj => ?_]
  by_cases hji : j = i
  · rw [hji, hli, mul_zero]
  · rw [hw1 j (Finset.mem_erase.2 ⟨hji, hj⟩), zero_mul]

/-- **Every vertex of a simple arrangement is the lowest point of exactly one region**, with respect
to a generic height. -/
theorem existsUnique_region (hf : IsGeneralPosition f) (hl : IsGenericHeight f l)
    (hv : (zeroIndices f v).card = finrank K V) :
    ∃! σ, σ ∈ regions f ∧ v ∈ closedFace f σ ∧ ∀ y ∈ closedFace f σ, l v ≤ l y := by
  classical
  obtain ⟨u, hu, hl0, hlw⟩ := hl.exists_dual_vectors hf hv
  obtain ⟨w, hw⟩ := exists_forall_linear_eq (hf.linearIndepOn hv.le) fun i => l (u i)
  have hfv : ∀ i ∈ zeroIndices f v, f i v = 0 := fun i hi => mem_zeroIndices.1 hi
  obtain ⟨ε, hε, h1⟩ := exists_pos_signsOn (f := f) (s := (zeroIndices f v)ᶜ) (x := v)
    (fun i hi => by simpa using hi) w
  have h1 := signsOn_eq_iff.1 (h1 ε (abs_of_pos hε).le)
  have hin : ∀ i ∈ zeroIndices f v, f i (v + ε • w) = ε * l (u i) := fun i hi => by
    rw [map_add_smul, hfv i hi, zero_add, hw i hi]
  have hne : ∀ i, f i (v + ε • w) ≠ 0 := fun i => by
    by_cases hi : i ∈ zeroIndices f v
    · rw [hin i hi]
      exact mul_ne_zero hε.ne' (hl0 i hi)
    · intro h
      have h2 := h1 i (by simpa using hi)
      rw [h, sign_zero, eq_comm, sign_eq_zero_iff] at h2
      exact hi (mem_zeroIndices.2 h2)
  refine ⟨signVector f (v + ε • w), ⟨⟨_, hne, rfl⟩, ?_, ?_⟩, ?_⟩
  · exact mem_closedFace_iff.2 fun i hi => (h1 i (by simpa using hi)).symm
  · intro y hy
    rw [← sub_nonneg, ← map_sub, hlw]
    refine Finset.sum_nonneg fun i hi => ?_
    rw [linear_sub, hfv i hi, sub_zero]
    by_cases h0 : f i y = 0
    · rw [h0, zero_mul]
    · have h2 := mem_closedFace_iff.1 hy i h0
      rw [signVector, hin i hi, sign_mul, sign_pos hε, one_mul] at h2
      rcases lt_or_gt_of_ne h0 with h3 | h3
      · rw [sign_neg h3, eq_comm, sign_eq_neg_one_iff] at h2
        exact (mul_pos_of_neg_of_neg h3 h2).le
      · rw [sign_pos h3, eq_comm, sign_eq_one_iff] at h2
        exact (mul_pos h3 h2).le
  · rintro σ ⟨hσ, hvσ, hlow⟩
    have hσ0 := (mem_regions_iff.1 hσ).2
    funext i
    by_cases hi : i ∈ zeroIndices f v
    · rw [signVector, hin i hi, sign_mul, sign_pos hε, one_mul]
      by_contra hc
      -- otherwise the point `v` can be moved down in the closed region
      have h2 : ((σ i : SignType) : K) * l (u i) < 0 := by
        rcases lt_or_gt_of_ne (hl0 i hi) with h3 | h3
        · rw [sign_neg h3] at hc
          have h4 : σ i = 1 := by
            rcases SignType.trichotomy (σ i) with h | h | h
            exacts [absurd h hc, absurd h (hσ0 i), h]
          simpa [h4] using h3
        · rw [sign_pos h3] at hc
          have h4 : σ i = -1 := by
            rcases SignType.trichotomy (σ i) with h | h | h
            exacts [h, absurd h (hσ0 i), absurd h hc]
          simpa [h4] using h3
      obtain ⟨δ, hδ, h4⟩ := exists_pos_signsOn (f := f) (s := (zeroIndices f v)ᶜ) (x := v)
        (fun j hj => by simpa using hj) (((σ i : SignType) : K) • u i)
      have h4 := signsOn_eq_iff.1 (h4 δ (abs_of_pos hδ).le)
      have h5 : v + δ • ((σ i : SignType) : K) • u i ∈ closedFace f σ := by
        rw [mem_closedFace_iff]
        intro j hj
        by_cases hjv : j ∈ zeroIndices f v
        · by_cases hji : j = i
          · subst hji
            rw [map_add_smul, hfv j hjv, zero_add, map_smul, (hu j hi).1, smul_eq_mul, mul_one,
              sign_mul, sign_pos hδ, one_mul]
            generalize σ j = s
            cases s <;> simp
          · rw [map_add_smul, hfv j hjv, map_smul, (hu i hi).2 j hjv hji] at hj
            simp at hj
        · rw [h4 j (by simpa using hjv)]
          exact mem_closedFace_iff.1 hvσ j (by simpa using hjv)
      have h6 := hlow _ h5
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h6
      linarith [mul_neg_of_pos_of_neg hδ h2]
    · rw [← mem_closedFace_iff.1 hvσ i (by simpa using hi)]
      exact (h1 i (by simpa using hi)).symm

/-- **The regions with a lowest point**: a generic height is bounded from below on exactly `C(n, d)`
regions of a simple arrangement of `n` hyperplanes in dimension `d`. -/
theorem ncard_regions_bddBelow (hf : IsGeneralPosition f) (hl : IsGenericHeight f l) :
    {σ ∈ regions f | ∃ c, ∀ y ∈ faceSet f σ, c ≤ l y}.ncard =
      (Fintype.card ι).choose (finrank K V) := by
  classical
  rw [← hf.ncard_vertices]
  have hcard : ∀ x, (zeroIndices f x).card = finrank K V ↔ faceDim f (signVector f x) = 0 :=
    fun x => by
      have h1 := hf.faceDim_add_card (σ := signVector f x) ⟨x, rfl⟩
      have h2 : (Finset.univ.filter fun i => signVector f x i = 0) = zeroIndices f x := by
        ext i
        rw [Finset.mem_filter_univ, signVector_eq_zero_iff, mem_zeroIndices]
      rw [h2] at h1
      omega
  have key : ∀ σ ∈ {σ ∈ regions f | ∃ c, ∀ y ∈ faceSet f σ, c ≤ l y}, ∃ v ∈ closedFace f σ,
      (zeroIndices f v).card = finrank K V ∧ ∀ y ∈ closedFace f σ, y ≠ v → l v < l y :=
    fun σ ⟨hσ, c, hc⟩ => hl.existsUnique_lowest hf (regions_subset_faces hσ) hc
  choose! p hp1 hp2 hp3 using key
  have hp3' : ∀ σ ∈ {σ ∈ regions f | ∃ c, ∀ y ∈ faceSet f σ, c ≤ l y}, ∀ y ∈ closedFace f σ,
      l (p σ) ≤ l y := fun σ hσ y hy => by
    by_cases h : y = p σ
    · rw [h]
    · exact (hp3 σ hσ y hy h).le
  refine Set.ncard_congr (fun σ _ => signVector f (p σ)) (fun σ hσ => ?_) (fun σ σ' hσ hσ' h => ?_)
    fun τ hτ => ?_
  · exact ⟨⟨_, rfl⟩, (hcard _).1 (hp2 σ hσ)⟩
  · have h1 : p σ = p σ' := hf.eq_of_zeroIndices (hp2 σ hσ) fun i hi => by
      rw [← signVector_eq_zero_iff] at hi ⊢
      exact (congrFun h i).symm.trans hi
    exact (hl.existsUnique_region hf (hp2 σ hσ)).unique ⟨hσ.1, hp1 σ hσ, hp3' σ hσ⟩
      ⟨hσ'.1, h1 ▸ hp1 σ' hσ', h1 ▸ hp3' σ' hσ'⟩
  · obtain ⟨⟨v, rfl⟩, h0⟩ := hτ
    obtain ⟨σ, ⟨h1, h2, h3⟩, -⟩ := hl.existsUnique_region hf ((hcard v).2 h0)
    have hσ : σ ∈ {σ ∈ regions f | ∃ c, ∀ y ∈ faceSet f σ, c ≤ l y} :=
      ⟨h1, l v, fun y hy => h3 y (faceSet_subset_closedFace hy)⟩
    refine ⟨σ, hσ, ?_⟩
    by_contra hne
    have h4 : v ≠ p σ := fun h => hne (by rw [← h])
    exact absurd (hp3 σ hσ v h2 h4) (not_lt.2 (h3 _ (hp1 σ hσ)))

/-- **The regions without a lowest point** are those that meet a hyperplane `l = c` that lies below
all vertices. -/
theorem not_bddBelow_iff (hf : IsGeneralPosition f) (hl : IsGenericHeight f l) {c : K}
    (hc : ∀ v, (zeroIndices f v).card = finrank K V → c < l v) (hσ : σ ∈ faces f) :
    (¬∃ c', ∀ y ∈ faceSet f σ, c' ≤ l y) ↔ ∃ x ∈ faceSet f σ, l x = c := by
  constructor
  · intro h
    push Not at h
    obtain ⟨y, hy, hyc⟩ := h c
    obtain ⟨z, hz, hzc⟩ : ∃ z ∈ faceSet f σ, c ≤ l z := by
      by_contra! h1
      obtain ⟨v, hv, h2, -⟩ := hl.neg.existsUnique_lowest hf hσ (c := -c) fun y hy => by
        have := h1 y hy
        rw [LinearMap.neg_apply]
        linarith
      have h3 := le_of_mem_closedFace (l := -l) (c := -c) hσ (fun y hy => by
        have := h1 y hy
        rw [LinearMap.neg_apply]
        linarith) hv
      rw [LinearMap.neg_apply] at h3
      linarith [hc v h2]
    have hd : 0 < l z - l y := by linarith
    refine ⟨y + ((c - l y) / (l z - l y)) • (z - y), add_smul_sub_mem_faceSet hz
      (faceSet_subset_closedFace hy) (div_pos (by linarith) hd)
        ((div_le_one hd).2 (by linarith)), ?_⟩
    rw [map_add, map_smul, map_sub, smul_eq_mul, div_mul_cancel₀ _ hd.ne']
    ring
  · rintro ⟨x, hx, rfl⟩ ⟨c', hc'⟩
    obtain ⟨v, hv, h2, h3⟩ := hl.existsUnique_lowest hf hσ hc'
    by_cases h : x = v
    · exact absurd (hc v h2) (h ▸ lt_irrefl _)
    · exact lt_asymm (hc v h2) (h3 x (faceSet_subset_closedFace hx) h)

end IsGenericHeight

end TopComb.AffineArrangement
