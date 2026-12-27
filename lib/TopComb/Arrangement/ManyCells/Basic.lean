module

public import TopComb.Arrangement.FaceCounts.LowestVertices
public import TopComb.Arrangement.FaceCounts.Perturbation
public import TopComb.Combinatorics.KovariSosTuran

/-!
# The faces and the sides of the cells of an arrangement

Let `f i` be finitely many affine forms on a vector space over an ordered field. The faces of a cell
`τ` of the arrangement are the faces whose sign vectors conform to `τ`. A hyperplane `f i = 0`
contributes a side to the cell `τ` if there is a point on it that lies on the side prescribed by `τ`
of all other hyperplanes. In the plane, for different lines, the sides of a cell correspond to its
edges.

Two cells of an arrangement in the plane have at most four common sides: at most two of the lines
separate the cells, and at most two do not. So the relation "the line contributes a side to the
cell" contains no rectangle `2 × 5`, and the theorem of Kővári, Sós and Turán shows that `m` cells
in an arrangement of `n` lines have at most `2 m √n + n` sides.

## Main definitions

* `AffineArrangement.cellFaces f k τ`: the `k`-dimensional faces of the cell `τ`.
* `AffineArrangement.sides f τ`: the indices of the hyperplanes that contribute a side to `τ`.

## Main results

* `AffineArrangement.ncard_cellFaces_one`: in the plane the number of edges of a cell is the number
  of its sides.
* `AffineArrangement.rectangleFree_sides`: **two cells have at most four common sides**.
* `AffineArrangement.sum_card_sides_le`: the bound `2 m √n + n`.

## References

* R. J. Canham, *A theorem on arrangements of lines in the plane*, Israel J. Math. 7 (1969).
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 4.1 and 6.4.
-/

@[expose] public section

open Module
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

variable {ι κ K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {f : ι → V →ᵃ[K] K} {σ τ τ' : ι → SignType} {i j : ι} {x y : V}

/-- The faces of dimension `k` of the cell with the sign vector `τ`. -/
def cellFaces [Fintype ι] (f : ι → V →ᵃ[K] K) (k : ℕ) (τ : ι → SignType) : Set (ι → SignType) :=
  {σ ∈ faces f | σ ≤ₛ τ ∧ faceDim f σ = k}

open scoped Classical in
/-- The indices `i` of the hyperplanes that contribute a side to the cell `τ`: some point of the
hyperplane `f i = 0` has the signs of `τ` for all other forms. -/
noncomputable def sides [Fintype ι] (f : ι → V →ᵃ[K] K) (τ : ι → SignType) : Finset ι :=
  Finset.univ.filter fun i => ∃ x, f i x = 0 ∧ ∀ j, j ≠ i → SignType.sign (f j x) = τ j

variable [Fintype ι]

theorem mem_cellFaces {k : ℕ} : σ ∈ cellFaces f k τ ↔ σ ∈ faces f ∧ σ ≤ₛ τ ∧ faceDim f σ = k :=
  Iff.rfl

theorem mem_sides : i ∈ sides f τ ↔
    ∃ x, f i x = 0 ∧ ∀ j, j ≠ i → SignType.sign (f j x) = τ j := by
  simp [sides]

theorem update_mem_faces [DecidableEq ι] (hi : i ∈ sides f τ) :
    Function.update τ i 0 ∈ faces f := by
  obtain ⟨x, h0, h⟩ := mem_sides.1 hi
  refine ⟨x, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact signVector_eq_zero_iff.2 h0
  · rw [Function.update_of_ne hj]
    exact h j hj

/-! ### Edges and sides -/

section Plane

variable [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
theorem finrank_direction_hyperplane {g : V →ᵃ[K] K} (hd : finrank K V = 2) (hg : g.linear ≠ 0) :
    finrank K (hyperplane g).direction = 1 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨v, hv⟩ : ∃ v, g.linear v ≠ 0 := by
    by_contra! h1
    exact hg (LinearMap.ext h1)
  have hx : (0 : V) + (-(g 0) / g.linear v) • v ∈ ⊤ ⊓ hyperplane g := by
    rw [top_inf_eq, mem_hyperplane, map_add_smul]
    field_simp
    simp
  have h1 : ¬(⊤ : AffineSubspace K V) ≤ hyperplane g := fun h => by
    have h2 := mem_hyperplane.1 (h (AffineSubspace.mem_top K V 0))
    have h3 := mem_hyperplane.1 (h (AffineSubspace.mem_top K V ((0 : V) + (1 : K) • v)))
    rw [map_add_smul, h2] at h3
    simp [hv] at h3
  have h2 := finrank_direction_inf_hyperplane hx h1
  rw [top_inf_eq, AffineSubspace.direction_top, finrank_top] at h2
  omega

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
/-- Two lines in the plane are equal if one of them contains the other one. -/
theorem hyperplane_eq_of_le {g h : V →ᵃ[K] K} (hd : finrank K V = 2) (hg : g.linear ≠ 0)
    (hh : h.linear ≠ 0) (hx : g x = 0) (hle : hyperplane g ≤ hyperplane h) :
    hyperplane g = hyperplane h := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ⟨x, mem_hyperplane.2 hx⟩ hle
  refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
  rw [finrank_direction_hyperplane hd hg, finrank_direction_hyperplane hd hh]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem faceSpan_eq_hyperplane (h : ∀ j, σ j = 0 ↔ j = i) :
    faceSpan f σ = hyperplane (f i) := by
  ext y
  rw [mem_faceSpan, mem_hyperplane]
  exact ⟨fun h1 => h1 i ((h i).2 rfl), fun h1 j hj => (h j).1 hj ▸ h1⟩

omit [IsStrictOrderedRing K] in
/-- **The edges of a cell in the plane correspond to its sides**, if the lines are pairwise
different. -/
theorem ncard_cellFaces_one (hd : finrank K V = 2) (hf : ∀ i, (f i).linear ≠ 0)
    (hinj : Function.Injective fun i => hyperplane (f i)) (hτ : τ ∈ regions f) :
    (cellFaces f 1 τ).ncard = (sides f τ).card := by
  classical
  have h0 := (mem_regions_iff.1 hτ).2
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun i _ => Function.update τ i 0) (fun i hi => ?_)
    (fun i j _ _ hij => ?_) fun σ hσ => ?_
  · refine ⟨update_mem_faces hi, fun j hj => ?_, ?_⟩
    · by_cases hij : j = i
      · subst hij
        simp at hj
      · rw [Function.update_of_ne hij]
    · rw [faceDim, faceSpan_eq_hyperplane (i := i) fun j => ?_,
        finrank_direction_hyperplane hd (hf i)]
      by_cases hij : j = i
      · simp [hij]
      · simp [hij, h0 j]
  · by_contra hne
    have h1 := congrFun hij i
    rw [Function.update_self, Function.update_of_ne hne] at h1
    exact h0 i h1.symm
  · obtain ⟨⟨x, rfl⟩, h1, h2⟩ := hσ
    obtain ⟨i, hi⟩ : ∃ i, f i x = 0 := by
      by_contra! h3
      have h4 : faceSpan f (signVector f x) = ⊤ := by
        ext y
        simp only [mem_faceSpan, signVector_eq_zero_iff, AffineSubspace.mem_top, iff_true]
        exact fun i hi => absurd hi (h3 i)
      rw [faceDim, h4, AffineSubspace.direction_top, finrank_top] at h2
      omega
    have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
    have h3 : ∀ j, f j x = 0 → j = i := fun j hj => by
      have key : ∀ k, f k x = 0 → faceSpan f (signVector f x) = hyperplane (f k) := fun k hk => by
        have h4 : faceSpan f (signVector f x) ≤ hyperplane (f k) := fun y hy =>
          mem_hyperplane.2 (mem_faceSpan.1 hy k (signVector_eq_zero_iff.2 hk))
        refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
          ⟨x, faceSet_subset_faceSpan rfl⟩ h4
        refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le h4) ?_
        rw [finrank_direction_hyperplane hd (hf k)]
        exact h2
      exact hinj ((key j hj).symm.trans (key i hi))
    refine ⟨i, Finset.mem_coe.2 (mem_sides.2 ⟨x, hi, fun j hj => ?_⟩), funext fun j => ?_⟩
    · exact h1 j fun h4 => hj (h3 j (signVector_eq_zero_iff.1 h4))
    · by_cases hij : j = i
      · subst hij
        rw [Function.update_self]
        exact (signVector_eq_zero_iff.2 hi).symm
      · rw [Function.update_of_ne hij]
        exact (h1 j fun h4 => hij (h3 j (signVector_eq_zero_iff.1 h4))).symm

/-! ### Common sides of two cells -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Four affine forms on a plane are linearly dependent. -/
private theorem exists_relation (hd : finrank K V = 2) (g : Fin 4 → V →ᵃ[K] K) :
    ∃ a : Fin 4 → K, a ≠ 0 ∧ ∀ x, a 0 * g 0 x + a 1 * g 1 x + a 2 * g 2 x + a 3 * g 3 x = 0 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have e := AffineMap.toConstProdLinearMap (R := K) (V1 := V) (V2 := K) (k := K)
  have : Module.Finite K (V →ᵃ[K] K) := Module.Finite.equiv e.symm
  have h1 : finrank K (V →ᵃ[K] K) = 3 := by
    rw [e.finrank_eq, finrank_prod, finrank_self, Subspace.dual_finrank_eq, hd]
  have h2 : ¬LinearIndependent K g := fun h => by
    have := h.fintype_card_le_finrank
    rw [h1, Fintype.card_fin] at this
    omega
  rw [Fintype.not_linearIndependent_iff] at h2
  obtain ⟨a, ha, i, hi⟩ := h2
  refine ⟨a, fun h => hi (congrFun h i), fun x => ?_⟩
  have h3 := sum_smul_apply Finset.univ a g x
  rw [ha, Fin.sum_univ_four] at h3
  exact h3.symm

/-- Three numbers that are not all zero cannot have pairwise opposite signs. -/
private theorem eq_zero_of_pairs {a b c : K} (h1 : a * b < 0 ∨ a = 0 ∧ b = 0)
    (h2 : b * c < 0 ∨ b = 0 ∧ c = 0) (h3 : a * c < 0 ∨ a = 0 ∧ c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  rcases h1 with h1 | ⟨rfl, rfl⟩
  · rcases h2 with h2 | ⟨rfl, rfl⟩
    · rcases h3 with h3 | ⟨rfl, rfl⟩
      · exfalso
        have h4 := mul_pos_of_neg_of_neg h1 h2
        have h5 : a * b * (b * c) = b ^ 2 * (a * c) := by ring
        rw [h5] at h4
        nlinarith [sq_nonneg b]
      · simp at h1
    · simp at h1
  · rcases h2 with h2 | ⟨-, rfl⟩
    · simp at h2
    · simp

private theorem pair_of_pos {a b p q : K} (hp : 0 < p) (hq : 0 < q) (h : a * p + b * q = 0) :
    a * b < 0 ∨ a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · subst ha
    right
    simpa [hq.ne'] using h
  · left
    have h1 : b * q = -(a * p) := by linear_combination h
    have h2 : a * b * q = -(a ^ 2 * p) := by linear_combination a * h1
    have h3 : 0 < a ^ 2 * p := mul_pos (by positivity) hp
    by_contra! h4
    nlinarith [mul_nonneg h4 hq.le]

private theorem pair_of_pos_neg {a b c p q p' q' : K} (hp : 0 < p) (hq : 0 < q) (hp' : p' < 0)
    (hq' : q' < 0) (h : a * p + b * q + c = 0) (h' : a * p' + b * q' + c = 0) :
    a * b < 0 ∨ a = 0 ∧ b = 0 :=
  pair_of_pos (sub_pos.2 (hp'.trans hp)) (sub_pos.2 (hq'.trans hq))
    (by linear_combination h - h')

/-- Three forms that are positive on two cells separated by a further form `g` cannot contribute
sides to both cells. The points `z i` lie on the line `g = 0`. -/
private theorem not_three_same (hd : finrank K V = 2) {g : V →ᵃ[K] K} (hg : ∃ x, g x ≠ 0)
    {p : Fin 3 → V →ᵃ[K] K} {z : Fin 3 → V} (hz : ∀ i, g (z i) = 0) (h0 : ∀ i, p i (z i) = 0)
    (h1 : ∀ i j, j ≠ i → 0 < p j (z i)) : False := by
  obtain ⟨a, ha, h⟩ := exists_relation hd ![p 0, p 1, p 2, g]
  simp only [Matrix.cons_val] at h
  have h2 := h (z 0)
  have h3 := h (z 1)
  have h4 := h (z 2)
  rw [hz, h0] at h2 h3 h4
  obtain ⟨h5, h6, h7⟩ := eq_zero_of_pairs (a := a 0) (b := a 1) (c := a 2)
    (pair_of_pos (h1 2 0 (by decide)) (h1 2 1 (by decide)) (by linear_combination h4))
    (pair_of_pos (h1 0 1 (by decide)) (h1 0 2 (by decide)) (by linear_combination h2))
    (pair_of_pos (h1 1 0 (by decide)) (h1 1 2 (by decide)) (by linear_combination h3))
  obtain ⟨x, hx⟩ := hg
  have h8 := h x
  rw [h5, h6, h7] at h8
  have h9 : a 3 = 0 := by simpa [hx] using h8
  exact ha (funext fun i => by fin_cases i <;> assumption)

/-- Three forms that are positive on one cell and negative on another one cannot contribute sides to
both cells. -/
private theorem not_three_opposite (hd : finrank K V = 2) {p : Fin 3 → V →ᵃ[K] K}
    {z w : Fin 3 → V} (hz : ∀ i, p i (z i) = 0) (hw : ∀ i, p i (w i) = 0)
    (h1 : ∀ i j, j ≠ i → 0 < p j (z i)) (h2 : ∀ i j, j ≠ i → p j (w i) < 0) : False := by
  obtain ⟨a, ha, h⟩ := exists_relation hd ![p 0, p 1, p 2, AffineMap.const K V 1]
  simp only [Matrix.cons_val, AffineMap.const_apply, mul_one] at h
  have key := fun i => And.intro (h (z i)) (h (w i))
  obtain ⟨k0, k0'⟩ := key 0
  obtain ⟨k1, k1'⟩ := key 1
  obtain ⟨k2, k2'⟩ := key 2
  rw [hz] at k0 k1 k2
  rw [hw] at k0' k1' k2'
  obtain ⟨h5, h6, h7⟩ := eq_zero_of_pairs (a := a 0) (b := a 1) (c := a 2)
    (pair_of_pos_neg (c := a 3) (h1 2 0 (by decide)) (h1 2 1 (by decide)) (h2 2 0 (by decide))
      (h2 2 1 (by decide)) (by linear_combination k2) (by linear_combination k2'))
    (pair_of_pos_neg (c := a 3) (h1 0 1 (by decide)) (h1 0 2 (by decide)) (h2 0 1 (by decide))
      (h2 0 2 (by decide)) (by linear_combination k0) (by linear_combination k0'))
    (pair_of_pos_neg (c := a 3) (h1 1 0 (by decide)) (h1 1 2 (by decide)) (h2 1 0 (by decide))
      (h2 1 2 (by decide)) (by linear_combination k1) (by linear_combination k1'))
  have h9 : a 3 = 0 := by simpa [h5, h6, h7] using h 0
  exact ha (funext fun i => by fin_cases i <;> assumption)

omit [Fintype ι] in
private theorem coe_mul_pos {a : K} {s : SignType} (hs : s ≠ 0) (h : SignType.sign a = s) :
    0 < (s : K) * a := by
  subst h
  rcases lt_or_gt_of_ne (sign_ne_zero.1 hs) with h | h
  · simp [sign_neg h, h]
  · simp [sign_pos h, h]

omit [Fintype ι] in
private theorem coe_mul_neg {a : K} {s t : SignType} (hs : s ≠ 0) (ht : t ≠ 0) (hst : s ≠ t)
    (h : SignType.sign a = t) : (s : K) * a < 0 := by
  subst h
  rcases lt_or_gt_of_ne (sign_ne_zero.1 ht) with h | h
  · rw [sign_neg h] at hst
    have : s = 1 := by revert s; decide
    simp [this, h]
  · rw [sign_pos h] at hst
    have : s = -1 := by revert s; decide
    simp [this, h]

/-- **Two cells of an arrangement of lines have at most four common sides.** At most two of the
common sides separate the two cells, and at most two do not. -/
theorem card_sides_inter_sides_le [DecidableEq ι] (hd : finrank K V = 2) (hτ : τ ∈ regions f)
    (hτ' : τ' ∈ regions f) (hne : τ ≠ τ') : (sides f τ ∩ sides f τ').card ≤ 4 := by
  have h0 := (mem_regions_iff.1 hτ).2
  have h0' := (mem_regions_iff.1 hτ').2
  obtain ⟨e, he⟩ : ∃ e, τ e ≠ τ' e := Function.ne_iff.1 hne
  by_contra! hcard
  rw [← Finset.card_filter_add_card_filter_not (p := fun i => τ i = τ' i)] at hcard
  -- three common sides of the same kind
  have key : ∀ T : Finset ι, 3 ≤ T.card → ∃ q : Fin 3 → ι, Function.Injective q ∧ ∀ k, q k ∈ T :=
    fun T hT => by
      obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := T) (by simpa)
      exact ⟨fun k => q k, Subtype.val_injective.comp q.injective, fun k => (q k).2⟩
  let p : ι → V →ᵃ[K] K := fun i => ((τ i : SignType) : K) • f i
  have hp : ∀ i x, p i x = ((τ i : SignType) : K) * f i x := fun _ _ => rfl
  rcases (show 3 ≤ ((sides f τ ∩ sides f τ').filter fun i => τ i = τ' i).card ∨
      3 ≤ ((sides f τ ∩ sides f τ').filter fun i => ¬τ i = τ' i).card by omega) with h | h
  · obtain ⟨q, hq, hqT⟩ := key _ h
    simp only [Finset.mem_filter, Finset.mem_inter, mem_sides] at hqT
    choose h1 hs using hqT
    choose h1 h2 using h1
    choose z hz hz' using h1
    choose w hw hw' using h2
    have hqe : ∀ k, e ≠ q k := fun k h3 => he (h3 ▸ hs k)
    -- the points on the separating line
    have h4 : ∀ k, ∃ t : K, 0 ≤ t ∧ t ≤ 1 ∧ f e (z k + t • (w k - z k)) = 0 := fun k => by
      have h5 := coe_mul_pos (K := K) (h0 e) (hz' k e (hqe k))
      have h6 := coe_mul_neg (K := K) (h0 e) (h0' e) he (hw' k e (hqe k))
      rw [← hp] at h5 h6
      have h7 : 0 < p e (z k) - p e (w k) := by linarith
      refine ⟨p e (z k) / (p e (z k) - p e (w k)), by positivity,
        (div_le_one h7).2 (by linarith), ?_⟩
      have h8 : p e (z k + (p e (z k) / (p e (z k) - p e (w k))) • (w k - z k)) = 0 := by
        rw [map_add_smul, linear_sub]
        field_simp
        ring
      rw [hp] at h8
      exact (mul_eq_zero.1 h8).resolve_left
        (left_ne_zero_of_mul (coe_mul_pos (K := K) (h0 e) (hz' k e (hqe k))).ne')
    choose t ht ht' hte using h4
    refine not_three_same hd (g := f e) (p := fun k => p (q k))
      (z := fun k => z k + t k • (w k - z k)) ⟨z 0, fun h5 => h0 e ?_⟩ hte (fun k => ?_) ?_
    · rw [← hz' 0 e (hqe 0), h5, sign_zero]
    · rw [hp, map_add_smul, linear_sub, hz, hw]
      simp
    · intro k l hl
      have hl' : q l ≠ q k := hq.ne hl
      have h5 := coe_mul_pos (K := K) (h0 (q l)) (hz' k _ hl')
      have h6 := coe_mul_pos (K := K) (h0 (q l)) ((hw' k _ hl').trans (hs l).symm)
      rw [← hp] at h5 h6
      change 0 < p (q l) _
      rw [map_add_smul, linear_sub]
      rcases (ht k).eq_or_lt with h7 | h7
      · rw [← h7]
        simpa using h5
      · nlinarith [mul_pos h7 h6, mul_nonneg (sub_nonneg.2 (ht' k)) h5.le]
  · obtain ⟨q, hq, hqT⟩ := key _ h
    simp only [Finset.mem_filter, Finset.mem_inter, mem_sides] at hqT
    choose h1 hs using hqT
    choose h1 h2 using h1
    choose z hz hz' using h1
    choose w hw hw' using h2
    refine not_three_opposite hd (p := fun k => p (q k)) (z := z) (w := w)
      (fun k => by rw [hp, hz, mul_zero]) (fun k => by rw [hp, hw, mul_zero]) ?_ ?_
    · intro k l hl
      exact coe_mul_pos (h0 _) (hz' k _ (hq.ne hl))
    · intro k l hl
      exact coe_mul_neg (h0 _) (h0' _) (hs l) (hw' k _ (hq.ne hl))

/-- The relation "the line contributes a side to the cell" contains no rectangle `2 × 5`. -/
theorem rectangleFree_sides (hd : finrank K V = 2) {C : Finset (ι → SignType)}
    (hC : (C : Set (ι → SignType)) ⊆ regions f) :
    RectangleFree (fun τ i => i ∈ sides f τ) C Finset.univ 2 5 := by
  classical
  intro S hS T _ h1 h2 h3
  obtain ⟨τ, τ', hne, rfl⟩ := Finset.card_eq_two.1 h1
  have h4 := card_sides_inter_sides_le hd (hC (hS (Finset.mem_insert_self _ _)))
    (hC (hS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))) hne
  have h5 : T ⊆ sides f τ ∩ sides f τ' := fun i hi =>
    Finset.mem_inter.2 ⟨h3 τ (by simp) i hi, h3 τ' (by simp) i hi⟩
  have := Finset.card_le_card h5
  omega

/-- **The sides of `m` cells** in an arrangement of `n` lines in the plane: there are at most
`2 m √n + n` (J. Matoušek, *Lectures on Discrete Geometry*, Exercise 6.4.3). -/
theorem sum_card_sides_le (hd : finrank K V = 2) {C : Finset (ι → SignType)}
    (hC : (C : Set (ι → SignType)) ⊆ regions f) :
    ((∑ τ ∈ C, (sides f τ).card : ℕ) : ℝ) ≤ 2 * C.card * √(Fintype.card ι) + Fintype.card ι := by
  classical
  have h1 := (rectangleFree_sides hd hC).card_le one_le_two (by norm_num)
  have h2 : (∑ τ ∈ C, (sides f τ).card) =
      (Finset.filter (fun q : (ι → SignType) × ι => q.2 ∈ sides f q.1)
        (C ×ˢ Finset.univ)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp
  rw [h2]
  refine h1.trans (le_of_eq ?_)
  have h3 : ((5 : ℕ) - 1 : ℝ) ^ (1 / (2 : ℕ) : ℝ) = 2 := by
    rw [show ((5 : ℕ) - 1 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul
      (by norm_num)]
    norm_num
  rw [h3, Finset.card_univ, Real.sqrt_eq_rpow]
  norm_num

end Plane

end TopComb.AffineArrangement
