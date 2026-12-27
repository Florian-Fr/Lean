module

public import TopComb.Cuttings.FlagSimplices
public import TopComb.Cuttings.DisjointRefinement

@[expose] public section

/-!
# Bottom-vertex triangulations of the cells of a simple arrangement

Let `f k = 0`, `k ∈ T`, be hyperplanes in general position, let `ℓ` be a generic height, and let `P`
be a bounded closed cell of the arrangement of `T`. Then the simplices of the bottom-vertex
triangulation of `P` are the simplices of `TopComb.Cuttings.IsFlagSimplex` in `P`. This intrinsic
description does not mention the cell, and it is the reason for the locality of the decomposition.

* `cell f T y`: the closed cell that contains `y`.
* `hasUniqueBottoms_cell`: every face of the cell has only one lowest vertex.
* `isBottomVertexSimplex_cell_iff`: **the simplices of the bottom-vertex triangulation of a cell**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  pp. 160–161.
-/

open Module Filter Topology TopComb.Polytopes Convex

namespace TopComb.Cuttings

open AffineArrangement

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : κ → E →ᵃ[ℝ] ℝ}
  {T : Finset κ} {ℓ : E →ₗ[ℝ] ℝ} {y : E} {n : ℕ} {F Q : Set E}

/-- The closed cell of the arrangement of the hyperplanes `f k = 0`, `k ∈ T`, that contains a point
`y` outside of these hyperplanes. -/
def cell (f : κ → E →ᵃ[ℝ] ℝ) (T : Finset κ) (y : E) : Set E :=
  {x | ∀ k ∈ T, 0 ≤ f k y * f k x}

theorem self_mem_cell : y ∈ cell f T y := fun _ _ => mul_self_nonneg _

theorem cell_eq : cell f T y = {x | ∀ k : T, 0 ≤ (f k y • f k.1) x} := by
  ext x
  simp [cell]

variable [FiniteDimensional ℝ E]

theorem isPolytope_cell (hb : Bornology.IsBounded (cell f T y)) : IsPolytope (cell f T y) := by
  rw [cell_eq] at hb ⊢
  exact isPolytope_setOf_nonneg _ hb

/-- The point `y` is an interior point of its cell. -/
theorem mem_interior_cell (hy : ∀ k ∈ T, f k y ≠ 0) : y ∈ interior (cell f T y) := by
  rw [mem_interior_iff_mem_nhds]
  have h : ∀ᶠ x in 𝓝 y, ∀ k ∈ T, 0 ≤ f k y * f k x := by
    refine (eventually_all_finset T).2 fun k hk => ?_
    have h1 : Continuous fun x => f k y * f k x :=
      continuous_const.mul (f k).continuous_of_finiteDimensional
    exact ((h1.tendsto y).eventually_const_lt (mul_self_pos.2 (hy k hk))).mono fun _ => le_of_lt
  exact h

theorem affineDim_cell (hy : ∀ k ∈ T, f k y ≠ 0) : affineDim (cell f T y) = finrank ℝ E := by
  have hi : (interior (cell f T y)).Nonempty := ⟨y, mem_interior_cell hy⟩
  refine (affineSpan_eq_top_iff (hi.mono interior_subset)).1 ?_
  exact affineSpan_eq_top_of_nonempty_interior (hi.mono (interior_mono (subset_convexHull ℝ _)))

/-- The points of a cell in some of its hyperplanes form a face. -/
theorem isFace_sep_cell (hy : ∀ k ∈ T, f k y ≠ 0) (c : κ → Prop) :
    IsFace (cell f T y) {x ∈ cell f T y | ∀ k ∈ T, c k → f k x = 0} := by
  classical
  let G : E →ᵃ[ℝ] ℝ := -∑ k ∈ T.filter c, f k y • f k
  let g : E →ᴬ[ℝ] ℝ := ⟨G, G.continuous_of_finiteDimensional⟩
  have hg : ∀ x, g x = -∑ k ∈ T.filter c, f k y * f k x := fun x => by
    change G x = _
    have h : ∀ s : Finset κ, (∑ k ∈ s, f k y • f k) x = ∑ k ∈ s, f k y * f k x := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    rw [← h]
    rfl
  have h0 : ∀ x ∈ cell f T y, ∀ k ∈ T.filter c, 0 ≤ f k y * f k x := fun x hx k hk =>
    hx k (Finset.mem_filter.1 hk).1
  convert isFace_setOf_eq_zero (P := cell f T y) g fun x hx => ?_ using 1
  · ext x
    refine and_congr_right fun hx => ?_
    rw [hg, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (h0 x hx)]
    simp only [Finset.mem_filter, and_imp, mul_eq_zero]
    exact forall₃_congr fun k hk _ => (or_iff_right (hy k hk)).symm
  · rw [hg, neg_nonpos]
    exact Finset.sum_nonneg (h0 x hx)

/-- A nonempty face of a cell contains the points of the cell that lie in all hyperplanes that
contain the face. -/
theorem mem_of_isFace_cell (hy : ∀ k ∈ T, f k y ≠ 0) (hF : IsFace (cell f T y) F)
    (hne : F.Nonempty) {z : E} (hz : z ∈ cell f T y)
    (h : ∀ k ∈ T, (∀ x ∈ F, f k x = 0) → f k z = 0) : z ∈ F := by
  let g : T → E →ᴬ[ℝ] ℝ := fun k =>
    ⟨-(f k y • f k.1), (-(f k y • f k.1)).continuous_of_finiteDimensional⟩
  have hg : ∀ k x, g k x = -(f k y * f k x) := fun k x => rfl
  have h1 : cell f T y = {x | ∀ k, g k x ≤ 0} := by
    ext x
    simp [hg, cell]
  rw [isFace_eq_inter_tight_defining g h1 hF hne]
  refine ⟨hz, fun k hk => ?_⟩
  rw [hg, h k k.2 fun x hx => ?_, mul_zero, neg_zero]
  have h2 := hk x hx
  rw [hg, neg_eq_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_left (hy k k.2)

/-- **The lowest point of a face of a cell is unique.** -/
theorem eq_of_isLowest (hf : IsGeneralPosition f) (hl : IsGenericHeight f ℓ)
    (hy : ∀ k ∈ T, f k y ≠ 0) (hP : IsPolytope (cell f T y)) (hF : IsFace (cell f T y) F) {p q : E}
    (hp : p ∈ F) (hq : q ∈ F) (hp' : ∀ x ∈ F, ℓ p ≤ ℓ x) (hq' : ∀ x ∈ F, ℓ q ≤ ℓ x) : p = q := by
  classical
  let m : E := midpoint ℝ p q
  have hm : m ∈ F := (hP.of_isFace hF).convex.midpoint_mem hp hq
  have hℓ : ℓ m = ℓ p := by
    have h1 : ℓ q = ℓ p := le_antisymm (hq' p hp) (hp' q hq)
    simp only [m, midpoint_eq_smul_add, map_smul, map_add, h1, smul_eq_mul, invOf_eq_inv]
    ring
  have hfm : ∀ k, f k m = (f k p + f k q) / 2 := fun k => by
    rw [(f k).map_midpoint, midpoint_eq_smul_add, smul_eq_mul]
    simp only [invOf_eq_inv]
    ring
  have h0 : ∀ k ∈ T, f k m = 0 → f k p = 0 ∧ f k q = 0 := fun k hk h => by
    have h1 := hF.subset hp k hk
    have h2 := hF.subset hq k hk
    have h3 : f k p + f k q = 0 := by
      rw [hfm] at h
      linarith
    have h4 : f k y * f k p + f k y * f k q = 0 := by rw [← mul_add, h3, mul_zero]
    have h5 : f k y * f k p = 0 := by linarith
    have h6 := (mul_eq_zero.1 h5).resolve_left (hy k hk)
    exact ⟨h6, by linarith⟩
  by_cases hc : (T.filter fun k => f k m = 0).card < finrank ℝ E
  · exfalso
    obtain ⟨u, hu, hneg⟩ : ∃ u, (∀ k ∈ T.filter fun k => f k m = 0, (f k).linear u = 0) ∧
        ℓ u < 0 := by
      obtain ⟨u, hu, hℓ⟩ := hl _ hc
      rcases lt_or_gt_of_ne hℓ with h1 | h1
      · exact ⟨u, hu, h1⟩
      · exact ⟨-u, fun k hk => by rw [map_neg, hu k hk, neg_zero], by simpa using h1⟩
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k ∈ T, 0 ≤ f k y * f k (m + t • u) := by
      refine (eventually_all_finset T).2 fun k hk => ?_
      by_cases h1 : f k m = 0
      · refine .of_forall fun t => ?_
        rw [map_add_smul, h1, hu k (Finset.mem_filter.2 ⟨hk, h1⟩), mul_zero, add_zero, mul_zero]
      · have h4 : 0 < f k y * f k m :=
          (hF.subset hm k hk).lt_of_ne' (mul_ne_zero (hy k hk) h1)
        have h5 : Tendsto (fun t : ℝ => f k y * f k (m + t • u)) (𝓝 0) (𝓝 (f k y * f k m)) := by
          simp only [map_add_smul]
          have h6 : Continuous fun t : ℝ => f k y * (f k m + t * (f k).linear u) := by fun_prop
          simpa using h6.tendsto 0
        exact ((h5.mono_left nhdsWithin_le_nhds).eventually_const_lt h4).mono fun _ => le_of_lt
    obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht0
    have h1 : m + t • u ∈ F := mem_of_isFace_cell hy hF ⟨p, hp⟩ ht fun k hk h => by
      rw [map_add_smul, h m hm, hu k (Finset.mem_filter.2 ⟨hk, h m hm⟩), mul_zero, add_zero]
    have h2 := hp' _ h1
    rw [map_add, map_smul, smul_eq_mul, hℓ] at h2
    nlinarith
  · -- the hyperplanes through the midpoint determine a point
    let f' : T → E →ᵃ[ℝ] ℝ := f ∘ Subtype.val
    have hf' : IsGeneralPosition f' := hf.comp_injective Subtype.val_injective
    have h1 : (zeroIndices f' m).card = finrank ℝ E := by
      refine le_antisymm (hf'.card_le mem_flat_zeroIndices) ((not_lt.1 hc).trans ?_)
      rw [← Finset.card_map (Function.Embedding.subtype (· ∈ T))]
      refine Finset.card_le_card fun k hk => ?_
      obtain ⟨hk, h2⟩ := Finset.mem_filter.1 hk
      exact Finset.mem_map.2 ⟨⟨k, hk⟩, mem_zeroIndices.2 h2, rfl⟩
    exact (hf'.eq_of_zeroIndices h1 fun k hk => (h0 k k.2 hk).1).symm.trans
      (hf'.eq_of_zeroIndices h1 fun k hk => (h0 k k.2 hk).2)

omit [FiniteDimensional ℝ E] in
/-- The lowest vertex of a polytope is a lowest point. -/
theorem apply_le_of_isBottomVertex {r : E →ₗ[ℝ] ℝ} (hP : IsPolytope F) {v : E}
    (h : IsBottomVertex r F v) {x : E} (hx : x ∈ F) : r v ≤ r x := by
  rw [hP.convexHull_extremePoints] at hx
  exact convexHull_min (fun u hu => h.2 u hu) (convex_halfSpace_ge r.isLinear _) hx

/-- Every face of a cell has only one lowest vertex. -/
theorem hasUniqueBottoms_cell (hf : IsGeneralPosition f) (hl : IsGenericHeight f ℓ)
    (hy : ∀ k ∈ T, f k y ≠ 0) (hP : IsPolytope (cell f T y)) :
    HasUniqueBottoms ℓ (cell f T y) := fun _ hF _ _ hv hw =>
  eq_of_isLowest hf hl hy hP hF (extremePoints_subset hv.1) (extremePoints_subset hw.1)
    (fun _ => apply_le_of_isBottomVertex (hP.of_isFace hF) hv)
    (fun _ => apply_le_of_isBottomVertex (hP.of_isFace hF) hw)

omit [FiniteDimensional ℝ E] in
/-- A strict minimum of a linear form is a vertex. -/
theorem isBottomVertex_of_lt {r : E →ₗ[ℝ] ℝ} {v : E} (hv : v ∈ F)
    (h : ∀ x ∈ F, x ≠ v → r v < r x) : IsBottomVertex r F v := by
  refine ⟨?_, fun u hu => ?_⟩
  · rw [mem_extremePoints]
    refine ⟨hv, fun a ha b hb hab => ?_⟩
    by_contra hne
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hab
    have h1 : ∀ x ∈ F, r (s • a + t • b) ≤ r x := fun x hx => by
      by_cases hx' : x = s • a + t • b
      · rw [hx']
      · exact (h x hx hx').le
    have h2 : r (s • a + t • b) = s * r a + t * r b := by simp
    have h3 := h1 a ha
    have h4 := h1 b hb
    have h5 : s * r (s • a + t • b) + t * r (s • a + t • b) = r (s • a + t • b) := by
      rw [← add_mul, hst, one_mul]
    rw [not_and_or] at hne
    rcases hne with hne | hne
    · have h6 := h a ha hne
      linarith [mul_lt_mul_of_pos_left h6 hs, mul_le_mul_of_nonneg_left h4 ht.le]
    · have h6 := h b hb hne
      linarith [mul_lt_mul_of_pos_left h6 ht, mul_le_mul_of_nonneg_left h3 hs.le]
  · by_cases hu' : u = v
    · rw [hu']
    · exact (h u (extremePoints_subset hu) hu').le

/-! ### The two descriptions -/

/-- From the bottom-vertex triangulation of a face of the cell to flags. -/
private theorem flag_of_isBottomVertexSimplex (hf : IsGeneralPosition f) (hl : IsGenericHeight f ℓ)
    (hy : ∀ k ∈ T, f k y ≠ 0) (hP : IsPolytope (cell f T y)) (hQ : IsFace (cell f T y) Q)
    {v : Fin (n + 1) → E} (hv : IsBottomVertexSimplex ℓ n Q v) :
    (∀ i : Fin n, ∃ k ∈ T, (∀ j ≤ i.castSucc, f k (v j) = 0) ∧ f k (v i.succ) ≠ 0) ∧
      ∀ i, ∀ x ∈ cell f T y, (∀ k ∈ T, (∀ j ≤ i, f k (v j) = 0) → f k x = 0) → x ≠ v i →
        ℓ (v i) < ℓ x := by
  induction n generalizing Q with
  | zero =>
    refine ⟨fun i => i.elim0, fun i x hx h hne => ?_⟩
    have h1 : i = Fin.last 0 := Fin.ext (by omega)
    subst h1
    refine absurd ?_ hne
    have h2 : Q = {v 0} := hv
    have h3 : x ∈ Q := mem_of_isFace_cell hy hQ (by rw [h2]; exact Set.singleton_nonempty _) hx
      fun k hk h4 => h k hk fun j _ => h4 _ (hv.mem_self j)
    rw [h2] at h3
    exact h3
  | succ n ih =>
    have hdim := hv.affineDim_eq
    have hind := hv.affineIndependent
    have hmem := hv.mem_self
    have hQP := hP.of_isFace hQ
    obtain ⟨hb, F, hF, hvF, hw⟩ := hv
    have hFP := IsFace.trans hP hQ hF.1
    obtain ⟨h1, h2⟩ := ih hFP hw
    refine ⟨fun i => Fin.lastCases ?_ (fun i => ?_) i, fun i => Fin.lastCases ?_ (fun i => ?_) i⟩
    · by_contra! hcon
      refine hvF (mem_of_isFace_cell hy hFP hF.2.1 (hQ.subset (hmem _)) fun k hk h => ?_)
      have h3 := hcon k hk fun j hj => ?_
      · rwa [Fin.succ_last] at h3
      · obtain ⟨j', rfl⟩ : ∃ j', j = Fin.castSucc j' :=
          ⟨j.castPred (hj.trans_lt (Fin.castSucc_lt_last _)).ne, (Fin.castSucc_castPred _ _).symm⟩
        exact h _ (hw.mem_self j')
    · obtain ⟨k, hk, h3, h4⟩ := h1 i
      refine ⟨k, hk, fun j hj => ?_, h4⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = Fin.castSucc j' :=
        ⟨j.castPred (hj.trans_lt (Fin.castSucc_lt_last _)).ne, (Fin.castSucc_castPred _ _).symm⟩
      exact h3 j' (Fin.castSucc_le_castSucc_iff.1 hj)
    · intro x hx h hne
      -- the points span the affine hull of the face
      have hspan : affineSpan ℝ (Set.range v) = affineSpan ℝ Q := by
        have hsub : Set.range v ⊆ Q := Set.range_subset_iff.2 hmem
        refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
          ((affineSpan_nonempty ℝ).2 (Set.range_nonempty v)) (affineSpan_mono ℝ hsub)
        refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le
          (affineSpan_mono ℝ hsub)) ?_
        rw [direction_affineSpan, direction_affineSpan,
          hind.finrank_vectorSpan (Fintype.card_fin _)]
        exact hdim.symm
      have hxQ : x ∈ Q := mem_of_isFace_cell hy hQ ⟨_, hmem 0⟩ hx fun k hk h4 =>
        h k hk fun j _ => h4 _ (hmem j)
      refine (apply_le_of_isBottomVertex hQP hb hxQ).lt_of_ne fun h5 => hne ?_
      refine eq_of_isLowest hf hl hy hP hQ hxQ (hmem _) (fun z hz => ?_)
        fun z hz => apply_le_of_isBottomVertex hQP hb hz
      rw [← h5]
      exact apply_le_of_isBottomVertex hQP hb hz
    · intro x hx h hne
      refine h2 i x hx (fun k hk h3 => h k hk fun j hj => ?_) hne
      obtain ⟨j', rfl⟩ : ∃ j', j = Fin.castSucc j' :=
        ⟨j.castPred (hj.trans_lt (Fin.castSucc_lt_last _)).ne, (Fin.castSucc_castPred _ _).symm⟩
      exact h3 j' (Fin.castSucc_le_castSucc_iff.1 hj)

/-- From flags to the bottom-vertex triangulation of a face of the cell. -/
private theorem isBottomVertexSimplex_of_flag (hy : ∀ k ∈ T, f k y ≠ 0)
    (hP : IsPolytope (cell f T y)) (hQd : affineDim Q = n) {v : Fin (n + 1) → E}
    (hmem : ∀ i, v i ∈ cell f T y)
    (hQ : Q = {x ∈ cell f T y | ∀ k ∈ T, (∀ j, f k (v j) = 0) → f k x = 0})
    (hind : AffineIndependent ℝ v)
    (h1 : ∀ i : Fin n, ∃ k ∈ T, (∀ j ≤ i.castSucc, f k (v j) = 0) ∧ f k (v i.succ) ≠ 0)
    (h2 : ∀ i, ∀ x ∈ cell f T y, (∀ k ∈ T, (∀ j ≤ i, f k (v j) = 0) → f k x = 0) → x ≠ v i →
        ℓ (v i) < ℓ x) : IsBottomVertexSimplex ℓ n Q v := by
  have hvQ : ∀ i, v i ∈ Q := fun i => by
    rw [hQ]
    exact ⟨hmem i, fun k _ h => h i⟩
  have hQf : IsFace (cell f T y) Q := hQ ▸ isFace_sep_cell hy _
  induction n generalizing Q with
  | zero => exact (affineDim_eq_zero_iff_subsingleton.1 hQd).eq_singleton_of_mem (hvQ 0)
  | succ n ih =>
    refine ⟨isBottomVertex_of_lt (hvQ _) fun x hx hne => ?_, ?_⟩
    · rw [hQ] at hx
      exact h2 _ x hx.1 (fun k hk h => hx.2 k hk fun j => h j (Fin.le_last j)) hne
    let F : Set E := {x ∈ cell f T y | ∀ k ∈ T, (∀ j, f k (Fin.init v j) = 0) → f k x = 0}
    have hF : IsFace (cell f T y) F := isFace_sep_cell hy _
    have hFQ : F ⊆ Q := fun x hx => by
      rw [hQ]
      exact ⟨hx.1, fun k hk h => hx.2 k hk fun j => h _⟩
    have hinit : ∀ j, Fin.init v j ∈ F := fun j => ⟨hmem _, fun k _ h => h j⟩
    have hvF : v (Fin.last (n + 1)) ∉ F := fun h => by
      obtain ⟨k, hk, h3, h4⟩ := h1 (Fin.last n)
      rw [Fin.succ_last] at h4
      exact h4 (h.2 k hk fun j => h3 _ (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j)))
    have hind' : AffineIndependent ℝ (Fin.init v) :=
      hind.comp_embedding (Fin.castSuccEmb (n := n + 1))
    have hd1 : n ≤ affineDim F := by
      have h3 := affineDim_mono (E := E) (Set.range_subset_iff.2 hinit)
      refine le_trans (le_of_eq ?_) h3
      exact (hind'.finrank_vectorSpan (Fintype.card_fin _)).symm
    have hFQ' : IsFace Q F := isFace_of_subset hF hQf hFQ
    have hne : F ≠ Q := fun h => hvF (h ▸ hvQ _)
    have hd2 := affineDim_lt_of_isFace_ne (hP.of_isFace hQf).convex hFQ' ⟨_, hinit 0⟩ hne
    have hdF : affineDim F = n := by omega
    refine ⟨F, ⟨hFQ', ⟨_, hinit 0⟩, hne, by omega⟩, hvF, ih hdF (fun i => hmem _) rfl hind'
      (fun i => ?_) (fun i x hx h => ?_) hinit hF⟩
    · obtain ⟨k, hk, h3, h4⟩ := h1 i.castSucc
      exact ⟨k, hk, fun j hj => h3 _ (Fin.castSucc_le_castSucc_iff.2 hj), h4⟩
    · refine h2 i.castSucc x hx fun k hk h3 => h k hk fun j hj => ?_
      exact h3 _ (Fin.castSucc_le_castSucc_iff.2 hj)

/-- **The bottom-vertex triangulation of a cell of a simple arrangement** consists of the flags of
`IsFlagSimplex` in the cell. -/
theorem isBottomVertexSimplex_cell_iff (hf : IsGeneralPosition f) (hl : IsGenericHeight f ℓ)
    (hy : ∀ k ∈ T, f k y ≠ 0) (hb : Bornology.IsBounded (cell f T y))
    {v : Fin (finrank ℝ E + 1) → E} :
    IsBottomVertexSimplex ℓ (finrank ℝ E) (cell f T y) v ↔
      IsFlagSimplex f T ℓ v ∧ ∀ i, v i ∈ cell f T y := by
  have hP := isPolytope_cell hb
  -- products of two numbers with the sign of a third number
  have aux : ∀ a b c : ℝ, a ≠ 0 → 0 ≤ a * b → 0 ≤ a * c → 0 ≤ b * c := by
    intro a b c ha hb hc
    rcases lt_or_gt_of_ne ha with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by nlinarith)
    · exact mul_nonneg ((mul_nonneg_iff_of_pos_left h).1 hb) ((mul_nonneg_iff_of_pos_left h).1 hc)
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := flag_of_isBottomVertexSimplex hf hl hy hP (isFace_self _) h
    refine ⟨⟨fun k hk i j => aux _ _ _ (hy k hk) (h.mem_self i k hk) (h.mem_self j k hk), h1,
      fun i x hx h3 hne => ?_⟩, h.mem_self⟩
    refine h2 i x (fun k hk => ?_) h3 hne
    -- some point `v j` lies outside of the hyperplane
    obtain ⟨j, hj⟩ : ∃ j, f k (h.affineIndependent |> basisOfIndependent <| j) ≠ 0 := by
      by_contra! hcon
      refine hy k hk ?_
      have h4 : (⊤ : AffineSubspace ℝ E) ≤ hyperplane (f k) := by
        rw [← (basisOfIndependent h.affineIndependent).tot, affineSpan_le]
        rintro _ ⟨j, rfl⟩
        exact mem_hyperplane.2 (hcon j)
      exact mem_hyperplane.1 (h4 (AffineSubspace.mem_top ℝ E y))
    have hj : f k (v j) ≠ 0 := hj
    refine aux _ _ _ hj ?_ (hx k hk j)
    rw [mul_comm]
    exact h.mem_self j k hk
  · rintro ⟨h, hmem⟩
    refine isBottomVertexSimplex_of_flag hy hP (affineDim_cell hy) hmem ?_ h.affineIndependent
      h.drop fun i x hx => h.lowest i x fun k hk j => aux _ _ _ (hy k hk) (hmem j k hk) (hx k hk)
    refine Set.Subset.antisymm (fun x hx => ⟨hx, fun k hk h3 => ?_⟩) (Set.sep_subset _ _)
    have h4 : (⊤ : AffineSubspace ℝ E) ≤ hyperplane (f k) := by
      rw [← (basisOfIndependent h.affineIndependent).tot, affineSpan_le]
      rintro _ ⟨j, rfl⟩
      exact mem_hyperplane.2 (h3 j)
    exact mem_hyperplane.1 (h4 (AffineSubspace.mem_top ℝ E x))

end TopComb.Cuttings
