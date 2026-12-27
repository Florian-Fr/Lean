module

public import TopComb.Cuttings.CellTriangulations
public import TopComb.Arrangement.FaceCounts.Perturbation

@[expose] public section

/-!
# The bottom-vertex triangulation as a decomposition scheme

Let `Y = {x | ∀ b, 0 ≤ W b x}` be a bounded polyhedron in a space of dimension `d`, and let `h a`,
`a ∈ α`, be affine forms, such that all forms `h a` and `W b` together are in general position, and
let `ℓ` be a generic height. For a set `S` of the hyperplanes `h a = 0` the cells of the arrangement
of `S` in `Y` are divided into simplices by their bottom-vertex triangulations. This is a
decomposition scheme in the sense of `TopComb.RegionScheme`: the defining set of a simplex consists
of the hyperplanes through its vertices, and the conflict list of the hyperplanes that meet the
interior.

## Main definitions

* `bottomVertexScheme h W hf hl`: the scheme.

## Main results

* `definedByAtMost_bottomVertexScheme`: (C0), **at most `d (d + 3) / 2` hyperplanes contain a vertex
  of a simplex**.
* (C1) and (C2) are the axioms of a scheme.
* `sizeAtMost_bottomVertexScheme`: (C3), **the number of simplices is `O(|S| ^ d + 1)`**.
* `subset_iUnion_bottomVertexScheme`, `pairwiseDisjoint_bottomVertexScheme`: the simplices cover `Y`
  and have disjoint interiors.
* `mem_bottomVertexScheme_iff_exists_cell`: the simplices for `S` are those of the bottom-vertex
  triangulations of the cells of the arrangement of `S` in `Y`.
* `mem_conflict_bottomVertexScheme_iff`: the conflict list consists of the hyperplanes that meet the
  interior.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  pp. 160–161.
* B. Chazelle, J. Friedman, *A deterministic view of random sampling and its use in geometry*,
  Combinatorica 10 (1990).
-/

noncomputable section

open Module Filter Topology TopComb.Polytopes Convex

namespace TopComb.Cuttings

open AffineArrangement

section Generic

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : κ → E →ᵃ[ℝ] ℝ}

/-- Every nonempty open set contains a point outside of finitely many hyperplanes. -/
theorem exists_mem_isOpen_forall_ne_zero (s : Finset κ) (h : ∀ k ∈ s, ∃ x, f k x ≠ 0) {U : Set E}
    (hU : IsOpen U) {x : E} (hx : x ∈ U) : ∃ y ∈ U, ∀ k ∈ s, f k y ≠ 0 := by
  obtain ⟨y, -, hy⟩ := exists_mem_forall_ne_zero (f := f) (AffineSubspace.mem_top ℝ E x) s
    fun k hk hle => by
      obtain ⟨z, hz⟩ := h k hk
      exact hz (mem_hyperplane.1 (hle (AffineSubspace.mem_top ℝ E z)))
  have hc : Continuous fun t : ℝ => x + t • (y - x) := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (y - x) ∈ U := by
    refine nhdsWithin_le_nhds (hc.tendsto 0 |>.eventually_mem ?_)
    simpa using hU.mem_nhds hx
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    nhdsWithin_le_nhds (eventually_le_nhds one_pos)
  obtain ⟨t, ⟨ht, ht1⟩, ht0⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  refine ⟨_, ht, fun k hk => ?_⟩
  obtain ⟨h3, h4⟩ := hy k hk
  rw [map_add_smul, linear_sub,
    show f k x + t * (f k y - f k x) = (1 - t) * f k x + t * f k y by ring]
  by_cases h0 : f k x = 0
  · rw [h0, mul_zero, zero_add]
    exact mul_ne_zero ht0.ne' h3
  · have h5 := h4 h0
    rcases lt_or_gt_of_ne h0 with h6 | h6
    · rw [sign_neg h6, sign_eq_neg_one_iff] at h5
      nlinarith [mul_neg_of_pos_of_neg ht0 h5]
    · rw [sign_pos h6, sign_eq_one_iff] at h5
      nlinarith [mul_pos ht0 h5]

/-- In general position no form vanishes everywhere. -/
theorem exists_ne_zero_of_isGeneralPosition (hf : IsGeneralPosition f)
    (k : κ) : ∃ x, f k x ≠ 0 := by
  by_contra! h
  have h1 : (0 : E) ∈ flat f ⊤ {k} := mem_flat.2 ⟨AffineSubspace.mem_top ℝ E _, by simp [h]⟩
  have h2 := hf.card_le h1
  have h3 := ((hf {k}).1 h2).2
  have h4 : flat f ⊤ {k} = ⊤ := by
    ext x
    simp [mem_flat, h, AffineSubspace.mem_top]
  rw [h4, AffineSubspace.direction_top, finrank_top, Finset.card_singleton] at h3
  omega

/-- The value of an affine form in barycentric coordinates. -/
theorem apply_eq_sum_coord {ι : Type*} [Fintype ι] (g : E →ᵃ[ℝ] ℝ) (v : AffineBasis ι ℝ E) (x : E) :
    g x = ∑ i, v.coord i x * g (v i) := by
  have h1 := v.sum_coord_apply_eq_one x
  conv_lhs => rw [← v.affineCombination_coord_eq_self x]
  rw [Finset.map_affineCombination _ _ _ h1,
    Finset.affineCombination_eq_linear_combination _ _ _ h1]
  simp

/-- A hyperplane that meets the interior of a simplex separates two vertices. -/
theorem exists_neg_pos_of_mem_interior {ι : Type*} [Fintype ι] {g : E →ᵃ[ℝ] ℝ}
    (hg : ∃ x, g x ≠ 0) {v : AffineBasis ι ℝ E} {x : E} (hx0 : g x = 0)
    (hx : x ∈ interior (convexHull ℝ (Set.range v))) : ∃ i j, g (v i) < 0 ∧ 0 < g (v j) := by
  rw [v.interior_convexHull] at hx
  have h1 := apply_eq_sum_coord g v x
  rw [hx0] at h1
  by_contra! hcon
  -- otherwise the hyperplane contains all vertices
  have h0 : ∀ i, g (v i) = 0 := by
    by_contra! hne
    obtain ⟨i, hi⟩ := hne
    rcases lt_or_gt_of_ne hi with h2 | h2
    · refine absurd h1.symm (ne_of_lt (Finset.sum_neg' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩))
      · exact mul_nonpos_of_nonneg_of_nonpos (hx j).le (hcon i j h2)
      · exact mul_neg_of_pos_of_neg (hx i) h2
    · refine absurd h1.symm (ne_of_gt (Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩))
      · exact mul_nonneg (hx j).le (not_lt.1 fun h3 => absurd (hcon j i h3) (not_le.2 h2))
      · exact mul_pos (hx i) h2
  obtain ⟨z, hz⟩ := hg
  refine hz ?_
  rw [apply_eq_sum_coord g v z]
  exact Finset.sum_eq_zero fun i _ => by rw [h0 i, mul_zero]

end Generic

section Count

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype κ]
  {f : κ → E →ᵃ[ℝ] ℝ} {ℓ : E →ₗ[ℝ] ℝ}

/-- A simplex is determined by `d` hyperplanes and `d` signs. -/
private theorem exists_injective (hf : IsGeneralPosition f) (hl : IsGenericHeight f ℓ)
    (T : Finset κ) : ∃ q : {v : Fin (finrank ℝ E + 1) → E | IsFlagSimplex f T ℓ v} →
      Fin (finrank ℝ E) → T × Bool, Function.Injective q := by
  have h1 : ∀ v : {v : Fin (finrank ℝ E + 1) → E | IsFlagSimplex f T ℓ v},
      ∃ q : Fin (finrank ℝ E) → T × Bool, (∀ i, ∀ j ≤ i.castSucc, f (q i).1 (v.1 j) = 0) ∧
        ∀ i, f (q i).1 (v.1 i.succ) ≠ 0 ∧ ((q i).2 = true ↔ 0 < f (q i).1 (v.1 i.succ)) := by
    intro v
    choose K hK h1 h2 using v.2.drop
    exact ⟨fun i => (⟨K i, hK i⟩, decide (0 < f (K i) (v.1 i.succ))), h1, fun i => ⟨h2 i, by simp⟩⟩
  choose q hq1 hq2 using h1
  refine ⟨q, fun v w h => Subtype.ext ?_⟩
  refine v.2.eq_of_forall hf hl rfl w.2 (K := fun i => (q v i).1) (hq1 v) (h ▸ hq1 w) fun i => ?_
  obtain ⟨h3, h4⟩ := hq2 v i
  obtain ⟨h5, h6⟩ := hq2 w i
  rw [← h] at h5 h6
  rcases lt_or_gt_of_ne h3 with h7 | h7
  · refine mul_pos_of_neg_of_neg h7 (lt_of_le_of_ne (not_lt.1 fun h8 => ?_) h5)
    exact lt_asymm h7 (h4.1 (h6.2 h8))
  · exact mul_pos h7 (h6.1 (h4.2 h7))

theorem finite_isFlagSimplex (hf : IsGeneralPosition f) (hl : IsGenericHeight f ℓ)
    (T : Finset κ) : {v : Fin (finrank ℝ E + 1) → E | IsFlagSimplex f T ℓ v}.Finite := by
  obtain ⟨q, hq⟩ := exists_injective hf hl T
  exact Finite.of_injective q hq

/-- **The number of simplices** in the arrangement of `T` is at most `(2 |T|) ^ d`. -/
theorem ncard_isFlagSimplex_le (hf : IsGeneralPosition f) (hl : IsGenericHeight f ℓ)
    (T : Finset κ) : {v : Fin (finrank ℝ E + 1) → E | IsFlagSimplex f T ℓ v}.ncard ≤
      (T.card * 2) ^ finrank ℝ E := by
  obtain ⟨q, hq⟩ := exists_injective hf hl T
  refine (Nat.card_le_card_of_injective q hq).trans (le_of_eq ?_)
  simp

end Count

section Scheme

variable {E α β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype α] [Fintype β] (h : α → E →ᵃ[ℝ] ℝ) (W : β → E →ᵃ[ℝ] ℝ) {ℓ : E →ₗ[ℝ] ℝ}

/-- The simplices of the bottom-vertex triangulations of the cells of the arrangement of `S` in the
polyhedron `{x | ∀ b, 0 ≤ W b x}`. -/
def bottomVertexRegions (ℓ : E →ₗ[ℝ] ℝ) (S : Finset α) :
    Set (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E) :=
  {v | IsFlagSimplex (Sum.elim h W) (S.disjSum Finset.univ) ℓ v ∧ ∀ b i, 0 ≤ W b (v i)}

variable {h W}

theorem finite_bottomVertexRegions (hf : IsGeneralPosition (Sum.elim h W))
    (hl : IsGenericHeight (Sum.elim h W) ℓ) (S : Finset α) :
    (bottomVertexRegions h W ℓ S).Finite :=
  ((finite_isFlagSimplex hf hl _).preimage DFunLike.coe_injective.injOn).subset fun _ hv => hv.1

variable (h W) in
open scoped Classical in
/-- **The bottom-vertex triangulations of the cells as a decomposition scheme.** The defining set of
a simplex consists of the hyperplanes through its vertices, and the conflict list of the hyperplanes
that separate two vertices. -/
def bottomVertexScheme (hf : IsGeneralPosition (Sum.elim h W))
    (hl : IsGenericHeight (Sum.elim h W) ℓ) :
    RegionScheme α (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E) where
  regions S := (finite_bottomVertexRegions hf hl S).toFinset
  defining v := {a | ∃ i, h a (v i) = 0}
  conflict v := {a | ∃ i j, h a (v i) < 0 ∧ 0 < h a (v j)}
  defining_subset {S v} hv a ha := by
    obtain ⟨i, hi⟩ := Finset.mem_filter_univ a |>.1 ha
    have hv := (Set.Finite.mem_toFinset _).1 hv
    simpa using hv.1.mem_of_eq_zero hf hl (k := Sum.inl a) hi
  disjoint_conflict {S v} hv := by
    have hv := (Set.Finite.mem_toFinset _).1 hv
    refine Finset.disjoint_left.2 fun a ha haS => ?_
    obtain ⟨i, j, h1, h2⟩ := Finset.mem_filter_univ a |>.1 ha
    exact absurd (hv.1.sameSide (Sum.inl a) (by simpa using haS) i j)
      (not_le.2 (mul_neg_of_neg_of_pos h1 h2))
  mem_regions {S S' v} hv h1 h2 := by
    have hv := (Set.Finite.mem_toFinset _).1 hv
    refine (Set.Finite.mem_toFinset _).2 ⟨hv.1.of_forall_mem ?_ ?_, hv.2⟩
    · rintro (a | b) hk i hi
      · simpa using h1 (Finset.mem_filter_univ a |>.2 ⟨i, hi⟩)
      · simp
    · rintro (a | b) hk i j
      · have ha : a ∉ _ := fun h3 => Finset.disjoint_left.1 h2 h3 (by simpa using hk)
        rw [Finset.mem_filter_univ] at ha
        push Not at ha
        rcases lt_trichotomy (h a (v i)) 0 with h3 | h3 | h3
        · exact mul_nonneg_of_nonpos_of_nonpos h3.le (ha i j h3)
        · simp [h3]
        · refine mul_nonneg h3.le (not_lt.1 fun h4 => ?_)
          exact absurd (ha j i h4) (not_le.2 h3)
      · exact mul_nonneg (hv.2 b i) (hv.2 b j)

variable {hf : IsGeneralPosition (Sum.elim h W)} {hl : IsGenericHeight (Sum.elim h W) ℓ}
  {S : Finset α} {v w : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E}

theorem mem_bottomVertexScheme : v ∈ (bottomVertexScheme h W hf hl).regions S ↔
    IsFlagSimplex (Sum.elim h W) (S.disjSum Finset.univ) ℓ v ∧ ∀ b i, 0 ≤ W b (v i) :=
  Set.Finite.mem_toFinset _

theorem mem_defining_bottomVertexScheme {a : α} :
    a ∈ (bottomVertexScheme h W hf hl).defining v ↔ ∃ i, h a (v i) = 0 := by
  classical
  exact Finset.mem_filter_univ a

theorem mem_conflict_bottomVertexScheme {a : α} :
    a ∈ (bottomVertexScheme h W hf hl).conflict v ↔ ∃ i j, h a (v i) < 0 ∧ 0 < h a (v j) := by
  classical
  exact Finset.mem_filter_univ a

variable (hf hl) in
/-- **(C0)**: at most `d (d + 3) / 2` hyperplanes contain a vertex of a simplex. -/
theorem definedByAtMost_bottomVertexScheme : (bottomVertexScheme h W hf hl).DefinedByAtMost
    (finrank ℝ E * (finrank ℝ E + 3) / 2) := by
  classical
  intro S v hv
  have h1 := (mem_bottomVertexScheme.1 hv).1.card_filter_exists_le hf hl rfl
  refine le_trans ?_ h1
  rw [← Finset.card_map Function.Embedding.inl]
  refine Finset.card_le_card fun k hk => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hk
  obtain ⟨i, hi⟩ := (mem_defining_bottomVertexScheme (v := v)).1 ha
  exact Finset.mem_filter_univ _ |>.2 ⟨i, hi⟩

variable (hf hl) in
/-- **(C3)**: the number of simplices for `S` is `O(|S| ^ d + 1)`. -/
theorem sizeAtMost_bottomVertexScheme : (bottomVertexScheme h W hf hl).SizeAtMost
    (4 ^ finrank ℝ E * ((Fintype.card β : ℝ) ^ finrank ℝ E + 1)) (finrank ℝ E) := by
  intro S
  set d := finrank ℝ E
  have h1 : (((bottomVertexScheme h W hf hl).regions S).card : ℝ) ≤
      (((S.card : ℝ) + Fintype.card β) * 2) ^ d := by
    have h2 := ncard_isFlagSimplex_le hf hl (S.disjSum Finset.univ)
    rw [Finset.card_disjSum, Finset.card_univ] at h2
    refine le_trans (Nat.cast_le.2 (le_trans ?_ h2)) (by push_cast; exact le_rfl)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn (fun v => (v : Fin (d + 1) → E))
      (fun v hv => (mem_bottomVertexScheme.1 hv).1) DFunLike.coe_injective.injOn
      (finite_isFlagSimplex hf hl _)
  refine h1.trans ?_
  set a : ℝ := (S.card : ℝ)
  set b : ℝ := (Fintype.card β : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have h3 : (a + b) ^ d ≤ 2 ^ d * (a ^ d + b ^ d) := by
    calc (a + b) ^ d ≤ (2 * max a b) ^ d := pow_le_pow_left₀ (by positivity)
          (by linarith [le_max_left a b, le_max_right a b]) d
      _ = 2 ^ d * (max a b) ^ d := mul_pow _ _ _
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases max_choice a b with h | h <;> rw [h] <;> linarith [pow_nonneg ha d, pow_nonneg hb d]
  calc ((a + b) * 2) ^ d = (a + b) ^ d * 2 ^ d := mul_pow _ _ _
    _ ≤ 2 ^ d * (a ^ d + b ^ d) * 2 ^ d := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 4 ^ d * (a ^ d + b ^ d) := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    _ ≤ 4 ^ d * ((b ^ d + 1) * (a ^ d + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [mul_nonneg (pow_nonneg ha d) (pow_nonneg hb d)]
    _ = _ := by ring

/-- **The simplices for `S` cover the polyhedron**, if it is bounded and has interior points. -/
theorem subset_iUnion_bottomVertexScheme (hb : Bornology.IsBounded {x | ∀ b, 0 ≤ W b x})
    (hY : {x | ∀ b, 0 ≤ W b x} ⊆ closure (interior {x | ∀ b, 0 ≤ W b x})) (S : Finset α) :
    {x | ∀ b, 0 ≤ W b x} ⊆ ⋃ v ∈ (bottomVertexScheme h W hf hl).regions S,
      convexHull ℝ (Set.range v) := by
  set Y := {x | ∀ b, 0 ≤ W b x}
  have hcl : IsClosed (⋃ v ∈ (bottomVertexScheme h W hf hl).regions S,
      convexHull ℝ (Set.range v)) :=
    Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun v _ => (isCompact_simplex v).isClosed
  refine hY.trans (closure_minimal ?_ hcl)
  intro x hx
  rw [← hcl.closure_eq, mem_closure_iff]
  intro U hU hxU
  obtain ⟨y, ⟨hyU, hyY⟩, hy⟩ := exists_mem_isOpen_forall_ne_zero (f := Sum.elim h W)
    (S.disjSum Finset.univ) (fun k _ => exists_ne_zero_of_isGeneralPosition hf k)
    (hU.inter isOpen_interior) ⟨hxU, hx⟩
  have hyY : y ∈ Y := interior_subset hyY
  have hsub : cell (Sum.elim h W) (S.disjSum Finset.univ) y ⊆ Y := fun z hz b => by
    have h1 : 0 < W b y := (hyY b).lt_of_ne' (hy (Sum.inr b) (by simp))
    exact (mul_nonneg_iff_of_pos_left h1).1 (hz (Sum.inr b) (by simp))
  have hb' := hb.subset hsub
  obtain ⟨v, hv, hyv⟩ := exists_isBottomVertexSimplex ℓ (isPolytope_cell hb') (affineDim_cell hy)
    self_mem_cell
  obtain ⟨h1, h2⟩ := (isBottomVertexSimplex_cell_iff hf hl hy hb').1 hv
  exact ⟨y, hyU, Set.mem_iUnion₂.2 ⟨basisOfIndependent hv.affineIndependent,
    mem_bottomVertexScheme.2 ⟨h1, fun b i => hsub (h2 i) b⟩, hyv⟩⟩

/-- The simplices of the scheme are contained in the polyhedron. -/
theorem convexHull_subset_of_mem_bottomVertexScheme
    (hv : v ∈ (bottomVertexScheme h W hf hl).regions S) :
    convexHull ℝ (Set.range v) ⊆ {x | ∀ b, 0 ≤ W b x} := by
  refine convexHull_min ?_ fun x hx y hy s t hs ht hst b => ?_
  · rintro _ ⟨i, rfl⟩ b
    exact (mem_bottomVertexScheme.1 hv).2 b i
  · rw [Convex.combo_affine_apply hst]
    exact add_nonneg (mul_nonneg hs (hx b)) (mul_nonneg ht (hy b))

omit [FiniteDimensional ℝ E] [Fintype α] in
/-- The cell of a point of the polyhedron outside of the hyperplanes and the walls is contained in
the polyhedron. -/
theorem cell_subset {y : E} (hyY : ∀ b, 0 ≤ W b y) (hy : ∀ b, W b y ≠ 0) :
    cell (Sum.elim h W) (S.disjSum Finset.univ) y ⊆ {x | ∀ b, 0 ≤ W b x} := fun z hz b =>
  (mul_nonneg_iff_of_pos_left ((hyY b).lt_of_ne' (hy b))).1 (hz (Sum.inr b) (by simp))

/-- A simplex of the scheme belongs to the bottom-vertex triangulation of the cell of each of its
points outside of the hyperplanes and the walls. -/
theorem isBottomVertexSimplex_of_mem (hb : Bornology.IsBounded {x | ∀ b, 0 ≤ W b x})
    (hv : v ∈ (bottomVertexScheme h W hf hl).regions S) {y : E}
    (hyv : y ∈ convexHull ℝ (Set.range v))
    (hy : ∀ k ∈ S.disjSum Finset.univ, Sum.elim h W k y ≠ 0) :
    IsBottomVertexSimplex ℓ (finrank ℝ E) (cell (Sum.elim h W) (S.disjSum Finset.univ) y) v := by
  have hb' := hb.subset (cell_subset (S := S) (h := h)
    (convexHull_subset_of_mem_bottomVertexScheme hv hyv) fun b => hy (Sum.inr b) (by simp))
  have hv := (mem_bottomVertexScheme.1 hv).1
  refine (isBottomVertexSimplex_cell_iff hf hl hy hb').2 ⟨hv, fun i k hk => ?_⟩
  have h1 : Convex ℝ {z | 0 ≤ Sum.elim h W k z * Sum.elim h W k (v i)} := by
    intro a ha b hb s t hs ht hst
    change 0 ≤ _ * _
    rw [Convex.combo_affine_apply hst, add_mul, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc]
    exact add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)
  refine convexHull_min ?_ h1 hyv
  rintro _ ⟨j, rfl⟩
  exact hv.sameSide k hk j i

/-- **The simplices of the scheme** for `S` are the simplices of the bottom-vertex triangulations of
the cells of the arrangement of `S` in the polyhedron. -/
theorem mem_bottomVertexScheme_iff_exists_cell
    (hb : Bornology.IsBounded {x | ∀ b, 0 ≤ W b x}) :
    v ∈ (bottomVertexScheme h W hf hl).regions S ↔
      ∃ y, (∀ b, 0 < W b y) ∧ (∀ a ∈ S, h a y ≠ 0) ∧ IsBottomVertexSimplex ℓ (finrank ℝ E)
        {x | (∀ a ∈ S, 0 ≤ h a y * h a x) ∧ ∀ b, 0 ≤ W b x} v := by
  have hcell : ∀ y, (∀ b, 0 < W b y) → cell (Sum.elim h W) (S.disjSum Finset.univ) y =
      {x | (∀ a ∈ S, 0 ≤ h a y * h a x) ∧ ∀ b, 0 ≤ W b x} := fun y hy => by
    ext x
    constructor
    · exact fun hx => ⟨fun a ha => hx (Sum.inl a) (by simpa using ha), fun b =>
        (mul_nonneg_iff_of_pos_left (hy b)).1 (hx (Sum.inr b) (by simp))⟩
    · rintro ⟨h1, h2⟩ (a | b) hk
      · exact h1 a (by simpa using hk)
      · exact mul_nonneg (hy b).le (h2 b)
  constructor
  · intro hv
    obtain ⟨x, hx⟩ : (interior (convexHull ℝ (Set.range v))).Nonempty :=
      interior_convexHull_nonempty_iff_affineSpan_eq_top.2 v.tot
    obtain ⟨y, hyv, hy⟩ := exists_mem_isOpen_forall_ne_zero (f := Sum.elim h W)
      (S.disjSum Finset.univ) (fun k _ => exists_ne_zero_of_isGeneralPosition hf k)
      isOpen_interior hx
    have hyv := interior_subset hyv
    have hyW : ∀ b, 0 < W b y := fun b =>
      (convexHull_subset_of_mem_bottomVertexScheme hv hyv b).lt_of_ne'
        (hy (Sum.inr b) (by simp))
    refine ⟨y, hyW, fun a ha => hy (Sum.inl a) (by simpa using ha), ?_⟩
    rw [← hcell y hyW]
    exact isBottomVertexSimplex_of_mem hb hv hyv hy
  · rintro ⟨y, hyW, hy, hv⟩
    have hy' : ∀ k ∈ S.disjSum Finset.univ, Sum.elim h W k y ≠ 0 := by
      rintro (a | b) hk
      · exact hy a (by simpa using hk)
      · exact (hyW b).ne'
    rw [← hcell y hyW] at hv
    have hsub := cell_subset (S := S) (h := h) (fun b => (hyW b).le) fun b => (hyW b).ne'
    obtain ⟨h1, h2⟩ := (isBottomVertexSimplex_cell_iff hf hl hy' (hb.subset hsub)).1 hv
    exact mem_bottomVertexScheme.2 ⟨h1, fun b i => hsub (h2 i) b⟩

/-- **The simplices for `S` have disjoint interiors.** -/
theorem pairwiseDisjoint_bottomVertexScheme (hb : Bornology.IsBounded {x | ∀ b, 0 ≤ W b x})
    (S : Finset α) : ((bottomVertexScheme h W hf hl).regions S :
      Set (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E)).PairwiseDisjoint
        fun v => interior (convexHull ℝ (Set.range v)) := by
  intro v hv w hw hne
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨y, ⟨hyv, hyw⟩, hy⟩ := exists_mem_isOpen_forall_ne_zero (f := Sum.elim h W)
    (S.disjSum Finset.univ) (fun k _ => exists_ne_zero_of_isGeneralPosition hf k)
    (isOpen_interior.inter isOpen_interior) ⟨hx, hx'⟩
  have hb' := hb.subset (cell_subset (S := S) (h := h)
    (convexHull_subset_of_mem_bottomVertexScheme hv (interior_subset hyv))
    fun b => hy (Sum.inr b) (by simp))
  refine Set.disjoint_left.1 ((isBottomVertexSimplex_of_mem hb hv (interior_subset hyv)
    hy).disjoint_interior (hasUniqueBottoms_cell hf hl hy (isPolytope_cell hb'))
    (isPolytope_cell hb') rfl (isBottomVertexSimplex_of_mem hb hw (interior_subset hyw) hy)
    fun h => hne (DFunLike.coe_injective h)) hyv hyw

/-- A hyperplane that meets the interior of a simplex belongs to its conflict list. -/
theorem mem_conflict_of_nonempty {a : α}
    (ha : ({x | h a x = 0} ∩ interior (convexHull ℝ (Set.range v))).Nonempty) :
    a ∈ (bottomVertexScheme h W hf hl).conflict v := by
  obtain ⟨x, hx0, hx⟩ := ha
  exact mem_conflict_bottomVertexScheme.2 (exists_neg_pos_of_mem_interior
    (exists_ne_zero_of_isGeneralPosition hf (Sum.inl a)) hx0 hx)

/-- **The conflict list** of a simplex consists of the hyperplanes that meet its interior. -/
theorem mem_conflict_bottomVertexScheme_iff {a : α} :
    a ∈ (bottomVertexScheme h W hf hl).conflict v ↔
      ({x | h a x = 0} ∩ interior (convexHull ℝ (Set.range v))).Nonempty := by
  refine ⟨fun ha => ?_, mem_conflict_of_nonempty⟩
  obtain ⟨i, j, hi, hj⟩ := mem_conflict_bottomVertexScheme.1 ha
  have hc := (h a).continuous_of_finiteDimensional
  have hconv := convex_convexHull ℝ (Set.range v)
  have hcl : Set.range v ⊆ closure (interior (convexHull ℝ (Set.range v))) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior
      (interior_convexHull_nonempty_iff_affineSpan_eq_top.2 v.tot)]
    exact (subset_convexHull ℝ _).trans subset_closure
  obtain ⟨x, hx, hxi⟩ := mem_closure_iff.1 (hcl ⟨i, rfl⟩) _ (isOpen_lt hc continuous_const) hi
  obtain ⟨y, hy, hyi⟩ := mem_closure_iff.1 (hcl ⟨j, rfl⟩) _ (isOpen_lt continuous_const hc) hj
  obtain ⟨z, hz, hz0⟩ := hconv.interior.isPreconnected.intermediate_value hxi hyi hc.continuousOn
    ⟨le_of_lt hx, le_of_lt hy⟩
  exact ⟨z, hz0, hz⟩

end Scheme

end TopComb.Cuttings
