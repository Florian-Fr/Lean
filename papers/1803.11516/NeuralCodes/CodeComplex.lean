module

public import NeuralCodes.GoodRealization
public import NeuralCodes.Chambers

/-!
# Code-complex realizations and the nerve of open stars (Section 3.1 and Appendix A)

The geometric realization of a complex on `[n]` lies in the standard simplex of `ℝ^n`, in
barycentric coordinates: `int(σ)` is the set of points of the simplex whose positive coordinates
are exactly `σ` (`NeuralCodes.faceInterior`), and `|Σ|` is the union of the `int(σ)`, `σ ∈ Σ`
(`NeuralCodes.geomReal`). The code-complex realization of a code `C` (Definition 3.1) is
`V_i = ⋃ {int(σ) | i ∈ σ ∈ C}` (`NeuralCodes.codeV`).

The barycentric subdivision `Σ'` has the same polyhedron, and a point `x ∈ int(σ)` lies in the
open simplex of the flag `τ_1 ⊊ ⋯ ⊊ τ_k = σ` whose members are the superlevel sets
`{i | x_i ≥ c}`, `c > 0`, of `x`. So the open star `St_{v(τ)}(Σ')` of the barycenter of `τ` is the
set of points of `|Σ|` of which `τ` is a superlevel set: `x_k > 0` and `x_k > x_j` for `k ∈ τ`,
`j ∉ τ` (`NeuralCodes.subdivStar`, with the region `NeuralCodes.region` of Theorem 3.13).

For a collection `Γ` of faces with union `K = ⋃_{σ ∈ Γ} int(σ)`, the sets `K ∩ St_{v(τ)}(Σ')`,
`τ ∈ Γ`, are open in `K`. A nonempty intersection of them is star-shaped about the barycenter of
the flag that the sets form (Lemma A.1), so the cover is good, and its nerve is the order complex
of `Γ` (Lemma A.2). Proposition A.3 and Lemma 3.7 follow from the contractibility of the order
complex of the faces outside a set of faces with contractible links
(`NeuralCodes.contractibleSpace_oc_sdiff`), and the second half of Proposition 3.2 from that of
the codewords above a face (`NeuralCodes.contractibleSpace_oc_superCodewords`).

## Main results

* `NeuralCodes.proposition_3_2`: the code-complex realization realizes `C`, and its nonempty
  intersections are contractible if `C` is locally good.
* `NeuralCodes.remark_3_3`: in Examples 3.5 and 3.6, `V_1` and `⋃ V_i` are not closed.
* `NeuralCodes.examples_3_5_3_6_codeV`: the comparison after Example 3.6.
* `NeuralCodes.lemma_3_7`: removing non-mandatory faces from a contractible complex leaves a
  contractible code-complex realization.
* `NeuralCodes.lemma_A_1`, `NeuralCodes.lemma_A_2`, `NeuralCodes.proposition_A_3`.
* `NeuralCodes.nonempty_homotopyEquiv_oc`: `K` is homotopy equivalent to the order complex of
  `Γ`.
-/

@[expose] public section

noncomputable section

open Set PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb.Nerve
open scoped ContinuousMap

namespace NeuralCodes

variable {n : ℕ}

/-! ### Barycentric coordinates -/

/-- The standard simplex in `ℝ^n`: the points with nonnegative coordinates summing to `1`. -/
def simplexPts : Set (E n) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- `int(σ)`: the open face `σ` of the standard simplex, the points whose positive coordinates are
exactly `σ`. -/
def faceInterior (σ : Finset (Fin n)) : Set (E n) :=
  {x | x ∈ simplexPts ∧ posSet x = σ}

/-- `⋃_{σ ∈ Γ} int(σ)`. -/
def cellUnion (Γ : Set (Finset (Fin n))) : Set (E n) :=
  ⋃ σ ∈ Γ, faceInterior σ

theorem mem_cellUnion {Γ : Set (Finset (Fin n))} {x : E n} :
    x ∈ cellUnion Γ ↔ x ∈ simplexPts ∧ posSet x ∈ Γ := by
  simp only [cellUnion, mem_iUnion₂, exists_prop]
  constructor
  · rintro ⟨σ, hσ, hx, rfl⟩
    exact ⟨hx, hσ⟩
  · rintro ⟨hx, hσ⟩
    exact ⟨_, hσ, hx, rfl⟩

theorem posSet_nonempty {x : E n} (hx : x ∈ simplexPts) : (posSet x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ∀ i, x i = 0 := fun i => le_antisymm (not_lt.mp fun hi => by
    have := mem_posSet.mpr hi
    rw [h] at this
    exact Finset.notMem_empty _ this) (hx.1 i)
  have hs := hx.2
  simp only [h0, Finset.sum_const_zero] at hs
  exact zero_ne_one hs

theorem eq_zero_of_notMem_posSet {x : E n} (hx : x ∈ simplexPts) {j : Fin n}
    (hj : j ∉ posSet x) : x j = 0 :=
  le_antisymm (not_lt.mp fun h => hj (mem_posSet.mpr h)) (hx.1 j)

/-- A point of the simplex lies in the region of its positive coordinates. -/
theorem mem_region_posSet {x : E n} (hx : x ∈ simplexPts) : x ∈ region (posSet x) := by
  rw [mem_region]
  intro k hk
  have hk' := mem_posSet.mp hk
  refine ⟨hk', fun j hj => ?_⟩
  rw [eq_zero_of_notMem_posSet hx hj]
  exact hk'

theorem subset_posSet_of_mem_region {τ : Finset (Fin n)} {x : E n} (h : x ∈ region τ) :
    τ ⊆ posSet x :=
  fun k hk => mem_posSet.mpr ((mem_region.mp h) k hk).1

theorem smul_mem_region {τ : Finset (Fin n)} {x : E n} {c : ℝ} (hc : 0 < c)
    (h : x ∈ region τ) : c • x ∈ region τ := by
  rw [mem_region] at h ⊢
  intro k hk
  obtain ⟨h0, hj⟩ := h k hk
  simp only [PiLp.smul_apply, smul_eq_mul]
  exact ⟨mul_pos hc h0, fun j hjτ => mul_lt_mul_of_pos_left (hj j hjτ) hc⟩

theorem posSet_smul {x : E n} {c : ℝ} (hc : 0 < c) : posSet (c • x) = posSet x := by
  ext k
  simp only [mem_posSet, PiLp.smul_apply, smul_eq_mul]
  exact ⟨fun h => pos_of_mul_pos_right h hc.le, fun h => mul_pos hc h⟩

/-- Positive combinations of points with nonnegative coordinates add their positive sets. -/
theorem posSet_combo {x y : E n} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : posSet (a • x + b • y) = posSet x ∪ posSet y := by
  ext k
  simp only [Finset.mem_union, mem_posSet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · intro h
    by_contra h'
    rw [not_or, not_lt, not_lt] at h'
    nlinarith [hx k, hy k]
  · rintro (h | h)
    · nlinarith [hy k, mul_pos ha h]
    · nlinarith [hx k, mul_pos hb h]

theorem combo_mem_simplexPts {x y : E n} (hx : x ∈ simplexPts) (hy : y ∈ simplexPts) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a • x + b • y ∈ simplexPts := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hx.1 i, hy.1 i]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2]
    linarith

/-! ### Barycenters of flags -/

/-- The barycenter of the flag `T` in the barycentric subdivision: `chainPoint T`, normalized. -/
def flagPoint (T : Finset (Finset (Fin n))) : E n :=
  (∑ i, chainPoint T i)⁻¹ • chainPoint T

/-- A nonempty chain of finsets has a largest member. -/
theorem exists_top_of_chain {T : Finset (Finset (Fin n))} (hT : T.Nonempty)
    (hch : ∀ p ∈ T, ∀ q ∈ T, p ⊆ q ∨ q ⊆ p) : ∃ M ∈ T, ∀ ρ ∈ T, ρ ⊆ M := by
  obtain ⟨M, hM⟩ := Finset.exists_maximal hT
  refine ⟨M, hM.prop, fun ρ hρ => ?_⟩
  rcases hch ρ hρ M hM.prop with h | h
  · exact h
  · exact hM.2 hρ h

/-- The barycenter of a flag with largest member `M` lies in `int(M)` and in the region of every
member of the flag. -/
theorem flagPoint_spec {T : Finset (Finset (Fin n))}
    (hch : ∀ p ∈ T, ∀ q ∈ T, p ⊆ q ∨ q ⊆ p) {M : Finset (Fin n)} (hM : M ∈ T)
    (hMne : M.Nonempty) (htop : ∀ ρ ∈ T, ρ ⊆ M) :
    flagPoint T ∈ faceInterior M ∧ ∀ τ ∈ T, flagPoint T ∈ region τ := by
  classical
  have hc0 : ∀ k, 0 ≤ chainPoint T k := fun k => by
    simp only [chainPoint, PiLp.toLp_apply]
    exact Nat.cast_nonneg _
  have hpos : posSet (chainPoint T) = M := by
    ext k
    simp only [mem_posSet, chainPoint, Nat.cast_pos, Finset.card_pos]
    constructor
    · rintro ⟨ρ, hρ⟩
      obtain ⟨hρT, hkρ⟩ := Finset.mem_filter.mp hρ
      exact htop ρ hρT hkρ
    · intro hk
      exact ⟨M, Finset.mem_filter.mpr ⟨hM, hk⟩⟩
  have hs : 0 < ∑ i, chainPoint T i := by
    obtain ⟨k, hk⟩ := hMne
    exact Finset.sum_pos' (fun k _ => hc0 k)
      ⟨k, Finset.mem_univ _, mem_posSet.mp (hpos ▸ hk)⟩
  have hinv : 0 < (∑ i, chainPoint T i)⁻¹ := inv_pos.mpr hs
  refine ⟨⟨⟨fun i => ?_, ?_⟩, ?_⟩, fun τ hτ => ?_⟩
  · simp only [flagPoint, PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hinv.le (hc0 i)
  · simp only [flagPoint, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  · rw [flagPoint, posSet_smul hinv, hpos]
  · exact smul_mem_region hinv (chainPoint_mem_region hch hτ)

/-- The barycenter of `σ`. -/
abbrev bary (σ : Finset (Fin n)) : E n :=
  flagPoint {σ}

theorem bary_spec {σ : Finset (Fin n)} (hσ : σ.Nonempty) :
    bary σ ∈ faceInterior σ ∧ bary σ ∈ region σ := by
  have h := flagPoint_spec (T := {σ}) (by simp) (Finset.mem_singleton_self σ) hσ (by simp)
  exact ⟨h.1, h.2 σ (Finset.mem_singleton_self σ)⟩

/-- `⋃_{σ ∈ Γ} int(σ)` meets a convex set `R` in a set that is star-shaped about each of its
points `p` with `posSet p ⊆ posSet x` for all its points `x`. -/
theorem starConvex_cellUnion_inter {Γ : Set (Finset (Fin n))} {R : Set (E n)}
    (hR : Convex ℝ R) {p : E n} (hp : p ∈ cellUnion Γ ∩ R)
    (hsub : ∀ x ∈ cellUnion Γ ∩ R, posSet p ⊆ posSet x) :
    StarConvex ℝ p (cellUnion Γ ∩ R) := by
  intro y hy a b ha hb hab
  have hp' := mem_cellUnion.mp hp.1
  have hy' := mem_cellUnion.mp hy.1
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    rw [hab, zero_smul, one_smul, zero_add]
    exact hy
  rcases hb.eq_or_lt with rfl | hb'
  · rw [add_zero] at hab
    rw [hab, zero_smul, one_smul, add_zero]
    exact hp
  refine ⟨mem_cellUnion.mpr ⟨combo_mem_simplexPts hp'.1 hy'.1 ha hb hab, ?_⟩,
    hR hp.2 hy.2 ha hb hab⟩
  rw [posSet_combo hp'.1.1 hy'.1.1 ha' hb', Finset.union_eq_right.mpr (hsub y hy)]
  exact hy'.2

/-! ### Code-complex realizations (Definition 3.1, Proposition 3.2) -/

/-- **Definition 3.1 of arXiv:1803.11516.** The code-complex realization of `C`:
`V_i = ⋃ {int(σ) | i ∈ σ ∈ C}`. -/
def codeV (C : Code n) (i : Fin n) : Set (E n) :=
  ⋃ σ ∈ C, ⋃ (_ : i ∈ σ), faceInterior σ

theorem mem_codeV {C : Code n} {i : Fin n} {x : E n} :
    x ∈ codeV C i ↔ x ∈ simplexPts ∧ posSet x ∈ C ∧ i ∈ posSet x := by
  simp only [codeV, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨σ, hσ, hi, hx, rfl⟩
    exact ⟨hx, hσ, hi⟩
  · rintro ⟨hx, hσ, hi⟩
    exact ⟨_, hσ, hi, hx, rfl⟩

/-- The union of the code-complex realization is `⋃_{σ ∈ C} int(σ)`. -/
theorem iUnion_codeV (C : Code n) : ⋃ i, codeV C i = cellUnion {σ | σ ∈ C} := by
  ext x
  simp only [mem_iUnion, mem_codeV, mem_cellUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨i, hx, hσ, -⟩
    exact ⟨hx, hσ⟩
  · rintro ⟨hx, hσ⟩
    obtain ⟨i, hi⟩ := posSet_nonempty hx
    exact ⟨i, hx, hσ, hi⟩

/-- For nonempty `τ`, `V_τ` is the union of the open faces of the codewords containing `τ`. -/
theorem iInter_codeV {C : Code n} {τ : Finset (Fin n)} (hτ : τ.Nonempty) :
    ⋂ i ∈ τ, codeV C i = cellUnion (superCodewords C τ) := by
  ext x
  simp only [mem_iInter₂, mem_codeV, mem_cellUnion, superCodewords, mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨i₀, hi₀⟩ := hτ
    obtain ⟨hx, hσ, -⟩ := h i₀ hi₀
    exact ⟨hx, hσ, fun i hi => (h i hi).2.2⟩
  · rintro ⟨hx, hσ, hτσ⟩ i hi
    exact ⟨hx, hσ, hτσ hi⟩

theorem setOf_mem_codeV_of_mem {C : Code n} {x : E n} (hx : x ∈ simplexPts) (hC : posSet x ∈ C) :
    {i | x ∈ codeV C i} = (posSet x : Set (Fin n)) := by
  ext i
  simp only [mem_ofPred_eq, mem_codeV, Finset.mem_coe]
  exact ⟨fun h => h.2.2, fun h => ⟨hx, hC, h⟩⟩

theorem setOf_mem_codeV_of_notMem {C : Code n} {x : E n} (h : ¬ (x ∈ simplexPts ∧ posSet x ∈ C)) :
    {i | x ∈ codeV C i} = ∅ := by
  ext i
  simp only [mem_ofPred_eq, mem_codeV, mem_empty_iff_false, iff_false]
  exact fun h' => h ⟨h'.1, h'.2.1⟩

variable (C : Code n) in
/-- The code-complex realization as a realization of `C` in `ℝ^n`, with stimulus space
`⋃ V_i` if `∅ ∉ C` and `ℝ^n` if `∅ ∈ C`. -/
def codeComplexRealization : Realization C n where
  X := if ∅ ∈ C then univ else ⋃ i, codeV C i
  U := codeV C
  subset i := by
    split_ifs
    · exact subset_univ _
    · exact subset_iUnion (codeV C) i
  code σ := by
    constructor
    · intro hσ
      rcases σ.eq_empty_or_nonempty with rfl | hne
      · have h0 : (0 : E n) ∉ simplexPts := fun h => by
          have hs := h.2
          simp at hs
        refine ⟨0, by rw [ite_eq_left hσ]; exact mem_univ _, ?_⟩
        rw [setOf_mem_codeV_of_notMem (fun h => h0 h.1), Finset.coe_empty]
      · obtain ⟨⟨hx, hxσ⟩, -⟩ := bary_spec hne
        refine ⟨bary σ, ?_, ?_⟩
        · split_ifs
          · exact mem_univ _
          · obtain ⟨i, hi⟩ := hne
            exact mem_iUnion.mpr ⟨i, mem_codeV.mpr ⟨hx, by rwa [hxσ], by rwa [hxσ]⟩⟩
        · rw [setOf_mem_codeV_of_mem hx (by rwa [hxσ]), hxσ]
    · rintro ⟨x, hxX, hx⟩
      by_cases hp : x ∈ simplexPts ∧ posSet x ∈ C
      · rw [setOf_mem_codeV_of_mem hp.1 hp.2] at hx
        rw [← Finset.coe_injective hx]
        exact hp.2
      · rw [setOf_mem_codeV_of_notMem hp] at hx
        rw [Finset.coe_injective (hx.symm.trans Finset.coe_empty.symm)]
        by_contra h0
        rw [ite_eq_right h0] at hxX
        obtain ⟨i, hi⟩ := mem_iUnion.mp hxX
        exact hp ⟨(mem_codeV.mp hi).1, (mem_codeV.mp hi).2.1⟩

/-! ### Open stars in the barycentric subdivision (Lemmas A.1 and A.2) -/

section Stars

variable (K : PreAbstractSimplicialComplex (Fin n))

/-- `|Σ|`: the geometric realization of the complex `K` in the standard simplex, the union of the
open faces `int(σ)`, `σ ∈ K`. -/
def geomReal : Set (E n) :=
  cellUnion {σ | σ ∈ K}

/-- `St_{v(τ)}(Σ')`: the open star of the barycenter of `τ` in the barycentric subdivision of `K`,
the points of `|Σ|` of which `τ` is a superlevel set. -/
def subdivStar (τ : Finset (Fin n)) : Set (E n) :=
  geomReal K ∩ region τ

/-- The sets `K ∩ St_{v(τ)}(Σ')`, `τ ∈ Γ`, as subsets of `K = ⋃_{σ ∈ Γ} int(σ)`. -/
def starCover (Γ : Set (Finset (Fin n))) (τ : Γ) : Set (cellUnion Γ) :=
  {y | (y : E n) ∈ subdivStar K τ}

variable {K}

/-- A point of `|Σ|` lies in `St_{v(τ)}(Σ')` exactly when `τ` is one of its superlevel sets
`{i | x_i ≥ c}`, `c > 0`. -/
theorem mem_subdivStar_iff {τ : Finset (Fin n)} (hτ : τ.Nonempty) {x : E n}
    (hx : x ∈ geomReal K) : x ∈ subdivStar K τ ↔ ∃ c > 0, ∀ i, i ∈ τ ↔ c ≤ x i := by
  classical
  constructor
  · rintro ⟨-, h⟩
    rw [mem_region] at h
    refine ⟨τ.inf' hτ fun k => x k, ?_, fun i => ⟨fun hi => Finset.inf'_le _ hi, fun hc => ?_⟩⟩
    · obtain ⟨k, hk, hkx⟩ := Finset.exists_mem_eq_inf' hτ fun k => x k
      rw [hkx]
      exact (h k hk).1
    · by_contra hi
      obtain ⟨k, hk, hkx⟩ := Finset.exists_mem_eq_inf' hτ fun k => x k
      rw [hkx] at hc
      exact absurd ((h k hk).2 i hi) (not_lt.mpr hc)
  · rintro ⟨c, hc, h⟩
    refine ⟨hx, mem_region.mpr fun k hk => ⟨hc.trans_le ((h k).mp hk), fun j hj => ?_⟩⟩
    exact lt_of_lt_of_le (not_le.mp fun hle => hj ((h j).mpr hle)) ((h k).mp hk)

variable {Γ : Set (Finset (Fin n))}

theorem cellUnion_subset_geomReal (hΓ : Γ ⊆ {σ | σ ∈ K}) : cellUnion Γ ⊆ geomReal K :=
  fun _ hx => mem_cellUnion.mpr ⟨(mem_cellUnion.mp hx).1, hΓ (mem_cellUnion.mp hx).2⟩

theorem mem_starCover (hΓ : Γ ⊆ {σ | σ ∈ K}) {τ : Γ} {y : cellUnion Γ} :
    y ∈ starCover K Γ τ ↔ (y : E n) ∈ region τ :=
  ⟨fun h => h.2, fun h => ⟨cellUnion_subset_geomReal hΓ y.2, h⟩⟩

theorem nonempty_of_mem (hΓ : Γ ⊆ {σ | σ ∈ K}) {σ : Finset (Fin n)} (hσ : σ ∈ Γ) :
    σ.Nonempty :=
  (K.isRelLowerSet_faces (hΓ hσ)).1

theorem starCover_nonempty (hΓ : Γ ⊆ {σ | σ ∈ K}) (τ : Γ) : (starCover K Γ τ).Nonempty := by
  obtain ⟨hb, hbr⟩ := bary_spec (nonempty_of_mem hΓ τ.2)
  exact ⟨⟨bary τ.1, mem_cellUnion.mpr ⟨hb.1, by rw [hb.2]; exact τ.2⟩⟩,
    (mem_starCover hΓ).mpr hbr⟩

theorem isOpen_starCover (hΓ : Γ ⊆ {σ | σ ∈ K}) (τ : Γ) : IsOpen (starCover K Γ τ) := by
  have : starCover K Γ τ = Subtype.val ⁻¹' region τ.1 := by
    ext y
    exact mem_starCover hΓ
  rw [this]
  exact (isOpen_region _).preimage continuous_subtype_val

theorem iUnion_starCover (hΓ : Γ ⊆ {σ | σ ∈ K}) : ⋃ τ, starCover K Γ τ = univ := by
  refine eq_univ_of_forall fun y => mem_iUnion.mpr ?_
  obtain ⟨hy, hyΓ⟩ := mem_cellUnion.mp y.2
  exact ⟨⟨_, hyΓ⟩, (mem_starCover hΓ).mpr (mem_region_posSet hy)⟩

theorem mem_iInter_starCover (hΓ : Γ ⊆ {σ | σ ∈ K}) (ρ : Finset Γ) (y : cellUnion Γ) :
    y ∈ ⋂ τ ∈ ρ, starCover K Γ τ ↔ (y : E n) ∈ cellUnion Γ ∩ ⋂ τ ∈ ρ, region τ.1 := by
  simp only [mem_iInter₂, mem_inter_iff, mem_starCover hΓ]
  exact ⟨fun h => ⟨y.2, h⟩, fun h => h.2⟩

/-- A chain of sets of `Γ` has its barycenter in `K` and in all their open stars (the converse
half of Lemma A.1, in `K`). -/
theorem flagPoint_mem_of_chain (hΓ : Γ ⊆ {σ | σ ∈ K}) {T : Finset (Finset (Fin n))}
    (hT : T.Nonempty) (hTΓ : ∀ τ ∈ T, τ ∈ Γ) (hch : ∀ p ∈ T, ∀ q ∈ T, p ⊆ q ∨ q ⊆ p) :
    ∃ M ∈ T, flagPoint T ∈ faceInterior M ∧ flagPoint T ∈ cellUnion Γ ∧
      ∀ τ ∈ T, flagPoint T ∈ region τ := by
  obtain ⟨M, hM, htop⟩ := exists_top_of_chain hT hch
  obtain ⟨hint, hreg⟩ := flagPoint_spec hch hM (nonempty_of_mem hΓ (hTΓ M hM)) htop
  exact ⟨M, hM, hint, mem_cellUnion.mpr ⟨hint.1, hint.2 ▸ hTΓ M hM⟩, hreg⟩

/-- Nonempty intersections of the sets `K ∩ St_{v(τ)}(Σ')` are contractible: they are star-shaped
about the barycenter of the flag of their sets. -/
theorem contractibleSpace_iInter_starCover (hΓ : Γ ⊆ {σ | σ ∈ K}) (ρ : Finset Γ)
    (hρ : ρ.Nonempty) (hne : (⋂ τ ∈ ρ, starCover K Γ τ).Nonempty) :
    ContractibleSpace ↥(⋂ τ ∈ ρ, starCover K Γ τ) := by
  classical
  obtain ⟨y, hy⟩ := hne
  rw [mem_iInter_starCover hΓ] at hy
  set T : Finset (Finset (Fin n)) := ρ.image Subtype.val
  have hTmem : ∀ τ ∈ T, (y : E n) ∈ region τ := by
    intro τ hτ
    obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.mp hτ
    exact mem_iInter₂.mp hy.2 τ' hτ'
  have hch : ∀ p ∈ T, ∀ q ∈ T, p ⊆ q ∨ q ⊆ p := fun p hp q hq =>
    subset_or_subset_of_mem_region (hTmem p hp) (hTmem q hq)
  have hTΓ : ∀ τ ∈ T, τ ∈ Γ := by
    intro τ hτ
    obtain ⟨τ', -, rfl⟩ := Finset.mem_image.mp hτ
    exact τ'.2
  obtain ⟨M, hM, hint, hK, hreg⟩ := flagPoint_mem_of_chain hΓ (hρ.image _) hTΓ hch
  set R : Set (E n) := ⋂ τ ∈ ρ, region τ.1
  have hR : Convex ℝ R := convex_iInter₂ fun τ _ => convex_region τ.1
  have hpR : flagPoint T ∈ cellUnion Γ ∩ R :=
    ⟨hK, mem_iInter₂.mpr fun τ hτ => hreg τ.1 (Finset.mem_image_of_mem _ hτ)⟩
  have hsub : ∀ x ∈ cellUnion Γ ∩ R, posSet (flagPoint T) ⊆ posSet x := by
    intro x hx
    obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.mp hM
    rw [hint.2]
    exact subset_posSet_of_mem_region (mem_iInter₂.mp hx.2 τ' hτ')
  have : ContractibleSpace ↥(cellUnion Γ ∩ R) :=
    (starConvex_cellUnion_inter hR hpR hsub).contractibleSpace ⟨_, hpR⟩
  exact (subtypeSubtypeHomeomorph _ inter_subset_left
    (mem_iInter_starCover hΓ ρ)).contractibleSpace

theorem contractibleSpace_starCover (hΓ : Γ ⊆ {σ | σ ∈ K}) (τ : Γ) :
    ContractibleSpace ↥(starCover K Γ τ) := by
  have h := contractibleSpace_iInter_starCover hΓ {τ} (Finset.singleton_nonempty τ)
    (by rw [Finset.set_biInter_singleton]; exact starCover_nonempty hΓ τ)
  rw [Finset.set_biInter_singleton] at h
  exact h

/-- The nerve of the sets `K ∩ St_{v(τ)}(Σ')`, `τ ∈ Γ`, is the order complex of `Γ`. -/
theorem map_nerve_starCover (hΓ : Γ ⊆ {σ | σ ∈ K}) :
    (AbstractSimplicialComplex.nerve (starCover K Γ)
        (starCover_nonempty hΓ)).toPreAbstractSimplicialComplex.map
        (Function.Embedding.subtype (· ∈ Γ)) = oc Γ := by
  classical
  refine SetLike.ext fun ρ' => ?_
  rw [mem_map_iff, mem_fullSub_orderComplex]
  simp only [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_nerve_iff, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨ρ, ⟨hne, y, hy⟩, rfl⟩
    rw [mem_iInter_starCover hΓ] at hy
    refine ⟨hne.image _, fun p hp q hq => ?_, fun p hp => ?_⟩
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.mp hq
      exact subset_or_subset_of_mem_region (mem_iInter₂.mp hy.2 σ hσ)
        (mem_iInter₂.mp hy.2 σ' hσ')
    · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hp
      exact σ.2
  · rintro ⟨hne, hch, hS⟩
    have himg : (ρ'.subtype (· ∈ Γ)).image Subtype.val = ρ' := by
      have h := Finset.subtype_map_of_mem hS
      rwa [Finset.map_eq_image, Function.Embedding.coe_subtype] at h
    obtain ⟨M, -, -, hK, hreg⟩ := flagPoint_mem_of_chain hΓ hne hS hch
    refine ⟨ρ'.subtype _, ⟨?_, ⟨⟨flagPoint ρ', hK⟩, ?_⟩⟩, himg⟩
    · rw [← Finset.image_nonempty (f := (Subtype.val : Γ → Finset (Fin n))), himg]
      exact hne
    · rw [mem_iInter_starCover hΓ]
      exact ⟨hK, mem_iInter₂.mpr fun σ hσ => hreg σ.1 (Finset.mem_subtype.mp hσ)⟩

/-- **The nerve theorem for the open stars.** `K = ⋃_{σ ∈ Γ} int(σ)` is homotopy equivalent to the
nerve of the sets `K ∩ St_{v(τ)}(Σ')`. -/
theorem nonempty_homotopyEquiv_nerve_starCover (hΓ : Γ ⊆ {σ | σ ∈ K}) :
    Nonempty (cellUnion Γ ≃ₕ
      (AbstractSimplicialComplex.nerve (starCover K Γ) (starCover_nonempty hΓ)).Realization) :=
  AbstractSimplicialComplex.nerveHomotopyEquiv_of_pseudoMetric (starCover K Γ)
    (isOpen_starCover hΓ) (starCover_nonempty hΓ) (iUnion_starCover hΓ)
    (contractibleSpace_iInter_starCover hΓ)

/-- `K = ⋃_{σ ∈ Γ} int(σ)` is homotopy equivalent to the order complex of `Γ`. -/
theorem nonempty_homotopyEquiv_oc (hΓ : Γ ⊆ {σ | σ ∈ K}) :
    Nonempty (cellUnion Γ ≃ₕ Poly (oc Γ)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_nerve_starCover hΓ
  let N := (AbstractSimplicialComplex.nerve (starCover K Γ)
    (starCover_nonempty hΓ)).toPreAbstractSimplicialComplex
  exact ⟨e.trans (((realizationHomeomorph _).trans ((relabelHomeomorph N
    (Function.Embedding.subtype (· ∈ Γ))).trans
      (congrHomeomorph (map_nerve_starCover hΓ)))).toHomotopyEquiv)⟩

/-- **Lemma A.1 of arXiv:1803.11516.** For faces `τ_1, …, τ_k` of `Σ`, the open stars
`St_{v(τ_i)}(Σ')` have a common point if and only if the faces are totally ordered by
inclusion. -/
theorem lemma_A_1 {k : ℕ} (τ : Fin k → Finset (Fin n)) (hτ : ∀ i, τ i ∈ K) :
    (⋂ i, subdivStar K (τ i)).Nonempty ↔ ∀ i j, τ i ⊆ τ j ∨ τ j ⊆ τ i := by
  classical
  constructor
  · rintro ⟨_, hx⟩ i j
    exact subset_or_subset_of_mem_region (mem_iInter.mp hx i).2 (mem_iInter.mp hx j).2
  · intro hch
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, by simp⟩
    set T : Finset (Finset (Fin n)) := Finset.univ.image τ
    have hT : T.Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩ |>.image _
    have hTK : ∀ σ ∈ T, σ ∈ ({σ | σ ∈ K} : Set (Finset (Fin n))) := by
      intro σ hσ
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hσ
      exact hτ i
    have hTch : ∀ p ∈ T, ∀ q ∈ T, p ⊆ q ∨ q ⊆ p := by
      intro p hp q hq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
      exact hch i j
    obtain ⟨M, -, -, hK, hreg⟩ := flagPoint_mem_of_chain subset_rfl hT hTK hTch
    exact ⟨flagPoint T, mem_iInter.mpr fun i =>
      ⟨hK, hreg (τ i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩⟩

/-- **Lemma A.2 of arXiv:1803.11516.** For a collection `Γ` of faces of `Σ` and
`K = ⋃_{σ ∈ Γ} int(σ)`, the sets `K ∩ St_{v(τ)}(Σ')`, `τ ∈ Γ`, are open in `K` and contractible,
they form a good cover of `K`, and `K` is homotopy equivalent to its nerve. The nerve is the
order complex of `Γ` (`NeuralCodes.map_nerve_starCover`, `NeuralCodes.nonempty_homotopyEquiv_oc`).
-/
theorem lemma_A_2 (hΓ : Γ ⊆ {σ | σ ∈ K}) :
    (∀ τ, IsOpen (starCover K Γ τ)) ∧ (∀ τ, ContractibleSpace ↥(starCover K Γ τ)) ∧
      ⋃ τ, starCover K Γ τ = univ ∧
      (∀ ρ : Finset Γ, ρ.Nonempty → (⋂ τ ∈ ρ, starCover K Γ τ).Nonempty →
        ContractibleSpace ↥(⋂ τ ∈ ρ, starCover K Γ τ)) ∧
      Nonempty (cellUnion Γ ≃ₕ
        (AbstractSimplicialComplex.nerve (starCover K Γ) (starCover_nonempty hΓ)).Realization) :=
  ⟨isOpen_starCover hΓ, contractibleSpace_starCover hΓ, iUnion_starCover hΓ,
    contractibleSpace_iInter_starCover hΓ, nonempty_homotopyEquiv_nerve_starCover hΓ⟩

variable (K) in
/-- `|Σ|` is homotopy equivalent to the polyhedron of `Σ`. -/
theorem nonempty_homotopyEquiv_geomReal : Nonempty (geomReal K ≃ₕ Poly K) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_oc (K := K) (Γ := {σ | σ ∈ K}) subset_rfl
  exact ⟨e.trans (sdHomeomorph K).symm.toHomotopyEquiv⟩

/-- **Proposition A.3 of arXiv:1803.11516** (Lemma 3.7, restated). If `Σ` is contractible and the
faces `σ_1, …, σ_k` of `Σ` have contractible links, then `|Σ| ∖ (int(σ_1) ∪ ⋯ ∪ int(σ_k))` is
contractible. -/
theorem proposition_A_3 (hK : IsContractible K) {k : ℕ} (σ : Fin k → Finset (Fin n))
    (hσ : ∀ i, σ i ∈ K) (hlk : ∀ i, IsContractible (link K (σ i))) :
    ContractibleSpace ↥(geomReal K \ ⋃ i, faceInterior (σ i)) := by
  classical
  set D : Finset (Finset (Fin n)) := Finset.univ.image σ
  have hD : ∀ ρ ∈ D, ρ ∈ K ∧ IsContractible (link K ρ) := by
    intro ρ hρ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hρ
    exact ⟨hσ i, hlk i⟩
  have heq : geomReal K \ ⋃ i, faceInterior (σ i) = cellUnion ({ρ | ρ ∈ K} \ ↑D) := by
    ext x
    simp only [geomReal, mem_sdiff, mem_cellUnion, mem_iUnion, mem_ofPred_eq, Finset.mem_coe,
      D, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hx, hxK⟩, hxσ⟩
      exact ⟨hx, hxK, fun ⟨i, hi⟩ => hxσ ⟨i, ⟨hx, hi.symm⟩⟩⟩
    · rintro ⟨hx, hxK, hxσ⟩
      exact ⟨⟨hx, hxK⟩, fun ⟨i, hi⟩ => hxσ ⟨i, hi.2.symm⟩⟩
  rw [heq]
  obtain ⟨e⟩ := nonempty_homotopyEquiv_oc (K := K) (Γ := {ρ | ρ ∈ K} \ ↑D) sdiff_subset
  have := contractibleSpace_oc_sdiff K hK D hD
  exact e.contractibleSpace

end Stars

/-! ### Lemma 3.7 and Proposition 3.2 -/

open Classical in
/-- The code `Σ ∖ Ω` on `n` neurons, for a complex `Σ` on `[n]` and a set `Ω` of faces (the empty
set is not a codeword; this does not change the code-complex realization). -/
def sdiffCode (K : PreAbstractSimplicialComplex (Fin n)) (Ω : Set (Finset (Fin n))) : Code n :=
  Finset.univ.filter fun σ => σ ∈ K ∧ σ ∉ Ω

theorem mem_sdiffCode {K : PreAbstractSimplicialComplex (Fin n)} {Ω : Set (Finset (Fin n))}
    {σ : Finset (Fin n)} : σ ∈ sdiffCode K Ω ↔ σ ∈ K ∧ σ ∉ Ω := by
  classical
  simp [sdiffCode]

/-- **Lemma 3.7 of arXiv:1803.11516.** Let `Σ` be a simplicial complex and `Ω` a set of
non-mandatory faces of `Σ`. If `Σ` is contractible, then so is the code-complex realization of
the code `Σ ∖ Ω`. -/
theorem lemma_3_7 (K : PreAbstractSimplicialComplex (Fin n)) (Ω : Set (Finset (Fin n)))
    (hΩ : Ω ⊆ {σ | σ ∈ K} \ mandatory K) (hK : IsContractible K) :
    ContractibleSpace ↥(⋃ i, codeV (sdiffCode K Ω) i) := by
  classical
  set D : Finset (Finset (Fin n)) := (Set.toFinite Ω).toFinset
  have hD : ∀ ρ ∈ D, ρ ∈ K ∧ IsContractible (link K ρ) := by
    intro ρ hρ
    obtain ⟨hρK, hρm⟩ := hΩ ((Set.toFinite Ω).mem_toFinset.mp hρ)
    exact ⟨hρK, by_contra fun h => hρm ⟨hρK, h⟩⟩
  have heq : ⋃ i, codeV (sdiffCode K Ω) i = cellUnion ({ρ | ρ ∈ K} \ ↑D) := by
    rw [iUnion_codeV]
    congr 1
    ext ρ
    simp only [mem_ofPred_eq, mem_sdiffCode, mem_sdiff, D, Set.Finite.coe_toFinset]
  rw [heq]
  obtain ⟨e⟩ := nonempty_homotopyEquiv_oc (K := K) (Γ := {ρ | ρ ∈ K} \ ↑D) sdiff_subset
  have := contractibleSpace_oc_sdiff K hK D hD
  exact e.contractibleSpace

/-- **Proposition 3.2 of arXiv:1803.11516.** The code-complex realization `V_1, …, V_n` of `C` is
a realization of `C` (with stimulus space `⋃ V_i` if `∅ ∉ C` and `ℝ^n` otherwise). If `C` is
locally good, every nonempty intersection of the sets `V_i` is contractible. -/
theorem proposition_3_2 (C : Code n) :
    (∃ R : Realization C n, R.X = (if ∅ ∈ C then univ else ⋃ i, codeV C i) ∧ R.U = codeV C) ∧
      (C.LocallyGood → ∀ τ : Finset (Fin n), τ.Nonempty → (⋂ i ∈ τ, codeV C i).Nonempty →
        ContractibleSpace ↥(⋂ i ∈ τ, codeV C i)) := by
  refine ⟨⟨codeComplexRealization C, rfl, rfl⟩, fun hC τ hτ hne => ?_⟩
  rw [iInter_codeV hτ] at hne ⊢
  have hΓ : superCodewords C τ ⊆ {σ | σ ∈ C.complex} := fun σ hσ =>
    Code.mem_complex.mpr ⟨hτ.mono hσ.2, σ, hσ.1, subset_rfl⟩
  have hτΔ : τ ∈ C.complex := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hσ, hτσ⟩ := (mem_cellUnion.mp hx).2
    exact Code.mem_complex.mpr ⟨hτ, _, hσ, hτσ⟩
  obtain ⟨e⟩ := nonempty_homotopyEquiv_oc hΓ
  have := contractibleSpace_oc_superCodewords (proposition_2_18.mp hC) τ hτΔ
  exact e.contractibleSpace

/-! ### Remark 3.3 -/

/-- The open face `int(ρ)` lies in the closure of `int(σ)` for `∅ ≠ ρ ⊆ σ`. -/
theorem faceInterior_subset_closure {ρ σ : Finset (Fin n)} (hρ : ρ.Nonempty) (h : ρ ⊆ σ) :
    faceInterior ρ ⊆ closure (faceInterior σ) := by
  intro x hx
  obtain ⟨⟨hb, hbσ⟩, -⟩ := bary_spec (hρ.mono h)
  have hseg : openSegment ℝ x (bary σ) ⊆ faceInterior σ := by
    rintro z ⟨a, b, ha, hb', hab, rfl⟩
    refine ⟨combo_mem_simplexPts hx.1 hb ha.le hb'.le hab, ?_⟩
    rw [posSet_combo hx.1.1 hb.1 ha hb', hx.2, hbσ, Finset.union_eq_right.mpr h]
  exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ x (bary σ)))

/-- A set containing `int(σ)` but not the barycenter of a nonempty face `ρ ⊆ σ` is not closed. -/
theorem not_isClosed_of_faceInterior {S : Set (E n)} {ρ σ : Finset (Fin n)} (hρ : ρ.Nonempty)
    (hρσ : ρ ⊆ σ) (hσ : faceInterior σ ⊆ S) (hρS : bary ρ ∉ S) : ¬ IsClosed S := fun hS =>
  hρS (hS.closure_subset_iff.mpr hσ (faceInterior_subset_closure hρ hρσ (bary_spec hρ).1))

/-- **Remark 3.3 of arXiv:1803.11516**, the sets. In Examples 3.5 and 3.6 (neurons written
`0, 1, 2`), the set `V_1` and the union of the sets `V_i` of the code-complex realization are not
closed. -/
theorem remark_3_3 : ¬ IsClosed (codeV example35 0) ∧ ¬ IsClosed (⋃ i, codeV example35 i) ∧
    ¬ IsClosed (codeV example36 0) ∧ ¬ IsClosed (⋃ i, codeV example36 i) := by
  have hV : ∀ (C : Code 3) (i : Fin 3) (σ : Finset (Fin 3)), σ ∈ C → i ∈ σ →
      faceInterior σ ⊆ codeV C i := fun C i σ hσ hi x hx =>
    mem_codeV.mpr ⟨hx.1, hx.2 ▸ hσ, hx.2 ▸ hi⟩
  have hU : ∀ (C : Code 3) (σ : Finset (Fin 3)), σ ∈ C → faceInterior σ ⊆ ⋃ i, codeV C i :=
    fun C σ hσ x hx => by
      rw [iUnion_codeV]
      exact mem_cellUnion.mpr ⟨hx.1, hx.2 ▸ hσ⟩
  have hVn : ∀ (C : Code 3) (i : Fin 3) (ρ : Finset (Fin 3)), ρ.Nonempty → i ∉ ρ →
      bary ρ ∉ codeV C i := fun C i ρ hρ hi h => by
    have := (mem_codeV.mp h).2.2
    rw [(bary_spec hρ).1.2] at this
    exact hi this
  have hUn : ∀ (C : Code 3) (ρ : Finset (Fin 3)), ρ.Nonempty → ρ ∉ C →
      bary ρ ∉ ⋃ i, codeV C i := fun C ρ hρ hρC h => by
    rw [iUnion_codeV] at h
    have := (mem_cellUnion.mp h).2
    rw [(bary_spec hρ).1.2] at this
    exact hρC this
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_isClosed_of_faceInterior (ρ := {1}) (σ := {0, 1}) (by decide) (by decide)
      (hV _ _ _ (by decide) (by decide)) (hVn _ _ _ (by decide) (by decide))
  · exact not_isClosed_of_faceInterior (ρ := {2}) (σ := {1, 2}) (by decide) (by decide)
      (hU _ _ (by decide)) (hUn _ _ (by decide) (by decide))
  · exact not_isClosed_of_faceInterior (ρ := {2}) (σ := {0, 2}) (by decide) (by decide)
      (hV _ _ _ (by decide) (by decide)) (hVn _ _ _ (by decide) (by decide))
  · exact not_isClosed_of_faceInterior (ρ := {2}) (σ := {0, 2}) (by decide) (by decide)
      (hU _ _ (by decide)) (hUn _ _ (by decide) (by decide))

/-! ### The comparison after Example 3.6 -/

/-- **The comparison of Examples 3.5 and 3.6 of arXiv:1803.11516.** For the code
`{123, 12, 23, 1, 2, ∅}` of Example 3.5 the nonempty intersections of the sets `V_i` are
contractible, as Proposition 3.2 says; for the code `{13, 23, 1, ∅}` of Example 3.6 (neurons
written `0, 1, 2`) the set `V_3` is not connected. -/
theorem examples_3_5_3_6_codeV :
    (∀ τ : Finset (Fin 3), τ.Nonempty → (⋂ i ∈ τ, codeV example35 i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ τ, codeV example35 i)) ∧
    ¬ IsPreconnected (codeV example36 2) := by
  refine ⟨(proposition_3_2 example35).2 example_3_5, fun h => ?_⟩
  have hC : ∀ σ ∈ example36, 2 ∈ σ → (0 ∈ σ ∨ 1 ∈ σ) ∧ ¬ (0 ∈ σ ∧ 1 ∈ σ) := by decide
  have hmem : ∀ σ : Finset (Fin 3), σ ∈ example36 → 2 ∈ σ → bary σ ∈ codeV example36 2 :=
    fun σ hσ h2 => by
      obtain ⟨⟨hx, hxσ⟩, -⟩ := bary_spec ⟨2, h2⟩
      exact mem_codeV.mpr ⟨hx, by rwa [hxσ], by rwa [hxσ]⟩
  have hpos : ∀ σ : Finset (Fin 3), σ.Nonempty → ∀ i, i ∈ σ → 0 < bary σ i := fun σ hσ i hi =>
    mem_posSet.mp (by rw [(bary_spec hσ).1.2]; exact hi)
  obtain ⟨x, hxV, hx0, hx1⟩ := h {x | 0 < x 0} {x | 0 < x 1}
    (isOpen_lt continuous_const (by fun_prop)) (isOpen_lt continuous_const (by fun_prop))
    (fun x hx => by
      obtain ⟨-, hxC, h2⟩ := mem_codeV.mp hx
      rcases (hC _ hxC h2).1 with h | h
      · exact Or.inl (mem_posSet.mp h)
      · exact Or.inr (mem_posSet.mp h))
    ⟨bary {0, 2}, hmem _ (by decide) (by decide), hpos _ (by decide) 0 (by decide)⟩
    ⟨bary {1, 2}, hmem _ (by decide) (by decide), hpos _ (by decide) 1 (by decide)⟩
  obtain ⟨-, hxC, h2⟩ := mem_codeV.mp hxV
  exact (hC _ hxC h2).2 ⟨mem_posSet.mpr hx0, mem_posSet.mpr hx1⟩

end NeuralCodes
