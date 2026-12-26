module

public import TopComb.Laplacian.CauchyBinet
public import TopComb.Simplicial.Garland
public import TopComb.Simplicial.OrientedChains
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# The simplicial matrix tree theorem

Let `S` be a finite complex and `k ≥ 0`. For a set `T` of faces with `k + 2` vertices, that is, of
dimension `d = k + 1`, let `Δ_T` be the complex of `T` and all faces of `S` of dimension at most `k`
(`skeletonWith S T k`). The set `T` is a *spanning tree* of `S` in dimension `d` if `Δ_T` has no
nonzero `d`-cycles and `H̃_{d-1}(Δ_T; ℤ)` is finite (`IsSpanningTree`). For `d = 1` and a connected
graph these are the spanning trees.

Let `U` be a set of faces of dimension `d - 1` without nonzero cycles, for example a spanning tree
of `S` in dimension `d - 1`; for a connected graph this can be a single vertex, the root. The
*reduced Laplacian* `L_U` is the matrix `D D^T`, where `D` is the matrix of the boundary operator
from the `d`-chains to the `(d-1)`-chains, without the rows for the elements of `U`
(`reducedLaplacian`, with weights `x t` of the `d`-faces `t`). Then

`det L_U = c_U² ∑_T (∏_{t ∈ T} x t) |H̃_{d-1}(Δ_T; ℤ)|²`   (`det_reducedLaplacian`),

where the sum is over the spanning trees `T`, and the integer `c_U` (`relTorsion`) is the index of
the group of the boundaries of the chains on `U` in the group of all boundaries of `(d-1)`-chains.
For `d ≥ 2` one has `c_U |H̃_{d-2}(S; ℤ)| = |H̃_{d-2}(Δ_U; ℤ)|` (`relTorsion_mul_card`), so that

`|H̃_{d-2}(S)|² det L_U = |H̃_{d-2}(Δ_U)|² ∑_T (∏_{t ∈ T} x t) |H̃_{d-1}(Δ_T)|²`
(`simplicial_matrix_tree`).

This is the simplicial matrix tree theorem of A. Duval, C. Klivans, J. Martin, *Simplicial
matrix-tree theorems*, Trans. Amer. Math. Soc. 361 (2009) (arXiv:0802.2576), which generalizes
the theorem of G. Kalai, *Enumeration of ℚ-acyclic simplicial complexes*, Israel J. Math. 45 (1983).
No condition on the homology of `S` is needed in this form. The proof uses the Cauchy–Binet formula
and the equation `|det D_T| = c_U |H̃_{d-1}(Δ_T)|` for the maximal minors of the reduced boundary
matrix (`natAbs_det_minor`).
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace TopComb.Laplacian

open SetChain

variable {α : Type*} [LinearOrder α]

/-! ### Definitions -/

/-- The complex of the faces of `S` with at most `k + 1` vertices and of the sets in `T`. -/
def skeletonWith (S : Set (Finset α)) (T : Finset (Finset α)) (k : ℕ) : Set (Finset α) :=
  {s | (s ∈ S ∧ #s ≤ k + 1) ∨ s ∈ T}

/-- A set `T` of faces with `k + 2` vertices is a spanning tree of `S` in dimension `k + 1` if there
are no nonzero cycles supported on `T`, and the reduced integral homology in degree `k` of the
complex of `T` and all faces of dimension at most `k` is finite. -/
structure IsSpanningTree (S : Set (Finset α)) (T : Finset (Finset α)) (k : ℕ) : Prop where
  subset : ∀ t ∈ T, t ∈ S ∧ #t = k + 2
  eq_zero : ∀ z : Finset α →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ T) → bd ℤ z = 0 → z = 0
  finite : Finite (RedHom ℤ (skeletonWith S T k) k)

/-- The group of the boundaries of the integral chains on a family of sets. -/
def boundaryGroup (A : Set (Finset α)) : AddSubgroup (Finset α →₀ ℤ) :=
  ((Finsupp.supported ℤ ℤ A).map (bd ℤ)).toAddSubgroup

/-- The index `c_U` of the group of the boundaries of the chains on `U` in the group of the
boundaries of the chains on all faces with `k + 1` vertices, or `0` if this index is infinite. -/
def relTorsion (S : Set (Finset α)) (U : Finset (Finset α)) (k : ℕ) : ℕ :=
  (boundaryGroup (U : Set (Finset α))).relIndex (boundaryGroup (faces S (k + 1)))

/-! ### Homology and indices -/

omit [LinearOrder α] in
theorem faces_skeletonWith {S : Set (Finset α)} {T : Finset (Finset α)} {k : ℕ}
    (hT : ∀ t ∈ T, t ∈ S ∧ #t = k + 2) :
    faces (skeletonWith S T k) (k + 2) = (T : Set (Finset α)) := by
  ext s
  constructor
  · rintro ⟨⟨-, h1⟩ | h1, h2⟩
    · omega
    · exact h1
  · exact fun h => ⟨Or.inr h, (hT s h).2⟩

omit [LinearOrder α] in
theorem faces_skeletonWith' {S : Set (Finset α)} {T : Finset (Finset α)} {k : ℕ}
    (hT : ∀ t ∈ T, t ∈ S ∧ #t = k + 2) :
    faces (skeletonWith S T k) (k + 1) = faces S (k + 1) := by
  ext s
  constructor
  · rintro ⟨⟨h1, -⟩ | h1, h2⟩
    · exact ⟨h1, h2⟩
    · have := (hT s h1).2; omega
  · exact fun h => ⟨Or.inl ⟨h.1, h.2.le⟩, h.2⟩

/-- The number of elements of the reduced homology group is the index of the boundaries in the
cycles. Both numbers are `0` if the group is infinite. -/
theorem card_redHom (S : Set (Finset α)) (k : ℕ) : Nat.card (RedHom ℤ S k) =
    (boundaryGroup (faces S (k + 2))).relIndex (cycles ℤ S k).toAddSubgroup := by
  rw [AddSubgroup.relIndex, AddSubgroup.index]
  refine (Nat.card_congr ?_).symm
  refine (QuotientAddGroup.quotientAddEquivOfEq ?_).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (homClass ℤ S k).toAddMonoidHom
      (homClass_surjective k)) |>.toEquiv
  ext z
  rw [AddMonoidHom.mem_ker]
  exact (homClass_eq_zero_iff (z := z)).symm

/-- The projection of the chains to the functions on a finite set of faces. -/
def rowMap (A : Finset (Finset α)) : (Finset α →₀ ℤ) →+ (A → ℤ) where
  toFun c s := c s
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The index of the projection of a group of cycles. -/
theorem index_map_rowMap {S : Set (Finset α)} {k : ℕ} {U A : Finset (Finset α)}
    (hU : ∀ u ∈ U, u ∈ faces S (k + 1)) (hA : ∀ s, s ∈ A ↔ s ∈ faces S (k + 1) ∧ s ∉ U)
    (hU0 : ∀ z : Finset α →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ U) → bd ℤ z = 0 → z = 0)
    {B : AddSubgroup (Finset α →₀ ℤ)} (hB : B ≤ (cycles ℤ S k).toAddSubgroup) :
    (B.map (rowMap A)).index =
      relTorsion S U k * B.relIndex (cycles ℤ S k).toAddSubgroup := by
  classical
  set Z := (cycles ℤ S k).toAddSubgroup with hZ
  set C := (Finsupp.supported ℤ ℤ (faces S (k + 1))).toAddSubgroup with hC
  have hmC : ∀ c, c ∈ C ↔ ∀ s, c s ≠ 0 → s ∈ faces S (k + 1) := fun c => supp_iff (S := S) ℤ
  have hZC : Z ≤ C := fun c hc => hc.1
  have hmZ : ∀ c, c ∈ Z ↔ c ∈ C ∧ bd ℤ c = 0 := fun c => Iff.rfl
  -- chains with the same projection differ by a chain on `U`
  have key : ∀ c ∈ C, ∀ c' ∈ C, rowMap A c = rowMap A c' → ∀ s, (c - c') s ≠ 0 → s ∈ U := by
    intro c hc c' hc' h s hs
    by_contra hsU
    by_cases hsF : s ∈ faces S (k + 1)
    · refine hs ?_
      rw [Finsupp.sub_apply, sub_eq_zero]
      exact congrFun h ⟨s, (hA s).2 ⟨hsF, hsU⟩⟩
    · refine hs ?_
      rw [Finsupp.sub_apply, not_not.1 fun h => hsF ((hmC c).1 hc s h),
        not_not.1 fun h => hsF ((hmC c').1 hc' s h), sub_zero]
  have hrow : ∀ u : Finset α →₀ ℤ, (∀ s, u s ≠ 0 → s ∈ U) → rowMap A u = 0 := fun u hu => by
    funext s
    by_contra h
    exact ((hA s).1 s.2).2 (hu s h)
  have hCtop : C.map (rowMap A) = ⊤ := by
    refine top_unique fun f _ => ⟨∑ s : A, Finsupp.single (s : Finset α) (f s), ?_, ?_⟩
    · refine sum_mem fun s _ => ?_
      refine (hmC _).2 fun t ht => ?_
      rw [Finsupp.single_apply] at ht
      split_ifs at ht with h
      · rw [← h]; exact ((hA s).1 s.2).1
      · exact absurd rfl ht
    · funext t
      change (∑ s : A, Finsupp.single (s : Finset α) (f s)) (t : Finset α) = f t
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single t]
      · simp
      · intro s _ hst
        rw [Finsupp.single_apply, ite_eq_right fun h => hst (Subtype.ext h)]
      · simp
  -- the projection is injective on the cycles
  have h1 : (B.map (rowMap A)).relIndex (Z.map (rowMap A)) = B.relIndex Z := by
    rw [← AddSubgroup.relIndex_comap, ← AddSubgroup.inf_relIndex_right]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨b, hb, hbz⟩, hz⟩
      have h2 := hU0 (b - z) (key b (hZC (hB hb)) z (hZC hz) hbz) (by
        rw [map_sub, ((hmZ b).1 (hB hb)).2, ((hmZ z).1 hz).2, sub_zero])
      rwa [← sub_eq_zero.1 h2]
    · exact fun hz => ⟨⟨z, hz, rfl⟩, hB hz⟩
  have h2 : (Z.map (rowMap A)).relIndex (C.map (rowMap A)) = relTorsion S U k := by
    have h3 : boundaryGroup (faces S (k + 1)) = C.map (bd ℤ).toAddMonoidHom := rfl
    rw [relTorsion, h3, ← AddSubgroup.relIndex_comap, ← AddSubgroup.relIndex_comap,
      ← AddSubgroup.inf_relIndex_right, ← AddSubgroup.inf_relIndex_right (AddSubgroup.comap _ _)]
    congr 1
    ext c
    constructor
    · rintro ⟨⟨z, hz, hzc⟩, hc⟩
      refine ⟨⟨c - z, ?_, ?_⟩, hc⟩
      · change c - z ∈ Finsupp.supported ℤ ℤ (U : Set (Finset α))
        rw [Finsupp.mem_supported]
        exact fun s hs => key c hc z (hZC hz) hzc.symm s (Finsupp.mem_support_iff.1 hs)
      · change bd ℤ (c - z) = bd ℤ c
        rw [map_sub, ((hmZ z).1 hz).2, sub_zero]
    · rintro ⟨⟨u, hu, huc⟩, hc⟩
      have hu' : ∀ s, u s ≠ 0 → s ∈ U := fun s hs =>
        (Finsupp.mem_supported ℤ u).1 hu (Finsupp.mem_support_iff.2 hs)
      have huC : u ∈ C := (hmC u).2 fun s hs => hU s (hu' s hs)
      refine ⟨⟨c - u, (hmZ _).2 ⟨sub_mem hc huC, ?_⟩, ?_⟩, hc⟩
      · rw [map_sub, sub_eq_zero]; exact huc.symm
      · rw [map_sub, hrow u hu', sub_zero]
  rw [← AddSubgroup.relIndex_top_right, ← hCtop, ← AddSubgroup.relIndex_mul_relIndex _ _ _
    (AddSubgroup.map_mono hB) (AddSubgroup.map_mono hZC), h1, h2, mul_comm]

/-- For `d = k + 2 ≥ 2` the index `c_U` satisfies `c_U |H̃_k(S; ℤ)| = |H̃_k(Δ_U; ℤ)|`, where `Δ_U`
is the complex of `U` and all faces of dimension at most `k`. -/
theorem relTorsion_mul_card {S : Set (Finset α)} (hS : IsLowerSet S) {k : ℕ}
    {U : Finset (Finset α)} (hU : ∀ u ∈ U, u ∈ S ∧ #u = k + 2) :
    relTorsion S U (k + 1) * Nat.card (RedHom ℤ S k) =
      Nat.card (RedHom ℤ (skeletonWith S U k) k) := by
  have h1 : cycles ℤ (skeletonWith S U k) k = cycles ℤ S k := by
    rw [cycles, cycles, faces_skeletonWith' hU]
  rw [card_redHom, card_redHom, h1, faces_skeletonWith hU, relTorsion]
  refine AddSubgroup.relIndex_mul_relIndex _ _ _ ?_ ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨c, Finsupp.supported_mono (fun u hu => hU u hu) hc, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact bd_mem_cycles (fun s hs t ht => hS ht hs) hc

/-! ### The minors of the reduced boundary matrix -/

/-- The boundary of a chain on a finite set of faces. -/
theorem bd_eq_sum {T : Finset (Finset α)} {c : Finset α →₀ ℤ} (hc : ∀ s, c s ≠ 0 → s ∈ T) :
    bd ℤ c = ∑ t ∈ T, c t • bdFace ℤ t := by
  rw [bd, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_subset (fun s hs => hc s (Finsupp.mem_support_iff.1 hs)) fun s _ hs => ?_
  rw [Finsupp.notMem_support_iff.1 hs, zero_smul]

/-- The columns of a minor of the boundary matrix span the projection of the group of
boundaries. -/
theorem range_minor (A T : Finset (Finset α)) {ι : Type*} [Fintype ι] (e : ι ≃ T) :
    (LinearMap.range (Matrix.of fun (s : A) (i : ι) =>
      bdFace ℤ (e i : Finset α) (s : Finset α)).mulVecLin).toAddSubgroup =
        (boundaryGroup (T : Set (Finset α))).map (rowMap A) := by
  classical
  have h1 : ∀ c : Finset α →₀ ℤ, (∀ s, c s ≠ 0 → s ∈ T) → (Matrix.of fun (s : A) (i : ι) =>
      bdFace ℤ (e i : Finset α) (s : Finset α)).mulVecLin (fun i => c (e i)) =
        rowMap A (bd ℤ c) := by
    intro c hc
    funext s
    rw [bd_eq_sum hc]
    change ∑ i, bdFace ℤ (e i : Finset α) (s : Finset α) * c (e i) =
      (∑ t ∈ T, c t • bdFace ℤ t) (s : Finset α)
    rw [Finsupp.finsetSum_apply, ← Finset.sum_coe_sort T]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]
  ext f
  constructor
  · rintro ⟨y, rfl⟩
    let c : Finset α →₀ ℤ := ∑ i, Finsupp.single (e i : Finset α) (y i)
    have hcy : ∀ i, c (e i) = y i := fun i => by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [Finsupp.single_apply, ite_eq_right fun h => hji (e.injective (Subtype.ext h))]
      · simp
    have hc : ∀ s, c s ≠ 0 → s ∈ T := fun s hs => by
      by_contra h
      refine hs ?_
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finsupp.single_apply, ite_eq_right]
      rintro rfl
      exact h (e i).2
    refine ⟨bd ℤ c, ⟨c, ?_, rfl⟩, ?_⟩
    · exact (Finsupp.mem_supported ℤ c).2 fun s hs => hc s (Finsupp.mem_support_iff.1 hs)
    · rw [← h1 c hc]
      exact congrArg _ (funext hcy)
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, h1 c fun s hs => (Finsupp.mem_supported ℤ c).1 hc (Finsupp.mem_support_iff.2 hs)⟩

/-- **The maximal minors of the reduced boundary matrix**: `|det D_T| = c_U |H̃_k(Δ_T; ℤ)|`, where
the right side is `0` if the homology group is infinite. -/
theorem natAbs_det_minor {S : Set (Finset α)} (hS : IsLowerSet S) {k : ℕ}
    {U A T : Finset (Finset α)} (hU : ∀ u ∈ U, u ∈ faces S (k + 1))
    (hA : ∀ s, s ∈ A ↔ s ∈ faces S (k + 1) ∧ s ∉ U)
    (hU0 : ∀ z : Finset α →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ U) → bd ℤ z = 0 → z = 0)
    (hT : ∀ t ∈ T, t ∈ S ∧ #t = k + 2) (e : A ≃ T) :
    (Matrix.of fun s i : A => bdFace ℤ (e i : Finset α) (s : Finset α)).det.natAbs =
      relTorsion S U k * Nat.card (RedHom ℤ (skeletonWith S T k) k) := by
  have h1 : cycles ℤ (skeletonWith S T k) k = cycles ℤ S k := by
    rw [cycles, cycles, faces_skeletonWith' hT]
  rw [natAbs_det_eq_card_quotient, card_redHom, h1, faces_skeletonWith hT,
    ← index_map_rowMap hU hA hU0, ← range_minor A T e]
  · rfl
  · rintro _ ⟨c, hc, rfl⟩
    refine bd_mem_cycles (fun s hs t ht => hS ht hs) ?_
    exact Finsupp.supported_mono (fun t ht => hT t ht) hc

/-- A set `T` of faces with a nonzero maximal minor carries no nonzero cycles. -/
theorem eq_zero_of_minor_ne_zero {A T : Finset (Finset α)} (e : A ≃ T)
    (h : (Matrix.of fun s i : A => bdFace ℤ (e i : Finset α) (s : Finset α)).det ≠ 0)
    {z : Finset α →₀ ℤ} (hz : ∀ s, z s ≠ 0 → s ∈ T) (hbd : bd ℤ z = 0) : z = 0 := by
  have h1 : (Matrix.of fun s i : A => bdFace ℤ (e i : Finset α) (s : Finset α)) *ᵥ
      (fun i => z (e i)) = 0 := by
    funext s
    change ∑ i, bdFace ℤ (e i : Finset α) (s : Finset α) * z (e i) = 0
    have h2 : (bd ℤ z) (s : Finset α) = 0 := by rw [hbd]; rfl
    rw [bd_eq_sum hz, Finsupp.finsetSum_apply, ← Finset.sum_coe_sort T] at h2
    refine Eq.trans (Fintype.sum_equiv e _ _ fun i => ?_) h2
    rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have h2 := eq_zero_of_mulVec_eq_zero h h1
  ext s
  by_contra hs
  have h3 := congrFun h2 (e.symm ⟨s, hz s hs⟩)
  simp only [Equiv.apply_symm_apply] at h3
  exact hs h3

/-- All spanning trees have the same number of faces, the number of rows of the reduced boundary
matrix for a set `U` with `c_U ≠ 0`. -/
theorem IsSpanningTree.card_eq {S : Set (Finset α)} (hS : IsLowerSet S) {k : ℕ}
    {U A T : Finset (Finset α)} (hU : ∀ u ∈ U, u ∈ faces S (k + 1))
    (hA : ∀ s, s ∈ A ↔ s ∈ faces S (k + 1) ∧ s ∉ U)
    (hU0 : ∀ z : Finset α →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ U) → bd ℤ z = 0 → z = 0)
    (hc : relTorsion S U k ≠ 0) (hT : IsSpanningTree S T k) : #T = #A := by
  classical
  set M := Matrix.of fun (s : A) (i : T) => bdFace ℤ (i : Finset α) (s : Finset α) with hM
  have h1 : cycles ℤ (skeletonWith S T k) k = cycles ℤ S k := by
    rw [cycles, cycles, faces_skeletonWith' hT.subset]
  have hBZ : boundaryGroup (T : Set (Finset α)) ≤ (cycles ℤ S k).toAddSubgroup := by
    rintro _ ⟨c, hc, rfl⟩
    refine bd_mem_cycles (fun s hs t ht => hS ht hs) ?_
    exact Finsupp.supported_mono (fun t ht => hT.subset t ht) hc
  have h2 := index_map_rowMap hU hA hU0 hBZ
  rw [← faces_skeletonWith hT.subset, ← h1, ← card_redHom, faces_skeletonWith hT.subset,
    ← range_minor A T (Equiv.refl _)] at h2
  have h3 : Nat.card ((A → ℤ) ⧸ LinearMap.range M.mulVecLin) ≠ 0 := by
    have := hT.finite
    exact h2.trans_ne (mul_ne_zero hc Nat.card_pos.ne')
  have h4 : Finite ((A → ℤ) ⧸ LinearMap.range M.mulVecLin) := Nat.finite_of_card_ne_zero h3
  have h5 : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    -- a chain on `T` with projected boundary zero has boundary zero
    let c : Finset α →₀ ℤ := ∑ i : T, Finsupp.single (i : Finset α) (y i)
    have hcy : ∀ i : T, c i = y i := fun i => by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [Finsupp.single_apply, ite_eq_right fun h => hji (Subtype.ext h)]
      · simp
    have hcT : ∀ s, c s ≠ 0 → s ∈ T := fun s hs => by
      by_contra h
      refine hs ?_
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finsupp.single_apply, ite_eq_right]
      rintro rfl
      exact h i.2
    have hcZ : bd ℤ c ∈ cycles ℤ S k := hBZ ⟨c,
      (Finsupp.mem_supported ℤ c).2 fun s hs => hcT s (Finsupp.mem_support_iff.1 hs), rfl⟩
    have hc0 : bd ℤ c = 0 := by
      refine hU0 _ (fun s hs => ?_) (bd_bd ℤ c)
      by_contra hsU
      have hsA : s ∈ A := (hA s).2 ⟨(supp_iff ℤ).1 hcZ.1 s hs, hsU⟩
      refine hs ?_
      have h6 := congrFun hy ⟨s, hsA⟩
      rw [bd_eq_sum hcT, Finsupp.finsetSum_apply, ← Finset.sum_coe_sort T]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h6
      rw [Finsupp.smul_apply, smul_eq_mul, hcy, mul_comm]
      rfl
    have h7 := hT.eq_zero c hcT hc0
    funext i
    rw [← hcy i, h7]
    rfl
  have h6 : Module.finrank ℤ (LinearMap.range M.mulVecLin) = Module.finrank ℤ (A → ℤ) := by
    have h7 := (LinearMap.range M.mulVecLin).finrank_quotient_add_finrank
    have h8 : Module.finrank ℤ ((A → ℤ) ⧸ LinearMap.range M.mulVecLin) = 0 := by
      refine Module.finrank_eq_zero_iff_isTorsion.2 fun x => ?_
      exact ⟨⟨(Nat.card _ : ℤ), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 h3)⟩, by
        change (Nat.card _ : ℤ) • x = 0
        rw [natCast_zsmul]; exact card_nsmul_eq_zero'⟩
    omega
  rw [LinearMap.finrank_range_of_inj h5, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at h6
  exact h6

/-! ### The theorem -/

theorem bdFace_intCast (R : Type*) [CommRing R] (t s : Finset α) :
    bdFace R t s = ((bdFace ℤ t s : ℤ) : R) := by
  rw [bdFace_apply, bdFace_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp [sgn]

variable [Fintype α]

/-- **The reduced Laplacian** of `S` on the faces with `k + 1` vertices that are not in `U`, with
the weights `x t` of the faces `t` with `k + 2` vertices: the matrix `D · diag(x) · Dᵀ`, where the
entry of `D` at `(s, t)` is the coefficient of `s` in the boundary of `t`. -/
def reducedLaplacian (R : Type*) [CommRing R] (S : Set (Finset α)) (U : Finset (Finset α)) (k : ℕ)
    (x : Finset α → R) :
    Matrix ↥(facesFin S (k + 1) \ U) ↥(facesFin S (k + 1) \ U) R :=
  Matrix.of fun s s' => ∑ t ∈ facesFin S (k + 2),
    x t * (bdFace R t (s : Finset α) * bdFace R t (s' : Finset α))

open Classical in
/-- The reduced Laplacian is a product `D · diag(x) · Dᵀ`. The columns of `D` are indexed by all
finite sets, and the weight is `0` for the sets that are not faces with `k + 2` vertices. -/
theorem reducedLaplacian_eq_mul (R : Type*) [CommRing R] (S : Set (Finset α))
    (U : Finset (Finset α)) (k : ℕ) (x : Finset α → R) :
    reducedLaplacian R S U k x =
      (Matrix.of fun (s : ↥(facesFin S (k + 1) \ U)) (t : Finset α) => bdFace R t (s : Finset α)) *
        diagonal (fun t => if t ∈ facesFin S (k + 2) then x t else 0) *
        (Matrix.of fun (s : ↥(facesFin S (k + 1) \ U)) (t : Finset α) =>
          bdFace R t (s : Finset α))ᵀ := by
  ext s s'
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, Matrix.of_apply, reducedLaplacian]
  rw [← Finset.sum_subset (Finset.subset_univ (facesFin S (k + 2)))]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [ite_eq_left ht]; ring
  · intro t _ ht
    rw [ite_eq_right ht]; ring

/-- **The simplicial matrix tree theorem**, as a sum over all sets `T` of faces with `k + 2`
vertices that have as many elements as the reduced Laplacian has rows. -/
theorem det_reducedLaplacian_eq_sum_powersetCard (R : Type*) [CommRing R] {S : Set (Finset α)}
    (hS : IsLowerSet S) {k : ℕ} {U : Finset (Finset α)} (hU : ∀ u ∈ U, u ∈ faces S (k + 1))
    (hU0 : ∀ z : Finset α →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ U) → bd ℤ z = 0 → z = 0)
    (x : Finset α → R) :
    (reducedLaplacian R S U k x).det = (relTorsion S U k : R) ^ 2 *
      ∑ T ∈ (facesFin S (k + 2)).powersetCard #(facesFin S (k + 1) \ U),
        (∏ t ∈ T, x t) * (Nat.card (RedHom ℤ (skeletonWith S T k) k) : R) ^ 2 := by
  classical
  set A := facesFin S (k + 1) \ U with hAdef
  have hA : ∀ s, s ∈ A ↔ s ∈ faces S (k + 1) ∧ s ∉ U := fun s => by
    rw [hAdef, Finset.mem_sdiff, mem_facesFin]; rfl
  let D : Matrix A (Finset α) R := Matrix.of fun s t => bdFace R t (s : Finset α)
  let y : Finset α → R := fun t => if t ∈ facesFin S (k + 2) then x t else 0
  have h1 : reducedLaplacian R S U k x = D * diagonal y * Dᵀ := by
    rw [reducedLaplacian_eq_mul R S U k x]
  have e : ∀ T : {T : Finset (Finset α) // #T = Fintype.card A}, A ≃ T.1 := fun T =>
    Fintype.equivOfCardEq (by rw [Fintype.card_coe T.1, T.2])
  rw [h1, det_mul_diagonal_mul_transpose D y e, Finset.mul_sum]
  -- the summands as a function of the set `T`
  let G : Finset (Finset α) → R := fun T => (relTorsion S U k : R) ^ 2 *
    ((∏ t ∈ T, y t) * (Nat.card (RedHom ℤ (skeletonWith S T k) k) : R) ^ 2)
  have hG0 : ∀ T, ¬ T ⊆ facesFin S (k + 2) → ∏ t ∈ T, y t = 0 := fun T hT => by
    obtain ⟨t, ht, ht'⟩ := Finset.not_subset.1 hT
    exact Finset.prod_eq_zero ht (ite_eq_right ht')
  have h2 : ∀ T : {T : Finset (Finset α) // #T = Fintype.card A}, (∏ t ∈ T.1, y t) *
      (D.submatrix id fun i => (e T i : Finset α)).det ^ 2 = G T.1 := by
    intro T
    by_cases hT : T.1 ⊆ facesFin S (k + 2)
    · have h3 := natAbs_det_minor hS hU hA hU0 (fun t ht => mem_facesFin.1 (hT ht)) (e T)
      have h4 : (D.submatrix id fun i => (e T i : Finset α)).det =
          (((Matrix.of fun s i : A =>
            bdFace ℤ (e T i : Finset α) (s : Finset α)).det : ℤ) : R) := by
        rw [Int.cast_det]
        congr 1
        ext s i
        exact bdFace_intCast R _ _
      have h5 := congrArg (fun m : ℕ => ((m : ℤ) : R) ^ 2) h3
      rw [← Int.cast_pow, Int.natAbs_sq, Int.cast_pow, ← h4] at h5
      rw [h5]
      simp only [G]
      push_cast
      ring
    · simp only [G]
      rw [hG0 _ hT, zero_mul, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl fun T _ => h2 T, ← Finset.sum_subtype
    (univ.filter fun T : Finset (Finset α) => #T = Fintype.card A) (by simp) G]
  symm
  refine (Finset.sum_congr rfl fun T hT => ?_).trans (Finset.sum_subset (fun T hT => ?_)
    fun T hT hT' => ?_)
  · simp only [G]
    congr 2
    exact Finset.prod_congr rfl fun t ht =>
      (ite_eq_left ((Finset.mem_powersetCard.1 hT).1 ht)).symm
  · rw [Finset.mem_filter, Fintype.card_coe]
    exact ⟨Finset.mem_univ _, (Finset.mem_powersetCard.1 hT).2⟩
  · rw [Finset.mem_filter, Fintype.card_coe] at hT
    simp only [G]
    rw [hG0 T fun h => hT' (Finset.mem_powersetCard.2 ⟨h, hT.2⟩), zero_mul, mul_zero]

open Classical in
/-- The spanning trees of `S` in dimension `k + 1`, as sets of faces with `k + 2` vertices. -/
def spanningTrees (S : Set (Finset α)) (k : ℕ) : Finset (Finset (Finset α)) :=
  univ.filter fun T => IsSpanningTree S T k

theorem mem_spanningTrees {S : Set (Finset α)} {k : ℕ} {T : Finset (Finset α)} :
    T ∈ spanningTrees S k ↔ IsSpanningTree S T k := by
  classical
  simp [spanningTrees]

/-- **The simplicial matrix tree theorem** (Duval, Klivans, Martin, after Kalai): the determinant of
the reduced Laplacian is `c_U² ∑_T (∏_{t ∈ T} x t) |H̃_k(Δ_T; ℤ)|²`, where the sum is over the
spanning trees `T` of `S` in dimension `k + 1`. The set `U` of faces with `k + 1` vertices is
required to have no nonzero cycles. -/
theorem det_reducedLaplacian (R : Type*) [CommRing R] {S : Set (Finset α)}
    (hS : IsLowerSet S) {k : ℕ} {U : Finset (Finset α)} (hU : ∀ u ∈ U, u ∈ faces S (k + 1))
    (hU0 : ∀ z : Finset α →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ U) → bd ℤ z = 0 → z = 0)
    (x : Finset α → R) :
    (reducedLaplacian R S U k x).det = (relTorsion S U k : R) ^ 2 *
      ∑ T ∈ spanningTrees S k,
        (∏ t ∈ T, x t) * (Nat.card (RedHom ℤ (skeletonWith S T k) k) : R) ^ 2 := by
  classical
  rw [det_reducedLaplacian_eq_sum_powersetCard R hS hU hU0]
  by_cases hc : relTorsion S U k = 0
  · rw [hc, Nat.cast_zero, zero_pow two_ne_zero, zero_mul, zero_mul]
  have hA : ∀ s, s ∈ facesFin S (k + 1) \ U ↔ s ∈ faces S (k + 1) ∧ s ∉ U := fun s => by
    rw [Finset.mem_sdiff, mem_facesFin]; rfl
  congr 1
  symm
  refine Finset.sum_subset (fun T hT => ?_) fun T hT hT' => ?_
  · rw [mem_spanningTrees] at hT
    exact Finset.mem_powersetCard.2 ⟨fun t ht => mem_facesFin.2 (hT.subset t ht),
      hT.card_eq hS hU hA hU0 hc⟩
  · obtain ⟨hT1, hT2⟩ := Finset.mem_powersetCard.1 hT
    have hT3 : ∀ t ∈ T, t ∈ S ∧ #t = k + 2 := fun t ht => mem_facesFin.1 (hT1 ht)
    have h1 : Nat.card (RedHom ℤ (skeletonWith S T k) k) = 0 := by
      by_contra h
      have e : ↥(facesFin S (k + 1) \ U) ≃ T :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hT2])
      have h2 := natAbs_det_minor hS hU hA hU0 hT3 e
      refine hT' (mem_spanningTrees.2 ⟨hT3, fun z hz hbd => ?_, Nat.finite_of_card_ne_zero h⟩)
      refine eq_zero_of_minor_ne_zero e (fun h3 => ?_) hz hbd
      rw [h3, Int.natAbs_zero] at h2
      exact mul_ne_zero hc h h2.symm
    rw [h1, Nat.cast_zero, zero_pow two_ne_zero, mul_zero]

/-- **The simplicial matrix tree theorem** in terms of homology: for a set `U` of faces with `k + 2`
vertices without nonzero cycles, for example a spanning tree of `S` in dimension `k + 1`,
`|H̃_k(S)|² det L_U = |H̃_k(Δ_U)|² ∑_T (∏_{t ∈ T} x t) |H̃_{k+1}(Δ_T)|²`, where the sum is over the
spanning trees `T` of `S` in dimension `k + 2` and the homology has integer coefficients. (The
number `|H̃|` is `0` for infinite groups.) -/
theorem simplicial_matrix_tree (R : Type*) [CommRing R] {S : Set (Finset α)}
    (hS : IsLowerSet S) {k : ℕ} {U : Finset (Finset α)} (hU : ∀ u ∈ U, u ∈ S ∧ #u = k + 2)
    (hU0 : ∀ z : Finset α →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ U) → bd ℤ z = 0 → z = 0)
    (x : Finset α → R) :
    (Nat.card (RedHom ℤ S k) : R) ^ 2 * (reducedLaplacian R S U (k + 1) x).det =
      (Nat.card (RedHom ℤ (skeletonWith S U k) k) : R) ^ 2 *
        ∑ T ∈ spanningTrees S (k + 1),
          (∏ t ∈ T, x t) * (Nat.card (RedHom ℤ (skeletonWith S T (k + 1)) (k + 1)) : R) ^ 2 := by
  rw [det_reducedLaplacian R hS (fun u hu => hU u hu) hU0, ← relTorsion_mul_card hS hU]
  push_cast
  ring

end TopComb.Laplacian
