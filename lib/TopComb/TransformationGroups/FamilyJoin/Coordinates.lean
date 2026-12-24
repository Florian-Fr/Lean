module

public import TopComb.TransformationGroups.FamilyJoin.Classifying

/-!
# Coordinates of the join `L * L * ⋯`

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section I.6, pp. 48–50.

* `MilnorJoin.reindex e`: for an injective `e : ℕ → ℕ`, the `G`-map which moves the coordinate
  with index `n` to the index `e n` and puts zeros elsewhere (`reindex_weight`, `reindex_label`,
  `reindex_weight_of_notMem`). For `e n = 2 n` and `e n = 2 n + 1` these are the normal forms
  (6.15); composition with `reindex e` does not change the `G`-homotopy class
  (`equivariantHomotopic_reindex`);
* `exists_numeration_orbitJoin`: for `L = ⨆_α G/H_α`, the open covering of `L * L * ⋯` by the
  `G`-sets `V_{j,α} = p_j⁻¹(G/H_α)` is numerable by `G`-functions ((6.18), Exercise 3).
-/

@[expose] public section

noncomputable section

open Set Topology Function

namespace TopComb

universe u v w

section Reindex

variable {G : Type*} [Group G] {L : Type*} [TopologicalSpace L] [MulAction G L]
  (e : ℕ → ℕ) (he : Injective e)

include he in
private theorem pos_of_extend {w : ℕ → ℝ} {m : ℕ} (hm : 0 < extend e w 0 m) :
    ∃ n, e n = m ∧ 0 < w n := by
  by_cases h : ∃ n, e n = m
  · obtain ⟨n, rfl⟩ := h
    rw [he.extend_apply] at hm
    exact ⟨n, rfl, hm⟩
  · rw [extend_apply' _ _ _ h] at hm
    exact absurd hm (lt_irrefl _)

include he in
theorem pos_invFun_of_extend {w : ℕ → ℝ} {m : ℕ} (hm : 0 < extend e w 0 m) :
    0 < w (invFun e m) := by
  obtain ⟨n, rfl, hn⟩ := pos_of_extend e he hm
  rwa [leftInverse_invFun he n]

variable (G L) in
/-- The `G`-map of the join `L * L * ⋯` into itself which moves the coordinate `t_n x_n` to the
index `e n`, for an injective map `e`; the coordinates outside the image of `e` become zero. -/
def MilnorJoin.reindex : EquivariantMap G (MilnorJoin L) (MilnorJoin L) where
  toFun x :=
    { weight := extend e x.weight 0
      nonneg := fun m => by
        by_cases h : ∃ n, e n = m
        · obtain ⟨n, rfl⟩ := h
          rw [he.extend_apply]
          exact x.nonneg n
        · rw [extend_apply' _ _ _ h]
          exact le_rfl
      finite := by
        rw [support_extend_zero he]
        exact x.finite.image e
      sum := (hasSum_extend_zero he).mpr x.sum
      label := fun m hm => x.label _ (pos_invFun_of_extend e he hm) }
  continuous_toFun := by
    refine MilnorJoin.continuous (fun m => ?_) fun m => ?_
    · by_cases h : ∃ n, e n = m
      · obtain ⟨n, rfl⟩ := h
        simp only [he.extend_apply]
        exact MilnorJoin.continuous_weight n
      · simp only [extend_apply' _ _ _ h]
        exact continuous_const
    · let r : {x : MilnorJoin L // 0 < extend e x.weight 0 m} →
          {x : MilnorJoin L // 0 < x.weight (invFun e m)} :=
        fun x => ⟨x.1, pos_invFun_of_extend e he x.2⟩
      exact (MilnorJoin.continuous_label _).comp (f := r)
        (continuous_subtype_val.subtype_mk _)
  map_smul' _ _ := rfl

theorem MilnorJoin.reindex_weight (x : MilnorJoin L) (n : ℕ) :
    (reindex G L e he x).weight (e n) = x.weight n :=
  he.extend_apply _ _ _

theorem MilnorJoin.reindex_weight_of_notMem (x : MilnorJoin L) {m : ℕ} (hm : m ∉ range e) :
    (reindex G L e he x).weight m = 0 :=
  extend_apply' _ _ _ hm

theorem MilnorJoin.reindex_label (x : MilnorJoin L) (n : ℕ) (h h') :
    (reindex G L e he x).label (e n) h = x.label n h' := by
  have key : ∀ m (hm : 0 < x.weight m), m = n → x.label m hm = x.label n h' := by
    rintro _ _ rfl
    rfl
  exact key _ _ (leftInverse_invFun he n)

/-- Moving the coordinates of a `G`-map `f : Z → L * L * ⋯` along an injection of the indices does
not change its `G`-homotopy class. -/
theorem equivariantHomotopic_reindex {Z : Type*} [TopologicalSpace Z] [MulAction G Z]
    (f : EquivariantMap G Z (MilnorJoin L)) :
    EquivariantHomotopic f ((MilnorJoin.reindex G L e he).comp f) :=
  equivariantHomotopic_of_milnorJoin _ _

end Reindex

section Numeration

variable {G : Type v} [Group G] [TopologicalSpace G] {A : Type w} (H : A → Subgroup G)

/-- The set `V_{j,α} = p_j⁻¹(G/H_α)` of the points of the join `L * L * ⋯`, `L = ⨆_α G/H_α`, whose
`j`-th coordinate is positive and lies in `G/H_α`. -/
def labelSet (j : ℕ) (a : A) : Set (MilnorJoin (Σ a, G ⧸ H a)) :=
  {x | ∃ h : 0 < x.weight j, (x.label j h).1 = a}

theorem isOpen_labelSet (j : ℕ) (a : A) : IsOpen (labelSet H j a) := by
  have hV : IsOpen {l : Σ a, G ⧸ H a | l.1 = a} := by
    convert isOpenMap_sigmaMk (σ := fun a => G ⧸ H a) (i := a) univ isOpen_univ using 1
    ext ⟨b, y⟩
    exact ⟨fun h => by obtain rfl : b = a := h; exact ⟨y, trivial, rfl⟩,
      fun ⟨z, _, hz⟩ => (congrArg Sigma.fst hz).symm⟩
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨j, .inr ⟨_, hV, rfl⟩⟩

/-- **The covering `(V_{j,α})` of `L * L * ⋯` is numerable** (tom Dieck, *Transformation Groups*,
(6.18), Exercise 3): there is a locally finite partition of unity by `G`-functions `ρ_{j,α}` with
`ρ_{j,α}⁻¹ ]0, 1] ⊆ V_{j,α}`. -/
theorem exists_numeration_orbitJoin :
    ∃ ρ : PartitionOfUnity (ℕ × A) (MilnorJoin (Σ a, G ⧸ H a)),
      (∀ j a, support (ρ (j, a)) ⊆ labelSet H j a) ∧
      ∀ i (g : G) x, ρ i (g • x) = ρ i x := by
  let E := MilnorJoin (Σ a, G ⧸ H a)
  let w (j : ℕ) : C(E, ℝ) := ⟨fun x => x.weight j, MilnorJoin.continuous_weight j⟩
  have h0 : ∀ j x, 0 ≤ w j x := fun j x => x.nonneg j
  let s (j : ℕ) (a : A) : C({x : E // 0 < w j x}, ℝ) :=
    (sigmaIndicator (fun a => G ⧸ H a) a).comp
      ⟨fun x => x.1.label j x.2, MilnorJoin.continuous_label j⟩
  have s0 : ∀ j a x, 0 ≤ s j a x := fun j a x => sigmaIndicator_nonneg a _
  have s1 : ∀ j x, HasSum (fun a => s j a x) 1 := fun j x => hasSum_sigmaIndicator _
  let π (i : ℕ × A) : C(E, ℝ) := composedFun w h0 s s0 s1 ⟨i.1, i.2⟩
  have hπ0 : ∀ i x, 0 ≤ π i x := fun i x => extendMul_nonneg x
  have hπ1 (x : E) : HasSum (fun i => π i x) 1 :=
    (Equiv.sigmaEquivProd ℕ A).hasSum_iff.mp
      (hasSum_composedFun w h0 (fun x => x.sum) s s0 s1 x)
  refine ⟨doldPartition hπ0 hπ1, fun j a x hx => ?_, doldPartition_smul hπ0 hπ1 fun i g x => ?_⟩
  · have hne : π (j, a) x ≠ 0 := doldPartition_ne_zero hπ0 hπ1 hx
    have hj : 0 < w j x := by
      by_contra hj
      exact hne (extendMul_of_not_pos hj)
    refine ⟨hj, sigmaIndicator_pos_iff.mp ((s0 j a ⟨x, hj⟩).lt_of_ne' fun h => hne ?_)⟩
    exact (extendMul_of_pos hj).trans (mul_eq_zero_of_right _ h)
  · by_cases hx : 0 < w i.1 x
    · exact (extendMul_of_pos (x := g • x) hx).trans
        (extendMul_of_pos (w := w i.1) (s := s i.1 i.2) (x := x) hx).symm
    · exact (extendMul_of_not_pos (x := g • x) hx).trans (extendMul_of_not_pos hx).symm

end Numeration

end TopComb
