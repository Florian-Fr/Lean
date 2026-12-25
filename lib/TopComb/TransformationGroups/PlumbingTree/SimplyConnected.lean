module

public import Mathlib.Analysis.Convex.Contractible
public import TopComb.TransformationGroups.PlumbingTree.BoundaryConnected
public import TopComb.TransformationGroups.PlumbingTree.ClassesOfPairs

/-!
# A plumbing along a tree is simply connected

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 269: for a
tree `T` and `n ≥ 2` the plumbing `P^{2n}(T)` is simply connected
(`TopComb.GraphPlumbing.simplyConnectedSpace`). It is covered by the interiors of the copies of
`E(τ_n)`, which are homotopy equivalent to `Sⁿ`, and by neighbourhoods of the corners, which are
star-shaped in coordinates and meet the interiors of the copies in star-shaped sets. The result
follows by induction along the tree with van Kampen's theorem.
-/

@[expose] public section

noncomputable section

open Set Metric Topology unitInterval

namespace TopComb

open TangentDisk (nodeChart)

variable {m k : ℕ} {T : SimpleGraph (Fin k)} {v w p : Fin k} {W : Set (Fin k)}

namespace TangentDisk

/-- The multiplication of the tangent vectors by `t ∈ [0, 1]`. -/
def shrink (q : I × TangentDisk (m + 1)) : TangentDisk (m + 1) :=
  mk (q.2.val.1, q.1.1 • q.2.val.2) (by
    obtain ⟨h₁, h₂, h₃⟩ := q.2.val_mem
    refine ⟨h₁, ?_, ?_⟩
    · change (q.1.1 * q.2.val.2.1) ^ 2 + ‖q.1.1 • q.2.val.2.2‖ ^ 2 ≤ 1
      rw [norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_add]
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ q.1.2.1 q.1.2.2)).trans h₂
    · change q.2.val.1.1 * (q.1.1 * q.2.val.2.1) + inner ℝ q.2.val.1.2 (q.1.1 • q.2.val.2.2) = 0
      rw [real_inner_smul_right, mul_left_comm, ← mul_add, h₃, mul_zero])

theorem val_shrink (q : I × TangentDisk (m + 1)) :
    (shrink q).val = (q.2.val.1, q.1.1 • q.2.val.2) := rfl

theorem continuous_shrink : Continuous (shrink (m := m)) :=
  continuous_mk (((continuous_val.comp continuous_snd).fst).prodMk
    ((continuous_subtype_val.comp continuous_fst).smul (continuous_val.comp continuous_snd).snd)) _

/-- **A set of tangent vectors which contains all vectors of norm less than `1`** is homotopy
equivalent to `Sⁿ`, hence simply connected for `n ≥ 2`. -/
theorem simplyConnectedSpace_of_not_isUnit (hm : 1 ≤ m) {A : Set (TangentDisk (m + 1))}
    (hA : ∀ a, ¬ a.IsUnit → a ∈ A) : SimplyConnectedSpace A := by
  let S := sphere (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m + 1)))) 1
  have : SimplyConnectedSpace S := TauCeti.simplyConnectedSpace_sphere (by
    rw [← Module.finrank_eq_rank, (WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod,
      Module.finrank_self, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 2 < 1 + (m + 1))) 0 zero_le_one
  have hS (x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m + 1)))) :
      x ∈ S ↔ x.fst ^ 2 + ‖x.snd‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg x) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, one_pow]
  have h1 (a : TangentDisk (m + 1)) : shrink (1, a) = a :=
    val_injective (by rw [val_shrink, Icc.coe_one, one_smul])
  have hF (t : I) (a : A) : shrink (t, a.1) ∈ A := by
    rcases t.2.2.eq_or_lt with ht | ht
    · obtain rfl : t = 1 := Subtype.ext ht
      exact (h1 a.1).symm ▸ a.2
    · refine hA _ fun (h : (t.1 * _) ^ 2 + ‖t.1 • a.1.val.2.2‖ ^ 2 = 1) => ?_
      rw [norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_add] at h
      nlinarith [t.2.1, sq_nonneg t.1, a.1.val_mem.2.1]
  let f : C(A, S) := ⟨fun a => ⟨WithLp.toLp 2 a.1.val.1, (hS _).2 a.1.val_mem.1⟩,
    ((WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_val.comp continuous_subtype_val).fst).subtype_mk _⟩
  let g : C(S, A) := ⟨fun x => ⟨mk (WithLp.ofLp x.1, 0) ⟨(hS _).1 x.2, by simp, by simp⟩,
      hA _ fun (h : (0 : ℝ) ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 = 1) => by
        simp at h⟩, (continuous_mk (((WithLp.prod_continuous_ofLp 2 _ _).comp
          continuous_subtype_val).prodMk continuous_const) _).subtype_mk _⟩
  have h₁ : (g.comp f).Homotopic (.id _) :=
    ⟨{ toFun := fun q => ⟨shrink (q.1, q.2.1), hF q.1 q.2⟩
       continuous_toFun := (continuous_shrink.comp (continuous_fst.prodMk
         (continuous_subtype_val.comp continuous_snd))).subtype_mk _
       map_zero_left := fun a => Subtype.ext (val_injective (show _ = (a.1.val.1, 0) by
         rw [val_shrink, Icc.coe_zero, zero_smul]))
       map_one_left := fun a => Subtype.ext (h1 a.1) }⟩
  exact (ContinuousMap.HomotopyEquiv.mk f g h₁ (.refl _)).simplyConnectedSpace

end TangentDisk

namespace GraphPlumbing

variable (m T) in
/-- **The interior of the copy `v`**: the points outside the plumbing disks and the vectors of norm
less than `1`. -/
def coreRegion (v : Fin k) : Set (GraphPlumbing m T) := piece v '' (freePart T v ∪ {a | ¬ a.IsUnit})

theorem isOpen_coreRegion (v : Fin k) : IsOpen (coreRegion m T v) := by
  have h : piece v '' {a | ¬ a.IsUnit} = (unitPart m T {v})ᶜ := Set.ext fun z => ⟨by
    rintro ⟨a, ha, rfl⟩ h
    exact ha (piece_mem_unitPart_singleton_self.1 h), fun hz => by
      obtain ⟨a, rfl⟩ := ((unitPart_union_range v).superset (mem_univ z)).resolve_left hz
      exact ⟨a, mt piece_mem_unitPart_singleton_self.2 hz, rfl⟩⟩
  rw [coreRegion, image_union, h]
  exact (isOpen_freeRegion v).union (isClosed_unitPart {v}).isOpen_compl

theorem simplyConnectedSpace_coreRegion (hm : 1 ≤ m) (v : Fin k) :
    SimplyConnectedSpace (coreRegion m T v) :=
  have := TangentDisk.simplyConnectedSpace_of_not_isUnit hm
    (A := freePart T v ∪ {a | ¬ a.IsUnit}) fun _ h => .inr h
  ((isClosedEmbedding_piece v).isEmbedding.homeomorphImage
    (freePart T v ∪ {a | ¬ a.IsUnit})).symm.toHomotopyEquiv.simplyConnectedSpace

/-- **A star-shaped set of coordinates near a corner** has a simply connected image. -/
theorem simplyConnectedSpace_image_edgeMap (ha : T.Adj v w) {S : Set (cornerSet m)}
    (hS : S ⊆ cornerBall m) (h₀ : ∃ q ∈ S, q.1 = 0)
    (h : ∀ q ∈ S, ∀ t : ℝ, 0 ≤ t → t < 1 → ∃ q' ∈ S, q'.1 = t • q.1) :
    SimplyConnectedSpace (edgeMap T v w '' S) := by
  have hstar : StarConvex ℝ 0 (Subtype.val '' S) := starConvex_zero_iff.2 fun _ hq t ht ht' => by
    obtain ⟨q, hq, rfl⟩ := hq
    rcases ht'.eq_or_lt with rfl | ht'
    · exact ⟨q, hq, (one_smul ℝ q.1).symm⟩
    · exact h q hq t ht ht'
  have : ContractibleSpace (Subtype.val '' S) :=
    hstar.contractibleSpace (h₀.elim fun q hq => ⟨q.1, q, hq.1, rfl⟩)
  have hg : IsEmbedding fun q : S => edgeMap T v w q.1 :=
    (isEmbedding_edgeMap_cornerBall (m := m) ha).comp (IsEmbedding.inclusion hS)
  exact ((Homeomorph.setCongr (image_eq_range _ _)).trans (hg.toHomeomorph.symm.trans
    (IsEmbedding.subtypeVal.homeomorphImage S))).toHomotopyEquiv.simplyConnectedSpace

theorem norm_smul_le {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < 1) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖t • x‖ ≤ ‖x‖ :=
  (norm_smul_of_nonneg h₀ x).trans_le (mul_le_of_le_one_left (norm_nonneg x) h₁.le)

theorem simplyConnectedSpace_edgeRegion_plumbing (ha : T.Adj v w) :
    SimplyConnectedSpace (edgeRegion m T v w) :=
  simplyConnectedSpace_image_edgeMap ha subset_rfl
    ⟨⟨0, .inl (by simp)⟩, by simp [cornerBall], rfl⟩ fun q hq t h₀ h₁ =>
      ⟨⟨t • q.1, q.2.imp (norm_smul_le h₀ h₁ _).trans (norm_smul_le h₀ h₁ _).trans⟩,
        ⟨(norm_smul_le h₀ h₁ _).trans_lt hq.1, (norm_smul_le h₀ h₁ _).trans_lt hq.2⟩, rfl⟩

/-- **The neighbourhood of a corner meets the interior of the copy** in the star-shaped set
`|y| < 1`, or `|y| = 1` and `|x| > 1`. -/
theorem isPathConnected_edgeRegion_inter_coreRegion (ha : T.Adj v w) :
    IsPathConnected (edgeRegion m T v w ∩ coreRegion m T v) := by
  let S : Set (cornerSet m) :=
    {q | q ∈ cornerBall m ∧ ‖q.1.2‖ ≤ 1 ∧ (1 < ‖q.1.1‖ ∨ ‖q.1.2‖ < 1)}
  have hS : SimplyConnectedSpace (edgeMap T v w '' S) :=
    simplyConnectedSpace_image_edgeMap ha (fun q hq => hq.1)
      ⟨⟨0, .inl (by simp)⟩, by simp [S, cornerBall], rfl⟩ fun q hq t h₀ h₁ => by
        have h : ‖t • q.1.2‖ < 1 := by
          rw [norm_smul_of_nonneg h₀]
          nlinarith [norm_nonneg q.1.2, hq.2.1]
        exact ⟨⟨t • q.1, .inr h.le⟩, ⟨⟨(norm_smul_le h₀ h₁ _).trans_lt hq.1.1,
          h.trans one_lt_two⟩, h.le, .inr h⟩, rfl⟩
  refine (congrArg IsPathConnected ?_).mp (isPathConnected_iff_pathConnectedSpace.2 inferInstance :
    IsPathConnected (edgeMap T v w '' S))
  ext z
  constructor
  · rintro ⟨q, ⟨hq, h₁, h₂⟩, rfl⟩
    let y : PlumbingDisk m := ⟨q.1.2, mem_closedBall_zero_iff.2 h₁⟩
    refine ⟨⟨q, hq, rfl⟩, nodeChart k w (q.1.1, y), ?_, (edgeMap_of_snd q h₁).symm⟩
    refine h₂.imp (fun h₂ => ?_) fun h₂ h =>
      h₂.ne ((TangentDisk.isUnit_nodeChart_iff w (q.1.1, y)).1 h)
    rintro w' - ⟨⟨x, y'⟩, h⟩
    obtain rfl := TangentDisk.nodeChart_disjoint x.norm_le_two (le_of_lt hq.1) h
    have h₃ : x.1 = q.1.1 := congrArg Prod.fst (TangentDisk.nodeChart_injective w' h)
    exact absurd (h₃ ▸ x.norm_le) (not_le.2 h₂)
  · rintro ⟨⟨q, hq, rfl⟩, a, ha', h⟩
    obtain ⟨y, hy, rfl⟩ := eq_of_edgeMap_eq ha h.symm
    refine ⟨q, ⟨hq, hy ▸ y.norm_le, or_iff_not_imp_left.2 fun h₁ => ?_⟩, rfl⟩
    refine hy ▸ lt_of_le_of_ne y.norm_le fun h₂ => ?_
    rcases ha' with ha' | ha'
    · exact ha' w ha ⟨(⟨q.1.1, mem_closedBall_zero_iff.2 (not_lt.1 h₁)⟩, y), rfl⟩
    · exact ha' ((TangentDisk.isUnit_nodeChart_iff w (q.1.1, y)).2 h₂)

variable (m T) in
/-- The part of the plumbing over a set `W` of vertices: the interiors of the copies and the
neighbourhoods of the corners of the edges in `W`. -/
def openRegion (W : Set (Fin k)) : Set (GraphPlumbing m T) :=
  treeRegion m T W ∪ ⋃ v ∈ W, coreRegion m T v

theorem freeRegion_subset (v : Fin k) : freeRegion m T v ⊆ coreRegion m T v :=
  image_mono subset_union_left

theorem openRegion_inter_edgeRegion (hv : v ∉ W) (hp : p ∈ W) (ha : T.Adj p v) :
    openRegion m T W ∩ edgeRegion m T p v = edgeRegion m T p v ∩ coreRegion m T p := by
  refine Subset.antisymm ?_ fun z h => ⟨.inr (mem_biUnion hp h.2), h.1⟩
  rintro z ⟨hz | hz, hz'⟩
  · exact ⟨hz', freeRegion_subset p ((treeRegion_inter_edgeRegion hv hp ha).subset ⟨hz, hz'⟩).2⟩
  · obtain ⟨w, hw, a, hfa, rfl⟩ := mem_iUnion₂.1 hz
    obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := (piece_mem_image_edgeMap_iff ha).1 hz'
    · exact ⟨hz', a, hfa, rfl⟩
    · exact absurd hw hv

theorem openRegion_union_inter_coreRegion (hv : v ∉ W) (ha : T.Adj p v)
    (h : ∀ w ∈ W, T.Adj w v → w = p) :
    (openRegion m T W ∪ edgeRegion m T p v) ∩ coreRegion m T v =
      edgeRegion m T v p ∩ coreRegion m T v := by
  rw [← edgeRegion_comm ha]
  refine Subset.antisymm ?_ fun z hz => ⟨.inr hz.1, hz.2⟩
  have key {w : Fin k} {b a : TangentDisk (m + 1)} (hw : w ∈ W)
      (hab : piece (T := T) w b = piece v a) : piece v a ∈ edgeRegion m T p v := by
    obtain ⟨hwa, x, y, -, rfl⟩ := (piece_eq_piece_iff (ne_of_mem_of_not_mem hw hv)).1 hab
    obtain rfl := h w hw hwa
    exact (piece_mem_image_edgeMap_iff ha).2
      (.inr ⟨rfl, (y.1, x), y.norm_le.trans_lt one_lt_two, rfl⟩)
  rintro _ ⟨((⟨w, hw, b, -, hz⟩ | ⟨w, hw, w', hw', hww, hz⟩) | hz) | hz, a, hfa, rfl⟩
  · exact ⟨key hw hz, a, hfa, rfl⟩
  · obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := (piece_mem_image_edgeMap_iff hww).1 hz
    · exact absurd hw hv
    · exact absurd hw' hv
  · obtain ⟨w, hw, b, -, hz⟩ := mem_iUnion₂.1 hz
    exact ⟨key hw hz, a, hfa, rfl⟩
  · exact ⟨hz, a, hfa, rfl⟩

/-- **The plumbing `P^{2n}(T)` along a tree is simply connected** for `n = m + 1 ≥ 2` (Bredon,
*Introduction to Compact Transformation Groups*, p. 269). -/
theorem simplyConnectedSpace (hm : 1 ≤ m) (hT : T.IsTree) :
    SimplyConnectedSpace (GraphPlumbing m T) := by
  obtain ⟨r⟩ := hT.connected.nonempty
  have hu {O : Set (GraphPlumbing m T)} (h : SimplyConnectedSpace O) :
    SimplyConnectedSpace ↥(univ ∩ O) := (univ_inter O).symm ▸ h
  have key := isTree_induction hT r
    (P := fun W => SimplyConnectedSpace ↥(univ ∩ openRegion m T W))
    (hu (by
      rw [openRegion, treeRegion_singleton, biUnion_singleton,
        union_eq_right.2 (freeRegion_subset r)]
      exact simplyConnectedSpace_coreRegion hm r))
    fun W v p hv hp ha h hW => by
      rw [show openRegion m T (insert v W) =
          (openRegion m T W ∪ edgeRegion m T p v) ∪ coreRegion m T v by
        ext z
        have := @freeRegion_subset m k T v z
        simp only [openRegion, treeRegion_insert hv hp ha h, biUnion_insert, mem_union]
        tauto]
      have hW' : IsOpen (openRegion m T W) :=
        (isOpen_treeRegion W).union (isOpen_biUnion fun v _ => isOpen_coreRegion v)
      refine simplyConnectedSpace_inter_union (hW'.union (isOpen_image_edgeMap ha))
        (isOpen_coreRegion v) (simplyConnectedSpace_inter_union hW' (isOpen_image_edgeMap ha) hW
          (hu (simplyConnectedSpace_edgeRegion_plumbing ha)) ?_)
        (hu (simplyConnectedSpace_coreRegion hm v)) ?_
      · rw [univ_inter, openRegion_inter_edgeRegion hv hp ha]
        exact isPathConnected_edgeRegion_inter_coreRegion ha
      · rw [univ_inter, openRegion_union_inter_coreRegion hv ha h]
        exact isPathConnected_edgeRegion_inter_coreRegion ha.symm
  rw [openRegion, treeRegion_univ, univ_union, inter_univ] at key
  exact (Homeomorph.Set.univ _).symm.toHomotopyEquiv.simplyConnectedSpace

end GraphPlumbing

end TopComb
