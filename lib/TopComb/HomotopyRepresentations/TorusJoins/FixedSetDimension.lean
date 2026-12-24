module

public import TopComb.EquivariantHomotopy.HomotopyRep.CellDimension
public import TopComb.EquivariantHomotopy.HomotopyRep.JoinRepresentation
public import TopComb.EquivariantHomotopy.TorusRepInfinite.OrbitDimension
public import TopComb.HomotopyRepresentations.TorusJoins.AttachmentChains
public import TopComb.HomotopyRepresentations.TorusJoins.QuotientDimension

/-!
# The dimension of the fixed sets of a complex of a torus

Let `X` be a complex of a compact commutative Lie group `T`. The fixed set of `H` is the union of
the cells `T/K × D^m` with `H ≤ K`. So its covering dimension is the maximum of the numbers
`m + dim T/K` for these cells.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Metric

universe u

namespace TopComb.TorusRep

open HomotopyRep

section Pieces

variable {T : Type u} [CommGroup T] [TopologicalSpace T] [CompactSpace T]
  (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)

include hT

/-- The dimension of the product of `T/K` with a ball. -/
theorem hasCoveringDimLT_quotient_ball_iff {K : Subgroup T} (hK : IsClosed (K : Set T)) (m : ℕ)
    {r : ℝ} (hr : 0 < r) (N : ℕ) :
    HasCoveringDimLT ((T ⧸ K) × closedBall (0 : Fin m → ℝ) r) N ↔ m + quotDim K < N := by
  have := hT.isTopologicalGroup
  have := hT.t2Space
  have : IsClosed (K : Set T) := hK
  have hq := (quotDim_spec hT hK).2
  have := (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
    (X := T ⧸ K) fun q => ⟨_, hq q⟩).1
  have hm (v : Fin m → ℝ) : IsLocallyEuclideanAt v m := by
    have := isLocallyEuclideanAt_finiteDimensional v
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  have hE := coveringDim_eq_of_forall_isLocallyEuclideanAt
    (X := (T ⧸ K) × (Fin m → ℝ)) (m := quotDim K + m) fun x => (hq x.1).prod (hm x.2)
  let P := (T ⧸ K) × closedBall (0 : Fin m → ℝ) r
  let i : P → (T ⧸ K) × (Fin m → ℝ) := Prod.map id Subtype.val
  have hi : IsClosedEmbedding i := IsClosedEmbedding.id.prodMap
    isClosed_closedBall.isClosedEmbedding_subtypeVal
  have h₁ : coveringDim P ≤ (m + quotDim K : ℕ) := by
    rw [add_comm m, ← hE]
    exact hi.isEmbedding.coveringDim_le
  have h₂ : ((m + quotDim K : ℕ) : WithBot ℕ∞) ≤ coveringDim P := by
    let j : (T ⧸ K) × ball (0 : Fin m → ℝ) r → P := Prod.map id (inclusion ball_subset_closedBall)
    have hj : IsEmbedding j := IsEmbedding.id.prodMap (IsEmbedding.inclusion _)
    have h0 : IsLocallyEuclideanAt (⟨0, mem_ball_self hr⟩ : ball (0 : Fin m → ℝ) r) m :=
      .of_map isOpen_ball.isOpenEmbedding_subtypeVal (hm _)
    have := ((hq ((1 : T) : T ⧸ K)).prod h0).le_coveringDim_of_isEmbedding hj
    rwa [add_comm m]
  have h₃ : HasCoveringDimLE P (m + quotDim K) := coveringDim_le_iff.mp h₁
  refine ⟨fun h => ?_, fun h => HasCoveringDimLT.mono h h₃⟩
  by_contra! hN
  rcases N with - | N
  · exact (hasCoveringDimLT_zero_iff.mp h).false
      (((1 : T) : T ⧸ K), ⟨0, mem_closedBall_self hr.le⟩)
  · have h₄ : coveringDim P ≤ N := coveringDim_le_iff.mpr h
    have h₅ : m + quotDim K ≤ N := by exact_mod_cast h₂.trans h₄
    omega

variable {X : Type u} [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X] [T2Space X]

/-- The closed part `{g φ(x) : |x| ≤ r}` of a cell is the product of `T/K` with a ball. -/
theorem exists_isClosedEmbedding_cellPart {A B : Set X} {m : ℕ}
    (c : GCellAttachment.{u, u, u} T A B m) (j : c.ι) {r : ℝ} (hr : r < 1) :
    ∃ f : (T ⧸ c.isotropy j) × closedBall (0 : Fin m → ℝ) r → X, IsClosedEmbedding f ∧
      range f = {y | ∃ g : T, ∃ x : CubeDisk m, ‖(x : Fin m → ℝ)‖ ≤ r ∧
        g • c.charMap j x = y} := by
  have := hT.isTopologicalGroup
  let z (b : closedBall (0 : Fin m → ℝ) r) : CubeDisk m :=
    ⟨b.1, closedBall_subset_closedBall hr.le b.2⟩
  have hz : Continuous z := continuous_subtype_val.subtype_mk _
  have hzn (b) : ‖(z b).1‖ < 1 := (mem_closedBall_zero_iff.mp b.2).trans_lt hr
  let f (p : (T ⧸ c.isotropy j) × closedBall (0 : Fin m → ℝ) r) : X :=
    Quotient.liftOn' p.1 (fun g => g • c.charMap j (z p.2)) fun a b h =>
      (c.smul_charMap_eq_iff (hzn _) (hzn _)).mpr ⟨rfl, rfl, QuotientGroup.leftRel_apply.mp h⟩
  have hf : Continuous f := by
    refine ((QuotientGroup.isOpenQuotientMap_mk (N := c.isotropy j)).prodMap
      (IsOpenQuotientMap.id (X := closedBall (0 : Fin m → ℝ) r))).isQuotientMap
        |>.continuous_iff.mpr ?_
    exact continuous_fst.smul ((c.charMap j).continuous.comp (hz.comp continuous_snd))
  have hfi : Function.Injective f := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    induction a using Quotient.inductionOn' with | h a =>
    induction b using Quotient.inductionOn' with | h b =>
    obtain ⟨-, h₁, h₂⟩ := (c.smul_charMap_eq_iff (hzn x) (hzn y)).mp h
    have h₃ : x = y := Subtype.ext (congrArg (fun w : CubeDisk m => w.1) h₁)
    exact Prod.ext (QuotientGroup.eq.mpr h₂) h₃
  refine ⟨f, hf.isClosedEmbedding hfi, ext fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨a, x⟩, rfl⟩
    induction a using Quotient.inductionOn' with | h a =>
    exact ⟨a, z x, mem_closedBall_zero_iff.mp x.2, rfl⟩
  · rintro ⟨g, x, hx, rfl⟩
    exact ⟨(((g : T) : T ⧸ c.isotropy j), ⟨x.1, mem_closedBall_zero_iff.mpr hx⟩), rfl⟩

end Pieces

section Complexes

variable {T : Type u} [CommGroup T] [TopologicalSpace T] {X : Type u} [TopologicalSpace X]
  [MulAction T X]

/-- The isotropy groups of the points of an open cell. -/
theorem stabilizer_smul_charMap {A B : Set X} {m : ℕ}
    (c : GCellAttachment.{u, u, u} T A B m) (j : c.ι) (g : T) {x : CubeDisk m}
    (hx : ‖x.1‖ < 1) : stabilizer T (g • c.charMap j x) = c.isotropy j := by
  ext a
  rw [mem_stabilizer_iff, smul_smul, c.smul_charMap_eq_iff hx hx, mul_inv_rev, mul_assoc,
    inv_mul_cancel_comm_assoc]
  simp

/-- The types of the cells of a complex. -/
theorem hasCell_iff (K : GCWComplex.{u, u} T (univ : Set X)) {m : ℕ} {L : Subgroup T} :
    K.HasCell m L ↔ ∃ j : K.cell m, K.isotropy m j = L := by
  constructor
  · rintro ⟨x, hx, hx', rfl⟩
    obtain ⟨j, g, z, hz, rfl⟩ := (K.cells m).exists_eq x hx hx'
    exact ⟨j, (stabilizer_smul_charMap (K.cells m) j g hz).symm⟩
  · rintro ⟨j, rfl⟩
    have h0 : ‖(CubeDisk.center m).1‖ < 1 := by rw [CubeDisk.norm_center]; exact zero_lt_one
    refine ⟨(1 : T) • K.charMap m j (CubeDisk.center m), (K.cells m).smul_charMap_mem j _ _, ?_,
      stabilizer_smul_charMap (K.cells m) j _ h0⟩
    exact ((K.cells m).smul_charMap_mem_base_iff _ _ _).not.mpr h0.ne

variable [ContinuousSMul T X] [CompactSpace T]
  (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)

include hT

/-- The covering dimension of closed subsets of the skeleta of the fixed set. -/
theorem hasCoveringDimLE_of_subset_skeletonLT
    (K : GCWComplex.{u, u} T (univ : Set X)) {H : Subgroup T} {N : ℕ}
    (hN : ∀ m (j : K.cell m), H ≤ K.isotropy m j → m + quotDim (K.isotropy m j) ≤ N) :
    ∀ m, ∀ E : Set X, IsClosed E → E ⊆ K.skeletonLT m → E ⊆ fixedPoints H X →
      HasCoveringDimLE E N := by
  have := hT.isTopologicalGroup
  have := hT.t2Space
  have := Lashof.t2_of_complex K
  have := Lashof.paracompact_of_complex K
  intro m
  induction m with
  | zero =>
    intro E _ hE _
    have : IsEmpty E := ⟨fun x => by
      have := hE x.2
      rw [K.skeletonLT_zero] at this
      exact this⟩
    exact hasCoveringDimLT_of_isEmpty _ _
  | succ m ih =>
    intro E hE hEm hEH
    have hYm : IsClosed (K.skeletonLT m) := K.isClosed_skeletonLT m
    have : NormalSpace E := hE.isClosedEmbedding_subtypeVal.normalSpace
    refine hasCoveringDimLE_of_isClosed_of_forall_isClosed_compl
      (A := (Subtype.val ⁻¹' K.skeletonLT m : Set E))
      (hYm.preimage continuous_subtype_val) ?_ fun Λ hΛ hΛm => ?_
    · refine hasCoveringDimLE_of_image (ih _ ?_ ?_ ?_) <;> rw [Subtype.image_preimage_coe]
      · exact hE.inter hYm
      · exact inter_subset_right
      · exact inter_subset_left.trans hEH
    refine hasCoveringDimLE_of_image ?_
    have hF : IsClosed (Subtype.val '' Λ : Set X) :=
      hE.isClosedEmbedding_subtypeVal.isClosedMap _ hΛ
    have hFm : (Subtype.val '' Λ : Set X) ⊆ K.skeletonLT (m + 1) \ K.skeletonLT m := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hEm x.2, hΛm hx⟩
    have hFH : (Subtype.val '' Λ : Set X) ⊆ fixedPoints H X := by
      rintro _ ⟨x, hx, rfl⟩
      exact hEH x.2
    generalize (Subtype.val '' Λ : Set X) = F at hF hFm hFH
    have : NormalSpace F := hF.isClosedEmbedding_subtypeVal.normalSpace
    let c := K.cells m
    let O (j : c.ι) : Set F := Subtype.val ⁻¹' c.openCell j
    have hOcov : ⋃ j, O j = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨j, g, z, hz, hgz⟩ := c.exists_eq x.1 (hFm x.2).1 (hFm x.2).2
      exact mem_iUnion.mpr ⟨j, g, z, hz, hgz⟩
    have hOpen (j : c.ι) : IsOpen (O j) := by
      have h1 : O j = (Subtype.val ⁻¹' (K.skeletonLT (m + 1) \ c.openCell j) : Set F)ᶜ := by
        ext x
        exact ⟨fun h h' => h'.2 h, fun h => by_contra fun h' => h ⟨(hFm x.2).1, h'⟩⟩
      rw [h1]
      exact ((c.isClosed_diff_openCell (K.isClosed_skeletonLT m) j).preimage
        continuous_subtype_val).isOpen_compl
    have hdisj (x : F) (i j : c.ι) (hi : x ∈ O i) (hj : x ∈ O j) : i = j := by
      obtain ⟨g, z, hz, h2⟩ := hi
      obtain ⟨g', z', hz', h3⟩ := hj
      exact (c.injective hz hz' (h2.trans h3.symm)).1
    refine PointFinite.hasCoveringDimLT_of_isOpen_cover (O := O)
      (fun x => (show {i | x ∈ O i}.Subsingleton from fun i hi j hj => hdisj x i j hi hj).finite)
      hOpen hOcov fun j Λ' hΛ' hΛj => ?_
    refine hasCoveringDimLE_of_image ?_
    have hF' : IsClosed (Subtype.val '' Λ' : Set X) :=
      hF.isClosedEmbedding_subtypeVal.isClosedMap _ hΛ'
    have hFj : (Subtype.val '' Λ' : Set X) ⊆ c.openCell j := by
      rintro _ ⟨x, hx, rfl⟩
      exact hΛj hx
    have hFH' : (Subtype.val '' Λ' : Set X) ⊆ fixedPoints H X := by
      rintro _ ⟨x, hx, rfl⟩
      exact hFH x.2
    generalize (Subtype.val '' Λ' : Set X) = F' at hF' hFj hFH'
    rcases isEmpty_or_nonempty F' with hne | ⟨⟨x₀, hx₀⟩⟩
    · exact hasCoveringDimLT_of_isEmpty _ _
    have hHj : H ≤ K.isotropy m j := by
      obtain ⟨g, z, hz, h⟩ := hFj hx₀
      have h1 := mem_fixedPoints_iff_le.mp (hFH' hx₀)
      rwa [← h, stabilizer_smul_charMap c j g hz] at h1
    have : NormalSpace F' := hF'.isClosedEmbedding_subtypeVal.normalSpace
    have hr (l : ℕ) : 1 - 1 / ((l : ℝ) + 2) < 1 := sub_lt_self _ (by positivity)
    have hr0 (l : ℕ) : 0 < 1 - 1 / ((l : ℝ) + 2) := by
      rw [sub_pos, div_lt_one (by positivity)]
      linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    choose f hf hfr using fun l => exists_isClosedEmbedding_cellPart hT c j (hr l)
    refine hasCoveringDimLE_of_countable_isClosed_cover
      (F := fun l : ℕ => (Subtype.val ⁻¹' range (f l) : Set F'))
      (fun l => (hf l).isClosed_range.preimage continuous_subtype_val)
      (eq_univ_of_forall fun x => ?_) fun l => ?_
    · obtain ⟨g, z, hz, hy⟩ := hFj x.2
      obtain ⟨l, hl⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      refine mem_iUnion.mpr ⟨l, ?_⟩
      change x.1 ∈ range (f l)
      rw [hfr]
      refine ⟨g, z, ?_, hy⟩
      have : 1 / ((l : ℝ) + 2) ≤ 1 / ((l : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    · have h1 : HasCoveringDimLE (range (f l)) N :=
        ((hf l).isEmbedding.toHomeomorph.hasCoveringDimLE _).mp
          ((hasCoveringDimLT_quotient_ball_iff hT (c.isClosed_isotropy j) m (hr0 l) _).mpr
            (Nat.lt_succ_of_le (hN m j hHj)))
      refine hasCoveringDimLE_of_image ?_
      rw [Subtype.image_preimage_coe]
      exact (hF'.inter (hf l).isClosed_range).hasCoveringDimLE_of_subset inter_subset_right h1

/-- **The dimension of the fixed sets of a complex of a torus** in terms of its cells. -/
theorem hasCoveringDimLT_fixedPoints_iff (K : GCWComplex.{u, u} T (univ : Set X)) {D : ℕ}
    (hD : K.skeletonLT D = univ) (H : Subgroup T) (N : ℕ) :
    HasCoveringDimLT (fixedPoints H X) N ↔
      ∀ m L, K.HasCell m L → H ≤ L → m + quotDim L < N := by
  have := hT.isTopologicalGroup
  have := hT.t2Space
  have := Lashof.t2_of_complex K
  constructor
  · rintro h m L hL hHL
    obtain ⟨j, rfl⟩ := (hasCell_iff K).mp hL
    obtain ⟨f, hf, hfr⟩ := exists_isClosedEmbedding_cellPart hT (K.cells m) j one_half_lt_one
    refine (hasCoveringDimLT_quotient_ball_iff hT ((K.cells m).isClosed_isotropy j) m
      one_half_pos N).mp ?_
    have hfH (p) : f p ∈ fixedPoints H X := by
      obtain ⟨g, x, hx, h⟩ : f p ∈ {y | _} := hfr ▸ mem_range_self p
      rw [← h, mem_fixedPoints_iff_le, stabilizer_smul_charMap (K.cells m) j g
        (hx.trans_lt one_half_lt_one)]
      exact hHL
    let f' : _ → fixedPoints H X := fun p => ⟨f p, hfH p⟩
    have hf' : IsClosedEmbedding f' := by
      refine IsClosedEmbedding.of_comp_iff (g := Subtype.val)
        (isClosed_fixedPoints_of_subgroup H).isClosedEmbedding_subtypeVal |>.mp ?_
      exact hf
    exact hf'.hasCoveringDimLT h
  · intro h
    rcases N with - | N
    · refine hasCoveringDimLT_zero_iff.mpr ⟨fun x => ?_⟩
      obtain ⟨c, g, z, hz, hx⟩ := K.exists_openCell x.1
      refine Nat.not_lt_zero _ (h c.1 _ ((hasCell_iff K).mpr ⟨c.2, rfl⟩) ?_)
      have := mem_fixedPoints_iff_le.mp x.2
      rwa [← hx, stabilizer_smul_charMap (K.cells c.1) c.2 g hz] at this
    · exact hasCoveringDimLE_of_subset_skeletonLT hT K (fun m j hj =>
        Nat.le_of_lt_succ (h m _ ((hasCell_iff K).mpr ⟨j, rfl⟩) hj)) D _
        (isClosed_fixedPoints_of_subgroup H) (by rw [hD]; exact subset_univ _) subset_rfl

end Complexes

end TopComb.TorusRep
