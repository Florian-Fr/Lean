module

public import TopComb.EquivariantHomotopy.IndexedSpectra.DiskPushing
public import TopComb.EquivariantHomotopy.StableTheories.WedgeSupport
public import TopComb.EquivariantHomotopy.StableLocalization.ZeroSection
public import TopComb.EquivariantHomotopy.Suspension.FixedSmash

/-!
# The inclusion of a finite wedge into the product

Let `Z_j = S^{d_j} ∧ Y_j`, `j ∈ J`, be finitely many pointed spaces such that the base points of the
`Y_j` are deformation retracts of neighbourhoods. The inclusion `⋁ Z_j → ∏ Z_j` is `n`-connected if
`n < d_i + d_j` for `i ≠ j` (`TopComb.PointedGSpace.isNConnected_wedgeToProduct`); so it is
`(2d - 1)`-connected if `d_j ≥ d` for all `j`. More generally, for `S ⊆ J` the inclusion of the
wedge of the `Z_j`, `j ∈ S`, into the product of all `Z_j` is `n`-connected if also `n < d_j` for `j
∉ S` (`TopComb.isNConnected_of_range_eq`). See T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, p. 147.

The fixed point sets `(S^V ∧ Y)^L` are spaces of this kind, with `d = dim V^L`
(`TopComb.hasDiskPushing_fixedPoints`).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval Module TauCeti

universe u v

namespace TopComb

/-! ### The general statement -/

/-- **Connectivity of the inclusion of a wedge into a product.** Let `Z_j`, `j ∈ J`, be finitely
many pointed spaces which admit pushing off cells of dimension `d_j`, let `S ⊆ J`, and let
`f : W → ∏ Z_j` be an embedding whose image consists of the points with at most one coordinate
different from the base point, where the index of this coordinate is in `S`. Then `f` is
`n`-connected if `n < d_i + d_j` for `i ≠ j` and `n < d_j` for `j ∉ S`. -/
theorem isNConnected_of_range_eq {J : Type*} [Finite J] {Z : J → Type*}
    [∀ j, TopologicalSpace (Z j)] {z₀ : ∀ j, Z j} {d : J → ℕ}
    (hZ : ∀ j, HasDiskPushing (d j) (z₀ j)) {S : Set J} {W : Type*} [TopologicalSpace W]
    {f : C(W, ∀ j, Z j)} (hf : IsEmbedding f)
    (hrange : ∀ z, z ∈ range f ↔ (∀ j ∉ S, z j = z₀ j) ∧ ∀ i j, i ≠ j → z i = z₀ i ∨ z j = z₀ j)
    {n : ℕ} (hS : ∀ i j, i ≠ j → n < d i + d j) (hS' : ∀ j ∉ S, n < d j) : f.IsNConnected n := by
  have := Fintype.ofFinite J
  refine isNConnected_of_hasDiskLifting fun q hq ↦ hasDiskLifting_of_embedding hf fun b ↦ ?_
  choose u hu using fun j ↦ hZ j q ((ContinuousMap.eval j).comp b)
  choose w hw hwu _ using fun j ↦ (u j).continuous.exists_contDiff_approx 1
    (ε := fun _ ↦ 1 / 16) continuous_const fun _ ↦ by norm_num
  let O : Set (∀ j, Fin (d j) → ℝ) :=
    Set.pi univ fun j ↦ Set.pi univ fun _ ↦ Ioo (7 / 16 : ℝ) (9 / 16)
  have hO : IsOpen O := isOpen_set_pi finite_univ fun j _ ↦
    isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
  have hO' : O.Nonempty := ⟨fun _ _ ↦ 1 / 2, fun _ _ _ _ ↦ by constructor <;> norm_num⟩
  have hfin : finrank ℝ (Fin q → ℝ) = q := by simp
  obtain ⟨a, haO, η, hη, h1, h2⟩ := exists_avoiding_points (S := S)
    (fun j ↦ (hw j).differentiable (by norm_num)) (isCompact_closedBall (0 : Fin q → ℝ) 1)
    (fun i j hij ↦ by rw [hfin]; exact hq.trans_lt (hS i j hij))
    (fun j hj ↦ by rw [hfin]; exact hq.trans_lt (hS' j hj)) hO hO'
  choose F hF0 hFb hF1 using fun j ↦ hu j ⟨w j, (hw j).continuous⟩
    (fun x k ↦ (Real.dist_eq _ _ ▸ dist_le_pi_dist (w j x) (u j x) k).trans (hwu j x).le)
    (a j) (fun k ↦ haO j (mem_univ _) k (mem_univ _)) η hη
  refine ⟨ContinuousMap.pi F, fun x ↦ funext fun j ↦ hF0 j x, fun t x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [hrange] at hx ⊢
    exact ⟨fun j hj ↦ hFb j t x (hx.1 j hj), fun i j hij ↦
      (hx.2 i j hij).imp (hFb i t x) (hFb j t x)⟩
  · rw [hrange]
    exact ⟨fun j hj ↦ hF1 j x (h2 j hj x x.2), fun i j hij ↦
      (h1 i j hij x x.2).imp (hF1 i x) (hF1 j x)⟩

/-- A criterion for embeddings: the image is covered by finitely many closed sets on which there are
left inverses. -/
theorem isEmbedding_of_leftInverses {W Z J : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    [Finite J] {f : W → Z} (hf : Continuous f) {A : J → Set Z} (hA : ∀ j, IsClosed (A j))
    {s : J → Z → W} (hs : ∀ j, Continuous (s j)) (h : ∀ w, ∃ j, f w ∈ A j)
    (h' : ∀ j w, f w ∈ A j → s j (f w) = w) : IsEmbedding f := by
  refine ⟨⟨TopologicalSpace.ext_isClosed fun C ↦ ?_⟩, fun w w' hw ↦ ?_⟩
  · rw [isClosed_induced_iff]
    refine ⟨fun hC ↦ ⟨⋃ j, A j ∩ s j ⁻¹' C, isClosed_iUnion_of_finite fun j ↦
      (hA j).inter (hC.preimage (hs j)), ?_⟩, fun ⟨C', hC', h1⟩ ↦ h1 ▸ hC'.preimage hf⟩
    ext w
    constructor
    · intro hw
      obtain ⟨j, hj, hj'⟩ := mem_iUnion.1 hw
      rwa [mem_preimage, h' j w hj] at hj'
    · intro hw
      obtain ⟨j, hj⟩ := h w
      exact mem_iUnion.2 ⟨j, hj, by rwa [mem_preimage, h' j w hj]⟩
  · obtain ⟨j, hj⟩ := h w
    rw [← h' j w hj, hw, h' j w' (hw ▸ hj)]

/-! ### Wedges -/

namespace PointedGSpace

variable {G : Type v} [Group G] {J : Type u} (X : J → PointedGSpace.{u} G)

/-- **The inclusion** `⋁ X_j → ∏ X_j` of the wedge into the product. Its components are the
projections of the wedge onto the summands. -/
def wedgeToProduct : C(wedge X, ∀ j, X j) :=
  .pi fun j ↦ (map (wedgeProj X j)).1.toContinuousMap

variable {X}

theorem wedgeToProduct_incl_self (j : J) (x : X j) :
    wedgeToProduct X ((map (wedgeIncl X j)).1 x) j = x :=
  congrArg (fun k ↦ (map k).1 x) (wedgeIncl_comp_wedgeProj_self j)

theorem wedgeToProduct_incl_of_ne {i j : J} (h : i ≠ j) (x : X i) :
    wedgeToProduct X ((map (wedgeIncl X i)).1 x) j = (X j).pt :=
  congrArg (fun k ↦ (map k).1 x) (wedgeIncl_comp_wedgeProj_of_ne h)

theorem wedgeToProduct_pt (j : J) : wedgeToProduct X (wedge X).pt j = (X j).pt :=
  (map (wedgeProj X j)).2

/-- The image of the wedge consists of the points with at most one coordinate different from the
base point. -/
theorem mem_range_wedgeToProduct (z : ∀ j, X j) :
    z ∈ range (wedgeToProduct X) ↔ ∀ i j, i ≠ j → z i = (X i).pt ∨ z j = (X j).pt := by
  constructor
  · rintro ⟨w, rfl⟩ i j hij
    rcases isWedgeTopology_wedge.exists_eq w with rfl | ⟨k, x, rfl⟩
    · exact .inl (wedgeToProduct_pt i)
    · by_cases hk : k = i
      · exact .inr (wedgeToProduct_incl_of_ne (hk ▸ hij) x)
      · exact .inl (wedgeToProduct_incl_of_ne hk x)
  · intro h
    by_cases h1 : ∃ j, z j ≠ (X j).pt
    · obtain ⟨j, hj⟩ := h1
      refine ⟨(map (wedgeIncl X j)).1 (z j), funext fun i ↦ ?_⟩
      by_cases hij : j = i
      · subst hij
        exact wedgeToProduct_incl_self j _
      · exact (wedgeToProduct_incl_of_ne hij _).trans ((h j i hij).resolve_left hj).symm
    · push Not at h1
      exact ⟨(wedge X).pt, funext fun j ↦ (wedgeToProduct_pt j).trans (h1 j).symm⟩

/-- For finitely many pointed spaces with closed base points the map `⋁ X_j → ∏ X_j` is an
embedding. -/
theorem isEmbedding_wedgeToProduct [Finite J] (hX : ∀ j, IsClosed ({(X j).pt} : Set (X j))) :
    IsEmbedding (wedgeToProduct X) := by
  have h1 : ∀ j, IsClosed {z : ∀ j, X j | z j = (X j).pt} := fun j ↦
    (hX j).preimage (f := fun z : ∀ j, X j ↦ z j) (continuous_apply j)
  let A : Option J → Set (∀ j, X j) := fun o ↦ o.elim (⋂ j, {z | z j = (X j).pt})
    fun i ↦ ⋂ (j : J) (_ : i ≠ j), {z | z j = (X j).pt}
  let s : Option J → (∀ j, X j) → wedge X := fun o ↦ o.elim (fun _ ↦ (wedge X).pt)
    fun i z ↦ (map (wedgeIncl X i)).1 (z i)
  have hinj : ∀ i (x : X i), x = (X i).pt → (map (wedgeIncl X i)).1 x = (wedge X).pt :=
    fun i x hx ↦ hx ▸ (map (wedgeIncl X i)).2
  refine isEmbedding_of_leftInverses (wedgeToProduct X).continuous (A := A) (s := s)
    (fun o ↦ ?_) (fun o ↦ ?_) (fun w ↦ ?_) fun o w hw ↦ ?_
  · cases o with
    | none => exact isClosed_iInter h1
    | some i => exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ h1 j
  · cases o with
    | none => exact continuous_const
    | some i => exact (map (wedgeIncl X i)).1.continuous.comp (continuous_apply i)
  · rcases isWedgeTopology_wedge.exists_eq w with rfl | ⟨k, x, rfl⟩
    · exact ⟨none, mem_iInter.2 wedgeToProduct_pt⟩
    · exact ⟨some k, mem_iInter₂.2 fun j hj ↦ wedgeToProduct_incl_of_ne hj x⟩
  · rcases isWedgeTopology_wedge.exists_eq w with rfl | ⟨k, x, rfl⟩
    · cases o with
      | none => rfl
      | some i => exact hinj i _ (wedgeToProduct_pt i)
    · cases o with
      | none =>
        have h2 : x = (X k).pt := (wedgeToProduct_incl_self k x).symm.trans (mem_iInter.1 hw k)
        exact (hinj k x h2).symm
      | some i =>
        by_cases hik : i = k
        · subst hik
          exact congrArg (map (wedgeIncl X i)).1 (wedgeToProduct_incl_self i x)
        · have h2 : x = (X k).pt :=
            (wedgeToProduct_incl_self k x).symm.trans (mem_iInter₂.1 hw k hik)
          exact (hinj i _ (wedgeToProduct_incl_of_ne (Ne.symm hik) x)).trans (hinj k x h2).symm

/-- **The inclusion of a finite wedge into the product** (T. tom Dieck, *Transformation Groups*,
p. 147): if the spaces `X_j` admit pushing off cells of dimension `d_j`, for example
`X_j = S^{d_j} ∧ Y_j`, then `⋁ X_j → ∏ X_j` is `n`-connected for `n < d_i + d_j`, `i ≠ j`. -/
theorem isNConnected_wedgeToProduct [Finite J] {d : J → ℕ}
    (hd : ∀ j, HasDiskPushing (d j) (X j).pt) (hX : ∀ j, IsClosed ({(X j).pt} : Set (X j))) {n : ℕ}
    (hn : ∀ i j, i ≠ j → n < d i + d j) : (wedgeToProduct X).IsNConnected n :=
  isNConnected_of_range_eq hd (S := univ) (isEmbedding_wedgeToProduct hX)
    (fun z ↦ (mem_range_wedgeToProduct z).trans
      ⟨fun h ↦ ⟨fun j hj ↦ absurd (mem_univ j) hj, h⟩, fun h ↦ h.2⟩)
    hn fun j hj ↦ absurd (mem_univ j) hj

end PointedGSpace

/-! ### The fixed point sets of `S^V ∧ Y` -/

/-- The base point of a relative smash product is closed. -/
theorem IsRelSmash.isClosed_base {P Y Z : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    [TopologicalSpace Z] {B : Set P} {y₀ : Y} {μ : C(P × Y, Z)} {z₀ : Z}
    (h : IsRelSmash B y₀ μ z₀) (hB : IsClosed B) (hy₀ : IsClosed ({y₀} : Set Y)) :
    IsClosed ({z₀} : Set Z) := by
  rw [← h.isQuotientMap.isClosed_preimage]
  have h1 : μ ⁻¹' {z₀} = Prod.fst ⁻¹' B ∪ Prod.snd ⁻¹' {y₀} := ext fun p ↦ h.map_eq_iff p
  rw [h1]
  exact (hB.preimage continuous_fst).union (hy₀.preimage continuous_snd)

section FixedPoints

variable {G : Type v} [Group G] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [FiniteDimensional ℝ V] (L : Subgroup G)
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)

variable (V) in
/-- The base point of `(S^V ∧ Y)^L`. -/
def fixedSuspBase : MulAction.fixedPoints L (RepSuspension G V hy₀) :=
  ⟨Smash.base, fun g ↦ Smash.smul_base (g : G)⟩

variable [T2Space Y] [TopologicalSpace G] [ContinuousSMul G Y]

theorem isClosed_fixedSuspBase : IsClosed ({fixedSuspBase V L hy₀} : Set _) :=
  (isRelSmash_fixedSmash L hy₀).isClosed_base (IsDiskPair.cube _).isClosed isClosed_singleton

/-- **The fixed point sets** `(S^V ∧ Y)^L` admit pushing off cells of dimension `dim V^L`, if the
inclusion of the base point of `Y` is a `G`-cofibration. -/
theorem hasDiskPushing_fixedPoints (hY : IsGCofibration G ({y₀} : Set Y)) :
    HasDiskPushing (finrank ℝ (repFixed V L)) (fixedSuspBase V L hy₀) := by
  let A : SubMulAction G Y := ⟨{y₀}, fun g y hy ↦ by
    rw [mem_singleton_iff] at hy ⊢
    rw [hy, hy₀]⟩
  obtain ⟨r, w, hrG, -, hr0, hrA, hwA, hw⟩ :=
    IsGCofibration.exists_relativeDeformation A (show IsGCofibration G (A : Set Y) from hY)
  let r' : C(I × MulAction.fixedPoints L Y, MulAction.fixedPoints L Y) :=
    ⟨fun p ↦ ⟨r (p.1, p.2.1), fun g ↦ (hrG g p.1 p.2.1).symm.trans
      (congrArg (fun y ↦ r (p.1, y)) (p.2.2 g))⟩, by fun_prop⟩
  exact (isRelSmash_fixedSmash L hy₀).hasDiskPushing r' (w.comp ⟨Subtype.val, by fun_prop⟩)
    (fun y ↦ Subtype.ext (hr0 y.1)) (fun t ↦ Subtype.ext (hrA t y₀ rfl)) (hwA y₀ rfl)
    fun y hy ↦ Subtype.ext (hw y.1 hy)

/-- The spaces `S^V ∧ Y` admit pushing off cells of dimension `dim V`, and their base points are
closed. -/
theorem hasDiskPushing_repSuspension (hY : IsGCofibration G ({y₀} : Set Y)) :
    HasDiskPushing (finrank ℝ V) (Smash.base : RepSuspension G V hy₀) ∧
      IsClosed ({Smash.base} : Set (RepSuspension G V hy₀)) := by
  have hmem : ∀ z : RepSuspension G V hy₀, z ∈ MulAction.fixedPoints (⊥ : Subgroup G) _ :=
    fun z g ↦ by rw [Subsingleton.elim g 1, one_smul]
  let e : MulAction.fixedPoints (⊥ : Subgroup G) (RepSuspension G V hy₀) ≃ₜ
      RepSuspension G V hy₀ :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, hmem z⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have hdim : finrank ℝ (repFixed V (⊥ : Subgroup G)) = finrank ℝ V := by
    have h1 : repFixed V (⊥ : Subgroup G) = ⊤ := eq_top_iff.2 fun v _ g hg ↦ by
      rw [Subgroup.mem_bot.1 hg, one_smul]
    rw [h1, finrank_top]
  refine ⟨hdim ▸ fun n f ↦ ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hasDiskPushing_fixedPoints (V := V) ⊥ hy₀ hY n ((e.symm : C(_, _)).comp f)
    refine ⟨u, fun q hq a ha η hη ↦ ?_⟩
    obtain ⟨F, hF0, hFb, hF1⟩ := hu q hq a ha η hη
    let i : C(MulAction.fixedPoints (⊥ : Subgroup G) (RepSuspension G V hy₀),
      RepSuspension G V hy₀) := ⟨Subtype.val, continuous_subtype_val⟩
    exact ⟨i.comp F, fun x ↦ congrArg Subtype.val (hF0 x),
      fun t x hx ↦ congrArg Subtype.val (hFb t x (Subtype.ext hx)),
      fun x hx ↦ congrArg Subtype.val (hF1 x hx)⟩
  · have h1 := e.isClosedMap _ (isClosed_fixedSuspBase (V := V) ⊥ hy₀)
    rwa [image_singleton] at h1

end FixedPoints

end TopComb
