module

public import TopComb.GCW.Constructions
public import TopComb.GCW.Topology
public import TopComb.HomotopyRepresentations.TorusJoins.CellPushout
public import TopComb.HomotopyRepresentations.TorusJoins.ComplexCells

/-!
# Spaces obtained by attaching cells in an arbitrary order

If a `G`-space is obtained from the empty space by finitely many attachments of equivariant cells,
where the dimensions need not increase, then it has the `G`-homotopy type of a `G`-complex with
the cells of the same dimensions and isotropy groups.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

universe u

namespace TopComb

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### Images of complexes -/

section Image

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
  {i : X → Y} (hi : IsClosedEmbedding i) (hiG : ∀ (g : G) x, i (g • x) = g • i x)

/-- The image of an attachment of cells under a closed equivariant embedding. -/
def GCellAttachment.image {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, u, u} G A B n) :
    GCellAttachment.{u, u, u} G (i '' A) (i '' B) n where
  ι := c.ι
  isotropy := c.isotropy
  isClosed_isotropy := c.isClosed_isotropy
  charMap j := ⟨fun x => i (c.charMap j x), hi.continuous.comp (c.charMap j).continuous⟩
  smul_charMap j h hh x := (hiG h _).symm.trans (congrArg i (c.smul_charMap j h hh x))
  subset := image_mono c.subset
  smul_mem_base := by
    rintro g _ ⟨a, ha, rfl⟩
    exact ⟨g • a, c.smul_mem_base g a ha, hiG g a⟩
  smul_charMap_mem j g x := ⟨_, c.smul_charMap_mem j g x, hiG g _⟩
  charMap_mem_base j x hx := mem_image_of_mem i (c.charMap_mem_base j x hx)
  charMap_notMem_base j x hx h := c.charMap_notMem_base j x hx
    ((hi.injective.mem_set_image).mp h)
  injective {j j' g g' x x'} hx hx' h := by
    refine c.injective hx hx' (hi.injective ?_)
    rw [hiG, hiG]
    exact h
  exists_eq := by
    rintro _ ⟨y, hy, rfl⟩ hyA
    obtain ⟨j, g, x, hx, h⟩ := c.exists_eq y hy fun h => hyA (mem_image_of_mem i h)
    exact ⟨j, g, x, hx, (hiG g _).symm.trans (congrArg i h)⟩
  isClosed_of S hS hSA hSc := by
    have h₁ : i '' (i ⁻¹' S) = S := image_preimage_eq_of_subset (hS.trans (image_subset_range _ _))
    rw [← h₁]
    refine hi.isClosedMap _ (c.isClosed_of _ (fun x hx => ?_) ?_ fun j => ?_)
    · exact (hi.injective.mem_set_image).mp (hS hx)
    · convert hSA.preimage hi.continuous using 1
      rw [preimage_inter, hi.injective.preimage_image]
    · convert hSc j using 1
      ext p
      change i (p.1 • c.charMap j p.2) ∈ S ↔ p.1 • i (c.charMap j p.2) ∈ S
      rw [hiG]

/-- The image of a relative complex under a closed equivariant embedding. -/
def RelGCWComplex.image {C D : Set X} (K : RelGCWComplex G C D) :
    RelGCWComplex G (i '' C) (i '' D) where
  skeletonLT n := i '' K.skeletonLT n
  skeletonLT_zero := by rw [K.skeletonLT_zero]
  isGCellAttachment n := ⟨(K.cells n).image hi hiG⟩
  isClosed_base := hi.isClosedMap _ K.isClosed_base
  iUnion_skeletonLT := by rw [← image_iUnion, K.iUnion_skeletonLT]
  isClosed_of_inter S hS h := by
    have h₁ : i '' (i ⁻¹' S) = S := image_preimage_eq_of_subset (hS.trans (image_subset_range _ _))
    rw [← h₁]
    refine hi.isClosedMap _ (K.isClosed_of_inter _ (fun x hx => ?_) fun n => ?_)
    · exact (hi.injective.mem_set_image).mp (hS hx)
    · convert (h n).preimage hi.continuous using 1
      rw [preimage_inter, hi.injective.preimage_image]

end Image

/-! ### Dimensions and isotropy groups of cells -/

namespace GCWComplex

variable {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The complex has an `m`-cell containing a point with isotropy group `L`. -/
def HasCell (K : GCWComplex.{u, u} G (univ : Set X)) (m : ℕ) (L : Subgroup G) : Prop :=
  ∃ x ∈ K.skeletonLT (m + 1), x ∉ K.skeletonLT m ∧ MulAction.stabilizer G x = L

end GCWComplex

variable [IsTopologicalGroup G] [CompactSpace G]

namespace GSpaceCat

/-- **Replacing one attachment.** Let `P` be obtained from `A` by attaching `n`-cells and let `A`
be homotopy equivalent to a complex `Y`. Then `P` is homotopy equivalent to a complex with the
cells of `Y` and `n`-cells with the same isotropy groups. -/
theorem exists_complex_of_attachment {A P Y : GSpaceCat.{u} G} {i : A ⟶ P}
    (hi : IsClosedEmbedding i.toFun) {n : ℕ}
    (c : GCellAttachment.{u, u, u} G (range i.toFun) (univ : Set P) n)
    (K : GCWComplex.{u, u} G (univ : Set Y)) {h : A ⟶ Y} (hh : IsGHomotopyEquiv h) :
    ∃ (Z : GSpaceCat.{u} G) (K' : GCWComplex.{u, u} G (univ : Set Z)) (f : P ⟶ Z),
      IsGHomotopyEquiv f ∧ (∀ m L, K'.HasCell m L ↔ K.HasCell m L ∨
        m = n ∧ ∃ p ∉ range i.toFun, MulAction.stabilizer G p = L) ∧
      (∀ N, n < N → K.skeletonLT N = univ → K'.skeletonLT N = univ) ∧
      (Finite c.ι → CompactSpace Y → CompactSpace Z) := by
  obtain ⟨l, J, hP, hJ, hl⟩ := exists_isPushout_of_attachment (H := c.isotropy) hi c (.refl _)
    fun _ => rfl
  obtain ⟨l', hl', hl'K⟩ := exists_cellular_attachingMap c.isClosed_isotropy K (l ≫ h)
  let ψ : c.ι → C(Metric.sphere (0 : Fin n → ℝ) 1, Y) := fun j =>
    l'.toFun.comp ⟨fun x => ⟨j, ((1 : G) : G ⧸ c.isotropy j), x⟩,
      continuous_sigmaMk.comp (by fun_prop)⟩
  have hψ : ∀ j, ∀ k ∈ c.isotropy j, ∀ s, k • ψ j s = ψ j s := fun j k hk s => by
    refine (l'.map_smul k _).symm.trans (congrArg l'.toFun ?_)
    exact congrArg (fun a => (⟨j, a, s⟩ : CellBoundary c.isotropy n))
      (QuotientGroup.eq.2 (by simpa using hk)).symm
  obtain ⟨Z₀, _, _, _, i₀, hi₀G, hi₀, c', e, hc'⟩ :=
    exists_gCellAttachment_adjunction c.isotropy n c.isClosed_isotropy ψ hψ
  let Z : GSpaceCat.{u} G := ⟨Z₀⟩
  let i' : Y ⟶ Z := ⟨i₀, hi₀G⟩
  have hi' : IsClosedEmbedding i'.toFun := hi₀
  obtain ⟨l'', J', hP', hJ', hl''⟩ := exists_isPushout_of_attachment (H := c.isotropy) hi' c' e
    fun j => (hc' j).1
  have hll : l'' = l' := hom_ext_apply fun q => hi'.injective (by
    rw [hl'']
    induction q using cellSpheres_induction with | h j g x =>
    refine (hJ' j g _).trans ((congrArg (g • ·) ((hc' j).2 x)).trans ?_)
    refine (i'.map_smul g _).symm.trans (congrArg i'.toFun ((l'.map_smul g _).symm.trans
      (congrArg l'.toFun ?_)))
    change (⟨j, ((g * 1 : G) : G ⧸ c.isotropy j), x⟩ : CellBoundary c.isotropy n) = _
    rw [mul_one])
  subst hll
  obtain ⟨f, hf⟩ := exists_pushout_equiv isGCofibration_cellIncl hP hP' hh hl'
  -- the complex
  let K₀ : RelGCWComplex G (range i'.toFun) (∅ : Set Z) :=
    (RelGCWComplex.image hi' i'.map_smul K).copy image_univ.symm (image_empty _).symm
  have hK₀ : ∀ m, K₀.skeletonLT m = i'.toFun '' K.skeletonLT m := fun _ => rfl
  have hc : ∀ j (x : CubeDisk n), ‖(x : Fin n → ℝ)‖ = 1 → c'.charMap j x ∈ K₀.skeletonLT n := by
    intro j x hx
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [hK₀, show c'.charMap (e j) x = _ from (hc' j).2 ⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩]
    exact mem_image_of_mem _ (hl'K _)
  let K' : GCWComplex.{u, u} G (univ : Set Z) := K₀.attachCells c' hc
  have hK' : ∀ m, K'.skeletonLT m = K₀.attachCellsSkeletonLT (B := univ) (n := n) m := fun _ => rfl
  have hst : ∀ y, MulAction.stabilizer G (i'.toFun y) = MulAction.stabilizer G y := fun y => by
    ext g
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← i'.map_smul,
      hi'.injective.eq_iff]
  have hstc {X : GSpaceCat.{u} G} {S : Set X} (d : GCellAttachment.{u, u, u} G S (univ : Set X) n)
      (j : d.ι) {x : CubeDisk n} (hx : ‖(x : Fin n → ℝ)‖ < 1) (g a : G) :
      a ∈ MulAction.stabilizer G (g • d.charMap j x) ↔ g⁻¹ * a * g ∈ d.isotropy j := by
    rw [MulAction.mem_stabilizer_iff, smul_smul, d.smul_charMap_eq_iff hx hx]
    simp only [true_and]
    rw [mul_assoc, ← (d.isotropy j).inv_mem_iff, mul_inv_rev, inv_inv]
  have hnew : ∀ L, (∃ p ∉ range i'.toFun, MulAction.stabilizer G p = L) ↔
      ∃ p ∉ range i.toFun, MulAction.stabilizer G p = L := by
    intro L
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨j, g, x, hx, rfl⟩ := c'.exists_eq p trivial hp
      obtain ⟨j, rfl⟩ := e.surjective j
      refine ⟨g • c.charMap j x, (c.smul_charMap_mem_base_iff _ _ _).not.mpr hx.ne, ?_⟩
      ext a
      rw [hstc c j hx, hstc (X := Z) c' _ hx, (hc' j).1]
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨j, g, x, hx, rfl⟩ := c.exists_eq p trivial hp
      refine ⟨g • c'.charMap (e j) x, (c'.smul_charMap_mem_base_iff _ _ _).not.mpr hx.ne, ?_⟩
      ext a
      rw [hstc c j hx, hstc (X := Z) c' _ hx, (hc' j).1]
  refine ⟨Z, K', f, hf, fun m L => ?_, fun N hN hKN => ?_, fun hfin hY => ?_⟩
  · rw [← hnew]
    constructor
    · rintro ⟨x, hx, hx', rfl⟩
      rw [hK'] at hx hx'
      by_cases hxr : x ∈ range i'.toFun
      · left
        have key : ∀ q, x ∈ K₀.attachCellsSkeletonLT (B := univ) (n := n) q ↔
            x ∈ K₀.skeletonLT q := fun q => by
          rcases le_or_gt q n with hq | hq
          · rw [K₀.attachCellsSkeletonLT_of_le hq]
          · rw [K₀.attachCellsSkeletonLT_of_lt hq]
            exact ⟨fun h => h.resolve_right fun h => h.2 hxr, .inl⟩
        obtain ⟨y, rfl⟩ := hxr
        rw [key, hK₀, hi'.injective.mem_set_image] at hx hx'
        exact ⟨y, hx, hx', (hst y).symm⟩
      · right
        have h₁ : ∀ q, x ∉ K₀.skeletonLT q := fun q h => hxr (K₀.skeletonLT_subset q h)
        refine ⟨le_antisymm ?_ ?_, x, hxr, rfl⟩
        · by_contra! hmn
          rw [K₀.attachCellsSkeletonLT_of_lt hmn] at hx'
          exact hx' (.inr ⟨trivial, hxr⟩)
        · by_contra! hmn
          rw [K₀.attachCellsSkeletonLT_of_le hmn] at hx
          exact h₁ _ hx
    · rintro (⟨y, hy, hy', rfl⟩ | ⟨rfl, p, hp, rfl⟩)
      · refine ⟨i'.toFun y, ?_, ?_, hst y⟩
        · rw [hK']
          rcases le_or_gt (m + 1) n with hq | hq
          · rw [K₀.attachCellsSkeletonLT_of_le hq]
            exact mem_image_of_mem _ hy
          · rw [K₀.attachCellsSkeletonLT_of_lt hq]
            exact .inl (mem_image_of_mem _ hy)
        · rw [hK']
          have h₁ : i'.toFun y ∉ K₀.skeletonLT m := by
            rwa [hK₀, hi'.injective.mem_set_image]
          rcases le_or_gt m n with hq | hq
          · rwa [K₀.attachCellsSkeletonLT_of_le hq]
          · rw [K₀.attachCellsSkeletonLT_of_lt hq]
            exact fun h => h.elim h₁ fun h => h.2 ⟨y, rfl⟩
      · refine ⟨p, ?_, ?_, rfl⟩
        · rw [hK', K₀.attachCellsSkeletonLT_of_lt (Nat.lt_succ_self _)]
          exact .inr ⟨trivial, hp⟩
        · rw [hK', K₀.attachCellsSkeletonLT_of_le le_rfl]
          exact fun h => hp (K₀.skeletonLT_subset _ h)
  · rw [hK', K₀.attachCellsSkeletonLT_of_lt hN, hK₀, hKN, image_univ]
    exact union_sdiff_cancel (subset_univ _)
  · have : Finite c'.ι := Finite.of_equiv _ e
    have h₁ : (univ : Set Z) = range i'.toFun ∪ ⋃ j, range (c'.cellMap j) := by
      refine (eq_univ_of_forall fun p => ?_).symm
      by_cases hp : p ∈ range i'.toFun
      · exact .inl hp
      · obtain ⟨j, g, x, -, rfl⟩ := c'.exists_eq p trivial hp
        exact .inr (mem_iUnion.mpr ⟨j, (g, x), rfl⟩)
    refine ⟨h₁ ▸ (isCompact_range i'.toFun.continuous).union (isCompact_iUnion fun j => ?_)⟩
    exact isCompact_range (c'.continuous_cellMap j)

end GSpaceCat

/-! ### Chains of attachments -/

namespace GCellSystem

variable {T : Type u} [TopologicalSpace T] [T2Space T] [MulAction G T]
  [ContinuousSMul G T] (S : GCellSystem G T)

omit [IsTopologicalGroup G] in
theorem isClosed_skel {δ : ℕ → ℕ} (hδ : ∀ c, S.dim c = δ (S.rank c)) (n : ℕ) :
    IsClosed (S.skel n) := by
  induction n with
  | zero =>
    rw [show S.skel 0 = ∅ from eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => Nat.not_lt_zero _ h]
    exact isClosed_empty
  | succ n ih => exact (S.attachment (n := n) (m := δ n) fun c hc => hc ▸ hδ c).isClosed ih

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space T] [ContinuousSMul G T] in
theorem smul_mem_skel {n : ℕ} (g : G) {t : S.Weak} (ht : t ∈ S.skel n) : g • t ∈ S.skel n := by
  obtain ⟨c, hc, p, hp, rfl⟩ := ht
  exact ⟨c, hc, (g * p.1, p.2), hp, mul_smul _ _ _⟩

/-- **A space filtered by attachments of cells has the homotopy type of a complex** with cells of
the same dimensions and isotropy groups. -/
theorem exists_gcwComplex {δ : ℕ → ℕ} (hδ : ∀ c, S.dim c = δ (S.rank c)) {N : ℕ}
    (hN : ∀ c, S.rank c < N) {D : ℕ} (hD : ∀ c, S.dim c < D) :
    ∃ (Z : GSpaceCat.{u} G) (K : GCWComplex.{u, u} G (univ : Set Z))
      (f : (⟨S.Weak⟩ : GSpaceCat.{u} G) ⟶ Z), GSpaceCat.IsGHomotopyEquiv f ∧
      (∀ m L, K.HasCell m L ↔ ∃ c, S.dim c = m ∧ ∃ t ∈ S.openCell c,
        MulAction.stabilizer G t = L) ∧ K.skeletonLT D = univ ∧
      (Finite S.Cell → CompactSpace Z) := by
  let W : GSpaceCat.{u} G := ⟨S.Weak⟩
  let A (n : ℕ) : SubMulAction G W := ⟨S.skel n, fun g _ h => S.smul_mem_skel g h⟩
  have key : ∀ n, ∃ (Z : GSpaceCat.{u} G) (K : GCWComplex.{u, u} G (univ : Set Z))
      (f : GSpaceCat.ofSub (A n) ⟶ Z), GSpaceCat.IsGHomotopyEquiv f ∧
      (∀ m L, K.HasCell m L ↔ ∃ c, S.rank c < n ∧ S.dim c = m ∧ ∃ t ∈ S.openCell c,
        MulAction.stabilizer G t = L) ∧ K.skeletonLT D = univ ∧
      (Finite S.Cell → CompactSpace Z) := by
    intro n
    induction n with
    | zero =>
      let E : GSpaceCat.{u} G := GSpaceCat.ofSub (A 0)
      have hE : IsEmpty E := ⟨fun x => by
        obtain ⟨c, hc, -⟩ := x.2
        exact Nat.not_lt_zero _ hc⟩
      let K : GCWComplex.{u, u} G (univ : Set E) :=
        { skeletonLT := fun _ => univ
          skeletonLT_zero := eq_empty_of_isEmpty _
          isGCellAttachment := fun n => (GCellAttachment.empty.{u, u, u} G univ
            (fun _ _ _ => trivial) n).isGCellAttachment
          isClosed_base := isClosed_empty
          iUnion_skeletonLT := iUnion_const _
          isClosed_of_inter := fun S _ _ => by rw [eq_empty_of_isEmpty S]; exact isClosed_empty }
      have hEc : CompactSpace E := inferInstance
      refine ⟨E, K, 𝟙 _, GSpaceCat.isGHomotopyEquiv_id _, fun m L => ?_, rfl, fun _ => hEc⟩
      constructor
      · rintro ⟨x, -⟩
        exact (hE.false x).elim
      · rintro ⟨c, hc, -⟩
        exact (Nat.not_lt_zero _ hc).elim
    | succ n ih =>
      obtain ⟨Y, K, h, hh, hK, hKD, hYc⟩ := ih
      by_cases hn : ∃ c, S.rank c = n
      · let c₀ := S.attachment (n := n) (m := δ n) fun c hc => hc ▸ hδ c
        have hsub : S.skel n ⊆ S.skel (n + 1) := c₀.subset
        let i : GSpaceCat.ofSub (A n) ⟶ GSpaceCat.ofSub (A (n + 1)) :=
          ⟨⟨fun x => ⟨x.1, hsub x.2⟩, by fun_prop⟩, fun _ _ => rfl⟩
        have hi : IsClosedEmbedding i.toFun := by
          refine IsClosedEmbedding.of_comp_iff (g := Subtype.val)
            (S.isClosed_skel hδ (n + 1)).isClosedEmbedding_subtypeVal |>.mp ?_
          exact (S.isClosed_skel hδ n).isClosedEmbedding_subtypeVal
        have hr : range i.toFun = (↑) ⁻¹' S.skel n := by
          ext x
          exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩
        let c₁ := c₀.toSubtype (A (n + 1)) subset_rfl (S.isClosed_skel hδ (n + 1))
        have ⟨c, hc⟩ : ∃ c : GCellAttachment.{u, u, u} G (range i.toFun)
            (univ : Set (GSpaceCat.ofSub (A (n + 1)))) (δ n), c.ι = c₀.ι := by
          rw [hr, show (univ : Set (GSpaceCat.ofSub (A (n + 1)))) = (↑) ⁻¹' S.skel (n + 1) from
            (eq_univ_of_forall fun x => x.2).symm]
          exact ⟨c₁, rfl⟩
        obtain ⟨Z, K', f, hf, hK', hK'D, hZ⟩ :=
          GSpaceCat.exists_complex_of_attachment hi c K hh
        have hst (t : A (n + 1)) : MulAction.stabilizer G t =
          MulAction.stabilizer G (t : S.Weak) := by
          ext g
          exact Subtype.ext_iff
        refine ⟨Z, K', f, hf, fun m L => ?_, ?_, fun hfin => ?_⟩
        · rw [hK', hK]
          constructor
          · rintro (⟨c, hc, h⟩ | ⟨rfl, p, hp, rfl⟩)
            · exact ⟨c, hc.trans (Nat.lt_succ_self n), h⟩
            · rw [hr] at hp
              obtain ⟨c, hc, hpc⟩ := p.2
              have hcn : S.rank c = n := by
                by_contra hne
                exact hp ⟨c, by omega, hpc⟩
              exact ⟨c, hc, hcn ▸ hδ c, p.1, hpc, (hst p).symm⟩
          · rintro ⟨c, hc, rfl, t, ht, rfl⟩
            rcases (Nat.lt_succ_iff.mp hc).lt_or_eq with hcn | hcn
            · exact .inl ⟨c, hcn, rfl, t, ht, rfl⟩
            · refine .inr ⟨hcn ▸ hδ c, ⟨t, c, hc, ht⟩, ?_, hst _⟩
              rw [hr]
              rintro ⟨d, hd, htd⟩
              exact hd.ne ((congrArg S.rank (S.disjoint_openCell htd ht)).trans hcn)
        · obtain ⟨c, hc⟩ := hn
          exact hK'D D (hc ▸ hδ c ▸ hD c) hKD
        · refine hZ ?_ (hYc hfin)
          rw [hc]
          exact inferInstanceAs (Finite {c : S.Cell // S.rank c = n})
      · -- no cells of this rank
        have hA : A (n + 1) = A n := SetLike.ext fun t => by
          refine exists_congr fun c => and_congr_left fun _ => ?_
          have : S.rank c ≠ n := fun h => hn ⟨c, h⟩
          omega
        have hK₂ : ∀ m L, K.HasCell m L ↔ ∃ c, S.rank c < n + 1 ∧ S.dim c = m ∧
            ∃ t ∈ S.openCell c, MulAction.stabilizer G t = L := fun m L => by
          refine (hK m L).trans (exists_congr fun c => and_congr_left fun _ => ?_)
          have : S.rank c ≠ n := fun h => hn ⟨c, h⟩
          omega
        rw [hA]
        exact ⟨Y, K, h, hh, hK₂, hKD, hYc⟩
  obtain ⟨Z, K, f, hf, hK, hKD, hZ⟩ := key N
  have hu : ∀ t : S.Weak, t ∈ A N := fun t => by
    obtain ⟨c, hc⟩ := S.exists_mem_openCell t
    exact ⟨c, hN c, hc⟩
  let r : W ⟶ GSpaceCat.ofSub (A N) := ⟨⟨fun t => ⟨t, hu t⟩, by fun_prop⟩, fun _ _ => rfl⟩
  have hr : GSpaceCat.IsGHomotopyEquiv r := GSpaceCat.isGHomotopyEquiv_of_homeomorph r
    { toFun := fun t => ⟨t, hu t⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_subtype_val } fun _ => rfl
  refine ⟨Z, K, r ≫ f, hr.comp hf, fun m L => (hK m L).trans (exists_congr fun c => ?_), hKD, hZ⟩
  exact and_iff_right (hN c)

end GCellSystem

end TopComb
