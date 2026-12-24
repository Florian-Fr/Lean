module

public import TopComb.Cohomology.BorelDimension.ThomClass
public import TopComb.ClassifyingSpaces.CircleActions.JoinBorel
public import TopComb.TransformationGroups.LashofLog

/-!
# The Thom class of a pair for a path connected group

Let `G` be a path connected topological group and `(F, A)` a pair of `G`-spaces for which
`H^*(F, A; k)` is a one-dimensional vector space in degree `r` and zero in the other degrees. The
pair of Borel constructions formed with Milnor's join `EG` is locally trivial over `BG`: over the
points with nonzero `i`-th join coordinate a chart is given by the `i`-th label. A generator `u` of
`H^r(F, A; k)` is the restriction of a class `t ∈ H^r_G(F, A; k)`, and
`H^q(BG; k) → H^{q+r}_G(F, A; k)`, `a ↦ p^*a ⌣ t`, is an isomorphism.

* `TopComb.JoinBorel.pair`: the pair `(F_G, A_G)`;
* `TopComb.JoinBorel.columnChart`: the charts;
* `TopComb.JoinBorel.IsThomClass`, `TopComb.JoinBorel.exists_thomClass`: the class and the
  isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Set TopCat Topology TauCeti AlgebraicTopology MulAction

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G]

/-! ### The covering of `BG` and the labels -/

variable (G) in
/-- The points of `BG` with nonzero `i`-th join coordinate. -/
def columnSet (i : ℕ) : Set (MilnorJoin.Base G) :=
  Quotient.lift (fun e : MilnorJoin G ↦ e.weight i) (by rintro _ e ⟨g, rfl⟩; rfl) ⁻¹' Ioi 0

omit [TopologicalSpace G] in
theorem mk_mem_columnSet {i : ℕ} {e : MilnorJoin G} :
    (Quotient.mk _ e : MilnorJoin.Base G) ∈ columnSet G i ↔ 0 < e.weight i := Iff.rfl

theorem isOpen_columnSet (i : ℕ) : IsOpen (columnSet G i) :=
  isOpen_Ioi.preimage ((MilnorJoin.continuous_weight i).quotient_lift _)

omit [TopologicalSpace G] in
theorem iUnion_columnSet : ⋃ i, columnSet G i = univ :=
  eq_univ_of_forall fun b ↦ Quotient.inductionOn b fun e ↦ mem_iUnion.2 e.exists_pos

open Classical in
/-- The `i`-th label of a point of `EG`, with value one if the `i`-th coordinate is zero. -/
def columnLabel (i : ℕ) (e : MilnorJoin G) : G :=
  if h : 0 < e.weight i then e.label i h else 1

omit [TopologicalSpace G] in
theorem columnLabel_smul {i : ℕ} {e : MilnorJoin G} (h : 0 < e.weight i) (g : G) :
    columnLabel i (g • e) = g * columnLabel i e := by
  rw [columnLabel, columnLabel, dite_eq_left h, dite_eq_left (show 0 < (g • e).weight i from h)]
  rfl

theorem continuous_columnLabel (i : ℕ) :
    Continuous fun e : {e : MilnorJoin G // 0 < e.weight i} ↦ columnLabel i e.1 :=
  (MilnorJoin.continuous_label i).congr fun e ↦ (dite_eq_left e.2).symm

/-! ### Charts -/

section Chart

variable {F : Type} [TopologicalSpace F] [MulAction G F]

/-- The map `(b, y) ↦ [e, l y]`, where `e` lies over `b` and has the `i`-th label `l`. -/
def chartFun (i : ℕ) (z : MilnorJoin.Base G × F) : Space G F :=
  Quotient.mk _ (z.1.out, columnLabel i z.1.out • z.2)

/-- The map `[e, y] ↦ l⁻¹ y`, where `l` is the `i`-th label of `e`. -/
def chartInv (i : ℕ) (w : Space G F) : F := (columnLabel i w.out.1)⁻¹ • w.out.2

omit [TopologicalSpace G] [TopologicalSpace F] in
theorem chartFun_mk {i : ℕ} {e : MilnorJoin G} (h : 0 < e.weight i) (y : F) :
    chartFun i (Quotient.mk _ e, y) = Quotient.mk _ (e, columnLabel i e • y) := by
  obtain ⟨g, hg⟩ : ∃ g : G, g • e = (Quotient.mk (orbitRel G (MilnorJoin G)) e).out :=
    Quotient.mk_out (s := orbitRel G (MilnorJoin G)) e
  refine Quotient.sound ⟨g, Prod.ext hg ?_⟩
  change g • columnLabel i e • y = columnLabel i (Quotient.mk _ e).out • y
  rw [← hg, columnLabel_smul h, mul_smul]

omit [TopologicalSpace G] [TopologicalSpace F] in
theorem chartInv_mk {i : ℕ} {e : MilnorJoin G} (h : 0 < e.weight i) (y : F) :
    chartInv i (Quotient.mk _ (e, y) : Space G F) = (columnLabel i e)⁻¹ • y := by
  obtain ⟨g, hg⟩ : ∃ g : G, g • (e, y) = (Quotient.mk (orbitRel G (MilnorJoin G × F)) (e, y)).out :=
    Quotient.mk_out (s := orbitRel G (MilnorJoin G × F)) (e, y)
  rw [chartInv, ← hg]
  change (columnLabel i (g • e))⁻¹ • g • y = _
  rw [columnLabel_smul h, mul_inv_rev, mul_smul, inv_smul_smul]

omit [TopologicalSpace G] [TopologicalSpace F] in
theorem chartInv_chartFun {i j : ℕ} {b : MilnorJoin.Base G} (hj : b ∈ columnSet G j) (y : F) :
    chartInv j (chartFun i (b, y)) = ((columnLabel j b.out)⁻¹ * columnLabel i b.out) • y := by
  have h : (Quotient.mk _ b.out : MilnorJoin.Base G) ∈ columnSet G j := by rwa [Quotient.out_eq]
  rw [chartFun, chartInv_mk (mk_mem_columnSet.1 h), mul_smul]

theorem proj_chartFun (i : ℕ) (z : MilnorJoin.Base G × F) : proj G F (chartFun i z) = z.1 :=
  Quotient.out_eq _

theorem isOpenQuotientMap_restrictPreimage {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {q : X → B} (hq : IsOpenQuotientMap q) (S : Set B) :
    IsOpenQuotientMap (S.restrictPreimage q) :=
  ⟨fun b ↦ by
    obtain ⟨x, hx⟩ := hq.surjective b.1
    exact ⟨⟨x, mem_preimage.2 (by rw [hx]; exact b.2)⟩, Subtype.ext hx⟩,
    hq.continuous.restrictPreimage, hq.isOpenMap.restrictPreimage S⟩

variable [IsTopologicalGroup G] [ContinuousSMul G F]

theorem continuousOn_chartFun {i : ℕ} {S : Set (MilnorJoin.Base G)} (hS : S ⊆ columnSet G i) :
    Continuous fun z : S × F ↦ chartFun i (z.1.1, z.2) := by
  have hq := (isOpenQuotientMap_restrictPreimage (isOpenQuotientMap_quotientMk
    (Γ := G) (T := MilnorJoin G)) S).prodMap (IsOpenQuotientMap.id (X := F))
  refine hq.isQuotientMap.continuous_iff.2 ?_
  have h (e : Quotient.mk (orbitRel G (MilnorJoin G)) ⁻¹' S) : 0 < e.1.weight i := hS e.2
  have hc : Continuous fun z : (Quotient.mk (orbitRel G (MilnorJoin G)) ⁻¹' S) × F ↦
      (Quotient.mk _ (z.1.1, columnLabel i z.1.1 • z.2) : Space G F) := by
    refine continuous_quotient_mk'.comp ((continuous_subtype_val.comp continuous_fst).prodMk ?_)
    exact ((continuous_columnLabel i).comp ((continuous_subtype_val.comp continuous_fst).subtype_mk
      fun z ↦ h z.1)).smul continuous_snd
  exact hc.congr fun z ↦ (chartFun_mk (h z.1) z.2).symm

theorem continuousOn_chartInv {i : ℕ} {S : Set (MilnorJoin.Base G)} (hS : S ⊆ columnSet G i) :
    Continuous fun w : ↥(proj G F ⁻¹' S) ↦ chartInv i w.1 := by
  have hq := isOpenQuotientMap_restrictPreimage (isOpenQuotientMap_quotientMk
    (Γ := G) (T := MilnorJoin G × F)) (proj G F ⁻¹' S)
  refine hq.isQuotientMap.continuous_iff.2 ?_
  have h (z : Quotient.mk (orbitRel G (MilnorJoin G × F)) ⁻¹' (proj G F ⁻¹' S)) :
      0 < z.1.1.weight i := hS z.2
  have hc : Continuous fun z : Quotient.mk (orbitRel G (MilnorJoin G × F)) ⁻¹' (proj G F ⁻¹' S) ↦
      (columnLabel i z.1.1)⁻¹ • z.1.2 :=
    ((continuous_columnLabel i).comp ((continuous_fst.comp continuous_subtype_val).subtype_mk
      h)).inv.smul (continuous_snd.comp continuous_subtype_val)
  exact hc.congr fun z ↦ (chartInv_mk (h z) z.1.2).symm

/-- The homeomorphism `S × F ≅ p⁻¹(S)` over a set of points with nonzero `i`-th coordinate. -/
def chartHomeomorph (i : ℕ) {S : Set (MilnorJoin.Base G)} (hS : S ⊆ columnSet G i) :
    S × F ≃ₜ ↥(proj G F ⁻¹' S) where
  toFun z := ⟨chartFun i (z.1.1, z.2), mem_preimage.2 (by
    rw [proj_chartFun]; exact z.1.2)⟩
  invFun w := (⟨proj G F w.1, w.2⟩, chartInv i w.1)
  left_inv z := Prod.ext (Subtype.ext (proj_chartFun i _)) (by
    refine (chartInv_chartFun (hS z.1.2) z.2).trans ?_
    rw [inv_mul_cancel, one_smul])
  right_inv w := Subtype.ext (by
    obtain ⟨w, hw⟩ := w
    induction w using Quotient.inductionOn with | _ z
    have h : 0 < z.1.weight i := hS hw
    refine (chartFun_mk h _).trans ?_
    exact congrArg (Quotient.mk _) (Prod.ext rfl ((congrArg (columnLabel i z.1 • ·)
      (chartInv_mk (e := z.1) h z.2)).trans (smul_inv_smul _ _))))
  continuous_toFun := (continuousOn_chartFun hS).subtype_mk _
  continuous_invFun := (((proj G F).continuous.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuousOn_chartInv hS)

end Chart

/-! ### The pair of Borel constructions -/

section Pair

variable [IsTopologicalGroup G] {F : Type} [TopologicalSpace F] [MulAction G F]
  [ContinuousSMul G F] (A : SubMulAction G F)

/-- The Borel construction of an invariant subset is a subspace. -/
theorem isEmbedding_incl : IsEmbedding (incl A) := by
  let i : MilnorJoin G × A → MilnorJoin G × F := Prod.map id Subtype.val
  have hi : IsEmbedding i := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G (MilnorJoin G × F))) :=
    isOpenQuotientMap_quotientMk
  have hq' : IsOpenQuotientMap (Quotient.mk (orbitRel G (MilnorJoin G × A))) :=
    isOpenQuotientMap_quotientMk
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 (incl A).continuous) fun U hU ↦ ?_⟩,
    injective_incl A⟩
  obtain ⟨O, hO, hOU⟩ := hi.isOpen_iff.1 (hU.preimage hq'.continuous)
  refine isOpen_induced_iff.2 ⟨Quotient.mk _ '' O, hq.isOpenMap O hO, ?_⟩
  ext z
  induction z using Quotient.inductionOn with | _ y
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨g, hg⟩ : ∃ g : G, g • i y = x := Quotient.exact he
    have hm : g • y ∈ Quotient.mk (orbitRel G (MilnorJoin G × A)) ⁻¹' U := by
      rw [← hOU]
      exact (show g • i y ∈ O from hg ▸ hx)
    have he' : Quotient.mk (orbitRel G (MilnorJoin G × A)) (g • y) = Quotient.mk _ y :=
      Quotient.sound ⟨g, rfl⟩
    exact he' ▸ (show Quotient.mk (orbitRel G (MilnorJoin G × A)) (g • y) ∈ U from hm)
  · intro hy
    exact ⟨i y, (show y ∈ i ⁻¹' O by rw [hOU]; exact hy), rfl⟩

/-- The pair `(F_G, A_G)` of Borel constructions. -/
def pair : TopPair := TopPair.of (ofHom (incl A)) (isEmbedding_incl A)

/-- The projection of `F_G` to `BG`. -/
abbrev projHom (G F : Type) [Group G] [TopologicalSpace G] [TopologicalSpace F] [MulAction G F] :
    of (Space G F) ⟶ of (MilnorJoin.Base G) := ofHom (proj G F)

/-- The pair `(F_G, A_G)` as a pair of a space and a subset. -/
def rangeIso : pair A ≅ TopPair.ofSubset (X := of (Space G F)) (range (incl A)) :=
  TopPair.isoOfSubsetRange (pair A)

/-- The inclusion `y ↦ [e, y]` of the fibre `(F, A)`. -/
def fiberAt (e : MilnorJoin G) : TopPair.ofSubset (X := of F) (A : Set F) ⟶ pair A :=
  TopPair.ofHom (Y := pair A)
    (ofHom ⟨fun y ↦ Quotient.mk _ (e, y), continuous_quotient_mk'.comp (by fun_prop)⟩)
    (ofHom ⟨fun y : A ↦ Quotient.mk _ (e, y), continuous_quotient_mk'.comp (by fun_prop)⟩) rfl

variable {k : Type} [Field k] {r : ℕ}

local notation "kk" => ModuleCat.of k k

/-- All inclusions of the fibre induce the same homomorphism in cohomology. -/
theorem singularCohomologyMap_fiberAt_eq (e e' : MilnorJoin G) (p : ℕ) :
    TopPair.singularCohomologyMap (R := kk) (k := k) (M := kk) (fiberAt A e) p =
      TopPair.singularCohomologyMap (fiberAt A e') p := by
  have := Lashof.contractible G
  let δ : Path e e' := (PathConnectedSpace.joined _ _).somePath
  have hq (Y : Type) [TopologicalSpace Y] [MulAction G Y] :
      Continuous (Quotient.mk (orbitRel G (MilnorJoin G × Y))) := continuous_quotient_mk'
  let H₁ : TopCat.Homotopy (TopPair.Hom.fst (fiberAt A e)) (TopPair.Hom.fst (fiberAt A e')) :=
    { toFun := fun z : unitInterval × F ↦ Quotient.mk _ (δ z.1, z.2)
      continuous_toFun := (hq F).comp (by fun_prop)
      map_zero_left := fun f ↦ by simp only [Path.source]; rfl
      map_one_left := fun f ↦ by simp only [Path.target]; rfl }
  let H₂ : TopCat.Homotopy (TopPair.Hom.snd (fiberAt A e)) (TopPair.Hom.snd (fiberAt A e')) :=
    { toFun := fun z : unitInterval × A ↦ Quotient.mk _ (δ z.1, z.2)
      continuous_toFun := (hq A).comp (by fun_prop)
      map_zero_left := fun f ↦ by simp only [Path.source]; rfl
      map_one_left := fun f ↦ by simp only [Path.target]; rfl }
  exact TopPair.Homotopy.congr_singularCohomologyMap ⟨H₁, H₂, TopCat.ext fun _ ↦ rfl⟩ _ _ _ p

omit [IsTopologicalGroup G] in
/-- A path connected group acts trivially on the cohomology of a pair. -/
theorem isInvariantClass_of_pathConnected [PathConnectedSpace G]
    (u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology kk k kk r) :
    IsInvariantClass A u := by
  intro g
  let δ : Path g 1 := (PathConnectedSpace.joined _ _).somePath
  let τ (g : G) : TopPair.ofSubset (X := of F) (A : Set F) ⟶ TopPair.ofSubset (X := of F) A :=
    TopPair.ofHom (ofHom (⟨fun y : F ↦ g • y, continuous_const_smul g⟩ : C(F, F)))
      (ofHom (⟨fun y : A ↦ g • y, continuous_const_smul g⟩ : C(A, A))) rfl
  have hτ (g : G) : τ g = smulPairMap A g :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun f : F ↦ (smulPairMap_fst_apply A g f).symm)
  have hc (Y : Type) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
      Continuous fun z : unitInterval × Y ↦ δ z.1 • z.2 :=
    (δ.continuous.comp continuous_fst).smul continuous_snd
  let H₁ : TopCat.Homotopy (TopPair.Hom.fst (τ g)) (TopPair.Hom.fst (τ 1)) :=
    { toFun := fun z : unitInterval × F ↦ δ z.1 • z.2
      continuous_toFun := hc F
      map_zero_left := fun f ↦ congrArg (fun a : G ↦ a • (show F from f)) δ.source
      map_one_left := fun f ↦ congrArg (fun a : G ↦ a • (show F from f)) δ.target }
  let H₂ : TopCat.Homotopy (TopPair.Hom.snd (τ g)) (TopPair.Hom.snd (τ 1)) :=
    { toFun := fun z : unitInterval × A ↦ δ z.1 • z.2
      continuous_toFun := hc A
      map_zero_left := fun f ↦ congrArg (fun a : G ↦ a • (show A from f)) δ.source
      map_one_left := fun f ↦ congrArg (fun a : G ↦ a • (show A from f)) δ.target }
  have h := TopPair.Homotopy.congr_singularCohomologyMap
    ⟨H₁, H₂, TopCat.ext fun _ ↦ rfl⟩ kk k kk r
  have h1 : smulPairMap A (1 : G) = 𝟙 _ :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun f : F ↦ (smulPairMap_fst_apply A (1 : G) f).trans
      (one_smul G f))
  rw [← hτ, h, hτ, h1, TopPair.singularCohomologyMap_id]
  rfl

/-- The chart of the pair `(F_G, A_G)` over a set of points with nonzero `i`-th coordinate. -/
def columnChart (i : ℕ) {S : Set (MilnorJoin.Base G)} (hS : S ⊆ columnSet G i) :
    PairChart (F := of F) (A : Set F) (projHom G F) (range (incl A)) S where
  base := of S
  total := chartHomeomorph i hS
  baseHomeo := Homeomorph.refl _
  mem_iff z := (mk_mem_range_incl A _).trans
    ⟨fun h ↦ by simpa [smul_smul] using A.smul_mem (columnLabel i z.1.1.out)⁻¹ h, A.smul_mem _⟩
  proj z := proj_chartFun i _

/-! ### The class -/

omit [IsTopologicalGroup G] [ContinuousSMul G F] in
theorem chartInv_mem {i : ℕ} {w : Space G F} (h : proj G F w ∈ columnSet G i)
    (hw : w ∈ range (incl A)) : chartInv i w ∈ A := by
  induction w using Quotient.inductionOn with | _ z
  rw [show chartInv i (Quotient.mk _ z : Space G F) = _ from chartInv_mk (e := z.1) h z.2]
  exact A.smul_mem _ ((mk_mem_range_incl A z).1 hw)

/-- The retraction of the part of `(F_G, A_G)` over a set of points with nonzero `i`-th coordinate
to the fibre. -/
def columnRetraction (i : ℕ) {S : Set (MilnorJoin.Base G)} (hS : S ⊆ columnSet G i) :
    overPair (projHom G F) (range (incl A)) S ⟶ TopPair.ofSubset (X := of F) (A : Set F) :=
  TopPair.ofHom (ofHom ⟨fun w ↦ chartInv i w.1, continuousOn_chartInv hS⟩)
    (ofHom ⟨fun w ↦ ⟨chartInv i w.1, chartInv_mem A (hS w.2.1) w.2.2⟩,
      ((continuousOn_chartInv hS).comp (f := fun w : ↥(projHom G F ⁻¹' S ∩ range (incl A)) ↦
        (⟨w.1, w.2.1⟩ : ↥(proj G F ⁻¹' S))) (by fun_prop)).subtype_mk _⟩) rfl

/-- A chart followed by a retraction is a translation on every fibre. -/
theorem fiberIncl_columnRetraction {i j : ℕ} {S : Set (MilnorJoin.Base G)}
    (hi : S ⊆ columnSet G i) {T : Set (MilnorJoin.Base G)} (hj : T ⊆ columnSet G j) (hST : S ⊆ T)
    (b : S) : ConePair.fiberIncl (S := (columnChart A i hi).base) (X := of F) b (A : Set F) ≫
      (columnChart A i hi).pairMap ≫ overPairMap (projHom G F) hST ≫ columnRetraction A j hj =
        smulPairMap A ((columnLabel j b.1.out)⁻¹ * columnLabel i b.1.out) :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun y ↦ by
    have h₂ := ConePair.fiberIncl_fst_apply (S := of S) (X := of F) b (A : Set F) y
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
      ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    refine Eq.trans ?_ (smulPairMap_fst_apply A _ y).symm
    refine (congrArg (fun w ↦ TopPair.Hom.fst (columnRetraction A j hj) (TopPair.Hom.fst
      (overPairMap (projHom G F) hST)
        (TopPair.Hom.fst (columnChart A i hi).pairMap w))) h₂).trans ?_
    exact (congrArg (TopPair.Hom.fst (columnRetraction A j hj)) (overPairMap_fst_apply (projHom G F)
      (range (incl A)) hST ((columnChart A i hi).total (b, y)))).trans
        (chartInv_chartFun (hj (hST b.2)) (show F from y)))

/-- **A generator extends to the Borel construction.** -/
theorem exists_class [PathConnectedSpace G]
    {u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology kk k kk r}
    (hu : BorelDimension.IsGenerator (k := k) u) : ∃ t : (pair A).singularCohomology kk k kk r,
      ∀ e : MilnorJoin G, TopPair.singularCohomologyMap (fiberAt A e) r t = u := by
  have hinv := isInvariantClass_of_pathConnected A u
  have hret {i j : ℕ} {S T : Set (MilnorJoin.Base G)} (hi : S ⊆ columnSet G i)
      (hj : T ⊆ columnSet G j) (hST : S ⊆ T) (b : S) : TopPair.singularCohomologyMap
        (ConePair.fiberIncl (S := (columnChart A i hi).base) (X := of F) b (A : Set F)) r
          (TopPair.singularCohomologyMap (columnChart A i hi).pairMap r
            (TopPair.singularCohomologyMap (overPairMap (projHom G F) hST) r
              (TopPair.singularCohomologyMap (columnRetraction A j hj) r u))) = u := by
    rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
      ← TopPair.singularCohomologyMap_comp_apply]
    exact (congrArg (fun f ↦ TopPair.singularCohomologyMap f r u)
      (fiberIncl_columnRetraction A hi hj hST b)).trans (hinv _)
  obtain ⟨v, hv⟩ := BorelDimension.exists_class_of_cover (projHom G F) (range (incl A))
    (isOpen_columnSet (G := G)) (iUnion_columnSet (G := G))
    (fun i S hS hSo v hv ↦ BorelDimension.eq_zero_of_chart hu (columnChart A i hS) v hv)
    (fun i ↦ TopPair.singularCohomologyMap (columnRetraction A i subset_rfl) r u)
    (fun i j ↦ by
      let C := columnChart A i (inter_subset_left : columnSet G i ∩ columnSet G j ⊆ _)
      refine ((ConcreteCategory.isIso_iff_bijective _).1 (C.isIso_pairMap (k := k) r)).1 ?_
      refine sub_eq_zero.1 (BorelDimension.eq_zero_of_prodPair hu _ fun b ↦ ?_)
      refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
      exact (hret inter_subset_left subset_rfl inter_subset_left b).trans
        (hret inter_subset_left subset_rfl inter_subset_right b).symm)
  refine ⟨TopPair.singularCohomologyMap (rangeIso A).hom r v, fun e ↦ ?_⟩
  have h0 : 0 < (Lashof.origin G).weight 0 := by simp [Lashof.origin]
  let b : columnSet G 0 := ⟨(Quotient.mk _ (Lashof.origin G) : MilnorJoin.Base G), h0⟩
  let C := columnChart A 0 (subset_rfl : columnSet G 0 ⊆ _)
  have hC : TopPair.singularCohomologyMap (C.fiber b) r v = u := by
    rw [← C.fiberIncl_comp_pairMap b, TopPair.singularCohomologyMap_comp_apply,
      TopPair.singularCohomologyMap_comp_apply, hv]
    have h := hret subset_rfl subset_rfl subset_rfl b
    rwa [overPairMap_refl, TopPair.singularCohomologyMap_id] at h
  have hf : C.fiber b ≫ (rangeIso A).inv = fiberAt A (Lashof.origin G) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun y ↦ by
      rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
      refine (TopPair.isoOfSubsetRange_inv_fst_apply _ _).trans
        ((TopPair.ofSubsetMap_fst_apply _ _ y).trans ((chartFun_mk h0 (show F from y)).trans ?_))
      have h1 : columnLabel 0 (Lashof.origin G) = 1 := dite_eq_left h0
      exact congrArg (fun z : F ↦ (Quotient.mk _ (Lashof.origin G, z) : Space G F))
        ((congrArg (fun a : G ↦ a • (show F from y)) h1).trans (one_smul G (show F from y))))
  rw [singularCohomologyMap_fiberAt_eq A e (Lashof.origin G), ← hf,
    ← TopPair.singularCohomologyMap_comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      hC]

/-- A class `t ∈ H^r_G(F, A; k)` is a **Thom class** if `a ↦ p^*a ⌣ t` is an isomorphism from
`H^q(BG; k)` to `H^{q+r}_G(F, A; k)` for every `q`, and `H^m_G(F, A; k) = 0` for `m < r`. -/
structure IsThomClass (t : (pair A).singularCohomology kk k kk r) : Prop where
  bijective : ∀ (q m : ℕ) (h : q + r = m), Function.Bijective
    ((pair A).pullbackCup kk (projHom G F) r q m h t)
  vanish : ∀ m < r, Subsingleton ((pair A).singularCohomology kk k kk m)

/-- **The Leray–Hirsch theorem** for the pair `(F_G, A_G)` over `BG`. -/
theorem bijective_pairLerayHirsch {ι : ℕ → Type} [∀ p, Fintype (ι p)]
    (c : ∀ p, ι p → (pair A).singularCohomology kk k kk p) (b : ∀ p, ι p →
      (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology kk k kk p)
    (hc : ∀ e p i, TopPair.singularCohomologyMap (fiberAt A e) p (c p i) = b p i)
    (hi : ∀ p i, IsInvariantClass A (b p i))
    (hb : ∀ p, LinearIndependent k (b p) ∧ ⊤ ≤ Submodule.span k (range (b p))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch kk (pair A) (projHom G F) c m) := by
  refine bijective_pairLerayHirsch_of_ofSubsetRange (pair A) _ c m ?_
  refine bijective_pairLerayHirsch_of_localProduct (F := of F) (A := (A : Set F)) (projHom G F)
    (range (incl A)) _ (isOpen_columnSet (G := G)) (iUnion_columnSet (G := G))
    (fun T _ ⟨i, hT⟩ ↦ ⟨columnChart A i hT, fun x p ↦ ?_⟩) m
  let C := columnChart A i hT
  have hf : C.fiber x ≫ (rangeIso A).inv =
      smulPairMap A (columnLabel i x.1.out) ≫ fiberAt A x.1.out :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun y ↦ by
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply]
      refine (TopPair.isoOfSubsetRange_inv_fst_apply _ _).trans
        ((TopPair.ofSubsetMap_fst_apply _ _ y).trans ?_)
      exact congrArg (TopPair.Hom.fst (fiberAt A x.1.out))
        (smulPairMap_fst_apply A (columnLabel i x.1.out) (show F from y)).symm)
  have h : (fun j ↦ TopPair.singularCohomologyMap (C.fiber x) p
      (TopPair.singularCohomologyMap (rangeIso A).inv p (c p j))) = b p := funext fun j ↦ by
    rw [← TopPair.singularCohomologyMap_comp_apply, hf, TopPair.singularCohomologyMap_comp_apply,
      hc, hi]
  change LinearIndependent k (fun j ↦ TopPair.singularCohomologyMap (C.fiber x) p
      (TopPair.singularCohomologyMap (rangeIso A).inv p (c p j))) ∧
    ⊤ ≤ Submodule.span k (range fun j ↦ TopPair.singularCohomologyMap (C.fiber x) p
      (TopPair.singularCohomologyMap (rangeIso A).inv p (c p j)))
  rw [h]
  exact hb p

/-- **The Thom isomorphism** for a pair `(F, A)` with the cohomology of a disk and its boundary and
a path connected group: there is a Thom class with restriction `u` to the fibres. -/
theorem exists_thomClass [PathConnectedSpace G]
    {u : (TopPair.ofSubset (X := of F) (A : Set F)).singularCohomology kk k kk r}
    (hu : BorelDimension.IsGenerator (k := k) u) : ∃ t : (pair A).singularCohomology kk k kk r,
      (∀ e : MilnorJoin G, TopPair.singularCohomologyMap (fiberAt A e) r t = u) ∧
      IsThomClass A t := by
  obtain ⟨t, ht⟩ := exists_class A hu
  have hb (m : ℕ) := bijective_pairLerayHirsch A (oneClass t) (oneClass u)
    (fun e p i ↦ by rw [singularCohomologyMap_oneClass, ht])
    (fun p i ↦ isInvariantClass_of_pathConnected A _) hu m
  refine ⟨t, ht, fun q m h ↦ bijective_pullbackCup_of_oneClass _ t q m h (hb m), fun m hm ↦ ?_⟩
  have : IsEmpty (LHIndex (fun p ↦ PLift (p = r)) m) :=
    ⟨fun ⟨⟨⟨p, q⟩, h⟩, ⟨h'⟩⟩ ↦ by simp only at h h'; omega⟩
  exact (hb m).2.subsingleton

end Pair

end TopComb.JoinBorel
