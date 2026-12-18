module

public import TopComb.TransformationGroups.AssociatedBundle

/-!
# Maps between associated bundles

Theorem II.2.7 and Corollary II.2.8 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972).

Let `S` and `T` be topological groups, `A` a locally compact `S`-space and `A'` a `T`-space (the
book's right actions `a s` are read as the left actions `s⁻¹ • a`). Let `p_X : X → B` be a
principal `S`-bundle and `p_Y : Y → B` a principal `T`-bundle, given by equivariant charts
(`TopComb.HasEquivariantCharts`).

* `TopComb.MapST S T A A'`: the space `Map(A, A')` of maps `A → A'` with the compact-open
  topology and the action `((s, t) f)(a) = t f(s⁻¹ a)` of `S × T`.
* `TopComb.FiberProd hX hY`: the fibered product `Δ = {(x, y) | p_X x = p_Y y}` with the action
  `(s, t)(x, y) = (s x, t y)`; `TopComb.FiberProd.hasEquivariantCharts`: `Δ → B` is a principal
  `S × T`-bundle.
* `TopComb.mapOverEquivFamily`: maps `A ×_S X → A' ×_T Y` over `B` correspond to the
  `S × T`-equivariant maps `Φ : Δ → Map(A, A')`, by `φ[a, x] = [Φ(x, y)(a), y]`, and
  `TopComb.mapOverEquivSection`: to the cross sections of `Map(A, A') ×_{S × T} Δ → B`
  (Theorem II.2.7).
* `TopComb.equivariantMaps`, `TopComb.equivariantMapOverEquivSection`: for actions of `G` on `A`
  and `A'` commuting with those of `S` and `T`, the `G`-equivariant maps over `B` correspond to
  the cross sections of `Map_G(A, A') ×_{S × T} Δ → B` (Corollary II.2.8).
-/

@[expose] public section

noncomputable section

open Set Topology Function TauCeti

namespace TopComb

/-! ### The space of maps with the action of `S × T` -/

/-- The space `Map(A, A')` of maps `A → A'`, with the compact-open topology, as a space with the
action `((s, t) f)(a) = t f(s⁻¹ a)` of `S × T` (Bredon, *Introduction to Compact Transformation
Groups*, Section II.2 (p. 76), with right actions on `A` and `A'`: `((s, t) f)(a) = f(a s) t⁻¹`). -/
@[ext]
structure MapST (S T A A' : Type*) [TopologicalSpace A] [TopologicalSpace A'] where
  /-- The underlying map `A → A'`. -/
  toMap : C(A, A')

namespace MapST

variable {S T A A' : Type*} [TopologicalSpace A] [TopologicalSpace A']

instance : TopologicalSpace (MapST S T A A') :=
  TopologicalSpace.induced MapST.toMap inferInstance

theorem continuous_toMap : Continuous (MapST.toMap : MapST S T A A' → C(A, A')) :=
  continuous_induced_dom

theorem continuous_mk : Continuous (MapST.mk : C(A, A') → MapST S T A A') :=
  continuous_induced_rng.2 continuous_id

variable [Group S] [Group T] [MulAction S A] [MulAction T A']

section ConstSMul

variable [ContinuousConstSMul S A] [ContinuousConstSMul T A']

instance : SMul (S × T) (MapST S T A A') where
  smul st f := ⟨⟨fun a => st.2 • f.toMap (st.1⁻¹ • a),
    (continuous_const_smul _).comp (f.toMap.continuous.comp (continuous_const_smul _))⟩⟩

theorem smul_toMap_apply (st : S × T) (f : MapST S T A A') (a : A) :
    (st • f).toMap a = st.2 • f.toMap (st.1⁻¹ • a) :=
  rfl

instance : MulAction (S × T) (MapST S T A A') where
  one_smul f := by
    ext a
    simp [smul_toMap_apply]
  mul_smul st st' f := by
    ext a
    simp [smul_toMap_apply, mul_smul]

end ConstSMul

instance [TopologicalSpace S] [TopologicalSpace T] [IsTopologicalGroup S] [ContinuousSMul S A]
    [ContinuousSMul T A'] [LocallyCompactSpace A] : ContinuousSMul (S × T) (MapST S T A A') where
  continuous_smul := by
    let g : C(((S × T) × MapST S T A A') × A, A') :=
      ⟨fun q => q.1.1.2 • q.1.2.toMap (q.1.1.1⁻¹ • q.2),
        (continuous_snd.comp (continuous_fst.comp continuous_fst)).smul
          ((continuous_toMap.comp (continuous_snd.comp continuous_fst)).eval
            ((continuous_fst.comp (continuous_fst.comp continuous_fst)).inv.smul
              continuous_snd))⟩
    exact continuous_mk.comp g.curry.continuous

end MapST

/-! ### The fibered product of two principal bundles -/

section FiberProd

variable {S T X Y B : Type*} [Group S] [Group T] [TopologicalSpace S] [TopologicalSpace T]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B] [MulAction S X] [MulAction T Y]
  {pX : X → B} {pY : Y → B}

/-- The fibered product `Δ = {(x, y) ∈ X × Y | p_X x = p_Y y}` of a principal `S`-bundle
`p_X : X → B` and a principal `T`-bundle `p_Y : Y → B` (Bredon, *Introduction to Compact
Transformation Groups*, Section II.2 (p. 77)), with the topology of a subspace of `X × Y`. -/
@[ext]
structure FiberProd (hX : HasEquivariantCharts S pX) (hY : HasEquivariantCharts T pY) where
  /-- The point of `X`. -/
  fst : X
  /-- The point of `Y`. -/
  snd : Y
  proj_eq : pX fst = pY snd

variable {hX : HasEquivariantCharts S pX} {hY : HasEquivariantCharts T pY}

namespace FiberProd

instance : TopologicalSpace (FiberProd hX hY) :=
  TopologicalSpace.induced (fun δ => (δ.fst, δ.snd)) inferInstance

theorem continuous_pair : Continuous fun δ : FiberProd hX hY => (δ.fst, δ.snd) :=
  continuous_induced_dom

theorem continuous_fst : Continuous (FiberProd.fst : FiberProd hX hY → X) :=
  continuous_pair.fst

theorem continuous_snd : Continuous (FiberProd.snd : FiberProd hX hY → Y) :=
  continuous_pair.snd

theorem continuous_to {Z : Type*} [TopologicalSpace Z] {f : Z → FiberProd hX hY}
    (h₁ : Continuous fun z => (f z).fst) (h₂ : Continuous fun z => (f z).snd) : Continuous f :=
  continuous_induced_rng.2 (h₁.prodMk h₂)

/-- The projection `(x, y) ↦ p_X x = p_Y y` of `Δ` to `B`. -/
def proj (δ : FiberProd hX hY) : B :=
  pX δ.fst

instance : SMul (S × T) (FiberProd hX hY) where
  smul st δ := ⟨st.1 • δ.fst, st.2 • δ.snd, by rw [hX.proj_smul, hY.proj_smul]; exact δ.proj_eq⟩

@[simp]
theorem smul_fst (st : S × T) (δ : FiberProd hX hY) : (st • δ).fst = st.1 • δ.fst :=
  rfl

@[simp]
theorem smul_snd (st : S × T) (δ : FiberProd hX hY) : (st • δ).snd = st.2 • δ.snd :=
  rfl

/-- The action `(s, t)(x, y) = (s x, t y)` of `S × T` on `Δ`. -/
instance : MulAction (S × T) (FiberProd hX hY) where
  one_smul δ := FiberProd.ext (one_smul S δ.fst) (one_smul T δ.snd)
  mul_smul st st' δ := FiberProd.ext (mul_smul st.1 st'.1 δ.fst) (mul_smul st.2 st'.2 δ.snd)

variable (hX hY) in
/-- A point `(x, y)` of `Δ` over a point `x` of `X`. -/
def ofFst (x : X) : FiberProd hX hY :=
  ⟨x, Classical.choose (hY.surjective (pX x)), (Classical.choose_spec (hY.surjective (pX x))).symm⟩

theorem snd_mem {φ : BundleChart S pX} {ψ : BundleChart T pY}
    (δ : (proj : FiberProd hX hY → B) ⁻¹' (φ.base ∩ ψ.base)) : pY δ.1.snd ∈ ψ.base := by
  rw [← δ.1.proj_eq]
  exact δ.2.2

end FiberProd

theorem BundleChart.apply_inv_fst {F : Type*} [TopologicalSpace F] {p : X → B}
    (φ : BundleChart F p) (x : X) (hx : p x ∈ φ.base) (u : φ.base) (hu : (u : B) = p x) :
    φ ((φ.inv x hx).1, u) = x := by
  have : u = (φ.inv x hx).2 := Subtype.ext (hu.trans (φ.coe_inv_snd x hx).symm)
  rw [this, Prod.mk.eta, φ.apply_inv]

/-- The homeomorphism `(S × T) × (U ∩ V) ≅ Δ|(U ∩ V)`, `((s, t), u) ↦ (φ(s, u), ψ(t, u))`, of
charts `φ` of `p_X` and `ψ` of `p_Y`. -/
def prodChartHomeomorph (φ : BundleChart S pX) (ψ : BundleChart T pY) :
    (S × T) × ↥(φ.base ∩ ψ.base) ≃ₜ (FiberProd.proj : FiberProd hX hY → B) ⁻¹' (φ.base ∩ ψ.base)
    where
  toFun z := ⟨⟨φ (z.1.1, inclusion inter_subset_left z.2),
      ψ (z.1.2, inclusion inter_subset_right z.2),
      (φ.proj_apply (z.1.1, inclusion inter_subset_left z.2)).trans
        (ψ.proj_apply (z.1.2, inclusion inter_subset_right z.2)).symm⟩,
    show pX (φ _) ∈ φ.base ∩ ψ.base from
      (φ.proj_apply (z.1.1, inclusion inter_subset_left z.2)).symm ▸ z.2.2⟩
  invFun := fun δ : (FiberProd.proj : FiberProd hX hY → B) ⁻¹' (φ.base ∩ ψ.base) =>
      (((φ.inv δ.1.fst δ.2.1).1, (ψ.inv δ.1.snd (FiberProd.snd_mem δ)).1),
      ⟨pX δ.1.fst, δ.2⟩)
  left_inv z := by
    obtain ⟨⟨s, t⟩, u⟩ := z
    have h1 := φ.inv_apply (s, inclusion inter_subset_left u) (φ.apply_mem _)
    have h2 := ψ.inv_apply (t, inclusion inter_subset_right u) (ψ.apply_mem _)
    dsimp only
    rw [h1, h2]
    exact Prod.ext rfl (Subtype.ext (φ.proj_apply (s, inclusion inter_subset_left u)))
  right_inv δ := by
    obtain ⟨⟨x, y, hxy⟩, hδ⟩ := δ
    exact Subtype.ext (FiberProd.ext (φ.apply_inv_fst _ _ _ rfl) (ψ.apply_inv_fst _ _ _ hxy))
  continuous_toFun := (FiberProd.continuous_to
      (φ.continuous_apply.comp (continuous_fst.fst.prodMk
        ((continuous_inclusion inter_subset_left).comp continuous_snd)))
      (ψ.continuous_apply.comp (continuous_fst.snd.prodMk
        ((continuous_inclusion inter_subset_right).comp continuous_snd)))).subtype_mk _
  continuous_invFun := by
    have h1 : Continuous fun δ : (FiberProd.proj : FiberProd hX hY → B) ⁻¹' (φ.base ∩ ψ.base) =>
        φ.inv δ.1.fst δ.2.1 :=
      φ.continuous_inv.comp
        (f := fun δ : (FiberProd.proj : FiberProd hX hY → B) ⁻¹' (φ.base ∩ ψ.base) =>
          (⟨δ.1.fst, δ.2.1⟩ : ↥(pX ⁻¹' φ.base)))
        ((FiberProd.continuous_fst.comp continuous_subtype_val).subtype_mk _)
    have h2 : Continuous fun δ : (FiberProd.proj : FiberProd hX hY → B) ⁻¹' (φ.base ∩ ψ.base) =>
        ψ.inv δ.1.snd (FiberProd.snd_mem δ) :=
      ψ.continuous_inv.comp
        (f := fun δ : (FiberProd.proj : FiberProd hX hY → B) ⁻¹' (φ.base ∩ ψ.base) =>
          (⟨δ.1.snd, FiberProd.snd_mem δ⟩ : ↥(pY ⁻¹' ψ.base)))
        ((FiberProd.continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact (h1.fst.prodMk h2.fst).prodMk
      ((hX.continuous_proj.comp
        (FiberProd.continuous_fst.comp continuous_subtype_val)).subtype_mk _)

/-- The chart `(S × T) × (U ∩ V) ≅ Δ|(U ∩ V)`, `((s, t), u) ↦ (φ(s, u), ψ(t, u))`, of charts `φ`
of `p_X` and `ψ` of `p_Y`. -/
def prodChart (φ : BundleChart S pX) (ψ : BundleChart T pY) :
    BundleChart (S × T) (FiberProd.proj : FiberProd hX hY → B) where
  base := φ.base ∩ ψ.base
  isOpen_base := φ.isOpen_base.inter ψ.isOpen_base
  toHomeomorph := prodChartHomeomorph φ ψ
  proj_toHomeomorph z := φ.proj_apply (z.1.1, inclusion inter_subset_left z.2)

theorem prodChart_apply (φ : BundleChart S pX) (ψ : BundleChart T pY)
    (z : (S × T) × ↥(φ.base ∩ ψ.base)) :
    prodChart (hX := hX) (hY := hY) φ ψ z = ⟨φ (z.1.1, inclusion inter_subset_left z.2),
      ψ (z.1.2, inclusion inter_subset_right z.2),
      (φ.proj_apply (z.1.1, inclusion inter_subset_left z.2)).trans
        (ψ.proj_apply (z.1.2, inclusion inter_subset_right z.2)).symm⟩ :=
  rfl

variable (hX hY) in
/-- **The fibered product as a principal bundle** (Bredon, *Introduction to Compact
Transformation Groups*, Section II.2 (p. 77)). The products of equivariant charts make
`Δ → B`, `(x, y) ↦ p_X x = p_Y y`, a principal `S × T`-bundle whose action is
`(s, t)(x, y) = (s x, t y)`. -/
theorem FiberProd.hasEquivariantCharts :
    HasEquivariantCharts (S × T) (FiberProd.proj : FiberProd hX hY → B) where
  continuous_proj := hX.continuous_proj.comp FiberProd.continuous_fst
  exists_chart b := by
    obtain ⟨φ, hφ, hb⟩ := hX.exists_chart b
    obtain ⟨ψ, hψ, hb'⟩ := hY.exists_chart b
    refine ⟨prodChart φ ψ, fun g k u => ?_, ⟨hb, hb'⟩⟩
    exact FiberProd.ext (hφ g.1 k.1 _) (hψ g.2 k.2 _)

end FiberProd

/-! ### Maps over `B` and families of maps -/

section Maps

variable {S T A A' X Y B : Type*} [Group S] [Group T] [TopologicalSpace S] [TopologicalSpace T]
  [IsTopologicalGroup S] [IsTopologicalGroup T]
  [TopologicalSpace A] [TopologicalSpace A'] [MulAction S A] [MulAction T A']
  [ContinuousSMul S A] [ContinuousSMul T A']
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B] [MulAction S X] [MulAction T Y]
  {pX : X → B} {pY : Y → B} (hX : HasEquivariantCharts S pX) (hY : HasEquivariantCharts T pY)

/-- For a map `φ : A ×_S X → A' ×_T Y` over `B`, the map `((x, y), a) ↦ a'` with
`φ[a, x] = [a', y]`. -/
def familyFun (φ : {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
      ∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z})
    (q : FiberProd hX hY × A) : A' :=
  (hY.pullbackHomeomorph.symm ⟨(q.1.snd, φ.1 (BalancedProduct.mk S q.2 q.1.fst)), by
    rw [φ.2, hX.proj_balancedProj_mk]
    exact q.1.proj_eq.symm⟩).1

omit [IsTopologicalGroup S] [ContinuousSMul S A] in
theorem continuous_familyFun (φ : {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
      ∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z}) :
    Continuous (familyFun hX hY φ) :=
  continuous_fst.comp (hY.pullbackHomeomorph.symm.continuous.comp
    (((FiberProd.continuous_snd.comp continuous_fst).prodMk (φ.1.continuous.comp
      (continuous_quotient_mk'.comp (continuous_snd.prodMk
        (FiberProd.continuous_fst.comp continuous_fst))))).subtype_mk _))

/-- The family `Φ : Δ → Map(A, A')` of a map `φ : A ×_S X → A' ×_T Y` over `B`:
`φ[a, x] = [Φ(x, y)(a), y]`. -/
def familyOfMap (φ : {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
      ∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z}) :
    C(FiberProd hX hY, MapST S T A A') :=
  ⟨fun δ => ⟨ContinuousMap.curry ⟨_, continuous_familyFun hX hY φ⟩ δ⟩,
    MapST.continuous_mk.comp (ContinuousMap.curry _).continuous⟩

omit [IsTopologicalGroup S] [ContinuousSMul S A] in
theorem mk_familyOfMap (φ : {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
      ∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z})
    (δ : FiberProd hX hY) (a : A) :
    BalancedProduct.mk T ((familyOfMap hX hY φ δ).toMap a) δ.snd =
      φ.1 (BalancedProduct.mk S a δ.fst) :=
  hY.mk_pullbackHomeomorph_symm _

omit [IsTopologicalGroup S] in
theorem familyOfMap_smul (φ : {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
      ∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z})
    (st : S × T) (δ : FiberProd hX hY) :
    familyOfMap hX hY φ (st • δ) = st • familyOfMap hX hY φ δ := by
  refine MapST.ext <| ContinuousMap.ext fun a => hY.eq_of_mk_eq (x := st.2 • δ.snd) ?_
  show BalancedProduct.mk T ((familyOfMap hX hY φ (st • δ)).toMap a) (st • δ).snd =
    BalancedProduct.mk T (st.2 • (familyOfMap hX hY φ δ).toMap (st.1⁻¹ • a)) (st.2 • δ.snd)
  rw [mk_familyOfMap, FiberProd.smul_fst, balancedProduct_mk_smul_right, ← mk_familyOfMap,
    BalancedProduct.mk_smul_left, inv_smul_smul]

omit [IsTopologicalGroup S] [IsTopologicalGroup T] in
/-- Classes `[Φ(x, y)(a), y]` agree for pairs `(a, x)` with the same class in `A ×_S X`. -/
theorem mk_family_eq
    (Φ : {Φ : C(FiberProd hX hY, MapST S T A A') // ∀ (st : S × T) δ, Φ (st • δ) = st • Φ δ})
    {δ δ' : FiberProd hX hY} {a a' : A}
    (h : BalancedProduct.mk S a δ.fst = BalancedProduct.mk S a' δ'.fst) :
    BalancedProduct.mk T ((Φ.1 δ).toMap a) δ.snd =
      BalancedProduct.mk T ((Φ.1 δ').toMap a') δ'.snd := by
  obtain ⟨s, hs₁, hs₂⟩ := BalancedProduct.mk_eq_mk_iff.1 h
  obtain ⟨t, ht⟩ := hY.exists_smul_eq (x := δ'.snd) (y := δ.snd) (by
    rw [← δ'.proj_eq, ← δ.proj_eq, ← hs₂, hX.proj_smul])
  have hδ : δ = (s, t) • δ' := FiberProd.ext hs₂.symm ht.symm
  subst hδ hs₁
  rw [Φ.2, MapST.smul_toMap_apply, FiberProd.smul_snd]
  simp only [inv_smul_smul, BalancedProduct.mk_smul_left]

/-- For an equivariant family `Φ : Δ → Map(A, A')`, the map `[a, x] ↦ [Φ(x, y)(a), y]` with
`p_Y y = p_X x`. -/
def mapOfFamilyFun
    (Φ : {Φ : C(FiberProd hX hY, MapST S T A A') // ∀ (st : S × T) δ, Φ (st • δ) = st • Φ δ})
    (z : BalancedProduct S A X) : BalancedProduct T A' Y :=
  BalancedProduct.mk T ((Φ.1 (FiberProd.ofFst hX hY z.out.2)).toMap z.out.1)
    (FiberProd.ofFst hX hY z.out.2).snd

omit [IsTopologicalGroup S] [IsTopologicalGroup T] in
theorem mapOfFamilyFun_mk
    (Φ : {Φ : C(FiberProd hX hY, MapST S T A A') // ∀ (st : S × T) δ, Φ (st • δ) = st • Φ δ})
    (δ : FiberProd hX hY) (a : A) {x : X} (hx : δ.fst = x) :
    mapOfFamilyFun hX hY Φ (BalancedProduct.mk S a x) =
      BalancedProduct.mk T ((Φ.1 δ).toMap a) δ.snd := by
  subst hx
  exact mk_family_eq hX hY Φ (Quotient.out_eq _)

omit [IsTopologicalGroup S] [IsTopologicalGroup T] in
theorem continuous_mapOfFamilyFun [LocallyCompactSpace A]
    (Φ : {Φ : C(FiberProd hX hY, MapST S T A A') // ∀ (st : S × T) δ, Φ (st • δ) = st • Φ δ}) :
    Continuous (mapOfFamilyFun hX hY Φ) := by
  refine isQuotientMap_quotient_mk'.continuous_iff.2 (continuous_of_forall_isOpen fun q₀ => ?_)
  obtain ⟨ψ, -, hψ⟩ := hY.exists_chart (pX q₀.2)
  let W : Set (A × X) := {q | pX q.2 ∈ ψ.base}
  refine ⟨W, ψ.isOpen_base.preimage (hX.continuous_proj.comp continuous_snd), hψ, ?_⟩
  let δ : W → FiberProd hX hY := fun q =>
    ⟨q.1.2, ψ (1, ⟨pX q.1.2, q.2⟩), (ψ.proj_apply (1, ⟨pX q.1.2, q.2⟩)).symm⟩
  have hδ : Continuous δ := FiberProd.continuous_to (continuous_snd.comp continuous_subtype_val)
    (ψ.continuous_apply.comp (continuous_const.prodMk
      ((hX.continuous_proj.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)))
  have hform : ∀ q : W,
      W.domRestrict (mapOfFamilyFun hX hY Φ ∘ Quotient.mk (MulAction.orbitRel S (A × X))) q =
      BalancedProduct.mk T ((Φ.1 (δ q)).toMap q.1.1) (δ q).snd := fun q =>
    mapOfFamilyFun_mk hX hY Φ (δ q) q.1.1 rfl
  refine Continuous.congr ?_ fun q => (hform q).symm
  exact continuous_quotient_mk'.comp
    (((MapST.continuous_toMap.comp (Φ.1.continuous.comp hδ)).eval
      (continuous_fst.comp continuous_subtype_val)).prodMk (FiberProd.continuous_snd.comp hδ))

/-- The map `A ×_S X → A' ×_T Y` over `B`, `[a, x] ↦ [Φ(x, y)(a), y]`, of an equivariant family
`Φ : Δ → Map(A, A')`. -/
def mapOfFamily [LocallyCompactSpace A]
    (Φ : {Φ : C(FiberProd hX hY, MapST S T A A') // ∀ (st : S × T) δ, Φ (st • δ) = st • Φ δ}) :
    {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
      ∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z} :=
  ⟨⟨mapOfFamilyFun hX hY Φ, continuous_mapOfFamilyFun hX hY Φ⟩, fun z => by
    obtain ⟨⟨a, x⟩, rfl⟩ := Quotient.exists_rep z
    show balancedProj T A' pY (mapOfFamilyFun hX hY Φ (BalancedProduct.mk S a x)) =
      balancedProj S A pX (BalancedProduct.mk S a x)
    rw [mapOfFamilyFun_mk hX hY Φ (FiberProd.ofFst hX hY x) a (x := x) rfl, hY.proj_balancedProj_mk,
      hX.proj_balancedProj_mk]
    exact (FiberProd.ofFst hX hY x).proj_eq.symm⟩

omit [IsTopologicalGroup S] [IsTopologicalGroup T] in
theorem mapOfFamily_mk [LocallyCompactSpace A]
    (Φ : {Φ : C(FiberProd hX hY, MapST S T A A') // ∀ (st : S × T) δ, Φ (st • δ) = st • Φ δ})
    (δ : FiberProd hX hY) (a : A) :
    (mapOfFamily hX hY Φ).1 (BalancedProduct.mk S a δ.fst) =
      BalancedProduct.mk T ((Φ.1 δ).toMap a) δ.snd :=
  mapOfFamilyFun_mk hX hY Φ δ a rfl

omit [IsTopologicalGroup S] in
theorem mapOfFamily_familyOfMap [LocallyCompactSpace A]
    (φ : {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
      ∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z}) :
    mapOfFamily hX hY ⟨familyOfMap hX hY φ, familyOfMap_smul hX hY φ⟩ = φ :=
  Subtype.ext <| ContinuousMap.ext fun z => by
    obtain ⟨⟨a, x⟩, rfl⟩ := Quotient.exists_rep z
    exact (mapOfFamily_mk hX hY _ (FiberProd.ofFst hX hY x) a).trans
      (mk_familyOfMap hX hY φ _ a)

omit [IsTopologicalGroup S] in
theorem familyOfMap_mapOfFamily [LocallyCompactSpace A]
    (Φ : {Φ : C(FiberProd hX hY, MapST S T A A') // ∀ (st : S × T) δ, Φ (st • δ) = st • Φ δ}) :
    familyOfMap hX hY (mapOfFamily hX hY Φ) = Φ.1 :=
  ContinuousMap.ext fun δ => MapST.ext <| ContinuousMap.ext fun a =>
    hY.eq_of_mk_eq (x := δ.snd) <|
      (mk_familyOfMap hX hY _ δ a).trans (mapOfFamily_mk hX hY Φ δ a)

/-- **Maps of associated bundles** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem II.2.7 (p. 77), first part). For a principal `S`-bundle `p_X : X → B`, a principal
`T`-bundle `p_Y : Y → B`, a locally compact `S`-space `A` and a `T`-space `A'`, the maps
`φ : A ×_S X → A' ×_T Y` over `B` correspond to the `S × T`-equivariant maps
`Φ : Δ → Map(A, A')`, characterized by `φ[a, x] = [Φ(x, y)(a), y]`. -/
def mapOverEquivFamily [LocallyCompactSpace A] :
    {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
      ∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z} ≃
      {Φ : C(FiberProd hX hY, MapST S T A A') // ∀ (st : S × T) δ, Φ (st • δ) = st • Φ δ} where
  toFun φ := ⟨familyOfMap hX hY φ, familyOfMap_smul hX hY φ⟩
  invFun Φ := mapOfFamily hX hY Φ
  left_inv φ := mapOfFamily_familyOfMap hX hY φ
  right_inv Φ := Subtype.ext (familyOfMap_mapOfFamily hX hY Φ)

omit [IsTopologicalGroup S] in
theorem mk_mapOverEquivFamily [LocallyCompactSpace A]
    (φ : {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
      ∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z})
    (δ : FiberProd hX hY) (a : A) :
    BalancedProduct.mk T (((mapOverEquivFamily hX hY φ).1 δ).toMap a) δ.snd =
      φ.1 (BalancedProduct.mk S a δ.fst) :=
  mk_familyOfMap hX hY φ δ a

/-- **Maps of associated bundles as cross sections** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem II.2.7 (p. 77), second part). The maps
`φ : A ×_S X → A' ×_T Y` over `B` correspond to the cross sections `φ̄` of the associated bundle
`Map(A, A') ×_{S × T} Δ → B`, characterized by `φ̄(p(x, y)) = [Φ(x, y), (x, y)]` with
`φ[a, x] = [Φ(x, y)(a), y]`. -/
def mapOverEquivSection [LocallyCompactSpace A] :
    {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
      ∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z} ≃
      {s : C(B, BalancedProduct (S × T) (MapST S T A A') (FiberProd hX hY)) //
        ∀ b, balancedProj (S × T) (MapST S T A A') FiberProd.proj (s b) = b} :=
  (mapOverEquivFamily hX hY).trans
    ((FiberProd.hasEquivariantCharts hX hY).equivariantMapEquivSection (MapST S T A A'))

theorem mapOverEquivSection_apply [LocallyCompactSpace A]
    (φ : {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
      ∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z})
    (δ : FiberProd hX hY) :
    (mapOverEquivSection hX hY φ).1 (FiberProd.proj δ) =
      BalancedProduct.mk (S × T) ((mapOverEquivFamily hX hY φ).1 δ) δ :=
  (FiberProd.hasEquivariantCharts hX hY).equivariantMapEquivSection_apply _ _ δ

/-! ### Equivariant maps -/

section Equivariant

variable (G : Type*) [Group G] [MulAction G A] [MulAction G A'] [SMulCommClass G S A]
  [SMulCommClass G T A']

/-- The subspace `Map_G(A, A')` of `G`-equivariant maps; it is invariant under `S × T`. -/
def equivariantMaps : SubMulAction (S × T) (MapST S T A A') where
  carrier := {f | ∀ (g : G) (a : A), f.toMap (g • a) = g • f.toMap a}
  smul_mem' st f hf g a := by
    simp only [MapST.smul_toMap_apply]
    rw [← smul_comm g st.1⁻¹ a, hf, ← smul_comm g st.2]

omit [IsTopologicalGroup S] [IsTopologicalGroup T] in
theorem mem_equivariantMaps {f : MapST S T A A'} :
    f ∈ equivariantMaps (S := S) (T := T) G ↔ ∀ (g : G) (a : A), f.toMap (g • a) = g • f.toMap a :=
  Iff.rfl

attribute [local instance] balancedProductSMulLeft

omit [IsTopologicalGroup S] in
/-- A map over `B` is `G`-equivariant exactly when its family takes values in `Map_G(A, A')`. -/
theorem forall_smul_iff_familyOfMap_mem
    (φ : {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
      ∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z}) :
    (∀ (g : G) z, φ.1 (g • z) = g • φ.1 z) ↔
      ∀ δ, familyOfMap hX hY φ δ ∈ equivariantMaps (S := S) (T := T) G := by
  constructor
  · intro hφ δ
    refine (mem_equivariantMaps G).2 fun g a => hY.eq_of_mk_eq (x := δ.snd) ?_
    rw [mk_familyOfMap, ← smul_balancedProduct_mk, hφ, ← mk_familyOfMap hX hY φ δ a]
    exact smul_balancedProduct_mk g _ _
  · intro hΦ g z
    obtain ⟨⟨a, x⟩, rfl⟩ := Quotient.exists_rep z
    let δ := FiberProd.ofFst hX hY x
    have h1 := mk_familyOfMap hX hY φ δ (g • a)
    have h2 := mk_familyOfMap hX hY φ δ a
    rw [(mem_equivariantMaps (f := familyOfMap hX hY φ δ) G).1 (hΦ δ) g a] at h1
    exact h1.symm.trans (congrArg (g • ·) h2)

/-- The `G`-equivariant maps over `B` correspond to the `S × T`-equivariant maps
`Δ → Map_G(A, A')`. -/
def equivariantMapOverEquivFamily [LocallyCompactSpace A] :
    {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
      (∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z) ∧
        ∀ (g : G) z, φ (g • z) = g • φ z} ≃
      {Ψ : C(FiberProd hX hY, equivariantMaps (S := S) (T := T) (A := A) (A' := A') G) //
        ∀ (st : S × T) δ, Ψ (st • δ) = st • Ψ δ} where
  toFun φ := ⟨⟨fun δ => ⟨familyOfMap hX hY ⟨φ.1, φ.2.1⟩ δ,
      (forall_smul_iff_familyOfMap_mem hX hY G ⟨φ.1, φ.2.1⟩).1 φ.2.2 δ⟩,
    (familyOfMap hX hY ⟨φ.1, φ.2.1⟩).continuous.subtype_mk _⟩,
    fun st δ => Subtype.ext (familyOfMap_smul hX hY _ st δ)⟩
  invFun Ψ :=
    let Φ : {Φ : C(FiberProd hX hY, MapST S T A A') // ∀ (st : S × T) δ, Φ (st • δ) = st • Φ δ} :=
      ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(_, MapST S T A A')).comp Ψ.1,
        fun st δ => congrArg Subtype.val (Ψ.2 st δ)⟩
    ⟨(mapOfFamily hX hY Φ).1, (mapOfFamily hX hY Φ).2,
      (forall_smul_iff_familyOfMap_mem hX hY G (mapOfFamily hX hY Φ)).2 fun δ => by
        rw [familyOfMap_mapOfFamily]
        exact (Ψ.1 δ).2⟩
  left_inv φ := Subtype.ext <| by
    have := congrArg Subtype.val (mapOfFamily_familyOfMap hX hY ⟨φ.1, φ.2.1⟩)
    exact this
  right_inv Ψ := Subtype.ext <| ContinuousMap.ext fun δ => Subtype.ext <|
    DFunLike.congr_fun (familyOfMap_mapOfFamily hX hY _) δ

/-- **Equivariant maps of associated bundles** (Bredon, *Introduction to Compact Transformation
Groups*, Corollary II.2.8 (p. 79)). If `A` and `A'` are `G`-spaces with the actions of `G`
commuting with those of `S` and `T`, the correspondence of Theorem II.2.7 restricts to a
correspondence between the `G`-equivariant maps `φ : A ×_S X → A' ×_T Y` over `B` and the cross
sections of the associated bundle `Map_G(A, A') ×_{S × T} Δ → B`. -/
def equivariantMapOverEquivSection [LocallyCompactSpace A] :
    {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
      (∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z) ∧
        ∀ (g : G) z, φ (g • z) = g • φ z} ≃
      {s : C(B, BalancedProduct (S × T) (equivariantMaps (S := S) (T := T) (A := A) (A' := A') G)
          (FiberProd hX hY)) //
        ∀ b, balancedProj (S × T) _ FiberProd.proj (s b) = b} :=
  (equivariantMapOverEquivFamily hX hY G).trans
    ((FiberProd.hasEquivariantCharts hX hY).equivariantMapEquivSection _)

theorem equivariantMapOverEquivSection_apply [LocallyCompactSpace A]
    (φ : {φ : C(BalancedProduct S A X, BalancedProduct T A' Y) //
      (∀ z, balancedProj T A' pY (φ z) = balancedProj S A pX z) ∧
        ∀ (g : G) z, φ (g • z) = g • φ z})
    (δ : FiberProd hX hY) :
    (equivariantMapOverEquivSection hX hY G φ).1 (FiberProd.proj δ) =
      BalancedProduct.mk (S × T) ((equivariantMapOverEquivFamily hX hY G φ).1 δ) δ :=
  (FiberProd.hasEquivariantCharts hX hY).equivariantMapEquivSection_apply _ _ δ

end Equivariant

end Maps

end TopComb
