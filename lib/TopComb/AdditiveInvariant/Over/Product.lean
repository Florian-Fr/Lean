module

public import TopComb.AdditiveInvariant.Over.Operations

/-!
# The product `U(G₁; X) × U(G₂; Y) → U(G₁ × G₂; X × Y)`

Let `G₁`, `G₂` be compact groups, `X` a `G₁`-space and `Y` a `G₂`-space.

* `TopComb.GSpaceCat.extProd X Y`: the `G₁ × G₂`-space `X × Y`; `GSpaceCat.extProdHom f g = f × g`.
* `TopComb.FiniteGComplex.extProd Z W`: the product of finite complexes, with a cell
  `(G₁ × G₂)/(K × L) × D^{m+n}` for each pair of cells `G₁/K × Dᵐ`, `G₂/L × Dⁿ`.
* `UniversalAdditiveGroupOver.extMul`: the bilinear map
  `U(G₁; X) × U(G₂; Y) → U(G₁ × G₂; X × Y)`, `([f], [g]) ↦ [f × g]`
  (T. tom Dieck, *Transformation Groups*, IV(1.23)).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Metric MulAction

namespace TopComb

universe u v

variable {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [Group G₂]
  [TopologicalSpace G₂] [IsTopologicalGroup G₂]

namespace GSpaceCat

/-- The `G₁ × G₂`-space `X × Y`. -/
def extProd (X : GSpaceCat.{u} G₁) (Y : GSpaceCat.{u} G₂) : GSpaceCat.{u} (G₁ × G₂) :=
  prodAlong (ContinuousMonoidHom.fst G₁ G₂) (ContinuousMonoidHom.snd G₁ G₂) X Y

/-- The point `(x, y)` of `X × Y`. -/
def extPt {X : GSpaceCat.{u} G₁} {Y : GSpaceCat.{u} G₂} (x : X) (y : Y) : extProd X Y := (x, y)

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] in
theorem smul_extPt {X : GSpaceCat.{u} G₁} {Y : GSpaceCat.{u} G₂} (g : G₁ × G₂) (x : X) (y : Y) :
    g • extPt x y = extPt (g.1 • x) (g.2 • y) := rfl

/-- The map `f × g`. -/
def extProdHom {Z X : GSpaceCat.{u} G₁} {W Y : GSpaceCat.{u} G₂} (f : Z ⟶ X) (g : W ⟶ Y) :
    extProd Z W ⟶ extProd X Y where
  toFun := ⟨fun p : Z × W ↦ extPt (f.toFun p.1) (g.toFun p.2),
    (f.toFun.continuous.comp continuous_fst).prodMk (g.toFun.continuous.comp continuous_snd)⟩
  map_smul a _ := Prod.ext (f.map_smul a.1 _) (g.map_smul a.2 _)

end GSpaceCat

open GSpaceCat

/-- The product of a finite `G₁`-complex and a finite `G₂`-complex as a `G₁ × G₂`-complex. -/
def FiniteGComplex.extProd [CompactSpace G₁] [CompactSpace G₂] (Z : FiniteGComplex G₁)
    (W : FiniteGComplex G₂) : FiniteGComplex (G₁ × G₂) :=
  Z.prodAlong (π₁ := ContinuousMonoidHom.fst G₁ G₂) (π₂ := ContinuousMonoidHom.snd G₁ G₂)
    (fun p ↦ ⟨p, rfl⟩) W

namespace ComponentClass

variable {X : GSpaceCat.{u} G₁} {Y : GSpaceCat.{u} G₂}

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] in
theorem isClosed_subgroupProd {K : Subgroup G₁} {L : Subgroup G₂} (hK : IsClosed (K : Set G₁))
    (hL : IsClosed (L : Set G₂)) : IsClosed (K.prod L : Set (G₁ × G₂)) := hK.prod hL

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] in
theorem extPt_mem_fixedSet {K : Subgroup G₁} {L : Subgroup G₂} {x : X} {y : Y}
    (hx : x ∈ fixedSet K X) (hy : y ∈ fixedSet L Y) :
    extPt x y ∈ fixedSet (K.prod L) (extProd X Y) := fun _ hk ↦
  Prod.ext (hx _ hk.1) (hy _ hk.2)

/-- The class of `(G₁ × G₂)/(K × L) → X × Y` for classes `G₁/K → X` and `G₂/L → Y`. -/
def extProd (c : ComponentClass G₁ X) (d : ComponentClass G₂ Y) :
    ComponentClass (G₁ × G₂) (GSpaceCat.extProd X Y) :=
  .ofPoint _ (isClosed_subgroupProd c.exists_eq_ofPoint.choose_spec.choose
      d.exists_eq_ofPoint.choose_spec.choose)
    (extPt_mem_fixedSet c.exists_eq_ofPoint.choose_spec.choose_spec.choose_spec.choose
      d.exists_eq_ofPoint.choose_spec.choose_spec.choose_spec.choose)

theorem extProd_ofPoint {K : Subgroup G₁} (hK : IsClosed (K : Set G₁)) {x : X}
    (hx : x ∈ fixedSet K X) {L : Subgroup G₂} (hL : IsClosed (L : Set G₂)) {y : Y}
    (hy : y ∈ fixedSet L Y) : extProd (.ofPoint K hK hx) (.ofPoint L hL hy) =
      .ofPoint _ (isClosed_subgroupProd hK hL) (extPt_mem_fixedSet hx hy) := by
  obtain ⟨g, hg, hj⟩ := ofPoint_eq_ofPoint_iff.1
    (ofPoint K hK hx).exists_eq_ofPoint.choose_spec.choose_spec.choose_spec.choose_spec.symm
  obtain ⟨g', hg', hj'⟩ := ofPoint_eq_ofPoint_iff.1
    (ofPoint L hL hy).exists_eq_ofPoint.choose_spec.choose_spec.choose_spec.choose_spec.symm
  refine ofPoint_eq_ofPoint_iff.2 ⟨(g, g'), fun h ↦ and_congr (hg h.1) (hg' h.2), ?_⟩
  exact ⟨⟨⟨fun t ↦ extPt (hj.somePath t) (hj'.somePath t),
      hj.somePath.continuous.prodMk hj'.somePath.continuous⟩,
    Prod.ext hj.somePath.source hj'.somePath.source,
    Prod.ext hj.somePath.target hj'.somePath.target⟩,
    fun t ↦ extPt_mem_fixedSet (hj.somePath_mem t) (hj'.somePath_mem t)⟩

end ComponentClass

namespace UniversalAdditiveGroupOver

variable [CompactSpace G₁] [T2Space G₁] [FiniteFixedOrbits G₁] [CompactSpace G₂] [T2Space G₂]
  [FiniteFixedOrbits G₂] [FiniteFixedOrbits (G₁ × G₂)] {X : GSpaceCat.{u} G₁}
  {Y : GSpaceCat.{u} G₂}

/-- **The bilinear map `U(G₁; X) × U(G₂; Y) → U(G₁ × G₂; X × Y)`** with `([f], [g]) ↦ [f × g]`
(tom Dieck IV(1.23)). -/
def extMul : UniversalAdditiveGroupOver X →+ UniversalAdditiveGroupOver Y →+
    UniversalAdditiveGroupOver (GSpaceCat.extProd X Y) :=
  ofClasses fun c ↦ ofClasses fun d ↦ orbitClass (c.extProd d)

theorem extMul_orbitClass (c : ComponentClass G₁ X) (d : ComponentClass G₂ Y) :
    extMul (orbitClass c) (orbitClass d) = orbitClass (c.extProd d) := by
  rw [extMul, ofClasses_orbitClass, ofClasses_orbitClass]

theorem extMul_mk {Z : FiniteGComplex G₁} {W : FiniteGComplex G₂} (f : Z.space ⟶ X)
    (g : W.space ⟶ Y) : extMul (mk f) (mk g) = mk (Z := Z.extProd W) (extProdHom f g) := by
  classical
  have := Z.t2Space
  have := W.t2Space
  have : T2Space (GSpaceCat.extProd Z.space W.space) :=
    inferInstanceAs (T2Space (Z.space × W.space))
  have : Fintype Z.complex.Cells := Fintype.ofFinite _
  have : Fintype W.complex.Cells := Fintype.ofFinite _
  let D : FiniteCellData (GSpaceCat.extProd Z.space W.space) := Z.cellData.prodAlong
    (π₁ := ContinuousMonoidHom.fst G₁ G₂) (π₂ := ContinuousMonoidHom.snd G₁ G₂)
      (fun p ↦ ⟨p, rfl⟩) W.cellData
  have h1 := D.apply_toComplex (of (GSpaceCat.extProd X Y)) (extProdHom f g)
  refine Eq.trans ?_ (h1.trans (finsum_eq_of_bijective (Equiv.sigmaFiberEquiv
    fun p : Z.complex.Cells × W.complex.Cells ↦ p.1.1 + p.2.1) (Equiv.bijective _)
      (g := fun p ↦ (-1 : ℤ) ^ (p.1.1 + p.2.1) •
        (orbitClass ((FiniteGComplex.cellClass f p.1).extProd (FiniteGComplex.cellClass g p.2)) :
          UniversalAdditiveGroupOver (GSpaceCat.extProd X Y))) ?_)).symm
  · rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, extMul, ofClasses_mk,
      FiniteGComplex.cellSumOver_eq_sum, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [AddMonoidHom.smul_apply, ofClasses_mk, FiniteGComplex.cellSumOver_eq_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_smul, pow_add]
  · rintro ⟨n, ⟨⟨a, i⟩, ⟨b, j⟩⟩, h⟩
    obtain rfl : a + b = n := h
    refine congrArg _ (congrArg orbitClass (Eq.symm ?_))
    refine (ComponentClass.extProd_ofPoint _ _ _ _).trans
      (ComponentClass.ofPoint_eq_of_smul 1 (fun h ↦ ?_) (one_smul _ _).symm)
    rw [inv_one, one_mul, mul_one]
    rfl

/-- The bilinear map is determined by its values on the classes `[f]`, `[g]`. -/
theorem eq_extMul (μ : UniversalAdditiveGroupOver X →+ UniversalAdditiveGroupOver Y →+
      UniversalAdditiveGroupOver (GSpaceCat.extProd X Y))
    (h : ∀ (Z : FiniteGComplex G₁) (W : FiniteGComplex G₂) (f : Z.space ⟶ X) (g : W.space ⟶ Y),
      μ (mk f) (mk g) = mk (Z := Z.extProd W) (extProdHom f g)) : μ = extMul :=
  hom_ext fun Z f ↦ hom_ext fun W g ↦ (h Z W f g).trans (extMul_mk f g).symm

end UniversalAdditiveGroupOver

end TopComb
