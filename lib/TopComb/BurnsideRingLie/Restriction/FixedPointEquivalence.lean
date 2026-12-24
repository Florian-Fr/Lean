module

public import TopComb.BurnsideRingLie.Restriction.OrbitTypeDecomposition
public import TopComb.GCW.Weyl
public import TopComb.GCW.Induced

/-!
# Pointed `G`-spaces with one orbit type and free pointed `WH`-spaces

T. tom Dieck, *Transformation Groups*, IV(1.34), Exercise 8. Let `H` be a closed subgroup of the
compact group `G`, and `WH = NH/H`. The fixed point functor `X ↦ X^H`
(`PointedGSpace.fixedFunctor H`) from pointed `G`-spaces to pointed `WH`-spaces and the functor
`Y ↦ G⁺ ∧_{NH} Y` (`PointedGSpace.inducedFunctor H`) are inverse to each other on the pointed
`G`-spaces whose orbits apart from the base point have type `G/H`, and the pointed `WH`-spaces which
are free apart from the base point (`PointedGSpace.inducedFixedIso`,
`PointedGSpace.fixedInducedIso`). Both functors preserve homotopies and mapping cones. If they
exchange the classes `C` and `D` of such spaces, then `X ↦ X^H` induces an isomorphism
`K(C) ≅ K(D)` (`ConeGroup.fixedPointsEquiv`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval

universe u w

namespace TopComb

namespace PointedGSpace

variable {G : Type u} [Group G] {H : Subgroup G}

/-! ### Fixed points -/

variable (H) in
/-- **The functor `X ↦ X^H`** from pointed `G`-spaces to pointed `WH`-spaces. -/
def fixedFunctor : PointedGSpace.{u} G ⥤ PointedGSpace.{u} (NormalizerQuotient H) where
  obj X := ⟨MulAction.fixedPoints H X, ⟨X.pt, fun h => X.smul_pt h⟩, fun g => by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective g
    exact Subtype.ext (X.smul_pt n)⟩
  map f := ⟨⟨⟨fun x => ⟨(map f).1 x.1, fun h => ((map f).1.map_smul (h : G) x.1).symm.trans
      (congrArg (map f).1 (x.2 h))⟩,
      ((map f).1.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun g x => by
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective g
      exact Subtype.ext ((map f).1.map_smul (n : G) x.1)⟩, Subtype.ext (map f).2⟩

theorem Homotopic.fixed {X Y : PointedGSpace.{u} G} {f f' : X ⟶ Y} (h : Homotopic f f') :
    Homotopic ((fixedFunctor H).map f) ((fixedFunctor H).map f') := by
  obtain ⟨K, hK⟩ := h
  refine homotopic_mk (X := (fixedFunctor H).obj X) (Y := (fixedFunctor H).obj Y)
    (fun p => ⟨K (p.1, p.2.1), fun h => (K.map_smul p.1 (h : G) p.2.1).symm.trans
      (congrArg (fun x => K (p.1, x)) (p.2.2 h))⟩) ?_ (fun x => Subtype.ext (K.apply_zero x.1))
    (fun x => Subtype.ext (K.apply_one x.1)) (fun t g x => ?_) fun t => Subtype.ext (hK t)
  · exact (K.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective g
    exact Subtype.ext (K.map_smul t (n : G) x.1)

/-- The functor `X ↦ X^H` preserves the sequences `X → Y → C(f)` if `X^H` and `Y^H` are closed. -/
theorem isCofibrationSequence_fixedFunctor {X Y : PointedGSpace.{u} G} (f : X ⟶ Y)
    (hX : IsClosed (MulAction.fixedPoints H X)) (hY : IsClosed (MulAction.fixedPoints H Y)) :
    IsCofibrationSequence ((fixedFunctor H).map f) ((fixedFunctor H).map (coneIncl f)) := by
  let k : cone ((fixedFunctor H).map f) ⟶ (fixedFunctor H).obj (cone f) :=
    MappingCone.desc ((fixedFunctor H).obj X).smul_pt (map ((fixedFunctor H).map f))
      (fun x t => (map ((fixedFunctor H).map (conePointHom f t))).1 x)
      (map ((fixedFunctor H).map (coneIncl f))).1
      (fun x => Subtype.ext ((conePoint_zero f x.1).trans (map (coneIncl f)).2.symm))
      (fun t => Subtype.ext ((conePoint_pt f t).trans (map (coneIncl f)).2.symm))
      (fun x => Subtype.ext (conePoint_one f x.1))
      (((continuous_conePoint f).comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)).subtype_mk _)
      (map ((fixedFunctor H).map (coneIncl f))).1.continuous
      (fun g x t => (map ((fixedFunctor H).map (conePointHom f t))).1.map_smul g x)
      (map ((fixedFunctor H).map (coneIncl f))).1.map_smul
      (map ((fixedFunctor H).map (coneIncl f))).2
  obtain ⟨h₁, h₂⟩ := cone_isClosedEmbedding ((fixedFunctor H).map f) f
    hX.isClosedEmbedding_subtypeVal hY.isClosedEmbedding_subtypeVal rfl
    (φ := fun z => ((map k).1 z).1) (fun _ _ => rfl) fun _ => rfl
  refine ⟨k, isHomotopyEquivalence_of_iso (isoOfIsClosedMap k ⟨fun _ _ h =>
    h₁ (congrArg Subtype.val h), ?_⟩ (isClosedMap_of_val h₂)), .of_eq (hom_ext_apply fun _ => rfl)⟩
  rintro ⟨z, hz⟩
  obtain ⟨y, rfl⟩ | ⟨x, t, h, rfl⟩ := cone_cases z
  · exact ⟨(map (coneIncl ((fixedFunctor H).map f))).1 ⟨y, fun h => coneIncl_injective f
      (((map (coneIncl f)).1.map_smul (h : G) y).trans (hz h))⟩, rfl⟩
  · exact ⟨conePoint ((fixedFunctor H).map f) ⟨x, fun g =>
      (conePoint_inj f h (hz g).symm).1.symm⟩ t, rfl⟩

/-! ### Induced spaces -/

/-- A pointed `WH`-space, considered as a space with an action of `NH`. -/
def NormalizerSpace (Y : PointedGSpace.{u} (NormalizerQuotient H)) : Type u := Y

variable {X Y Z : PointedGSpace.{u} (NormalizerQuotient H)}

instance : TopologicalSpace (NormalizerSpace Y) := inferInstanceAs (TopologicalSpace Y)

instance : MulAction (Subgroup.normalizer (H : Set G)) (NormalizerSpace Y) :=
  MulAction.compHom Y (QuotientGroup.mk' (H.subgroupOf (Subgroup.normalizer (H : Set G))))

/-- A point of `Y`, considered as a point of `NormalizerSpace Y`. -/
def toNormalizerSpace (y : Y) : NormalizerSpace Y := y

theorem normalizer_smul (n : Subgroup.normalizer (H : Set G)) (y : Y) :
    n • toNormalizerSpace y = toNormalizerSpace ((n : NormalizerQuotient H) • y) := rfl

/-- The points `[g, *]` of `G ×_{NH} Y`. -/
def inducedBase (Y : PointedGSpace.{u} (NormalizerQuotient H)) :
    SubMulAction G (TwistedProduct (Subgroup.normalizer (H : Set G)) (NormalizerSpace Y)) :=
  ⟨TwistedProduct.induced _ {toNormalizerSpace Y.pt},
    fun g _ hz => TwistedProduct.smul_mem_induced g hz⟩

theorem smul_mem_singleton_pt (n : Subgroup.normalizer (H : Set G)) :
    ∀ y ∈ ({toNormalizerSpace Y.pt} : Set (NormalizerSpace Y)),
      n • y ∈ ({toNormalizerSpace Y.pt} : Set (NormalizerSpace Y)) := by
  rintro _ rfl
  exact congrArg toNormalizerSpace (Y.smul_pt _)

theorem mk_mem_inducedBase {g : G} {y : Y} :
    TwistedProduct.mk g (toNormalizerSpace y) ∈ inducedBase Y ↔ y = Y.pt :=
  TwistedProduct.mk_mem_induced_iff smul_mem_singleton_pt

variable [TopologicalSpace G]

/-- **The induced pointed `G`-space `G⁺ ∧_{NH} Y`** of a pointed `WH`-space `Y`. -/
def induced (Y : PointedGSpace.{u} (NormalizerQuotient H)) : PointedGSpace.{u} G :=
  ⟨Collapse (inducedBase Y), Collapse.pt _, fun _ => rfl⟩

/-- The point `[g, y]` of `G⁺ ∧_{NH} Y`. -/
def indPt (g : G) (y : Y) : induced Y := Collapse.mk _ (TwistedProduct.mk g (toNormalizerSpace y))

theorem indPt_pt (g : G) : indPt g Y.pt = (induced Y).pt :=
  Collapse.mk_of_mem (mk_mem_inducedBase.2 rfl)

theorem indPt_mul (g : G) (n : Subgroup.normalizer (H : Set G)) (y : Y) :
    indPt (g * n) y = indPt g ((n : NormalizerQuotient H) • y) :=
  congrArg (Collapse.mk _) (TwistedProduct.mk_mul_smul g n (toNormalizerSpace y))

theorem smul_indPt (a g : G) (y : Y) : a • indPt g y = indPt (a * g) y :=
  congrArg (Collapse.mk (inducedBase Y)) (TwistedProduct.smul_mk a g (toNormalizerSpace y))

theorem indPt_surjective (z : induced Y) : ∃ g y, indPt g y = z := by
  rcases Collapse.mk_or_pt z with ⟨p, h⟩ | h
  · obtain ⟨g, y, rfl⟩ := TwistedProduct.mk_surjective p
    exact ⟨g, y, h⟩
  · exact ⟨1, Y.pt, (indPt_pt 1).trans h.symm⟩

theorem indPt_eq_iff {g g' : G} {y y' : Y} (hy : y ≠ Y.pt) : indPt g y = indPt g' y' ↔
    ∃ n : Subgroup.normalizer (H : Set G), g' = g * n ∧ y = (n : NormalizerQuotient H) • y' :=
  (Collapse.mk_eq_mk_iff fun h => hy (mk_mem_inducedBase.1 h)).trans TwistedProduct.mk_eq_mk_iff

theorem indPt_eq_pt_iff {g : G} {y : Y} : indPt g y = (induced Y).pt ↔ y = Y.pt :=
  Collapse.mk_eq_pt_iff.trans mk_mem_inducedBase

theorem induced_hom_ext {A : PointedGSpace.{u} G} {f f' : induced Y ⟶ A}
    (h : ∀ g y, (map f).1 (indPt g y) = (map f').1 (indPt g y)) : f = f' :=
  hom_ext_apply fun z => by
    obtain ⟨g, y, rfl⟩ := indPt_surjective z
    exact h g y

variable [IsTopologicalGroup G]

theorem continuous_indPt : Continuous fun p : G × Y => indPt p.1 p.2 :=
  Collapse.continuous_mk.comp (TwistedProduct.continuous_mk'
    (H := Subgroup.normalizer (H : Set G)) (A := NormalizerSpace Y))

instance [ContinuousSMul (NormalizerQuotient H) Y] :
    ContinuousSMul (Subgroup.normalizer (H : Set G)) (NormalizerSpace Y) :=
  ⟨(continuous_smul (M := NormalizerQuotient H) (X := Y)).comp
    ((QuotientGroup.continuous_mk.comp continuous_fst).prodMk continuous_snd)⟩

/-- Continuity of functions on `T × (G⁺ ∧_{NH} Y)` for a locally compact space `T`. -/
theorem continuous_prod_induced {T B : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace B] {F : T × induced Y → B}
    (h : Continuous fun p : T × (G × Y) => F (p.1, indPt p.2.1 p.2.2)) : Continuous F := by
  have hq : IsQuotientMap (TwistedProduct.mk' :
      G × NormalizerSpace Y → TwistedProduct (Subgroup.normalizer (H : Set G)) _) :=
    (isQuotientMap_quotient_mk').comp
      ((Homeomorph.inv G).prodCongr (Homeomorph.refl (NormalizerSpace Y))).isQuotientMap
  refine AdjunctionSpace.continuous_prod_iff.2 ⟨hq.continuous_lift_prod_right h, ?_⟩
  have h' : Continuous fun p : T × PUnit.{u + 1} => F (p.1, indPt 1 Y.pt) :=
    h.comp (continuous_fst.prodMk (continuous_const (y := ((1 : G), Y.pt))))
  rw [indPt_pt] at h'
  exact h'

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem normalizer_lift_mk {A : Type*} (F : G → Y → A)
    (hn : ∀ g (n : Subgroup.normalizer (H : Set G)) y,
      F (g * n) y = F g ((n : NormalizerQuotient H) • y)) (g : G) (y : Y) :
    (TwistedProduct.lift (A := NormalizerSpace Y) F hn) (TwistedProduct.mk g y) = F g y :=
  TwistedProduct.lift_mk (A := NormalizerSpace Y) F hn g y

/-- Pointed `G`-maps out of `G⁺ ∧_{NH} Y`. -/
def indDesc {A : PointedGSpace.{u} G} (F : G → Y → A) (hF : Continuous fun p : G × Y => F p.1 p.2)
    (hn : ∀ g (n : Subgroup.normalizer (H : Set G)) y,
      F (g * n) y = F g ((n : NormalizerQuotient H) • y))
    (hG : ∀ a g y, F (a * g) y = a • F g y) (hp : ∀ g, F g Y.pt = A.pt) : induced Y ⟶ A :=
  let L : EquivariantMap G (TwistedProduct (Subgroup.normalizer (H : Set G)) (NormalizerSpace Y))
      A := ⟨⟨TwistedProduct.lift (A := NormalizerSpace Y) F hn, TwistedProduct.continuous_lift hF⟩,
    fun a z => by
      obtain ⟨g, y, rfl⟩ := TwistedProduct.mk_surjective z
      exact ((congrArg (TwistedProduct.lift (A := NormalizerSpace Y) F hn)
        (TwistedProduct.smul_mk a g y)).trans (normalizer_lift_mk F hn (a * g) y)).trans
          ((hG a g y).trans (congrArg (a • ·) (normalizer_lift_mk F hn g y).symm))⟩
  ⟨Collapse.descendEquivariant L A.smul_pt (by
    rintro _ ⟨g, y, rfl, rfl⟩
    exact (normalizer_lift_mk F hn g Y.pt).trans (hp g)), rfl⟩

theorem indDesc_indPt {A : PointedGSpace.{u} G} (F : G → Y → A)
    (hF : Continuous fun p : G × Y => F p.1 p.2)
    (hn : ∀ g (n : Subgroup.normalizer (H : Set G)) y,
      F (g * n) y = F g ((n : NormalizerQuotient H) • y))
    (hG : ∀ a g y, F (a * g) y = a • F g y) (hp : ∀ g, F g Y.pt = A.pt) (g : G) (y : Y) :
    (map (indDesc F hF hn hG hp)).1 (indPt g y) = F g y :=
  normalizer_lift_mk F hn g y

/-- The map `G⁺ ∧_{NH} f`, `[g, x] ↦ [g, f(x)]`. -/
def inducedMap (f : X ⟶ Y) : induced X ⟶ induced Y :=
  indDesc (fun g y => indPt g ((map f).1 y))
    (continuous_indPt.comp (continuous_fst.prodMk ((map f).1.continuous.comp continuous_snd)))
    (fun g n y => (indPt_mul g n _).trans (congrArg (indPt g) ((map f).1.map_smul _ y).symm))
    (fun a g _ => (smul_indPt a g _).symm)
    fun g => (congrArg (indPt g) (map f).2).trans (indPt_pt g)

theorem inducedMap_indPt (f : X ⟶ Y) (g : G) (x : X) :
    (map (inducedMap f)).1 (indPt g x) = indPt g ((map f).1 x) :=
  indDesc_indPt _ _ _ _ _ _ _

variable (H) in
/-- **The functor `Y ↦ G⁺ ∧_{NH} Y`** from pointed `WH`-spaces to pointed `G`-spaces. -/
def inducedFunctor : PointedGSpace.{u} (NormalizerQuotient H) ⥤ PointedGSpace.{u} G where
  obj := induced
  map := inducedMap
  map_id _ := induced_hom_ext fun _ _ => inducedMap_indPt _ _ _
  map_comp f f' := induced_hom_ext fun g _ => (inducedMap_indPt _ _ _).trans
    (Eq.symm ((congrArg (map (inducedMap f')).1 (inducedMap_indPt f g _)).trans
      (inducedMap_indPt f' g _)))

theorem inducedFunctor_map_indPt (f : X ⟶ Y) (g : G) (x : X) :
    (map ((inducedFunctor H).map f)).1 (indPt g x) = indPt g ((map f).1 x) :=
  inducedMap_indPt f g x

theorem Homotopic.induced {f f' : X ⟶ Y}
    (h : Homotopic f f') :
    Homotopic ((inducedFunctor H).map f) ((inducedFunctor H).map f') := by
  obtain ⟨K, hK⟩ := h
  let k : I → (X ⟶ Y) := fun t => ⟨⟨⟨fun x => K (t, x), K.continuous.comp
    (continuous_const.prodMk continuous_id)⟩, fun g x => K.map_smul t g x⟩, hK t⟩
  refine homotopic_mk (X := (inducedFunctor H).obj X) (Y := (inducedFunctor H).obj Y)
    (fun p => (map ((inducedFunctor H).map (k p.1))).1 p.2) ?_ (fun z => ?_) (fun z => ?_)
    (fun t g z => (map ((inducedFunctor H).map (k t))).1.map_smul g z)
    fun t => (map ((inducedFunctor H).map (k t))).2
  · refine continuous_prod_induced ?_
    simp only [inducedFunctor_map_indPt]
    exact continuous_indPt.comp ((continuous_fst.comp continuous_snd).prodMk (K.continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  · obtain ⟨g, x, rfl⟩ := indPt_surjective z
    exact (inducedFunctor_map_indPt (k 0) g x).trans ((congrArg (indPt g) (K.apply_zero x)).trans
      (inducedFunctor_map_indPt f g x).symm)
  · obtain ⟨g, x, rfl⟩ := indPt_surjective z
    exact (inducedFunctor_map_indPt (k 1) g x).trans ((congrArg (indPt g) (K.apply_one x)).trans
      (inducedFunctor_map_indPt f' g x).symm)

/-- The function `C(f) → C(G⁺ ∧_{NH} f)`, `[x, t] ↦ [[g, x], t]`, `y ↦ [g, y]`. -/
def inducedConeFun (f : X ⟶ Y) (g : G) : cone f → cone (inducedMap (G := G) f) :=
  MappingCone.lift X.smul_pt (map f)
    (fun x t => conePoint (inducedMap f) (indPt g x) t)
    (fun y => (map (coneIncl (inducedMap f))).1 (indPt g y))
    (fun _ => (conePoint_zero (inducedMap f) _).trans ((map (coneIncl (inducedMap f))).2.symm.trans
      (congrArg (map (coneIncl (inducedMap f))).1 (indPt_pt g).symm)))
    (fun t => (congrArg (conePoint (inducedMap f) · t) (indPt_pt g)).trans
      ((conePoint_pt (inducedMap f) t).trans ((map (coneIncl (inducedMap f))).2.symm.trans
        (congrArg (map (coneIncl (inducedMap f))).1 (indPt_pt g).symm))))
    (fun x => (conePoint_one (inducedMap f) _).trans
      (congrArg (map (coneIncl (inducedMap f))).1 (inducedMap_indPt f g x)))

theorem continuous_inducedConeFun [LocallyCompactSpace G] (f : X ⟶ Y) :
    Continuous fun p : G × cone f => inducedConeFun f p.1 p.2 :=
  (MappingCone.continuous_prod_iff X.smul_pt (map f)).2 ⟨(continuous_conePoint (inducedMap f)).comp
    ((continuous_indPt.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)),
    (map (coneIncl (inducedMap f))).1.continuous.comp continuous_indPt⟩

theorem inducedConeFun_mul (f : X ⟶ Y) (g : G) (n : Subgroup.normalizer (H : Set G)) (z : cone f) :
    inducedConeFun f (g * n) z = inducedConeFun f g ((n : NormalizerQuotient H) • z) := by
  obtain ⟨y, rfl⟩ | ⟨x, t, -, rfl⟩ := cone_cases z
  · exact congrArg (map (coneIncl (inducedMap (G := G) f))).1 (indPt_mul g n y)
  · exact congrArg (fun u => conePoint (inducedMap (G := G) f) u t) (indPt_mul g n x)

theorem smul_inducedConeFun (f : X ⟶ Y) (a g : G) (z : cone f) :
    inducedConeFun f (a * g) z = a • inducedConeFun f g z := by
  obtain ⟨y, rfl⟩ | ⟨x, t, -, rfl⟩ := cone_cases z
  · exact congrArg (map (coneIncl (inducedMap (G := G) f))).1 (smul_indPt a g y).symm
  · exact congrArg (fun u => conePoint (inducedMap (G := G) f) u t) (smul_indPt a g x).symm

/-- The function `([g, x], t) ↦ [g, [x, t]]`. -/
def inducedPointFun (f : X ⟶ Y) (p : I × induced (G := G) X) : induced (G := G) (cone f) :=
  (map (inducedMap (G := G) (conePointHom f p.1))).1 p.2

theorem inducedPointFun_indPt (f : X ⟶ Y) (t : I) (g : G) (x : X) :
    inducedPointFun f (t, indPt g x) = indPt g (conePoint f x t) :=
  inducedMap_indPt (conePointHom f t) g x

theorem continuous_inducedPointFun (f : X ⟶ Y) :
    Continuous (inducedPointFun (G := G) f) := by
  refine continuous_prod_induced ?_
  simp only [inducedPointFun_indPt]
  exact continuous_indPt.comp ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_conePoint f).comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))

/-- The map `G⁺ ∧_{NH} C(f) → C(G⁺ ∧_{NH} f)`. -/
def inducedConeHom [LocallyCompactSpace G] (f : X ⟶ Y) :
    induced (cone f) ⟶ cone (inducedMap (G := G) f) :=
  indDesc (inducedConeFun f) (continuous_inducedConeFun f) (inducedConeFun_mul f)
    (smul_inducedConeFun f)
    (fun g => (congrArg (map (coneIncl (inducedMap f))).1 (indPt_pt g)).trans
      (map (coneIncl (inducedMap f))).2)

theorem inducedConeHom_indPt [LocallyCompactSpace G] (f : X ⟶ Y) (g : G) (z : cone f) :
    (map (inducedConeHom f)).1 (indPt g z) = inducedConeFun f g z := indDesc_indPt _ _ _ _ _ g z

/-- The map `C(G⁺ ∧_{NH} f) → G⁺ ∧_{NH} C(f)`, `[[g, x], t] ↦ [g, [x, t]]`, `[g, y] ↦ [g, y]`. -/
def coneInducedHom (f : X ⟶ Y) :
    cone (inducedMap (G := G) f) ⟶ induced (cone f) :=
  MappingCone.desc (induced X).smul_pt (map (inducedMap f))
    (fun u t => inducedPointFun f (t, u)) (map (inducedMap (coneIncl f))).1
    (fun u => by
      obtain ⟨g, x, rfl⟩ := indPt_surjective u
      exact ((inducedMap_indPt (conePointHom f 0) g x).trans
        ((congrArg (indPt g) (conePoint_zero f x)).trans (indPt_pt g))).trans
          (map (inducedMap (coneIncl f))).2.symm)
    (fun t => (map (inducedMap (conePointHom f t))).2.trans (map (inducedMap (coneIncl f))).2.symm)
    (fun u => by
      obtain ⟨g, x, rfl⟩ := indPt_surjective u
      exact (inducedMap_indPt (conePointHom f 1) g x).trans ((congrArg (indPt g)
        (conePoint_one f x)).trans ((inducedMap_indPt (coneIncl f) g _).symm.trans
          (congrArg (map (inducedMap (coneIncl f))).1 (inducedMap_indPt f g x).symm))))
    ((continuous_inducedPointFun f).comp continuous_swap)
    (map (inducedMap (coneIncl f))).1.continuous
    (fun g u t => (map (inducedMap (conePointHom f t))).1.map_smul g u)
    (map (inducedMap (coneIncl f))).1.map_smul (map (inducedMap (coneIncl f))).2

/-- **`G⁺ ∧_{NH} C(f) ≅ C(G⁺ ∧_{NH} f)`** for a locally compact group `G`. -/
def inducedConeIso [LocallyCompactSpace G] (f : X ⟶ Y) :
    induced (cone f) ≅ cone (inducedMap (G := G) f) where
  hom := inducedConeHom f
  inv := coneInducedHom f
  hom_inv_id := induced_hom_ext fun g z => by
    refine (congrArg (map (coneInducedHom f)).1 (inducedConeHom_indPt f g z)).trans ?_
    induction z using MappingCone.induction with
    | hcone x t => exact inducedMap_indPt (conePointHom f t) g x
    | hincl y => exact inducedMap_indPt (coneIncl f) g y
  inv_hom_id := cone_hom_ext _
    (fun u t => by
      obtain ⟨g, x, rfl⟩ := indPt_surjective u
      exact (congrArg (map (inducedConeHom f)).1 (inducedMap_indPt (conePointHom f t) g x)).trans
        (inducedConeHom_indPt f g _))
    fun u => by
      obtain ⟨g, y, rfl⟩ := indPt_surjective u
      exact (congrArg (map (inducedConeHom f)).1 (inducedMap_indPt (coneIncl f) g y)).trans
        (inducedConeHom_indPt f g _)

theorem isCofibrationSequence_inducedFunctor [LocallyCompactSpace G]
    (f : X ⟶ Y) :
    IsCofibrationSequence ((inducedFunctor H).map f) ((inducedFunctor H).map (coneIncl f)) :=
  ⟨coneInducedHom f, isHomotopyEquivalence_of_iso (inducedConeIso f).symm,
    .of_eq (hom_ext_apply (X := induced Y) fun _ => rfl)⟩

/-! ### The two functors are inverse to each other -/

variable [CompactSpace G]

/-- A point of `X^H` whose isotropy group is conjugate to `H` has the isotropy group `H`. -/
theorem stabilizer_eq_of_orbitTypeOf (hH : IsClosed (H : Set G)) {A : PointedGSpace.{u} G} {x : A}
    (hx : x ∈ MulAction.fixedPoints H A) (h : orbitTypeOf G x = OrbitType.mk H) :
    MulAction.stabilizer G x = H := by
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 h
  exact eq_of_le_of_map_conj_eq hH (fun g hg => hx ⟨g, hg⟩) ha

/-- The map `G⁺ ∧_{NH} X^H → X`, `[g, x] ↦ g x`. -/
def fixedEval (A : PointedGSpace.{u} G) [ContinuousSMul G A] :
    (inducedFunctor H).obj ((fixedFunctor H).obj A) ⟶ A :=
  indDesc (Y := (fixedFunctor H).obj A) (fun g x => g • x.1)
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
    (fun g n x => mul_smul g (n : G) x.1) (fun a g x => mul_smul a g x.1) A.smul_pt

omit [CompactSpace G] in
theorem fixedEval_indPt (A : PointedGSpace.{u} G) [ContinuousSMul G A] (g : G)
    (x : (fixedFunctor H).obj A) : (map (fixedEval A)).1 (indPt g x) = g • x.1 :=
  indDesc_indPt (Y := (fixedFunctor H).obj A) (fun g x => g • x.1) _ _ _ _ g x

/-- **`G⁺ ∧_{NH} X^H ≅ X`**, `[g, x] ↦ g x`, for a pointed `G`-space `X` whose orbits apart from the
base point have type `G/H`. -/
def inducedFixedIso (hH : IsClosed (H : Set G)) (A : PointedGSpace.{u} G) [ContinuousSMul G A]
    [T2Space A] (hA : ∀ x : A, x ≠ A.pt → orbitTypeOf G x = OrbitType.mk H) :
    (inducedFunctor H).obj ((fixedFunctor H).obj A) ≅ A :=
  isoOfIsClosedMap (fixedEval A) (by
      constructor
      · intro z z' h
        obtain ⟨g, x, rfl⟩ := indPt_surjective z
        obtain ⟨g', x', rfl⟩ := indPt_surjective z'
        have h : g • x.1 = g' • x'.1 :=
          (fixedEval_indPt A g x).symm.trans (h.trans (fixedEval_indPt A g' x'))
        have hx' : x'.1 = (g'⁻¹ * g) • x.1 := by rw [mul_smul, h, inv_smul_smul]
        by_cases hx : x = ((fixedFunctor H).obj A).pt
        · subst hx
          obtain rfl : x' = ((fixedFunctor H).obj A).pt :=
            Subtype.ext (hx'.trans (A.smul_pt _))
          exact (indPt_pt g).trans (indPt_pt g').symm
        · have hx₁ : x.1 ≠ A.pt := fun h => hx (Subtype.ext h)
          have hx₂ : x'.1 ≠ A.pt := fun h => hx₁ (by
            rw [← inv_smul_smul (g'⁻¹ * g) x.1, ← hx', h, A.smul_pt])
          have hs := stabilizer_eq_of_orbitTypeOf hH x.2 (hA _ hx₁)
          have hs' := stabilizer_eq_of_orbitTypeOf hH x'.2 (hA _ hx₂)
          rw [hx', MulAction.stabilizer_smul_eq_stabilizer_map_conj, hs] at hs'
          have hn : g'⁻¹ * g ∈ Subgroup.normalizer (H : Set G) :=
            (mem_normalizer_iff_forall_conj_mem hH).2 fun k hk =>
              hs'.le ⟨k, hk, rfl⟩
          refine (indPt_eq_iff hx).2 ⟨⟨_, inv_mem hn⟩, ?_, Subtype.ext ?_⟩
          · simp
          · change x.1 = (g'⁻¹ * g)⁻¹ • x'.1
            rw [hx', inv_smul_smul]
      · intro x
        by_cases hx : x = A.pt
        · exact ⟨_, (map (fixedEval A)).2.trans hx.symm⟩
        · obtain ⟨g, y, hy, rfl⟩ := mk_le_orbitTypeOf_iff.1 (hA x hx).ge
          exact ⟨indPt g ⟨y, fun h => hy h h.2⟩, fixedEval_indPt A g _⟩) (by
      intro S hS
      have hF : IsClosed (MulAction.fixedPoints H A) := isClosed_fixedPoints_of_subgroup H
      have h₁ : IsClosed {p : G × MulAction.fixedPoints H A |
          (indPt p.1 p.2 : (inducedFunctor H).obj ((fixedFunctor H).obj A)) ∈ S} :=
        hS.preimage continuous_indPt
      have h₂ := isClosedMap_smul_of_compactSpace (G := G) (X := A) _
        ((IsClosedEmbedding.id.prodMap hF.isClosedEmbedding_subtypeVal).isClosedMap _ h₁)
      refine (congrArg IsClosed ?_).mpr h₂
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨g, y, rfl⟩ := indPt_surjective z
        exact ⟨(g, y.1), ⟨(g, y), hz, rfl⟩, (fixedEval_indPt A g y).symm⟩
      · rintro ⟨_, ⟨⟨g, y⟩, hz, rfl⟩, rfl⟩
        exact ⟨indPt g y, hz, fixedEval_indPt A g y⟩)

/-- **`Y ≅ (G⁺ ∧_{NH} Y)^H`**, `y ↦ [1, y]`, for a pointed `WH`-space `Y` which is free apart from
the base point. -/
def fixedInducedIso (hH : IsClosed (H : Set G)) (Y : PointedGSpace.{u} (NormalizerQuotient H))
    [ContinuousSMul (NormalizerQuotient H) Y] [T1Space Y]
    (hY : ∀ y : Y, y ≠ Y.pt → orbitTypeOf (NormalizerQuotient H) y = OrbitType.mk ⊥) :
    Y ≅ (fixedFunctor H).obj ((inducedFunctor H).obj Y) :=
  have hfix : ∀ (n : Subgroup.normalizer (H : Set G)) (hn : (n : G) ∈ H) (y : Y),
      (n : NormalizerQuotient H) • y = y := fun n hn y => by
    rw [(QuotientGroup.eq_one_iff n).2 hn, one_smul]
  have hfree : ∀ (n : Subgroup.normalizer (H : Set G)) (y : Y), y ≠ Y.pt →
      (n : NormalizerQuotient H) • y = y → (n : G) ∈ H := fun n y hy h => by
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (hY y hy).symm
    rw [Subgroup.map_bot] at ha
    exact (QuotientGroup.eq_one_iff n).1 (Subgroup.mem_bot.1 (ha.ge h))
  isoOfIsClosedMap (Y := (fixedFunctor H).obj ((inducedFunctor H).obj Y))
    ⟨⟨⟨fun y => ⟨indPt (1 : G) y, fun h => by
      have h' := indPt_mul (H := H) (Y := Y) 1 ⟨h, Subgroup.le_normalizer h.2⟩ y
      rw [hfix _ h.2, one_mul] at h'
      exact (smul_indPt (h : G) 1 y).trans ((congrArg (indPt · y) (mul_one _)).trans h')⟩,
        (continuous_indPt.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
      fun w y => by
        obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
        exact Subtype.ext ((indPt_mul 1 n y).symm.trans ((congrArg (indPt · y)
          ((one_mul _).trans (mul_one _).symm)).trans (smul_indPt (n : G) 1 y).symm))⟩,
      Subtype.ext (indPt_pt 1)⟩ (by
    constructor
    · intro y y' h
      have h : indPt 1 y = indPt 1 y' := congrArg Subtype.val h
      by_cases hy : y = Y.pt
      · subst hy
        exact (indPt_eq_pt_iff.1 (h.symm.trans (indPt_pt 1))).symm
      · obtain ⟨n, hn, rfl⟩ := (indPt_eq_iff hy).1 h
        exact hfix n (by rw [← one_mul (n : G), ← hn]; exact H.one_mem) y'
    · rintro ⟨z, hz⟩
      obtain ⟨g, y, rfl⟩ := indPt_surjective z
      by_cases hy : y = Y.pt
      · exact ⟨y, Subtype.ext (by subst hy; exact (indPt_pt 1).trans (indPt_pt g).symm)⟩
      · have hg : g⁻¹ ∈ Subgroup.normalizer (H : Set G) :=
          (mem_normalizer_iff_forall_conj_mem hH).2 fun k hk => by
            have h := (smul_indPt k g y).symm.trans (hz ⟨k, hk⟩)
            obtain ⟨n, hn, hn'⟩ := (indPt_eq_iff hy).1 h
            have hnH := hfree n y hy hn'.symm
            have : g⁻¹ * k * g⁻¹⁻¹ = (n : G)⁻¹ := by
              rw [eq_inv_iff_mul_eq_one, inv_inv]
              calc g⁻¹ * k * g * n = g⁻¹ * (k * g * n) := by group
                _ = 1 := by rw [← hn, inv_mul_cancel]
            exact this ▸ H.inv_mem hnH
        have hg' : g ∈ Subgroup.normalizer (H : Set G) := inv_inv g ▸ inv_mem hg
        exact ⟨((⟨g, hg'⟩ : Subgroup.normalizer (H : Set G)) : NormalizerQuotient H) • y,
          Subtype.ext ((indPt_mul 1 ⟨g, hg'⟩ y).symm.trans
            (congrArg (indPt · y) (one_mul g)))⟩) (by
    refine isClosedMap_of_val fun S hS => ?_
    have hN := isClosed_normalizer hH
    have h₁ : IsClosed ((fun y : NormalizerSpace Y =>
        (TwistedProduct.mk 1 y : TwistedProduct (Subgroup.normalizer (H : Set G))
          (NormalizerSpace Y))) '' S) :=
      (TwistedProduct.isClosedEmbedding_mk_one (A := NormalizerSpace Y) hN).isClosedMap S hS
    have h₂ : IsClosed (inducedBase Y : Set (TwistedProduct (Subgroup.normalizer (H : Set G))
        (NormalizerSpace Y))) :=
      TwistedProduct.isClosed_induced smul_mem_singleton_pt (isClosed_singleton (X := Y))
    refine Collapse.isClosed_iff.2 ((congrArg IsClosed ?_).mpr
      (h₁.union (h₂.inter (isClosed_const (p := Y.pt ∈ S)))))
    ext z
    constructor
    · rintro ⟨y, hy, h⟩
      by_cases hz : z ∈ inducedBase Y
      · refine .inr ⟨hz, ?_⟩
        have := indPt_eq_pt_iff.1 (h.trans (Collapse.mk_of_mem hz))
        exact this ▸ hy
      · exact .inl ⟨y, hy, ((Collapse.mk_eq_mk_iff hz).1 h.symm).symm⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨hz, h⟩)
      · exact ⟨y, hy, rfl⟩
      · exact ⟨Y.pt, h, (indPt_pt 1).trans (Collapse.mk_of_mem hz).symm⟩)

end PointedGSpace

open PointedGSpace

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H : Subgroup G}

/-- **The additive invariant `X ↦ k(X^H)`** for a class `C` of pointed Hausdorff `G`-spaces, with
values in the group `K(D)` of a class `D` of pointed `WH`-spaces. -/
def MappingConeInvariant.fixed {C : ObjectProperty (PointedGSpace.{u} G)}
    {D : ObjectProperty (PointedGSpace.{u} (NormalizerQuotient H))}
    (hC : ∀ X, C X → ContinuousSMul G X ∧ T2Space X)
    (hCD : ∀ X, C X → D ((fixedFunctor H).obj X)) : MappingConeInvariant C (ConeGroup D) :=
  (ConeGroup.univ D).precomp (fixedFunctor H) hCD Homotopic.fixed fun {X Y} f hX hY =>
    have := (hC X hX).1
    have := (hC Y hY).1
    have := (hC X hX).2
    have := (hC Y hY).2
    isCofibrationSequence_fixedFunctor f (isClosed_fixedPoints_of_subgroup H)
      (isClosed_fixedPoints_of_subgroup H)

/-- **The isomorphism `K(C) ≅ K(D)`, `k(X) ↦ k(X^H)`** (tom Dieck IV(1.34), Exercise 8), for a class
`C` of pointed `G`-spaces which apart from the base point have only orbits of type `G/H`, and a
class `D` of pointed `WH`-spaces which are free apart from the base point, if the functors `X ↦ X^H`
and `Y ↦ G⁺ ∧_{NH} Y` map `C` to `D` and `D` to `C`. -/
def ConeGroup.fixedPointsEquiv (hH : IsClosed (H : Set G))
    {C : ObjectProperty (PointedGSpace.{u} G)}
    {D : ObjectProperty (PointedGSpace.{u} (NormalizerQuotient H))}
    (hC : ∀ X, C X → ContinuousSMul G X ∧ T2Space X ∧
      ∀ x : X, x ≠ X.pt → orbitTypeOf G x = OrbitType.mk H)
    (hD : ∀ Y, D Y → ContinuousSMul (NormalizerQuotient H) Y ∧ T1Space Y ∧
      ∀ y : Y, y ≠ Y.pt → orbitTypeOf (NormalizerQuotient H) y = OrbitType.mk ⊥)
    (hCD : ∀ X, C X → D ((fixedFunctor H).obj X))
    (hDC : ∀ Y, D Y → C ((inducedFunctor H).obj Y)) : ConeGroup C ≃+ ConeGroup D :=
  let Φ := MappingConeInvariant.fixed (fun X hX => ⟨(hC X hX).1, (hC X hX).2.1⟩) hCD
  let Ψ : MappingConeInvariant D (ConeGroup C) := (ConeGroup.univ C).precomp (inducedFunctor H) hDC
    Homotopic.induced
    fun f _ _ => isCofibrationSequence_inducedFunctor f
  AddMonoidHom.toAddEquiv (ConeGroup.lift Φ) (ConeGroup.lift Ψ)
    (ConeGroup.hom_ext fun X => by
      have := (hC _ X.property).1
      have := (hC _ X.property).2.1
      rw [AddMonoidHom.comp_apply, ConeGroup.lift_univ]
      refine (ConeGroup.lift_univ Ψ ⟨_, hCD _ X.property⟩).trans ?_
      exact (ConeGroup.univ C).k_congr
        (.of_iso (inducedFixedIso hH X.obj (hC _ X.property).2.2)))
    (ConeGroup.hom_ext fun Y => by
      have := (hD _ Y.property).1
      have := (hD _ Y.property).2.1
      rw [AddMonoidHom.comp_apply, ConeGroup.lift_univ]
      refine (ConeGroup.lift_univ Φ ⟨_, hDC _ Y.property⟩).trans ?_
      exact (ConeGroup.univ D).k_congr
        (HomotopyEquivalent.of_iso (fixedInducedIso hH Y.obj (hD _ Y.property).2.2)).symm)

theorem ConeGroup.fixedPointsEquiv_univ (hH : IsClosed (H : Set G))
    {C : ObjectProperty (PointedGSpace.{u} G)}
    {D : ObjectProperty (PointedGSpace.{u} (NormalizerQuotient H))}
    (hC : ∀ X, C X → ContinuousSMul G X ∧ T2Space X ∧
      ∀ x : X, x ≠ X.pt → orbitTypeOf G x = OrbitType.mk H)
    (hD : ∀ Y, D Y → ContinuousSMul (NormalizerQuotient H) Y ∧ T1Space Y ∧
      ∀ y : Y, y ≠ Y.pt → orbitTypeOf (NormalizerQuotient H) y = OrbitType.mk ⊥)
    (hCD : ∀ X, C X → D ((fixedFunctor H).obj X))
    (hDC : ∀ Y, D Y → C ((inducedFunctor H).obj Y)) (X : C.FullSubcategory) :
    fixedPointsEquiv hH hC hD hCD hDC ((univ C).k X) = (univ D).k ⟨_, hCD _ X.property⟩ :=
  ConeGroup.lift_univ (.fixed (fun X hX => ⟨(hC X hX).1, (hC X hX).2.1⟩) hCD) X

end TopComb
