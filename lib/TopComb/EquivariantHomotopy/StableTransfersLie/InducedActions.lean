module

public import TopComb.EquivariantHomotopy.RationalFamiliesLie.OrbitElements
public import TopComb.EquivariantHomotopy.StableTransfersLie.InducedAlong
public import TopComb.EquivariantHomotopy.StableTransfersLie.TransferElement

/-!
# The action of `A(U)` and the transfers on induced spaces, as stable maps

Let `G` be a compact Lie group, `X` a pointed `G`-space and `U` a closed subgroup of `G`. Let `Z_U`
be a model of the induced space `G₊ ∧_U X`, which is `(G/U)⁺ ∧ X`, with the `U`-map `η_U : X → Z_U`,
`x ↦ [e, x]`. By T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(6.9), stable `G`-maps
on `Z_U` are the same as stable `U`-maps on `X`.

* `TopComb.StableClassesOver.orbitStemHom hη`: the ring homomorphism `A(U) → ω₀ᴳ(Z_U; Z_U)`; the
  image of `y` corresponds to the composite of `η_U` with the multiplication by `y` on `X`.
* `TopComb.StableClassesOver.orbitTransfer hKU hη ηK`: the transfer `Z_U → Z_K` of `G/K → G/U` for
  closed subgroups `K ⊆ U`; it corresponds to the composite `X → U₊ ∧_K X → Z_K` of the transfer
  of the orbit `U/K` with the `U`-map of `η_K`.
* `TopComb.StableClassesOver.orbitTransfer_comp_orbitStemHom`: the relation for stable maps which
  gives the formula (10.1) of IV.10, p. 285.
* `TopComb.StableClassesOver.comp_orbitTransfer`: the composite `Z_U → Z_K → Z_U` of the transfer
  and the map of `G/K → G/U` is the image of `[U/K] ∈ A(U)`. This is the relation which gives the
  formula (10.2).
* `TopComb.StableClassesOver.orbitStemHom_resSubgroup`: the image of the restriction of an element
  of `A(G)` is the multiplication by this element.
* `TopComb.StableClassesOver.orbitStemHom_comp_ofMap`: the map of `G/K → G/U` is linear over `A(U)`.
* `TopComb.StableClassesOver.ofMap_comp_orbitStemHom`, `ofMap_comp_orbitTransfer`: naturality.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti

namespace TopComb

open AdmissibleReps LieBurnsideRing

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] {K U : SubgroupSpace G}
  {X X' ZU ZU' ZK ZK' : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  {x₀' : X'} {hx₀' : ∀ g : G, g • x₀' = x₀'}
  [TopologicalSpace ZU] [MulAction G ZU] [ContinuousSMul G ZU] {zU : ZU}
  {hzU : ∀ g : G, g • zU = zU} [TopologicalSpace ZU'] [MulAction G ZU'] [ContinuousSMul G ZU']
  {zU' : ZU'} {hzU' : ∀ g : G, g • zU' = zU'}
  [TopologicalSpace ZK] [MulAction G ZK] [ContinuousSMul G ZK] {zK : ZK}
  {hzK : ∀ g : G, g • zK = zK} [TopologicalSpace ZK'] [MulAction G ZK'] [ContinuousSMul G ZK']
  {zK' : ZK'} {hzK' : ∀ g : G, g • zK' = zK'}

/-- The inclusion of the subgroup `K ∩ U` of `U` into `K`. -/
def SubgroupSpace.restrictInclusion (K U : SubgroupSpace G) :
    (U.restrict K).toSubgroup →* K.toSubgroup where
  toFun k := ⟨(k : U.toSubgroup), k.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG in
theorem SubgroupSpace.continuous_restrictInclusion (K U : SubgroupSpace G) :
    Continuous (SubgroupSpace.restrictInclusion K U) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- A pointed `K`-map `X → Z` as a map for the subgroup `K ∩ U` of `U`. -/
def PointedEquivariantMap.restrictIn (U : SubgroupSpace G)
    (η : PointedEquivariantMap K.toSubgroup X ZK x₀ zK) :
    PointedEquivariantMap (U.restrict K).toSubgroup X ZK x₀ zK :=
  ⟨⟨η.1.toContinuousMap, fun k x ↦ η.1.map_smul (SubgroupSpace.restrictInclusion K U k) x⟩, η.2⟩

/-- **The `U`-map `U₊ ∧_K X → Z`**, `[u, x] ↦ u η(x)`, of a `K`-map `η : X → Z` with values in a
`G`-space, for closed subgroups `K ⊆ U`. -/
def PointedEquivariantMap.inducedIn (U : SubgroupSpace G) (hzK : ∀ g : G, g • zK = zK)
    (η : PointedEquivariantMap K.toSubgroup X ZK x₀ zK) :
    PointedEquivariantMap U.toSubgroup (PointedInduced (H := (U.restrict K).toSubgroup) x₀) ZK
      PointedInduced.base zK :=
  PointedInduced.extend (resFix U.toSubgroup hzK) (η.restrictIn U)

namespace StableClassesOver

/-! ### The action of `A(U)` -/

omit [CompactSpace G] [T2Space G] hG [ContinuousSMul G X] [IsTopologicalGroup G]
  [ContinuousSMul G ZU] [ContinuousSMul G ZK] in
/-- The homomorphism of `η : X → Z` sends the class of a pointed `G`-map `f` to the class of
`f ∘ η`. -/
theorem restrictAlong_ofMap (η : PointedEquivariantMap U.toSubgroup X ZU x₀ zU)
    (f : PointedEquivariantMap G ZU ZK zU zK) :
    restrictAlong (resFix U.toSubgroup hx₀) hzU hzK η (ofMap (continuous G) hzU hzK f) =
      ofMap (continuous U.toSubgroup) (resFix U.toSubgroup hx₀) (resFix U.toSubgroup hzK)
        ((f.res U.toSubgroup).comp η) := by
  rw [restrictAlong_apply, ofMap_comp (hy₀ := resFix U.toSubgroup hzU)]
  exact congrArg (fun a ↦ a ⊚ₛ ofMap (continuous U.toSubgroup) (resFix U.toSubgroup hx₀)
    (resFix U.toSubgroup hzU) η) (resHom_ofMap U.toSubgroup.subtype _ _ _ f)

/-- The additive homomorphism of `TopComb.StableClassesOver.orbitStemHom`. -/
def orbitStemAddHom {η : PointedEquivariantMap U.toSubgroup X ZU x₀ zU}
    (hx₀ : ∀ g : G, g • x₀ = x₀) (hη : η.IsInduced hzU) :
    LieBurnsideRing U.toSubgroup →+ StableClassesOver (continuous G) hzU hzU :=
  (extendAlong (hx₀ := resFix U.toSubgroup hx₀) (hy₀ := hzU) U.isClosed_toSubgroup
    hη).toAddMonoidHom.comp ((compHom (ofMap (continuous U.toSubgroup)
      (resFix U.toSubgroup hx₀) (resFix U.toSubgroup hzU) η)).comp
        (burnsideClassHom (resFix U.toSubgroup hx₀)).toAddMonoidHom)

theorem restrictAlong_orbitStemAddHom {η : PointedEquivariantMap U.toSubgroup X ZU x₀ zU}
    (hη : η.IsInduced hzU) (y : LieBurnsideRing U.toSubgroup) :
    restrictAlong (resFix U.toSubgroup hx₀) hzU hzU η (orbitStemAddHom hx₀ hη y) =
      ofMap (continuous U.toSubgroup) (resFix U.toSubgroup hx₀) (resFix U.toSubgroup hzU) η ⊚ₛ
        burnsideClassHom (resFix U.toSubgroup hx₀) y :=
  restrictAlong_extendAlong U.isClosed_toSubgroup hη _

theorem orbitStemAddHom_one {η : PointedEquivariantMap U.toSubgroup X ZU x₀ zU}
    (hη : η.IsInduced hzU) : orbitStemAddHom hx₀ hη 1 = one (continuous G) hzU := by
  refine eq_of_restrictAlong_eq (hx₀ := resFix U.toSubgroup hx₀) U.isClosed_toSubgroup hη ?_
  rw [restrictAlong_orbitStemAddHom (hx₀ := hx₀), one, restrictAlong_ofMap (hx₀ := hx₀),
    map_one]
  exact comp_one _

theorem orbitStemAddHom_mul {η : PointedEquivariantMap U.toSubgroup X ZU x₀ zU}
    (hη : η.IsInduced hzU) (y z : LieBurnsideRing U.toSubgroup) :
    orbitStemAddHom hx₀ hη (y * z) = orbitStemAddHom hx₀ hη y ⊚ₛ orbitStemAddHom hx₀ hη z := by
  refine eq_of_restrictAlong_eq (hx₀ := resFix U.toSubgroup hx₀) U.isClosed_toSubgroup hη ?_
  rw [restrictAlong_comp, restrictAlong_orbitStemAddHom (hx₀ := hx₀),
    restrictAlong_orbitStemAddHom (hx₀ := hx₀), ← comp_assoc,
    ← restrictAlong_apply (hx₀ := resFix U.toSubgroup hx₀),
    restrictAlong_orbitStemAddHom (hx₀ := hx₀), comp_assoc, map_mul, mul_def]

/-- **The ring homomorphism `A(U) → ω₀ᴳ(Z; Z)`** for a model `η : X → Z` of the induced space
`G₊ ∧_U X` of a pointed `G`-space `X`: the image of `y ∈ A(U)` is the stable `G`-map whose
restriction to `X` is the composite of the multiplication by `y` on `X` with `η`. -/
def orbitStemHom {η : PointedEquivariantMap U.toSubgroup X ZU x₀ zU} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hη : η.IsInduced hzU) :
    LieBurnsideRing U.toSubgroup →+* StableClassesOver (continuous G) hzU hzU where
  __ := orbitStemAddHom hx₀ hη
  map_one' := orbitStemAddHom_one hη
  map_mul' := orbitStemAddHom_mul hη

/-- The characterization of the image of `y ∈ A(U)`: its restriction to `X` is the composite of the
multiplication by `y` with `η`. -/
theorem restrictAlong_orbitStemHom {η : PointedEquivariantMap U.toSubgroup X ZU x₀ zU}
    (hη : η.IsInduced hzU) (y : LieBurnsideRing U.toSubgroup) :
    restrictAlong (resFix U.toSubgroup hx₀) hzU hzU η (orbitStemHom hx₀ hη y) =
      ofMap (continuous U.toSubgroup) (resFix U.toSubgroup hx₀) (resFix U.toSubgroup hzU) η ⊚ₛ
        burnsideClassHom (resFix U.toSubgroup hx₀) y :=
  restrictAlong_orbitStemAddHom (hx₀ := hx₀) hη y

/-- **The elements of `A(G)`**: the image of the restriction of `y ∈ A(G)` to `A(U)` is the
multiplication by `y` on `Z`. -/
theorem orbitStemHom_resSubgroup {η : PointedEquivariantMap U.toSubgroup X ZU x₀ zU}
    (hη : η.IsInduced hzU) (y : LieBurnsideRing G) :
    orbitStemHom hx₀ hη (resSubgroup U y) = burnsideClassHom hzU y := by
  refine eq_of_restrictAlong_eq (hx₀ := resFix U.toSubgroup hx₀) U.isClosed_toSubgroup hη
    ((restrictAlong_orbitStemHom hη _).trans ?_)
  rw [← burnsideClassHom_comp, restrictAlong_apply]
  exact congrArg (· ⊚ₛ _) (resHomContinuous_burnsideClassHom U.toSubgroup.subtype
    continuous_subtype_val (fun _ _ ↦ rfl) y).symm

/-- **Naturality of the action of `A(U)`** for a pointed `G`-map `f : X → X'` and a `G`-map
`F : Z → Z'` of the induced spaces with `F ∘ η = η' ∘ f`. -/
theorem ofMap_comp_orbitStemHom {η : PointedEquivariantMap U.toSubgroup X ZU x₀ zU}
    (hη : η.IsInduced hzU) {η' : PointedEquivariantMap U.toSubgroup X' ZU' x₀' zU'}
    (hη' : η'.IsInduced hzU') (f : PointedEquivariantMap G X X' x₀ x₀')
    (F : PointedEquivariantMap G ZU ZU' zU zU')
    (h : (F.res U.toSubgroup).comp η = η'.comp (f.res U.toSubgroup))
    (y : LieBurnsideRing U.toSubgroup) :
    ofMap (continuous G) hzU hzU' F ⊚ₛ orbitStemHom hx₀ hη y =
      orbitStemHom hx₀' hη' y ⊚ₛ ofMap (continuous G) hzU hzU' F := by
  let H := U.toSubgroup
  refine eq_of_restrictAlong_eq (hx₀ := resFix H hx₀) U.isClosed_toSubgroup hη ?_
  have h1 : (resHomSubgroup H (ofMap (continuous G) hzU hzU' F) : StableClassesOver (continuous H)
      (resFix H hzU) (resFix H hzU')) = ofMap (continuous H) _ _ (F.res H) :=
    resHom_ofMap H.subtype _ _ _ F
  rw [restrictAlong_comp, restrictAlong_comp, restrictAlong_orbitStemHom (hx₀ := hx₀),
    restrictAlong_ofMap (hx₀ := hx₀), h, h1, ← comp_assoc, ← ofMap_comp, h,
    ofMap_comp (hy₀ := resFix H hx₀'), ← comp_assoc,
    ← restrictAlong_apply (hx₀ := resFix H hx₀'), restrictAlong_orbitStemHom (hx₀ := hx₀'),
    comp_assoc, comp_assoc, burnsideClassHom_comp]

/-! ### The transfer -/

/-- **The transfer `Z_U → Z_K` of `G/K → G/U`** for closed subgroups `K` and `U` of `G`, `K ⊆ U`,
and models `η : X → Z_U` and `ηK : X → Z_K` of the induced spaces: the stable `G`-map whose
restriction to `X` is the composite `X → U₊ ∧_K X → Z_K` of the transfer of the orbit `U/K` with
`[u, x] ↦ u ηK(x)`. The definition makes sense for all closed subgroups, with `K ∩ U` in place of
`K`. -/
def orbitTransfer {η : PointedEquivariantMap U.toSubgroup X ZU x₀ zU} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hη : η.IsInduced hzU) (hzK : ∀ g : G, g • zK = zK)
    (ηK : PointedEquivariantMap K.toSubgroup X ZK x₀ zK) :
    StableClassesOver (continuous G) hzU hzK :=
  extendAlong (hx₀ := resFix U.toSubgroup hx₀) U.isClosed_toSubgroup hη
    (ofMap (continuous U.toSubgroup) PointedInduced.smul_base (resFix U.toSubgroup hzK)
      (ηK.inducedIn U hzK) ⊚ₛ transferElement (U.restrict K) (resFix U.toSubgroup hx₀))

/-- The characterization of the transfer by its restriction to `X`. -/
theorem restrictAlong_orbitTransfer {η : PointedEquivariantMap U.toSubgroup X ZU x₀ zU}
    (hη : η.IsInduced hzU) (ηK : PointedEquivariantMap K.toSubgroup X ZK x₀ zK) :
    restrictAlong (resFix U.toSubgroup hx₀) hzU hzK η (orbitTransfer hx₀ hη hzK ηK) =
      ofMap (continuous U.toSubgroup) PointedInduced.smul_base (resFix U.toSubgroup hzK)
        (ηK.inducedIn U hzK) ⊚ₛ transferElement (U.restrict K) (resFix U.toSubgroup hx₀) :=
  restrictAlong_extendAlong _ hη _

/-- **Naturality of the transfer** for a pointed `G`-map `f : X → X'` and `G`-maps
`F : Z_U → Z_U'` and `F_K : Z_K → Z_K'` of the induced spaces which are compatible with `f`. -/
theorem ofMap_comp_orbitTransfer {η : PointedEquivariantMap U.toSubgroup X ZU x₀ zU}
    (hη : η.IsInduced hzU) {η' : PointedEquivariantMap U.toSubgroup X' ZU' x₀' zU'}
    (hη' : η'.IsInduced hzU') (ηK : PointedEquivariantMap K.toSubgroup X ZK x₀ zK)
    (ηK' : PointedEquivariantMap K.toSubgroup X' ZK' x₀' zK')
    (f : PointedEquivariantMap G X X' x₀ x₀') (F : PointedEquivariantMap G ZU ZU' zU zU')
    (h : (F.res U.toSubgroup).comp η = η'.comp (f.res U.toSubgroup))
    (FK : PointedEquivariantMap G ZK ZK' zK zK')
    (hK : (FK.res K.toSubgroup).comp ηK = ηK'.comp (f.res K.toSubgroup)) :
    ofMap (continuous G) hzK hzK' FK ⊚ₛ orbitTransfer hx₀ hη hzK ηK =
      orbitTransfer hx₀' hη' hzK' ηK' ⊚ₛ ofMap (continuous G) hzU hzU' F := by
  let H := U.toSubgroup
  refine eq_of_restrictAlong_eq (hx₀ := resFix H hx₀) U.isClosed_toSubgroup hη ?_
  have h1 : (resHomSubgroup H (ofMap (continuous G) hzK hzK' FK) : StableClassesOver
      (continuous H) (resFix H hzK) (resFix H hzK')) = ofMap (continuous H) _ _ (FK.res H) :=
    resHom_ofMap H.subtype _ _ _ FK
  have h2 : (FK.res H).comp (ηK.inducedIn U hzK) = (ηK'.inducedIn U hzK').comp
      (InducedSpace.inducedMap ((f.res H).res (U.restrict K).toSubgroup)) := by
    refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
    obtain ⟨⟨u, x⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    refine (congrArg FK.1 (PointedInduced.extend_apply (resFix H hzK) (ηK.restrictIn U) u x)).trans
      (Eq.trans ?_ ((congrArg (ηK'.inducedIn U hzK').1
        (InducedSpace.inducedMap_mk ((f.res H).res (U.restrict K).toSubgroup) u x)).trans
        (PointedInduced.extend_apply (resFix H hzK') (ηK'.restrictIn U) u (f.1 x))).symm)
    refine (FK.1.map_smul (u : G) (ηK.1 x)).trans (congrArg ((u : G) • ·) ?_)
    exact congrArg (fun a ↦ a.1 x) hK
  rw [restrictAlong_comp, restrictAlong_comp, restrictAlong_orbitTransfer (hx₀ := hx₀),
    restrictAlong_ofMap (hx₀ := hx₀), h, h1, ← comp_assoc, ← ofMap_comp, h2,
    ofMap_comp (hy₀ := PointedInduced.smul_base),
    ofMap_comp (hy₀ := resFix H hx₀'), ← comp_assoc _ (ofMap _ _ _ η'),
    ← restrictAlong_apply (hx₀ := resFix H hx₀'), restrictAlong_orbitTransfer (hx₀ := hx₀'),
    comp_assoc, comp_assoc]
  exact congrArg (_ ⊚ₛ ·) (ofMap_comp_transferElement (U.restrict K) (resFix H hx₀)
    (resFix H hx₀') (f.res H))

/-! ### The relations of IV.(10.1) and IV.(10.2) -/

/-- The restriction to `U` of the image of `s(y) ∈ A(K)`, `y ∈ A(U)`, in `ω₀ᴳ(Z_K; Z_K)` and the
multiplication by `y` agree on the image of `U₊ ∧_K X → Z_K`. -/
theorem resHomSubgroup_orbitStemHom_comp (hKU : K.toSubgroup ≤ U.toSubgroup)
    {ηK : PointedEquivariantMap K.toSubgroup X ZK x₀ zK} (hηK : ηK.IsInduced hzK)
    (y : LieBurnsideRing U.toSubgroup) :
    (resHomSubgroup U.toSubgroup (orbitStemHom hx₀ hηK (resOfLE hKU y)) : StableClassesOver
      (continuous U.toSubgroup) (resFix U.toSubgroup hzK) (resFix U.toSubgroup hzK)) ⊚ₛ
        ofMap (continuous U.toSubgroup) PointedInduced.smul_base (resFix U.toSubgroup hzK)
          (ηK.inducedIn U hzK) =
      burnsideClassHom (resFix U.toSubgroup hzK) y ⊚ₛ
        ofMap (continuous U.toSubgroup) PointedInduced.smul_base (resFix U.toSubgroup hzK)
          (ηK.inducedIn U hzK) := by
  let H := U.toSubgroup
  let L := (U.restrict K).toSubgroup
  let ψ := SubgroupSpace.restrictInclusion K U
  have hψ : Continuous ψ := SubgroupSpace.continuous_restrictInclusion K U
  let α := orbitStemHom hx₀ hηK (resOfLE hKU y)
  let jL := ofMap (continuous L) (resFix L (resFix H hx₀)) (resFix L (resFix H hzK))
    (ηK.restrictIn U)
  -- The map `U₊ ∧_K X → Z_K` on `X`.
  have h1 : restrictAlong (resFix L (resFix H hx₀)) PointedInduced.smul_base (resFix H hzK)
      (InducedSpace.unit x₀) (ofMap (continuous H) (PointedInduced.smul_base (H := L) (x₀ := x₀))
        (resFix H hzK) (ηK.inducedIn U hzK)) = jL := by
    refine (restrictAlong_ofMap (G := H) (U := U.restrict K) (hx₀ := resFix H hx₀) _ _).trans ?_
    exact congrArg _ (Subtype.ext (EquivariantMap.ext fun x ↦
      (PointedInduced.extend_apply (resFix H hzK) (ηK.restrictIn U) 1 x).trans (one_smul _ _)))
  -- Both restrictions of `α` to `K ∩ U` agree.
  have h2 : (resHomSubgroup L (resHomSubgroup H α : StableClassesOver (continuous H)
      (resFix H hzK) (resFix H hzK)) : StableClassesOver (continuous L) (resFix L (resFix H hzK))
        (resFix L (resFix H hzK))) =
      resHomContinuous ψ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hψ (resHomSubgroup K.toSubgroup α :
        StableClassesOver (continuous K.toSubgroup) (resFix K.toSubgroup hzK)
          (resFix K.toSubgroup hzK)) :=
    (resHom_resHom H.subtype _ _ _ L.subtype _
      (continuous_le_comap (H.subtype.comp L.subtype) (continuous_subtype_val.comp
        continuous_subtype_val)) _ _ α).trans
      (resHom_resHom K.toSubgroup.subtype _ _ _ ψ _ (continuous_le_comap
        (K.toSubgroup.subtype.comp ψ) (continuous_subtype_val.comp hψ)) _ _ α).symm
  have h3 : jL = resHomContinuous ψ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hψ
      (ofMap (continuous K.toSubgroup) (resFix K.toSubgroup hx₀) (resFix K.toSubgroup hzK) ηK) :=
    (resHom_ofMap ψ _ _ _ ηK).symm
  have h4 : LieBurnsideRing.res ψ hψ (resOfLE hKU y) = resSubgroup (U.restrict K) y :=
    (DFunLike.congr_fun (LieBurnsideRing.res_comp (Subgroup.inclusion hKU)
      (continuous_inclusion_subgroup hKU) ψ hψ) y).symm
  refine eq_of_restrictAlong_eq (hx₀ := resFix L (resFix H hx₀)) (U.restrict K).isClosed_toSubgroup
    InducedSpace.isInduced_unit ?_
  rw [restrictAlong_comp, restrictAlong_comp, h1, h2]
  have h5 : (resHomSubgroup L (burnsideClassHom (resFix H hzK) y) : StableClassesOver (continuous L)
      (resFix L (resFix H hzK)) (resFix L (resFix H hzK))) =
        burnsideClassHom (resFix L (resFix H hzK)) (resSubgroup (U.restrict K) y) :=
    resHomContinuous_burnsideClassHom L.subtype continuous_subtype_val (fun _ _ ↦ rfl) y
  have h6 : (resHomContinuous ψ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hψ
      (burnsideClassHom (resFix K.toSubgroup hx₀) (resOfLE hKU y)) :
        StableClassesOver (continuous L) (resFix L (resFix H hx₀)) (resFix L (resFix H hx₀))) =
      burnsideClassHom (resFix L (resFix H hx₀)) (resSubgroup (U.restrict K) y) :=
    (resHomContinuous_burnsideClassHom ψ hψ (fun _ _ ↦ rfl) (resOfLE hKU y)).trans
      (congrArg _ h4)
  refine Eq.trans ?_ ((congrArg (· ⊚ₛ jL) h5).trans (burnsideClassHom_comp _ jL)).symm
  refine (congrArg (_ ⊚ₛ ·) h3).trans ((resHom_comp ψ _ _ _ _ _ _).symm.trans ?_)
  refine (congrArg (resHomContinuous ψ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hψ)
    (restrictAlong_orbitStemHom (hx₀ := hx₀) hηK (resOfLE hKU y))).trans ?_
  exact (resHom_comp ψ _ (hy₀' := resFix L (resFix H hx₀)) (fun _ _ ↦ rfl) _ _ _ _).trans
    (congrArg₂ (· ⊚ₛ ·) h3.symm h6)

/-- **The relation (10.1)** of T. tom Dieck, *Transformation Groups*, IV.10, p. 285, for stable
maps: for closed subgroups `K ⊆ U` and `y ∈ A(U)` the composite of the multiplication by `y` on
`Z_U` with the transfer `Z_U → Z_K` is the composite of the transfer with the multiplication by the
restriction of `y` to `A(K)`. -/
theorem orbitTransfer_comp_orbitStemHom (hKU : K.toSubgroup ≤ U.toSubgroup)
    {η : PointedEquivariantMap U.toSubgroup X ZU x₀ zU} (hη : η.IsInduced hzU)
    {ηK : PointedEquivariantMap K.toSubgroup X ZK x₀ zK} (hηK : ηK.IsInduced hzK)
    (y : LieBurnsideRing U.toSubgroup) :
    orbitTransfer hx₀ hη hzK ηK ⊚ₛ orbitStemHom hx₀ hη y =
      orbitStemHom hx₀ hηK (resOfLE hKU y) ⊚ₛ orbitTransfer hx₀ hη hzK ηK := by
  refine eq_of_restrictAlong_eq (hx₀ := resFix U.toSubgroup hx₀) U.isClosed_toSubgroup hη ?_
  rw [restrictAlong_comp, restrictAlong_comp, restrictAlong_orbitStemHom (hx₀ := hx₀),
    ← comp_assoc, ← restrictAlong_apply (hx₀ := resFix U.toSubgroup hx₀),
    restrictAlong_orbitTransfer (hx₀ := hx₀), ← comp_assoc,
    resHomSubgroup_orbitStemHom_comp hKU hηK, comp_assoc, comp_assoc, ← burnsideClassHom_comp,
    ← comp_assoc, ← comp_assoc, burnsideClassHom_comp]

/-- **The projection is linear over the Burnside ring**: for closed subgroups `K ⊆ U`, a `G`-map
`p : Z_K → Z_U` with `p ∘ η_K = η_U`, the map induced by `G/K → G/U`, and `y ∈ A(U)` the composite
of `p` with the multiplication by `y` on `Z_U` is the composite of the multiplication by the
restriction of `y` to `A(K)` with `p`. This is the form of the relation (10.1) for cohomology
theories. -/
theorem orbitStemHom_comp_ofMap (hKU : K.toSubgroup ≤ U.toSubgroup)
    {η : PointedEquivariantMap U.toSubgroup X ZU x₀ zU} (hη : η.IsInduced hzU)
    {ηK : PointedEquivariantMap K.toSubgroup X ZK x₀ zK} (hηK : ηK.IsInduced hzK)
    (p : PointedEquivariantMap G ZK ZU zK zU) (hp : ∀ x, p.1 (ηK.1 x) = η.1 x)
    (y : LieBurnsideRing U.toSubgroup) :
    orbitStemHom hx₀ hη y ⊚ₛ ofMap (continuous G) hzK hzU p =
      ofMap (continuous G) hzK hzU p ⊚ₛ orbitStemHom hx₀ hηK (resOfLE hKU y) := by
  let H := U.toSubgroup
  let L := K.toSubgroup
  let ψ : L →* H := Subgroup.inclusion hKU
  have hψ : Continuous ψ := continuous_inclusion_subgroup hKU
  let α := orbitStemHom hx₀ hη y
  let j := ofMap (continuous L) (resFix L hx₀) (resFix L hzU) ((p.res L).comp ηK)
  have h1 : j = resHomContinuous ψ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hψ
      (ofMap (continuous H) (resFix H hx₀) (resFix H hzU) η) :=
    (congrArg (ofMap (continuous L) (resFix L hx₀) (resFix L hzU))
      (Subtype.ext (EquivariantMap.ext hp))).trans (resHom_ofMap ψ _ _ _ η).symm
  have h2 : (resHomSubgroup L α : StableClassesOver (continuous L) (resFix L hzU) (resFix L hzU)) =
      resHomContinuous ψ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hψ (resHomSubgroup H α :
        StableClassesOver (continuous H) (resFix H hzU) (resFix H hzU)) :=
    (resHom_resHom H.subtype _ _ _ ψ _ (continuous_le_comap (H.subtype.comp ψ)
      (continuous_subtype_val.comp hψ)) _ _ α).symm
  have h3 : (resHomSubgroup L (ofMap (continuous G) hzK hzU p) : StableClassesOver
      (continuous L) (resFix L hzK) (resFix L hzU)) = ofMap (continuous L) _ _ (p.res L) :=
    resHom_ofMap L.subtype _ _ _ p
  refine eq_of_restrictAlong_eq (hx₀ := resFix L hx₀) K.isClosed_toSubgroup hηK ?_
  rw [restrictAlong_comp, restrictAlong_comp, restrictAlong_ofMap (hx₀ := hx₀),
    restrictAlong_orbitStemHom (hx₀ := hx₀), h3, ← comp_assoc, ← ofMap_comp]
  refine (congrArg₂ (· ⊚ₛ ·) h2 h1).trans ((resHom_comp ψ _ _ _ _ _ _).symm.trans ?_)
  refine (congrArg (resHomContinuous ψ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hψ)
    (restrictAlong_orbitStemHom (hx₀ := hx₀) hη y)).trans ?_
  exact (resHom_comp ψ _ (hy₀' := resFix L hx₀) (fun _ _ ↦ rfl) _ _ _ _).trans
    (congrArg₂ (· ⊚ₛ ·) h1.symm (resHomContinuous_burnsideClassHom ψ hψ (fun _ _ ↦ rfl) y))

/-- **The relation (10.2)** of T. tom Dieck, *Transformation Groups*, IV.10, p. 285, for stable
maps: for closed subgroups `K` and `U` of `G` and a `G`-map `p : Z_K → Z_U` with `p ∘ η_K = η_U`,
the map induced by `G/K → G/U` for `K ⊆ U`, the composite `Z_U → Z_K → Z_U` of the transfer with
`p` is the image of `[U/K] ∈ A(U)`. -/
theorem comp_orbitTransfer {η : PointedEquivariantMap U.toSubgroup X ZU x₀ zU}
    (hη : η.IsInduced hzU) (ηK : PointedEquivariantMap K.toSubgroup X ZK x₀ zK)
    (p : PointedEquivariantMap G ZK ZU zK zU) (hp : ∀ x, p.1 (ηK.1 x) = η.1 x) :
    ofMap (continuous G) hzK hzU p ⊚ₛ orbitTransfer hx₀ hη hzK ηK =
      orbitStemHom hx₀ hη (orbitIn K U) := by
  let H := U.toSubgroup
  refine eq_of_restrictAlong_eq (hx₀ := resFix H hx₀) U.isClosed_toSubgroup hη ?_
  have h1 : (resHomSubgroup H (ofMap (continuous G) hzK hzU p) : StableClassesOver
      (continuous H) (resFix H hzK) (resFix H hzU)) = ofMap (continuous H) _ _ (p.res H) :=
    resHom_ofMap H.subtype _ _ _ p
  have h2 : (p.res H).comp (ηK.inducedIn U hzK) =
      η.comp (PointedInduced.act (U.restrict K).toSubgroup (resFix H hx₀)) := by
    refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
    obtain ⟨⟨u, x⟩, rfl⟩ := PointedInduced.exists_mk_eq z
    refine (congrArg p.1 (PointedInduced.extend_apply (resFix H hzK) (ηK.restrictIn U) u x)).trans
      (Eq.trans ?_ ((congrArg η.1 (PointedInduced.act_mk (resFix H hx₀) u x)).trans
        (η.1.map_smul u x)).symm)
    exact (p.1.map_smul (u : G) (ηK.1 x)).trans (congrArg ((u : G) • ·) (hp x))
  rw [restrictAlong_comp, restrictAlong_orbitTransfer (hx₀ := hx₀),
    restrictAlong_orbitStemHom (hx₀ := hx₀), h1, ← comp_assoc, ← ofMap_comp, h2,
    ofMap_comp (hy₀ := resFix H hx₀), comp_assoc]
  exact congrArg (_ ⊚ₛ ·) (act_comp_transferElement (U.restrict K) (resFix H hx₀))

end StableClassesOver

end TopComb
