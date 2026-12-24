module

public import TopComb.ClassifyingSpaces.Circle.CircleGysin

/-!
# The vector bundle of a circle space with a complex vector space as fibre

Let `P` be a circle space with a numeration and let `F` be a complex normed space, on which the
circle acts by scalar multiplication. The orbit space `P ×_{S¹} F` is the total space of a complex
vector bundle over `P/S¹`, and `P ×_{S¹} S(F)` is its unit sphere bundle. For `F = ℂᵈ` and
`P = ES¹ × X` this is the bundle used in T. tom Dieck, *Transformation Groups* (de Gruyter 1987),
III.(4.4) and III.6, for the unit sphere `S^q`, `q = 2d - 1`.

* `TopComb.CircleNumeration.scalarBundle`: the vector bundle;
* `TopComb.CircleNumeration.toScalar`: the map `P × F → P ×_{S¹} F`;
* `TopComb.CircleNumeration.scalarSphereHomeomorph`: the sphere bundle is `(P × S(F))/S¹`;
* `TopComb.CircleNumeration.scalarMap`: the bundle map of an equivariant map.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti Bundle Module

namespace TopComb

section SphereAction

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The circle acts on the unit sphere of a complex normed space by scalar multiplication. -/
instance circleActionSphere : MulAction Circle (Metric.sphere (0 : F) 1) where
  smul g x := ⟨g • x.1, by rw [mem_sphere_zero_iff_norm, Circle.norm_smul]
                           exact mem_sphere_zero_iff_norm.1 x.2⟩
  one_smul x := Subtype.ext (one_smul Circle x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

variable {F} in
/-- The action on the unit sphere is scalar multiplication. -/
@[simp] theorem coe_circle_smul_sphere (g : Circle) (x : Metric.sphere (0 : F) 1) :
    ((g • x : Metric.sphere (0 : F) 1) : F) = g • (x : F) := rfl

/-- The circle action on the unit sphere is continuous. -/
instance continuousSMul_circle_sphere : ContinuousSMul Circle (Metric.sphere (0 : F) 1) where
  continuous_smul := (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

end SphereAction

namespace CircleNumeration

variable {P : Type} [TopologicalSpace P] [MulAction Circle P] (N : CircleNumeration P)
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The complex vector bundle over `P/S¹` with fibre `F` whose transition functions are the scalars
`(c_j / c_i)⁻¹`. -/
def scalarBundle : VectorBundleCore ℂ (orbitRel.Quotient Circle P) F ℕ where
  baseSet := N.base
  isOpen_baseSet := N.isOpen_base
  indexAt b := (N.exists_mem_base b).choose
  mem_baseSet_at b := (N.exists_mem_base b).choose_spec
  coordChange i j b := (((N.change i j b)⁻¹ : Circle) : ℂ) • ContinuousLinearMap.id ℂ F
  coordChange_self i b _ z := by simp
  continuousOn_coordChange i j :=
    (continuous_subtype_val.comp_continuousOn (N.continuousOn_change i j).inv).smul
      continuousOn_const
  coordChange_comp i j k b _ z := by
    simp only [smul_apply, ContinuousLinearMap.id_apply]
    rw [smul_smul, ← Circle.coe_mul, ← mul_inv, N.change_mul_change]

/-- The change of coordinates of the bundle is scalar multiplication. -/
theorem scalarBundle_coordChange (i j : ℕ) (b) (z : F) :
    (N.scalarBundle F).coordChange i j b z = (N.change i j b)⁻¹ • z := rfl

/-- The fibre is `F` with its norm. -/
instance scalarFiberNormed (b : orbitRel.Quotient Circle P) :
    NormedAddCommGroup ((N.scalarBundle F).Fiber b) :=
  inferInstanceAs (NormedAddCommGroup F)

/-- The fibres are complex normed spaces. -/
instance scalarFiberSpace (b : orbitRel.Quotient Circle P) :
    NormedSpace ℂ ((N.scalarBundle F).Fiber b) :=
  inferInstanceAs (NormedSpace ℂ F)

/-- The trivializations preserve the norm of the vectors. -/
theorem norm_scalarBundle_localTriv (i : ℕ) (v : TotalSpace F (N.scalarBundle F).Fiber) :
    ‖((N.scalarBundle F).localTriv i v).2‖ = ‖v.2‖ :=
  Circle.norm_smul (N.change _ i v.1)⁻¹ (show F from v.2)

/-- The norm of `F` gives a continuous norm on the fibres. -/
instance scalarFiberNorm : ContinuousFiberNorm F (N.scalarBundle F).Fiber where
  continuous_norm := by
    refine continuous_iff_continuousAt.2 fun v ↦ ?_
    let i := (N.scalarBundle F).indexAt v.proj
    have hv : v ∈ ((N.scalarBundle F).localTriv i).source :=
      (N.scalarBundle F).mem_baseSet_at v.proj
    refine ((continuous_norm.comp continuous_snd).continuousAt.comp
      (((N.scalarBundle F).localTriv i).continuousOn.continuousAt
        (((N.scalarBundle F).localTriv i).open_source.mem_nhds hv))).congr
      (Filter.Eventually.of_forall fun w ↦ N.norm_scalarBundle_localTriv F i w)

variable {F}

/-- The map `P × F → P ×_{S¹} F` onto the total space of the bundle: the vector over `[x]` with
coordinate `c_i(x)⁻¹ z`. -/
def toScalar (y : P × F) : TotalSpace F (N.scalarBundle F).Fiber :=
  ⟨proj y.1, (N.c ((N.scalarBundle F).indexAt (proj y.1)) y.1)⁻¹ • y.2⟩

/-- The map to the total space in the `i`-th trivialization. -/
theorem localTriv_toScalar {i : ℕ} (y : P × F) (hi : 0 < N.rho i y.1) :
    (N.scalarBundle F).localTriv i (N.toScalar y) = (proj y.1, (N.c i y.1)⁻¹ • y.2) := by
  refine Prod.ext rfl ?_
  have h : 0 < N.rho ((N.scalarBundle F).indexAt (proj y.1)) y.1 :=
    (N.scalarBundle F).mem_baseSet_at (proj y.1)
  change (N.change ((N.scalarBundle F).indexAt (proj y.1)) i (proj y.1))⁻¹ •
    ((N.c ((N.scalarBundle F).indexAt (proj y.1)) y.1)⁻¹ • y.2) = (N.c i y.1)⁻¹ • y.2
  rw [smul_smul, ← mul_inv, N.change_proj h hi, div_mul_cancel]

/-- The map to the total space is constant on orbits. -/
theorem toScalar_smul (g : Circle) (y : P × F) : N.toScalar (g • y) = N.toScalar y := by
  obtain ⟨i, hi⟩ := N.exists_pos y.1
  have hi' : 0 < N.rho i (g • y).1 := by rwa [Prod.smul_fst, N.rho_smul]
  refine ((N.scalarBundle F).localTriv i).injOn hi' hi ?_
  refine (N.localTriv_toScalar _ hi').trans (Eq.trans ?_ (N.localTriv_toScalar _ hi).symm)
  refine Prod.ext (Quotient.sound ⟨g, rfl⟩) ?_
  change (N.c i (g • y.1))⁻¹ • (g • y.2) = _
  rw [smul_smul, N.c_smul hi, mul_inv_rev, inv_mul_cancel_right]

/-- Two points have the same image in the total space exactly if they lie in one orbit. -/
theorem toScalar_eq_iff {y z : P × F} :
    N.toScalar y = N.toScalar z ↔ ∃ g : Circle, g • z = y := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ by rw [← hg, N.toScalar_smul]⟩
  obtain ⟨g, hg⟩ : ∃ g : Circle, g • z.1 = y.1 :=
    Quotient.exact (s := orbitRel Circle P) (congrArg TotalSpace.proj h)
  refine ⟨g, Prod.ext hg ?_⟩
  obtain ⟨i, hi⟩ := N.exists_pos y.1
  have hi' : 0 < N.rho i (g • z).1 := by rwa [Prod.smul_fst, hg]
  have h' := congrArg (fun v ↦ ((N.scalarBundle F).localTriv i v).2)
    ((N.toScalar_smul g z).trans h.symm)
  rw [congrArg Prod.snd (N.localTriv_toScalar _ hi'), congrArg Prod.snd (N.localTriv_toScalar _ hi),
    show (g • z).1 = y.1 from hg] at h'
  exact smul_left_cancel _ h'

/-- The map to the total space is onto. -/
theorem toScalar_surjective : Function.Surjective (N.toScalar (F := F)) := by
  rintro ⟨b, z⟩
  induction b using Quotient.inductionOn with | _ x
  let w : Circle := N.c ((N.scalarBundle F).indexAt (proj x)) x
  let z' : F := z
  refine ⟨(x, w • z'), congrArg (TotalSpace.mk (proj x)) ?_⟩
  change w⁻¹ • (w • z') = z'
  rw [inv_smul_smul]

/-- The map to the total space is continuous. -/
theorem continuous_toScalar : Continuous (N.toScalar (F := F)) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  obtain ⟨i, hi⟩ := N.exists_pos y.1
  let D : Set (P × F) := {y | 0 < N.rho i y.1}
  have hD : IsOpen D := (N.isOpen_pos i).preimage continuous_fst
  let f : P × F → orbitRel.Quotient Circle P × F := fun y ↦ (proj y.1, (N.c i y.1)⁻¹ • y.2)
  have hf : ContinuousOn f D :=
    (continuous_quotient_mk'.comp continuous_fst).continuousOn.prodMk
      (((N.continuousOn_c i).comp continuousOn_fst fun _ h ↦ h).inv.smul continuousOn_snd)
  have h : ContinuousOn (N.toScalar (F := F)) D := by
    refine (((N.scalarBundle F).localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp hf
      fun y hy ↦ ((N.scalarBundle F).mem_localTriv_target i _).2 hy).congr fun y hy ↦ ?_
    refine (((N.scalarBundle F).localTriv i).toOpenPartialHomeomorph.left_inv
      (x := N.toScalar y) hy).symm.trans (congrArg _ (N.localTriv_toScalar y hy))
  exact h.continuousAt (hD.mem_nhds hi)

/-- The norm of the image vector. -/
theorem norm_toScalar (y : P × F) : ‖(N.toScalar y).2‖ = ‖y.2‖ :=
  Circle.norm_smul _ y.2

/-- The map `P × S(F) → S(P ×_{S¹} F)` to the unit sphere bundle. -/
def toScalarSphere (y : P × Metric.sphere (0 : F) 1) : sphereBundle F (N.scalarBundle F).Fiber :=
  ⟨N.toScalar (y.1, y.2.1), mem_sphereBundle.2 ((N.norm_toScalar _).trans
    (mem_sphere_zero_iff_norm.1 y.2.2))⟩

variable [ContinuousSMul Circle P]

/-- The map `P × F → P ×_{S¹} F` is open. -/
theorem isOpenMap_toScalar : IsOpenMap (N.toScalar (F := F)) := by
  intro W hW
  let T := (N.scalarBundle F).localTriv
  let D (i : ℕ) : Set (P × F) := {y | 0 < N.rho i y.1}
  let f (i : ℕ) (y : P × F) : orbitRel.Quotient Circle P × F := (proj y.1, (N.c i y.1)⁻¹ • y.2)
  have hf (i : ℕ) : IsOpen (f i '' (W ∩ D i)) := by
    let E : Set P := {x | 0 < N.rho i x}
    let a : E × F → P × F := fun z ↦ (z.1.1, N.c i z.1 • z.2)
    have ha : Continuous a := (continuous_subtype_val.comp continuous_fst).prodMk
      (((continuousOn_iff_continuous_domRestrict.1 (N.continuousOn_c i)).comp
        continuous_fst).smul continuous_snd)
    have ho : IsOpenMap (Prod.map (fun x : E ↦ proj x.1) (id : F → F)) :=
      (isOpenQuotientMap_proj.isOpenMap.comp (N.isOpen_pos i).isOpenMap_subtype_val).prodMap .id
    convert ho _ (hW.preimage ha) using 1
    ext ⟨b, z⟩
    constructor
    · rintro ⟨⟨x, w⟩, ⟨hx, hi⟩, hxz⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hxz
      refine ⟨(⟨x, hi⟩, _), ?_, rfl⟩
      change (x, N.c i x • ((N.c i x)⁻¹ • w)) ∈ W
      rwa [smul_inv_smul]
    · rintro ⟨⟨⟨x, hi⟩, w⟩, hw, hxz⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hxz
      exact ⟨_, ⟨hw, hi⟩, Prod.ext rfl (inv_smul_smul _ _)⟩
  have hu : N.toScalar '' W = ⋃ i, (T i).source ∩ T i ⁻¹' (f i '' (W ∩ D i)) := by
    ext v
    simp only [mem_iUnion]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := N.exists_pos y.1
      exact ⟨i, hi, y, ⟨hy, hi⟩, (N.localTriv_toScalar y hi).symm⟩
    · rintro ⟨i, hv, y, ⟨hy, hi⟩, hyv⟩
      exact ⟨y, hy, (T i).injOn hi hv ((N.localTriv_toScalar y hi).trans hyv)⟩
  rw [hu]
  exact isOpen_iUnion fun i ↦
    (T i).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage (T i).open_source (hf i)

/-- The map `P × S(F) → S(P ×_{S¹} F)` is open. -/
theorem isOpenMap_toScalarSphere : IsOpenMap (N.toScalarSphere (F := F)) := by
  have hj : IsInducing fun y : P × Metric.sphere (0 : F) 1 ↦ (y.1, (y.2 : F)) :=
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).isInducing
  intro W hW
  obtain ⟨O, hO, rfl⟩ := hj.isOpen_iff.1 hW
  refine isOpen_induced_iff.2 ⟨_, N.isOpenMap_toScalar O hO, ?_⟩
  ext v
  constructor
  · rintro ⟨⟨x, z⟩, hz, hv⟩
    have hn : ‖z‖ = 1 :=
      (N.norm_toScalar (x, z)).symm.trans (by rw [hv]; exact mem_sphereBundle.1 v.2)
    exact ⟨(x, ⟨z, mem_sphere_zero_iff_norm.2 hn⟩), hz, Subtype.ext hv⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, rfl⟩

variable (F) in
/-- **The sphere bundle** of `P ×_{S¹} F` is `(P × S(F))/S¹`. -/
def scalarSphereHomeomorph : orbitRel.Quotient Circle (P × Metric.sphere (0 : F) 1) ≃ₜ
    sphereBundle F (N.scalarBundle F).Fiber :=
  (Equiv.ofBijective
    (Quotient.lift N.toScalarSphere fun y z h ↦ by
      obtain ⟨g, hg⟩ := h
      exact Subtype.ext ((N.toScalar_eq_iff (y := (y.1, y.2.1)) (z := (z.1, z.2.1))).2
        ⟨g, by rw [← hg]; rfl⟩))
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun y z h ↦ by
      obtain ⟨g, hg⟩ := N.toScalar_eq_iff.1 (congrArg Subtype.val h)
      exact Quotient.sound ⟨g, Prod.ext (congrArg (fun p : P × F ↦ p.1) hg)
        (Subtype.ext (congrArg (fun p : P × F ↦ p.2) hg))⟩,
      fun v ↦ by
        obtain ⟨⟨x, z⟩, hv⟩ := N.toScalar_surjective v.1
        have hn : ‖z‖ = 1 :=
          (N.norm_toScalar (x, z)).symm.trans (by rw [hv]; exact mem_sphereBundle.1 v.2)
        exact ⟨Quotient.mk _ (x, ⟨z, mem_sphere_zero_iff_norm.2 hn⟩),
          Subtype.ext hv⟩⟩).toHomeomorphOfContinuousOpen
    ((((N.continuous_toScalar).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _).quotient_lift _)
    (IsOpenMap.of_comp (f := Quotient.mk (orbitRel Circle (P × Metric.sphere (0 : F) 1)))
      continuous_quotient_mk' Quotient.mk_surjective N.isOpenMap_toScalarSphere)

/-- The homeomorphism onto the sphere bundle on the class of a point. -/
@[simp] theorem scalarSphereHomeomorph_mk (y : P × Metric.sphere (0 : F) 1) :
    N.scalarSphereHomeomorph F (Quotient.mk _ y) = N.toScalarSphere y := rfl

variable (F) in
/-- The bundle has a countable partition of unity subordinate to trivializing sets. -/
theorem isCountablyNumerable_scalarBundle :
    IsCountablyNumerable F (N.scalarBundle F).Fiber :=
  ⟨N.partition, fun i ↦ ⟨(N.scalarBundle F).localTriv i,
    Trivialization.isLinear_restrictScalars ℝ ℂ _, fun _ h ↦ h⟩⟩

/-! ### The bundle map of an equivariant map -/

section Maps

variable {P' : Type} [TopologicalSpace P'] [MulAction Circle P'] (N' : CircleNumeration P')
  (l : C(P, P')) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)

/-- The quotient of the coordinates of a point and of its image in the chosen charts. -/
def scalarRatio (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (b : orbitRel.Quotient Circle P) : Circle :=
  (N'.c ((N'.scalarBundle F).indexAt (MilnorJoin.onOrbits l hl b)) (l b.out))⁻¹ /
    (N.c ((N.scalarBundle F).indexAt b) b.out)⁻¹

/-- The isomorphism of the fibres over `b` and over the image of `b`. -/
def scalarFiberEquiv (b : orbitRel.Quotient Circle P) :
    (N.scalarBundle F).Fiber b ≃L[ℝ] (N'.scalarBundle F).Fiber (MilnorJoin.onOrbits l hl b) :=
  (ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := F)
    (Circle.toUnits (scalarRatio N N' l hl F b))).restrictScalars ℝ

omit [ContinuousSMul Circle P] in
/-- The fibre isomorphisms map the vector `[x, z]` to `[l x, z]`. -/
theorem scalarFiberEquiv_toScalar (y : P × F) :
    TotalSpace.mk' F (MilnorJoin.onOrbits l hl (N.toScalar y).proj)
      (scalarFiberEquiv N N' l hl _ (N.toScalar y).2) = N'.toScalar (l y.1, y.2) := by
  obtain ⟨x, z⟩ := y
  let b : orbitRel.Quotient Circle P := proj x
  let i := (N.scalarBundle F).indexAt b
  let j := (N'.scalarBundle F).indexAt (MilnorJoin.onOrbits l hl b)
  obtain ⟨g, hg⟩ : ∃ g : Circle, g • x = b.out := Quotient.mk_out (s := orbitRel Circle P) x
  have hi : 0 < N.rho i x := (N.scalarBundle F).mem_baseSet_at b
  have hj : 0 < N'.rho j (l x) := (N'.scalarBundle F).mem_baseSet_at (MilnorJoin.onOrbits l hl b)
  have hr : scalarRatio N N' l hl F b = (N'.c j (l x))⁻¹ / (N.c i x)⁻¹ := by
    change (N'.c j (l b.out))⁻¹ / (N.c i b.out)⁻¹ = _
    rw [← hg, hl, N'.c_smul hj, N.c_smul hi, mul_inv, mul_inv, mul_div_mul_left_eq_div]
  refine congrArg (TotalSpace.mk' F (MilnorJoin.onOrbits l hl b)) ?_
  change scalarRatio N N' l hl F b • ((N.c i x)⁻¹ • z) = (N'.c j (l x))⁻¹ • z
  rw [smul_smul, hr, div_mul_cancel]

/-- The map of total spaces given by the fibre isomorphisms is continuous. -/
theorem continuous_scalarFiberEquiv :
    Continuous fun v : TotalSpace F (N.scalarBundle F).Fiber ↦
      TotalSpace.mk' F (MilnorJoin.onOrbits l hl v.proj)
        (scalarFiberEquiv N N' l hl v.proj v.2) := by
  have hq : IsQuotientMap (N.toScalar (F := F)) :=
    N.isOpenMap_toScalar.isQuotientMap N.continuous_toScalar N.toScalar_surjective
  have hc : Continuous fun y : P × F ↦ N'.toScalar (l y.1, y.2) :=
    N'.continuous_toScalar.comp ((l.continuous.comp continuous_fst).prodMk continuous_snd)
  exact hq.continuous_iff.2 (hc.congr fun y ↦ (scalarFiberEquiv_toScalar N N' l hl y).symm)

variable (F) in
/-- **The map of Thom pairs** `P ×_{S¹} F → P' ×_{S¹} F`, `[x, z] ↦ [l x, z]`, of an equivariant map
`l : P → P'`. -/
def scalarMap : thomPair F (N.scalarBundle F).Fiber ⟶ thomPair F (N'.scalarBundle F).Fiber :=
  thomPairMapOfFiberwise (continuous_scalarFiberEquiv N N' l hl)

/-- The map of Thom pairs on the vector `[x, z]`. -/
theorem scalarMap_toScalar (y : P × F) :
    TopPair.Hom.fst (scalarMap N F N' l hl) (N.toScalar y) = N'.toScalar (l y.1, y.2) :=
  (thomPairMapOfFiberwise_fst_apply (continuous_scalarFiberEquiv N N' l hl) _).trans
    (scalarFiberEquiv_toScalar N N' l hl y)

variable (F) in
/-- The map of Thom pairs lies over the map of orbit spaces. -/
theorem scalarMap_fst_comp_proj :
    TopPair.Hom.fst (scalarMap N F N' l hl) ≫ thomPairProj F (N'.scalarBundle F).Fiber =
      thomPairProj F (N.scalarBundle F).Fiber ≫ TopCat.ofHom (MilnorJoin.onOrbits l hl) :=
  thomPairMapOfFiberwise_fst_comp_thomPairProj _

variable (F) in
/-- The maps of Thom pairs are functorial. -/
theorem scalarMap_comp [ContinuousSMul Circle P'] {P'' : Type} [TopologicalSpace P'']
    [MulAction Circle P''] (N'' : CircleNumeration P'') (l' : C(P', P''))
    (hl' : ∀ (g : Circle) x, l' (g • x) = g • l' x) (k : C(P, P''))
    (hk : ∀ (g : Circle) x, k (g • x) = g • k x) (hkl : ∀ x, l' (l x) = k x) :
    scalarMap N F N' l hl ≫ scalarMap N' F N'' l' hl' = scalarMap N F N'' k hk := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ ?_)
  obtain ⟨y, rfl⟩ := N.toScalar_surjective v
  refine (congrArg (TopPair.Hom.fst (scalarMap N' F N'' l' hl'))
    (scalarMap_toScalar N N' l hl y)).trans ?_
  refine (scalarMap_toScalar N' N'' l' hl' _).trans
    ((scalarMap_toScalar N N'' k hk y).trans ?_).symm
  rw [hkl]

end Maps

end CircleNumeration

end TopComb
