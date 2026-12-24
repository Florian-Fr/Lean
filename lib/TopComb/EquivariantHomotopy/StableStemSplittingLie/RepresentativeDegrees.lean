module

public import TopComb.EquivariantHomotopy.StableComplexes.ComponentDegree

/-!
# The degrees `d_{H,C}` of a stable map in terms of a representative

Let `G` be a group, `X` a Hausdorff `G`-space, `H` a subgroup of `G` and `C` an open and closed
subset of `X^H`. The degree `d_{H,C} : ω₀ᴳ(X⁺) → ℤ` is `TopComb.componentDegree`. For a pointed
`G`-map `F : S^V ∧ S⁰ → S^V ∧ X⁺` with `V^H ≠ 0` let `f` be the self-map of `S^{V^H}` with
`f(v) = w` if `F(v) = w ∧ x` with `x ∈ C`, and `f(v) = ∞` if `x ∉ C` or if `F(v)` is the base point
(`TopComb.IsClopenPart`).

* `TopComb.exists_isClopenPart`: the map `f` exists and is continuous, and its degree is `d_{H,C}`
  of the class of `F`.
* `TopComb.IsClopenPart.componentDegree_eq`: this holds for each map `f` with the above values.

The degrees are used by T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.8, for `X` a
point.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

/-! ### The degree of the group with one element -/

/-- The degree `ω₀(S⁰) → ℤ` is the degree homomorphism of the ring `ω₀`. -/
theorem unitDegree_eq_stemDegree (K : Subgroup OneGroup)
    (z : StableClasses (ZeroSphere.fix.{0} OneGroup) (ZeroSphere.fix.{0} OneGroup)) :
    unitDegree z = stemDegree K (zeroStemEquiv OneGroup z) := by
  obtain ⟨n, hn⟩ := intStemEquiv.surjective (zeroStemEquiv OneGroup z)
  have h1 : unitDegree z = n := intStemEquiv.symm_apply_eq.2 hn.symm
  rw [h1, ← hn]
  change n = stemDegree K (n • (1 : StableStem OneGroup))
  rw [map_zsmul, map_one, smul_eq_mul, mul_one]

section Rep

variable {G : Type} [Group G] {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [FiniteDimensional ℂ U] [DistribMulAction G U] [SMulCommClass G ℂ U]

/-- The self-map of `S^U` of a self-map of `S^U ∧ S⁰`, `S⁰ = pt⁺`. -/
def ofSmashZeroSphere (F : PointedEquivariantMap G (RepSuspension G U (ZeroSphere.fix.{0} G))
    (RepSuspension G U (ZeroSphere.fix.{0} G)) Smash.base Smash.base) : SphereSelfMap G U :=
  ofSmashZero ((repSmashMap _ _ U (zeroSphereToSphere.{0} G)).comp
    (F.comp (repSmashMap _ _ U (sphereToZeroSphere.{0} G))))

omit [NormedSpace ℂ U] [FiniteDimensional ℂ U] [SMulCommClass G ℂ U] in
/-- The value of `TopComb.ofSmashZeroSphere`. -/
theorem ofSmashZeroSphere_apply {F : PointedEquivariantMap G
    (RepSuspension G U (ZeroSphere.fix.{0} G)) (RepSuspension G U (ZeroSphere.fix.{0} G)) Smash.base
      Smash.base} {u w : OnePoint U}
    (h : F.1 (Smash.mk u (Sum.inl PUnit.unit)) = Smash.mk w (Sum.inl PUnit.unit)) :
    (ofSmashZeroSphere F).1 u = w := by
  change smashZeroOut.1 ((repSmashMap _ _ U (zeroSphereToSphere.{0} G)).1
    (F.1 (Smash.mk u (Sum.inl PUnit.unit)))) = w
  rw [h]
  rfl

/-- The element of the ring `ω₀ᴳ` of a self-map of `S^U ∧ S⁰`. -/
theorem zeroStemEquiv_stableClass_mk (F : PointedEquivariantMap G
    (RepSuspension G U (ZeroSphere.fix.{0} G)) (RepSuspension G U (ZeroSphere.fix.{0} G)) Smash.base
      Smash.base) :
    zeroStemEquiv G (stableClass (.mk F)) = stemClass (ofSmashZeroSphere F) := by
  rw [zeroStemEquiv_apply, StableClasses.map_stableClass_of, repClassesMap_mk, stemClass,
    smashZeroClass, ofSmashZeroSphere, smashZeroMap_ofSmashZero]

end Rep

/-! ### The degree of a representative -/

section Degree

variable {G : Type} [Group G] {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction G X]
  [ContinuousConstSMul G X] {H : Subgroup G}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V]

/-- The self-map `f` of `S^{V^H}` is **the part over** `C ⊆ X^H` of the pointed `G`-map
`F : S^V ∧ S⁰ → S^V ∧ X⁺`: `f(v) = w` if `F(v) = w ∧ x` with `x ∈ C`, and `f(v) = ∞` if `x ∉ C` or
if `F(v)` is the base point. -/
def IsClopenPart (C : Set (FixedCopy H X))
    (F : PointedEquivariantMap G (RepSuspension G V (ZeroSphere.fix.{0} G))
      (RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := X))) Smash.base Smash.base)
    (f : C(OnePoint (repFixed V H), OnePoint (repFixed V H))) : Prop :=
  ∀ v : OnePoint (repFixed V H),
    F.1 (Smash.mk (v.map Subtype.val) (Sum.inl PUnit.unit)) = Smash.base ∧ f v = ∞ ∨
      ∃ (w : OnePoint (repFixed V H)) (x : FixedCopy H X),
        F.1 (Smash.mk (v.map Subtype.val) (Sum.inl PUnit.unit)) =
          Smash.mk (w.map Subtype.val) (Sum.inl x.1) ∧ (x ∈ C → f v = w) ∧ (x ∉ C → f v = ∞)

/-- **The degree of a representative**: the part `f` over `C` of a pointed `G`-map
`F : S^V ∧ S⁰ → S^V ∧ X⁺` exists for `V^H ≠ 0`, and its degree is `d_{H,C}` of the class of `F`. -/
theorem exists_isClopenPart (hV : 0 < finrank ℝ (repFixed V H))
    {C : Set (FixedCopy H X)} (hC : IsClopen C)
    (F : PointedEquivariantMap G (RepSuspension G V (ZeroSphere.fix.{0} G))
      (RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := X))) Smash.base Smash.base) :
    ∃ f : C(OnePoint (repFixed V H), OnePoint (repFixed V H)), IsClopenPart C F f ∧
      componentDegree hC (stableClass (.mk F)) = selfMapDegree (finrank ℝ (repFixed V H)) f := by
  classical
  obtain ⟨M, ι, hι⟩ := exists_fixedRep (oneGroup_surjective (H := H)) V
  obtain ⟨f₀, hf₀⟩ := IsFixedMap.exists (hy₀' := AddBasepoint.smul_base (G := OneGroup)
    (Z := FixedCopy H X)) (ht₀' := ZeroSphere.fix.{0} OneGroup) (oneGroup_surjective (H := H))
      (zeroSphereModel H) (fixedCopyModel H X) hι (resMap H F)
  simp only [componentDegree_eq, StableClasses.res_stableClass, resRep_mk,
    StableClasses.fixedPoints_stableClass _ hf₀, StableClasses.map_stableClass_of,
    repClassesMap_mk, unitDegree_eq_stemDegree ⊤, zeroStemEquiv_stableClass_mk]
  let l : repFixed M.Space (⊤ : Subgroup OneGroup) →ₗ[ℝ] repFixed V H :=
    ((ι.restrictScalars ℝ).comp (repFixed M.Space ⊤).subtype).codRestrict _ fun u h hh ↦
      (hι.map_smul ⟨h, hh⟩ u.1).symm.trans (congrArg ι (one_smul OneGroup u.1))
  have hl : Function.Bijective l := by
    refine ⟨fun a b h ↦ Subtype.ext (hι.injective (congrArg Subtype.val h)), fun v ↦ ?_⟩
    obtain ⟨u, hu⟩ := hι.exists_eq v.1 fun k _ ↦ v.2 k k.2
    exact ⟨⟨u, fun g _ ↦ one_smul OneGroup u⟩, Subtype.ext hu⟩
  let L := LinearEquiv.ofBijective l hl
  have hfin : finrank ℝ (repFixed M.Space (⊤ : Subgroup OneGroup)) = finrank ℝ (repFixed V H) :=
    L.finrank_eq
  simp only [stemDegree_stemClass (hfin.symm ▸ hV), sphereFixedDegree, hfin]
  let e : MulAction.fixedPoints (⊤ : Subgroup OneGroup) (OnePoint M.Space) ≃ₜ
      OnePoint (repFixed V H) :=
    (onePointFixedHomeomorph ⊤).symm.trans L.toContinuousLinearEquiv.toHomeomorph.onePointCongr
  have hj : Function.Injective (OnePoint.map (Subtype.val : repFixed V H → V)) :=
    Option.map_injective Subtype.val_injective
  have he (y : MulAction.fixedPoints (⊤ : Subgroup OneGroup) (OnePoint M.Space)) :
      (e y).map Subtype.val = y.1.map ι := by
    obtain ⟨y, rfl⟩ := (onePointFixedHomeomorph (⊤ : Subgroup OneGroup)).surjective y
    refine (congrArg (fun t ↦ OnePoint.map Subtype.val
      (L.toContinuousLinearEquiv.toHomeomorph.onePointCongr t))
        ((onePointFixedHomeomorph (⊤ : Subgroup OneGroup)).symm_apply_apply y)).trans ?_
    cases y with
    | infty => rfl
    | coe y => rfl
  set γ := (plusToPoint (FixedCopy H X)).comp (AddBasepoint.cut C hC (fixedCopy_smul_mem_iff C))
  set q := ofSmashZeroSphere ((repSmashMap (AddBasepoint.smul_base (G := OneGroup)
    (Z := FixedCopy H X)) (ZeroSphere.fix.{0} OneGroup) M.Space γ).comp f₀)
  refine ⟨(e : C(_, _)).comp ((q.gMap.fixed ⊤).comp (e.symm : C(_, _))), fun v ↦ ?_,
    selfMapDegree_eq_of_semiconj e fun z ↦ congrArg (fun t ↦ e (q.gMap.fixed ⊤ t))
      (e.symm_apply_apply z).symm⟩
  obtain ⟨z, rfl⟩ := e.surjective v
  have hval : ((e : C(_, _)).comp ((q.gMap.fixed ⊤).comp (e.symm : C(_, _)))) (e z) =
      e (q.gMap.fixed ⊤ z) := congrArg (fun t ↦ e (q.gMap.fixed ⊤ t)) (e.symm_apply_apply z)
  rw [hval]
  have h1 := hf₀ (Smash.mk z.1 (Sum.inl PUnit.unit))
  have h3 : (hι.susp (AddBasepoint.smul_base (G := OneGroup)) (resFix H AddBasepoint.smul_base)
      (fixedCopyModel H X)).toMap (f₀.1 (Smash.mk z.1 (Sum.inl PUnit.unit))) =
        (toRes H (AddBasepoint.smul_base (G := G) (Z := X)) V).1
          (F.1 (Smash.mk ((e z).map Subtype.val) (Sum.inl PUnit.unit))) := by
    rw [he z]
    exact h1
  have hq {w : OnePoint M.Space} (h : (repSmashMap (AddBasepoint.smul_base (G := OneGroup)
      (Z := FixedCopy H X)) (ZeroSphere.fix.{0} OneGroup) M.Space γ).1
        (f₀.1 (Smash.mk z.1 (Sum.inl PUnit.unit))) = Smash.mk w (Sum.inl PUnit.unit)) :
      q.1 z.1 = w := ofSmashZeroSphere_apply h
  generalize f₀.1 (Smash.mk z.1 (Sum.inl PUnit.unit)) = p at h3 hq
  have h4 := congrArg (ofRes H (AddBasepoint.smul_base (G := G) (Z := X)) V).1 h3
  rw [ofRes_toRes] at h4
  have hw {w : OnePoint M.Space} (h : q.1 z.1 = w)
      (hw : w ∈ MulAction.fixedPoints (⊤ : Subgroup OneGroup) (OnePoint M.Space)) :
      q.gMap.fixed ⊤ z = ⟨w, hw⟩ := Subtype.ext h
  have hinf : e ⟨∞, fun _ ↦ rfl⟩ = ∞ := hj ((he _).trans rfl)
  induction p using Smash.mk_induction with
  | h w₀ y =>
    rcases y with x | ⟨⟨⟩⟩
    · let w : MulAction.fixedPoints (⊤ : Subgroup OneGroup) (OnePoint M.Space) :=
        ⟨w₀, fun _ ↦ one_smul OneGroup w₀⟩
      refine .inr ⟨e w, x, h4.symm.trans (by rw [he w]; rfl),
        fun hx ↦ congrArg e (hw (hq ?_) w.2), fun hx ↦
          (congrArg e (hw (hq ?_) fun _ ↦ rfl)).trans hinf⟩
      · exact congrArg (fun t ↦ Smash.mk w₀ ((plusToPoint (FixedCopy H X)).1 t))
          (AddBasepoint.cut_of_mem hC (fixedCopy_smul_mem_iff C) hx)
      · refine Eq.trans ?_ ((Smash.mk_right w₀).trans (Smash.mk_left _).symm)
        exact congrArg (fun t ↦ Smash.mk w₀ ((plusToPoint (FixedCopy H X)).1 t))
          (AddBasepoint.cut_of_notMem hC (fixedCopy_smul_mem_iff C) hx)
    · refine .inl ⟨h4.symm.trans (Smash.mk_right (OnePoint.map ι w₀)),
        (congrArg e (hw (hq ?_) fun _ ↦ rfl)).trans hinf⟩
      rw [Smash.mk_right, Smash.mk_left]
      exact (repSmashMap _ _ _ γ).2

omit [TopologicalSpace X] [T2Space X] [ContinuousConstSMul G X] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
/-- If `v ∧ x` is the base point of `S^V ∧ X⁺` for a point `x ∈ X`, then `v = ∞`. -/
theorem eq_infty_of_mk_inl_eq_base {v : OnePoint V} {x : X}
    (h : (Smash.mk v (Sum.inl x) : RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := X))) =
      Smash.base) : v = ∞ := by
  rcases mem_wedgeSubMulAction.1 (Collapse.mk_eq_pt_iff.1 h) with h | h
  · exact h
  · exact absurd h Sum.inl_ne_inr

omit [TopologicalSpace X] [T2Space X] [ContinuousConstSMul G X] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
/-- Equal points `v ∧ x` and `v' ∧ x'` of `S^V ∧ X⁺` with `x, x' ∈ X` are the base point or have
equal components. -/
theorem mk_inl_eq_mk_inl {v v' : OnePoint V} {x x' : X}
    (h : (Smash.mk v (Sum.inl x) : RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := X))) =
      Smash.mk v' (Sum.inl x')) : v = ∞ ∧ v' = ∞ ∨ v = v' ∧ x = x' := by
  by_cases h1 : (v, (Sum.inl x : AddBasepoint X)) ∈
      wedgeSubMulAction (onePoint_smul_infty (G := G)) (AddBasepoint.smul_base (G := G))
  · have h2 := Collapse.mk_of_mem h1
    exact .inl ⟨eq_infty_of_mk_inl_eq_base h2, eq_infty_of_mk_inl_eq_base (h.symm.trans h2)⟩
  · have h3 := (Collapse.mk_eq_mk_iff h1).1 h
    exact .inr ⟨congrArg Prod.fst h3, Sum.inl_injective (congrArg Prod.snd h3)⟩

omit [FiniteDimensional ℂ V] [T2Space X] [ContinuousConstSMul G X] in
/-- The part of `F` over `C` is determined by `F`. -/
theorem IsClopenPart.unique {C : Set (FixedCopy H X)}
    {F : PointedEquivariantMap G (RepSuspension G V (ZeroSphere.fix.{0} G))
      (RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := X))) Smash.base Smash.base}
    {f f' : C(OnePoint (repFixed V H), OnePoint (repFixed V H))} (hf : IsClopenPart C F f)
    (hf' : IsClopenPart C F f') : f = f' := by
  have hj : Function.Injective (OnePoint.map (Subtype.val : repFixed V H → V)) :=
    Option.map_injective Subtype.val_injective
  have key {v w : OnePoint (repFixed V H)} {x : FixedCopy H X}
      {g : C(OnePoint (repFixed V H), OnePoint (repFixed V H))}
      (h1 : (Smash.mk (w.map Subtype.val) (Sum.inl x.1) : RepSuspension G V
        (AddBasepoint.smul_base (G := G) (Z := X))) = Smash.base)
      (h2 : x ∈ C → g v = w) (h3 : x ∉ C → g v = ∞) : g v = ∞ := by
    by_cases hx : x ∈ C
    · exact (h2 hx).trans (hj (eq_infty_of_mk_inl_eq_base h1))
    · exact h3 hx
  refine ContinuousMap.ext fun v ↦ ?_
  rcases hf v with ⟨h, e⟩ | ⟨w, x, h, h1, h2⟩ <;>
    rcases hf' v with ⟨h', e'⟩ | ⟨w', x', h', h1', h2'⟩
  · rw [e, e']
  · rw [e, key (h'.symm.trans h) h1' h2']
  · rw [e', key (h.symm.trans h') h1 h2]
  · rcases mk_inl_eq_mk_inl (h.symm.trans h') with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [key (by rw [h3]; exact Smash.mk_left _) h1 h2,
        key (by rw [h4]; exact Smash.mk_left _) h1' h2']
    · obtain rfl := hj h3
      obtain rfl : x = x' := Subtype.ext h4
      by_cases hx : x ∈ C
      · rw [h1 hx, h1' hx]
      · rw [h2 hx, h2' hx]

/-- **The degree of a representative**: if `V^H ≠ 0` and `f` is the part over `C` of the pointed
`G`-map `F : S^V ∧ S⁰ → S^V ∧ X⁺`, then `d_{H,C}` of the class of `F` is the degree of `f`. -/
theorem IsClopenPart.componentDegree_eq (hV : 0 < finrank ℝ (repFixed V H))
    {C : Set (FixedCopy H X)} (hC : IsClopen C)
    {F : PointedEquivariantMap G (RepSuspension G V (ZeroSphere.fix.{0} G))
      (RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := X))) Smash.base Smash.base}
    {f : C(OnePoint (repFixed V H), OnePoint (repFixed V H))} (hf : IsClopenPart C F f) :
    componentDegree hC (stableClass (.mk F)) = selfMapDegree (finrank ℝ (repFixed V H)) f := by
  obtain ⟨f', hf', h⟩ := exists_isClopenPart hV hC F
  rw [h, hf'.unique hf]

end Degree

end TopComb
