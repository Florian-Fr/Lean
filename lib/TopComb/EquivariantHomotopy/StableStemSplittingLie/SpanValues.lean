module

public import TopComb.EquivariantHomotopy.StableStemSplittingLie.FibreValues
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.RetractSpans

/-!
# Compositions in the induction category and values of stable maps

Let `G` be a compact Lie group and `H`, `K` closed subgroups.

* `TopComb.RetractClassGroupOver.sliceEquiv_spanComp_orbit`: for a closed subgroup `M` of `H`, a
  point `x ∈ (G/K)^M` and a compact `G`-ENR `W → G/K × Y` the isomorphism
  `U(G; G/H × Y) ≅ U(H; Y)` maps the composite of the morphism of `H/M → G/K`, `hM ↦ h x`, with the
  class of `W` to the class of `H ×_M W_x → Y`, where `W_x` is the fibre over `x`.
* `TopComb.LiePlusClasses.resHomSubgroup_comp_toLieClasses`: the same formula for the composition of
  stable maps.
* `TopComb.LiePlusClasses.resHomSubgroup_comp_sliceEquiv`: the comparison of the two compositions.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(8.14), Exercise 3, p. 278.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

namespace TopComb

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
  {H K : Subgroup G} [CompactSpace H] [hHL : Fact (TopologicalGroup.IsFiniteDimRealLieGroup H)]
  [CompactSpace K] [hKL : Fact (TopologicalGroup.IsFiniteDimRealLieGroup K)]
  {M : Subgroup H} [CompactSpace M] [hML : Fact (TopologicalGroup.IsFiniteDimRealLieGroup M)]
  {Y : GSpaceCat.{0} G}

/-- The compact `H`-ENR `H ×_M W_x → Y`, `[h, w] ↦ h r(w)`, for a compact `G`-ENR
`(p, r) : W → G/K × Y` and the fibre `W_x = p⁻¹(x)` over a point `x ∈ (G/K)^M`. -/
def CompactGENROver.inducedFibre (hK : IsClosed (K : Set G)) (hM : IsClosed (M : Set H))
    (W : CompactGENROver (orbitProduct K Y)) (x : G ⧸ K) (hx : ∀ m : M, m • x = x) :
    CompactGENROver (GSpaceCat.res (subgroupInclusionHom H) Y) :=
  CompactGENROver.comp (CompactGENROver.induce (H := M) hM
    (X := GSpaceCat.res (subgroupInclusionHom M) (GSpaceCat.res (subgroupInclusionHom H) Y))
      (W.fibre (LiePlusClasses.subgroupInclusionHom₂ M) hK x hx))
        (GSpaceCat.inducedAction (GSpaceCat.res (subgroupInclusionHom H) Y) M)

namespace RetractClassGroupOver

omit [CompactSpace H] hHL in
/-- The composition with a fixed class as a homomorphism. -/
def spanCompLeft (hK : IsClosed (K : Set G)) [T2Space (cosetSpace H)] [CompactSpace Y] [T2Space Y]
    (v : RetractClassGroupOver (orbitProduct K Y)) :
    RetractClassGroupOver (orbitProduct H (cosetSpace K)) →+
      RetractClassGroupOver (orbitProduct H Y) :=
  AddMonoidHom.mk' (fun u ↦ spanComp hK u v) fun u u' ↦ add_spanComp hK u u' v

omit [CompactSpace H] hHL in
theorem spanCompLeft_apply (hK : IsClosed (K : Set G)) [T2Space (cosetSpace H)] [CompactSpace Y]
    [T2Space Y] (v : RetractClassGroupOver (orbitProduct K Y))
    (u : RetractClassGroupOver (orbitProduct H (cosetSpace K))) :
    spanCompLeft hK v u = spanComp hK u v := by
  rw [spanCompLeft, AddMonoidHom.mk'_apply]

/-- **Composites with the morphism of a point**: for a closed subgroup `M` of `H`, a point
`x ∈ (G/K)^M` and a compact `G`-ENR `W → G/K × Y` the isomorphism `U(G; G/H × Y) ≅ U(H; Y)` maps the
composite of the class of `G ×_H H/M → G/H × G/K`, `[g, hM] ↦ (gH, g h x)`, and the class of `W` to
the class of `H ×_M W_x → Y`. -/
theorem sliceEquiv_spanComp_orbit [CompactSpace Y] [T2Space Y] [T2Space (cosetSpace H)]
    (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) (hM : IsClosed (M : Set H))
    {x : G ⧸ K} (hx : x ∈ fixedSet M (G ⧸ K)) (W : CompactGENROver (orbitProduct K Y)) :
    sliceEquiv Y hH (spanComp hK (orbitInduction (cosetSpace K) hH (of (.orbit hHL.out hM
      (X := GSpaceCat.res (subgroupInclusionHom H) (cosetSpace K)) hx))) (of W)) =
        of (W.inducedFibre hK hM x fun m ↦ hx m.1 m.2) := by
  let O : CompactGENROver (GSpaceCat.res (subgroupInclusionHom H) (cosetSpace K)) :=
    .orbit hHL.out hM hx
  let A := (O.induce hH).comp (shearMap H (cosetSpace K))
  let P := A.spanPullback hK W
  let F := P.fibre (subgroupInclusionHom H) hH ((1 : G) : G ⧸ H) smul_unitCoset
  have hF : sliceEquiv Y hH (spanComp hK (orbitInduction (cosetSpace K) hH (of O)) (of W)) =
      of F := by
    rw [orbitInduction_of hH O]
    refine (congrArg (sliceEquiv Y hH) (spanComp_of hK A W)).trans ?_
    exact sliceEquiv_of hH P
  refine hF.trans (Eq.symm ?_)
  have := W.isGENR.continuousSMul
  let R := W.inducedFibre hK hM x fun m ↦ hx m.1 m.2
  let B := W.fibre (LiePlusClasses.subgroupInclusionHom₂ M) hK x fun m ↦ hx m.1 m.2
  let i : C(B.space, W.space) := fibreInclusion _ _ _ fun m ↦ hx m.1 m.2
  have hi (w : B.space) : (W.map.toFun (i w)).1 = x := w.2
  have hW (g : G) (w : W.space) : (W.map.toFun (g • w)).1 = g • (W.map.toFun w).1 :=
    (congrArg Prod.fst (W.map.map_smul g w) :)
  have hA (g h : G) (hh : h ∈ H) : A.map.toFun (TwistedProduct.mk g (((⟨h, hh⟩ : H) : H ⧸ M))) =
      ((g : G ⧸ H), g • h • x) := by
    refine (congrArg (shearMap H (cosetSpace K)).toFun (GSpaceCat.induceHom_mk (cosetHom hx) g
      ((⟨h, hh⟩ : H) : H ⧸ M))).trans ?_
    exact shearMap_mk g _
  let t (q : H ⧸ M) : A.space := TwistedProduct.mk (1 : G) q
  have ht : Continuous t := (TwistedProduct.isOpenQuotientMap_mk'
    (H := H) (A := cosetSpace M)).continuous.comp (continuous_const.prodMk continuous_id)
  have hts (h : H) (q : H ⧸ M) : (h : G) • t q = t (h • q) := by
    refine (TwistedProduct.smul_mk (h : G) (1 : G) q).trans ?_
    exact (TwistedProduct.mk_eq_mk_iff.2 ⟨h, by rw [mul_one, one_mul], rfl⟩).symm
  have hti {q q' : H ⧸ M} (h : t q = t q') : q = q' := by
    obtain ⟨k, hk, h'⟩ := TwistedProduct.mk_eq_mk_iff.1 h
    have hk' : k = 1 := Subtype.ext ((one_mul (k : G)).symm.trans hk.symm)
    rw [hk'] at h'
    exact Eq.trans h' (one_smul H q')
  have h1 (h : H) (w : B.space) : (A.map.toFun (t (h : H ⧸ M))).2 =
      (W.map.toFun ((h : G) • i w)).1 := by
    rw [hW, hi]
    exact (congrArg Prod.snd (hA 1 h h.2)).trans (one_smul G _)
  have h2 (h : H) : (A.map.toFun (t (h : H ⧸ M))).1 = ((1 : G) : G ⧸ H) :=
    congrArg Prod.fst (hA 1 h h.2)
  let E (h : H) (w : B.space) : F.space := ⟨⟨(t (h : H ⧸ M), (h : G) • i w), h1 h w⟩, h2 h⟩
  have hE (h : H) (m : M) (w : B.space) : E (h * m) w = E h (m • w) :=
    Subtype.ext (Subtype.ext (Prod.ext (congrArg t (coe_mul_subgroup h m))
      (mul_smul (h : G) ((m : H) : G) (i w))))
  have hc : Continuous fun p : H × B.space ↦ E p.1 p.2 := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
    · exact ht.comp (continuous_quotient_mk'.comp continuous_fst)
    · exact (continuous_subtype_val.comp continuous_fst).smul (i.continuous.comp continuous_snd)
  have hg (h h' : H) (w : B.space) : E (h * h') w = h • E h' w :=
    Subtype.ext (Subtype.ext (Prod.ext (hts h (h' : H ⧸ M)).symm
      (mul_smul (h : G) (h' : G) (i w))))
  let e : R.space ⟶ F.space := inducedLift E hE hc hg
  have he (h : H) (w : B.space) : e.toFun (TwistedProduct.mk h w) = E h w :=
    inducedLift_mk hE hc hg h w
  refine of_eq_of_bijective (Z := R) (W := F) e ⟨fun a b h ↦ ?_, fun p ↦ ?_⟩ fun a ↦ ?_
  · obtain ⟨g, w, rfl⟩ := TwistedProduct.mk_surjective a
    obtain ⟨g', w', rfl⟩ := TwistedProduct.mk_surjective b
    replace h := (he g w).symm.trans (h.trans (he g' w'))
    have h3 : (g : H ⧸ M) = g' := hti (congrArg (fun p ↦ p.1.1.1) h)
    have h4 : (g : G) • i w = (g' : G) • i w' := congrArg (fun p ↦ p.1.1.2) h
    refine TwistedProduct.mk_eq_mk_iff.2 ⟨⟨g⁻¹ * g', QuotientGroup.eq.1 h3⟩, by simp,
      Subtype.ext ?_⟩
    change i w = ((g : G)⁻¹ * (g' : G)) • i w'
    rw [mul_smul, ← h4, inv_smul_smul]
  · obtain ⟨⟨⟨u, w⟩, hu⟩, hq⟩ := p
    obtain ⟨g, q, rfl⟩ := TwistedProduct.mk_surjective u
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    have hq' : (g : G ⧸ H) = ((1 : G) : G ⧸ H) :=
      (congrArg Prod.fst (hA g h h.2)).symm.trans hq
    have hgH : g ∈ H := by
      have := QuotientGroup.eq.1 hq'
      rwa [mul_one, inv_mem_iff] at this
    let k : H := ⟨g, hgH⟩ * h
    have hu' : (W.map.toFun w).1 = (k : G) • x :=
      hu.symm.trans ((congrArg Prod.snd (hA g h h.2)).trans (mul_smul g (h : G) x).symm)
    have hw : (W.map.toFun ((k : G)⁻¹ • w)).1 = x := by rw [hW, hu', inv_smul_smul]
    refine ⟨TwistedProduct.mk k (⟨(k : G)⁻¹ • w, hw⟩ : B.space), (he _ _).trans ?_⟩
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ (smul_inv_smul (k : G) w)))
    refine (hts ⟨g, hgH⟩ (h : H ⧸ M)).symm.trans ?_
    exact (TwistedProduct.smul_mk g (1 : G) (h : H ⧸ M)).trans
      (congrArg (fun a ↦ TwistedProduct.mk a (h : H ⧸ M)) (mul_one g))
  · obtain ⟨h, w, rfl⟩ := TwistedProduct.mk_surjective a
    refine (congrArg F.map.toFun (he h w)).trans ?_
    refine (congrArg Prod.snd (W.map.map_smul (h : G) (i w))).trans (Eq.symm ?_)
    refine (congrArg (GSpaceCat.inducedAction (GSpaceCat.res (subgroupInclusionHom H) Y) M).toFun
      (GSpaceCat.induceHom_mk B.map h w)).trans ?_
    exact GSpaceCat.inducedAction_mk h _

end RetractClassGroupOver

namespace LiePlusClasses

open AdmissibleReps StableClassesOver RetractClassGroupOver

omit [CompactSpace H] hHL in
/-- The transfer and the composition with a stable map. -/
theorem lieTransfer_comp {X X' : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X'] (hH : IsClosed (H : Set G))
    (z : StableClassesOver (continuous G) (AddBasepoint.smul_base (G := G) (Z := X))
      (AddBasepoint.smul_base (G := G) (Z := X'))) (w : LiePlusClasses H X) :
    lieTransfer (X := X') H hH ((resHomSubgroup H z : StableClassesOver (continuous H)
      (AddBasepoint.smul_base (G := H) (Z := X)) (AddBasepoint.smul_base (G := H) (Z := X'))) ⊚ₛ
        w) =
        z ⊚ₛ lieTransfer (X := X) H hH w :=
  let K := SubgroupSpace.mk H hH
  let D := OrbitTangentData.some K
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hH.isCompact
  StableClassesOver.orbitTransferLie_comp (H := K.toSubgroup) (hH := K.isClosed_toSubgroup)
    (hx₀ := ZeroSphere.fix.{0} G) (hy₀ := AddBasepoint.smul_base (G := G) (Z := X))
      (hz₀ := AddBasepoint.smul_base (G := G) (Z := X')) D.norm_smul D.map_smul z w

/-- **Composites with the element of a point**: let `b = (p, r) : Z → G/K × Y` be a compact `G`-ENR
and `z ∈ ω₀ᴳ((G/K)⁺; Y⁺)` a stable map whose value at `eK` is the image of the class of
`p⁻¹(eK) → Y`. For closed subgroups `M ⊆ H ⊆ G` and `x ∈ (G/K)^M` the composite of the restriction
of `z` to `H` with the element of `H/M → G/K`, `hM ↦ h x`, is the image of the class of
`H ×_M p⁻¹(x) → Y`. -/
theorem resHomSubgroup_comp_toLieClasses [T2Space Y] (hY : HasOpenFixedComponents G Y)
    (hK : IsClosed (K : Set G)) (hH : IsClosed (H : Set G)) (hM : IsClosed (M : Set H))
    (b : CompactGENROver (orbitProduct K Y))
    (z : StableClassesOver (continuous G) (AddBasepoint.smul_base (G := G) (Z := G ⧸ K))
      (AddBasepoint.smul_base (G := G) (Z := Y)))
    (hz : evaluation K ((1 : G) : G ⧸ K) smul_unitCoset z =
      toLieClasses (GSpaceCat.res (subgroupInclusionHom K) Y)
        (of (b.fibre (subgroupInclusionHom K) hK _ smul_unitCoset)))
    {x : G ⧸ K} (hx : x ∈ fixedSet M (G ⧸ K)) :
    (resHomSubgroup H z : StableClassesOver (continuous H) (AddBasepoint.smul_base (G := H)
      (Z := G ⧸ K)) (AddBasepoint.smul_base (G := H) (Z := Y))) ⊚ₛ
        toLieClasses (GSpaceCat.res (subgroupInclusionHom H) (cosetSpace K))
          (of (.orbit hHL.out hM (X := GSpaceCat.res (subgroupInclusionHom H) (cosetSpace K)) hx)) =
      toLieClasses (GSpaceCat.res (subgroupInclusionHom H) Y)
        (of (b.inducedFibre hK hM x fun m ↦ hx m.1 m.2)) := by
  let z' : StableClassesOver (continuous H) (AddBasepoint.smul_base (G := H) (Z := G ⧸ K))
    (AddBasepoint.smul_base (G := H) (Z := Y)) := resHomSubgroup H z
  have h1 := toLieClasses_of_orbit
    (X := GSpaceCat.res (subgroupInclusionHom H) (cosetSpace K)) hM hx
  refine (congrArg (z' ⊚ₛ ·) h1).trans ?_
  refine (lieTransfer_comp (X := G ⧸ K) (X' := Y) hM z' _).symm.trans ?_
  refine (congrArg (lieTransfer (X := Y) M hM) (evaluation_eq_toLieClasses_fibre hY hK hH hM b z
    hz x fun m ↦ hx m.1 m.2)).trans ?_
  have : T2Space (GSpaceCat.res (subgroupInclusionHom H) Y) := inferInstanceAs (T2Space Y)
  exact lieTransfer_toLieClasses (X := GSpaceCat.res (subgroupInclusionHom H) Y)
    (hY.subgroup H) hM _

/-- **The composition in the induction category and the composition of stable maps**: let
`z ∈ ω₀ᴳ((G/K)⁺; Y⁺)` be a stable map whose value at `eK` is the image of `b ∈ U(G; G/K × Y)` under
`U(G; G/K × Y) ≅ U(K; Y) → ω₀ᴷ(Y⁺)`. Then for `a ∈ U(G; G/H × G/K)` the composite of the restriction
of `z` to `H` with the image of `a` in `ω₀ᴴ((G/K)⁺)` is the image of the composite of `a` and `b`
in `ω₀ᴴ(Y⁺)`. -/
theorem resHomSubgroup_comp_sliceEquiv [CompactSpace Y] [T2Space Y] [T2Space (cosetSpace H)]
    [CompactSpace (cosetSpace K)] [T2Space (cosetSpace K)]
    (hY : HasOpenFixedComponents G Y) (hK : IsClosed (K : Set G)) (hH : IsClosed (H : Set G))
    (z : StableClassesOver (continuous G) (AddBasepoint.smul_base (G := G) (Z := G ⧸ K))
      (AddBasepoint.smul_base (G := G) (Z := Y)))
    (a : RetractClassGroupOver (orbitProduct H (cosetSpace K)))
    (b : RetractClassGroupOver (orbitProduct K Y))
    (hz : evaluation K ((1 : G) : G ⧸ K) smul_unitCoset z =
      toLieClasses (GSpaceCat.res (subgroupInclusionHom K) Y) (sliceEquiv Y hK b)) :
    (resHomSubgroup H z : StableClassesOver (continuous H) (AddBasepoint.smul_base (G := H)
      (Z := G ⧸ K)) (AddBasepoint.smul_base (G := H) (Z := Y))) ⊚ₛ
        toLieClasses (GSpaceCat.res (subgroupInclusionHom H) (cosetSpace K))
          (sliceEquiv (cosetSpace K) hH a) =
      toLieClasses (GSpaceCat.res (subgroupInclusionHom H) Y)
        (sliceEquiv Y hH (spanComp hK a b)) := by
  obtain ⟨W, rfl⟩ := of_surjective b
  replace hz := hz.trans (congrArg (toLieClasses _) (sliceEquiv_of hK W))
  let X' := GSpaceCat.res (subgroupInclusionHom H) (cosetSpace K)
  let z' : StableClassesOver (continuous H) (AddBasepoint.smul_base (G := H) (Z := G ⧸ K))
    (AddBasepoint.smul_base (G := H) (Z := Y)) := resHomSubgroup H z
  obtain ⟨u, rfl⟩ := (sliceEquiv (cosetSpace K) hH).symm.surjective a
  rw [AddEquiv.apply_symm_apply]
  let T : RetractClassGroupOver X' →+ LiePlusClasses H Y :=
    (compHom z').comp (toLieClasses X')
  let R : RetractClassGroupOver X' →+ LiePlusClasses H Y :=
    (toLieClasses (GSpaceCat.res (subgroupInclusionHom H) Y)).comp
      ((sliceEquiv Y hH).toAddMonoidHom.comp ((spanCompLeft hK (of W)).comp
        (orbitInduction (cosetSpace K) hH)))
  have hT (u : RetractClassGroupOver X') : T u = z' ⊚ₛ toLieClasses X' u :=
    AddMonoidHom.comp_apply _ _ _
  have hR (u : RetractClassGroupOver X') : R u = toLieClasses _ (sliceEquiv Y hH (spanComp hK
    (orbitInduction (cosetSpace K) hH u) (of W))) :=
    (AddMonoidHom.comp_apply _ _ _).trans (congrArg (toLieClasses _) ((AddMonoidHom.comp_apply _ _
      _).trans (congrArg (sliceEquiv Y hH) ((AddMonoidHom.comp_apply _ _ _).trans
        (spanCompLeft_apply hK _ _)))))
  have h : T.toIntLinearMap = R.toIntLinearMap := by
    refine (basis X').ext fun c ↦ ?_
    obtain ⟨M, hM, x, hx, rfl⟩ := c.exists_eq_ofPoint
    have : CompactSpace M := isCompact_iff_compactSpace.1 hM.isCompact
    have : Fact (TopologicalGroup.IsFiniteDimRealLieGroup M) :=
      ⟨isFiniteDimRealLieGroup_subgroup_of_isClosed hHL.out _ hM⟩
    rw [basis_apply, ← of_orbit hM hx]
    refine (hT _).trans (Eq.trans ?_ (hR _).symm)
    have h1 := resHomSubgroup_comp_toLieClasses hY hK hH hM W z hz (x := x) hx
    have h2 := sliceEquiv_spanComp_orbit hH hK hM (x := x) hx W
    rw [h2]
    exact h1
  exact (hT u).symm.trans ((DFunLike.congr_fun h u).trans (hR u))

end LiePlusClasses

end TopComb
