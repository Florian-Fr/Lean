module

public import TopComb.EquivariantHomotopy.StableStemSplittingLie.RepresentativeDegrees
public import TopComb.EquivariantHomotopy.WirthmullerLie.IndexNeighbourhoods

/-!
# Index maps over a space

Let `G` be a group, `φ : Y → X` a `G`-map from a compact `G`-space `Y` to a Hausdorff `G`-space `X`
and `U` a representation of `G`. A pointed `G`-map `F : S^U ∧ S⁰ → S^U ∧ X⁺` is an index map of `φ`
(`TopComb.IsIndexMap`) if `Y` is embedded in `U` as an equivariant retract, by `r`, of an open
subset, if `F(u) = f(u) ∧ φ(r u)` near `Y`, where the `S^U`-component `f` of `F` has its zeros in
`Y`, and if the segments from `f(u)` to `u - r(u)` do not contain `0` for `u ∉ Y` near `Y`. For
`X = Y` and `φ = id` this is the form of the index in T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, p. 157, before the projection `Y⁺ → S⁰`.

* `TopComb.IsIndexMap.componentDegree_eq`: the degree `d_{H,C}` of an index map of `φ`, for an open
  and closed subset `C` of `X^H`, is the Euler characteristic of `{y ∈ Y^H | φ(y) ∈ C}`. For `X` a
  point this is the formula `deg f^H = χ(Y^H)` of p. 157.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti unitInterval

namespace TopComb

open PairHomology

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {Y : Type} [TopologicalSpace Y] [MulAction G Y]
  {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  [DistribMulAction G U]

/-- **An index map** of `φ : Y → X`: a pointed `G`-map `F : S^U ∧ S⁰ → S^U ∧ X⁺` for which there are
an equivariant embedding `j : Y → U`, a pointed `G`-map `f : S^U → S^U` with an index neighbourhood
of `j(Y)`, with the retraction `r`, such that `f` is the `S^U`-component of `F` and
`F(u) = f(u) ∧ φ(y)` for the points `u` of the neighbourhood with `r(u) = j(y)`. -/
def IsIndexMap (F : PointedEquivariantMap G (RepSuspension G U (ZeroSphere.fix.{0} G))
      (RepSuspension G U (AddBasepoint.smul_base (G := G) (Z := X))) Smash.base Smash.base)
    (φ : EquivariantMap G Y X) : Prop :=
  ∃ (f : SphereSelfMap G U) (j : EquivariantMap G Y U) (_ : Function.Injective j)
    (d : IndexNeighbourhood f (range j)),
    (∀ v : OnePoint U, F.1 (Smash.mk v (Sum.inl PUnit.unit)) = Smash.base ∧ f.1 v = ∞ ∨
      ∃ (w : OnePoint U) (x : X), F.1 (Smash.mk v (Sum.inl PUnit.unit)) =
        Smash.mk w (Sum.inl x) ∧ f.1 v = w) ∧
    ∀ u ∈ d.domain, ∀ y, j y = d.retr u → F.1 (Smash.mk (u : OnePoint U) (Sum.inl PUnit.unit)) =
      Smash.mk (d.map u : OnePoint U) (Sum.inl (φ y))

/-- **The degrees of an index map**: if `F : S^U ∧ S⁰ → S^U ∧ X⁺` is an index map of `φ : Y → X` and
`U^H ≠ 0`, then `d_{H,C}(F) = χ({y ∈ Y^H | φ(y) ∈ C})` for each open and closed subset `C` of
`X^H` (compare T. tom Dieck, *Transformation Groups*, p. 157, for `X` a point). -/
theorem IsIndexMap.componentDegree_eq [T2Space X] [ContinuousConstSMul G X] [CompactSpace Y]
    [SMulCommClass G ℂ U]
    {F : PointedEquivariantMap G (RepSuspension G U (ZeroSphere.fix.{0} G))
      (RepSuspension G U (AddBasepoint.smul_base (G := G) (Z := X))) Smash.base Smash.base}
    {φ : EquivariantMap G Y X} (hF : IsIndexMap F φ) {H : Subgroup G}
    (hU : 2 ≤ finrank ℝ (repFixed U H)) {C : Set (FixedCopy H X)} (hC : IsClopen C) :
    componentDegree hC (stableClass (.mk F)) =
      Cech.eulerChar {y : FixedCopy H Y | fixedCopyMap H φ y ∈ C} ∅ := by
  obtain ⟨f, j, hj, d, h1, h2⟩ := hF
  obtain ⟨p, hp, hdeg⟩ := exists_isClopenPart (H := H) (by omega) hC F
  rw [hdeg]
  let E := repFixed U H
  have : T2Space Y := T2Space.of_injective_continuous hj j.continuous
  have hje : IsClosedEmbedding j := j.continuous.isClosedEmbedding hj
  have hfix (y : Y) : (∀ h : H, h • y = y) ↔ j y ∈ E := by
    refine ⟨fun h k hk ↦ (j.map_smul k y).symm.trans (congrArg j (h ⟨k, hk⟩)), fun h k ↦ hj ?_⟩
    exact (j.map_smul (k : G) y).trans (h k k.2)
  let U' : Set E := {v | (v : U) ∈ d.domain}
  have hU' : IsOpen U' := d.isOpen_domain.preimage continuous_subtype_val
  have hsub : Continuous fun u : U' ↦ ((u : E) : U) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hsmul (u : U') {k : G} (hk : k ∈ H) : k • ((u : E) : U) = u := u.1.2 k hk
  have hretr (u : U') : d.retr u ∈ E := fun k hk ↦ by
    have h := d.retr_smul k u u.2
    rw [hsmul u hk] at h
    exact h.symm
  have hmap (u : U') : d.map u ∈ E := fun k hk ↦ by
    have h := f.1.map_smul k ((u : U) : OnePoint U)
    rw [show k • ((u : U) : OnePoint U) = ((k • (u : U) : U) : OnePoint U) from rfl, hsmul u hk,
      d.apply_eq u u.2] at h
    exact (OnePoint.coe_injective h).symm
  -- the point `y` with `j y = r u`
  choose y₀ hy₀ using fun u : U' ↦ d.retr_mem u u.2
  let y : U' → FixedCopy H Y := fun u ↦ ⟨y₀ u, (hfix _).2 (by rw [hy₀]; exact hretr u)⟩
  have hy (u : U') : j (y u).1 = d.retr u := hy₀ u
  have hyc : Continuous y := by
    refine Continuous.subtype_mk (hje.isInducing.continuous_iff.2 ?_) _
    exact (d.continuousOn_retr.comp_continuous hsub fun u ↦ u.2).congr fun u ↦ (hy₀ u).symm
  let U₁ : Set E := Subtype.val '' {u : U' | fixedCopyMap H φ (y u) ∈ C}
  have hU₁ : IsOpen U₁ := hU'.isOpenEmbedding_subtypeVal.isOpenMap _
    (hC.isOpen.preimage ((fixedCopyMap H φ).continuous.comp hyc))
  have hU₁' (u : U₁) : (u : E) ∈ U' := by
    obtain ⟨u, ⟨v, hv, rfl⟩⟩ := u
    exact v.2
  let i : U₁ → U' := fun u ↦ ⟨u, hU₁' u⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hiC (u : U₁) : fixedCopyMap H φ (y (i u)) ∈ C := by
    obtain ⟨u, ⟨v, hv, rfl⟩⟩ := u
    exact hv
  let J : {y : FixedCopy H Y | fixedCopyMap H φ y ∈ C} → E := fun y ↦ ⟨j y.1.1, (hfix _).1 y.1.2⟩
  have hJ : Continuous J := ((j.continuous.comp continuous_subtype_val).comp
    continuous_subtype_val).subtype_mk _
  have hJ' : Function.Injective J := fun a b h ↦
    Subtype.ext (Subtype.ext (hj (congrArg Subtype.val h)))
  have : CompactSpace (FixedCopy H Y) := by
    refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
    have h : MulAction.fixedPoints H Y = j ⁻¹' (E : Set U) := Set.ext hfix
    rw [h]
    exact (repFixed U H).isClosed_of_finiteDimensional.preimage j.continuous
  have : CompactSpace {y : FixedCopy H Y | fixedCopyMap H φ y ∈ C} :=
    isCompact_iff_compactSpace.1 (hC.isClosed.preimage (fixedCopyMap H φ).continuous).isCompact
  have hdom (y : FixedCopy H Y) : (⟨j y.1, (hfix _).1 y.2⟩ : E) ∈ U' :=
    d.subset_domain (mem_range_self _)
  have hyj (z : FixedCopy H Y) : y ⟨_, hdom z⟩ = z := Subtype.ext (hj ((hy _).trans
    (d.retr_eq _ (mem_range_self _))))
  have hXU : range J ⊆ U₁ := by
    rintro _ ⟨z, rfl⟩
    refine ⟨⟨_, hdom z.1⟩, ?_, rfl⟩
    change fixedCopyMap H φ (y _) ∈ C
    rw [hyj]
    exact z.2
  let r : C(U₁, range J) := ⟨fun u ↦ ⟨J ⟨y (i u), hiC u⟩, mem_range_self _⟩,
    (hJ.comp ((hyc.comp hi).subtype_mk _)).subtype_mk _⟩
  have hr' (u : U₁) : ((r u : E) : U) = d.retr (u : E) := hy (i u)
  let q : C(U₁, E) := ⟨fun u ↦ ⟨d.map (u : E), hmap (i u)⟩,
    (d.continuousOn_map.comp_continuous (hsub.comp hi) fun u ↦ hU₁' u).subtype_mk _⟩
  have hinj : Function.Injective (OnePoint.map (Subtype.val : E → U)) :=
    Option.map_injective Subtype.val_injective
  have hpq (u : U₁) : p ((u : E) : OnePoint E) = (q u : OnePoint E) := by
    have h3 := h2 (u : E) (hU₁' u) _ (hy (i u))
    rcases hp ((u : E) : OnePoint E) with ⟨h, -⟩ | ⟨w, x, h, h4, -⟩
    · exact absurd (eq_infty_of_mk_inl_eq_base (h3.symm.trans h)) (OnePoint.coe_ne_infty _)
    · rcases mk_inl_eq_mk_inl (h3.symm.trans h) with ⟨h5, -⟩ | ⟨h5, h6⟩
      · exact absurd h5 (OnePoint.coe_ne_infty _)
      · rw [h4 ((Subtype.ext h6.symm : x = fixedCopyMap H φ (y (i u))) ▸ hiC u)]
        exact hinj h5.symm
  have hzero (z : OnePoint E) (h : p z = ((0 : E) : OnePoint E)) :
      z ∈ ((↑) : E → OnePoint E) '' range J := by
    rcases hp z with ⟨-, h'⟩ | ⟨w, x, h', h4, h5⟩
    · exact absurd (h.symm.trans h') (OnePoint.coe_ne_infty _)
    · have hx : x ∈ C := by
        by_contra hx
        exact OnePoint.coe_ne_infty _ (h.symm.trans (h5 hx))
      obtain rfl : w = ((0 : E) : OnePoint E) := (h4 hx).symm.trans h
      have h6 : f.1 (z.map Subtype.val) = ((0 : U) : OnePoint U) := by
        rcases h1 (z.map Subtype.val) with ⟨h7, -⟩ | ⟨w', x', h7, h8⟩
        · exact absurd (eq_infty_of_mk_inl_eq_base (h'.symm.trans h7)) (OnePoint.coe_ne_infty _)
        · rcases mk_inl_eq_mk_inl (h'.symm.trans h7) with ⟨h9, -⟩ | ⟨h9, -⟩
          · exact absurd h9 (OnePoint.coe_ne_infty _)
          · exact h8.trans h9.symm
      cases z with
      | infty => exact absurd (h6.symm.trans f.2) (OnePoint.coe_ne_infty _)
      | coe v =>
        obtain ⟨a, ha⟩ := d.mem_of_apply_eq_zero _ h6
        have ha' : ∀ h : H, h • a = a := (hfix a).2 (by rw [ha]; exact v.2)
        have h8 := h2 v (ha ▸ d.subset_domain (mem_range_self _)) a
          (by rw [← ha, d.retr_eq _ (mem_range_self _)])
        rcases mk_inl_eq_mk_inl (h'.symm.trans h8) with ⟨h9, -⟩ | ⟨-, h9⟩
        · exact absurd h9 (OnePoint.coe_ne_infty _)
        · have h10 : fixedCopyMap H φ ⟨a, ha'⟩ ∈ C :=
            (Subtype.ext h9 : x = fixedCopyMap H φ ⟨a, ha'⟩) ▸ hx
          exact ⟨v, ⟨⟨⟨a, ha'⟩, h10⟩, Subtype.ext ha⟩, rfl⟩
  let L : q.Homotopy (subRetraction r (ContinuousMap.id (range J))) :=
    { toFun p := (1 - (p.1 : ℝ)) • q p.2 + (p.1 : ℝ) • subRetraction r (ContinuousMap.id _) p.2
      continuous_toFun := by fun_prop
      map_zero_left u := by simp
      map_one_left u := by simp }
  refine (selfMapDegree_eq_eulerChar rfl hU (isCompact_range hJ) hU₁ hXU r (fun u hu ↦ ?_) p q hpq
    hzero L fun t u hu h ↦ ?_).trans ?_
  · refine Subtype.ext (Subtype.ext ((hr' u).trans (d.retr_eq _ ?_)))
    obtain ⟨z, hz⟩ := hu
    exact ⟨z.1.1, congrArg Subtype.val hz⟩
  · refine d.segment_ne (u : E) (hU₁' u) (fun ⟨a, ha⟩ ↦ hu ?_) t ?_
    · have ha' : ∀ h : H, h • a = a := (hfix a).2 (by rw [ha]; exact u.1.2)
      have h3 : y (i u) = ⟨a, ha'⟩ := by
        rw [← hyj ⟨a, ha'⟩]
        exact congrArg y (Subtype.ext (Subtype.ext ha.symm))
      exact ⟨⟨⟨a, ha'⟩, h3 ▸ hiC u⟩, Subtype.ext ha⟩
    · have h3 := congrArg Subtype.val h
      rw [← hr' u]
      exact h3
  · let e : {y : FixedCopy H Y | fixedCopyMap H φ y ∈ C} ≃ₜ range J :=
      (hJ.isClosedEmbedding hJ').isEmbedding.toHomeomorph
    exact (Cech.eulerChar_eq_of_homeomorph e (by simp)).symm

end TopComb
