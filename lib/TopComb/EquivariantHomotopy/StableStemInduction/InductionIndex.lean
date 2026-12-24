module

public import TopComb.EquivariantHomotopy.StableStemInduction.StemInduction

/-!
# Induction for stable self-maps of `S⁰` and for Burnside rings

Let `H` be a subgroup of a finite group `G`. This file contains the comparison of the extension
homomorphism `ẽ : ω₀ᴴ → ω₀ᴳ` with the induction `e : A(H) → A(G)` of Burnside rings (T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, IV.(2.15), p. 244).

* `TopComb.stemInduction_inducedEquiv`: `ẽ` is the composition of the isomorphism
  `ω₀ᴴ ≅ ω₀ᴳ(G₊ ∧_H S⁰; S⁰)` of II.(6.9) with the composition with the transfer map of `G/H`.
* `TopComb.stemInduction_stemIndex`: `ẽ I(S) = I(G ×_H S)` for finite `H`-sets `S`.
* `TopComb.stemInduction_burnsideStemHom`: `ẽ I_H = I_G e`.
* `TopComb.stemDegree_stemInduction`: `d_K(ẽ z) = ∑ d_{g⁻¹Kg}(z)`, the sum over `gH ∈ (G/H)^K`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G] (H : Subgroup G) [Finite G]

/-! ### The description by II.(6.9) and the transfer map -/

section Transfer

variable [TopologicalSpace G] [DiscreteTopology G] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]

/-- **The value of the transfer map** at `a ∧ (v ∧ x)`, if `g⁻¹a` lies in the ball about `eH`: it is
`g q(g⁻¹a) ∧ (v ∧ [g, g⁻¹x])`. -/
theorem orbitTransferMap_of_mem {g : G} {a : OnePoint (OrbitRep H)}
    (hg : g⁻¹ • a ∈ (orbitCollapse H).support) (v : OnePoint V) (x : SphereZero G) :
    (orbitTransferMap H V).1 (Smash.mk
      (sphereAdd ((LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ) (a, v)) x) =
      Smash.mk (sphereAdd ((LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ)
        (g • (orbitCollapse H).map.1 (g⁻¹ • a), v)) (PointedInduced.mk g (g⁻¹ • x)) := by
  have := continuousConstSMul_of_complex (G := G) (OrbitRep H)
  have := continuousConstSMul_of_complex (G := G) V
  let φ := (LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun _ _ ↦ rfl
  have hL : (sphereSumInv (smul_infty_sphereZero G) φ hφ).1
      (Smash.mk (sphereAdd φ (a, v)) x) = Smash.mk a (Smash.mk v x) :=
    (congrArg _ (sphereSumHomeomorph_mk (smul_infty_sphereZero G) φ a v x).symm).trans
      (Homeomorph.symm_apply_apply _ _)
  change (sphereSumMap _ φ hφ).1 ((transferMap₂ (hy₀ := resFix H (smul_infty_sphereZero G))
    (orbitCollapse H) (.id H Smash.base)).1
      ((sphereSumInv (smul_infty_sphereZero G) φ hφ).1 _)) = _
  rw [hL]
  have h1 : (transferMap₂ (hx₀ := smul_infty_sphereZero G)
      (hy₀ := resFix H (smul_infty_sphereZero G)) (orbitCollapse H) (.id H Smash.base)).1
      (Smash.mk a (Smash.mk v x)) = Smash.mk (g • (orbitCollapse H).map.1 (g⁻¹ • a))
        (Smash.mk v (PointedInduced.mk g (g⁻¹ • x))) := by
    refine (CollapseMap.transfer_mk_of_mem _ _ _ _ _ a (Smash.mk v x) hg).trans ?_
    refine congrArg (Smash.mk _) ?_
    change Smash.mk (g • g⁻¹ • v) (g • PointedInduced.mk (1 : G) (g⁻¹ • x)) = _
    rw [PointedInduced.smul_mk, mul_one, smul_inv_smul]
  rw [h1]
  exact sphereSumHomeomorph_mk _ φ _ _ _

/-- The transfer map is constant outside the balls about the points of `G/H`. -/
theorem orbitTransferMap_of_forall_notMem {a : OnePoint (OrbitRep H)}
    (ha : ∀ g : G, g⁻¹ • a ∉ (orbitCollapse H).support) (v : OnePoint V) (x : SphereZero G) :
    (orbitTransferMap H V).1 (Smash.mk
      (sphereAdd ((LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ) (a, v)) x) =
      Smash.base := by
  have := continuousConstSMul_of_complex (G := G) (OrbitRep H)
  have := continuousConstSMul_of_complex (G := G) V
  let φ := (LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun _ _ ↦ rfl
  have hL : (sphereSumInv (smul_infty_sphereZero G) φ hφ).1
      (Smash.mk (sphereAdd φ (a, v)) x) = Smash.mk a (Smash.mk v x) :=
    (congrArg _ (sphereSumHomeomorph_mk (smul_infty_sphereZero G) φ a v x).symm).trans
      (Homeomorph.symm_apply_apply _ _)
  change (sphereSumMap _ φ hφ).1 ((transferMap₂ (hy₀ := resFix H (smul_infty_sphereZero G))
    (orbitCollapse H) (.id H Smash.base)).1
      ((sphereSumInv (smul_infty_sphereZero G) φ hφ).1 _)) = _
  rw [hL]
  have h1 : (transferMap₂ (hx₀ := smul_infty_sphereZero G)
      (hy₀ := resFix H (smul_infty_sphereZero G)) (orbitCollapse H) (.id H Smash.base)).1
      (Smash.mk a (Smash.mk v x)) = Smash.base :=
    CollapseMap.transfer_mk_of_forall_notMem _ _ _ _ _ a (Smash.mk v x) ha
  rw [h1]
  exact (sphereSumMap _ φ hφ).2

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [SMulCommClass G ℂ V] in
/-- The stabilization `id ∧ F` of `F : S^V ∧ X → S^V ∧ Y` on the points `a ∧ (v ∧ x)`. -/
theorem stabMap_mk_sphereAdd {A X Y W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [DistribMulAction G W] [TopologicalSpace X] [MulAction G X] {x₀ : X}
    {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
    {hy₀ : ∀ g : G, g • y₀ = y₀} (φ : (A × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (F : PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀) Smash.base
      Smash.base) (a : OnePoint A) {v w : OnePoint V} {x : X} {y : Y}
    (h : F.1 (Smash.mk v x) = Smash.mk w y) :
    (stabMap φ hφ F).1 (Smash.mk (sphereAdd φ (a, v)) x) = Smash.mk (sphereAdd φ (a, w)) y := by
  have hL : (sphereSumInv hx₀ φ hφ).1
      (Smash.mk (sphereAdd φ (a, v)) x) = Smash.mk a (Smash.mk v x) :=
    (congrArg _ (sphereSumHomeomorph_mk hx₀ φ a v x).symm).trans
      (Homeomorph.symm_apply_apply _ _)
  change (sphereSumMap hy₀ φ hφ).1 ((smashMap _ Smash.smul_base Smash.smul_base F).1
    ((sphereSumInv hx₀ φ hφ).1 _)) = _
  rw [hL]
  refine (congrArg (fun z ↦ (sphereSumMap hy₀ φ hφ).1 (Smash.mk a z)) h).trans ?_
  exact sphereSumHomeomorph_mk hy₀ φ a w y

/-- The restriction of a pointed `G`-map `F : S^V ∧ (G₊ ∧_H S⁰) → S^V ∧ S⁰` to a pointed `H`-map
`S^V ∧ S⁰ → S^V ∧ S⁰`, `v ∧ x ↦ F(v ∧ [e, x])`. -/
def adjointSmashMap (F : PointedEquivariantMap G
    (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := (∞ : SphereZero G))))
    (RepSuspension G V (smul_infty_sphereZero G)) Smash.base Smash.base) :
    PointedEquivariantMap H (RepSuspension H V (resFix H (smul_infty_sphereZero G)))
      (RepSuspension H V (resFix H (smul_infty_sphereZero G))) Smash.base Smash.base :=
  (repSmashMap _ _ V (.id H ∞)).comp
    ((resMap H F).comp (repSmashMap (resFix H (smul_infty_sphereZero G)) _ V
      (inducedUnit (∞ : SphereZero G))))

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] [Finite G] in
theorem adjointSmashMap_mk (F : PointedEquivariantMap G
    (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := (∞ : SphereZero G))))
    (RepSuspension G V (smul_infty_sphereZero G)) Smash.base Smash.base) {v w : OnePoint V}
    {x y : SphereZero G} (h : F.1 (Smash.mk v (PointedInduced.mk (1 : G) x)) = Smash.mk w y) :
    (adjointSmashMap H F).1 (Smash.mk v x) = Smash.mk w y :=
  congrArg (fun z ↦ (repSmashMap (resFix H (smul_infty_sphereZero G)) _ V (.id H ∞)).1
    ((toRes H (smul_infty_sphereZero G) V).1 z)) h

/-- The isomorphism II.(6.9) on representatives. -/
theorem inducedEquiv_stableClass (F : PointedEquivariantMap G
    (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := (∞ : SphereZero G))))
    (RepSuspension G V (smul_infty_sphereZero G)) Smash.base Smash.base) :
    (StableClasses.inducedEquiv (stableClass (.mk F)) : StableClasses
      (resFix H (smul_infty_sphereZero G)) (resFix H (smul_infty_sphereZero G))) =
        stableClass (.mk (adjointSmashMap H F)) := by
  rw [StableClasses.inducedEquiv_apply, StableClasses.res_stableClass]
  exact StableClasses.map_stableClass_of _ _ _

/-- **The extension homomorphism of the book** (T. tom Dieck, *Transformation Groups*, p. 244): the
isomorphism `ω₀ᴳ(G₊ ∧_H S⁰; S⁰) ≅ ω₀ᴴ(S⁰; S⁰) ≅ ω₀ᴴ` of II.(6.9) followed by `ẽ` sends the element
represented by `F : S^V ∧ (G₊ ∧_H S⁰) → S^V ∧ S⁰` to the element represented by the composition of
the transfer map `S^{A ⊕ V} ∧ S⁰ → S^{A ⊕ V} ∧ (G₊ ∧_H S⁰)` of the orbit `G/H` with the suspension
`id ∧ F` of `F`. -/
theorem stemInduction_inducedEquiv (F : PointedEquivariantMap G
    (RepSuspension G V (PointedInduced.smul_base (H := H) (x₀ := (∞ : SphereZero G))))
    (RepSuspension G V (smul_infty_sphereZero G)) Smash.base Smash.base) :
    stemInduction H ((subgroupStemEquiv H).symm
      (StableClasses.inducedEquiv (stableClass (.mk F)))) =
        stableClass (.mk ((stabMap ((LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ)
          (fun _ _ ↦ rfl) F).comp (orbitTransferMap H V))) := by
  let φ := (LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ
  refine (congrArg (stemTransfer H) ((subgroupStemEquiv H).apply_symm_apply _)).trans ?_
  rw [inducedEquiv_stableClass]
  refine (stemTransfer_stableClass H _).trans (congrArg stableClass
    (congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun z x ↦ ?_)))
  obtain ⟨⟨a, v⟩, rfl⟩ := (isCollapse_sphereAdd φ).isQuotientMap.surjective z
  change _ = (stabMap φ _ F).1 ((orbitTransferMap H V).1 (Smash.mk (sphereAdd φ (a, v)) x))
  by_cases h : ∃ g : G, g⁻¹ • a ∈ (orbitCollapse H).support
  · obtain ⟨g, hg⟩ := h
    obtain ⟨⟨w, y⟩, hw⟩ : ∃ p : OnePoint V × SphereZero G,
        Smash.mk p.1 p.2 = F.1 (Smash.mk (g⁻¹ • v) (PointedInduced.mk (1 : G) (g⁻¹ • x))) := by
      generalize F.1 (Smash.mk (g⁻¹ • v) (PointedInduced.mk (1 : G) (g⁻¹ • x))) = z
      induction z using Smash.mk_induction with
      | h w y => exact ⟨(w, y), rfl⟩
    refine (inducedSuspensionMap_of_mem H _ hg v x w y
      (adjointSmashMap_mk H F hw.symm)).trans ?_
    refine Eq.trans ?_ (congrArg _ (orbitTransferMap_of_mem H hg v x)).symm
    refine (stabMap_mk_sphereAdd φ (fun _ _ ↦ rfl) F _ ?_).symm
    have h1 : (Smash.mk v (PointedInduced.mk g (g⁻¹ • x)) : RepSuspension G V
        (PointedInduced.smul_base (H := H) (x₀ := (∞ : SphereZero G)))) =
          g • Smash.mk (g⁻¹ • v) (PointedInduced.mk (1 : G) (g⁻¹ • x)) := by
      rw [Smash.smul_mk, smul_inv_smul, PointedInduced.smul_mk, mul_one]
    rw [h1, F.1.map_smul, ← hw]
    rfl
  · have h0 : ∀ g : G, g⁻¹ • a ∉ (orbitCollapse H).support := fun g hg ↦ h ⟨g, hg⟩
    refine (inducedSuspensionMap_of_forall_notMem H _ h0 v x).trans ?_
    rw [orbitTransferMap_of_forall_notMem H h0 v x]
    exact (stabMap φ _ F).2.symm

end Transfer

/-! ### The index of an induced `G`-set -/

section Index

/-- The restriction of an embedding of the `G`-set `T` in a representation of `G` to an `H`-set `S`,
for an injective `H`-map `j : S → T`. -/
def SeparatedPoints.restrict {S T V : Type*} [MulAction H S] [MulAction G T] [NormedAddCommGroup V]
    [DistribMulAction G V] (a : SeparatedPoints G T V) (j : S → T) (hj : Function.Injective j)
    (hs : ∀ (h : H) s, j (h • s) = (h : G) • j s) : SeparatedPoints H S V where
  point s := a.point (j s)
  radius := a.radius
  point_smul h s := (congrArg a.point (hs h s)).trans (a.point_smul h (j s))
  norm_point_le s := a.norm_point_le (j s)
  radius_pos := a.radius_pos
  radius_le := a.radius_le
  separated _ _ h := a.separated _ _ (hj.ne h)
  norm_smul h v := a.norm_smul h v

omit [Finite G] in
/-- Translation by `g` maps the collapse onto the ball about `a(s)` to the collapse onto the ball
about `a(g s)`. -/
theorem SeparatedPoints.collapse_smul {S V : Type*} [MulAction G S] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] (a : SeparatedPoints G S V)
    (g : G) (s : S) (x : OnePoint V) : a.collapse (g • s) (g • x) = g • a.collapse s x := by
  rw [collapse, a.point_smul]
  exact sphereBallMap_smul_smul a.norm_smul g 0 x

omit [Finite G] in
/-- If `V^G ≠ 0` then `V^H ≠ 0` for the restriction of `V` to a subgroup `H`. -/
theorem finrank_repFixed_subgroup_pos {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
    (hV : 0 < finrank ℝ (repFixed V (⊤ : Subgroup G))) :
    0 < finrank ℝ (repFixed V (⊤ : Subgroup H)) := by
  refine hV.trans_le (Submodule.finrank_mono fun v hv h _ ↦ ?_)
  exact hv (h : G) trivial

variable (S : Type) [MulAction H S] [Finite S]

/-- The embedding of the `H`-set `S` in the representation `ℂ ⊕ ℂ^T` of `G`, for the induced
`G`-set `T = G ×_H S`. -/
def inducedSetPoints : SeparatedPoints H S (TrivialLine G × SetRep (IndGSet H S)) :=
  (lineSetPoints G (IndGSet H S)).restrict H (IndGSet.mk 1) (fun _ _ h ↦ IndGSet.eq_of_mk_eq h)
    fun h s ↦ by
      rw [IndGSet.smul_mk, mul_one, ← IndGSet.mk_mul, one_mul]

theorem stemClass_inducedSetPoints :
    stemClass (inducedSetPoints H S).indexMap = stemIndex H S :=
  stemClass_indexMap _ (finrank_repFixed_subgroup_pos H
    (zero_lt_two.trans_le (two_le_finrank_line (V := SetRep (IndGSet H S)) ⊤)))

variable [TopologicalSpace G] [DiscreteTopology G]

/-- **The extension homomorphism and the index** (T. tom Dieck, *Transformation Groups*, IV.(2.15),
p. 244): `ẽ I(S) = I(G ×_H S)` for a finite `H`-set `S`. -/
theorem stemInduction_stemIndex :
    stemInduction H (stemIndex H S) = stemIndex G (IndGSet H S) := by
  let T := IndGSet H S
  let b : SeparatedPoints G T (TrivialLine G × SetRep T) := lineSetPoints G T
  let a : SeparatedPoints G (G ⧸ H) (OrbitRep H) := orbitSetPoints H
  let f := (inducedSetPoints H S).indexMap
  let φ := (LinearEquiv.refl ℂ (OrbitRep H × (TrivialLine G × SetRep T))).restrictScalars ℝ
  rw [← stemClass_inducedSetPoints, stemInduction_stemClass]
  refine stableStem_ext fun K ↦ ?_
  have hV : 0 < finrank ℝ (repFixed (TrivialLine G × SetRep T) K) :=
    zero_lt_two.trans_le (two_le_finrank_line (V := SetRep T) K)
  have hW : 0 < finrank ℝ (repFixed (OrbitRep H × (TrivialLine G × SetRep T)) K) := by
    rw [finrank_repFixed_prod]
    omega
  have hW2 : 2 ≤ finrank ℝ (repFixed (OrbitRep H × (TrivialLine G × SetRep T)) K) := by
    obtain ⟨k, hk⟩ := even_finrank_repFixed (E := OrbitRep H × (TrivialLine G × SetRep T)) K
    omega
  rw [stemDegree_stemIndex, stemDegree_stemClass hW]
  -- the ball about `gH` and the collapse onto it, in terms of the ball about `eH`
  have hball {g : G} {x : OnePoint (OrbitRep H)} :
      g⁻¹ • x ∈ (orbitCollapse H).support ↔ x ∈ a.ball ((g : G) : G ⧸ H) := by
    have hg : g • ((1 : G) : G ⧸ H) = ((g : G) : G ⧸ H) := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    rw [orbitCollapse_support_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := a.smul_mem_ball g h
      rwa [smul_inv_smul, hg] at h1
    · have h1 := a.smul_mem_ball g⁻¹ h
      rwa [← hg, inv_smul_smul] at h1
  have hcol (g : G) (x : OnePoint (OrbitRep H)) :
      g • (orbitCollapse H).map.1 (g⁻¹ • x) = a.collapse ((g : G) : G ⧸ H) x := by
    have hg : g • ((1 : G) : G ⧸ H) = ((g : G) : G ⧸ H) := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    rw [orbitCollapse_map_eq, ← hg]
    refine (a.collapse_smul g _ _).symm.trans ?_
    rw [smul_inv_smul]
  -- the points of `T` over `gH` are the points `g [e, s]`
  have hT {g : G} {t : T} (ht : IndGSet.proj t = ((g : G) : G ⧸ H)) :
      ∃ s : S, t = g • (IndGSet.mk 1 s : T) := by
    obtain ⟨g', s, rfl⟩ := IndGSet.mk_surjective t
    have h1 : g⁻¹ * g' ∈ H := QuotientGroup.eq.1 ((IndGSet.proj_mk g' s).symm.trans ht).symm
    refine ⟨(⟨g⁻¹ * g', h1⟩ : H) • s, ?_⟩
    rw [IndGSet.smul_mk, mul_one, ← IndGSet.mk_mul]
    exact congrArg (fun k ↦ (IndGSet.mk k s : T)) (mul_inv_cancel_left g g').symm
  have h := sphereFixedDegree_eq_card_of_collapse a b φ (fun _ _ ↦ rfl)
    {p : (G ⧸ H) × T | IndGSet.proj p.2 = p.1} (inducedSphereMap H f) ?_ ?_ hW2
  · refine h.trans (congrArg Nat.cast (Nat.card_congr
      { toFun := fun p ↦ ⟨p.1.2, p.2.2.2⟩
        invFun := fun t ↦ ⟨(IndGSet.proj t.1, t.1), rfl, fun k hk ↦
          (IndGSet.proj_smul k t.1).symm.trans (congrArg IndGSet.proj (t.2 k hk)), t.2⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext p.2.1 rfl)
        right_inv := fun _ ↦ rfl }))
  · rintro c t (hct : IndGSet.proj t = c) x hx y hy
    induction c using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨s, rfl⟩ := hT hct
      refine (inducedSphereMap_of_mem H f (hball.2 hx) y).trans ?_
      rw [hcol]
      refine congrArg (fun z ↦ sphereAdd φ (a.collapse ((g : G) : G ⧸ H) x, z)) ?_
      have h1 : g⁻¹ • y ∈ (inducedSetPoints H S).ball s := by
        have h2 := b.smul_mem_ball g⁻¹ hy
        rwa [inv_smul_smul] at h2
      refine (congrArg (g • ·) ((inducedSetPoints H S).indexFun_of_mem h1)).trans ?_
      refine (b.collapse_smul g (IndGSet.mk 1 s) (g⁻¹ • y)).symm.trans ?_
      rw [smul_inv_smul]
  · intro x y hxy
    by_cases h : ∃ g : G, g⁻¹ • x ∈ (orbitCollapse H).support
    · obtain ⟨g, hg⟩ := h
      refine (inducedSphereMap_of_mem H f hg y).trans ((sphereAdd_eq_infty_iff φ _).2 (.inr ?_))
      have h1 : (inducedSetPoints H S).indexFun (g⁻¹ • y) = ∞ :=
        (inducedSetPoints H S).indexFun_of_notMem fun s hs ↦ by
          have h2 := b.smul_mem_ball g (s := IndGSet.mk 1 s) hs
          rw [smul_inv_smul] at h2
          refine hxy ((g : G) : G ⧸ H) (g • IndGSet.mk 1 s) ?_ (hball.1 hg) h2
          change IndGSet.proj (g • IndGSet.mk 1 s) = _
          rw [IndGSet.smul_mk, mul_one, IndGSet.proj_mk]
      exact congrArg (g • ·) h1
    · exact inducedSphereMap_of_forall_notMem H f (fun g hg ↦ h ⟨g, hg⟩) y

/-- **`I_G e = ẽ I_H`** (T. tom Dieck, *Transformation Groups*, IV.(2.15), p. 244): the isomorphisms
`A(H) ≅ ω₀ᴴ` and `A(G) ≅ ω₀ᴳ` are compatible with the induction `e : A(H) → A(G)` and the extension
homomorphism `ẽ : ω₀ᴴ → ω₀ᴳ`. -/
theorem stemInduction_burnsideStemHom (x : BurnsideRing H) :
    stemInduction H (burnsideStemHom H x) = burnsideStemHom G (BurnsideRing.ind H x) := by
  have h : (stemInduction H).comp (burnsideStemHom H : BurnsideRing H →+ StableStem H) =
      (burnsideStemHom G : BurnsideRing G →+ StableStem G).comp (BurnsideRing.ind H) :=
    BurnsideRing.addHom_ext fun o ↦ by
      change stemInduction H (burnsideStemHom H (BurnsideRing.orbitClass o)) =
        burnsideStemHom G (BurnsideRing.ind H (BurnsideRing.orbitClass o))
      have h1 : BurnsideRing.orbitClass o = BurnsideRing.classOf (H ⧸ o.out) := by
        rw [BurnsideRing.classOf_quotient, OrbitType.mk_out]
      rw [h1, burnsideStemHom_classOf, BurnsideRing.ind_classOf, burnsideStemHom_classOf,
        stemInduction_stemIndex]
  exact DFunLike.congr_fun h x

/-- **The degrees of an induced element**: `d_K(ẽ z) = ∑ d_{g⁻¹Kg}(z)`, the sum over the cosets
`gH ∈ (G/H)^K`. -/
theorem stemDegree_stemInduction (K : Subgroup G) (z : StableStem H)
    [Fintype (MulAction.fixedPointsSet K (G ⧸ H))] :
    stemDegree K (stemInduction H z) =
      ∑ c : MulAction.fixedPointsSet K (G ⧸ H), stemDegree (conjInter H K c.1) z := by
  obtain ⟨x, rfl⟩ := (burnsideStemHom_bijective (G := H)).surjective z
  rw [stemInduction_burnsideStemHom, stemDegree_burnsideStemHom, BurnsideRing.mark_ind]
  refine @Fintype.sum_equiv _ _ _ (Fintype.ofFinite _) _ _ (Equiv.refl _) _ _ fun c ↦ ?_
  exact (stemDegree_burnsideStemHom _ x).symm

end Index

end TopComb
