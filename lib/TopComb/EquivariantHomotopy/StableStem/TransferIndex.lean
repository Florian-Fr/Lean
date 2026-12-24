module

public import TopComb.EquivariantHomotopy.StableStem.BurnsideIso
public import TopComb.EquivariantHomotopy.StableTheory.Wirthmuller

/-!
# The transfer element of an orbit is the index of the orbit

Let `H` be a subgroup of a finite group `G`. The restriction `ω₀ᴳ → ω₀ᴴ(S⁰; S⁰)`, the map
`w : ω₀ᴴ(S⁰; S⁰) → ω₀ᴳ(S⁰; G₊ ∧_H S⁰)` of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
II.(6.13), and the map `G₊ ∧_H S⁰ → S⁰`, `[g, x] ↦ gx`, give an additive endomorphism of
`ω₀ᴳ = ω₀ᴳ(S⁰; S⁰)`. The map `w` is given by the Pontrjagin–Thom construction for the orbit
`G/H` in the representation `ℂ^{G/H}`, so the composition is the multiplication by the class of the
index map of this orbit:

* `TopComb.stemTransfer_res`: the composition is `z ↦ I(G/H) z`;
* `TopComb.stemTransfer_one`: the image of the class of the identity is `I(G/H)`. This is the
  content of tom Dieck, Proposition II.(8.5), p. 157, for the transfer from `H` to `G`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

attribute [local instance] realSMulCommClass_of_complex

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- The embedding of the orbit `G/H` in the representation `ℂ^{G/H}`. -/
def orbitSetPoints (H : Subgroup G) : SeparatedPoints G (G ⧸ H) (OrbitRep H) :=
  setPoints G (G ⧸ H)

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The representation `ℂ^{G/H}` contains the constant functions, which are fixed by `G`. -/
theorem finrank_repFixed_orbitRep_pos (H : Subgroup G) :
    0 < finrank ℝ (repFixed (OrbitRep H) (⊤ : Subgroup G)) := by
  let c : repFixed (OrbitRep H) (⊤ : Subgroup G) := ⟨fun _ ↦ (1 : ℂ), fun _ _ ↦ rfl⟩
  have hc : c ≠ 0 := fun h ↦ one_ne_zero (α := ℂ)
    (congrFun (congrArg Subtype.val h) ((1 : G) : G ⧸ H))
  have : Nontrivial (repFixed (OrbitRep H) (⊤ : Subgroup G)) := ⟨c, 0, hc⟩
  exact finrank_pos

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The index map of the orbit `G/H` in `ℂ^{G/H}` represents `I(G/H)`. -/
theorem stemClass_orbitSetPoints (H : Subgroup G) :
    stemClass (orbitSetPoints H).indexMap = stemIndex G (G ⧸ H) :=
  stemClass_indexMap _ (finrank_repFixed_orbitRep_pos H)

open Classical in
omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
theorem ite_eq_setRep_single (H : Subgroup G) :
    (fun c : G ⧸ H ↦ if c = ((1 : G) : G ⧸ H) then (1 : ℂ) else 0) =
      SetRep.single ((1 : G) : G ⧸ H) := by
  funext c
  by_cases h : c = ((1 : G) : G ⧸ H)
  · rw [ite_eq_left h, h, SetRep.single_self]
  · rw [ite_eq_right h, SetRep.single_of_ne h]

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The collapse for `H` is the collapse onto the ball about the point `eH` of the orbit. -/
theorem orbitCollapse_support_eq (H : Subgroup G) :
    (orbitCollapse H).support = (orbitSetPoints H).ball ((1 : G) : G ⧸ H) :=
  congrArg (fun p : OrbitRep H ↦ ((↑) '' Metric.closedBall p (1 / 3) : Set (OnePoint (OrbitRep H))))
    (ite_eq_setRep_single H)

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem orbitCollapse_map_eq (H : Subgroup G) (a : OnePoint (OrbitRep H)) :
    (orbitCollapse H).map.1 a = (orbitSetPoints H).collapse ((1 : G) : G ⧸ H) a :=
  congrArg (fun p : OrbitRep H ↦ sphereBallMap p (1 / 3) 0 a) (ite_eq_setRep_single H)

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- In the ball about the point `gH` the index map of the orbit `G/H` is `a ↦ g q(g⁻¹a)`, where `q`
is the collapse onto the ball about `eH`. -/
theorem indexFun_orbitSetPoints_of_mem (H : Subgroup G) {g : G} {a : OnePoint (OrbitRep H)}
    (h : g⁻¹ • a ∈ (orbitCollapse H).support) :
    (orbitSetPoints H).indexFun a = g • (orbitCollapse H).map.1 (g⁻¹ • a) := by
  rw [orbitCollapse_support_eq] at h
  have h1 := (orbitSetPoints H).smul_mem_ball g h
  rw [smul_inv_smul] at h1
  rw [(orbitSetPoints H).indexFun_of_mem h1]
  have h2 := sphereBallMap_smul_smul (v₀ := (orbitSetPoints H).point ((1 : G) : G ⧸ H))
    (ε := (orbitSetPoints H).radius) (orbitSetPoints H).norm_smul g 0 (g⁻¹ • a)
  rw [smul_inv_smul, ← (orbitSetPoints H).point_smul] at h2
  exact h2.trans (congrArg (g • ·) (orbitCollapse_map_eq H _).symm)

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem indexFun_orbitSetPoints_of_forall_notMem (H : Subgroup G) {a : OnePoint (OrbitRep H)}
    (h : ∀ g : G, g⁻¹ • a ∉ (orbitCollapse H).support) : (orbitSetPoints H).indexFun a = ∞ := by
  refine (orbitSetPoints H).indexFun_of_notMem fun s hs ↦ ?_
  induction s using QuotientGroup.induction_on with
  | H g =>
    refine h g ?_
    rw [orbitCollapse_support_eq]
    have h1 := (orbitSetPoints H).smul_mem_ball g⁻¹ hs
    rwa [MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel] at h1

variable (H : Subgroup G)

/-- The pointed `G`-map `G₊ ∧_H S⁰ → S⁰`, `[g, x] ↦ g x`. -/
def inducedSphereZeroMap : PointedEquivariantMap G
    (PointedInduced (H := H) (∞ : SphereZero G)) (SphereZero G) PointedInduced.base ∞ :=
  PointedInduced.extend (smul_infty_sphereZero G) (.id H ∞)

theorem inducedSphereZeroMap_mk (g : G) (x : SphereZero G) :
    (inducedSphereZeroMap H).1 (PointedInduced.mk g x) = g • x :=
  PointedInduced.extend_apply _ _ g x

/-- **The transfer on representatives**: the composite of the transfer of the restriction of
`f ∧ id : S^V ∧ S⁰ → S^V ∧ S⁰` with the map `G₊ ∧_H S⁰ → S⁰` is `(i ∧ f) ∧ id`, where `i` is the
index map of the orbit `G/H`. -/
theorem repClassesMap_orbitTransfer {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] (f : SphereSelfMap G V) :
    repClassesMap (OrbitRep H × V) (.id G ∞) (inducedSphereZeroMap H)
      (StableClasses.orbitTransfer (hx₀ := smul_infty_sphereZero G)
        (hy₀ := resFix H (smul_infty_sphereZero G)) V (resRep H (smashZeroClass f))) =
      smashZeroClass (sphereSmash ((LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ)
        (fun (_ : G) _ ↦ rfl) (orbitSetPoints H).indexMap f) := by
  have := continuousConstSMul_of_real (G := G) (OrbitRep H)
  have := continuousConstSMul_of_real (G := G) V
  let φ := (LinearEquiv.refl ℂ (OrbitRep H × V)).restrictScalars ℝ
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun _ _ ↦ rfl
  let F := resMap H (smashZeroMap f)
  refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext fun w ↦ ?_))
  obtain ⟨z, rfl⟩ := (sphereSumHomeomorph (smul_infty_sphereZero G) φ).surjective w
  induction z using Smash.mk_induction with
  | h a z =>
  induction z using Smash.mk_induction with
  | h v x =>
  have hL : (sphereSumInv (smul_infty_sphereZero G) φ hφ).1
      (sphereSumHomeomorph (smul_infty_sphereZero G) φ (Smash.mk a (Smash.mk v x))) =
        Smash.mk a (Smash.mk v x) := Homeomorph.symm_apply_apply _ _
  have hR : (smashZeroMap (sphereSmash φ hφ (orbitSetPoints H).indexMap f)).1
      (sphereSumHomeomorph (smul_infty_sphereZero G) φ (Smash.mk a (Smash.mk v x))) =
        Smash.mk (sphereAdd φ ((orbitSetPoints H).indexFun a, f.1 v)) x := by
    refine (congrArg _ (sphereSumHomeomorph_mk _ φ a v x)).trans ?_
    exact congrArg (fun u ↦ Smash.mk u x) (sphereSmash_sphereAdd φ hφ _ f (a, v))
  refine Eq.trans ?_ hR.symm
  have hI (y) : (repSmashMap (smul_infty_sphereZero G) (smul_infty_sphereZero G) (OrbitRep H × V)
      (.id G ∞)).1 y = y := by rw [repSmashMap_id]; rfl
  change (repSmashMap _ _ (OrbitRep H × V) (inducedSphereZeroMap H)).1
    ((sphereSumMap _ φ hφ).1 ((transferMap₂ (orbitCollapse H) F).1
      ((sphereSumInv (smul_infty_sphereZero G) φ hφ).1 ((repSmashMap (smul_infty_sphereZero G)
        (smul_infty_sphereZero G) (OrbitRep H × V) (.id G ∞)).1 _)))) = _
  rw [hI, hL]
  by_cases h : ∃ g : G, g⁻¹ • a ∈ (orbitCollapse H).support
  · obtain ⟨g, hg⟩ := h
    have h1 : (transferMap₂ (hx₀ := smul_infty_sphereZero G) (orbitCollapse H) F).1
        (Smash.mk a (Smash.mk v x)) = Smash.mk (g • (orbitCollapse H).map.1 (g⁻¹ • a))
          (Smash.mk (f.1 v) (PointedInduced.mk g (g⁻¹ • x))) := by
      refine (CollapseMap.transfer_mk_of_mem _ _ _ _ _ a (Smash.mk v x) hg).trans ?_
      refine congrArg (Smash.mk _) ?_
      change Smash.mk (g • f.1 (g⁻¹ • v)) (g • PointedInduced.mk (1 : G) (g⁻¹ • x)) = _
      rw [← f.1.map_smul, smul_inv_smul, PointedInduced.smul_mk, mul_one]
    rw [h1, indexFun_orbitSetPoints_of_mem H hg]
    refine (congrArg _ (sphereSumHomeomorph_mk _ φ _ _ _)).trans ?_
    refine congrArg (Smash.mk _) ((inducedSphereZeroMap_mk H g (g⁻¹ • x)).trans ?_)
    exact smul_inv_smul g x
  · have h0 : ∀ g : G, g⁻¹ • a ∉ (orbitCollapse H).support := fun g hg ↦ h ⟨g, hg⟩
    have h1 : (transferMap₂ (hx₀ := smul_infty_sphereZero G) (orbitCollapse H) F).1
        (Smash.mk a (Smash.mk v x)) = Smash.base :=
      CollapseMap.transfer_mk_of_forall_notMem _ _ _ _ _ a (Smash.mk v x) h0
    rw [h1, indexFun_orbitSetPoints_of_forall_notMem H h0, (sphereSumMap _ φ hφ).2,
      (repSmashMap _ _ _ _).2]
    refine Eq.symm ((congrArg (fun u ↦ Smash.mk u x) ?_).trans (Smash.mk_left x))
    exact (sphereAdd_eq_infty_iff φ _).2 (.inl rfl)

/-- **The transfer** `ω₀ᴴ(S⁰; S⁰) → ω₀ᴳ(S⁰; G₊ ∧_H S⁰) → ω₀ᴳ(S⁰; S⁰)`, the composition of the map
`w` of tom Dieck, II.(6.13) with the map of `G₊ ∧_H S⁰ → S⁰`, `[g, x] ↦ gx`. -/
def stemTransfer : StableClasses (resFix H (smul_infty_sphereZero G))
    (resFix H (smul_infty_sphereZero G)) →+ StableStem G :=
  (StableClasses.mapHom (.id G ∞) (inducedSphereZeroMap H)).comp
    (StableClasses.wirthmullerEquiv (H := H) (hx₀ := smul_infty_sphereZero G)
      (hy₀ := resFix H (smul_infty_sphereZero G))).toAddMonoidHom

/-- **The transfer of a restriction** is the product with the index of the orbit: for `z ∈ ω₀ᴳ` the
transfer of the restriction of `z` to `H` is `I(G/H) z`. -/
theorem stemTransfer_res (z : StableStem G) :
    stemTransfer H (StableClasses.res H z) = stemIndex G (G ⧸ H) * z := by
  obtain ⟨M, f, rfl⟩ := exists_stemClass_eq z
  have h1 : stemTransfer H (StableClasses.res H (stemClass f)) =
      StableClasses.map (.id G ∞) (inducedSphereZeroMap H)
        (StableClasses.wirthmuller H (hx₀ := smul_infty_sphereZero G)
          (StableClasses.res H (stemClass f))) :=
    congrArg (StableClasses.map (.id G ∞) (inducedSphereZeroMap H))
      (StableClasses.wirthmullerEquiv_apply _)
  rw [h1, stemClass, StableClasses.res_stableClass, StableClasses.wirthmuller_stableClass,
    StableClasses.map_stableClass_of, repClassesMap_orbitTransfer]
  refine (stemClass_smash (LinearEquiv.refl ℂ (OrbitRep H × M.Space)) (fun (_ : G) _ ↦ rfl)
    (orbitSetPoints H).indexMap f).trans ?_
  rw [stemClass_orbitSetPoints]
  rfl

/-- **The transfer element** (tom Dieck, Proposition II.(8.5), p. 157, for the transfer from `H` to
`G`): the transfer of the class of the identity in `ω₀ᴴ(S⁰; S⁰)` is the index `I(G/H)` of the
orbit. -/
theorem stemTransfer_one : stemTransfer H (StableClasses.res H 1) = stemIndex G (G ⧸ H) := by
  rw [stemTransfer_res, mul_one]

end TopComb
