module

public import TopComb.TransformationGroups.BundleExercises.ClassifyingHomomorphisms
public import TopComb.TransformationGroups.BundleExercises.ActingSubgroups
public import TopComb.TransformationGroups.BundleExercises.FixedPointComponents
public import TopComb.TransformationGroups.LashofComparison
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import TopComb.TransformationGroups.OrbitCategories

/-!
# The homomorphism (8.20) for an orbit `G/H`

Let `G` be a compact Lie group, `H` a closed subgroup and `A` an abelian compact Lie group. The
homomorphism `[G/H, B(G, A)]_G → [EG ×_G G/H, BA]` of (8.20) in Chapter I of T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), is identified with `B : Hom(H, A) → [BH, BA]`,
`ρ ↦ [Bρ]`, as in (8.22), Exercise 14. By the theorem of Lashof, May and Segal, (8.21), the map `B`
is an isomorphism.

* `AbelianBundle.orbitBorelMap`, `AbelianBundle.exists_orbitBorelEquiv`: the homotopy equivalence
  `BH → EG ×_G G/H`;
* `AbelianBundle.alphaHomotopy_comp_orbitBorelMap`: the values of (8.20);
* `AbelianBundle.exists_orbitClassesEquiv`: the identification of (8.20) for `G/H` with `B`;
* `AbelianBundle.classifyingHom_subgroup_bijective`, `AbelianBundle.classifyingHom_bijective`: the
  homomorphism `B` is bijective.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function TauCeti

namespace TopComb.AbelianBundle

open TwistedBundle MilnorJoin

section Equivalence

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The inclusion `H → G` as a continuous homomorphism. -/
abbrev subgroupInclusion (H : Subgroup G) : H →ₜ* G := ⟨H.subtype, continuous_subtype_val⟩

/-- The map `BH → EG ×_G G/H`, `H x ↦ [x, H]`, where `EH → EG` is given by the inclusion. -/
def orbitBorelMap (H : Subgroup G) : C(Base H, Borel G (G ⧸ H)) where
  toFun := Quotient.lift
    (fun x => BalancedProduct.mk G (mapHom (subgroupInclusion H) x) ((1 : G) : G ⧸ H)) (by
      rintro _ x ⟨h, rfl⟩
      refine Quotient.sound ⟨(h : G), Prod.ext (mapHom_smul (subgroupInclusion H) h x).symm ?_⟩
      exact (QuotientGroup.eq.2 (by simp) : (((h : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)))
  continuous_toFun := (continuous_quotient_mk'.comp
    ((mapHom (subgroupInclusion H)).continuous.prodMk continuous_const)).quotient_lift _

/-- The formula for the map `BH → EG ×_G G/H`. -/
theorem orbitBorelMap_mk (H : Subgroup G) (x : MilnorJoin H) :
    orbitBorelMap H (proj H x) =
      BalancedProduct.mk G (mapHom (subgroupInclusion H) x) ((1 : G) : G ⧸ H) := rfl

variable [IsTopologicalGroup G]

/-- The homeomorphism `EG/H ≅ EG ×_G G/H`, `H y ↦ [y, H]`. -/
theorem exists_orbitQuotientHomeomorph (H : Subgroup G) :
    ∃ e : orbitRel.Quotient H (MilnorJoin G) ≃ₜ Borel G (G ⧸ H),
      ∀ y, e (Quotient.mk _ y) = BalancedProduct.mk G y ((1 : G) : G ⧸ H) := by
  let f : MilnorJoin G × G → orbitRel.Quotient H (MilnorJoin G) :=
    fun z => Quotient.mk _ (z.2⁻¹ • z.1)
  have hf : Continuous f :=
    continuous_quotient_mk'.comp (continuous_snd.inv.smul continuous_fst)
  let q : C(MilnorJoin G × G, Borel G (G ⧸ H)) :=
    ⟨fun z => BalancedProduct.mk G z.1 (z.2 : G ⧸ H), continuous_quotient_mk'.comp
      (continuous_fst.prodMk (QuotientGroup.continuous_mk.comp continuous_snd))⟩
  have hq : IsQuotientMap q := (isOpenQuotientMap_balancedProduct_mk (G := G) (X := MilnorJoin G)
    (Y := G ⧸ H)).isQuotientMap.comp
      (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
  have hk (z z' : MilnorJoin G × G) (h : q z = q z') : f z = f z' := by
    obtain ⟨g, hg⟩ := Quotient.exact h
    have h1 : g • z'.1 = z.1 := congrArg Prod.fst hg
    have h2 : ((g * z'.2 : G) : G ⧸ H) = z.2 := congrArg Prod.snd hg
    refine Quotient.sound ⟨⟨z.2⁻¹ * (g * z'.2), QuotientGroup.eq.1 h2.symm⟩, ?_⟩
    change (z.2⁻¹ * (g * z'.2)) • z'.2⁻¹ • z'.1 = z.2⁻¹ • z.1
    rw [← h1, smul_smul, smul_smul]
    congr 1
    group
  let k : C(MilnorJoin G, Borel G (G ⧸ H)) :=
    ⟨fun y => BalancedProduct.mk G y ((1 : G) : G ⧸ H),
      continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)⟩
  have hkc (h : H) (y : MilnorJoin G) : k (h • y) = k y := by
    refine Quotient.sound ⟨(h : G), Prod.ext rfl ?_⟩
    exact (QuotientGroup.eq.2 (by simp) : (((h : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H))
  let j : C(Borel G (G ⧸ H), orbitRel.Quotient H (MilnorJoin G)) :=
    hq.lift ⟨f, hf⟩ fun _ _ => hk _ _
  have hj (z : MilnorJoin G × G) : j (q z) = f z :=
    ContinuousMap.congr_fun (hq.lift_comp ⟨f, hf⟩ fun _ _ => hk _ _) z
  refine ⟨{ toFun := Quotient.lift k (by rintro _ y ⟨h, rfl⟩; exact hkc h y)
            invFun := j
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := k.continuous.quotient_lift _
            continuous_invFun := j.continuous }, fun _ => rfl⟩
  · rintro ⟨y⟩
    refine (hj (y, 1)).trans (congrArg (Quotient.mk _) ?_)
    change (1 : G)⁻¹ • y = y
    rw [inv_one, one_smul]
  · intro z
    obtain ⟨z, rfl⟩ := hq.surjective z
    rw [hj]
    refine Quotient.sound ⟨z.2⁻¹, Prod.ext rfl ?_⟩
    exact congrArg (QuotientGroup.mk (s := H)) (inv_mul_cancel z.2)

/-- For a closed subgroup `H` of a compact Lie group `G`, the map `BH → EG ×_G G/H` is a homotopy
equivalence. -/
theorem exists_orbitBorelEquiv [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ e : ContinuousMap.HomotopyEquiv (Base H) (Borel G (G ⧸ H)), e.toFun = orbitBorelMap H := by
  have : T2Space G := hG.1
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have hn : IsNumerablePrincipal H G := isNumerablePrincipal_iff_isFamilyNumerable.2
    (isFamilyNumerable_of_paracompactSpace (isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH)
      fun x => (Subgroup.eq_bot_iff_forall _).2 fun h hh =>
        Subtype.ext (mul_eq_right.1 (show (h : G) * x = x from hh)))
  have hu : IsUniversalPrincipal H (MilnorJoin G) :=
    isUniversalPrincipal_milnorJoin.restrictSubgroup hn
  have : ContinuousSMul H (MilnorJoin G) :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  let i : EquivariantMap H (MilnorJoin H) (MilnorJoin G) :=
    ⟨mapHom (subgroupInclusion H), mapHom_smul (subgroupInclusion H)⟩
  have hc := (isUniversalPrincipal_iff.1 hu).2
  have hc' := (isUniversalPrincipal_iff.1 (isUniversalPrincipal_milnorJoin (G := H))).2
  obtain ⟨ψ⟩ := (nonempty_map_and_homotopic_of_contractible hc' hu.1).1
  obtain ⟨⟨K⟩⟩ : Nonempty _ := ⟨(nonempty_map_and_homotopic_of_contractible hc'
    isNumerablePrincipal_milnorJoin).2 (ψ.comp i) (EquivariantMap.id H _)⟩
  obtain ⟨⟨L⟩⟩ : Nonempty _ := ⟨(nonempty_map_and_homotopic_of_contractible hc hu.1).2
    (i.comp ψ) (EquivariantMap.id H _)⟩
  obtain ⟨e, he⟩ := BorelComparison.orbit_equiv i
    ⟨i.map_smul, ψ.toContinuousMap, ψ.map_smul, ⟨⟨K.toHomotopy, K.prop'⟩⟩,
      ⟨⟨L.toHomotopy, L.prop'⟩⟩⟩
  obtain ⟨t, ht⟩ := exists_orbitQuotientHomeomorph H
  refine ⟨e.trans t.toHomotopyEquiv, ContinuousMap.ext ?_⟩
  rintro ⟨x⟩
  change t (e.toFun (Quotient.mk _ x)) = _
  rw [he]
  exact ht _

end Equivalence

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommGroup A]
  [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace G] [CompactSpace A]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hA : TopologicalGroup.IsFiniteDimRealLieGroup A)

local notation "B" => ClassifyingSpace G A
local notation "α₀" => (1 : G →* MulAut A)
attribute [local instance] joinBaseAction continuousAct
/-- The action of the structure group `A` on the total space of the universal `(G, A)`-bundle. -/
local instance joinStructureAct : MulAction A (JoinTotal α₀) := leftAction α₀ _
/-- The action of `G` on the total space of the universal `(G, A)`-bundle. -/
local instance joinActingAct : MulAction G (JoinTotal α₀) := rightAction α₀ _

/-- The homomorphism (8.20) on classifying maps, `[f] ↦ [u ∘ (EG ×_G f)]`, for each classifying map
`u : EG ×_G B(G, A) → BA` of the Borel construction of the universal bundle. -/
theorem alphaHomotopy_mk_of_classifiesBorel {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {u : C(BorelComparison.P G B, Base A)}
    (hu : ClassifiesBorel (joinTwisted (α := α₀) continuous_snd) u) (f : EquivariantMap G X B) :
    letI := classGroup X hG hA
    letI := ordinaryGroup (Borel G X) hA
    alphaHomotopy X hG hA (.mk f) = .mk (u.comp (BorelComparison.map f)) := by
  refine alphaHomotopy_mk hG hA ?_ f
  exact (alpha_bundleClass (joinTwisted (α := α₀) continuous_snd)).trans hu.bundleClass_eq

variable {H : Subgroup G}

/-- **(8.20) for `X = G/H`** (tom Dieck, *Transformation Groups*, (8.22), Exercise 14). Let `y` be a
point of the universal `(G, A)`-bundle with `h y = ρ(h)⁻¹ y` for `h ∈ H`, and let
`f : G/H → B(G, A)` be the `G`-map through the image of `y`; it classifies the bundle over `G/H`
which corresponds to `ρ : H → A`. The homomorphism (8.20) sends `[f]` to the class `[Bρ]`, if
`EG ×_G G/H` is identified with `BH`. -/
theorem alphaHomotopy_comp_orbitBorelMap (ρ : H →ₜ* A) {y : JoinTotal α₀}
    (hy : ∀ h : H, (h : G) • y = (ρ h)⁻¹ • y) {f : EquivariantMap G (G ⧸ H) B}
    (hf : f ((1 : G) : G ⧸ H) = joinProj α₀ y) :
    letI := classGroup (G ⧸ H) hG hA
    letI := ordinaryGroup (Borel G (G ⧸ H)) hA
    (alphaHomotopy (G ⧸ H) hG hA (.mk f)).comp (.mk (orbitBorelMap H)) =
      .mk (classifyingMap ρ) := by
  let := classGroup (G ⧸ H) hG hA
  let := ordinaryGroup (Borel G (G ⧸ H)) hA
  have : T2Space A := hA.1
  obtain ⟨u, hu⟩ := (joinNumerable (α := α₀) continuous_snd).exists_classifiesBorel
  rw [alphaHomotopy_mk_of_classifiesBorel hG hA hu]
  obtain ⟨U, hU, hUu⟩ := hu
  refine BorelComparison.Classes.mk_eq_iff.2 (homotopic_classifyingMap_of_semilinear ρ
    (F := ⟨fun x => U (BalancedProduct.mk G (mapHom (subgroupInclusion H) x) y),
      U.continuous.comp (continuous_quotient_mk'.comp
        ((mapHom (subgroupInclusion H)).continuous.prodMk continuous_const))⟩)
    (fun h x => ?_) fun x => ?_)
  · refine Eq.trans (congrArg U ?_) (hU (ρ h) _ y)
    refine Quotient.sound ⟨(h : G), Prod.ext (mapHom_smul (subgroupInclusion H) h x).symm ?_⟩
    change (h : G) • ρ h • y = y
    rw [(joinTwisted (α := α₀) continuous_snd).twist, hy]
    exact smul_inv_smul (ρ h) y
  · refine Eq.trans ?_ (hUu _ y).symm
    exact congrArg (fun b => u (BalancedProduct.mk G _ b)) hf

omit [CompactSpace A] in
/-- Each homomorphism `ρ : H → A` belongs to a point of the universal `(G, A)`-bundle, and this
point gives a `G`-map `G/H → B(G, A)`. -/
theorem exists_point_of_subgroupHom (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hA : TopologicalGroup.IsFiniteDimRealLieGroup A) (hH : IsClosed (H : Set G)) (ρ : H →ₜ* A) :
    ∃ (y : JoinTotal α₀) (f : EquivariantMap G (G ⧸ H) B),
      (∀ h : H, (h : G) • y = (ρ h)⁻¹ • y) ∧ f ((1 : G) : G ⧸ H) = joinProj α₀ y := by
  have : T2Space A := hA.1
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  let h := joinTwisted (α := α₀) continuous_snd
  have hu := (isUniversal_joinProj (α := α₀) continuous_snd).restrictActing hG hH
  obtain ⟨⟨y, hy⟩, -⟩ := hu.exists_path_of_homomorphism
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH) ρ
  refine ⟨y, (fixedPointEquiv H).symm ⟨joinProj α₀ y, fun a ha => ?_⟩, hy, ?_⟩
  · refine (h.proj_smul a y).symm.trans ((congrArg (joinProj α₀) (hy ⟨a, ha⟩)).trans ?_)
    exact h.principal.proj_smul _ y
  · exact congrArg Subtype.val ((fixedPointEquiv H).apply_symm_apply ⟨joinProj α₀ y, _⟩)

omit [CompactSpace A] in
/-- If the `G`-maps through the points `y` and `z` are `G`-homotopic, then the homomorphisms of `y`
and `z` are equal. -/
theorem eq_of_equivariantHomotopic (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hA : TopologicalGroup.IsFiniteDimRealLieGroup A) (hH : IsClosed (H : Set G)) {ρ σ : H →ₜ* A}
    {y z : JoinTotal α₀} (hy : ∀ h : H, (h : G) • y = (ρ h)⁻¹ • y)
    (hz : ∀ h : H, (h : G) • z = (σ h)⁻¹ • z) {f k : EquivariantMap G (G ⧸ H) B}
    (hf : f ((1 : G) : G ⧸ H) = joinProj α₀ y) (hk : k ((1 : G) : G ⧸ H) = joinProj α₀ z)
    (hfk : EquivariantHomotopic f k) : ρ = σ := by
  have : T2Space A := hA.1
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have hu := (isUniversal_joinProj (α := α₀) continuous_snd).restrictActing hG hH
  obtain ⟨K⟩ := hfk
  have h1 (h : H) : (h : G) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) :=
    (QuotientGroup.eq.2 (by simp) : (((h : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H))
  have hK (t : unitInterval) (h : H) :
      h • K (t, ((1 : G) : G ⧸ H)) = K (t, ((1 : G) : G ⧸ H)) :=
    ((K.prop' t (h : G) ((1 : G) : G ⧸ H)).symm.trans
      (congrArg (fun x => K (t, x)) (h1 h)) :)
  have h0 : K (0, ((1 : G) : G ⧸ H)) = joinProj α₀ y := (K.toHomotopy.apply_zero _).trans hf
  have h2 : K (1, ((1 : G) : G ⧸ H)) = joinProj α₀ z := (K.toHomotopy.apply_one _).trans hk
  have hy' (h : H) : h • joinProj α₀ y = joinProj α₀ y := h0 ▸ hK 0 h
  have hz' (h : H) : h • joinProj α₀ z = joinProj α₀ z := h2 ▸ hK 1 h
  have hj : Joined (⟨_, hy'⟩ : {b : B // ∀ h : H, h • b = b}) ⟨_, hz'⟩ :=
    ⟨⟨⟨fun t => ⟨K (t, ((1 : G) : G ⧸ H)), hK t⟩, (K.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _⟩, Subtype.ext h0, Subtype.ext h2⟩⟩
  obtain ⟨c, hc⟩ := (hu.joined_iff (isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hH)
    hy' hz' hy hz).1 hj
  exact ContinuousMonoidHom.ext fun h => by rw [hc, mul_comm c, mul_inv_cancel_right]

/-- **The identification of (8.20) for `X = G/H` with `B`** (tom Dieck, *Transformation Groups*,
(8.22), Exercise 14). Let `H` be a closed subgroup of the compact Lie group `G` and `A` an abelian
compact Lie group. There is an isomorphism `Θ : Hom(H, A) → [G/H, B(G, A)]_G` such that (8.20),
followed by the isomorphism `[EG ×_G G/H, BA] ≅ [BH, BA]` induced by the homotopy equivalence
`BH → EG ×_G G/H`, corresponds to `B`. The class `Θ(ρ)` consists of the `G`-maps through a point `y`
with `h y = ρ(h)⁻¹ y` for `h ∈ H`. -/
theorem exists_orbitClassesEquiv (hH : IsClosed (H : Set G)) :
    letI := classGroup (G ⧸ H) hG hA
    letI := ordinaryGroup (Borel G (G ⧸ H)) hA
    letI := ordinaryGroup (Base H) hA
    ∃ (Θ : (H →ₜ* A) ≃* EquivariantHomotopyClasses G (G ⧸ H) B)
      (e : ContinuousMap.HomotopyEquiv (Base H) (Borel G (G ⧸ H))),
      e.toFun = orbitBorelMap H ∧
      (∀ ρ : H →ₜ* A, (alphaHomotopy (G ⧸ H) hG hA (Θ ρ)).comp (.mk e.toFun) =
        classifyingHom hA ρ) ∧
      ∀ (ρ : H →ₜ* A) (y : JoinTotal α₀) (f : EquivariantMap G (G ⧸ H) B),
        (∀ h : H, (h : G) • y = (ρ h)⁻¹ • y) → f ((1 : G) : G ⧸ H) = joinProj α₀ y →
          Θ ρ = .mk f := by
  let := classGroup (G ⧸ H) hG hA
  let := ordinaryGroup (Borel G (G ⧸ H)) hA
  let := ordinaryGroup (Base H) hA
  have : T2Space A := hA.1
  obtain ⟨e, he⟩ := exists_orbitBorelEquiv hG hH
  choose y f hy hf using exists_point_of_subgroupHom (H := H) hG hA hH
  let r (c : EquivariantHomotopyClasses G (G ⧸ H) B) : BorelComparison.Classes (Base H) (Base A) :=
    (alphaHomotopy (G ⧸ H) hG hA c).comp (.mk e.toFun)
  have hr : Injective r := (BorelComparison.Classes.bijective_precomp e).1.comp
    (Lashof.alphaHomotopy_bijective (G ⧸ H) hG hA).1
  have hrm (c d) : r (c * d) = r c * r d := by
    change (alphaHomotopy (G ⧸ H) hG hA (c * d)).comp _ = _
    rw [map_mul]
    exact classes_mul_comp hA _ _ _
  have key (ρ : H →ₜ* A) (y : JoinTotal α₀) (f : EquivariantMap G (G ⧸ H) B)
      (hy : ∀ h : H, (h : G) • y = (ρ h)⁻¹ • y) (hf : f ((1 : G) : G ⧸ H) = joinProj α₀ y) :
      r (.mk f) = classifyingHom hA ρ := by
    change (alphaHomotopy (G ⧸ H) hG hA (.mk f)).comp (.mk e.toFun) = _
    rw [he]
    exact alphaHomotopy_comp_orbitBorelMap hG hA ρ hy hf
  let Θ : (H →ₜ* A) →* EquivariantHomotopyClasses G (G ⧸ H) B :=
    MonoidHom.mk' (fun ρ => .mk (f ρ)) fun ρ σ => hr (by
      rw [hrm, key _ _ _ (hy _) (hf _), key _ _ _ (hy _) (hf _), key _ _ _ (hy _) (hf _), map_mul])
  have hΘ : Bijective Θ := by
    refine ⟨fun ρ σ h => eq_of_equivariantHomotopic hG hA hH (hy ρ) (hy σ) (hf ρ) (hf σ)
      (EquivariantHomotopyClasses.mk_eq_mk_iff.1 h), fun c => ?_⟩
    induction c using EquivariantHomotopyClasses.ind with
    | _ k =>
      let h := joinTwisted (α := α₀) continuous_snd
      obtain ⟨z, hz⟩ := h.principal.surjective (k ((1 : G) : G ⧸ H))
      have hfix (a : H) : a • joinProj α₀ z = joinProj α₀ z := by
        rw [hz]
        exact (fixedPointEquiv H k).2 a a.2
      obtain ⟨ρ, hρ⟩ := (h.restrictActing H).exists_homomorphism hfix
      exact ⟨ρ, hr ((key ρ _ _ (hy ρ) (hf ρ)).trans (key ρ z k hρ hz.symm).symm)⟩
  exact ⟨MulEquiv.ofBijective Θ hΘ, e, he, fun ρ => key ρ _ _ (hy ρ) (hf ρ),
    fun ρ z k hz hk => hr ((key ρ _ _ (hy ρ) (hf ρ)).trans (key ρ z k hz hk).symm)⟩

/-- **`B` is an isomorphism for closed subgroups.** Let `H` be a closed subgroup of a compact Lie
group and `A` an abelian compact Lie group. The homomorphism `B : Hom(H, A) → [BH, BA]` is
bijective. -/
theorem classifyingHom_subgroup_bijective (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) :
    letI := ordinaryGroup (Base H) hA
    Bijective (classifyingHom (H := H) hA) := by
  let := classGroup (G ⧸ H) hG hA
  let := ordinaryGroup (Borel G (G ⧸ H)) hA
  let := ordinaryGroup (Base H) hA
  obtain ⟨Θ, e, -, h, -⟩ := exists_orbitClassesEquiv hG hA hH
  have := ((BorelComparison.Classes.bijective_precomp (Z := Base A) e).comp
    (Lashof.alphaHomotopy_bijective (G ⧸ H) hG hA)).comp Θ.bijective
  exact (funext h : _ = (classifyingHom (H := H) hA : (H →ₜ* A) → _)) ▸ this

/-- **`B : Hom(G, A) → [BG, BA]` is an isomorphism** (tom Dieck, *Transformation Groups*, (8.22),
Exercise 14) for each compact Lie group `G` and each abelian compact Lie group `A`. -/
theorem classifyingHom_bijective (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    letI := ordinaryGroup (Base G) hA
    Bijective (classifyingHom (H := G) hA) := by
  let := ordinaryGroup (Base G) hA
  have h := classifyingHom_subgroup_bijective (H := (⊤ : Subgroup G)) hA hG isClosed_univ
  let i : (⊤ : Subgroup G) →ₜ* G := subgroupInclusion ⊤
  let j : G →ₜ* (⊤ : Subgroup G) :=
    ⟨⟨⟨fun g => ⟨g, Subgroup.mem_top g⟩, rfl⟩, fun _ _ => rfl⟩,
      continuous_id.subtype_mk _⟩
  have hij : (classifyingMap i).comp (classifyingMap j) = .id _ := by
    apply ContinuousMap.ext
    rintro ⟨x⟩
    rfl
  have hi (ρ : G →ₜ* A) :
      classifyingMap (ρ.comp i) = (classifyingMap ρ).comp (classifyingMap i) := by
    apply ContinuousMap.ext
    rintro ⟨x⟩
    rfl
  have hj (ρ : (⊤ : Subgroup G) →ₜ* A) :
      classifyingMap (ρ.comp j) = (classifyingMap ρ).comp (classifyingMap j) := by
    apply ContinuousMap.ext
    rintro ⟨x⟩
    rfl
  refine ⟨fun ρ σ hρσ => ?_, fun c => ?_⟩
  · have h1 : ρ.comp i = σ.comp i := h.1 (by
      change BorelComparison.Classes.mk _ = BorelComparison.Classes.mk _
      rw [hi, hi]
      exact congrArg (BorelComparison.Classes.comp · (.mk (classifyingMap i))) hρσ)
    exact ContinuousMonoidHom.ext fun g => DFunLike.congr_fun h1 (j g)
  · obtain ⟨ρ, hρ⟩ := h.2 (c.comp (.mk (classifyingMap i)))
    refine ⟨ρ.comp j, ?_⟩
    have h2 := congrArg (BorelComparison.Classes.comp · (.mk (classifyingMap j))) hρ
    change (BorelComparison.Classes.mk (classifyingMap ρ)).comp (.mk (classifyingMap j)) =
      (c.comp (.mk (classifyingMap i))).comp (.mk (classifyingMap j)) at h2
    rw [BorelComparison.Classes.comp_assoc, BorelComparison.Classes.comp_mk (classifyingMap i),
      hij, BorelComparison.Classes.comp_id] at h2
    rw [classifyingHom_apply, hj]
    exact h2

end TopComb.AbelianBundle
