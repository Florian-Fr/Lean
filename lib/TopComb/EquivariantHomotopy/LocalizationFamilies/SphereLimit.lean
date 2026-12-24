module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalizationIso
public import TopComb.EquivariantHomotopy.StableLocalization.DirectLimits

/-!
# The localization as the direct limit of the groups of the spheres

Let `G` be a finite group, `h` an additive stable equivariant homology theory, `S` a class of
complex representations which is closed under direct sums and `E = (E₁, E₂)` a pair of classifying
spaces for the families `𝔉_∞` and `𝔉_S`. For a representation `V` of the class `S` there is, up to
homotopy, a unique map of pairs `n : (V, {‖v‖ ≥ 1}) → (E₁, E₂)`. It gives a map

`S^V ∧ X → E ∧ X`, `v ∧ x ↦ n(v) ∧ x`

(`TopComb.diskSmash`). On the fractions `x / e(V)`, `x ∈ h_{a-V}(X)`, the isomorphism
`(S⁻¹h_*(X))_a ≅ h_a(E ∧ X)` is the composite of the suspension isomorphism
`h_{a-V}(X) ≅ h_a(S^V ∧ X)` with this map
(`TopComb.StableHomologyTheory.localizationFamilyEquiv_frac`).

For a cofinal sequence `V_0 ⊂ V_1 ⊂ …` it follows that the direct limit of the groups
`h_a(S^{V_i} ∧ X) = h_a((DV_i, SV_i) × X)` is isomorphic to `h_a(E ∧ X)` by the maps induced by
`S^{V_i} ∧ X → E ∧ X` (`TopComb.StableHomologyTheory.sphereFamilyEquiv`); see T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 195.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval TauCeti OnePoint

universe u v w

namespace TopComb

open PointedGSpace

section Maps

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {S : AddSubmonoid (ComplexRepClass G)} {E : GTopPair G} {V : ComplexRep G}

/-- The pair `(V, {‖v‖ ≥ 1})`, where `‖v‖` is the invariant norm. -/
def diskPair (V : ComplexRep G) : GTopPair G := repPair (GTopPair.ofSpace PUnit.{u + 1}) V

/-- The point `v` of the pair `(V, {‖v‖ ≥ 1})`. -/
def diskPair.mk (v : V) : (diskPair V).carrier := (repPairEquiv V).symm (PUnit.unit, v)

theorem diskPair.smul_mk (g : G) (v : V) : g • diskPair.mk v = diskPair.mk (g • v) := rfl

theorem diskPair.mk_mem {v : V} (h : 1 ≤ V.gauge v) : diskPair.mk v ∈ (diskPair V).sub := .inr h

theorem isGHaloRetract_diskPair (V : ComplexRep G) : IsGHaloRetract (diskPair V).sub :=
  isGHaloRetract_repPair V isGHaloRetract_bot

variable (n : diskPair V ⟶ E) (X : PointedGSpace.{u} G)

/-- **The map `S^V ∧ X → E ∧ X`, `v ∧ x ↦ n(v) ∧ x`**, of a map of pairs
`n : (V, {‖v‖ ≥ 1}) → (E₁, E₂)`. -/
def diskSmash : (suspension V).obj X ⟶ relSmash E X :=
  (suspension V).map (RelSmash.point (GTopPair.ofSpace PUnit.{u + 1}) PUnit.unit
    (fun _ ↦ rfl) X) ≫ repPairSmash n X

theorem diskSmash_mk (v : V) (x : X) :
    (map (diskSmash n X)).1 (Smash.mk (v : OnePoint V) x) =
      RelSmash.mk E X (n.toMap (diskPair.mk v)) x := rfl

theorem diskSmash_mk_infty (x : X) :
    (map (diskSmash n X)).1 (Smash.mk (∞ : OnePoint V) x) = (relSmash E X).pt := rfl

/-- The map is natural in `X`. -/
theorem diskSmash_naturality {X Y : PointedGSpace.{u} G} (f : X ⟶ Y) :
    (suspension V).map f ≫ diskSmash n Y = diskSmash n X ≫ RelSmash.map (𝟙 E) f := by
  refine Smash.map_ext fun v x ↦ ?_
  cases v using OnePoint.rec <;> rfl

/-- Homotopic maps of pairs give homotopic maps `S^V ∧ X → E ∧ X`. -/
theorem homotopic_diskSmash {n₀ n₁ : diskPair V ⟶ E} (h : GTopPair.GHomotopic n₀ n₁) :
    Homotopic (diskSmash n₀ X) (diskSmash n₁ X) :=
  Homotopic.rfl'.comp (homotopic_repPairSmash X h)

/-- There is a map of pairs `(V, {‖v‖ ≥ 1}) → (E₁, E₂)`, if `V` belongs to `S` and `E` is a pair of
classifying spaces for `𝔉_∞` and `𝔉_S`. -/
theorem IsFamilyPair.nonempty_hom_diskPair (hE : IsFamilyPair univ (eulerFamily S) E)
    (hV : ComplexRepClass.mk V ∈ S) : Nonempty (diskPair V ⟶ E) := by
  have h0 : IsFamilyNumerable (eulerFamily S)
      (GTopPair.ofSpace (G := G) PUnit.{u + 1}).sub :=
    (hE.sub.isFamilyNumerable).comap ⟨⟨fun x ↦ x.2.elim, continuous_iff_continuousAt.2
      fun x ↦ x.2.elim⟩, fun _ x ↦ x.2.elim⟩
  obtain ⟨e, he⟩ := hE.space.exists_fixed (mem_univ _)
  exact hE.nonempty_hom (hE.space.isFamilyNumerable.comap (EquivariantMap.constOfFixed G _ e he))
    (isFamilyNumerable_repPair V hV isGHaloRetract_bot h0) (isGHaloRetract_diskPair V)

variable {n} in
/-- If `r : S^V ∧ E ∧ X → E ∧ X` is the map of a map of pairs `m : (V, {‖v‖ ≥ 1}) × E → E`, then
`S^V ∧ X → S^V ∧ E ∧ X → E ∧ X` is homotopic to `S^V ∧ X → E ∧ X`. -/
theorem IsFamilyPair.homotopic_diskSmash (hE : IsFamilyPair univ (eulerFamily S) E)
    (m : repPair E V ⟶ E) (e : E.carrier) (he : ∀ g : G, g • e = e) :
    Homotopic ((suspension V).map (RelSmash.point E e he X) ≫ repPairSmash m X)
      (diskSmash n X) := by
  let i : diskPair V ⟶ repPair E V :=
    ⟨⟨⟨fun p ↦ (repPairEquiv V).symm (e, (repPairEquiv V p).2),
      (repPairEquiv V).symm.continuous.comp
        (continuous_const.prodMk (continuous_repPair_snd V))⟩, fun g p ↦ Prod.ext (he g).symm rfl⟩,
      fun p hp ↦ hp.elim (fun h ↦ h.elim) .inr⟩
  have h1 : (suspension V).map (RelSmash.point E e he X) ≫ repPairSmash m X =
      diskSmash (i ≫ m) X := by
    refine Smash.map_ext fun v x ↦ ?_
    cases v using OnePoint.rec <;> rfl
  rw [h1]
  exact TopComb.homotopic_diskSmash X (hE.gHomotopic (isGHaloRetract_diskPair V) _ _)

end Maps

namespace StableHomologyTheory

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A] [DecidableEq A]
  {T : StableHomologyTheory.{u, u, w} C A} (hC : IsFamilyStable C)
  {S : AddSubmonoid (ComplexRepClass G)} {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair univ (eulerFamily S) E)

/-- The map `S^V ∧ X → E ∧ X` in the category `C`. -/
def diskSmashHom {V : ComplexRep G} (n : diskPair V ⟶ E) (X : C.FullSubcategory) :
    hC.suspension.obj V X ⟶ hC.smashObj E hcof X :=
  ObjectProperty.homMk (diskSmash n X.obj)

include hE in
/-- For `V` in `S` and `w ∈ h_*(S^V ∧ X)` the image in `h_*(S^V ∧ E ∧ X)` under the map induced by
`X → E ∧ X` is the image of `w` under `S^V ∧ X → E ∧ X → S^V ∧ E ∧ X`, where the second map is the
zero section. -/
theorem push_zeroHom_diskSmashHom {V : ComplexRep G} (hV : ComplexRepClass.mk V ∈ S)
    (n : diskPair V ⟶ E) (e : E.carrier) (he : ∀ g : G, g • e = e) (X : C.FullSubcategory) (w) :
    T.push (zeroHom hC.suspension V _) (T.push (diskSmashHom hC hcof n X) w) =
      T.push (suspHom hC.suspension V (pointHom hC hcof e he X)) w := by
  obtain ⟨m⟩ := hE.nonempty_hom_repPair V hV
  let r : hC.suspension.obj V (hC.smashObj E hcof X) ⟶ hC.smashObj E hcof X :=
    ObjectProperty.homMk (repPairSmash m X.obj)
  have hr : ∀ x, T.push r (T.push (zeroHom hC.suspension V _) x) = x := fun x ↦ by
    have h1 : Homotopic (zeroHom hC.suspension V (hC.smashObj E hcof X) ≫ r).hom (𝟙 _) := by
      change Homotopic (zeroSection V (relSmash E X.obj) ≫ repPairSmash m X.obj) (𝟙 _)
      rw [zeroSection_comp_repPairSmash, ← RelSmash.map_id]
      exact RelSmash.homotopic_map_left (hE.gHomotopic hE.halo _ _) X.obj
    rw [← push_comp, T.push_congr (g := 𝟙 _) h1, push_id]
  -- the zero section induces an isomorphism, whose inverse is `r_*`
  have hz : Function.Surjective (T.push (zeroHom hC.suspension V (hC.smashObj E hcof X))) := by
    intro y
    obtain ⟨y, rfl⟩ := (T.susp_bijective hC.suspension V _).2 y
    obtain ⟨y, rfl⟩ := (T.bijective_euler_relSmash V hC hcof hE hV X).2 y
    exact ⟨y, (T.susp_euler hC.suspension V _ y).symm⟩
  obtain ⟨y, hy⟩ := hz (T.push (suspHom hC.suspension V (pointHom hC hcof e he X)) w)
  rw [← hy]
  refine congrArg _ ?_
  rw [← hr y, hy, ← push_comp]
  exact DFunLike.congr_fun (T.push_congr (hE.homotopic_diskSmash X.obj m e he).symm) w

variable (hT : T.IsAdditive) (e : E.carrier) (he : ∀ g : G, g • e = e)

/-- **The isomorphism `(S⁻¹h_*(X))_a ≅ h_a(E ∧ X)` on fractions**: the fraction `x / e(V)` of
`x ∈ h_{a-V}(X)` is mapped to the image of `x` under the suspension isomorphism
`h_{a-V}(X) ≅ h_a(S^V ∧ X)` and the map `S^V ∧ X → E ∧ X`. -/
theorem localizationFamilyEquiv_frac {V : ComplexRep G} (hV : ComplexRepClass.mk V ∈ S)
    (n : diskPair V ⟶ E) (X : C.FullSubcategory) (a : A)
    (x : (T.h (a + -T.ρ V.repClass)).obj X) (z : T.localizedPiece hC.suspension S X a)
    (hz : (z : T.Localized hC.suspension S X) = (T.eulerAction hC.suspension X).frac
      (.of (fun a ↦ (T.h a).obj X) _ x) ⟨.mk V, hV⟩) :
    localizationFamilyEquiv hC hcof hE hT e he X a z =
      (T.h a).map (diskSmashHom hC hcof n X) (T.suspEquiv hC.suspension X a V x) := by
  refine (bijective_toLocalizedPiece_smashObj hC hcof hE X a).1 (Subtype.ext ?_)
  rw [toLocalizedPiece_localizationFamilyEquiv, coe_localizedPieceMap, hz]
  refine (T.localizedPush_frac hC.suspension S _ _ _).trans ?_
  have h1 : T.push (pointHom hC hcof e he X) (.of (fun a ↦ (T.h a).obj X) _ x) =
      (T.eulerAction hC.suspension (hC.smashObj E hcof X)).op (.mk V)
        (.of (fun a ↦ (T.h a).obj (hC.smashObj E hcof X)) a
          ((T.h a).map (diskSmashHom hC hcof n X) (T.suspEquiv hC.suspension X a V x))) := by
    refine T.susp_injective hC.suspension V _ ?_
    rw [eulerAction_op, susp_euler, susp_naturality, ← T.push_of, of_suspEquiv]
    exact (push_zeroHom_diskSmashHom hC hcof hE hV n e he X _).symm
  rw [h1]
  exact (T.eulerAction hC.suspension _).frac_op _ 0 ⟨_, hV⟩ (zero_add _).symm

/-! ### Cofinal sequences -/

variable (c : CofinalSequence S) (X : C.FullSubcategory) (a : A)

/-- **The second direct limit** (T. tom Dieck, *Transformation Groups*, p. 195): the direct limit of
the groups `h_a(S^{V_i} ∧ X) = h_a((DV_i, SV_i) × X)` and the maps induced by the inclusions
`V_i ⊂ V_{i+1}` is isomorphic to `h_a[𝔉_∞, 𝔉_S](X)`. -/
def sphereFamilyEquiv :
    AddCommGroup.DirectLimit (fun i ↦ (T.h a).obj (hC.suspension.obj (c.V i) X))
      (T.sphereTransition hC.suspension c X a) ≃+ (T.h a).obj (hC.smashObj E hcof X) :=
  (T.sphereLimitEquiv hC.suspension c X a).trans
    (localizationFamilyEquiv hC hcof hE hT e he X a)

/-- On `h_a(S^{V_i} ∧ X)` the isomorphism is induced by the map `S^{V_i} ∧ X → E ∧ X` of an
arbitrary map of pairs `(V_i, {‖v‖ ≥ 1}) → (E₁, E₂)`. -/
theorem sphereFamilyEquiv_of (i : ℕ) (n : diskPair (c.V i) ⟶ E)
    (y : (T.h a).obj (hC.suspension.obj (c.V i) X)) :
    sphereFamilyEquiv hC hcof hE hT e he c X a (AddCommGroup.DirectLimit.of _ _ i y) =
      (T.h a).map (diskSmashHom hC hcof n X) y := by
  obtain ⟨x, rfl⟩ := (T.suspEquiv hC.suspension X a (c.V i)).surjective y
  exact localizationFamilyEquiv_frac hC hcof hE hT e he (c.mem i) n X a x _
    (T.sphereLimitEquiv_of hC.suspension c X a i x)

/-- **Compatibility with the canonical map**: the composite of `h_a(X) → h_a(S^{V_i} ∧ X)`, given by
the zero section, with the map to the direct limit corresponds to the map
`h_a(X) → h_a[𝔉_∞, 𝔉_S](X)` induced by `x ↦ e ∧ x`. -/
theorem sphereFamilyEquiv_zeroHom (i : ℕ) (x : (T.h a).obj X) :
    sphereFamilyEquiv hC hcof hE hT e he c X a (AddCommGroup.DirectLimit.of _ _ i
      ((T.h a).map (zeroHom hC.suspension (c.V i) X) x)) =
        (T.h a).map (pointHom hC hcof e he X) x := by
  rw [← localizationFamilyEquiv_toLocalizedPiece hC hcof hE hT e he X a x]
  exact congrArg (localizationFamilyEquiv hC hcof hE hT e he X a)
    (Subtype.ext (T.sphereLimitEquiv_of_zeroHom hC.suspension c X a i x))

end StableHomologyTheory

end TopComb
