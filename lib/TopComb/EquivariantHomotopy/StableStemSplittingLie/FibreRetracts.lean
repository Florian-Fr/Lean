module

public import TopComb.EquivariantRetracts.Pullback
public import TopComb.EquivariantHomotopy.StableStemSplittingLie.InductionHomomorphisms

/-!
# Fibres of compact `G`-ENRs over orbits

Let `G` be a compact Lie group, `K` a closed subgroup and `Y` a `G`-space.

* `TopComb.isGENR_fibre`: for a `G`-map `p : Z → G/K` from a `G`-ENR, a compact Lie group `Γ` acting
  through a homomorphism `φ : Γ → G` and a point `q ∈ G/K` which is fixed by `Γ`, the fibre
  `p⁻¹(q)` is a `Γ`-ENR.
* `TopComb.RetractClassGroupOver.sliceEquiv`: the isomorphism `U(G; G/K × Y) ≅ U(K; Y)` for a
  compact Hausdorff `G`-space `Y`, which maps the class of `(p, r) : Z → G/K × Y` to the class of
  the restriction `p⁻¹(eK) → Y` of `r` to the fibre. The inverse maps the class of `f : Y' → Y` to
  the class of `G ×_K Y' → G/K × Y`, `[g, y] ↦ (gK, g f(y))`.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(1.21), p. 235, where the
isomorphism `U(H; X) ≅ U(G; G ×_H X)` is constructed.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

namespace TopComb

attribute [local instance] finiteFixedOrbits_of_fact

/-! ### Fibres -/

section Fibre

variable {Γ G : Type*} [Group Γ] [TopologicalSpace Γ] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The fibres of a `G`-ENR over an orbit** `G/K` are equivariant Euclidean neighbourhood retracts
for each compact Lie group which acts through a homomorphism to `G` and fixes the point of the
orbit. -/
theorem isGENR_fibre (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) [CompactSpace Γ]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (φ : Γ →ₜ* G)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) {Z : Type*} [TopologicalSpace Z] [MulAction G Z]
    [MulAction Γ Z] (hφ : ∀ (γ : Γ) (z : Z), γ • z = φ γ • z) (hZ : IsGENR G Z) {p : Z → G ⧸ K}
    (hp : Continuous p) (hpg : ∀ (g : G) z, p (g • z) = g • p z) {q : G ⧸ K}
    (hq : ∀ γ : Γ, φ γ • q = q) (F : SubMulAction Γ Z) (hF : ∀ z, z ∈ F ↔ p z = q) :
    IsGENR Γ F := by
  have : T2Space (G ⧸ K) := inferInstance
  obtain ⟨W, u, hW, hΔ, hWi, huc, hu, hu1, hui⟩ := exists_transport_near_diagonal hG (T := G ⧸ K)
  let S : SubMulAction Γ Z :=
    { carrier := {z | (p z, q) ∈ W}
      smul_mem' := fun γ z hz ↦ by
        have h1 : ((φ γ • p z, φ γ • q) : (G ⧸ K) × (G ⧸ K)) ∈ W := hWi (φ γ) _ hz
        rw [hq] at h1
        change (p (γ • z), q) ∈ W
        rwa [hφ, hpg] }
  have hS : IsOpen (S : Set Z) := hW.preimage (hp.prodMk continuous_const)
  have hSu : Continuous fun z : S ↦ u (p z.1, q) :=
    huc.comp_continuous ((hp.comp continuous_subtype_val).prodMk continuous_const) fun z ↦ z.2
  have := hZ.continuousSMul
  have hSc : Continuous fun z : S ↦ u (p z.1, q) • z.1 := hSu.smul continuous_subtype_val
  have hSp : ∀ z : S, u (p z.1, q) • z.1 ∈ F := fun z ↦ by
    rw [hF, hpg]
    exact hu _ z.2
  have hFS : ∀ z : F, z.1 ∈ S := fun z ↦ by
    change (p z.1, q) ∈ W
    rw [(hF _).1 z.2]
    exact hΔ _
  have h0 : IsGENR Γ Z := hZ.of_monoidHom φ.toMonoidHom φ.continuous_toFun fun γ z ↦ (hφ γ z).symm
  refine (h0.of_isOpen hΓ S hS).of_retract
    (i := fun z ↦ ⟨z.1, hFS z⟩)
    (p := fun z ↦ ⟨u (p z.1, q) • z.1, hSp z⟩)
    (continuous_subtype_val.subtype_mk hFS) (hSc.subtype_mk hSp) (fun z ↦ Subtype.ext ?_)
    (fun γ z ↦ rfl) (fun γ z ↦ Subtype.ext ?_)
  · change u (p z.1, q) • z.1 = z.1
    rw [(hF _).1 z.2, hu1, one_smul]
  · change u (p (γ • z.1), q) • γ • z.1 = γ • u (p z.1, q) • z.1
    have h1 : u (φ γ • p z.1, φ γ • q) = φ γ * u (p z.1, q) * (φ γ)⁻¹ := hui (φ γ) _ z.2
    rw [hq] at h1
    rw [hφ, hφ, hpg, h1, smul_smul, smul_smul]
    congr 1
    group

end Fibre

/-! ### The product of an orbit with a space -/

section Slice

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The `G`-space `G/K × Y`. -/
def orbitProduct (K : Subgroup G) (Y : GSpaceCat.{0} G) : GSpaceCat.{0} G := ⟨(G ⧸ K) × Y⟩

variable {K : Subgroup G} {Y : GSpaceCat.{0} G}

/-- The projection `G/K × Y → G/K`. -/
def orbitProduct.fst (K : Subgroup G) (Y : GSpaceCat.{0} G) : orbitProduct K Y ⟶ cosetSpace K :=
  ⟨⟨Prod.fst, continuous_fst⟩, fun _ _ ↦ rfl⟩

/-- The projection `G/K × Y → Y`. -/
def orbitProduct.snd (K : Subgroup G) (Y : GSpaceCat.{0} G) : orbitProduct K Y ⟶ Y :=
  ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ ↦ rfl⟩

/-- The `G`-map `(p, r) : Z → G/K × Y`. -/
def orbitProduct.lift {Z : GSpaceCat.{0} G} (p : Z ⟶ cosetSpace K) (r : Z ⟶ Y) :
    Z ⟶ orbitProduct K Y :=
  ⟨⟨fun z ↦ (p.toFun z, r.toFun z), p.toFun.continuous.prodMk r.toFun.continuous⟩,
    fun g z ↦ Prod.ext (p.map_smul g z) (r.map_smul g z)⟩

/-- The fibre `p⁻¹(q)` of a `G`-map `p : Z → G/K` over a point `q` which is fixed by the image of
`φ : Γ → G`, as a `Γ`-space. -/
def orbitFibre {Γ : Type} [Group Γ] [TopologicalSpace Γ] (φ : Γ →ₜ* G) {Z : GSpaceCat.{0} G}
    (p : Z ⟶ cosetSpace K) (q : G ⧸ K) (hq : ∀ γ : Γ, φ γ • q = q) : GSpaceCat.{0} Γ :=
  let F : SubMulAction Γ (GSpaceCat.res φ Z) :=
    { carrier := {z | p.toFun z = q}
      smul_mem' := fun γ (z : Z) hz ↦ by
        change p.toFun (φ γ • z) = q
        rw [p.map_smul, show p.toFun z = q from hz]
        exact hq γ }
  have h : Continuous fun a : Γ × F ↦ a.1 • a.2.1 :=
    continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
  have : ContinuousSMul Γ F := ⟨h.subtype_mk fun a ↦ F.smul_mem' a.1 a.2.2⟩
  ⟨F⟩

/-- The inclusion of the fibre `p⁻¹(q)`. -/
def fibreInclusion {Γ : Type} [Group Γ] [TopologicalSpace Γ] (φ : Γ →ₜ* G) {Z : GSpaceCat.{0} G}
    (p : Z ⟶ cosetSpace K) (q : G ⧸ K) (hq : ∀ γ : Γ, φ γ • q = q) : C(orbitFibre φ p q hq, Z) where
  toFun z := z.1
  continuous_toFun := by
    have h : Continuous fun z : {z : Z | p.toFun z = q} ↦ z.1 := continuous_subtype_val
    exact h

variable [CompactSpace G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- **The fibre of a compact `G`-ENR** `(p, r) : Z → G/K × Y` over a point `q ∈ G/K` which is fixed
by the image of `φ : Γ → G`, as a compact `Γ`-ENR over `Y`. -/
def CompactGENROver.fibre {Γ : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    [hΓ : Fact (TopologicalGroup.IsFiniteDimRealLieGroup Γ)] (φ : Γ →ₜ* G)
    (hK : IsClosed (K : Set G)) (Z : CompactGENROver (orbitProduct K Y)) (q : G ⧸ K)
    (hq : ∀ γ : Γ, φ γ • q = q) : CompactGENROver (GSpaceCat.res φ Y) where
  space := orbitFibre φ (Z.map ≫ orbitProduct.fst K Y) q hq
  map := ⟨⟨fun z ↦ (Z.map.toFun z.1).2, by
    have h : Continuous fun z : {z : Z.space | (Z.map.toFun z).1 = q} ↦ (Z.map.toFun z.1).2 :=
      (continuous_snd.comp Z.map.toFun.continuous).comp continuous_subtype_val
    exact h⟩, fun γ z ↦ congrArg Prod.snd (Z.map.map_smul (φ γ) z.1)⟩
  compact := by
    have : T2Space (G ⧸ K) := inferInstance
    have h : IsClosed {z : Z.space | (Z.map.toFun z).1 = q} :=
      (isClosed_singleton (x := q)).preimage (continuous_fst.comp Z.map.toFun.continuous)
    exact isCompact_iff_compactSpace.1 h.isCompact
  isGENR := by
    let _ : MulAction Γ Z.space := MulAction.compHom Z.space φ.toMonoidHom
    exact isGENR_fibre hΓ.out hG.out φ hK (fun _ _ ↦ rfl) Z.isGENR
      (continuous_fst.comp Z.map.toFun.continuous)
        (fun g z ↦ congrArg Prod.fst (Z.map.map_smul g z)) hq _ fun _ ↦ Iff.rfl

/-! ### The isomorphism -/

omit [CompactSpace G] hG in
/-- The `G`-map `G ×_K A → X`, `[g, a] ↦ F(g, a)`, of a continuous map `F : G × A → X` with
`F(g k, a) = F(g, k a)` and `F(g g', a) = g F(g', a)`. -/
def inducedLift {A : GSpaceCat.{0} K} {X : GSpaceCat.{0} G} (F : G → A → X)
    (hF : ∀ (g : G) (k : K) (a : A), F (g * k) a = F g (k • a))
    (hc : Continuous fun p : G × A ↦ F p.1 p.2) (hg : ∀ (g g' : G) a, F (g * g') a = g • F g' a) :
    GSpaceCat.induce K A ⟶ X where
  toFun := ⟨TwistedProduct.lift F hF, TwistedProduct.continuous_lift hc⟩
  map_smul g z := by
    obtain ⟨g', a, rfl⟩ := TwistedProduct.mk_surjective z
    refine (congrArg (TwistedProduct.lift F hF) (TwistedProduct.smul_mk g g' a)).trans ?_
    exact (TwistedProduct.lift_mk F hF (g * g') a).trans ((hg g g' a).trans
      (congrArg (g • ·) (TwistedProduct.lift_mk F hF g' a)).symm)

omit [CompactSpace G] hG in
theorem inducedLift_mk {A : GSpaceCat.{0} K} {X : GSpaceCat.{0} G} {F : G → A → X}
    (hF : ∀ (g : G) (k : K) (a : A), F (g * k) a = F g (k • a))
    (hc : Continuous fun p : G × A ↦ F p.1 p.2) (hg : ∀ (g g' : G) a, F (g * g') a = g • F g' a)
    (g : G) (a : A) : (inducedLift F hF hc hg).toFun (TwistedProduct.mk g a) = F g a :=
  TwistedProduct.lift_mk F hF g a

omit [CompactSpace G] hG [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The cosets of `g k` and `g` agree for `k ∈ K`. -/
theorem coe_mul_subgroup (g : G) (k : K) : ((g * k : G) : G ⧸ K) = g :=
  QuotientGroup.eq.2 (by rw [mul_inv_rev, inv_mul_cancel_right]; exact K.inv_mem k.2)

omit [CompactSpace G] hG in
variable (K Y) in
/-- The `G`-map `G ×_K Y → G/K × Y`, `[g, y] ↦ (gK, g y)`. -/
def shearMap : GSpaceCat.induce K (GSpaceCat.res (subgroupInclusionHom K) Y) ⟶ orbitProduct K Y :=
  orbitProduct.lift (inducedLift (X := cosetSpace K) (fun g _ ↦ (g : G ⧸ K))
    (fun g k _ ↦ coe_mul_subgroup g k) (continuous_quotient_mk'.comp continuous_fst)
      fun _ _ _ ↦ rfl) (GSpaceCat.inducedAction Y K)

omit [CompactSpace G] hG in
theorem shearMap_mk (g : G) (y : Y) :
    (shearMap K Y).toFun (TwistedProduct.mk g y) = ((g : G ⧸ K), g • y) :=
  Prod.ext (inducedLift_mk (A := GSpaceCat.res (subgroupInclusionHom K) Y)
    (X := cosetSpace K) _ _ _ g y) (GSpaceCat.inducedAction_mk g y)

omit [CompactSpace G] hG in
theorem bijective_shearMap : Function.Bijective (shearMap K Y).toFun := by
  refine ⟨fun a b h ↦ ?_, fun ⟨q, y⟩ ↦ ?_⟩
  · obtain ⟨g, (y : Y), rfl⟩ := TwistedProduct.mk_surjective a
    obtain ⟨g', (y' : Y), rfl⟩ := TwistedProduct.mk_surjective b
    replace h := (shearMap_mk g y).symm.trans (h.trans (shearMap_mk g' y'))
    have h1 := QuotientGroup.eq.1 (congrArg Prod.fst h)
    have h2 : g • y = g' • y' := congrArg Prod.snd h
    refine TwistedProduct.mk_eq_mk_iff.2 ⟨⟨g⁻¹ * g', h1⟩, by simp, ?_⟩
    change y = (g⁻¹ * g') • y'
    rw [mul_smul, ← h2, inv_smul_smul]
  · induction q using QuotientGroup.induction_on with | H g => ?_
    exact ⟨TwistedProduct.mk g (g⁻¹ • y), (shearMap_mk g _).trans (Prod.ext rfl
      (smul_inv_smul g y))⟩

namespace RetractClassGroupOver

variable [T2Space G]

/-- An equivariant bijection between compact Hausdorff spaces `X → X'` induces a bijection
`U(G; X) → U(G; X')`. -/
theorem bijective_map_of_bijective {X X' : GSpaceCat.{0} G} [CompactSpace X] [T2Space X']
    (φ : X ⟶ X') (hφ : Function.Bijective φ.toFun) : Function.Bijective (map φ) := by
  let e : X ≃ₜ X' := (Continuous.isClosedEmbedding φ.toFun.continuous
    hφ.1).isEmbedding.toHomeomorphOfSurjective hφ.2
  let ψ : X' ⟶ X := ⟨e.symm, fun g x ↦ e.injective (by
    refine (e.apply_symm_apply _).trans (Eq.trans ?_ (φ.map_smul g (e.symm x)).symm)
    exact congrArg (g • ·) (e.apply_symm_apply x).symm)⟩
  refine Function.bijective_iff_has_inverse.2 ⟨map ψ, fun a ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨Z, rfl⟩ := of_surjective a
    rw [map_of, map_of]
    exact of_eq_of_bijective (𝟙 _) Function.bijective_id fun z ↦
      (e.symm_apply_apply (Z.map.toFun z)).symm
  · obtain ⟨Z, rfl⟩ := of_surjective a
    rw [map_of, map_of]
    exact of_eq_of_bijective (𝟙 _) Function.bijective_id fun z ↦
      (e.apply_symm_apply (Z.map.toFun z)).symm

variable [CompactSpace K] [hKL : Fact (TopologicalGroup.IsFiniteDimRealLieGroup K)]

variable (Y) in
/-- The homomorphism `U(K; Y) → U(G; G/K × Y)`, `[f : Y' → Y] ↦ [G ×_K Y' → G/K × Y]`,
`[g, y] ↦ (gK, g f(y))`. -/
def orbitInduction (hK : IsClosed (K : Set G)) :
    RetractClassGroupOver (GSpaceCat.res (subgroupInclusionHom K) Y) →+
      RetractClassGroupOver (orbitProduct K Y) :=
  (map (shearMap K Y)).comp (induceEquiv _ hK).toAddMonoidHom

theorem orbitInduction_of (hK : IsClosed (K : Set G))
    (Z : CompactGENROver (GSpaceCat.res (subgroupInclusionHom K) Y)) :
    orbitInduction Y hK (of Z) = of ((Z.induce hK).comp (shearMap K Y)) := by
  refine (congrArg (map (shearMap K Y)) (induceEquiv_of hK Z)).trans ?_
  rw [map_of]

theorem bijective_orbitInduction [CompactSpace Y] [T2Space Y] (hK : IsClosed (K : Set G)) :
    Function.Bijective (orbitInduction Y hK) := by
  have h1 : CompactSpace (GSpaceCat.induce K (GSpaceCat.res (subgroupInclusionHom K) Y)) := by
    have : CompactSpace (GSpaceCat.res (subgroupInclusionHom K) Y) :=
      inferInstanceAs (CompactSpace Y)
    exact inferInstanceAs (CompactSpace (TwistedProduct K (GSpaceCat.res _ Y)))
  have h2 : T2Space (orbitProduct K Y) := inferInstanceAs (T2Space ((G ⧸ K) × Y))
  exact (bijective_map_of_bijective _ bijective_shearMap).comp (induceEquiv _ hK).bijective

variable (Y) in
/-- **The isomorphism** `U(G; G/K × Y) ≅ U(K; Y)` for a closed subgroup `K` of a compact Lie group
`G` and a compact Hausdorff `G`-space `Y`. -/
def sliceEquiv [CompactSpace Y] [T2Space Y] (hK : IsClosed (K : Set G)) :
    RetractClassGroupOver (orbitProduct K Y) ≃+
      RetractClassGroupOver (GSpaceCat.res (subgroupInclusionHom K) Y) :=
  (AddEquiv.ofBijective (orbitInduction Y hK) (bijective_orbitInduction hK)).symm

omit [CompactSpace G] hG [T2Space G] [CompactSpace K] hKL [IsTopologicalGroup G] in
theorem _root_.TopComb.smul_unitCoset (k : K) :
    subgroupInclusionHom K k • ((1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K) :=
  unitCoset_mem_fixedSet K k.1 k.2

/-- **The isomorphism** `U(G; G/K × Y) ≅ U(K; Y)` maps the class of `(p, r) : Z → G/K × Y` to the
class of the restriction of `r` to the fibre `p⁻¹(eK)`. -/
theorem sliceEquiv_of [CompactSpace Y] [T2Space Y] (hK : IsClosed (K : Set G))
    (Z : CompactGENROver (orbitProduct K Y)) :
    sliceEquiv Y hK (of Z) = of (Z.fibre (subgroupInclusionHom K) hK ((1 : G) : G ⧸ K)
      smul_unitCoset) := by
  refine (AddEquiv.symm_apply_eq _).2 (Eq.trans ?_ (orbitInduction_of hK _).symm)
  let F := orbitFibre (subgroupInclusionHom K) (Z.map ≫ orbitProduct.fst K Y) ((1 : G) : G ⧸ K)
    smul_unitCoset
  let i : C(F, Z.space) := fibreInclusion _ _ _ _
  have hc : Continuous fun p : G × F ↦ p.1 • i p.2 :=
    continuous_fst.smul (i.continuous.comp continuous_snd)
  let e : GSpaceCat.induce K F ⟶ Z.space := inducedLift (fun g (z : F) ↦ g • i z)
    (fun g k z ↦ mul_smul g (k : G) (i z)) hc fun g g' z ↦ mul_smul g g' (i z)
  have he (g : G) (z : F) : e.toFun (TwistedProduct.mk g z) = g • i z := inducedLift_mk _ hc _ g z
  have hi (z : F) : (Z.map.toFun (i z)).1 = ((1 : G) : G ⧸ K) := z.2
  have hz (g : G) (z : F) : (Z.map.toFun (g • i z)).1 = (g : G ⧸ K) := by
    rw [Z.map.map_smul]
    refine (congrArg (g • ·) (hi z)).trans ?_
    exact congrArg (QuotientGroup.mk) (mul_one g)
  refine (of_eq_of_bijective (Z := (CompactGENROver.fibre (subgroupInclusionHom K) hK Z _
    smul_unitCoset).induce hK |>.comp (shearMap K Y)) e ⟨fun a b h ↦ ?_, fun z ↦ ?_⟩
      fun z ↦ ?_).symm
  · obtain ⟨g, y, rfl⟩ := TwistedProduct.mk_surjective a
    obtain ⟨g', y', rfl⟩ := TwistedProduct.mk_surjective b
    replace h := (he g y).symm.trans (h.trans (he g' y'))
    have h1 := QuotientGroup.eq.1 ((hz g y).symm.trans ((congrArg (fun z ↦ (Z.map.toFun z).1)
      h).trans (hz g' y')))
    refine TwistedProduct.mk_eq_mk_iff.2 ⟨⟨g⁻¹ * g', h1⟩, by simp, Subtype.ext ?_⟩
    change i y = (g⁻¹ * g') • i y'
    rw [mul_smul, ← h, inv_smul_smul]
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Z.map.toFun z).1
    have h1 : (Z.map.toFun (g⁻¹ • z)).1 = ((1 : G) : G ⧸ K) := by
      rw [Z.map.map_smul]
      refine (congrArg (g⁻¹ • ·) hg.symm).trans ?_
      exact congrArg QuotientGroup.mk (inv_mul_cancel g)
    exact ⟨TwistedProduct.mk g (⟨g⁻¹ • z, h1⟩ : F), (he g _).trans (smul_inv_smul g z)⟩
  · obtain ⟨g, y, rfl⟩ := TwistedProduct.mk_surjective z
    refine (congrArg Z.map.toFun (he g y)).trans ?_
    have h1 : Z.map.toFun (g • i y) = ((g : G ⧸ K), g • (Z.map.toFun (i y)).2) :=
      Prod.ext (hz g y) (congrArg Prod.snd (Z.map.map_smul g (i y)) :)
    refine h1.trans ?_
    let f := (Z.fibre (subgroupInclusionHom K) hK ((1 : G) : G ⧸ K) smul_unitCoset).map
    exact (congrArg (shearMap K Y).toFun (GSpaceCat.induceHom_mk f g y)).trans
      (shearMap_mk g (f.toFun y)) |>.symm

end RetractClassGroupOver

end Slice

end TopComb
