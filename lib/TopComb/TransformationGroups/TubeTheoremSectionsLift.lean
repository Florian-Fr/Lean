module

public import TopComb.TransformationGroups.CoveringHomotopy

/-!
# Lifting cross sections along homotopies

Two tools for the local cross sections in the proof of the tube theorem (Theorem V.4.2 of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972)):

* `TopComb.exists_section_lift`: for a compact Lie group `L` acting on `Z`, a cross section
  `σ₀ : Y → Z` with isotropy groups `H` over the map `h(·, 0) : Y → Z/L` lifts along a homotopy
  `h : Y × I → Z/L` through orbits of type `L/H` to cross sections `Y × I → Z` with isotropy groups
  `H`. This is the covering homotopy theorem (Theorem II.7.3) for the `L`-space `L/H × Y`, with
  `L` acting trivially on `Y` (`TopComb.trivialMulAction`), whose orbit space is `Y`
  (`TopComb.cosetProdOrbitHomeomorph`).
* `TopComb.continuousAt_of_mem_fixedPoints`: a map into an `L`-space, `L` compact, is continuous
  at a point sent to a fixed point as soon as its composite with the orbit map is (the argument
  of Lemma II.7.2).
-/

@[expose] public section

noncomputable section

open Set Filter Topology MulAction Function unitInterval

namespace TopComb

universe u v w

/-! ### The trivial action and the orbit space of `L/H × Y` -/

section Trivial

variable (L : Type*) [Group L] (Y : Type*)

/-- The trivial action of a group `L` on a type `Y`. -/
@[instance_reducible]
def trivialMulAction : MulAction L Y where
  smul _ y := y
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] trivialMulAction

theorem trivialMulAction_smul (g : L) (y : Y) : g • y = y :=
  rfl

variable {L Y}

/-- For `L` acting trivially on `Y`, the isotropy group of `(c, y)` is that of `c`. -/
theorem stabilizer_prod_trivialMulAction {C : Type*} [MulAction L C] (c : C) (y : Y) :
    stabilizer L (c, y) = stabilizer L c := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, Prod.smul_mk]
  exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩

variable [TopologicalSpace Y] (H : Subgroup L) [TopologicalSpace L]

/-- **The orbit space of `L/H × Y`** (`L` acting trivially on `Y`) is `Y`. -/
def cosetProdOrbitHomeomorph : orbitRel.Quotient L ((L ⧸ H) × Y) ≃ₜ Y where
  toFun := Quotient.lift (fun p : (L ⧸ H) × Y => p.2) fun p p' hp => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hp)
    rfl
  invFun y := Quotient.mk _ (QuotientGroup.mk 1, y)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h p =>
    obtain ⟨c, y⟩ := p
    induction c using QuotientGroup.induction_on with
    | H l =>
    refine Quotient.sound (orbitRel_apply.2 ⟨l⁻¹, ?_⟩)
    change (l⁻¹ • (QuotientGroup.mk l : L ⧸ H), l⁻¹ • y) = ((QuotientGroup.mk 1 : L ⧸ H), y)
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel, trivialMulAction_smul]
  right_inv _ := rfl
  continuous_toFun := continuous_snd.quotient_lift _
  continuous_invFun := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

theorem cosetProdOrbitHomeomorph_mk (p : (L ⧸ H) × Y) :
    cosetProdOrbitHomeomorph H (Quotient.mk _ p) = p.2 :=
  rfl

end Trivial

attribute [local instance] trivialMulAction

/-! ### Lifting cross sections -/

section Lift

variable {L : Type u} [Group L] [TopologicalSpace L]
  {Z : Type v} [TopologicalSpace Z] [MulAction L Z] [ContinuousSMul L Z]
  {Y : Type w} [TopologicalSpace Y]

/-- The map `L/H × Y → Z`, `(l H, y) ↦ l σ₀(y)`, for a cross section `σ₀` fixed by `H`. -/
def cosetSectionMap [IsTopologicalGroup L] {H : Subgroup L} (σ₀ : C(Y, Z))
    (hσ₀ : ∀ y, H ≤ stabilizer L (σ₀ y)) : EquivariantMap L ((L ⧸ H) × Y) Z where
  toFun p := Quotient.liftOn' p.1 (fun l => l • σ₀ p.2) fun a b hab => by
    have h : a⁻¹ * b ∈ stabilizer L (σ₀ p.2) := hσ₀ p.2 (QuotientGroup.leftRel_apply.1 hab)
    rw [mem_stabilizer_iff, mul_smul] at h
    calc a • σ₀ p.2 = a • (a⁻¹ • b • σ₀ p.2) := by rw [h]
      _ = b • σ₀ p.2 := smul_inv_smul a _
  continuous_toFun := by
    have hq : IsQuotientMap (Prod.map (QuotientGroup.mk : L → L ⧸ H) (id : Y → Y)) :=
      (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
    exact hq.continuous_iff.2 (continuous_fst.smul (σ₀.continuous.comp continuous_snd))
  map_smul' g p := by
    obtain ⟨c, y⟩ := p
    induction c using QuotientGroup.induction_on with
    | H l =>
    change (g * l) • σ₀ y = g • l • σ₀ y
    rw [mul_smul]

theorem cosetSectionMap_mk [IsTopologicalGroup L] {H : Subgroup L} (σ₀ : C(Y, Z))
    (hσ₀ : ∀ y, H ≤ stabilizer L (σ₀ y)) (l : L) (y : Y) :
    cosetSectionMap σ₀ hσ₀ (QuotientGroup.mk l, y) = l • σ₀ y :=
  rfl

variable [CompactSpace L] [T2Space Z] [T2Space Y]

/-- **Lifting cross sections along a homotopy.** Let `L` be a compact Lie group, `Z` a Hausdorff
`L`-space, `Y` a Hausdorff hereditarily paracompact space and `h : Y × I → Z/L` a homotopy
through orbits of type `L/H`, `H` closed. A cross section `σ₀ : Y → Z` of `h(·, 0)` with isotropy
groups `H` extends to a cross section `c : Y × I → Z` of `h` with isotropy groups `H`. This is the
covering homotopy theorem (Bredon, *Introduction to Compact Transformation Groups*,
Theorem II.7.3 (p. 97)) for the `L`-space `L/H × Y`, starting at `(l H, y) ↦ l σ₀(y)`. -/
theorem exists_section_lift (hL : TopologicalGroup.IsFiniteDimRealLieGroup L) {H : Subgroup L}
    (hH : IsClosed (H : Set L)) (hY : HereditarilyParacompact Y) (σ₀ : C(Y, Z))
    (hσ₀ : ∀ y, stabilizer L (σ₀ y) = H) (h : C(Y × I, orbitRel.Quotient L Z))
    (h0 : ∀ y, h (y, 0) = Quotient.mk _ (σ₀ y))
    (htype : ∀ y t, orbitStructure L (h (y, t)) = OrbitType.mk H) :
    ∃ c : C(Y × I, Z), (∀ y t, Quotient.mk _ (c (y, t)) = h (y, t)) ∧
      (∀ y t, stabilizer L (c (y, t)) = H) ∧ ∀ y, c (y, 0) = σ₀ y := by
  have := hL.isTopologicalGroup
  have : IsClosed (H : Set L) := hH
  have : ContinuousSMul L Y := ⟨continuous_snd⟩
  set e := cosetProdOrbitHomeomorph H (Y := Y)
  have hσ₀' : ∀ y, H ≤ stabilizer L (σ₀ y) := fun y => (hσ₀ y).ge
  set f := cosetSectionMap σ₀ hσ₀'
  let F' : C(orbitRel.Quotient L ((L ⧸ H) × Y) × I, orbitRel.Quotient L Z) :=
    h.comp ⟨fun p => (e p.1, p.2), (e.continuous.comp continuous_fst).prodMk continuous_snd⟩
  have htypeX : ∀ q : orbitRel.Quotient L ((L ⧸ H) × Y), orbitStructure L q = OrbitType.mk H := by
    intro q
    induction q using Quotient.inductionOn with
    | h p =>
    obtain ⟨c, y⟩ := p
    induction c using QuotientGroup.induction_on with
    | H l =>
    have hp : ((QuotientGroup.mk l : L ⧸ H), y) = l • ((QuotientGroup.mk 1 : L ⧸ H), y) := by
      rw [Prod.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, trivialMulAction_smul]
    rw [orbitStructure_mk, hp, orbitTypeOf_smul, orbitTypeOf, stabilizer_prod_trivialMulAction,
      MulAction.stabilizer_quotient]
  have hF' : ∀ q t, orbitStructure L (F' (q, t)) = orbitStructure L q := fun q t => by
    rw [htypeX]
    exact htype _ _
  have hF'0 : ∀ q, F' (q, 0) = orbitSpaceMap f f.map_smul q := by
    intro q
    induction q using Quotient.inductionOn with
    | h p =>
    obtain ⟨c, y⟩ := p
    induction c using QuotientGroup.induction_on with
    | H l =>
    change h (y, 0) = Quotient.mk _ (f (QuotientGroup.mk l, y))
    rw [h0, cosetSectionMap_mk, quotient_mk_orbitRel_smul]
  obtain ⟨F, hFG, hFc, hF0⟩ := exists_covering_homotopy hL (hY.of_homeomorph e.symm) f F' hF' hF'0
  let ι : C(Y × I, ((L ⧸ H) × Y) × I) :=
    ⟨fun p => ((QuotientGroup.mk 1, p.1), p.2),
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd⟩
  refine ⟨F.comp ι, fun y t => hFc _ t, fun y t => ?_, fun y => ?_⟩
  · have hle : H ≤ stabilizer L (F (ι (y, t))) := fun k hk => by
      rw [mem_stabilizer_iff]
      change k • F ((QuotientGroup.mk 1, y), t) = F ((QuotientGroup.mk 1, y), t)
      rw [← hFG, Prod.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
        trivialMulAction_smul,
        QuotientGroup.eq.2 (by rw [mul_one]; exact H.inv_mem hk)]
    have htyp : OrbitType.mk (stabilizer L (F (ι (y, t)))) = OrbitType.mk H := by
      rw [← orbitTypeOf, ← orbitStructure_mk, hFc]
      exact htype _ _
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 htyp
    exact eq_of_le_of_map_conj_eq hH hle ha
  · change F ((QuotientGroup.mk 1, y), 0) = σ₀ y
    rw [hF0, cosetSectionMap_mk, one_smul]

end Lift

/-! ### Continuity at fixed points -/

/-- **Continuity at a fixed point.** Let a compact group `L` act on `Z`. A map `f : X → Z` sending
`x` to a fixed point is continuous at `x` as soon as its composite with the orbit map `Z → Z/L`
is: the invariant open sets `π⁻¹(N)` form a basis of neighbourhoods of a fixed point (the argument
of Lemma II.7.2 of Bredon, *Introduction to Compact Transformation Groups* (p. 96)). -/
theorem continuousAt_of_mem_fixedPoints {L Z X : Type*} [Group L] [TopologicalSpace L]
    [CompactSpace L] [TopologicalSpace Z] [MulAction L Z] [ContinuousSMul L Z]
    [TopologicalSpace X] {f : X → Z} {x : X}
    (hf : ContinuousAt (fun x => Quotient.mk (orbitRel L Z) (f x)) x)
    (hx : f x ∈ fixedPoints L Z) : ContinuousAt f x := by
  intro V hV
  obtain ⟨V', hV'V, hV'o, hxV'⟩ := mem_nhds_iff.1 hV
  set N : Set Z := {y | ∀ g : L, g • y ∈ V'}
  have hNo : IsOpen N := TauCeti.isOpen_setOf_forall_smul_mem hV'o
  have hfN : f x ∈ N := fun g => by rw [hx g]; exact hxV'
  have hMo : IsOpen (Quotient.mk (orbitRel L Z) '' N) :=
    isOpenQuotientMap_quotientMk.isOpenMap _ hNo
  refine Filter.mem_map.2 (Filter.mem_of_superset (hf (hMo.mem_nhds (mem_image_of_mem _ hfN)))
    fun x' hx' => hV'V ?_)
  obtain ⟨y, hy, hyx⟩ := hx'
  obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hyx.symm))
  rw [← hg]
  exact hy g

end TopComb
