module

public import TopComb.TransformationGroups.InductionAdjunction
import Mathlib.Tactic.Group

/-!
# Spaces over `G/H` and the double coset formula

Induced spaces `G ×_H A` as in T. tom Dieck, *Transformation Groups* (de Gruyter, 1987),
Section I.4:

* `bijective_twistedSMul_fiber`: for a `G`-map `f : X → G/H` the map `G ×_H f⁻¹(eH) → X`,
  `[g, a] ↦ g a`, is bijective; `isHomeomorph_twistedSMul_fiber_of_hasLocalSection`: it is a
  homeomorphism if `G → G/H` has a local section at `eH` ((4.4)(ii) of the book);
* `twistedProj : G ×_H A → G/H` and the identification of its fibre over `eH` with `A`
  (`isEmbedding_mk_one_fiber`, `twistedProj_eq_one_iff`), and `restrictFiber`: `G`-maps over
  `G/H` correspond to `H`-maps of the fibres over `eH` when `X` is induced from its fibre
  (`bijective_restrictFiber`); with (4.4) this is the equivalence `H-Top ≃ G-Top_{G/H}`;
* `ComapAction φ X`: an `H`-space `X` as an `L`-space along `φ : L →* H`; for subgroups `H`, `K`
  of a discrete group `G` and `g ∈ G`, the map `K ×_L X_g → G ×_H X`, `[k, x] ↦ [k g, x]`, with
  `L = K ∩ g H g⁻¹` acting on `X_g` by `(u, x) ↦ (g⁻¹ u g) x`, is a `K`-equivariant open
  embedding onto the classes `[y, x]` with `y ∈ K g H` (`doubleCosetMap`,
  `isOpenEmbedding_doubleCosetMap`, `range_doubleCosetMap`): the double coset formula (4.6).
-/

@[expose] public section

noncomputable section

open Set Function MulAction Topology

namespace TopComb.TwistedProduct

/-! ### Spaces over `G/H` -/

section OverCosets

variable {G : Type*} [Group G] {H : Subgroup G} {X : Type*} [MulAction G X]

/-- For a `G`-map `f : X → G/H`, the map `G ×_H f⁻¹(eH) → X`, `[g, a] ↦ g a`, is bijective. -/
theorem bijective_twistedSMul_fiber (f : X → G ⧸ H)
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    Bijective (twistedSMul (fiberSubMulAction f hf)) := by
  refine ⟨twistedSMul_injective fun g s hgs => ?_, fun x => ?_⟩
  · have h1 := mem_fiberSubMulAction.mp hgs
    rw [hf, mem_fiberSubMulAction.mp s.2, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one,
      QuotientGroup.eq] at h1
    simpa using h1
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (f x)
    have hx : g⁻¹ • x ∈ fiberSubMulAction f hf := by
      rw [mem_fiberSubMulAction, hf, ← hg, MulAction.Quotient.smul_coe, smul_eq_mul,
        inv_mul_cancel]
    exact ⟨mk g ⟨_, hx⟩, by simp⟩

variable (H) in
/-- The projection `G → G/H` has a local section at `eH` (tom Dieck, *Transformation Groups*,
p. 33): a map `s`, continuous on an open neighbourhood `U` of `eH`, with `s(u) H = u` on `U`. -/
def HasLocalSection [TopologicalSpace G] : Prop :=
  ∃ U : Set (G ⧸ H), IsOpen U ∧ ((1 : G) : G ⧸ H) ∈ U ∧
    ∃ s : G ⧸ H → G, ContinuousOn s U ∧ ∀ u ∈ U, ((s u : G) : G ⧸ H) = u

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]

/-- **Spaces over `G/H` are induced if `G → G/H` has a local section** (tom Dieck,
*Transformation Groups*, (4.4)(ii)): for a `G`-map `f : X → G/H`, the map
`G ×_H f⁻¹(eH) → X`, `[g, a] ↦ g a`, is a homeomorphism. -/
theorem isHomeomorph_twistedSMul_fiber_of_hasLocalSection (hs : HasLocalSection H)
    (f : X → G ⧸ H) (hfc : Continuous f) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    IsHomeomorph (twistedSMul (fiberSubMulAction f hf)) := by
  obtain ⟨U, hUo, hU1, s, hsc, hsU⟩ := hs
  let e := Equiv.ofBijective _ (bijective_twistedSMul_fiber f hf)
  suffices hcont : Continuous e.symm from
    (Homeomorph.mk e (continuous_twistedSMul _) hcont).isHomeomorph
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (f x₀)
  let V : Set X := {x | g₀⁻¹ • f x ∈ U}
  have hVo : IsOpen V := hUo.preimage ((continuous_const_smul g₀⁻¹).comp hfc)
  have hx₀V : x₀ ∈ V := by
    change g₀⁻¹ • f x₀ ∈ U
    rw [← hg₀, MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel]
    exact hU1
  let σ : V → G := fun v => g₀ * s (g₀⁻¹ • f v)
  have hσc : Continuous σ := continuous_const.mul (hsc.comp_continuous
    ((continuous_const_smul _).comp (hfc.comp continuous_subtype_val)) fun v => v.2)
  have hσ : ∀ v : V, ((σ v : G) : G ⧸ H) = f v := fun v => by
    change ((g₀ * s (g₀⁻¹ • f v) : G) : G ⧸ H) = f v
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hsU _ v.2, smul_inv_smul]
  have hmem : ∀ v : V, (σ v)⁻¹ • (v : X) ∈ fiberSubMulAction f hf := fun v => by
    rw [mem_fiberSubMulAction, hf, ← hσ v, MulAction.Quotient.smul_coe, smul_eq_mul,
      inv_mul_cancel]
  let loc : V → TwistedProduct H (fiberSubMulAction f hf) := fun v => mk (σ v) ⟨_, hmem v⟩
  have hloc : Continuous loc := continuous_mk'.comp (hσc.prodMk
    (Continuous.subtype_mk (hσc.inv.smul continuous_subtype_val) _))
  have heq : ∀ v : V, e.symm v = loc v := fun v => by
    rw [Equiv.symm_apply_eq]
    change (v : X) = twistedSMul _ (mk (σ v) ⟨_, hmem v⟩)
    rw [twistedSMul_mk, smul_inv_smul]
  have hon : ContinuousOn e.symm V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hloc.congr fun v => (heq v).symm
  exact hon.continuousAt (hVo.mem_nhds hx₀V)

end OverCosets

section Projection

variable {G : Type*} [Group G] {H : Subgroup G} {A : Type*} [MulAction H A]

/-- The projection `G ×_H A → G/H`, `[g, a] ↦ g H`. -/
def twistedProj : TwistedProduct H A → G ⧸ H :=
  lift (fun g _ => (g : G ⧸ H)) fun g h _ => by
    rw [QuotientGroup.eq]
    simp

@[simp]
theorem twistedProj_mk (g : G) (a : A) : twistedProj (mk g a : TwistedProduct H A) = g :=
  lift_mk _ _ _ _

theorem twistedProj_smul (g : G) (z : TwistedProduct H A) :
    twistedProj (g • z) = g • twistedProj z := by
  induction z using ind with
  | hp g' a => rw [smul_mk, twistedProj_mk, twistedProj_mk, MulAction.Quotient.smul_coe,
      smul_eq_mul]

/-- The fibre of `G ×_H A → G/H` over `eH` is `{[e, a] | a ∈ A}`. -/
theorem twistedProj_eq_one_iff (z : TwistedProduct H A) :
    twistedProj z = ((1 : G) : G ⧸ H) ↔ ∃ a, z = mk 1 a := by
  induction z using ind with
  | hp g a =>
    rw [twistedProj_mk, QuotientGroup.eq]
    constructor
    · intro hg
      refine ⟨(⟨g, by simpa using H.inv_mem hg⟩ : H) • a, ?_⟩
      rw [← mk_mul_smul, one_mul]
    · rintro ⟨a', h⟩
      obtain ⟨h', hh', -⟩ := mk_eq_mk_iff.mp h
      rw [mul_one, eq_inv_of_mul_eq_one_left hh'.symm, inv_inv]
      exact h'.2

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A]

theorem continuous_twistedProj : Continuous (twistedProj : TwistedProduct H A → G ⧸ H) :=
  continuous_lift (QuotientGroup.continuous_mk.comp continuous_fst)

/-- For a closed subgroup `H`, `a ↦ [e, a]` is an embedding of `A` onto the fibre of
`G ×_H A → G/H` over `eH`. -/
theorem isEmbedding_mk_one_fiber [ContinuousSMul H A] (hH : IsClosed (H : Set G)) :
    IsEmbedding (fun a : A => (mk 1 a : TwistedProduct H A)) ∧
      range (fun a : A => (mk 1 a : TwistedProduct H A)) =
        twistedProj ⁻¹' {((1 : G) : G ⧸ H)} := by
  refine ⟨(isClosedEmbedding_mk_one hH).isEmbedding, ?_⟩
  ext z
  rw [mem_preimage, mem_singleton_iff, twistedProj_eq_one_iff]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

end Projection

section Morphisms

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {X Y : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- The restriction of a `G`-map over `G/H` to the fibres over `eH`, an `H`-map. -/
def restrictFiber {fX : X → G ⧸ H} {fY : Y → G ⧸ H}
    (hfX : ∀ (g : G) (x : X), fX (g • x) = g • fX x)
    (hfY : ∀ (g : G) (y : Y), fY (g • y) = g • fY y)
    (φ : {φ : EquivariantMap G X Y // ∀ x, fY (φ x) = fX x}) :
    EquivariantMap H (fiberSubMulAction fX hfX) (fiberSubMulAction fY hfY) where
  toFun a := ⟨φ.1 a, show fY (φ.1 a) = _ from (φ.2 a).trans a.2⟩
  continuous_toFun := (φ.1.continuous.comp continuous_subtype_val).subtype_mk _
  map_smul' h a := Subtype.ext (φ.1.map_smul (h : G) a)

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G Y] in
@[simp]
theorem restrictFiber_apply {fX : X → G ⧸ H} {fY : Y → G ⧸ H}
    (hfX : ∀ (g : G) (x : X), fX (g • x) = g • fX x)
    (hfY : ∀ (g : G) (y : Y), fY (g • y) = g • fY y)
    (φ : {φ : EquivariantMap G X Y // ∀ x, fY (φ x) = fX x})
    (a : fiberSubMulAction fX hfX) :
    (restrictFiber hfX hfY φ a : Y) = φ.1 a :=
  rfl

omit [ContinuousSMul G X] in
/-- **`G`-maps over `G/H` are `H`-maps of the fibres** (tom Dieck, *Transformation Groups*,
p. 33): if `X` is induced from its fibre over `eH` (the map `G ×_H f⁻¹(eH) → X` is a
homeomorphism, as under (4.4)), restriction to the fibres over `eH` is a bijection from the
`G`-maps `X → Y` over `G/H` to the `H`-maps between the fibres. -/
theorem bijective_restrictFiber {fX : X → G ⧸ H} {fY : Y → G ⧸ H}
    (hfX : ∀ (g : G) (x : X), fX (g • x) = g • fX x)
    (hfY : ∀ (g : G) (y : Y), fY (g • y) = g • fY y)
    (hX : IsHomeomorph (twistedSMul (fiberSubMulAction fX hfX))) :
    Bijective (restrictFiber hfX hfY) := by
  refine ⟨fun φ ψ h => ?_, fun χ => ?_⟩
  · refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
    obtain ⟨z, rfl⟩ := hX.surjective x
    induction z using ind with
    | hp g a =>
      rw [twistedSMul_mk, φ.1.map_smul, ψ.1.map_smul]
      exact congrArg (g • ·) (congrArg Subtype.val (DFunLike.congr_fun h a))
  · let e := hX.homeomorph
    let χ' : EquivariantMap H (fiberSubMulAction fX hfX) Y :=
      ⟨⟨fun a => (χ a : Y), continuous_subtype_val.comp χ.continuous⟩,
        fun h a => congrArg Subtype.val (χ.map_smul h a)⟩
    let Φ := extendInduction χ'
    have hΦe : ∀ x : X, Φ (e.symm x) = Φ (e.symm x) := fun _ => rfl
    have he : ∀ z, e z = twistedSMul (fiberSubMulAction fX hfX) z := fun _ => rfl
    have hsmul : ∀ (g : G) (x : X), e.symm (g • x) = g • e.symm x := fun g x => by
      rw [e.symm_apply_eq, he, twistedSMul_smul, ← he, e.apply_symm_apply]
    let φ : EquivariantMap G X Y :=
      ⟨⟨fun x => Φ (e.symm x), Φ.continuous.comp e.symm.continuous⟩, fun g x => by
        change Φ (e.symm (g • x)) = g • Φ (e.symm x)
        rw [hsmul, Φ.map_smul]⟩
    have hφ : ∀ x, fY (φ x) = fX x := fun x => by
      obtain ⟨z, rfl⟩ := e.surjective x
      induction z using ind with
      | hp g a =>
        change fY (Φ (e.symm (e (mk g a)))) = fX (e (mk g a))
        rw [e.symm_apply_apply, extendInduction_mk, hfY, he, twistedSMul_mk, hfX]
        change g • fY (χ a : Y) = g • fX (a : X)
        rw [mem_fiberSubMulAction.mp (χ a).2, mem_fiberSubMulAction.mp a.2]
    refine ⟨⟨φ, hφ⟩, DFunLike.ext _ _ fun a => Subtype.ext ?_⟩
    rw [restrictFiber_apply]
    change Φ (e.symm (a : X)) = (χ a : Y)
    have : e.symm (a : X) = mk 1 a := by
      rw [e.symm_apply_eq, he, twistedSMul_mk, one_smul]
    rw [this, extendInduction_mk, one_smul]
    rfl

end Morphisms

end TopComb.TwistedProduct

namespace TopComb

/-! ### The double coset formula -/

/-- An `H`-space `X` regarded as an `L`-space along a homomorphism `φ : L →* H`. -/
def ComapAction {L H : Type*} [Monoid L] [Monoid H] (_φ : L →* H) (X : Type*) : Type _ := X

namespace ComapAction

variable {L H : Type*} [Monoid L] [Monoid H] (φ : L →* H) (X : Type*)

instance [TopologicalSpace X] : TopologicalSpace (ComapAction φ X) := ‹TopologicalSpace X›

instance [MulAction H X] : MulAction L (ComapAction φ X) := MulAction.compHom X φ

/-- The identity `X → ComapAction φ X`. -/
def mk : X → ComapAction φ X := id

variable {φ X}

theorem mk_surjective : Surjective (mk φ X) := fun y => ⟨y, rfl⟩

theorem smul_mk [MulAction H X] (l : L) (x : X) : l • mk φ X x = mk φ X (φ l • x) :=
  rfl

instance [TopologicalSpace X] [MulAction H X] [ContinuousConstSMul H X] :
    ContinuousConstSMul L (ComapAction φ X) :=
  ⟨fun l => by
    change Continuous fun x : X => φ l • x
    exact continuous_const_smul _⟩

end ComapAction

namespace TwistedProduct

variable {G : Type*} [Group G] (H K : Subgroup G) (g : G)

/-- The subgroup `L = K ∩ g H g⁻¹` of the double coset formula, as a subgroup of `K`: the
`k ∈ K` with `g⁻¹ k g ∈ H`. -/
def doubleCosetSubgroup : Subgroup K :=
  H.comap ((MulAut.conj g⁻¹).toMonoidHom.comp K.subtype)

variable {H K g}

theorem mem_doubleCosetSubgroup {l : K} :
    l ∈ doubleCosetSubgroup H K g ↔ g⁻¹ * l * g ∈ H := by
  simp [doubleCosetSubgroup]

variable (H K g)

/-- The homomorphism `L → H`, `u ↦ g⁻¹ u g`. -/
def doubleCosetHom : doubleCosetSubgroup H K g →* H where
  toFun l := ⟨g⁻¹ * (l : K) * g, mem_doubleCosetSubgroup.1 l.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

variable {H K g}

@[simp]
theorem coe_doubleCosetHom (l : doubleCosetSubgroup H K g) :
    (doubleCosetHom H K g l : G) = g⁻¹ * ((l : K) : G) * g :=
  rfl

variable (X : Type*) [MulAction H X]

variable (H K g) in
/-- The `L`-space `X_g`: `X` with `u x = (g⁻¹ u g) x` for `u ∈ L = K ∩ g H g⁻¹`. -/
abbrev DoubleCosetSpace := ComapAction (doubleCosetHom H K g) X

variable (H K g) in
/-- The map `K ×_L X_g → G ×_H X`, `[k, x] ↦ [k g, x]`, of the double coset formula. -/
def doubleCosetMap :
    TwistedProduct (doubleCosetSubgroup H K g) (DoubleCosetSpace H K g X) →
      TwistedProduct H X :=
  lift (fun (k : K) (x : DoubleCosetSpace H K g X) => mk ((k : G) * g) x)
    fun k l (x : X) => by
    change mk (((k : G) * ((l : K) : G)) * g) x = mk ((k : G) * g) (doubleCosetHom H K g l • x)
    rw [← mk_mul_smul]
    congr 1
    simp [mul_assoc]

variable {X}

@[simp]
theorem doubleCosetMap_mk (k : K) (x : X) :
    doubleCosetMap H K g X (mk k (ComapAction.mk _ X x)) = mk ((k : G) * g) x :=
  lift_mk _ _ _ _

/-- The double coset map is `K`-equivariant. -/
theorem doubleCosetMap_smul (k : K)
    (z : TwistedProduct (doubleCosetSubgroup H K g) (DoubleCosetSpace H K g X)) :
    doubleCosetMap H K g X (k • z) = (k : G) • doubleCosetMap H K g X z := by
  induction z using ind with
  | hp k' x =>
    obtain ⟨x, rfl⟩ := ComapAction.mk_surjective x
    rw [smul_mk, doubleCosetMap_mk, doubleCosetMap_mk, smul_mk, Subgroup.coe_mul, mul_assoc]

theorem doubleCosetMap_injective : Injective (doubleCosetMap H K g X) := by
  intro z z' hzz
  induction z using ind with
  | hp k x =>
  induction z' using ind with
  | hp k' x' =>
    obtain ⟨x, rfl⟩ := ComapAction.mk_surjective x
    obtain ⟨x', rfl⟩ := ComapAction.mk_surjective x'
    rw [doubleCosetMap_mk, doubleCosetMap_mk, mk_eq_mk_iff] at hzz
    obtain ⟨h, hh, hx⟩ := hzz
    have hk' : (k' : G) = k * g * h * g⁻¹ := by rw [← hh]; group
    have hconj : g⁻¹ * (((k⁻¹ * k' : K)) : G) * g = h := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [hk']
      group
    have hl : k⁻¹ * k' ∈ doubleCosetSubgroup H K g := by
      rw [mem_doubleCosetSubgroup, hconj]
      exact h.2
    refine mk_eq_mk_iff.2 ⟨⟨k⁻¹ * k', hl⟩, by simp, ?_⟩
    rw [ComapAction.smul_mk]
    have : doubleCosetHom H K g ⟨_, hl⟩ = h := Subtype.ext hconj
    rw [this, ← hx]

/-- The image of the double coset map: the classes `[y, x]` with `y ∈ K g H`. -/
theorem range_doubleCosetMap :
    range (doubleCosetMap H K g X) =
      {z | ∃ (k : K) (h : H) (x : X), z = mk ((k : G) * g * h) x} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    induction w using ind with
    | hp k x =>
      obtain ⟨x, rfl⟩ := ComapAction.mk_surjective x
      exact ⟨k, 1, x, by rw [doubleCosetMap_mk]; simp⟩
  · rintro ⟨k, h, x, rfl⟩
    refine ⟨mk k (ComapAction.mk _ X (h • x)), ?_⟩
    rw [doubleCosetMap_mk, mk_mul_smul]

/-- The classes over different double cosets are different: `G ×_H X` is the disjoint union of
the images of the double coset maps. -/
theorem exists_eq_of_mem_range_doubleCosetMap {g' : G} {z : TwistedProduct H X}
    (hz : z ∈ range (doubleCosetMap H K g X)) (hz' : z ∈ range (doubleCosetMap H K g' X)) :
    ∃ (k : K) (h : H), g' = (k : G) * g * h := by
  rw [range_doubleCosetMap] at hz hz'
  obtain ⟨k, h, x, rfl⟩ := hz
  obtain ⟨k', h', x', he⟩ := hz'
  obtain ⟨h'', hh'', -⟩ := mk_eq_mk_iff.mp he
  refine ⟨k'⁻¹ * k, h * h'' * h'⁻¹, ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  have : (g' : G) = (k' : G)⁻¹ * (k * g * h * h'') * (h' : G)⁻¹ := by
    rw [← hh'']; group
  rw [this]
  group

variable [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] [TopologicalSpace X]
  [ContinuousConstSMul H X]

/-- **The double coset formula** (tom Dieck, *Transformation Groups*, (4.6)), for a discrete
group `G`: the map `K ×_L X_g → G ×_H X`, `[k, x] ↦ [k g, x]`, is an open embedding; its image
consists of the classes over the double coset `K g H` (`range_doubleCosetMap`). -/
theorem isOpenEmbedding_doubleCosetMap : IsOpenEmbedding (doubleCosetMap H K g X) := by
  have hcont : Continuous (doubleCosetMap H K g X) := by
    refine continuous_lift ?_
    have h1 : Continuous fun p : K × X => (((p.1 : K) : G) * g, p.2) := by fun_prop
    exact (continuous_mk' (H := H) (A := X)).comp h1
  have hopen : IsOpenMap (doubleCosetMap H K g X) := by
    intro W hW
    have hsurj := (isOpenQuotientMap_mk' (H := doubleCosetSubgroup H K g)
      (A := DoubleCosetSpace H K g X)).surjective
    have : doubleCosetMap H K g X '' W = mk' (H := H) (A := X) ''
        ((fun p : K × DoubleCosetSpace H K g X => ((p.1 : G) * g, p.2)) ''
          (mk' (H := doubleCosetSubgroup H K g) (A := DoubleCosetSpace H K g X) ⁻¹' W)) := by
      rw [image_image]
      conv_lhs => rw [← image_preimage_eq W hsurj, image_image]
      refine image_congr fun p _ => ?_
      obtain ⟨k, x⟩ := p
      obtain ⟨x, rfl⟩ := ComapAction.mk_surjective x
      exact doubleCosetMap_mk k x
    rw [this]
    have hpm : IsOpenMap (fun p : K × DoubleCosetSpace H K g X => ((p.1 : G) * g, p.2)) :=
      IsOpenMap.prodMap (f := fun k : K => (k : G) * g) (fun _ _ => isOpen_discrete _)
        IsOpenMap.id
    exact isOpenQuotientMap_mk'.isOpenMap _ (hpm _
      ((isOpenQuotientMap_mk' (H := doubleCosetSubgroup H K g)
        (A := DoubleCosetSpace H K g X)).continuous.isOpen_preimage _ hW))
  exact .of_continuous_injective_isOpenMap hcont doubleCosetMap_injective hopen

end TwistedProduct

end TopComb
