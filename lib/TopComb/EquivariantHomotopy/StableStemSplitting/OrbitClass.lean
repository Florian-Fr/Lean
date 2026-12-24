module

public import TopComb.EquivariantHomotopy.StableStemSplitting.MapClasses
public import TopComb.EquivariantHomotopy.StableSplitting.Sources
public import TopComb.EquivariantHomotopy.StableTheory.Wirthmuller

/-!
# Stable classes of an orbit with a disjoint base point

Let `S` be a transitive discrete `G`-set, `s ∈ S` a point with isotropy group `H`, for a finite
group `G`. The space `S⁺` is `G₊ ∧_H S⁰`, and therefore the map `ω₀ᴳ(T; S⁺) → ω₀ᴴ(T; S⁰)`, which is
restriction to `H` followed by the map `r_s : S⁺ → S⁰` with `r_s(t) = *` for `t ≠ s`, is an
isomorphism (`TopComb.StableClasses.orbitProjectionEquiv`), see T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, (6.12)–(6.14), p. 148.

The image of the class of the identity under `ω₀ᴴ(S⁰; S⁰) → ω₀ᴳ(S⁰; S⁺)`, the homomorphism (6.13),
is `TopComb.StableClasses.orbitUnit`. It is the only element `z` with `(r_s)_* res_H z = [id]`
(`TopComb.StableClasses.eq_orbitUnit`).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

universe u

variable {G : Type*} [Group G] {S : Type*} [MulAction G S]

/-- The point `s` of the `G`-set `S` has the isotropy group `H`, and `S` is the orbit of `s`. -/
structure IsOrbitPoint (H : Subgroup G) (s : S) : Prop where
  /-- The isotropy group of `s` is `H`. -/
  smul_eq_iff : ∀ g : G, g • s = s ↔ g ∈ H
  /-- The action is transitive. -/
  exists_smul_eq : ∀ t : S, ∃ g : G, g • s = t

/-- The point `eH` of the orbit `G/H`. -/
theorem isOrbitPoint_quotient (H : Subgroup G) : IsOrbitPoint H ((1 : G) : G ⧸ H) where
  smul_eq_iff g := by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq, inv_one,
      one_mul]
  exists_smul_eq t := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective t
    exact ⟨g, by rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]⟩

/-- The unit element of `G`, considered as a `G`-set under left multiplication. -/
theorem isOrbitPoint_one : IsOrbitPoint (⊥ : Subgroup G) (1 : G) where
  smul_eq_iff g := by rw [smul_eq_mul, mul_one, Subgroup.mem_bot]
  exists_smul_eq t := ⟨t, mul_one t⟩

namespace IsOrbitPoint

variable {H : Subgroup G} {s : S}

/-- The elements of `H` fix the point `s`. -/
theorem smul_eq (hs : IsOrbitPoint H s) (h : G) (hh : h ∈ H) : h • s = s :=
  (hs.smul_eq_iff h).2 hh

/-- If `y` is fixed by the isotropy group of `s`, then `gy` depends only on `gs`. -/
theorem smul_eq_smul {Y : Type*} [MulAction G Y] (hs : IsOrbitPoint H s) {y : Y}
    (hy : ∀ h ∈ H, h • y = y) {g g' : G} (h : g • s = g' • s) : g • y = g' • y := by
  have h1 : g'⁻¹ * g ∈ H := (hs.smul_eq_iff _).1 (by rw [mul_smul, h, inv_smul_smul])
  rw [← inv_smul_eq_iff, ← mul_smul, hy _ h1]

/-- Elements with the same value at `s` have the same coset. -/
theorem mk_eq_mk_of_smul_eq (hs : IsOrbitPoint H s) {g g' : G} (h : g • s = g' • s) :
    (PointedInduced.mk g (Sum.inl PUnit.unit) :
      PointedInduced (H := H) (Sum.inr () : ZeroSphere.{u})) =
        PointedInduced.mk g' (Sum.inl PUnit.unit) := by
  have h1 : g'⁻¹ * g ∈ H := (hs.smul_eq_iff _).1 (by rw [mul_smul, h, inv_smul_smul])
  have h2 := PointedInduced.mk_mul_smul (x₀ := (Sum.inr () : ZeroSphere.{u})) g' ⟨_, h1⟩
    (Sum.inl PUnit.unit)
  rwa [mul_inv_cancel_left] at h2

end IsOrbitPoint

/-- Every action on a discrete space is continuous. -/
theorem continuousConstSMul_of_discreteSpace (K Z : Type*) [SMul K Z] [TopologicalSpace Z]
    [DiscreteTopology Z] : ContinuousConstSMul K Z := ⟨fun _ ↦ continuous_of_discreteTopology⟩

attribute [local instance] continuousConstSMul_of_discreteSpace

variable [TopologicalSpace S] [DiscreteTopology S] {H : Subgroup G} {s : S}

/-- The pointed `H`-map `S⁰ → S⁺` with the value `s`. -/
def orbitPointMap (hs : ∀ h ∈ H, h • s = s) :
    PointedEquivariantMap H ZeroSphere.{u} (AddBasepoint S) (Sum.inr ()) (Sum.inr ()) :=
  ⟨⟨⟨Sum.map (fun _ ↦ s) id, continuous_const.sumMap continuous_id⟩, fun h t ↦ by
    rcases t with t | t
    · exact congrArg Sum.inl (hs h h.2).symm
    · rfl⟩, rfl⟩

open Classical in
/-- **The pointed `H`-map** `r_s : S⁺ → S⁰`, which sends `s` to the point `1` of `S⁰ = {1, *}` and
the other points to the base point. -/
def orbitPointProjection (hs : ∀ h ∈ H, h • s = s) :
    PointedEquivariantMap H (AddBasepoint S) ZeroSphere.{u} (Sum.inr ()) (Sum.inr ()) :=
  ⟨⟨⟨Sum.elim (fun t ↦ if t = s then Sum.inl PUnit.unit else Sum.inr ()) fun _ ↦ Sum.inr (),
      continuous_of_discreteTopology⟩, fun h t ↦ by
    refine Eq.trans ?_ (ZeroSphere.smul_eq h _).symm
    rcases t with t | t
    · have h1 : h • t = s ↔ t = s := by
        rw [← smul_left_cancel_iff (h : G) (x := t), hs h h.2]; rfl
      change (if h • t = s then (Sum.inl PUnit.unit : ZeroSphere.{u}) else Sum.inr ()) =
        if t = s then Sum.inl PUnit.unit else Sum.inr ()
      simp only [h1]
    · rfl⟩, rfl⟩

/-- The projection `r_s` sends `s` to `1`. -/
theorem orbitPointProjection_self (hs : ∀ h ∈ H, h • s = s) :
    (orbitPointProjection.{u} hs).1 (Sum.inl s) = Sum.inl PUnit.unit := ite_eq_left rfl

/-- The projection `r_s` sends each point different from `s` to the base point. -/
theorem orbitPointProjection_of_ne (hs : ∀ h ∈ H, h • s = s) {t : S} (ht : t ≠ s) :
    (orbitPointProjection.{u} hs).1 (Sum.inl t) = Sum.inr () := ite_eq_right ht

namespace IsOrbitPoint

variable [TopologicalSpace G] [DiscreteTopology G]

/-- The pointed `G`-map `G₊ ∧_H S⁰ → S⁺`, `[g, 1] ↦ gs`. -/
def ofInduced (hs : IsOrbitPoint H s) : PointedEquivariantMap G
    (PointedInduced (H := H) (Sum.inr () : ZeroSphere.{u})) (AddBasepoint S) PointedInduced.base
      (Sum.inr ()) :=
  have : ContinuousSMul G (AddBasepoint S) := continuousSMul_of_discreteTopology G _
  PointedInduced.extend AddBasepoint.smul_base (orbitPointMap hs.smul_eq)

/-- The map `G₊ ∧_H S⁰ → S⁺` sends `[g, 1]` to `gs`. -/
theorem ofInduced_mk (hs : IsOrbitPoint H s) (g : G) :
    hs.ofInduced.1 (PointedInduced.mk g (Sum.inl PUnit.unit : ZeroSphere.{u})) =
      Sum.inl (g • s) :=
  have : ContinuousSMul G (AddBasepoint S) := continuousSMul_of_discreteTopology G _
  PointedInduced.extend_apply _ (orbitPointMap hs.smul_eq) g _

/-- The pointed `G`-map `S⁺ → G₊ ∧_H S⁰`, `gs ↦ [g, 1]`, inverse to `ofInduced`. -/
def toInduced (hs : IsOrbitPoint H s) : PointedEquivariantMap G (AddBasepoint S)
    (PointedInduced (H := H) (Sum.inr () : ZeroSphere.{u})) (Sum.inr ()) PointedInduced.base :=
  ⟨⟨⟨Sum.elim (fun t ↦ PointedInduced.mk (hs.exists_smul_eq t).choose (Sum.inl PUnit.unit))
      fun _ ↦ PointedInduced.base, continuous_of_discreteTopology⟩, fun g t ↦ by
    rcases t with t | t
    · refine (hs.mk_eq_mk_of_smul_eq ?_).trans (PointedInduced.smul_mk g _ _).symm
      rw [mul_smul, (hs.exists_smul_eq t).choose_spec]
      exact (hs.exists_smul_eq (g • t)).choose_spec
    · exact (PointedInduced.smul_base g).symm⟩, rfl⟩

omit [DiscreteTopology G] in
/-- The map `S⁺ → G₊ ∧_H S⁰` sends `gs` to `[g, 1]`. -/
theorem toInduced_smul (hs : IsOrbitPoint H s) (g : G) :
    hs.toInduced.1 (Sum.inl (g • s)) =
      PointedInduced.mk g (Sum.inl PUnit.unit : ZeroSphere.{u}) :=
  hs.mk_eq_mk_of_smul_eq (hs.exists_smul_eq (g • s)).choose_spec

/-- The composite `S⁺ → G₊ ∧_H S⁰ → S⁺` is the identity. -/
theorem ofInduced_comp_toInduced (hs : IsOrbitPoint H s) :
    hs.ofInduced.comp hs.toInduced.{u} = .id G (Sum.inr ()) :=
  Subtype.ext (EquivariantMap.ext fun t ↦ by
    rcases t with t | t
    · obtain ⟨g, rfl⟩ := hs.exists_smul_eq t
      exact (congrArg hs.ofInduced.1 (hs.toInduced_smul g)).trans (hs.ofInduced_mk g)
    · rfl)

/-- The composite `G₊ ∧_H S⁰ → S⁺ → G₊ ∧_H S⁰` is the identity. -/
theorem toInduced_comp_ofInduced (hs : IsOrbitPoint H s) :
    hs.toInduced.comp hs.ofInduced.{u} = .id G PointedInduced.base :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    induction z using Collapse.induction with
    | hmk z =>
      induction z using TwistedProduct.ind with
      | hp g x =>
        rcases x with x | x
        · exact (congrArg hs.toInduced.{u}.1 (ofInduced_mk.{u} hs g)).trans (hs.toInduced_smul g)
        · have h1 : (PointedInduced.mk g (Sum.inr x) :
              PointedInduced (H := H) (Sum.inr () : ZeroSphere.{u})) = PointedInduced.base :=
            PointedInduced.mk_basepoint g
          exact (congrArg (hs.toInduced.comp hs.ofInduced.{u}).1 h1).trans h1.symm
    | hpt => rfl)

/-- The projection `r_s` corresponds to the projection `G₊ ∧_H S⁰ → S⁰`. -/
theorem projection_comp_ofInduced (hs : IsOrbitPoint H s) :
    (orbitPointProjection hs.smul_eq).comp (hs.ofInduced.{u}.res H) =
      inducedProjection (resFix H (ZeroSphere.fix.{u} G)) :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    induction z using Collapse.induction with
    | hmk z =>
      induction z using TwistedProduct.ind with
      | hp g x =>
        rcases x with x | x
        · refine (congrArg (orbitPointProjection hs.smul_eq).1 (ofInduced_mk.{u} hs g)).trans ?_
          by_cases hg : g ∈ H
          · rw [hs.smul_eq g hg]
            refine (orbitPointProjection_self _).trans ?_
            exact (inducedProjection_mk_of_mem (resFix H (ZeroSphere.fix.{u} G)) ⟨g, hg⟩
              (Sum.inl x)).symm
          · refine (orbitPointProjection_of_ne _ fun h ↦ hg ((hs.smul_eq_iff g).1 h)).trans ?_
            exact (inducedProjection_mk_of_notMem (resFix H (ZeroSphere.fix.{u} G)) hg _).symm
        · have h1 : (PointedInduced.mk g (Sum.inr x) :
              PointedInduced (H := H) (Sum.inr () : ZeroSphere.{u})) = PointedInduced.base :=
            PointedInduced.mk_basepoint g
          exact (congrArg
            ((orbitPointProjection hs.smul_eq).comp (hs.ofInduced.{u}.res H)).1 h1).trans
            (congrArg (inducedProjection (resFix H (ZeroSphere.fix.{u} G))).1 h1).symm
    | hpt => rfl)

/-! ### Maps out of an orbit -/

section Lift

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}

/-- **The pointed `G`-map** `S⁺ → Y`, `gs ↦ gy`, of a point `y ∈ Y^H`. -/
def lift (hs : IsOrbitPoint H s) (hy₀ : ∀ g : G, g • y₀ = y₀) (y : Y) (hy : ∀ h ∈ H, h • y = y) :
    PointedEquivariantMap G (AddBasepoint S) Y (Sum.inr ()) y₀ :=
  ⟨⟨⟨Sum.elim (fun t ↦ (hs.exists_smul_eq t).choose • y) fun _ ↦ y₀,
    continuous_of_discreteTopology⟩, fun g t ↦ by
    rcases t with t | t
    · refine Eq.trans ?_ (mul_smul g _ y)
      refine hs.smul_eq_smul hy ?_
      rw [mul_smul, (hs.exists_smul_eq t).choose_spec]
      exact (hs.exists_smul_eq (g • t)).choose_spec
    · exact (hy₀ g).symm⟩, rfl⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The map `S⁺ → Y` of the point `y` sends `gs` to `gy`. -/
theorem lift_smul (hs : IsOrbitPoint H s) (hy₀ : ∀ g : G, g • y₀ = y₀) (y : Y)
    (hy : ∀ h ∈ H, h • y = y) (g : G) : (hs.lift hy₀ y hy).1 (Sum.inl (g • s)) = g • y :=
  hs.smul_eq_smul hy (hs.exists_smul_eq (g • s)).choose_spec

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The map `S⁺ → Y` of the point `y` sends `s` to `y`. -/
theorem lift_self (hs : IsOrbitPoint H s) (hy₀ : ∀ g : G, g • y₀ = y₀) (y : Y)
    (hy : ∀ h ∈ H, h • y = y) : (hs.lift hy₀ y hy).1 (Sum.inl s) = y := by
  have h1 := hs.lift_smul hy₀ y hy 1
  rwa [one_smul, one_smul] at h1

omit [DiscreteTopology S] [TopologicalSpace G] [DiscreteTopology G] in
/-- Pointed `G`-maps out of `S⁺` are equal if they agree at `s`. -/
theorem ext_map (hs : IsOrbitPoint H s)
    {f f' : PointedEquivariantMap G (AddBasepoint S) Y (Sum.inr ()) y₀}
    (h : f.1 (Sum.inl s) = f'.1 (Sum.inl s)) : f = f' :=
  Subtype.ext (EquivariantMap.ext fun t ↦ by
    rcases t with t | t
    · obtain ⟨g, rfl⟩ := hs.exists_smul_eq t
      exact (f.1.map_smul g (Sum.inl s)).trans
        ((congrArg (g • ·) h).trans (f'.1.map_smul g (Sum.inl s)).symm)
    · exact f.2.trans f'.2.symm)

end Lift

end IsOrbitPoint

namespace StableClasses

variable [TopologicalSpace G] [DiscreteTopology G] [Finite G] {T : Type*} [TopologicalSpace T]
  [MulAction G T] [ContinuousConstSMul G T] {t₀ : T} {ht₀ : ∀ g : G, g • t₀ = t₀}

omit [TopologicalSpace G] [DiscreteTopology G] [Finite G] [ContinuousConstSMul G T] in
variable (ht₀) in
/-- The homomorphism `ω₀ᴳ(T; S⁺) → ω₀ᴴ(T; S⁰)`: restriction to `H` followed by the map induced by
`r_s : S⁺ → S⁰`. -/
def orbitProjectionHom (hs : ∀ h ∈ H, h • s = s) :
    StableClasses ht₀ (AddBasepoint.smul_base (G := G) (Z := S)) →+
      StableClasses (resFix H ht₀) (resFix H (ZeroSphere.fix.{u} G)) :=
  (mapHom (.id H t₀) (orbitPointProjection hs)).comp (resHom H)

omit [TopologicalSpace G] [DiscreteTopology G] [Finite G] [ContinuousConstSMul G T] in
/-- The value of `TopComb.StableClasses.orbitProjectionHom`. -/
theorem orbitProjectionHom_apply (hs : ∀ h ∈ H, h • s = s)
    (z : StableClasses ht₀ (AddBasepoint.smul_base (G := G) (Z := S))) :
    orbitProjectionHom.{u} ht₀ hs z =
      StableClasses.map (.id H t₀) (orbitPointProjection hs) (res H z) := rfl

/-- In terms of `G₊ ∧_H S⁰` the map `z ↦ (r_s)_* res_H z` is `TopComb.StableClasses.projectedEquiv`.
-/
theorem orbitProjectionHom_map_ofInduced (hs : IsOrbitPoint H s)
    (z : StableClasses ht₀ (PointedInduced.smul_base (H := H)
      (x₀ := (Sum.inr () : ZeroSphere.{u})))) :
    orbitProjectionHom.{u} ht₀ hs.smul_eq (StableClasses.map (.id G t₀) hs.ofInduced z) =
      projectedEquiv (hy₀ := resFix H (ZeroSphere.fix.{u} G)) z := by
  rw [orbitProjectionHom_apply, res_map, map_map, hs.projection_comp_ofInduced,
    projectedEquiv_apply]
  rfl

omit [Finite G] [ContinuousConstSMul G T] in
/-- The isomorphism `ω₀ᴳ(T; G₊ ∧_H S⁰) ≅ ω₀ᴳ(T; S⁺)`. -/
theorem bijective_map_ofInduced (hs : IsOrbitPoint H s) :
    Function.Bijective (StableClasses.map (.id G t₀) hs.ofInduced.{u} :
      StableClasses ht₀ (PointedInduced.smul_base (H := H)
        (x₀ := (Sum.inr () : ZeroSphere.{u}))) →
          StableClasses ht₀ (AddBasepoint.smul_base (G := G) (Z := S))) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨StableClasses.map (.id G t₀) hs.toInduced, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [map_map, hs.toInduced_comp_ofInduced]
    exact map_id z
  · rw [map_map, hs.ofInduced_comp_toInduced]
    exact map_id z

variable (ht₀) in
/-- **The isomorphism** `ω₀ᴳ(T; S⁺) ≅ ω₀ᴴ(T; S⁰)` for an orbit `S` with a point `s` of isotropy
group `H` (T. tom Dieck, *Transformation Groups*, (6.12), (6.14), p. 148). -/
def orbitProjectionEquiv (hs : IsOrbitPoint H s) :
    StableClasses ht₀ (AddBasepoint.smul_base (G := G) (Z := S)) ≃+
      StableClasses (resFix H ht₀) (resFix H (ZeroSphere.fix.{u} G)) :=
  AddEquiv.ofBijective (orbitProjectionHom.{u} ht₀ hs.smul_eq) (by
    have h1 := (projectedEquiv (hx₀ := ht₀)
      (hy₀ := resFix H (ZeroSphere.fix.{u} G))).bijective
    have h2 : (projectedEquiv (hx₀ := ht₀) (hy₀ := resFix H (ZeroSphere.fix.{u} G)) : _ → _) =
        orbitProjectionHom.{u} ht₀ hs.smul_eq ∘ StableClasses.map (.id G t₀) hs.ofInduced :=
      funext fun z ↦ (orbitProjectionHom_map_ofInduced hs z).symm
    rw [h2] at h1
    exact (Function.Bijective.of_comp_iff _ (bijective_map_ofInduced hs)).1 h1)

/-- The value of `TopComb.StableClasses.orbitProjectionEquiv`. -/
theorem orbitProjectionEquiv_apply (hs : IsOrbitPoint H s)
    (z : StableClasses ht₀ (AddBasepoint.smul_base (G := G) (Z := S))) :
    orbitProjectionEquiv.{u} ht₀ hs z = orbitProjectionHom ht₀ hs.smul_eq z := rfl

variable (ht₀) in
/-- **The extension homomorphism** `ω₀ᴴ(T; S⁰) → ω₀ᴳ(T; S⁺)`, `S = G/H`, of T. tom Dieck,
*Transformation Groups*, (6.13), p. 148: the map `w` with values in `ω₀ᴳ(T; G₊ ∧_H S⁰)`, followed by
the homeomorphism `G₊ ∧_H S⁰ ≅ S⁺`, `[g, 1] ↦ gs`. -/
def orbitExtension (hs : IsOrbitPoint H s) :
    StableClasses (resFix H ht₀) (resFix H (ZeroSphere.fix.{u} G)) →+
      StableClasses ht₀ (AddBasepoint.smul_base (G := G) (Z := S)) :=
  (mapHom (.id G t₀) hs.ofInduced).comp (wirthmullerEquiv (H := H) (hx₀ := ht₀)
    (hy₀ := resFix H (ZeroSphere.fix.{u} G))).toAddMonoidHom

/-- The extension homomorphism in terms of the map `w` of (6.13) and `G₊ ∧_H S⁰ ≅ S⁺`. -/
theorem orbitExtension_apply (hs : IsOrbitPoint H s)
    (z : StableClasses (resFix H ht₀) (resFix H (ZeroSphere.fix.{u} G))) :
    orbitExtension ht₀ hs z =
      StableClasses.map (.id G t₀) hs.ofInduced (wirthmuller H (hx₀ := ht₀) z) :=
  congrArg (StableClasses.map _ _) (wirthmullerEquiv_apply z)

/-- The extension homomorphism is inverse to `z ↦ (r_s)_* res_H z`. -/
theorem orbitProjectionHom_orbitExtension (hs : IsOrbitPoint H s)
    (z : StableClasses (resFix H ht₀) (resFix H (ZeroSphere.fix.{u} G))) :
    orbitProjectionHom.{u} ht₀ hs.smul_eq (orbitExtension ht₀ hs z) = z := by
  rw [orbitExtension_apply, orbitProjectionHom_map_ofInduced, projectedEquiv_wirthmuller]

/-- The extension homomorphism for an orbit is bijective. -/
theorem bijective_orbitExtension (hs : IsOrbitPoint H s) :
    Function.Bijective (orbitExtension.{u} ht₀ hs) := by
  have h1 : (orbitExtension.{u} ht₀ hs : _ → _) = (orbitProjectionEquiv ht₀ hs).symm :=
    funext fun z ↦ ((AddEquiv.symm_apply_eq _).2
      (orbitProjectionHom_orbitExtension hs z).symm).symm
  rw [h1]
  exact (orbitProjectionEquiv ht₀ hs).symm.bijective

/-! ### The class of an orbit -/

/-- **The class of the orbit** `S`: the image of the class of the identity of `S⁰` under the
extension homomorphism `ω₀ᴴ(S⁰; S⁰) → ω₀ᴳ(S⁰; S⁺)`. -/
def orbitUnit (hs : IsOrbitPoint H s) :
    StableClasses (ZeroSphere.fix.{u} G) (AddBasepoint.smul_base (G := G) (Z := S)) :=
  orbitExtension (ZeroSphere.fix.{u} G) hs
    (classOfMap (resFix H (ZeroSphere.fix.{u} G)) (resFix H (ZeroSphere.fix.{u} G)) (.id H _))

/-- The class of the orbit is the class with `(r_s)_* res_H τ_S = 1`. -/
theorem orbitProjectionHom_orbitUnit (hs : IsOrbitPoint H s) :
    orbitProjectionHom.{u} (ZeroSphere.fix.{u} G) hs.smul_eq (orbitUnit hs) =
      classOfMap (resFix H (ZeroSphere.fix.{u} G)) (resFix H (ZeroSphere.fix.{u} G)) (.id H _) :=
  orbitProjectionHom_orbitExtension hs _

/-- The class of an orbit for equal isotropy groups. -/
theorem orbitUnit_congr {H' : Subgroup G} (h : H = H') (hs : IsOrbitPoint H s)
    (hs' : IsOrbitPoint H' s) : orbitUnit.{u} hs = orbitUnit hs' := by
  subst h
  rfl

/-- The class of the orbit is characterized by its image in `ω₀ᴴ(S⁰; S⁰)`. -/
theorem eq_orbitUnit (hs : IsOrbitPoint H s)
    {z : StableClasses (ZeroSphere.fix.{u} G) (AddBasepoint.smul_base (G := G) (Z := S))}
    (hz : orbitProjectionHom.{u} (ZeroSphere.fix.{u} G) hs.smul_eq z =
      classOfMap (resFix H (ZeroSphere.fix.{u} G)) (resFix H (ZeroSphere.fix.{u} G)) (.id H _)) :
    z = orbitUnit hs :=
  (orbitProjectionEquiv.{u} (ZeroSphere.fix.{u} G) hs).injective
    (hz.trans (orbitProjectionHom_orbitUnit hs).symm)

end StableClasses

end TopComb
