module

public import TopComb.Mackey.StableOrbits.FiniteSetTransfer

/-!
# Stable maps of spans of finite `G`-sets

Let `G` be a finite group. A span `A ←α Z →β B` of finite `G`-sets gives the element
`β₊ ∘ α^!` of `ω₀ᴳ(A⁺; B⁺)` (`TopComb.StableClasses.spanClass`): the transfer of `α` followed by
the map induced by `β`.

* `TopComb.StableClasses.compose_spanClass`: the composite of the elements of two spans is the
  element of the span which is given by a pullback.
* `TopComb.StableClasses.spanClass_congr`, `TopComb.StableClasses.sum_spanClass`: isomorphic spans
  have the same element, and the element of a span is the sum of the elements of the restrictions
  to the orbits of `Z`.
* `TopComb.StableClasses.orbitSourceEquiv_spanClass`: for `A = G/H`, `Z = G/L`, `L ≤ H`, and
  `α(eL) = eH`, the isomorphism `ω₀ᴳ((G/H)⁺; B⁺) ≅ ω₀ᴴ(S⁰; B⁺)` sends the element of the span to the
  element `x(f)` of the `H`-map `f : H/L → B`, `h ↦ h β(eL)`.

See T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV.(8.14), Exercise 3, p. 278, and
II.(8.13), Exercise 8, p. 160.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb.StableClasses

universe u

attribute [local instance] continuousConstSMul_of_discreteSpace realSMulCommClass_of_complex

variable {G : Type*} [Group G] {A B C Z Z' P : Type*} [MulAction G A] [TopologicalSpace A]
  [DiscreteTopology A] [MulAction G B] [TopologicalSpace B] [DiscreteTopology B]
  [MulAction G C] [TopologicalSpace C] [DiscreteTopology C]
  [MulAction G P] [TopologicalSpace P] [DiscreteTopology P] [Finite P] [MulAction G Z]
  [TopologicalSpace Z] [DiscreteTopology Z] [Finite Z] [MulAction G Z'] [TopologicalSpace Z']
  [DiscreteTopology Z'] [Finite Z']

/-- **The stable map** `β₊ ∘ α^! ∈ ω₀ᴳ(A⁺; B⁺)` **of a span** `A ←α Z →β B` of finite `G`-sets. -/
def spanClass (α : EquivariantMap G Z A) (β : EquivariantMap G Z B) :
    StableClasses (AddBasepoint.smul_base (G := G) (Z := A))
      (AddBasepoint.smul_base (G := G) (Z := B)) :=
  compose (classOfMap _ _ (AddBasepoint.map β)) (transferOf α)

theorem classOfMap_comp_classOfMap {X Y T : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
    {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
    {hy₀ : ∀ g : G, g • y₀ = y₀} [TopologicalSpace T] [MulAction G T] {t₀ : T}
    {ht₀ : ∀ g : G, g • t₀ = t₀} (g : PointedEquivariantMap G Y T y₀ t₀)
    (f : PointedEquivariantMap G X Y x₀ y₀) :
    compose (classOfMap hy₀ ht₀ g) (classOfMap hx₀ hy₀ f) = classOfMap hx₀ ht₀ (g.comp f) := by
  rw [classOfMap_compose, map_classOfMap]
  rfl

variable [Finite G]

omit [DiscreteTopology C] in
/-- **Composites of spans**: for a pullback `P` of `β : Z → B` and `α' : Z' → B` the composite of
the stable maps of `A ←α Z →β B` and `B ←α' Z' →β' C` is the stable map of `A ← P → C`. -/
theorem compose_spanClass [Finite A] (α : EquivariantMap G Z A)
    (β : EquivariantMap G Z B) (α' : EquivariantMap G Z' B) (β' : EquivariantMap G Z' C)
    (p : EquivariantMap G P Z) (p' : EquivariantMap G P Z') (hcomm : ∀ x, α' (p' x) = β (p x))
    (hex : ∀ z z', α' z' = β z → ∃ x, p x = z ∧ p' x = z')
    (hinj : ∀ x y, p x = p y → p' x = p' y → x = y) :
    compose (spanClass α' β') (spanClass α β) = spanClass (α.comp p) (β'.comp p') := by
  rw [spanClass, spanClass, spanClass, compose_assoc, ← compose_assoc (transferOf α'),
    transferOf_pullback α' β p p' hcomm hex hinj, compose_assoc, ← transferOf_comp,
    ← compose_assoc, classOfMap_comp_classOfMap]
  refine congrArg (fun F ↦ compose (classOfMap _ _ F) _) (Subtype.ext (EquivariantMap.ext
    fun x ↦ ?_))
  rcases x with x | x <;> rfl

/-- The span of the identity maps gives the identity. -/
theorem spanClass_id : spanClass (.id G Z) (.id G Z) = classOfMap _ _ (.id G _) := by
  rw [spanClass, transferOf_id, compose_id]
  refine congrArg (classOfMap _ _) (Subtype.ext (EquivariantMap.ext fun x ↦ ?_))
  rcases x with x | x <;> rfl

omit [DiscreteTopology B] in
/-- **Isomorphic spans have the same stable map.** -/
theorem spanClass_congr [Finite A] (e : EquivariantMap G Z Z') (he : Function.Bijective e)
    {α : EquivariantMap G Z A} {β : EquivariantMap G Z B} {α' : EquivariantMap G Z' A}
    {β' : EquivariantMap G Z' B} (hα : ∀ z, α' (e z) = α z) (hβ : ∀ z, β' (e z) = β z) :
    spanClass α β = spanClass α' β' := by
  let E := Equiv.ofBijective e he
  let e' : EquivariantMap G Z' Z := ⟨⟨E.symm, continuous_of_discreteTopology⟩, fun g z ↦
    E.symm_apply_eq.2 ((congrArg (g • ·) (E.apply_symm_apply z)).symm.trans
      (e.map_smul g _).symm)⟩
  have h1 : transferOf e = classOfMap _ _ (AddBasepoint.map e') :=
    transferOf_injective e _ (fun z ↦ congrArg Sum.inl (E.symm_apply_apply z))
      fun z h ↦ (h _ (E.apply_symm_apply z)).elim
  have h2 : α = α'.comp e := EquivariantMap.ext fun z ↦ (hα z).symm
  rw [spanClass, spanClass, h2, transferOf_comp, h1, ← compose_assoc, classOfMap_comp_classOfMap]
  refine congrArg (fun F ↦ compose (classOfMap _ _ F) _) (Subtype.ext (EquivariantMap.ext
    fun x ↦ ?_))
  rcases x with x | x
  · refine congrArg Sum.inl ((hβ _).symm.trans (congrArg β' (E.apply_symm_apply x)))
  · rfl

/-! ### The decomposition into orbits -/

section Orbits

variable [TopologicalSpace G] [DiscreteTopology G]

/-- The `G`-map `G/K → S`, `g ↦ gs`, of a point `s` which is fixed by `K`. -/
def quotientMap {S : Type*} [MulAction G S] [TopologicalSpace S] (K : Subgroup G) (s : S)
    (hs : ∀ k ∈ K, k • s = s) : EquivariantMap G (G ⧸ K) S :=
  ⟨⟨fun c ↦ Quotient.liftOn' c (· • s) fun g g' h ↦ by
      have h1 := hs _ (QuotientGroup.leftRel_apply.1 h)
      rw [mul_smul, inv_smul_eq_iff] at h1
      exact h1.symm, continuous_of_discreteTopology⟩, fun g c ↦ by
    induction c using QuotientGroup.induction_on with
    | H g' => exact mul_smul g g' s⟩

theorem quotientMap_coe {S : Type*} [MulAction G S] [TopologicalSpace S] (K : Subgroup G) (s : S)
    (hs : ∀ k ∈ K, k • s = s) (g : G) : quotientMap K s hs (g : G ⧸ K) = g • s := rfl

/-- The collapse of `Z⁺` onto the orbit of a representative is the transfer of the inclusion of the
orbit. -/
theorem transferOf_quotientMap {J : Type*} {H : J → Subgroup G} {z : J → Z}
    (hz : IsOrbitRepresentatives H z) (j : J) :
    transferOf (quotientMap (H j) (z j) (hz.smul_eq j)) = classOfMap _ _ (hz.orbitCollapse j) := by
  refine transferOf_injective _ _ (fun c ↦ ?_) fun t ht ↦ hz.orbitCollapse_of_ne fun h ↦ ?_
  · induction c using QuotientGroup.induction_on with
    | H g => exact hz.orbitCollapse_smul j g
  · obtain ⟨g, hg⟩ := (hz.index_eq_iff t j).1 h
    exact ht (g : G ⧸ H j) hg

omit [DiscreteTopology B] in
/-- **The stable map of a span is the sum over the orbits**: for representatives `z_j` of the orbits
of `Z` with isotropy groups `H_j`, it is the sum of the stable maps of the spans
`A ← G/H_j → B`. -/
theorem sum_spanClass [Finite A] {J : Type*} [Fintype J] {H : J → Subgroup G} {z : J → Z}
    (hz : IsOrbitRepresentatives H z) (α : EquivariantMap G Z A) (β : EquivariantMap G Z B) :
    ∑ j, spanClass (α.comp (quotientMap (H j) (z j) (hz.smul_eq j)))
      (β.comp (quotientMap (H j) (z j) (hz.smul_eq j))) = spanClass α β := by
  have h1 := congrArg (fun w ↦ compose w (transferOf α)) (sum_orbitSource hz
    (classOfMap (AddBasepoint.smul_base (G := G) (Z := Z))
      (AddBasepoint.smul_base (G := G) (Z := B)) (AddBasepoint.map β)))
  refine Eq.trans ?_ h1
  refine Eq.trans ?_ (map_sum (composeHom.flip (transferOf α)) _ _).symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ = compose _ (transferOf α)
  rw [← compose_classOfMap, ← transferOf_quotientMap hz j, compose_assoc, ← transferOf_comp,
    map_classOfMap]
  refine congrArg (fun F ↦ compose (classOfMap _ _ F) _) (Subtype.ext (EquivariantMap.ext
    fun x ↦ ?_))
  rcases x with x | x
  · induction x using QuotientGroup.induction_on with
    | H g => exact (congrArg (AddBasepoint.map β).1 (hz.orbitInclusion_coe j g)).symm
  · rfl

end Orbits

/-! ### Restriction to a point of the source -/

section Point

variable {H : Subgroup G} {t : A}

/-- The fibre of `α : Z → A` over a point which is fixed by `H`, as an `H`-set. -/
@[implicit_reducible]
def fibreAction (α : EquivariantMap G Z A) (ht : ∀ h ∈ H, h • t = t) :
    MulAction H {z // α z = t} where
  smul h z := ⟨(h : G) • z.1, (α.map_smul _ _).trans ((congrArg _ z.2).trans (ht h h.2))⟩
  one_smul z := Subtype.ext (one_smul G z.1)
  mul_smul h h' z := Subtype.ext (mul_smul (h : G) (h' : G) z.1)

/-- **The transfer at a point**: the restriction of `α^!` to the point `t` of `A` is the image of
the class of the transfer map of the fibre `α⁻¹(t)` under the inclusion `α⁻¹(t) → Z`. -/
theorem map_res_transferOf [TopologicalSpace G] [DiscreteTopology G]
    (α : EquivariantMap G Z A) (ht : ∀ h ∈ H, h • t = t)
    {L : Subgroup H} {z : Z} (hz : α z = t) (hL : ∀ h : H, h • z = z ↔ h ∈ L)
    (hex : ∀ z', α z' = t → ∃ h : H, h • z = z') :
    (StableClasses.map (orbitPointMap.{u} ht) (.id H _) (res H (transferOf α)) :
      StableClasses (ZeroSphere.fix.{u} H) (AddBasepoint.smul_base (G := H) (Z := Z))) =
        pointClass L z fun h hh ↦ (hL h).2 hh := by
  let : MulAction H {z // α z = t} := fibreAction α ht
  have hF : IsOrbitPoint L (⟨z, hz⟩ : {z // α z = t}) :=
    ⟨fun h ↦ Subtype.ext_iff.trans (hL h), fun ⟨z', hz'⟩ ↦ (hex z' hz').imp fun _ h ↦
      Subtype.ext h⟩
  let a : SeparatedPoints H {z // α z = t} (SetRep Z) :=
    { point := fun z ↦ (setPoints G Z).point z.1
      radius := (setPoints G Z).radius
      point_smul := fun h z ↦ (setPoints G Z).point_smul h z.1
      norm_point_le := fun z ↦ (setPoints G Z).norm_point_le _
      radius_pos := (setPoints G Z).radius_pos
      radius_le := (setPoints G Z).radius_le
      separated := fun z z' h ↦ (setPoints G Z).separated _ _ fun h' ↦ h (Subtype.ext h')
      norm_smul := fun h ↦ (setPoints G Z).norm_smul h }
  have : FiniteDimensional ℝ (SetRep Z) := FiniteDimensional.complexToReal _
  rw [pointClass_eq_map hF, ← a.transferClass_eq_orbitUnit hF, transferOf, res_stableClass,
    resRep_mk, map_stableClass_of, repClassesMap_mk, SeparatedPoints.transferClass,
    map_stableClass_of, repClassesMap_mk]
  refine congrArg stableClass (congrArg PointedEquivariantHomotopyClasses.mk
    (Smash.map_ext fun x y ↦ ?_))
  rcases y with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · let I := (repSmashMap (AddBasepoint.smul_base (G := H) (Z := Z))
      (AddBasepoint.smul_base (G := H) (Z := Z)) (SetRep Z) (.id H _)).comp
        (toRes H (AddBasepoint.smul_base (G := G) (Z := Z)) (SetRep Z))
    let l := hF.lift (AddBasepoint.smul_base (G := H) (Z := Z)) (Sum.inl z)
      fun h hh ↦ congrArg Sum.inl ((hL h).2 hh)
    let K := repSmashMap (AddBasepoint.smul_base (G := H) (Z := {z // α z = t}))
      (AddBasepoint.smul_base (G := H) (Z := Z)) (SetRep Z) l
    change I.1 ((setPoints G Z).partialTransfer (fun s ↦ α s = t) x) = K.1 (a.transferFun x)
    have hl (z' : {z // α z = t}) : l.1 (Sum.inl z') = Sum.inl z'.1 := by
      obtain ⟨h, rfl⟩ := hF.exists_smul_eq z'
      exact hF.lift_smul _ _ _ h
    rcases (setPoints G Z).partialTransfer_cases (fun s ↦ α s = t) x with
      ⟨s, hs, hx, h1⟩ | ⟨h1, h2⟩
    · refine (congrArg I.1 h1).trans (Eq.symm ((congrArg K.1
        (a.transferFun_of_mem (s := ⟨s, hs⟩) hx)).trans ?_))
      exact congrArg (Smash.mk ((setPoints G Z).collapse s x)) (hl ⟨s, hs⟩)
    · exact ((congrArg I.1 h2).trans I.2).trans (Eq.symm ((congrArg K.1
        (a.transferFun_of_notMem fun s ↦ h1 s.1 s.2)).trans K.2))
  · exact (Smash.map_mk_right _ x).trans (Smash.map_mk_right _ x).symm

/-- **The stable map of a span with values in the orbit** `A = Gt ≅ G/H`: if `Z = Gz` is an orbit
with `α(z) = t` and `L` is the isotropy group of `z` in `H`, then the isomorphism
`ω₀ᴳ((G/H)⁺; B⁺) ≅ ω₀ᴴ(S⁰; B⁺)` sends `β₊ ∘ α^!` to the element `x(f)` of `f : H/L → B`,
`h ↦ h β(z)`. -/
theorem orbitSourceEquiv_spanClass [TopologicalSpace G] [DiscreteTopology G]
    (α : EquivariantMap G Z A) (β : EquivariantMap G Z B) (ht : IsOrbitPoint H t)
    {L : Subgroup H} {z : Z} (hz : α z = t) (hL : ∀ h : H, h • z = z ↔ h ∈ L)
    (hex : ∀ z', ∃ g : G, g • z = z') :
    orbitSourceEquiv.{u} ht (AddBasepoint.smul_base (G := G) (Z := B)) (spanClass α β) =
      pointClass L (β z) fun h hh ↦
        (β.map_smul (h : G) z).symm.trans (congrArg β ((hL h).2 hh)) := by
  let β' : EquivariantMap H Z B := ⟨β.1, fun h ↦ β.map_smul (h : G)⟩
  rw [orbitSourceEquiv_apply, spanClass, classOfMap_compose, res_map, map_map]
  refine Eq.trans ?_ (map_pointClass L z (fun h hh ↦ (hL h).2 hh) β')
  rw [← map_res_transferOf α ht.smul_eq hz hL, map_map]
  · rfl
  · intro z' hz'
    obtain ⟨g, rfl⟩ := hex z'
    have h1 : g • t = t := by rw [← hz, ← α.map_smul, hz', hz]
    exact ⟨⟨g, (ht.smul_eq_iff g).1 h1⟩, rfl⟩

end Point

end TopComb.StableClasses
