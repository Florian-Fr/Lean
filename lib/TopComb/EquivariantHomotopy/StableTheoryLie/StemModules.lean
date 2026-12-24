module

public import TopComb.EquivariantHomotopy.AdmissibleStable.StemRing
public import TopComb.EquivariantHomotopy.StableStemSplitting.StemModule

/-!
# Groups of stable maps over a class of representations as modules over `ω₀ᴳ`

Let `𝒜` be a class of complex representations of a group `G`, for example the continuous
representations of a compact Lie group, and let `ω₀ᴳ` be the ring of stable self-maps of `S⁰` over
`𝒜` (`TopComb.StableStemOver`). A pointed `G`-map `f : S^V → S^V` gives the map
`f ∧ id : S^V ∧ X → S^V ∧ X` for each pointed `G`-space `X`.

* `TopComb.StableClassesOver.stemHom`: the ring homomorphism `ω₀ᴳ → ω₀ᴳ(X; X)`, `[f] ↦ [f ∧ id]`.
* `TopComb.StableClassesOver.stemHom_comp`: the elements of the image commute with all stable maps.
* `TopComb.StableClassesOver.stemModuleOver`: the group `ω₀ᴳ(X; Y)` is a module over `ω₀ᴳ`, and the
  maps induced by pointed `G`-maps are linear (`TopComb.StableClassesOver.mapHom_stemHom_comp`).
* `TopComb.StableClassesOver.toStableClasses_stemHom_comp`: the comparison with the module structure
  over all representations.

This is used for T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(8.13), Exercise 9,
p. 160.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti

universe v

namespace TopComb

open ComplexRep AdmissibleReps StableSystem AdditiveSystem

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {V : ComplexRep G}
  {X Y X' Y' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  {hx₀' : ∀ g : G, g • x₀' = x₀'} [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
  {hy₀' : ∀ g : G, g • y₀' = y₀'}

/-! ### The map on representatives -/

variable (hx₀ V) in
/-- The map `[S^V ∧ S⁰, S^V ∧ S⁰]⁰_G → [S^V ∧ X, S^V ∧ X]⁰_G`, `[f ∧ id] ↦ [f ∧ id]`, for the
self-maps `f` of `S^V`. -/
def sphereSmashClass (c : RepClasses (smul_infty_sphereZero G) (smul_infty_sphereZero G) V) :
    RepClasses hx₀ hx₀ V :=
  Quotient.map (fun F ↦ sphereSmashSpace hx₀ (ofSmashZero F)) (fun F F' h ↦
    sphereSmashSpace_homotopic (smashZeroMap_homotopic_iff.1 (by
      rw [smashZeroMap_ofSmashZero, smashZeroMap_ofSmashZero]
      exact h))) c

theorem sphereSmashClass_smashZeroClass (f : SphereSelfMap G V) :
    sphereSmashClass V hx₀ (smashZeroClass f) = .mk (sphereSmashSpace hx₀ f) := rfl

/-- The class of `(f + g) ∧ id` is the sum of the classes of `f ∧ id` and `g ∧ id`. -/
theorem mk_sphereSmashSpace_sphereSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] (f g : SphereSelfMap G (TrivialLine G × V)) :
    (.mk (sphereSmashSpace hx₀ (sphereSum f g)) : RepClasses hx₀ hx₀ (TrivialLine G × V)) =
      .mk (sphereSmashSpace hx₀ f) + .mk (sphereSmashSpace hx₀ g) := by
  refine congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun v x ↦ ?_)
  change Smash.mk ((sphereSum f g).1 v) x = _
  rcases (complexPinch G V).disj v with h | h
  · rw [sphereSum_of_left f g h]
    exact (pinchAdd_of_left (complexPinch G V) OnePoint.isClosed_infty Smash.smul_base
      (sphereSmashSpace hx₀ f) (sphereSmashSpace hx₀ g) h x).symm
  · rw [sphereSum_of_right f g h]
    exact (pinchAdd_of_right (complexPinch G V) OnePoint.isClosed_infty Smash.smul_base
      (sphereSmashSpace hx₀ f) (sphereSmashSpace hx₀ g) h x).symm

variable (hx₀) in
/-- The morphism of systems `[f ∧ id_{S⁰}] ↦ [f ∧ id_X]`. -/
def stemSystemMap : AdditiveSystem.Hom
    (stableMapSystem (smul_infty_sphereZero G) (smul_infty_sphereZero G))
    (stableMapSystem hx₀ hx₀) where
  app V c := sphereSmashClass V hx₀ c
  app_map {U V W} e c := by
    obtain ⟨f, rfl⟩ := exists_smashZeroClass_eq (V := V) c
    refine (congrArg (sphereSmashClass W hx₀) (stab_smashZeroClass e.toEquiv e.map_smul f)).trans ?_
    refine congrArg PointedEquivariantHomotopyClasses.mk
      (eq_stabMap_of_translate _ _ e.real e.map_smul _ fun u z ↦ ?_)
    exact sphereSmashSpace_translate e.real e.map_smul f u z
  app_add V c d := by
    obtain ⟨f, rfl⟩ := exists_smashZeroClass_eq (V := (line G).prod V) c
    obtain ⟨g, rfl⟩ := exists_smashZeroClass_eq (V := (line G).prod V) d
    exact (congrArg (sphereSmashClass ((line G).prod V) hx₀) (smashZeroClass_sphereSum f g)).symm
      |>.trans (mk_sphereSmashSpace_sphereSum f g)

namespace StableClassesOver

/-! ### The homomorphism `ω₀ᴳ → ω₀ᴳ(X; X)` -/

variable (𝒜 hx₀) in
/-- The homomorphism `ω₀ᴳ → ω₀ᴳ(X; X)` of abelian groups which sends the class of `f : S^V → S^V`
to the class of `f ∧ id : S^V ∧ X → S^V ∧ X`. -/
def stemAddHom : StableStemOver 𝒜 →+ StableClassesOver 𝒜 hx₀ hx₀ := (stemSystemMap hx₀).lim 𝒜

theorem stemAddHom_stemClassOver (hV : V ∈ 𝒜) (f : SphereSelfMap G V) :
    stemAddHom 𝒜 hx₀ (stemClassOver hV f) = stableClassOver hV (.mk (sphereSmashSpace hx₀ f)) :=
  AdditiveSystem.Hom.lim_clsOver (stemSystemMap hx₀) hV _

variable (𝒜 hx₀) in
/-- **The ring homomorphism `ω₀ᴳ → ω₀ᴳ(X; X)`** which sends the class of `f : S^V → S^V`, `V ∈ 𝒜`,
to the class of `f ∧ id : S^V ∧ X → S^V ∧ X`. -/
def stemHom : StableStemOver 𝒜 →+* StableClassesOver 𝒜 hx₀ hx₀ where
  __ := stemAddHom 𝒜 hx₀
  map_one' := by
    refine (congrArg (stemAddHom 𝒜 hx₀) (stemClassOver_id line_mem)).symm.trans
      ((stemAddHom_stemClassOver _ _).trans ?_)
    refine Eq.trans (congrArg (fun F ↦ stableClassOver line_mem (.mk F))
      (Smash.map_ext fun _ _ ↦ rfl)) (stableClassOver_mk_repSmashMap line_mem (.id G x₀))
  map_mul' a b := by
    obtain ⟨V, hV, d, c, rfl, rfl⟩ := exists_common_rep a b
    obtain ⟨f, rfl⟩ := exists_smashZeroClass_eq d
    obtain ⟨g, rfl⟩ := exists_smashZeroClass_eq c
    refine (congrArg (stemAddHom 𝒜 hx₀) (stemClassOver_comp hV f g)).symm.trans
      ((stemAddHom_stemClassOver _ _).trans ?_)
    refine Eq.trans ?_ ((congrArg₂ (fun a b ↦ a ⊚ₛ b) (stemAddHom_stemClassOver hV f)
      (stemAddHom_stemClassOver hV g)).trans (comp_stableClassOver hV _ _)).symm
    exact congrArg (fun F ↦ stableClassOver hV (.mk F)) (Smash.map_ext fun _ _ ↦ rfl)

/-- The image of the class of `f` is the class of `f ∧ id`. -/
theorem stemHom_stemClassOver (hV : V ∈ 𝒜) (f : SphereSelfMap G V) :
    stemHom 𝒜 hx₀ (stemClassOver hV f) = stableClassOver hV (.mk (sphereSmashSpace hx₀ f)) :=
  stemAddHom_stemClassOver hV f

/-- For `X = S⁰` the homomorphism is the identity. -/
theorem stemHom_sphereZero (a : StableStemOver 𝒜) :
    stemHom 𝒜 (smul_infty_sphereZero G) a = a := by
  induction a using stemClassOver_induction with | _ V hV f
  exact stemHom_stemClassOver hV f

/-- **The classes of the maps `f ∧ id` commute with all stable maps**: for `a ∈ ω₀ᴳ` and
`z ∈ ω₀ᴳ(X; Y)` the two composites with the images of `a` agree. -/
theorem stemHom_comp (a : StableStemOver 𝒜) (z : StableClassesOver 𝒜 hx₀ hy₀) :
    stemHom 𝒜 hy₀ a ⊚ₛ z = z ⊚ₛ stemHom 𝒜 hx₀ a := by
  induction a using stemClassOver_induction with | _ U hU f
  induction z using stableClassOver_induction with | _ V hV c
  have hW := prod_mem hU hV
  let e : (U.prod V).Iso (U.prod V) := .refl _
  rw [← stemClassOver_smash_id hW e f, ← stableClassOver_stab hW e c, stemHom_stemClassOver,
    stemHom_stemClassOver, comp_stableClassOver, comp_stableClassOver]
  refine congrArg (stableClassOver hW) ?_
  have h := sphereActLeft_stab e.toEquiv e.map_smul f c
  generalize stab e.toEquiv e.map_smul c = d at h ⊢
  induction d using Quotient.inductionOn with
  | h F => exact h

/-- **The product with elements of `ω₀ᴳ` is natural**: the maps `ω₀ᴳ(X; Y) → ω₀ᴳ(X'; Y')` which are
induced by pointed `G`-maps are linear. -/
theorem mapHom_stemHom_comp (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (a : StableStemOver 𝒜)
    (z : StableClassesOver 𝒜 hx₀ hy₀) :
    (mapHom α β (stemHom 𝒜 hy₀ a ⊚ₛ z) : StableClassesOver 𝒜 hx₀' hy₀') =
      stemHom 𝒜 hy₀' a ⊚ₛ (mapHom α β z : StableClassesOver 𝒜 hx₀' hy₀') := by
  rw [mapHom_eq_comp, mapHom_eq_comp, ← comp_assoc, ← comp_assoc, ← comp_assoc, ← comp_assoc,
    stemHom_comp]

variable (𝒜 hx₀ hy₀) in
/-- **The group `ω₀ᴳ(X; Y)` as a module over the ring `ω₀ᴳ`** (T. tom Dieck, *Transformation
Groups*, II.(8.13), Exercise 9, p. 160), over a class of representations. The product of the class
of `f : S^V → S^V` and the class of `F : S^V ∧ X → S^V ∧ Y` is the class of `(f ∧ id) ∘ F`. It is a
definition and not an instance, since `ω₀ᴳ(S⁰; S⁰)` is also a module over itself. -/
@[implicit_reducible]
def stemModuleOver : Module (StableStemOver 𝒜) (StableClassesOver 𝒜 hx₀ hy₀) where
  smul a z := stemHom 𝒜 hy₀ a ⊚ₛ z
  one_smul z := (congrArg (fun b ↦ b ⊚ₛ z) (map_one (stemHom 𝒜 hy₀))).trans (one_comp z)
  mul_smul a b z := (congrArg (fun b ↦ b ⊚ₛ z) (map_mul (stemHom 𝒜 hy₀) a b)).trans
    (comp_assoc _ _ z)
  smul_zero a := map_zero (compHom (stemHom 𝒜 hy₀ a))
  smul_add a := map_add (compHom (stemHom 𝒜 hy₀ a))
  add_smul a b z := (congrArg (fun b ↦ b ⊚ₛ z) (map_add (stemHom 𝒜 hy₀) a b)).trans
    (DFunLike.congr_fun (map_add compHom (stemHom 𝒜 hy₀ a) (stemHom 𝒜 hy₀ b)) z)
  zero_smul z := (congrArg (fun b ↦ b ⊚ₛ z) (map_zero (stemHom 𝒜 hy₀))).trans
    (DFunLike.congr_fun (map_zero compHom) z)

/-- The product of a representative of an element of `ω₀ᴳ` and a representative of a stable map. -/
theorem stemHom_comp_stableClassOver (hV : V ∈ 𝒜) (f : SphereSelfMap G V)
    (c : RepClasses hx₀ hy₀ V) :
    stemHom 𝒜 hy₀ (stemClassOver hV f) ⊚ₛ (stableClassOver hV c : StableClassesOver 𝒜 hx₀ hy₀) =
      stableClassOver hV (sphereActLeft f c) := by
  rw [stemHom_stemClassOver, comp_stableClassOver]
  refine congrArg (stableClassOver hV) ?_
  induction c using Quotient.inductionOn with
  | h F => rfl

/-- **The comparison with the module structure over all representations**
(`TopComb.StableClasses.stemSMul`). For a finite group and the class of all representations the two
structures correspond to each other. -/
theorem toStableClasses_stemHom_comp (a : StableStemOver 𝒜) (z : StableClassesOver 𝒜 hx₀ hy₀) :
    toStableClasses 𝒜 hx₀ hy₀ (stemHom 𝒜 hy₀ a ⊚ₛ z) =
      StableClasses.stemSMul (StableStemOver.toStableStem 𝒜 a) (toStableClasses 𝒜 hx₀ hy₀ z) := by
  induction a using stemClassOver_induction with | _ U hU f
  induction z using stableClassOver_induction with | _ V hV c
  have hW := prod_mem hU hV
  let e : (U.prod V).Iso (U.prod V) := .refl _
  rw [← stemClassOver_smash_id hW e f, ← stableClassOver_stab hW e c, stemHom_comp_stableClassOver,
    toStableClasses_stableClassOver, StableStemOver.toStableStem_stemClassOver,
    toStableClasses_stableClassOver, stemSMul_stableClass]

end StableClassesOver

end TopComb
