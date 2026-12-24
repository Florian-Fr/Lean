module

public import TopComb.EquivariantHomotopy.Stable.StableClasses

/-!
# The suspension isomorphisms in stable equivariant homotopy

Let `G` be a group and let `X`, `Y` be pointed `G`-spaces. For a finite dimensional real
representation `A` of `G` the suspension maps

`[S^V ∧ X, S^V ∧ Y]⁰_G → [S^V ∧ S^A ∧ X, S^V ∧ S^A ∧ Y]⁰_G`

are compatible with stabilization and define a map `σ_A : ω₀ᴳ(X; Y) → ω₀ᴳ(S^A ∧ X; S^A ∧ Y)`
(`TopComb.StableClasses.suspend`). The main result is that `σ_A` is bijective
(`TopComb.StableClasses.bijective_suspend`), which is Proposition (6.4) of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 143, for the sphere spectrum. As in the book, the
proof treats complex representations first and then uses `σ_A σ_A = σ_{A ⊕ A}`, where `A ⊕ A`
carries a complex structure.

The file also makes `ω₀ᴳ(X; Y)` into a functor of `X` and `Y` (`TopComb.StableClasses.map`).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G]

/-! ### Functoriality -/

section Functor

variable {X X' Y Y' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  {hx₀' : ∀ g : G, g • x₀' = x₀'} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
  {hy₀' : ∀ g : G, g • y₀' = y₀'}

variable (hx₀ hy₀) in
/-- The map `id ∧ f : S^V ∧ X → S^V ∧ Y`. -/
abbrev repSmashMap (V : Type*) [NormedAddCommGroup V] [DistribMulAction G V]
    (f : PointedEquivariantMap G X Y x₀ y₀) :
    PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀) Smash.base Smash.base :=
  smashMap onePoint_smul_infty hx₀ hy₀ f

/-- The map `[S^V ∧ X, S^V ∧ Y]⁰_G → [S^V ∧ X', S^V ∧ Y']⁰_G` of pointed `G`-maps `α : X' → X` and
`β : Y → Y'`. -/
def repClassesMap (V : Type*) [NormedAddCommGroup V] [DistribMulAction G V]
    (α : PointedEquivariantMap G X' X x₀' x₀) (β : PointedEquivariantMap G Y Y' y₀ y₀') :
    RepClasses hx₀ hy₀ V → RepClasses hx₀' hy₀' V :=
  Quotient.map (fun f ↦ (repSmashMap hy₀ hy₀' V β).comp (f.comp (repSmashMap hx₀' hx₀ V α)))
    fun _ _ h ↦ (PointedEquivariantHomotopic.refl _).comp
      (h.comp (PointedEquivariantHomotopic.refl _))

section

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [DistribMulAction G U] [DistribMulAction G V] [DistribMulAction G W]

theorem translate_smashMap (φ : (U × V) ≃ₗ[ℝ] W) (f : PointedEquivariantMap G X Y x₀ y₀) (u : U)
    (z : RepSuspension G V hx₀) : (repSmashMap hx₀ hy₀ W f).1 (translate hx₀ φ u z) =
      translate hy₀ φ u ((repSmashMap hx₀ hy₀ V f).1 z) := by
  induction z using RepSuspension.induction with
  | hbase => rw [translate_base, (repSmashMap hx₀ hy₀ W f).2, (repSmashMap hx₀ hy₀ V f).2,
      translate_base]
  | hmk v x =>
    rw [translate_mk]
    exact (translate_mk hy₀ φ u v (f.1 x)).symm

theorem stabClasses_repClassesMap (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (α : PointedEquivariantMap G X' X x₀' x₀) (β : PointedEquivariantMap G Y Y' y₀ y₀')
    (c : RepClasses hx₀ hy₀ V) :
    stabClasses hx₀' hy₀' φ hφ (repClassesMap V α β c) =
      repClassesMap W α β (stabClasses hx₀ hy₀ φ hφ c) := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk
      (eq_stabMap_of_translate hx₀' hy₀' φ hφ _ fun u z ↦ ?_).symm
    simp only [PointedEquivariantMap.comp_apply]
    rw [translate_smashMap, stabMap_translate, translate_smashMap]

end

/-- **Functoriality of `ω₀ᴳ(X; Y)`**: the map of pointed `G`-maps `α : X' → X` and `β : Y → Y'`. -/
def StableClasses.map (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') : StableClasses hx₀ hy₀ → StableClasses hx₀' hy₀' :=
  StableClasses.lift (fun M c ↦ stableClass (repClassesMap M.Space α β c)) fun _ _ _ φ hφ c ↦
    (congrArg stableClass (stabClasses_repClassesMap (φ.restrictScalars ℝ) hφ α β c).symm).trans
      (stableClass_stab hφ _)

theorem StableClasses.map_stableClass (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') {M : ComplexModule G}
    (c : RepClasses hx₀ hy₀ M.Space) :
    StableClasses.map α β (stableClass c : StableClasses hx₀ hy₀) =
      (stableClass (repClassesMap M.Space α β c) : StableClasses hx₀' hy₀') :=
  StableClasses.lift_stableClass _ _ _ _

theorem StableClasses.map_map_eq_self (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (α' : PointedEquivariantMap G X X' x₀ x₀')
    (β' : PointedEquivariantMap G Y' Y y₀' y₀) (hα : ∀ x, α.1 (α'.1 x) = x)
    (hβ : ∀ y, β'.1 (β.1 y) = y) (z : StableClasses hx₀ hy₀) :
    StableClasses.map α' β' (StableClasses.map α β z : StableClasses hx₀' hy₀') = z := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [map_stableClass, map_stableClass]
  refine congrArg stableClass ?_
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
      fun z ↦ ?_))
    have h1 : ∀ z, (repSmashMap hx₀' hx₀ M.Space α).1 ((repSmashMap hx₀ hx₀' M.Space α').1 z) =
        z := fun z ↦ by
      induction z using RepSuspension.induction with
      | hbase => rw [(repSmashMap hx₀ hx₀' M.Space α').2, (repSmashMap hx₀' hx₀ M.Space α).2]
      | hmk v x => exact congrArg (Smash.mk (v : OnePoint M.Space)) (hα x)
    have h2 : ∀ z, (repSmashMap hy₀' hy₀ M.Space β').1 ((repSmashMap hy₀ hy₀' M.Space β).1 z) =
        z := fun z ↦ by
      induction z using RepSuspension.induction with
      | hbase => rw [(repSmashMap hy₀ hy₀' M.Space β).2, (repSmashMap hy₀' hy₀ M.Space β').2]
      | hmk v x => exact congrArg (Smash.mk (v : OnePoint M.Space)) (hβ x)
    simp only [PointedEquivariantMap.comp_apply]
    rw [h1, h2]

/-- The bijection of the sets of stable maps given by pointed `G`-homeomorphisms `α : X' → X` and
`β : Y → Y'` with inverses `α'` and `β'`. -/
def StableClasses.mapEquiv (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (α' : PointedEquivariantMap G X X' x₀ x₀')
    (β' : PointedEquivariantMap G Y' Y y₀' y₀) (hα : ∀ x, α.1 (α'.1 x) = x)
    (hα' : ∀ x, α'.1 (α.1 x) = x) (hβ : ∀ y, β'.1 (β.1 y) = y) (hβ' : ∀ y, β.1 (β'.1 y) = y) :
    StableClasses hx₀ hy₀ ≃ StableClasses hx₀' hy₀' where
  toFun := StableClasses.map α β
  invFun := StableClasses.map α' β'
  left_inv := map_map_eq_self α β α' β' hα hβ
  right_inv := map_map_eq_self α' β' α β hα' hβ'

/-- Pointed `G`-homeomorphisms induce bijections of the sets of stable maps. -/
theorem StableClasses.bijective_map (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (α' : PointedEquivariantMap G X X' x₀ x₀')
    (β' : PointedEquivariantMap G Y' Y y₀' y₀) (hα : ∀ x, α.1 (α'.1 x) = x)
    (hα' : ∀ x, α'.1 (α.1 x) = x) (hβ : ∀ y, β'.1 (β.1 y) = y) (hβ' : ∀ y, β.1 (β'.1 y) = y) :
    Function.Bijective (StableClasses.map α β : StableClasses hx₀ hy₀ → StableClasses hx₀' hy₀') :=
  (StableClasses.mapEquiv α β α' β' hα hα' hβ hβ').bijective

end Functor

/-! ### Suspension on the level of representatives -/

/-- The base point of `S^A ∧ X` is fixed. -/
theorem suspBase (A : Type*) [NormedAddCommGroup A] [DistribMulAction G A] {X : Type*}
    [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) (g : G) :
    g • (Smash.base : RepSuspension G A hx₀) = Smash.base :=
  Smash.smul_base g

section Assoc

variable {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀)
  {U V W A : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [DistribMulAction G U] [DistribMulAction G V] [DistribMulAction G W]
  [DistribMulAction G A]

/-- The pointed `G`-homeomorphism `S^V ∧ (S^A ∧ X) ≅ S^{V ⊕ A} ∧ X`. -/
def assocMap : PointedEquivariantMap G (RepSuspension G V (suspBase A hx₀))
    (RepSuspension G (V × A) hx₀) Smash.base Smash.base :=
  sphereSumMap hx₀ (LinearEquiv.refl ℝ (V × A)) fun _ _ ↦ rfl

/-- The inverse of the homeomorphism `S^V ∧ (S^A ∧ X) ≅ S^{V ⊕ A} ∧ X`. -/
def assocInv : PointedEquivariantMap G (RepSuspension G (V × A) hx₀)
    (RepSuspension G V (suspBase A hx₀)) Smash.base Smash.base :=
  sphereSumInv hx₀ (LinearEquiv.refl ℝ (V × A)) fun _ _ ↦ rfl

theorem assocMap_mk (v : V) (a : A) (x : X) :
    (assocMap hx₀).1 (Smash.mk (v : OnePoint V) (Smash.mk (a : OnePoint A) x)) =
      Smash.mk (((v, a) : V × A) : OnePoint (V × A)) x :=
  sphereSumHomeomorph_mk hx₀ (LinearEquiv.refl ℝ (V × A)) v a x

theorem assocInv_assocMap (z : RepSuspension G V (suspBase A hx₀)) :
    (assocInv hx₀).1 ((assocMap hx₀).1 z) = z :=
  Homeomorph.symm_apply_apply _ z

theorem assocMap_assocInv (z : RepSuspension G (V × A) hx₀) :
    (assocMap hx₀).1 ((assocInv hx₀).1 z) = z :=
  Homeomorph.apply_symm_apply _ z

variable {hx₀} in
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace X] in
theorem RepSuspension.induction₂ {p : RepSuspension G V (suspBase A hx₀) → Prop}
    (hbase : p Smash.base)
    (hmk : ∀ (v : V) (a : A) x, p (Smash.mk (v : OnePoint V) (Smash.mk (a : OnePoint A) x))) (z) :
    p z := by
  induction z using RepSuspension.induction with
  | hbase => exact hbase
  | hmk v y =>
    induction y using RepSuspension.induction with
    | hbase => exact (congrArg p (Smash.mk_right (v : OnePoint V))).mpr hbase
    | hmk a x => exact hmk v a x

variable {hx₀ hy₀} in
/-- The bijection `[S^V ∧ S^A ∧ X, S^V ∧ S^A ∧ Y]⁰_G ≅ [S^{V ⊕ A} ∧ X, S^{V ⊕ A} ∧ Y]⁰_G`. -/
def assocClasses : RepClasses (suspBase A hx₀) (suspBase A hy₀) V ≃ RepClasses hx₀ hy₀ (V × A) where
  toFun := Quotient.map (fun f ↦ (assocMap hy₀).comp (f.comp (assocInv hx₀)))
    fun _ _ h ↦ (PointedEquivariantHomotopic.refl _).comp
      (h.comp (PointedEquivariantHomotopic.refl _))
  invFun := Quotient.map (fun f ↦ (assocInv hy₀).comp (f.comp (assocMap hx₀)))
    fun _ _ h ↦ (PointedEquivariantHomotopic.refl _).comp
      (h.comp (PointedEquivariantHomotopic.refl _))
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h f =>
      refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
        fun z ↦ ?_))
      simp only [PointedEquivariantMap.comp_apply]
      rw [assocInv_assocMap, assocInv_assocMap]
  right_inv c := by
    induction c using Quotient.inductionOn with
    | h f =>
      refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
        fun z ↦ ?_))
      simp only [PointedEquivariantMap.comp_apply]
      rw [assocMap_assocInv, assocMap_assocInv]

variable (A) in
/-- The isomorphism `U ⊕ (V ⊕ A) ≅ W ⊕ A` of an isomorphism `φ : U ⊕ V ≅ W`. -/
def sumIso {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 U] [Module 𝕜 V] [Module 𝕜 W] [Module 𝕜 A]
    (φ : (U × V) ≃ₗ[𝕜] W) : (U × (V × A)) ≃ₗ[𝕜] (W × A) :=
  (LinearEquiv.prodAssoc 𝕜 U V A).symm.trans (φ.prodCongr (LinearEquiv.refl 𝕜 A))

omit [NormedSpace ℝ U] [FiniteDimensional ℝ U] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem sumIso_smul {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 U] [Module 𝕜 V] [Module 𝕜 W] [Module 𝕜 A]
    {φ : (U × V) ≃ₗ[𝕜] W} (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (g : G) (p) :
    sumIso A φ (g • p) = g • sumIso A φ p :=
  Prod.ext (hφ g (p.1, p.2.1)) rfl

theorem assocMap_translate (φ : (U × V) ≃ₗ[ℝ] W) (u : U) (z : RepSuspension G V (suspBase A hx₀)) :
    (assocMap hx₀).1 (translate (suspBase A hx₀) φ u z) =
      translate hx₀ (sumIso A φ) u ((assocMap hx₀).1 z) := by
  induction z using RepSuspension.induction₂ with
  | hbase => rw [translate_base, (assocMap hx₀).2, (assocMap hx₀).2, translate_base]
  | hmk v a x =>
    rw [translate_mk, assocMap_mk, assocMap_mk, translate_mk]
    rfl

variable {hx₀ hy₀}

theorem assocClasses_stabClasses (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (c : RepClasses (suspBase A hx₀) (suspBase A hy₀) V) :
    assocClasses (stabClasses (suspBase A hx₀) (suspBase A hy₀) φ hφ c) =
      stabClasses hx₀ hy₀ (sumIso A φ) (sumIso_smul hφ) (assocClasses c) := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk
      (eq_stabMap_of_translate hx₀ hy₀ (sumIso A φ) (sumIso_smul hφ) _ fun u z ↦ ?_)
    simp only [PointedEquivariantMap.comp_apply]
    rw [← assocMap_assocInv hx₀ z, ← assocMap_translate, assocInv_assocMap, stabMap_translate,
      assocMap_translate, assocMap_assocInv]

variable (A V) in
/-- The exchange `A ⊕ V ≅ V ⊕ A`. -/
def swapIso (𝕜 : Type*) [Semiring 𝕜] [Module 𝕜 V] [Module 𝕜 A] : (A × V) ≃ₗ[𝕜] (V × A) :=
  LinearEquiv.prodComm 𝕜 A V

variable (A) in
/-- **The suspension map** `[S^V ∧ X, S^V ∧ Y]⁰_G → [S^V ∧ S^A ∧ X, S^V ∧ S^A ∧ Y]⁰_G`: suspension
with `S^A`, followed by the exchange of the factors `S^A` and `S^V` (T. tom Dieck, *Transformation
Groups*, p. 143). -/
def suspendRep (c : RepClasses hx₀ hy₀ V) : RepClasses (suspBase A hx₀) (suspBase A hy₀) V :=
  assocClasses.symm (stabClasses hx₀ hy₀ (swapIso V A ℝ) (fun _ _ ↦ rfl) c)

theorem assocClasses_suspendRep (c : RepClasses hx₀ hy₀ V) :
    assocClasses (suspendRep A c) = stabClasses hx₀ hy₀ (swapIso V A ℝ) (fun _ _ ↦ rfl) c :=
  Equiv.apply_symm_apply _ _

/-- The suspension maps are compatible with stabilization. -/
theorem suspendRep_stabClasses (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (c : RepClasses hx₀ hy₀ V) : suspendRep A (stabClasses hx₀ hy₀ φ hφ c) =
      stabClasses (suspBase A hx₀) (suspBase A hy₀) φ hφ (suspendRep A c) := by
  refine assocClasses.injective ?_
  rw [assocClasses_stabClasses, assocClasses_suspendRep, assocClasses_suspendRep]
  let χ : ((A × U) × V) ≃ₗ[ℝ] (W × A) :=
    (LinearEquiv.prodAssoc ℝ A U V).trans
      (((LinearEquiv.refl ℝ A).prodCongr φ).trans (swapIso W A ℝ))
  have hχ : ∀ (g : G) p, χ (g • p) = g • χ p := fun g p ↦ Prod.ext (hφ g (p.1.2, p.2)) rfl
  rw [stabClasses_stabClasses (swapIso W A ℝ) (fun _ _ ↦ rfl) φ hφ χ hχ
      fun u ↦ ⟨u.1, u.2, fun _ ↦ rfl⟩,
    stabClasses_stabClasses (sumIso A φ) (sumIso_smul hφ) (swapIso V A ℝ) (fun _ _ ↦ rfl) χ hχ
      fun u ↦ ⟨u.2, u.1, fun _ ↦ rfl⟩]

end Assoc

/-! ### The suspension map on stable maps -/

section Suspend

variable {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}

section Real

variable (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A]

/-- **The suspension map** `σ_A : ω₀ᴳ(X; Y) → ω₀ᴳ(S^A ∧ X; S^A ∧ Y)` of a real representation `A`
(T. tom Dieck, *Transformation Groups*, p. 143). -/
def StableClasses.suspend :
    StableClasses hx₀ hy₀ → StableClasses (suspBase A hx₀) (suspBase A hy₀) :=
  StableClasses.lift (fun M c ↦ stableClass (suspendRep (V := M.Space) A c)) fun _ _ _ φ hφ c ↦
    (congrArg stableClass (suspendRep_stabClasses (φ.restrictScalars ℝ) hφ c)).trans
      (stableClass_stab hφ _)

/-- The suspension map on representatives, for an arbitrary complex representation `V`. -/
theorem StableClasses.suspend_stableClass {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
    (c : RepClasses hx₀ hy₀ V) : StableClasses.suspend A (stableClass c) =
      (stableClass (suspendRep A c) : StableClasses (suspBase A hx₀) (suspBase A hy₀)) := by
  obtain ⟨M, e, he⟩ := exists_complexModule G V
  let φ : (PUnit.{1} × V) ≃ₗ[ℂ] M.Space := LinearEquiv.uniqueProd.trans e
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun g p ↦ he g p.2
  rw [← stableClass_stab hφ c, ← stableClass_stab hφ (suspendRep A c)]
  exact (StableClasses.lift_stableClass _ _ _ _).trans
    (congrArg stableClass (suspendRep_stabClasses (φ.restrictScalars ℝ) hφ c))

end Real

section Complex

variable (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [DistribMulAction G A] [SMulCommClass G ℂ A]

/-- The inverse of `σ_A` for a complex representation `A`: an element of
`[S^V ∧ S^A ∧ X, S^V ∧ S^A ∧ Y]⁰_G` is considered as an element of
`[S^{V ⊕ A} ∧ X, S^{V ⊕ A} ∧ Y]⁰_G`. -/
def StableClasses.desuspend :
    StableClasses (suspBase A hx₀) (suspBase A hy₀) → StableClasses hx₀ hy₀ :=
  StableClasses.lift (fun M c ↦ stableClass (V := M.Space × A) (assocClasses c))
    fun _ _ _ φ hφ c ↦
      (congrArg stableClass (assocClasses_stabClasses (φ.restrictScalars ℝ) hφ c)).trans
        (stableClass_stab (φ := sumIso A φ) (sumIso_smul hφ) _)

/-- **Proposition (6.4) for complex representations** of T. tom Dieck, *Transformation Groups*,
p. 143: the suspension map `σ_A` is bijective. -/
theorem StableClasses.bijective_suspend_of_complex :
    Function.Bijective (StableClasses.suspend A :
      StableClasses hx₀ hy₀ → StableClasses (suspBase A hx₀) (suspBase A hy₀)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨StableClasses.desuspend A, fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
    rw [suspend_stableClass]
    refine (StableClasses.lift_stableClass _ _ _ _).trans ?_
    rw [assocClasses_suspendRep]
    exact stableClass_stab (φ := swapIso M.Space A ℂ) (fun _ _ ↦ rfl) c
  · obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
    have h : StableClasses.desuspend A (stableClass c) =
        (stableClass (V := M.Space × A) (assocClasses c) : StableClasses hx₀ hy₀) :=
      StableClasses.lift_stableClass _ _ _ _
    rw [h, suspend_stableClass, ← stableClass_stab (φ := swapIso M.Space A ℂ) (fun _ _ ↦ rfl) c]
    refine congrArg stableClass (assocClasses.injective ?_)
    rw [assocClasses_suspendRep]
    refine Eq.trans ?_ (assocClasses_stabClasses _ _ c).symm
    exact stabClasses_eq_of_complex (swapIso (M.Space × A) A ℂ)
      (sumIso A (swapIso M.Space A ℂ)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (assocClasses c)

end Complex

end Suspend

/-! ### Real representations -/

section Complexification

/-- The sum `A ⊕ A` with the complex structure `i (a, b) = (-b, a)`. -/
def Complexified (A : Type*) : Type _ := A × A

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

instance : AddCommGroup (Complexified A) := inferInstanceAs (AddCommGroup (A × A))

instance [DistribMulAction G A] : DistribMulAction G (Complexified A) :=
  inferInstanceAs (DistribMulAction G (A × A))

instance : Module ℝ (Complexified A) := inferInstanceAs (Module ℝ (A × A))

instance [FiniteDimensional ℝ A] : FiniteDimensional ℝ (Complexified A) :=
  inferInstanceAs (FiniteDimensional ℝ (A × A))

instance : Module ℂ (Complexified A) where
  smul z p := (z.re • p.1 - z.im • p.2, z.re • p.2 + z.im • p.1)
  one_smul p := by
    change ((1 : ℂ).re • p.1 - (1 : ℂ).im • p.2, (1 : ℂ).re • p.2 + (1 : ℂ).im • p.1) = p
    refine Prod.ext ?_ ?_ <;> simp
  mul_smul z w p := by
    change ((z * w).re • p.1 - (z * w).im • p.2, (z * w).re • p.2 + (z * w).im • p.1) =
      (z.re • (w.re • p.1 - w.im • p.2) - z.im • (w.re • p.2 + w.im • p.1),
        z.re • (w.re • p.2 + w.im • p.1) + z.im • (w.re • p.1 - w.im • p.2))
    rw [Complex.mul_re, Complex.mul_im]
    refine Prod.ext ?_ ?_ <;> module
  smul_zero z := by
    change (z.re • (0 : A) - z.im • (0 : A), z.re • (0 : A) + z.im • (0 : A)) = 0
    simp
  smul_add z p q := by
    change (z.re • (p.1 + q.1) - z.im • (p.2 + q.2), z.re • (p.2 + q.2) + z.im • (p.1 + q.1)) =
      ((z.re • p.1 - z.im • p.2) + (z.re • q.1 - z.im • q.2),
        (z.re • p.2 + z.im • p.1) + (z.re • q.2 + z.im • q.1))
    refine Prod.ext ?_ ?_ <;> module
  add_smul z w p := by
    change ((z + w).re • p.1 - (z + w).im • p.2, (z + w).re • p.2 + (z + w).im • p.1) =
      ((z.re • p.1 - z.im • p.2) + (w.re • p.1 - w.im • p.2),
        (z.re • p.2 + z.im • p.1) + (w.re • p.2 + w.im • p.1))
    rw [Complex.add_re, Complex.add_im]
    refine Prod.ext ?_ ?_ <;> module
  zero_smul p := by
    change ((0 : ℂ).re • p.1 - (0 : ℂ).im • p.2, (0 : ℂ).re • p.2 + (0 : ℂ).im • p.1) = 0
    simp

theorem Complexified.smul_def (z : ℂ) (p : Complexified A) :
    z • p = (z.re • p.1 - z.im • p.2, z.re • p.2 + z.im • p.1) := rfl

instance : IsScalarTower ℝ ℂ (Complexified A) where
  smul_assoc r z p := by
    change ((r • z).re • p.1 - (r • z).im • p.2, (r • z).re • p.2 + (r • z).im • p.1) =
      (r • (z.re • p.1 - z.im • p.2), r • (z.re • p.2 + z.im • p.1))
    rw [Complex.smul_re, Complex.smul_im]
    refine Prod.ext ?_ ?_ <;> module

instance [DistribMulAction G A] [SMulCommClass G ℝ A] : SMulCommClass G ℂ (Complexified A) where
  smul_comm g z p := by
    change (g • (z.re • p.1 - z.im • p.2), g • (z.re • p.2 + z.im • p.1)) =
      (z.re • g • p.1 - z.im • g • p.2, z.re • g • p.2 + z.im • g • p.1)
    rw [smul_sub, smul_add, smul_comm g, smul_comm g, smul_comm g, smul_comm g]

variable (G A) in
/-- For each real representation `A` the sum `A ⊕ A` carries a complex structure for which `G` acts
complex linearly (T. tom Dieck, *Transformation Groups*, p. 143). -/
theorem exists_complexModule_prod_self [FiniteDimensional ℝ A] [DistribMulAction G A]
    [SMulCommClass G ℝ A] : ∃ (B : ComplexModule G) (k : (A × A) ≃ₗ[ℝ] B.Space),
      ∀ (g : G) p, k (g • p) = g • k p := by
  have : FiniteDimensional ℂ (Complexified A) := FiniteDimensional.right ℝ ℂ _
  obtain ⟨B, e, he⟩ := exists_complexModule G (Complexified A)
  exact ⟨B, e.restrictScalars ℝ, he⟩

end Complexification

section Real

variable {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀) {V A B : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [DistribMulAction G V] [DistribMulAction G A] [DistribMulAction G B]

/-- The map `S^V ∧ X → S^V ∧ S^A ∧ X`, `v ∧ x ↦ v ∧ a ∧ x`, of a point `a ∈ A`. -/
def insertPoint (a : A) (z : RepSuspension G V hx₀) : RepSuspension G V (suspBase A hx₀) :=
  (assocInv hx₀).1 (translate hx₀ (swapIso V A ℝ) a z)

theorem insertPoint_mk (a : A) (v : V) (x : X) :
    insertPoint hx₀ a (Smash.mk (v : OnePoint V) x) =
      Smash.mk (v : OnePoint V) (Smash.mk (a : OnePoint A) x) := by
  rw [insertPoint, translate_mk, ← assocInv_assocMap hx₀ (Smash.mk (v : OnePoint V) _),
    assocMap_mk]
  rfl

theorem insertPoint_base (a : A) :
    insertPoint hx₀ a (Smash.base : RepSuspension G V hx₀) = Smash.base := by
  rw [insertPoint, translate_base, (assocInv hx₀).2]

theorem exists_insertPoint_eq (y : RepSuspension G V (suspBase A hx₀)) :
    ∃ (a : A) (z : RepSuspension G V hx₀), insertPoint hx₀ a z = y := by
  obtain ⟨a, z, h⟩ := exists_translate_eq hx₀ (swapIso V A ℝ) ((assocMap hx₀).1 y)
  exact ⟨a, z, by rw [insertPoint, h, assocInv_assocMap]⟩

variable (A) {hx₀ hy₀} in
/-- The suspension map on representatives. -/
def suspendMap (f : PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀)
    Smash.base Smash.base) :
    PointedEquivariantMap G (RepSuspension G V (suspBase A hx₀))
      (RepSuspension G V (suspBase A hy₀)) Smash.base Smash.base :=
  (assocInv hy₀).comp ((stabMap (swapIso V A ℝ) (fun _ _ ↦ rfl) f).comp (assocMap hx₀))

variable {hx₀ hy₀} in
theorem suspendRep_mk (f : PointedEquivariantMap G (RepSuspension G V hx₀)
    (RepSuspension G V hy₀) Smash.base Smash.base) :
    suspendRep A (.mk f) = .mk (suspendMap A f) := rfl

variable {hx₀ hy₀} in
theorem suspendMap_insertPoint (f : PointedEquivariantMap G (RepSuspension G V hx₀)
    (RepSuspension G V hy₀) Smash.base Smash.base) (a : A) (z : RepSuspension G V hx₀) :
    (suspendMap A f).1 (insertPoint hx₀ a z) = insertPoint hy₀ a (f.1 z) := by
  simp only [suspendMap, PointedEquivariantMap.comp_apply, insertPoint]
  rw [assocMap_assocInv]
  exact congrArg (assocInv hy₀).1 (stabMap_translate hx₀ hy₀ _ _ f a z)

variable (k : (A × A) ≃ₗ[ℝ] B) (hk : ∀ (g : G) p, k (g • p) = g • k p)

/-- The homeomorphism `S^V ∧ S^A ∧ S^A ∧ X ≅ S^V ∧ S^B ∧ X` of an isomorphism `k : A ⊕ A ≅ B`
sends `v ∧ a ∧ a' ∧ x` to `v ∧ k(a, a') ∧ x`. -/
theorem smashMap_insertPoint_insertPoint (a a' : A) (z : RepSuspension G V hx₀) :
    (repSmashMap (suspBase A (suspBase A hx₀)) (suspBase B hx₀) V (sphereSumMap hx₀ k hk)).1
      (insertPoint (suspBase A hx₀) a (insertPoint hx₀ a' z)) = insertPoint hx₀ (k (a, a')) z := by
  induction z using RepSuspension.induction with
  | hbase => rw [insertPoint_base, insertPoint_base, insertPoint_base,
      (repSmashMap (suspBase A (suspBase A hx₀)) (suspBase B hx₀) V (sphereSumMap hx₀ k hk)).2]
  | hmk v x =>
    rw [insertPoint_mk, insertPoint_mk, insertPoint_mk]
    exact congrArg (Smash.mk (v : OnePoint V)) (sphereSumHomeomorph_mk hx₀ k a a' x)

variable {hx₀ hy₀} in
/-- **The relation `σ_A σ_A = σ_{A ⊕ A}`** (T. tom Dieck, *Transformation Groups*, p. 143). -/
theorem suspendRep_suspendRep (c : RepClasses hx₀ hy₀ V) :
    repClassesMap V (sphereSumInv hx₀ k hk) (sphereSumMap hy₀ k hk)
      (suspendRep A (suspendRep A c)) = suspendRep B c := by
  induction c using Quotient.inductionOn with
  | h f =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
      fun y ↦ ?_))
    obtain ⟨b, z, rfl⟩ := exists_insertPoint_eq hx₀ y
    obtain ⟨⟨a, a'⟩, rfl⟩ := k.surjective b
    have h1 : ∀ w, (repSmashMap (suspBase B hx₀) (suspBase A (suspBase A hx₀)) V
        (sphereSumInv hx₀ k hk)).1 ((repSmashMap (suspBase A (suspBase A hx₀)) (suspBase B hx₀) V
          (sphereSumMap hx₀ k hk)).1 w) = w := fun w ↦ by
      induction w using RepSuspension.induction with
      | hbase =>
        rw [(repSmashMap (suspBase A (suspBase A hx₀)) (suspBase B hx₀) V
          (sphereSumMap hx₀ k hk)).2, (repSmashMap (suspBase B hx₀) (suspBase A (suspBase A hx₀)) V
            (sphereSumInv hx₀ k hk)).2]
      | hmk v x =>
        exact congrArg (Smash.mk (v : OnePoint V)) (Homeomorph.symm_apply_apply _ x)
    refine Eq.trans ?_ (suspendMap_insertPoint f _ z).symm
    rw [← smashMap_insertPoint_insertPoint hx₀ k hk, ← smashMap_insertPoint_insertPoint hy₀ k hk]
    refine congrArg (repSmashMap (suspBase A (suspBase A hy₀)) (suspBase B hy₀) V
      (sphereSumMap hy₀ k hk)).1 (Eq.trans (congrArg (suspendMap A (suspendMap A f)).1 (h1 _)) ?_)
    exact (suspendMap_insertPoint _ _ _).trans
      (congrArg (insertPoint (suspBase A hy₀) a) (suspendMap_insertPoint _ _ _))

variable (A) [SMulCommClass G ℝ A]

variable {hx₀ hy₀}

theorem StableClasses.bijective_suspend_suspend :
    Function.Bijective fun z : StableClasses hx₀ hy₀ ↦
      StableClasses.suspend A (StableClasses.suspend A z) := by
  obtain ⟨B, k, hk⟩ := exists_complexModule_prod_self G A
  let M : StableClasses (suspBase A (suspBase A hx₀)) (suspBase A (suspBase A hy₀)) →
      StableClasses (suspBase B.Space hx₀) (suspBase B.Space hy₀) :=
    StableClasses.map (sphereSumInv hx₀ k hk) (sphereSumMap hy₀ k hk)
  have hM : Function.Bijective M := StableClasses.bijective_map _ _ (sphereSumMap hx₀ k hk)
    (sphereSumInv hy₀ k hk) (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _)
    (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _)
  have h : (fun z : StableClasses hx₀ hy₀ ↦ M (StableClasses.suspend A
      (StableClasses.suspend A z))) = StableClasses.suspend B.Space := by
    funext z
    obtain ⟨N, c, rfl⟩ := exists_stableClass_eq z
    rw [suspend_stableClass, suspend_stableClass, suspend_stableClass]
    exact (StableClasses.map_stableClass _ _ _).trans
      (congrArg stableClass (suspendRep_suspendRep k hk c))
  refine (Function.Bijective.of_comp_iff' hM _).1 ?_
  change Function.Bijective (fun z : StableClasses hx₀ hy₀ ↦ M (StableClasses.suspend A
      (StableClasses.suspend A z)))
  rw [h]
  exact StableClasses.bijective_suspend_of_complex B.Space

theorem StableClasses.injective_suspend : Function.Injective (StableClasses.suspend A :
    StableClasses hx₀ hy₀ → StableClasses (suspBase A hx₀) (suspBase A hy₀)) :=
  fun _ _ h ↦ (bijective_suspend_suspend A).1 (congrArg (StableClasses.suspend A) h)

/-- **Proposition (6.4)** of T. tom Dieck, *Transformation Groups*, p. 143, for the sphere spectrum:
for each real representation `A` of `G` the suspension map
`σ_A : ω₀ᴳ(X; Y) → ω₀ᴳ(S^A ∧ X; S^A ∧ Y)` is bijective. -/
theorem StableClasses.bijective_suspend : Function.Bijective (StableClasses.suspend A :
    StableClasses hx₀ hy₀ → StableClasses (suspBase A hx₀) (suspBase A hy₀)) := by
  refine ⟨injective_suspend A, fun z ↦ ?_⟩
  obtain ⟨w, hw⟩ := (bijective_suspend_suspend A).2 (StableClasses.suspend A z)
  exact ⟨w, injective_suspend A hw⟩

end Real

end TopComb
