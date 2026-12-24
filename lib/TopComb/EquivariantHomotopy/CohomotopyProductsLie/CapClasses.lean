module

public import TopComb.EquivariantHomotopy.CohomotopyProducts.SuspendedDiagonals
public import TopComb.EquivariantHomotopy.StableTheoryLie.ShiftMaps
public import TopComb.EquivariantHomotopy.AdmissibleStable.Composition

/-!
# Products of stable maps along a diagonal map, over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group. Let `θ : Y → K ∧ Y'` be a pointed `G`-map. A
stable map `S^A ∧ K → S^B` gives the stable map `S^A ∧ Y → S^A ∧ K ∧ Y' → S^B ∧ Y'`. On
representatives this is the map `TopComb.capMap`, which is defined for each group `G`. The induced
homomorphisms of the stable groups over `𝒜` define the products of stable equivariant cohomotopy and
its action on other theories (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3,
p. 193–194).

* `StableClassesOver.cap`: the homomorphism `ω₀ᴳ(S^A ∧ K; S^B) → ω₀ᴳ(S^A ∧ Y; S^B ∧ Y')`.
* `StableClassesOver.cap_comp`: the rule for composites, which gives the associativity of the
  products.
* `StableClassesOver.mapHom_cap`: naturality.
* `StableClassesOver.cap_shift`, `StableClassesOver.mapHom_twistMap_cap`: compatibility with the
  shift maps and with the suspension homomorphisms.
* `StableClassesOver.toStableClasses_cap`: over all representations it is `StableClasses.cap`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti

universe u v

namespace TopComb

open AdmissibleReps AdditiveSystem

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G}

/-- The composite of the map along the diagonal of `K` with the map `K → S⁰` in the first factor
does not change the map. -/
theorem capMap_pointed_comp_counit {W A B : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction G W]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [DistribMulAction G B]
    {K Y : Type*} [TopologicalSpace K] [MulAction G K] {k₀ : K} {hk₀ : ∀ g : G, g • k₀ = k₀}
    [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}
    {θ : PointedEquivariantMap G Y (Smash hk₀ hy₀) y₀ Smash.base}
    {θ' : PointedEquivariantMap G Y (Smash (ZeroSphere.fix.{u} G) hy₀) y₀ Smash.base}
    {ε : PointedEquivariantMap G K (ZeroSphere.{u}) k₀ (Sum.inr PUnit.unit)}
    (h : ∀ y, ∃ k, θ.1 y = Smash.mk k y ∧ θ'.1 y = Smash.mk (ε.1 k) y)
    (f : PointedEquivariantMap G (SphereSpace.{u} G W A) (SphereSpace.{u} G W B)
      Smash.base Smash.base) :
    capMap (hy₀ := hy₀) (f.comp (repSmashMap (suspBase A hk₀) (suspBase A (ZeroSphere.fix.{u} G)) W
      (repSmashMap hk₀ (ZeroSphere.fix.{u} G) A ε))) θ = capMap f θ' :=
  smashSpace_ext hy₀ fun w a y ↦ by
    obtain ⟨k, h1, h2⟩ := h y
    rw [capMap_mk _ h1, capMap_mk _ h2]
    rfl

namespace StableClassesOver

/-- Two stable maps between different spaces are represented over a common representation. -/
theorem exists_common_stableClassOver {X Y X' Y' : Type*} [TopologicalSpace X] [MulAction G X]
    {x₀ : X} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} [TopologicalSpace X'] [MulAction G X']
    {x₀' : X'} [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'} {hx₀ : ∀ g : G, g • x₀ = x₀}
    {hy₀ : ∀ g : G, g • y₀ = y₀} {hx₀' : ∀ g : G, g • x₀' = x₀'} {hy₀' : ∀ g : G, g • y₀' = y₀'}
    (z : StableClassesOver 𝒜 hx₀ hy₀) (w : StableClassesOver 𝒜 hx₀' hy₀') :
    ∃ (V : ComplexRep G) (hV : V ∈ 𝒜) (c : RepClasses hx₀ hy₀ V) (d : RepClasses hx₀' hy₀' V),
      stableClassOver hV c = z ∧ stableClassOver hV d = w :=
  Pairing.exists_common_pair (T := stableMapSystem hx₀ hy₀) (T' := stableMapSystem hx₀' hy₀') z w

variable {A B D : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [DistribMulAction G B]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [DistribMulAction G D]
  {K Y Y' : Type*} [TopologicalSpace K] [MulAction G K] {k₀ : K} {hk₀ : ∀ g : G, g • k₀ = k₀}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
  [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'} {hy₀' : ∀ g : G, g • y₀' = y₀'}
  (θ : PointedEquivariantMap G Y (Smash hk₀ hy₀') y₀ Smash.base) {V : ComplexRep G}

variable (A B) in
/-- The morphism of systems given by the maps along `θ : Y → K ∧ Y'`. -/
def capSystemHom : AdditiveSystem.Hom
    (stableMapSystem (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G)))
    (stableMapSystem (suspBase A hy₀) (suspBase B hy₀')) where
  app V c := StableClasses.capRep (W := V) hy₀ θ c
  app_map e c := by
    induction c using Quotient.inductionOn with
    | h f =>
      exact congrArg PointedEquivariantHomotopyClasses.mk
        (capMap_stabMap f θ (e.toEquiv.restrictScalars ℝ) e.map_smul)
  app_add V c d := by
    induction c using Quotient.inductionOn with
    | h f =>
      induction d using Quotient.inductionOn with
      | h g =>
        exact congrArg PointedEquivariantHomotopyClasses.mk
          (capMap_pinchAdd θ (complexPinch G V) f g)

/-- **The homomorphism** `ω₀ᴳ(S^A ∧ K; S^B) → ω₀ᴳ(S^A ∧ Y; S^B ∧ Y')` of the stable groups over the
class `𝒜`, for a pointed `G`-map `θ : Y → K ∧ Y'`. -/
def cap : StableClassesOver 𝒜 (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G)) →+
    StableClassesOver 𝒜 (suspBase A hy₀) (suspBase B hy₀') :=
  (capSystemHom A B hy₀ θ).lim 𝒜

/-- The value on the class of a map. -/
theorem cap_stableClassOver (hV : V ∈ 𝒜)
    (f : PointedEquivariantMap G (RepSuspension G V (suspBase A hk₀)) (SphereSpace.{u} G V B)
      Smash.base Smash.base) :
    cap hy₀ θ (stableClassOver hV (.mk f)) = stableClassOver hV (.mk (capMap f θ)) :=
  AdditiveSystem.Hom.lim_clsOver (capSystemHom A B hy₀ θ) hV _

/-- **The comparison** with the homomorphism for all representations. -/
theorem toStableClasses_cap
    (z : StableClassesOver 𝒜 (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G))) :
    toStableClasses 𝒜 _ _ (cap hy₀ θ z) = StableClasses.cap hy₀ θ (toStableClasses 𝒜 _ _ z) := by
  induction z using stableClassOver_induction with
  | h V hV c =>
    obtain ⟨f, rfl⟩ := Quotient.exists_rep c
    refine (congrArg _ (cap_stableClassOver hy₀ θ hV f)).trans
      ((toStableClasses_stableClassOver hV _).trans ?_)
    refine Eq.trans (StableClasses.cap_stableClass hy₀ θ f).symm ?_
    exact congrArg _ (toStableClasses_stableClassOver hV _).symm

/-- The homomorphism is compatible with the change of the class of representations. -/
theorem inclusion_cap {ℬ : AdmissibleReps G} (h : 𝒜 ≤ ℬ)
    (z : StableClassesOver 𝒜 (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G))) :
    inclusion h (cap hy₀ θ z) = cap hy₀ θ (inclusion h z) :=
  AdditiveSystem.inclusion_lim (capSystemHom A B hy₀ θ) h z

/-- The homomorphism is compatible with shift maps. -/
theorem cap_shift {E A' B' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DistribMulAction G E]
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A'] [DistribMulAction G A']
    [NormedAddCommGroup B'] [NormedSpace ℝ B'] [FiniteDimensional ℝ B'] [DistribMulAction G B']
    (φ : (E × A) ≃ₗ[ℝ] A') (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (ψ : (E × B) ≃ₗ[ℝ] B') (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p)
    (z : StableClassesOver 𝒜 (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G))) :
    cap hy₀ θ (shift φ hφ ψ hψ z) = shift φ hφ ψ hψ (cap hy₀ θ z) := by
  induction z using stableClassOver_induction with
  | h V hV c =>
    obtain ⟨f, rfl⟩ := Quotient.exists_rep c
    refine (congrArg _ (shift_stableClassOver hV f)).trans ((cap_stableClassOver hy₀ θ hV _).trans
      ?_)
    refine Eq.trans ?_ (congrArg _ (cap_stableClassOver hy₀ θ hV f)).symm
    refine Eq.trans ?_ (shift_stableClassOver hV _).symm
    exact congrArg (fun k ↦ stableClassOver hV (.mk k)) (capMap_repShiftMap f θ φ hφ ψ hψ)

variable {K₁ K₂ Y₁ : Type*} [TopologicalSpace K₁] [MulAction G K₁] {k₁ : K₁}
  {hk₁ : ∀ g : G, g • k₁ = k₁} [TopologicalSpace K₂] [MulAction G K₂] {k₂ : K₂}
  {hk₂ : ∀ g : G, g • k₂ = k₂} [TopologicalSpace Y₁] [MulAction G Y₁] {y₁ : Y₁}
  (hy₁ : ∀ g : G, g • y₁ = y₁)

variable {θ} in
/-- **The rule for composites**, which contains the associativity of the products: if
`(δ ∧ 1) ∘ θ = (1 ∧ θ₂) ∘ θ₁` on points, then the class along `θ` of `w ∘ (class of z along δ)` is
the composite of the classes of `z` along `θ₁` and of `w` along `θ₂`. -/
theorem cap_comp {δ : PointedEquivariantMap G K (Smash hk₁ hk₂) k₀ Smash.base}
    {θ₁ : PointedEquivariantMap G Y (Smash hk₁ hy₁) y₀ Smash.base}
    {θ₂ : PointedEquivariantMap G Y₁ (Smash hk₂ hy₀') y₁ Smash.base}
    (h : ∀ y, ∃ k l l' z y', θ.1 y = Smash.mk k y' ∧ δ.1 k = Smash.mk l l' ∧
      θ₁.1 y = Smash.mk l z ∧ θ₂.1 z = Smash.mk l' y')
    (w : StableClassesOver 𝒜 (suspBase B hk₂) (suspBase D (ZeroSphere.fix.{u} G)))
    (z : StableClassesOver 𝒜 (suspBase A hk₁) (suspBase B (ZeroSphere.fix.{u} G))) :
    cap hy₀ θ (w ⊚ₛ cap hk₀ δ z) = cap hy₁ θ₂ w ⊚ₛ cap hy₀ θ₁ z := by
  obtain ⟨V, hV, d, c, rfl, rfl⟩ := exists_common_stableClassOver w z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  obtain ⟨f', rfl⟩ := Quotient.exists_rep d
  refine (congrArg (fun y ↦ cap hy₀ θ (_ ⊚ₛ y)) (cap_stableClassOver hk₀ δ hV f)).trans ?_
  refine (congrArg _ (comp_stableClassOver hV _ _)).trans ((cap_stableClassOver hy₀ θ hV _).trans
    ?_)
  refine Eq.trans ?_ (congrArg₂ (fun y z ↦ y ⊚ₛ z) (cap_stableClassOver hy₁ θ₂ hV f')
    (cap_stableClassOver hy₀ θ₁ hV f)).symm
  refine Eq.trans ?_ (comp_stableClassOver hV _ _).symm
  exact congrArg (fun k ↦ stableClassOver hV (.mk k)) (capMap_comp h f f')

variable {θ hy₀ hy₁} in
/-- **Naturality** of the classes along `θ`. -/
theorem mapHom_cap {Y₁' : Type*} [TopologicalSpace Y₁'] [MulAction G Y₁'] {y₁' : Y₁'}
    {hy₁' : ∀ g : G, g • y₁' = y₁'}
    {θ₁ : PointedEquivariantMap G Y₁ (Smash hk₁ hy₁') y₁ Smash.base}
    {β : PointedEquivariantMap G Y Y₁ y₀ y₁} {β' : PointedEquivariantMap G Y' Y₁' y₀' y₁'}
    {α : PointedEquivariantMap G K K₁ k₀ k₁}
    (h : ∀ y, ∃ k y', θ.1 y = Smash.mk k y' ∧ θ₁.1 (β.1 y) = Smash.mk (α.1 k) (β'.1 y'))
    (z : StableClassesOver 𝒜 (suspBase A hk₁) (suspBase B (ZeroSphere.fix.{u} G))) :
    (mapHom (repSmashMap hy₀ hy₁ A β) (.id G Smash.base) (cap hy₁ θ₁ z) :
      StableClassesOver 𝒜 (suspBase A hy₀) (suspBase B hy₁')) =
        mapHom (.id G Smash.base) (repSmashMap hy₀' hy₁' B β')
        (cap hy₀ θ (mapHom (repSmashMap hk₀ hk₁ A α) (.id G Smash.base) z :
          StableClassesOver 𝒜 (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G)))) := by
  induction z using stableClassOver_induction with
  | h V hV c =>
    obtain ⟨f, rfl⟩ := Quotient.exists_rep c
    refine (congrArg _ (cap_stableClassOver hy₁ θ₁ hV f)).trans
      ((mapHom_stableClassOver _ _ hV _).trans ?_)
    refine Eq.trans ?_ (congrArg (fun z ↦ mapHom _ _ (cap hy₀ θ z))
      (mapHom_stableClassOver _ _ hV _)).symm
    refine Eq.trans ?_ (congrArg _ (cap_stableClassOver hy₀ θ hV _)).symm
    refine Eq.trans ?_ (mapHom_stableClassOver _ _ hV _).symm
    refine congrArg (fun k ↦ stableClassOver hV (.mk k)) ?_
    rw [repSmashMap_id, repSmashMap_id, repSmashMap_id]
    exact capMap_naturality h f

/-- The class along a diagonal map `θ : Y → K ∧ Y` of a composite `S^A ∧ K → S^A ∧ S⁰ → S^B ∧ S⁰` is
the class along the composite `Y → K ∧ Y → S⁰ ∧ Y`. -/
theorem cap_counit {θ : PointedEquivariantMap G Y (Smash hk₀ hy₀) y₀ Smash.base}
    {θ' : PointedEquivariantMap G Y (Smash (ZeroSphere.fix.{u} G) hy₀) y₀ Smash.base}
    {ε : PointedEquivariantMap G K (ZeroSphere.{u}) k₀ (Sum.inr PUnit.unit)}
    (h : ∀ y, ∃ k, θ.1 y = Smash.mk k y ∧ θ'.1 y = Smash.mk (ε.1 k) y)
    (z : StableClassesOver 𝒜 (suspBase A (ZeroSphere.fix.{u} G))
      (suspBase B (ZeroSphere.fix.{u} G))) :
    cap hy₀ θ (mapHom (repSmashMap hk₀ (ZeroSphere.fix.{u} G) A ε) (.id G Smash.base) z :
      StableClassesOver 𝒜 (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G))) =
        cap hy₀ θ' z := by
  induction z using stableClassOver_induction with
  | h V hV c =>
    obtain ⟨f, rfl⟩ := Quotient.exists_rep c
    refine (congrArg _ (mapHom_stableClassOver _ _ hV _)).trans
      ((cap_stableClassOver hy₀ θ hV _).trans ?_)
    refine Eq.trans ?_ (cap_stableClassOver hy₀ θ' hV f).symm
    refine congrArg (fun k ↦ stableClassOver hV (.mk k)) ?_
    rw [repSmashMap_id]
    exact capMap_pointed_comp_counit h f

/-- The composite of the class along the diagonal of `K` with the map `K → S⁰`. -/
theorem mapHom_counit_cap {θ : PointedEquivariantMap G K (Smash hk₀ hk₀) k₀ Smash.base}
    {ε : PointedEquivariantMap G K (ZeroSphere.{u}) k₀ (Sum.inr PUnit.unit)}
    (h : ∀ k, k = k₀ ∨ θ.1 k = Smash.mk k k ∧ ε.1 k = Sum.inl PUnit.unit)
    (z : StableClassesOver 𝒜 (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G))) :
    (mapHom (.id G Smash.base) (repSmashMap hk₀ (ZeroSphere.fix.{u} G) B ε)
      (cap hk₀ θ z) :
        StableClassesOver 𝒜 (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G))) = z := by
  induction z using stableClassOver_induction with
  | h V hV c =>
    obtain ⟨f, rfl⟩ := Quotient.exists_rep c
    refine (congrArg _ (cap_stableClassOver hk₀ θ hV f)).trans
      ((mapHom_stableClassOver _ _ hV _).trans ?_)
    refine congrArg (fun k ↦ stableClassOver hV (.mk k)) ?_
    rw [repSmashMap_id]
    exact counit_comp_capMap h f

/-- **The class along the suspension of `θ`** corresponds to the suspension of the class along `θ`
under the exchange of the spheres. -/
theorem mapHom_twistMap_cap (θ : PointedEquivariantMap G Y (Smash hk₀ hy₀') y₀ Smash.base)
    (z : StableClassesOver 𝒜 (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G))) :
    (mapHom (.id G Smash.base) (twistMap hy₀' B D)
        (cap (suspBase D hy₀) (suspendSmash D hy₀ θ) z) :
      StableClassesOver 𝒜 (suspBase A (suspBase D hy₀)) (suspBase D (suspBase B hy₀'))) =
        mapHom (twistMap hy₀ A D) (.id G Smash.base) (suspendHom D (cap hy₀ θ z)) := by
  induction z using stableClassOver_induction with
  | h V hV c =>
    obtain ⟨f, rfl⟩ := Quotient.exists_rep c
    refine (congrArg _ (cap_stableClassOver (suspBase D hy₀) (suspendSmash D hy₀ θ) hV f)).trans
      ((mapHom_stableClassOver _ _ hV _).trans ?_)
    refine Eq.trans ?_ (congrArg (fun z ↦ mapHom _ _ (suspendHom D z))
      (cap_stableClassOver hy₀ θ hV f)).symm
    refine Eq.trans ?_ (congrArg _ (suspendHom_stableClassOver D hV _)).symm
    refine Eq.trans ?_ (mapHom_stableClassOver _ _ hV _).symm
    refine congrArg (fun k ↦ stableClassOver hV (.mk k)) (smashSpace_ext _ fun w a y ↦ ?_)
    rw [repSmashMap_id, repSmashMap_id]
    change (repSmashMap (suspBase B (suspBase D hy₀')) (suspBase D (suspBase B hy₀')) V
        (twistMap hy₀' B D)).1 ((capMap (hy₀ := suspBase D hy₀) f (suspendSmash D hy₀ θ)).1
          (Smash.mk w (Smash.mk a y))) =
      (suspendMap D (capMap (hy₀ := hy₀) f θ)).1
        (Smash.mk w ((twistMap hy₀ A D).1 (Smash.mk a y)))
    induction y using Smash.mk_induction with
    | h d x =>
      obtain ⟨k, y', h⟩ := exists_smash_eq (θ.1 x)
      rw [capMap_mk f (suspendSmash_mk hy₀ h d), twistMap_mk]
      cases d with
      | infty =>
        have h1 : ∀ z : SphereSpace.{u} G V B, (repSmashMap (suspBase B (suspBase D hy₀'))
            (suspBase D (suspBase B hy₀')) V (twistMap hy₀' B D)).1
              (fibreIncl (suspBase D hy₀') (Smash.mk ∞ y') z) = Smash.base := fun z ↦ by
          obtain ⟨w', b, rfl⟩ := exists_unitSmashPoint_eq z
          rw [fibreIncl_mk]
          refine (congrArg (Smash.mk w') (twistMap_mk hy₀' b ∞ y')).trans ?_
          exact (congrArg (Smash.mk w') (Smash.mk_left _)).trans (Smash.mk_right _)
        rw [h1]
        refine Eq.symm ?_
        refine Eq.trans (congrArg _ ?_) (suspendMap D (capMap (hy₀ := hy₀) f θ)).2
        exact (congrArg (Smash.mk w) (Smash.mk_left _)).trans (Smash.mk_right _)
      | coe d =>
        rw [← insertPoint_mk_onePoint, suspendMap_insertPoint, capMap_mk f h]
        generalize f.1 (Smash.mk w (Smash.mk a k)) = z
        obtain ⟨w', b, rfl⟩ := exists_unitSmashPoint_eq z
        rw [fibreIncl_mk, fibreIncl_mk, insertPoint_mk_onePoint]
        exact congrArg (Smash.mk w') (twistMap_mk hy₀' b _ y')

/-- **The class along `θ` of the class of a map** `g : S^A ∧ K → S^B ∧ S⁰` is the class of the map
`h : S^A ∧ Y → S^B ∧ Y'` with `h(a ∧ y) = b ∧ y'` for `θ(y) = k ∧ y'` and `g(a ∧ k) = b ∧ 1`. -/
theorem cap_ofMap {θ : PointedEquivariantMap G Y (Smash hk₀ hy₀') y₀ Smash.base}
    {g : PointedEquivariantMap G (RepSuspension G A hk₀)
      (RepSuspension G B (ZeroSphere.fix.{u} G)) Smash.base Smash.base}
    {h : PointedEquivariantMap G (RepSuspension G A hy₀) (RepSuspension G B hy₀') Smash.base
      Smash.base}
    (H : ∀ a y, ∃ k y' b, θ.1 y = Smash.mk k y' ∧
      g.1 (Smash.mk a k) = Smash.mk b (Sum.inl PUnit.unit) ∧
        h.1 (Smash.mk a y) = Smash.mk b y') :
    cap hy₀ θ (ofMap 𝒜 (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G)) g) =
      ofMap 𝒜 (suspBase A hy₀) (suspBase B hy₀') h := by
  refine (cap_stableClassOver hy₀ θ line_mem _).trans ?_
  refine congrArg (fun k ↦ stableClassOver line_mem (.mk k)) (smashSpace_ext _ fun w a y ↦ ?_)
  obtain ⟨k, y', b, h1, h2, h3⟩ := H a y
  refine (capMap_mk _ h1 w a).trans ?_
  refine (congrArg (fun z ↦ fibreIncl hy₀' y' (Smash.mk w z)) h2).trans ?_
  exact (fibreIncl_mk hy₀' y' w b).trans (congrArg (Smash.mk w) h3).symm

end StableClassesOver

end TopComb
