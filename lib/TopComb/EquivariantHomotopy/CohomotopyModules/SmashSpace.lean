module

public import TopComb.EquivariantHomotopy.StableTheories.ShiftMaps
public import TopComb.EquivariantHomotopy.StableSplitting.Sources
public import TopComb.EquivariantHomotopy.StableTheory.StableExact
public import TopComb.Mackey.StableOrbits.StableComposition

/-!
# The smash product of a stable map of spheres with a space

Let `A` and `B` be real representations of `G` and let `X` be a pointed `G`-space. A stable map
`S^A ∧ S⁰ → S^B ∧ S⁰` has a smash product with `X`, which is a stable map `S^A ∧ X → S^B ∧ X`.
On representatives, `f : S^W ∧ S^A ∧ S⁰ → S^W ∧ S^B ∧ S⁰` gives the map which sends `w ∧ a ∧ x` to
`w' ∧ b' ∧ x`, where `w' ∧ b' ∧ 1` is the image of `w ∧ a ∧ 1` under `f`. These maps define the
action of the stable homotopy groups of spheres on equivariant homology and cohomology theories
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3, p. 193–194).

* `smashSpace`: the map of representatives.
* `StableClasses.smashSpace`: the homomorphism `ω₀ᴳ(S^A; S^B) → ω₀ᴳ(S^A ∧ X; S^B ∧ X)`.
* `StableClasses.smashSpace_compose`, `StableClasses.smashSpace_shift`,
  `StableClasses.map_smashSpace`: compatibility with composition, with shift maps, and with maps
  of `X`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti

universe u

namespace TopComb

variable {G : Type*} [Group G]

section Rep

variable {W A B D : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction G W]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [DistribMulAction G B]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [DistribMulAction G D]
  {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)

variable (G W A) in
/-- The space `S^W ∧ S^A ∧ S⁰`. -/
abbrev SphereSpace : Type _ := RepSuspension G W (suspBase A (ZeroSphere.fix.{u} G))

/-- The point `w ∧ a ∧ 1` of `S^W ∧ S^A ∧ S⁰`. -/
abbrev unitSmashPoint (w : OnePoint W) (a : OnePoint A) : SphereSpace.{u} G W A :=
  Smash.mk w (Smash.mk a (Sum.inl PUnit.unit))

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
/-- The points of `S^W ∧ S^A ∧ S⁰` are the points `w ∧ a ∧ 1`. -/
theorem exists_unitSmashPoint_eq (z : SphereSpace.{u} G W A) :
    ∃ (w : OnePoint W) (a : OnePoint A), unitSmashPoint w a = z := by
  induction z using smash₂_induction with
  | h w a t =>
    rcases t with t | t
    · exact ⟨w, a, rfl⟩
    · refine ⟨w, ∞, ?_⟩
      exact (congrArg (Smash.mk w) (Smash.mk_left _)).trans
        (congrArg (Smash.mk w) (Smash.mk_right a)).symm

variable (G W A) in
/-- The homeomorphism `S^W ∧ S^A ∧ S⁰ ≅ S^{W ⊕ A}`. -/
def sphereSpaceHomeomorph : SphereSpace.{u} G W A ≃ₜ OnePoint (W × A) :=
  (sphereSumHomeomorph (ZeroSphere.fix.{u} G) (LinearEquiv.refl ℝ (W × A))).trans
    (smashZeroSphere.{u} G (W × A)).symm

theorem sphereSpaceHomeomorph_mk (w : OnePoint W) (a : OnePoint A) :
    sphereSpaceHomeomorph.{u} G W A (unitSmashPoint (G := G) w a) =
      sphereAdd (LinearEquiv.refl ℝ (W × A)) (w, a) :=
  (congrArg (smashZeroSphere.{u} G (W × A)).symm (sphereSumHomeomorph_mk _ _ w a _)).trans
    ((smashZeroSphere.{u} G (W × A)).symm_apply_apply _)

theorem sphereSpaceHomeomorph_symm_sphereAdd (w : OnePoint W) (a : OnePoint A) :
    (sphereSpaceHomeomorph.{u} G W A).symm (sphereAdd (LinearEquiv.refl ℝ (W × A)) (w, a)) =
      unitSmashPoint w a := by
  rw [← sphereSpaceHomeomorph_mk (G := G), Homeomorph.symm_apply_apply]

theorem sphereSpaceHomeomorph_smul (g : G) (z : SphereSpace.{u} G W A) :
    sphereSpaceHomeomorph.{u} G W A (g • z) = g • sphereSpaceHomeomorph.{u} G W A z := by
  obtain ⟨w, a, rfl⟩ := exists_unitSmashPoint_eq z
  have h : g • (unitSmashPoint w a : SphereSpace.{u} G W A) = unitSmashPoint (g • w) (g • a) := rfl
  rw [h, sphereSpaceHomeomorph_mk, sphereSpaceHomeomorph_mk]
  exact sphereAdd_smul _ (fun _ _ ↦ rfl) g (w, a)

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
theorem unitSmashPoint_infty (w : OnePoint W) :
    (unitSmashPoint w ∞ : SphereSpace.{u} G W A) = Smash.base :=
  (congrArg (Smash.mk w) (Smash.mk_left _)).trans (Smash.mk_right w)

theorem sphereSpaceHomeomorph_base : sphereSpaceHomeomorph.{u} G W A Smash.base = ∞ := by
  rw [← unitSmashPoint_infty (∞ : OnePoint W), sphereSpaceHomeomorph_mk]
  rfl

/-- The map `S^W ∧ S^A ∧ S⁰ → S^W ∧ S^A ∧ X`, `w ∧ a ∧ 1 ↦ w ∧ a ∧ x`, of a point `x ∈ X`. -/
def fibreIncl (x : X) (z : SphereSpace.{u} G W A) : RepSuspension G W (suspBase A hx₀) :=
  (sphereSumHomeomorph hx₀ (LinearEquiv.refl ℝ (W × A))).symm
    (Smash.mk (sphereSpaceHomeomorph.{u} G W A z) x)

theorem fibreIncl_mk (x : X) (w : OnePoint W) (a : OnePoint A) :
    fibreIncl.{u} hx₀ x (unitSmashPoint w a) = Smash.mk w (Smash.mk a x) := by
  rw [fibreIncl, sphereSpaceHomeomorph_mk, ← sphereSumHomeomorph_mk hx₀,
    Homeomorph.symm_apply_apply]

theorem fibreIncl_base (x : X) :
    fibreIncl.{u} hx₀ x (Smash.base : SphereSpace.{u} G W A) = Smash.base := by
  rw [← unitSmashPoint_infty (∞ : OnePoint W), fibreIncl_mk]
  exact Smash.mk_left _

/-! ### The smash product with a space on representatives -/

/-- A map `S^W ∧ S^A ∧ S⁰ → S^W ∧ S^B ∧ S⁰` as a map `S^{W ⊕ A} → S^{W ⊕ B}`. -/
def toSphereMap (f : PointedEquivariantMap G (SphereSpace.{u} G W A) (SphereSpace.{u} G W B)
    Smash.base Smash.base) :
    PointedEquivariantMap G (OnePoint (W × A)) (OnePoint (W × B)) ∞ ∞ :=
  ⟨⟨⟨fun z ↦ sphereSpaceHomeomorph.{u} G W B (f.1 ((sphereSpaceHomeomorph.{u} G W A).symm z)),
      (sphereSpaceHomeomorph.{u} G W B).continuous.comp (f.1.continuous.comp
        (sphereSpaceHomeomorph.{u} G W A).symm.continuous)⟩, fun g z ↦ by
      obtain ⟨z, rfl⟩ := (sphereSpaceHomeomorph.{u} G W A).surjective z
      rw [← sphereSpaceHomeomorph_smul]
      change sphereSpaceHomeomorph.{u} G W B (f.1 (Homeomorph.symm _ _)) =
        g • sphereSpaceHomeomorph.{u} G W B (f.1 (Homeomorph.symm _ _))
      rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, f.1.map_smul,
        sphereSpaceHomeomorph_smul]⟩, by
    change sphereSpaceHomeomorph.{u} G W B (f.1 ((sphereSpaceHomeomorph.{u} G W A).symm ∞)) = ∞
    rw [← sphereSpaceHomeomorph_base.{u} (G := G) (W := W) (A := A), Homeomorph.symm_apply_apply,
      f.2, sphereSpaceHomeomorph_base]⟩

/-- **The smash product** of a map `f : S^W ∧ S^A ∧ S⁰ → S^W ∧ S^B ∧ S⁰` with a pointed `G`-space
`X`. -/
def smashSpace (f : PointedEquivariantMap G (SphereSpace.{u} G W A) (SphereSpace.{u} G W B)
    Smash.base Smash.base) :
    PointedEquivariantMap G (RepSuspension G W (suspBase A hx₀))
      (RepSuspension G W (suspBase B hx₀)) Smash.base Smash.base :=
  (sphereSumInv hx₀ (LinearEquiv.refl ℝ (W × B)) fun _ _ ↦ rfl).comp
    ((smashLeft onePoint_smul_infty onePoint_smul_infty hx₀ (toSphereMap f)).comp
      (sphereSumMap hx₀ (LinearEquiv.refl ℝ (W × A)) fun _ _ ↦ rfl))

variable (f : PointedEquivariantMap G (SphereSpace.{u} G W A) (SphereSpace.{u} G W B)
    Smash.base Smash.base)

/-- The smash product on points: `w ∧ a ∧ x` goes to `w' ∧ b' ∧ x` for `f(w ∧ a ∧ 1) = w' ∧ b' ∧ 1`.
-/
theorem smashSpace_mk (w : OnePoint W) (a : OnePoint A) (x : X) :
    (smashSpace hx₀ f).1 (Smash.mk w (Smash.mk a x)) =
      fibreIncl hx₀ x (f.1 (unitSmashPoint w a)) := by
  refine (congrArg (fun z ↦ (sphereSumHomeomorph hx₀ (LinearEquiv.refl ℝ (W × B))).symm
    ((smashLeft onePoint_smul_infty onePoint_smul_infty hx₀ (toSphereMap f)).1 z))
      (sphereSumHomeomorph_mk hx₀ (LinearEquiv.refl ℝ (W × A)) w a x)).trans ?_
  refine congrArg (fun z ↦ (sphereSumHomeomorph hx₀ (LinearEquiv.refl ℝ (W × B))).symm
    (Smash.mk (sphereSpaceHomeomorph.{u} G W B (f.1 z)) x)) ?_
  exact sphereSpaceHomeomorph_symm_sphereAdd w a

theorem smashSpace_fibreIncl (x : X) (z : SphereSpace.{u} G W A) :
    (smashSpace hx₀ f).1 (fibreIncl hx₀ x z) = fibreIncl hx₀ x (f.1 z) := by
  obtain ⟨w, a, rfl⟩ := exists_unitSmashPoint_eq z
  rw [fibreIncl_mk, smashSpace_mk]

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem smashSpace_ext {Z : Type*} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
    {k k' : PointedEquivariantMap G (RepSuspension G W (suspBase A hx₀)) Z Smash.base z₀}
    (h : ∀ w a x, k.1 (Smash.mk w (Smash.mk a x)) = k'.1 (Smash.mk w (Smash.mk a x))) :
    k = k' := by
  refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
  induction z using smash₂_induction with
  | h w a x => exact h w a x

theorem smashSpace_homotopic {f f' : PointedEquivariantMap G (SphereSpace.{u} G W A)
    (SphereSpace.{u} G W B) Smash.base Smash.base} (h : PointedEquivariantHomotopic f f') :
    PointedEquivariantHomotopic (smashSpace hx₀ f) (smashSpace hx₀ f') := by
  let e : PointedEquivariantMap G (SphereSpace.{u} G W B) (OnePoint (W × B)) Smash.base ∞ :=
    ⟨⟨⟨_, (sphereSpaceHomeomorph.{u} G W B).continuous⟩, sphereSpaceHomeomorph_smul⟩,
      sphereSpaceHomeomorph_base⟩
  let e' : PointedEquivariantMap G (OnePoint (W × A)) (SphereSpace.{u} G W A) ∞ Smash.base :=
    ⟨⟨⟨_, (sphereSpaceHomeomorph.{u} G W A).symm.continuous⟩, fun g z ↦ by
      refine (Homeomorph.symm_apply_eq _).2 ?_
      exact ((sphereSpaceHomeomorph_smul g _).trans
        (congrArg (g • ·) (Homeomorph.apply_symm_apply _ z))).symm⟩,
      (Homeomorph.symm_apply_eq _).2 sphereSpaceHomeomorph_base.symm⟩
  have h1 : PointedEquivariantHomotopic (toSphereMap f) (toSphereMap f') :=
    (PointedEquivariantHomotopic.refl e).comp (h.comp (.refl e'))
  exact (PointedEquivariantHomotopic.refl _).comp
    ((smashLeft_homotopic _ _ _ h1).comp (.refl _))

theorem smashSpace_comp (f' : PointedEquivariantMap G (SphereSpace.{u} G W B)
    (SphereSpace.{u} G W D) Smash.base Smash.base) :
    smashSpace hx₀ (f'.comp f) = (smashSpace hx₀ f').comp (smashSpace hx₀ f) :=
  smashSpace_ext hx₀ fun w a x ↦ (smashSpace_mk hx₀ _ w a x).trans
    ((congrArg (smashSpace hx₀ f').1 (smashSpace_mk hx₀ f w a x)).trans
      (smashSpace_fibreIncl hx₀ f' x _)).symm

theorem smashSpace_id :
    smashSpace hx₀ (.id G Smash.base : PointedEquivariantMap G (SphereSpace.{u} G W A)
      (SphereSpace.{u} G W A) Smash.base Smash.base) = .id G Smash.base :=
  smashSpace_ext hx₀ fun w a x ↦ (smashSpace_mk hx₀ _ w a x).trans (fibreIncl_mk hx₀ x w a)

variable {hx₀ hy₀} in
theorem repSmashMap_fibreIncl (α : PointedEquivariantMap G X Y x₀ y₀) (x : X)
    (z : SphereSpace.{u} G W A) :
    (repSmashMap (suspBase A hx₀) (suspBase A hy₀) W (repSmashMap hx₀ hy₀ A α)).1
      (fibreIncl hx₀ x z) = fibreIncl hy₀ (α.1 x) z := by
  obtain ⟨w, a, rfl⟩ := exists_unitSmashPoint_eq z
  rw [fibreIncl_mk, fibreIncl_mk]
  rfl

theorem smashSpace_naturality (α : PointedEquivariantMap G X Y x₀ y₀) :
    (repSmashMap (suspBase B hx₀) (suspBase B hy₀) W (repSmashMap hx₀ hy₀ B α)).comp
        (smashSpace hx₀ f) =
      (smashSpace hy₀ f).comp
        (repSmashMap (suspBase A hx₀) (suspBase A hy₀) W (repSmashMap hx₀ hy₀ A α)) :=
  smashSpace_ext hx₀ fun w a x ↦ (congrArg _ (smashSpace_mk hx₀ f w a x)).trans
    ((repSmashMap_fibreIncl α x _).trans (smashSpace_mk hy₀ f w a (α.1 x)).symm)

theorem translate_fibreIncl {U W' : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [DistribMulAction G U] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [FiniteDimensional ℝ W'] [DistribMulAction G W'] (φ : (U × W) ≃ₗ[ℝ] W') (u : U) (x : X)
    (z : SphereSpace.{u} G W A) : translate (suspBase A hx₀) φ u (fibreIncl hx₀ x z) =
      fibreIncl hx₀ x (translate (suspBase A (ZeroSphere.fix.{u} G)) φ u z) := by
  obtain ⟨w, a, rfl⟩ := exists_unitSmashPoint_eq z
  rw [fibreIncl_mk, translate_mk_onePoint, translate_mk_onePoint, fibreIncl_mk]

/-- The smash product is compatible with suspensions. -/
theorem smashSpace_stabMap {U W' : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [DistribMulAction G U] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [FiniteDimensional ℝ W'] [DistribMulAction G W'] (φ : (U × W) ≃ₗ[ℝ] W')
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) :
    smashSpace hx₀ (stabMap φ hφ f) = stabMap φ hφ (smashSpace hx₀ f) := by
  refine eq_stabMap_of_translate _ _ φ hφ _ fun u z ↦ ?_
  induction z using smash₂_induction with
  | h w a x =>
    rw [← fibreIncl_mk.{u} hx₀, translate_fibreIncl, smashSpace_fibreIncl, stabMap_translate,
      ← translate_fibreIncl, smashSpace_fibreIncl]

theorem insShift_fibreIncl {E A' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DistribMulAction G E]
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A'] [DistribMulAction G A']
    (φ : (E × A) ≃ₗ[ℝ] A') (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (e : E) (x : X)
    (z : SphereSpace.{u} G W A) : insShift hx₀ φ hφ e (fibreIncl hx₀ x z) =
      fibreIncl hx₀ x (insShift (ZeroSphere.fix.{u} G) φ hφ e z) := by
  obtain ⟨w, a, rfl⟩ := exists_unitSmashPoint_eq z
  rw [fibreIncl_mk, insShift_mk, insShift_mk, fibreIncl_mk]

/-- The smash product is compatible with shift maps. -/
theorem smashSpace_repShiftMap {E A' B' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DistribMulAction G E]
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A'] [DistribMulAction G A']
    [NormedAddCommGroup B'] [NormedSpace ℝ B'] [FiniteDimensional ℝ B'] [DistribMulAction G B']
    (φ : (E × A) ≃ₗ[ℝ] A') (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (ψ : (E × B) ≃ₗ[ℝ] B') (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p) :
    smashSpace hx₀ (repShiftMap φ hφ ψ hψ f) = repShiftMap φ hφ ψ hψ (smashSpace hx₀ f) := by
  refine eq_repShiftMap _ fun e z ↦ ?_
  induction z using smash₂_induction with
  | h w a x =>
    rw [← fibreIncl_mk.{u} hx₀, insShift_fibreIncl, smashSpace_fibreIncl, repShiftMap_insShift,
      ← insShift_fibreIncl, smashSpace_fibreIncl]

theorem smashSpace_pinchAdd (P : Pinch G (∞ : OnePoint W))
    (f g : PointedEquivariantMap G (SphereSpace.{u} G W A) (SphereSpace.{u} G W B)
      Smash.base Smash.base) :
    smashSpace hx₀ (pinchAdd P OnePoint.isClosed_infty Smash.smul_base f g) =
      pinchAdd P OnePoint.isClosed_infty Smash.smul_base (smashSpace hx₀ f) (smashSpace hx₀ g) := by
  refine smashSpace_ext hx₀ fun w a x ↦ ?_
  rw [smashSpace_mk]
  rcases P.disj w with h | h
  · rw [pinchAdd_of_left P _ _ _ _ h, pinchAdd_of_left P _ _ _ _ h, smashSpace_mk]
  · rw [pinchAdd_of_right P _ _ _ _ h, pinchAdd_of_right P _ _ _ _ h, smashSpace_mk]

end Rep

/-! ### The smash product with a space on stable classes -/

namespace StableClasses

variable {A B D : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [DistribMulAction G B]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [DistribMulAction G D]
  {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)

/-- The smash product with `X` on homotopy classes. -/
def smashSpaceRep {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [DistribMulAction G W] :
    RepClasses (suspBase A (ZeroSphere.fix.{u} G)) (suspBase B (ZeroSphere.fix.{u} G)) W →
      RepClasses (suspBase A hx₀) (suspBase B hx₀) W :=
  Quotient.map (TopComb.smashSpace hx₀) fun _ _ h ↦ smashSpace_homotopic hx₀ h

/-- The smash product with `X` as a map of the sets of stable maps. -/
def smashSpaceFun (z : StableClasses (suspBase A (ZeroSphere.fix.{u} G))
    (suspBase B (ZeroSphere.fix.{u} G))) : StableClasses (suspBase A hx₀) (suspBase B hx₀) :=
  StableClasses.lift (fun _ c ↦ stableClass (smashSpaceRep hx₀ c)) (fun U M L φ hφ c ↦ by
    rw [← stableClass_stab hφ (smashSpaceRep hx₀ c)]
    refine congrArg stableClass ?_
    induction c using Quotient.inductionOn with
    | h f =>
      exact congrArg PointedEquivariantHomotopyClasses.mk
        (smashSpace_stabMap hx₀ f (φ.restrictScalars ℝ) hφ)) z

theorem smashSpaceFun_stableClass {M : ComplexModule G}
    (c : RepClasses (suspBase A (ZeroSphere.fix.{u} G)) (suspBase B (ZeroSphere.fix.{u} G))
      M.Space) : smashSpaceFun hx₀ (stableClass c) = stableClass (smashSpaceRep hx₀ c) :=
  StableClasses.lift_stableClass _ _ M c

/-- Two elements of `ω₀ᴳ(X; Y)` have representatives for the same representation `ℂ ⊕ M`. -/
theorem exists_common_line (z w : StableClasses hx₀ hy₀) :
    ∃ (M : ComplexModule G) (c d : RepClasses hx₀ hy₀ (TrivialLine G × M.Space)),
      stableClass c = z ∧ stableClass d = w := by
  obtain ⟨M, c, d, rfl, rfl⟩ := exists_common₂ z w
  exact ⟨M, _, _, stableClass_toLine c, stableClass_toLine d⟩

theorem smashSpaceFun_stableClass_of {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [DistribMulAction G W] [SMulCommClass G ℂ W]
    (c : RepClasses (suspBase A (ZeroSphere.fix.{u} G)) (suspBase B (ZeroSphere.fix.{u} G)) W) :
    smashSpaceFun hx₀ (stableClass c) = stableClass (smashSpaceRep hx₀ c) := by
  obtain ⟨M, e, he⟩ := exists_complexModule G W
  let φ : (PUnit.{1} × W) ≃ₗ[ℂ] M.Space := LinearEquiv.uniqueProd.trans e
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun g p ↦ he g p.2
  rw [← stableClass_stab hφ c, ← stableClass_stab hφ (smashSpaceRep hx₀ c),
    smashSpaceFun_stableClass]
  refine congrArg stableClass ?_
  induction c using Quotient.inductionOn with
  | h f =>
    exact congrArg PointedEquivariantHomotopyClasses.mk
      (smashSpace_stabMap hx₀ f (φ.restrictScalars ℝ) hφ)

/-- **The homomorphism** `ω₀ᴳ(S^A; S^B) → ω₀ᴳ(S^A ∧ X; S^B ∧ X)` given by the smash product with
`X`. -/
def smashSpace : StableClasses (suspBase A (ZeroSphere.fix.{u} G))
    (suspBase B (ZeroSphere.fix.{u} G)) →+ StableClasses (suspBase A hx₀) (suspBase B hx₀) :=
  AddMonoidHom.mk' (smashSpaceFun hx₀) fun z w ↦ by
    obtain ⟨M, c, d, rfl, rfl⟩ := exists_common_line _ _ z w
    rw [← stableClass_add, smashSpaceFun_stableClass_of, smashSpaceFun_stableClass_of,
      smashSpaceFun_stableClass_of, ← stableClass_add]
    refine congrArg stableClass ?_
    induction c using Quotient.inductionOn with
    | h f =>
      induction d using Quotient.inductionOn with
      | h g =>
        exact congrArg PointedEquivariantHomotopyClasses.mk
          (smashSpace_pinchAdd hx₀ (complexPinch G M.Space) f g)

/-- The smash product of the class of a map. -/
theorem smashSpace_stableClass {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [DistribMulAction G W] [SMulCommClass G ℂ W]
    (f : PointedEquivariantMap G (SphereSpace.{u} G W A) (SphereSpace.{u} G W B)
      Smash.base Smash.base) :
    smashSpace hx₀ (stableClass (.mk f)) = stableClass (.mk (TopComb.smashSpace hx₀ f)) :=
  smashSpaceFun_stableClass_of hx₀ (.mk f)

/-- The smash product with `X` is compatible with composition. -/
theorem smashSpace_compose
    (w : StableClasses (suspBase B (ZeroSphere.fix.{u} G)) (suspBase D (ZeroSphere.fix.{u} G)))
    (z : StableClasses (suspBase A (ZeroSphere.fix.{u} G)) (suspBase B (ZeroSphere.fix.{u} G))) :
    smashSpace hx₀ (compose w z) = compose (smashSpace hx₀ w) (smashSpace hx₀ z) := by
  obtain ⟨M, d, c, rfl, rfl⟩ := exists_common_pair w z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  obtain ⟨f', rfl⟩ := Quotient.exists_rep d
  refine (congrArg _ (compose_stableClass _ _)).trans ((smashSpace_stableClass hx₀ _).trans ?_)
  refine Eq.trans ?_ (congrArg₂ compose (smashSpace_stableClass hx₀ f')
    (smashSpace_stableClass hx₀ f)).symm
  refine Eq.trans ?_ (compose_stableClass _ _).symm
  exact congrArg (fun k ↦ stableClass (.mk k)) (smashSpace_comp hx₀ f f')

/-- The smash product with `X` is compatible with shift maps. -/
theorem smashSpace_shift {E A' B' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DistribMulAction G E]
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A'] [DistribMulAction G A']
    [NormedAddCommGroup B'] [NormedSpace ℝ B'] [FiniteDimensional ℝ B'] [DistribMulAction G B']
    (φ : (E × A) ≃ₗ[ℝ] A') (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (ψ : (E × B) ≃ₗ[ℝ] B') (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p)
    (z : StableClasses (suspBase A (ZeroSphere.fix.{u} G)) (suspBase B (ZeroSphere.fix.{u} G))) :
    smashSpace hx₀ (shift φ hφ ψ hψ z) = shift φ hφ ψ hψ (smashSpace hx₀ z) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  refine (congrArg _ (shift_stableClass f)).trans ((smashSpace_stableClass hx₀ _).trans ?_)
  refine Eq.trans ?_ (congrArg _ (smashSpace_stableClass hx₀ f)).symm
  refine Eq.trans ?_ (shift_stableClass _).symm
  exact congrArg (fun k ↦ stableClass (.mk k)) (smashSpace_repShiftMap hx₀ f φ hφ ψ hψ)

variable {hx₀ hy₀} in
/-- The smash product with `X` is natural in `X`. -/
theorem map_smashSpace (α : PointedEquivariantMap G X Y x₀ y₀)
    (z : StableClasses (suspBase A (ZeroSphere.fix.{u} G)) (suspBase B (ZeroSphere.fix.{u} G))) :
    (StableClasses.map (.id G Smash.base) (repSmashMap hx₀ hy₀ B α) (smashSpace hx₀ z) :
      StableClasses (suspBase A hx₀) (suspBase B hy₀)) =
        StableClasses.map (repSmashMap hx₀ hy₀ A α) (.id G Smash.base) (smashSpace hy₀ z) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  refine (congrArg _ (smashSpace_stableClass hx₀ f)).trans ((map_stableClass _ _ _).trans ?_)
  refine Eq.trans ?_ (congrArg _ (smashSpace_stableClass hy₀ f)).symm
  refine Eq.trans ?_ (map_stableClass _ _ _).symm
  refine congrArg (fun k ↦ stableClass (.mk k)) ?_
  rw [repSmashMap_id, repSmashMap_id]
  exact smashSpace_naturality hx₀ hy₀ f α

variable (D) in
/-- **The smash product with `S^D ∧ X`** is the suspension of the smash product with `X`, up to the
exchange of the spheres. -/
theorem map_twistMap_smashSpace
    (z : StableClasses (suspBase A (ZeroSphere.fix.{u} G)) (suspBase B (ZeroSphere.fix.{u} G))) :
    (StableClasses.map (.id G Smash.base) (twistMap hx₀ B D) (smashSpace (suspBase D hx₀) z) :
      StableClasses (suspBase A (suspBase D hx₀)) (suspBase D (suspBase B hx₀))) =
        StableClasses.map (twistMap hx₀ A D) (.id G Smash.base)
          (suspend D (smashSpace hx₀ z)) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  refine (congrArg _ (smashSpace_stableClass (suspBase D hx₀) f)).trans
    ((map_stableClass _ _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (fun z ↦ StableClasses.map _ _ (suspend D z))
    (smashSpace_stableClass hx₀ f)).symm
  refine Eq.trans ?_ (congrArg _ (suspend_stableClass D _)).symm
  refine Eq.trans ?_ (map_stableClass _ _ _).symm
  refine congrArg (fun k ↦ stableClass (.mk k)) (smashSpace_ext _ fun w a y ↦ ?_)
  rw [repSmashMap_id, repSmashMap_id]
  change (repSmashMap (suspBase B (suspBase D hx₀)) (suspBase D (suspBase B hx₀)) M.Space
      (twistMap hx₀ B D)).1 ((TopComb.smashSpace (suspBase D hx₀) f).1
        (Smash.mk w (Smash.mk a y))) =
    (suspendMap D (TopComb.smashSpace hx₀ f)).1 (Smash.mk w ((twistMap hx₀ A D).1 (Smash.mk a y)))
  induction y using Smash.mk_induction with
  | h d x =>
    rw [smashSpace_mk, twistMap_mk]
    cases d with
    | infty =>
      have h1 : ∀ z : SphereSpace.{u} G M.Space B, (repSmashMap (suspBase B (suspBase D hx₀))
          (suspBase D (suspBase B hx₀)) M.Space (twistMap hx₀ B D)).1
            (fibreIncl (suspBase D hx₀) (Smash.mk ∞ x) z) = Smash.base := fun z ↦ by
        obtain ⟨w', b, rfl⟩ := exists_unitSmashPoint_eq z
        rw [fibreIncl_mk]
        refine (congrArg (Smash.mk w') (twistMap_mk hx₀ b ∞ x)).trans ?_
        exact (congrArg (Smash.mk w') (Smash.mk_left _)).trans (Smash.mk_right _)
      rw [h1]
      refine Eq.symm ?_
      refine Eq.trans (congrArg _ ?_) (suspendMap D (TopComb.smashSpace hx₀ f)).2
      exact (congrArg (Smash.mk w) (Smash.mk_left _)).trans (Smash.mk_right _)
    | coe d =>
      rw [← insertPoint_mk_onePoint, suspendMap_insertPoint, smashSpace_mk]
      generalize f.1 (unitSmashPoint w a) = z
      obtain ⟨w', b, rfl⟩ := exists_unitSmashPoint_eq z
      rw [fibreIncl_mk, fibreIncl_mk, insertPoint_mk_onePoint]
      exact congrArg (Smash.mk w') (twistMap_mk hx₀ b _ x)

/-- The smash product of the class of a map `S^A ∧ S⁰ → S^B ∧ S⁰`, `a ∧ 1 ↦ h(a) ∧ 1`. -/
theorem smashSpace_classOfMap (h : PointedEquivariantMap G (OnePoint A) (OnePoint B) ∞ ∞) :
    smashSpace hx₀ (classOfMap (suspBase A (ZeroSphere.fix.{u} G))
      (suspBase B (ZeroSphere.fix.{u} G))
      (smashLeft onePoint_smul_infty onePoint_smul_infty (ZeroSphere.fix.{u} G) h)) =
      classOfMap (suspBase A hx₀) (suspBase B hx₀)
        (smashLeft onePoint_smul_infty onePoint_smul_infty hx₀ h) := by
  rw [← stableClass_mk_repSmashMap (V := TrivialLine G),
    ← stableClass_mk_repSmashMap (V := TrivialLine G), smashSpace_stableClass]
  refine congrArg (fun k ↦ stableClass (.mk k)) (smashSpace_ext hx₀ fun w a x ↦ ?_)
  exact (smashSpace_mk hx₀ _ w a x).trans (fibreIncl_mk hx₀ x w (h.1 a))

end StableClasses

end TopComb
