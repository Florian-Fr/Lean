module

public import TopComb.EquivariantHomotopy.CohomotopyModules.SmashSpace
public import TopComb.EquivariantHomotopy.StableTheory.SpherePinch

/-!
# Products of stable maps to spheres along a diagonal map

Let `K`, `Y` and `Y'` be pointed `G`-spaces and let `θ : Y → K ∧ Y'` be a pointed `G`-map, for
example the diagonal `X⁺ → X⁺ ∧ X⁺` of a `G`-space `X`. A stable map `S^A ∧ K → S^B ∧ S⁰` gives a
stable map `S^A ∧ Y → S^B ∧ Y'`, namely the composite
`S^A ∧ Y → S^A ∧ K ∧ Y' → S^B ∧ Y'`. On representatives, `f : S^W ∧ S^A ∧ K → S^W ∧ S^B ∧ S⁰` gives
the map which sends `w ∧ a ∧ y` to `w' ∧ b ∧ y'`, where `θ(y) = k ∧ y'` and
`f(w ∧ a ∧ k) = w' ∧ b ∧ 1`. These maps define the products of stable equivariant cohomotopy and its
action on other theories (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III §3,
p. 193–194).

* `capMap`: the map of representatives.
* `StableClasses.cap`: the homomorphism `ω₀ᴳ(S^A ∧ K; S^B) → ω₀ᴳ(S^A ∧ Y; S^B ∧ Y')`.
* `StableClasses.cap_compose`: the rule for composites, which gives the associativity of the
  products.
* `StableClasses.map_cap`: naturality.
* `StableClasses.cap_shift`: compatibility with the shift maps.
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
  {K Y Y' : Type*} [TopologicalSpace K] [MulAction G K] {k₀ : K} (hk₀ : ∀ g : G, g • k₀ = k₀)
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
  [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'} (hy₀' : ∀ g : G, g • y₀' = y₀')

/-! ### The space `S^W ∧ S^A ∧ (K ∧ Y)` as a quotient -/

/-- Two successive collapses, the first of them in the second factor of a product. -/
theorem IsCollapse.comp_prodMap {T P Z₁ Z : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace P] [TopologicalSpace Z₁] [TopologicalSpace Z] {q₁ : P → Z₁} {A₁ : Set P}
    {z₁ : Z₁} {q : T × Z₁ → Z} {B₁ : Set T} {z : Z} (h : IsCollapse q {p | p.1 ∈ B₁ ∨ p.2 = z₁} z)
    (h₁ : IsCollapse q₁ A₁ z₁) (hz : ∀ p, q₁ p = z₁ → p ∈ A₁) :
    IsCollapse (fun p : T × P ↦ q (p.1, q₁ p.2)) {p | p.1 ∈ B₁ ∨ p.2 ∈ A₁} z where
  isQuotientMap := by
    have h2 := h₁.isQuotientMap.prodMap_id_of_locallyCompact (C := T)
    exact (h.isQuotientMap.comp (Homeomorph.prodComm _ _).isQuotientMap).comp
      (h2.comp (Homeomorph.prodComm T P).isQuotientMap)
  map_eq p hp := h.map_eq _ (hp.imp id fun h2 ↦ h₁.map_eq _ h2)
  eq_of_map_eq p p' hp := by
    rcases h.eq_of_map_eq _ _ hp with h2 | ⟨h2, h3⟩
    · obtain ⟨h3, h4⟩ := Prod.mk.inj h2
      rcases h₁.eq_of_map_eq _ _ h4 with h5 | ⟨h5, h6⟩
      · exact .inl (Prod.ext h3 h5)
      · exact .inr ⟨.inr h5, .inr h6⟩
    · exact .inr ⟨h2.imp id (hz _), h3.imp id (hz _)⟩

omit [TopologicalSpace K] [TopologicalSpace Y] in
/-- The base point of `K ∧ Y` is fixed. -/
theorem smashBase (g : G) : g • (Smash.base : Smash hk₀ hy₀) = Smash.base := Smash.smul_base g

variable (W A) in
/-- The space `S^W ∧ S^A ∧ (K ∧ Y)` is the quotient of `S^W × S^A × K × Y` which collapses the
points with one coordinate equal to the base point. -/
theorem isCollapse_smash₃ :
    IsCollapse (fun p : (OnePoint W × OnePoint A) × (K × Y) ↦
        (Smash.mk p.1.1 (Smash.mk p.1.2 (Smash.mk p.2.1 p.2.2)) :
          RepSuspension G W (suspBase A (smashBase hk₀ hy₀))))
      {p | p.1 ∈ {p : OnePoint W × OnePoint A | p.1 = ∞ ∨ p.2 = ∞} ∨
        p.2 ∈ {p : K × Y | p.1 = k₀ ∨ p.2 = y₀}} Smash.base :=
  IsCollapse.comp_prodMap (q := fun p : (OnePoint W × OnePoint A) × Smash hk₀ hy₀ ↦
      (Smash.mk p.1.1 (Smash.mk p.1.2 p.2) : RepSuspension G W (suspBase A (smashBase hk₀ hy₀))))
    (isCollapse_smash₂ (smashBase hk₀ hy₀))
    (Smash.isCollapse_mk hk₀ hy₀) fun _ h ↦ Collapse.mk_eq_pt_iff.1 h

theorem Continuous.fibreIncl {T : Type*} [TopologicalSpace T] {α : T → Y}
    {β : T → SphereSpace.{u} G W A} (hα : Continuous α) (hβ : Continuous β) :
    Continuous fun t ↦ fibreIncl hy₀ (α t) (β t) := by
  have h : Continuous fun t ↦ (Smash.mk (sphereSpaceHomeomorph.{u} G W A (β t)) (α t) :
      RepSuspension G (W × A) hy₀) :=
    Collapse.continuous_mk.comp
      (((sphereSpaceHomeomorph.{u} G W A).continuous.comp hβ).prodMk hα)
  exact (sphereSumHomeomorph hy₀ (LinearEquiv.refl ℝ (W × A))).symm.continuous.comp h

theorem fibreIncl_smul (g : G) (y : Y) (z : SphereSpace.{u} G W A) :
    fibreIncl hy₀ (g • y) (g • z) = g • fibreIncl hy₀ y z := by
  obtain ⟨w, a, rfl⟩ := exists_unitSmashPoint_eq z
  have h : g • (unitSmashPoint w a : SphereSpace.{u} G W A) = unitSmashPoint (g • w) (g • a) := rfl
  rw [h, fibreIncl_mk, fibreIncl_mk]
  rfl

theorem fibreIncl_pt (z : SphereSpace.{u} G W A) : fibreIncl hy₀ y₀ z = Smash.base := by
  obtain ⟨w, a, rfl⟩ := exists_unitSmashPoint_eq z
  rw [fibreIncl_mk]
  exact (congrArg (Smash.mk w) (Smash.mk_right a)).trans (Smash.mk_right w)

/-! ### The product with a space on the right -/

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace K] in
theorem smash₃_base_eq {p : (OnePoint W × OnePoint A) × (K × Y)}
    (hp : p.1 ∈ {p : OnePoint W × OnePoint A | p.1 = ∞ ∨ p.2 = ∞} ∨
      p.2 ∈ {p : K × Y | p.1 = k₀ ∨ p.2 = y₀})
    {F : RepSuspension G W (suspBase A hk₀) → SphereSpace.{u} G W B}
    (hF : F Smash.base = Smash.base) :
    fibreIncl hy₀ p.2.2 (F (Smash.mk p.1.1 (Smash.mk p.1.2 p.2.1))) = Smash.base := by
  have h : ∀ z : RepSuspension G W (suspBase A hk₀), z = Smash.base →
      fibreIncl hy₀ p.2.2 (F z) = Smash.base := fun z hz ↦ by rw [hz, hF, fibreIncl_base]
  rcases hp with (hp | hp) | hp | hp
  · exact h _ ((congrArg (Smash.mk · _) hp).trans (Smash.mk_left _))
  · exact h _ ((congrArg (fun a ↦ Smash.mk p.1.1 (Smash.mk a p.2.1)) hp).trans
      ((congrArg (Smash.mk p.1.1) (Smash.mk_left _)).trans (Smash.mk_right _)))
  · exact h _ ((congrArg (fun k ↦ Smash.mk p.1.1 (Smash.mk p.1.2 k)) hp).trans
      ((congrArg (Smash.mk p.1.1) (Smash.mk_right _)).trans (Smash.mk_right _)))
  · rw [hp, fibreIncl_pt]

/-- The map `w ∧ a ∧ (k ∧ y) ↦ w' ∧ b ∧ y`, where `F(w ∧ a ∧ k) = w' ∧ b ∧ 1`. -/
@[irreducible]
def smashRightFun (F : RepSuspension G W (suspBase A hk₀) → SphereSpace.{u} G W B) :
    RepSuspension G W (suspBase A (smashBase hk₀ hy₀)) → RepSuspension G W (suspBase B hy₀) :=
  (isCollapse_smash₃ W A hk₀ hy₀).desc fun p ↦
    fibreIncl hy₀ p.2.2 (F (Smash.mk p.1.1 (Smash.mk p.1.2 p.2.1)))

theorem smashRightFun_mk {F : RepSuspension G W (suspBase A hk₀) → SphereSpace.{u} G W B}
    (hF : F Smash.base = Smash.base) (w : OnePoint W) (a : OnePoint A) (k : K) (y : Y) :
    smashRightFun hk₀ hy₀ F (Smash.mk w (Smash.mk a (Smash.mk k y))) =
      fibreIncl hy₀ y (F (Smash.mk w (Smash.mk a k))) := by
  unfold smashRightFun
  exact (isCollapse_smash₃ W A hk₀ hy₀).desc_apply
    (fun _ hp ↦ smash₃_base_eq hk₀ hy₀ hp hF) ((w, a), (k, y))

theorem smashRightFun_base {F : RepSuspension G W (suspBase A hk₀) → SphereSpace.{u} G W B}
    (hF : F Smash.base = Smash.base) : smashRightFun hk₀ hy₀ F Smash.base = Smash.base := by
  have h : (Smash.mk ∞ (Smash.mk ∞ (Smash.mk k₀ y₀)) :
      RepSuspension G W (suspBase A (smashBase hk₀ hy₀))) = Smash.base := Smash.mk_left _
  rw [← h, smashRightFun_mk hk₀ hy₀ hF, fibreIncl_pt]

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem continuous_smashRight_aux {T : Type*} [TopologicalSpace T]
    {F : T × RepSuspension G W (suspBase A hk₀) → SphereSpace.{u} G W B} (hc : Continuous F) :
    Continuous fun p : T × ((OnePoint W × OnePoint A) × (K × Y)) ↦
      fibreIncl hy₀ p.2.2.2 (F (p.1, Smash.mk p.2.1.1 (Smash.mk p.2.1.2 p.2.2.1))) := by
  have h1 : Continuous fun p : T × ((OnePoint W × OnePoint A) × (K × Y)) ↦
      (Smash.mk p.2.1.2 p.2.2.1 : RepSuspension G A hk₀) :=
    Collapse.continuous_mk.comp ((continuous_snd.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have h2 : Continuous fun p : T × ((OnePoint W × OnePoint A) × (K × Y)) ↦
      (Smash.mk p.2.1.1 (Smash.mk p.2.1.2 p.2.2.1) : RepSuspension G W (suspBase A hk₀)) :=
    Collapse.continuous_mk.comp ((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
      h1)
  have h3 : Continuous fun p : T × ((OnePoint W × OnePoint A) × (K × Y)) ↦
      F (p.1, Smash.mk p.2.1.1 (Smash.mk p.2.1.2 p.2.2.1)) := hc.comp (continuous_fst.prodMk h2)
  have h4 : Continuous fun p : T × ((OnePoint W × OnePoint A) × (K × Y)) ↦ p.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact Continuous.fibreIncl hy₀ h4 h3

theorem continuous_smashRightFun {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    {F : T × RepSuspension G W (suspBase A hk₀) → SphereSpace.{u} G W B}
    (hF : ∀ t, F (t, Smash.base) = Smash.base) (hc : Continuous F) :
    Continuous fun p : T × RepSuspension G W (suspBase A (smashBase hk₀ hy₀)) ↦
      smashRightFun hk₀ hy₀ (fun z ↦ F (p.1, z)) p.2 := by
  unfold smashRightFun
  exact (isCollapse_smash₃ W A hk₀ hy₀).continuous_desc (c₀ := fun _ ↦ Smash.base)
    (f := fun t p ↦ fibreIncl hy₀ p.2.2 (F (t, Smash.mk p.1.1 (Smash.mk p.1.2 p.2.1))))
    (fun t _ hp ↦ smash₃_base_eq hk₀ hy₀ (F := fun z ↦ F (t, z)) hp (hF t))
    (continuous_smashRight_aux hk₀ hy₀ hc)

theorem continuous_smashRightFun_of_continuous
    {F : RepSuspension G W (suspBase A hk₀) → SphereSpace.{u} G W B}
    (hF : F Smash.base = Smash.base) (hc : Continuous F) :
    Continuous (smashRightFun hk₀ hy₀ F) := by
  have h1 : Continuous fun p : Unit × RepSuspension G W (suspBase A hk₀) ↦ F p.2 :=
    hc.comp continuous_snd
  have h := continuous_smashRightFun (W := W) (A := A) (B := B) hk₀ hy₀ (T := Unit)
    (F := fun p ↦ F p.2) (fun _ ↦ hF) h1
  exact h.comp' (Continuous.prodMk_right ())

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
@[elab_as_elim]
theorem smash₃_induction {p : RepSuspension G W (suspBase A (smashBase hk₀ hy₀)) → Prop}
    (h : ∀ w a k y, p (Smash.mk w (Smash.mk a (Smash.mk k y)))) (z) : p z := by
  induction z using smash₂_induction with
  | h w a z =>
    induction z using Smash.mk_induction with
    | h k y => exact h w a k y

variable (f : PointedEquivariantMap G (RepSuspension G W (suspBase A hk₀)) (SphereSpace.{u} G W B)
    Smash.base Smash.base)

/-- The product of a map `f : S^W ∧ S^A ∧ K → S^W ∧ S^B ∧ S⁰` with a pointed `G`-space `Y`. -/
def smashRight : PointedEquivariantMap G (RepSuspension G W (suspBase A (smashBase hk₀ hy₀)))
    (RepSuspension G W (suspBase B hy₀)) Smash.base Smash.base :=
  ⟨⟨⟨smashRightFun hk₀ hy₀ f.1,
      continuous_smashRightFun_of_continuous hk₀ hy₀ f.2 f.1.continuous⟩, fun g z ↦ by
      induction z using smash₃_induction with
      | h w a k y =>
        refine (smashRightFun_mk hk₀ hy₀ f.2 (g • w) (g • a) (g • k) (g • y)).trans ?_
        refine Eq.trans ?_ (congrArg (g • ·) (smashRightFun_mk hk₀ hy₀ f.2 w a k y)).symm
        rw [← fibreIncl_smul]
        exact congrArg (fibreIncl hy₀ (g • y)) (f.1.map_smul g (Smash.mk w (Smash.mk a k)))⟩,
    smashRightFun_base hk₀ hy₀ f.2⟩

theorem smashRight_mk (w : OnePoint W) (a : OnePoint A) (k : K) (y : Y) :
    (smashRight hk₀ hy₀ f).1 (Smash.mk w (Smash.mk a (Smash.mk k y))) =
      fibreIncl hy₀ y (f.1 (Smash.mk w (Smash.mk a k))) :=
  smashRightFun_mk hk₀ hy₀ f.2 w a k y

variable {f} in
theorem smashRight_homotopic {f' : PointedEquivariantMap G (RepSuspension G W (suspBase A hk₀))
    (SphereSpace.{u} G W B) Smash.base Smash.base} (h : PointedEquivariantHomotopic f f') :
    PointedEquivariantHomotopic (smashRight hk₀ hy₀ f) (smashRight hk₀ hy₀ f') := by
  obtain ⟨H, hH⟩ := h
  have h2 := continuous_smashRightFun (W := W) (A := A) (B := B) hk₀ hy₀ (T := unitInterval)
    (F := fun p ↦ H p) hH H.continuous
  have h1 : ∀ t w a k y, smashRightFun hk₀ hy₀ (fun z ↦ H (t, z))
      (Smash.mk w (Smash.mk a (Smash.mk k y))) =
        fibreIncl hy₀ y (H (t, Smash.mk w (Smash.mk a k))) :=
    fun t w a k y ↦ smashRightFun_mk hk₀ hy₀ (hH t) w a k y
  refine ⟨{
    toFun := fun p ↦ smashRightFun hk₀ hy₀ (fun z ↦ H (p.1, z)) p.2
    continuous_toFun := h2
    map_zero_left := fun z ↦ congrArg (fun k ↦ smashRightFun (W := W) (A := A) (B := B)
      hk₀ hy₀ k z) (funext H.apply_zero)
    map_one_left := fun z ↦ congrArg (fun k ↦ smashRightFun (W := W) (A := A) (B := B)
      hk₀ hy₀ k z) (funext H.apply_one)
    prop' := fun t g z ↦ ?_ }, fun t ↦ ?_⟩
  · induction z using smash₃_induction with
    | h w a k y =>
      refine (h1 t (g • w) (g • a) (g • k) (g • y)).trans ?_
      refine Eq.trans ?_ (congrArg (g • ·) (h1 t w a k y)).symm
      rw [← fibreIncl_smul]
      exact congrArg (fibreIncl hy₀ (g • y)) (H.map_smul t g (Smash.mk w (Smash.mk a k)))
  · exact smashRightFun_base hk₀ hy₀ (hH t)

/-! ### The map along `θ : Y → K ∧ Y'` -/

variable {hk₀ hy₀ hy₀'}

/-- **The map** `S^W ∧ S^A ∧ Y → S^W ∧ S^B ∧ Y'` of a pointed `G`-map `θ : Y → K ∧ Y'` and a map
`f : S^W ∧ S^A ∧ K → S^W ∧ S^B ∧ S⁰`. -/
def capMap (θ : PointedEquivariantMap G Y (Smash hk₀ hy₀') y₀ Smash.base) :
    PointedEquivariantMap G (RepSuspension G W (suspBase A hy₀))
      (RepSuspension G W (suspBase B hy₀')) Smash.base Smash.base :=
  (smashRight hk₀ hy₀' f).comp (repSmashMap (suspBase A hy₀) (suspBase A (smashBase hk₀ hy₀')) W
    (repSmashMap hy₀ (smashBase hk₀ hy₀') A θ))

variable {θ : PointedEquivariantMap G Y (Smash hk₀ hy₀') y₀ Smash.base}

theorem capMap_mk {y : Y} {k : K} {y' : Y'} (h : θ.1 y = Smash.mk k y') (w : OnePoint W)
    (a : OnePoint A) : (capMap (hy₀ := hy₀) f θ).1 (Smash.mk w (Smash.mk a y)) =
      fibreIncl hy₀' y' (f.1 (Smash.mk w (Smash.mk a k))) :=
  (congrArg (fun z ↦ (smashRight hk₀ hy₀' f).1 (Smash.mk w (Smash.mk a z))) h).trans
    (smashRight_mk hk₀ hy₀' f w a k y')

/-- The map on points: for `θ(y) = k ∧ y'` it is given on `S^W ∧ S^A ∧ {y}` by `f` on
`S^W ∧ S^A ∧ {k}`. -/
theorem capMap_fibreIncl {y : Y} {k : K} {y' : Y'} (h : θ.1 y = Smash.mk k y')
    (z : SphereSpace.{u} G W A) : (capMap (hy₀ := hy₀) f θ).1 (fibreIncl hy₀ y z) =
      fibreIncl hy₀' y' (f.1 (fibreIncl hk₀ k z)) := by
  obtain ⟨w, a, rfl⟩ := exists_unitSmashPoint_eq z
  rw [fibreIncl_mk, fibreIncl_mk, capMap_mk f h]

theorem capMap_homotopic {f' : PointedEquivariantMap G (RepSuspension G W (suspBase A hk₀))
    (SphereSpace.{u} G W B) Smash.base Smash.base} (h : PointedEquivariantHomotopic f f') :
    PointedEquivariantHomotopic (capMap (hy₀ := hy₀) f θ) (capMap f' θ) :=
  (smashRight_homotopic hk₀ hy₀' h).comp (.refl _)

omit [TopologicalSpace K] [TopologicalSpace Y'] in
/-- Each value of `θ` is of the form `k ∧ y'`. -/
theorem exists_smash_eq (z : Smash hk₀ hy₀') : ∃ k y', z = Smash.mk k y' := by
  induction z using Smash.mk_induction with
  | h k y' => exact ⟨k, y', rfl⟩

variable (θ) in
/-- The map is compatible with suspensions. -/
theorem capMap_stabMap {U W' : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [DistribMulAction G U] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [FiniteDimensional ℝ W'] [DistribMulAction G W'] (φ : (U × W) ≃ₗ[ℝ] W')
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) :
    capMap (hy₀ := hy₀) (stabMap φ hφ f) θ = stabMap φ hφ (capMap f θ) := by
  refine eq_stabMap_of_translate _ _ φ hφ _ fun u z ↦ ?_
  induction z using smash₂_induction with
  | h w a y =>
    obtain ⟨k, y', h⟩ := exists_smash_eq (θ.1 y)
    rw [← fibreIncl_mk.{u} hy₀, translate_fibreIncl, capMap_fibreIncl _ h, capMap_fibreIncl _ h,
      ← translate_fibreIncl, stabMap_translate, translate_fibreIncl]

variable (θ) in
/-- The map is compatible with shift maps. -/
theorem capMap_repShiftMap {E A' B' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DistribMulAction G E]
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A'] [DistribMulAction G A']
    [NormedAddCommGroup B'] [NormedSpace ℝ B'] [FiniteDimensional ℝ B'] [DistribMulAction G B']
    (φ : (E × A) ≃ₗ[ℝ] A') (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (ψ : (E × B) ≃ₗ[ℝ] B') (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p) :
    capMap (hy₀ := hy₀) (repShiftMap φ hφ ψ hψ f) θ = repShiftMap φ hφ ψ hψ (capMap f θ) := by
  refine eq_repShiftMap _ fun e z ↦ ?_
  induction z using smash₂_induction with
  | h w a y =>
    obtain ⟨k, y', h⟩ := exists_smash_eq (θ.1 y)
    rw [← fibreIncl_mk.{u} hy₀, insShift_fibreIncl, capMap_fibreIncl _ h, capMap_fibreIncl _ h,
      ← insShift_fibreIncl, repShiftMap_insShift, insShift_fibreIncl]

variable (θ) in
theorem capMap_pinchAdd (P : Pinch G (∞ : OnePoint W))
    (f g : PointedEquivariantMap G (RepSuspension G W (suspBase A hk₀)) (SphereSpace.{u} G W B)
      Smash.base Smash.base) :
    capMap (hy₀ := hy₀) (pinchAdd P OnePoint.isClosed_infty Smash.smul_base f g) θ =
      pinchAdd P OnePoint.isClosed_infty Smash.smul_base (capMap f θ) (capMap g θ) := by
  refine smashSpace_ext hy₀ fun w a y ↦ ?_
  obtain ⟨k, y', h'⟩ := exists_smash_eq (θ.1 y)
  rw [capMap_mk _ h']
  rcases P.disj w with h | h
  · rw [pinchAdd_of_left P _ _ _ _ h, pinchAdd_of_left P _ _ _ _ h, capMap_mk _ h']
  · rw [pinchAdd_of_right P _ _ _ _ h, pinchAdd_of_right P _ _ _ _ h, capMap_mk _ h']

variable {K₁ K₂ Y₁ : Type*} [TopologicalSpace K₁] [MulAction G K₁] {k₁ : K₁}
  {hk₁ : ∀ g : G, g • k₁ = k₁} [TopologicalSpace K₂] [MulAction G K₂] {k₂ : K₂}
  {hk₂ : ∀ g : G, g • k₂ = k₂} [TopologicalSpace Y₁] [MulAction G Y₁] {y₁ : Y₁}
  {hy₁ : ∀ g : G, g • y₁ = y₁}

/-- **The rule for composites**: the map of `f' ∘ (map of f along δ)` along `θ` is the composite of
the map of `f` along `θ₁` and the map of `f'` along `θ₂`, if
`(δ ∧ 1) ∘ θ = (1 ∧ θ₂) ∘ θ₁` on points. -/
theorem capMap_comp {δ : PointedEquivariantMap G K (Smash hk₁ hk₂) k₀ Smash.base}
    {θ₁ : PointedEquivariantMap G Y (Smash hk₁ hy₁) y₀ Smash.base}
    {θ₂ : PointedEquivariantMap G Y₁ (Smash hk₂ hy₀') y₁ Smash.base}
    (h : ∀ y, ∃ k l l' z y', θ.1 y = Smash.mk k y' ∧ δ.1 k = Smash.mk l l' ∧
      θ₁.1 y = Smash.mk l z ∧ θ₂.1 z = Smash.mk l' y')
    (f : PointedEquivariantMap G (RepSuspension G W (suspBase A hk₁)) (SphereSpace.{u} G W B)
      Smash.base Smash.base)
    (f' : PointedEquivariantMap G (RepSuspension G W (suspBase B hk₂)) (SphereSpace.{u} G W D)
      Smash.base Smash.base) :
    capMap (hy₀ := hy₀) (f'.comp (capMap (hy₀ := hk₀) f δ)) θ =
      (capMap (hy₀ := hy₁) f' θ₂).comp (capMap f θ₁) :=
  smashSpace_ext hy₀ fun w a y ↦ by
    obtain ⟨k, l, l', z, y', h1, h2, h3, h4⟩ := h y
    rw [capMap_mk _ h1, PointedEquivariantMap.comp_apply, PointedEquivariantMap.comp_apply,
      capMap_mk _ h2, capMap_mk _ h3, capMap_fibreIncl _ h4]

/-- **Naturality**: for maps `β : Y → Y₁`, `β' : Y' → Y₁'` and `α : K → K₁` with
`θ₁ ∘ β = (α ∧ β') ∘ θ` on points. -/
theorem capMap_naturality {Y₁' : Type*} [TopologicalSpace Y₁'] [MulAction G Y₁'] {y₁' : Y₁'}
    {hy₁' : ∀ g : G, g • y₁' = y₁'}
    {θ₁ : PointedEquivariantMap G Y₁ (Smash hk₁ hy₁') y₁ Smash.base}
    {β : PointedEquivariantMap G Y Y₁ y₀ y₁} {β' : PointedEquivariantMap G Y' Y₁' y₀' y₁'}
    {α : PointedEquivariantMap G K K₁ k₀ k₁}
    (h : ∀ y, ∃ k y', θ.1 y = Smash.mk k y' ∧ θ₁.1 (β.1 y) = Smash.mk (α.1 k) (β'.1 y'))
    (f : PointedEquivariantMap G (RepSuspension G W (suspBase A hk₁)) (SphereSpace.{u} G W B)
      Smash.base Smash.base) :
    (capMap (hy₀ := hy₁) f θ₁).comp
        (repSmashMap (suspBase A hy₀) (suspBase A hy₁) W (repSmashMap hy₀ hy₁ A β)) =
      (repSmashMap (suspBase B hy₀') (suspBase B hy₁') W (repSmashMap hy₀' hy₁' B β')).comp
        (capMap (f.comp (repSmashMap (suspBase A hk₀) (suspBase A hk₁) W
          (repSmashMap hk₀ hk₁ A α))) θ) :=
  smashSpace_ext hy₀ fun w a y ↦ by
    obtain ⟨k, y', h1, h2⟩ := h y
    rw [PointedEquivariantMap.comp_apply, PointedEquivariantMap.comp_apply, capMap_mk _ h1,
      repSmashMap_fibreIncl]
    exact capMap_mk _ h2 w a

/-- The map of a composite `K → S⁰`, `S^W ∧ S^A ∧ S⁰ → S^W ∧ S^B ∧ S⁰` along a diagonal map
`θ : Y → K ∧ Y` is the smash product with `Y`. -/
theorem capMap_counit {θ : PointedEquivariantMap G Y (Smash hk₀ hy₀) y₀ Smash.base}
    {ε : PointedEquivariantMap G K (ZeroSphere.{u}) k₀ (Sum.inr PUnit.unit)}
    (h : ∀ y, y = y₀ ∨ ∃ k, θ.1 y = Smash.mk k y ∧ ε.1 k = Sum.inl PUnit.unit)
    (f : PointedEquivariantMap G (SphereSpace.{u} G W A) (SphereSpace.{u} G W B)
      Smash.base Smash.base) :
    capMap (hy₀ := hy₀) (f.comp (repSmashMap (suspBase A hk₀) (suspBase A (ZeroSphere.fix.{u} G)) W
      (repSmashMap hk₀ (ZeroSphere.fix.{u} G) A ε))) θ = smashSpace hy₀ f :=
  smashSpace_ext hy₀ fun w a y ↦ by
    rcases h y with rfl | ⟨k, h1, h2⟩
    · have h3 : (Smash.mk w (Smash.mk a y) : RepSuspension G W (suspBase A hy₀)) = Smash.base :=
        (congrArg (Smash.mk w) (Smash.mk_right a)).trans (Smash.mk_right w)
      rw [h3]
      exact (capMap _ θ).2.trans (smashSpace hy₀ f).2.symm
    · rw [capMap_mk _ h1, smashSpace_mk]
      exact congrArg (fun t ↦ fibreIncl hy₀ y (f.1 (Smash.mk w (Smash.mk a t)))) h2

/-- The composite of the map along the diagonal of `K` with the map `K → S⁰`. -/
theorem counit_comp_capMap {θ : PointedEquivariantMap G K (Smash hk₀ hk₀) k₀ Smash.base}
    {ε : PointedEquivariantMap G K (ZeroSphere.{u}) k₀ (Sum.inr PUnit.unit)}
    (h : ∀ k, k = k₀ ∨ θ.1 k = Smash.mk k k ∧ ε.1 k = Sum.inl PUnit.unit)
    (f : PointedEquivariantMap G (RepSuspension G W (suspBase A hk₀)) (SphereSpace.{u} G W B)
      Smash.base Smash.base) :
    (repSmashMap (suspBase B hk₀) (suspBase B (ZeroSphere.fix.{u} G)) W
      (repSmashMap hk₀ (ZeroSphere.fix.{u} G) B ε)).comp (capMap (hy₀ := hk₀) f θ) = f :=
  smashSpace_ext hk₀ fun w a k ↦ by
    rcases h k with rfl | ⟨h1, h2⟩
    · have h3 : (Smash.mk w (Smash.mk a k) : RepSuspension G W (suspBase A hk₀)) = Smash.base :=
        (congrArg (Smash.mk w) (Smash.mk_right a)).trans (Smash.mk_right w)
      rw [h3]
      exact (PointedEquivariantMap.comp _ _).2.trans f.2.symm
    · rw [PointedEquivariantMap.comp_apply, capMap_mk _ h1, repSmashMap_fibreIncl, h2]
      obtain ⟨w', b, h3⟩ := exists_unitSmashPoint_eq (f.1 (Smash.mk w (Smash.mk a k)))
      rw [← h3, fibreIncl_mk]

end Rep

/-! ### The products on stable classes -/

namespace StableClasses

variable {A B D : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [DistribMulAction G B]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [DistribMulAction G D]
  {K Y Y' : Type*} [TopologicalSpace K] [MulAction G K] {k₀ : K} {hk₀ : ∀ g : G, g • k₀ = k₀}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀)
  [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'} {hy₀' : ∀ g : G, g • y₀' = y₀'}
  (θ : PointedEquivariantMap G Y (Smash hk₀ hy₀') y₀ Smash.base)

/-- The map along `θ` on homotopy classes. -/
def capRep {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [DistribMulAction G W] :
    RepClasses (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G)) W →
      RepClasses (suspBase A hy₀) (suspBase B hy₀') W :=
  Quotient.map (capMap · θ) fun _ _ h ↦ capMap_homotopic _ h

/-- The map along `θ` as a map of the sets of stable maps. -/
def capFun (z : StableClasses (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G))) :
    StableClasses (suspBase A hy₀) (suspBase B hy₀') :=
  StableClasses.lift (fun _ c ↦ stableClass (capRep hy₀ θ c)) (fun U M L φ hφ c ↦ by
    rw [← stableClass_stab hφ (capRep hy₀ θ c)]
    refine congrArg stableClass ?_
    induction c using Quotient.inductionOn with
    | h f =>
      exact congrArg PointedEquivariantHomotopyClasses.mk
        (capMap_stabMap f θ (φ.restrictScalars ℝ) hφ)) z

theorem capFun_stableClass {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [DistribMulAction G W] [SMulCommClass G ℂ W]
    (c : RepClasses (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G)) W) :
    capFun hy₀ θ (stableClass c) = stableClass (capRep hy₀ θ c) := by
  obtain ⟨M, e, he⟩ := exists_complexModule G W
  let φ : (PUnit.{1} × W) ≃ₗ[ℂ] M.Space := LinearEquiv.uniqueProd.trans e
  have hφ : ∀ (g : G) p, φ (g • p) = g • φ p := fun g p ↦ he g p.2
  have h1 : ∀ c : RepClasses (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G)) M.Space,
      capFun hy₀ θ (stableClass c) = stableClass (capRep hy₀ θ c) :=
    fun c ↦ StableClasses.lift_stableClass _ _ M c
  rw [← stableClass_stab hφ c, ← stableClass_stab hφ (capRep hy₀ θ c), h1]
  refine congrArg stableClass ?_
  induction c using Quotient.inductionOn with
  | h f =>
    exact congrArg PointedEquivariantHomotopyClasses.mk
      (capMap_stabMap f θ (φ.restrictScalars ℝ) hφ)

/-- **The homomorphism** `ω₀ᴳ(S^A ∧ K; S^B) → ω₀ᴳ(S^A ∧ Y; S^B ∧ Y')` of a pointed `G`-map
`θ : Y → K ∧ Y'`. -/
def cap : StableClasses (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G)) →+
    StableClasses (suspBase A hy₀) (suspBase B hy₀') :=
  AddMonoidHom.mk' (capFun hy₀ θ) fun z w ↦ by
    obtain ⟨M, c, d, rfl, rfl⟩ := exists_common_line _ _ z w
    rw [← stableClass_add, capFun_stableClass, capFun_stableClass, capFun_stableClass,
      ← stableClass_add]
    refine congrArg stableClass ?_
    induction c using Quotient.inductionOn with
    | h f =>
      induction d using Quotient.inductionOn with
      | h g =>
        exact congrArg PointedEquivariantHomotopyClasses.mk
          (capMap_pinchAdd θ (complexPinch G M.Space) f g)

/-- The value on the class of a map. -/
theorem cap_stableClass {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [DistribMulAction G W] [SMulCommClass G ℂ W]
    (f : PointedEquivariantMap G (RepSuspension G W (suspBase A hk₀)) (SphereSpace.{u} G W B)
      Smash.base Smash.base) :
    cap hy₀ θ (stableClass (.mk f)) = stableClass (.mk (capMap f θ)) :=
  capFun_stableClass hy₀ θ (.mk f)

/-- The homomorphism is compatible with shift maps. -/
theorem cap_shift {E A' B' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DistribMulAction G E]
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A'] [DistribMulAction G A']
    [NormedAddCommGroup B'] [NormedSpace ℝ B'] [FiniteDimensional ℝ B'] [DistribMulAction G B']
    (φ : (E × A) ≃ₗ[ℝ] A') (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (ψ : (E × B) ≃ₗ[ℝ] B') (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p)
    (z : StableClasses (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G))) :
    cap hy₀ θ (shift φ hφ ψ hψ z) = shift φ hφ ψ hψ (cap hy₀ θ z) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  refine (congrArg _ (shift_stableClass f)).trans ((cap_stableClass hy₀ θ _).trans ?_)
  refine Eq.trans ?_ (congrArg _ (cap_stableClass hy₀ θ f)).symm
  refine Eq.trans ?_ (shift_stableClass _).symm
  exact congrArg (fun k ↦ stableClass (.mk k)) (capMap_repShiftMap f θ φ hφ ψ hψ)

variable {K₁ K₂ Y₁ : Type*} [TopologicalSpace K₁] [MulAction G K₁] {k₁ : K₁}
  {hk₁ : ∀ g : G, g • k₁ = k₁} [TopologicalSpace K₂] [MulAction G K₂] {k₂ : K₂}
  {hk₂ : ∀ g : G, g • k₂ = k₂} [TopologicalSpace Y₁] [MulAction G Y₁] {y₁ : Y₁}
  (hy₁ : ∀ g : G, g • y₁ = y₁)

variable {θ} in
/-- **The rule for composites**, which contains the associativity of the products: if
`(δ ∧ 1) ∘ θ = (1 ∧ θ₂) ∘ θ₁` on points, then the class along `θ` of `w ∘ (class of z along δ)` is
the composite of the classes of `z` along `θ₁` and of `w` along `θ₂`. -/
theorem cap_compose {δ : PointedEquivariantMap G K (Smash hk₁ hk₂) k₀ Smash.base}
    {θ₁ : PointedEquivariantMap G Y (Smash hk₁ hy₁) y₀ Smash.base}
    {θ₂ : PointedEquivariantMap G Y₁ (Smash hk₂ hy₀') y₁ Smash.base}
    (h : ∀ y, ∃ k l l' z y', θ.1 y = Smash.mk k y' ∧ δ.1 k = Smash.mk l l' ∧
      θ₁.1 y = Smash.mk l z ∧ θ₂.1 z = Smash.mk l' y')
    (w : StableClasses (suspBase B hk₂) (suspBase D (ZeroSphere.fix.{u} G)))
    (z : StableClasses (suspBase A hk₁) (suspBase B (ZeroSphere.fix.{u} G))) :
    cap hy₀ θ (compose w (cap hk₀ δ z)) = compose (cap hy₁ θ₂ w) (cap hy₀ θ₁ z) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨M', d, rfl⟩ := exists_stableClass_eq w
  obtain ⟨N, φ, φ', hφ, hφ'⟩ := exists_common_complexModule M M'
  rw [← stableClass_stab hφ c, ← stableClass_stab hφ' d]
  generalize stab _ hφ c = c
  generalize stab _ hφ' d = d
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  obtain ⟨f', rfl⟩ := Quotient.exists_rep d
  refine (congrArg (fun y ↦ cap hy₀ θ (compose _ y)) (cap_stableClass hk₀ δ f)).trans ?_
  refine (congrArg _ (compose_stableClass _ _)).trans ((cap_stableClass hy₀ θ _).trans ?_)
  refine Eq.trans ?_ (congrArg₂ compose (cap_stableClass hy₁ θ₂ f')
    (cap_stableClass hy₀ θ₁ f)).symm
  refine Eq.trans ?_ (compose_stableClass _ _).symm
  exact congrArg (fun k ↦ stableClass (.mk k)) (capMap_comp h f f')

variable {θ hy₀ hy₁} in
/-- **Naturality** of the classes along `θ`. -/
theorem map_cap {Y₁' : Type*} [TopologicalSpace Y₁'] [MulAction G Y₁'] {y₁' : Y₁'}
    {hy₁' : ∀ g : G, g • y₁' = y₁'}
    {θ₁ : PointedEquivariantMap G Y₁ (Smash hk₁ hy₁') y₁ Smash.base}
    {β : PointedEquivariantMap G Y Y₁ y₀ y₁} {β' : PointedEquivariantMap G Y' Y₁' y₀' y₁'}
    {α : PointedEquivariantMap G K K₁ k₀ k₁}
    (h : ∀ y, ∃ k y', θ.1 y = Smash.mk k y' ∧ θ₁.1 (β.1 y) = Smash.mk (α.1 k) (β'.1 y'))
    (z : StableClasses (suspBase A hk₁) (suspBase B (ZeroSphere.fix.{u} G))) :
    (StableClasses.map (repSmashMap hy₀ hy₁ A β) (.id G Smash.base) (cap hy₁ θ₁ z) :
      StableClasses (suspBase A hy₀) (suspBase B hy₁')) =
        StableClasses.map (.id G Smash.base) (repSmashMap hy₀' hy₁' B β')
        (cap hy₀ θ (StableClasses.map (repSmashMap hk₀ hk₁ A α) (.id G Smash.base) z :
          StableClasses (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G)))) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  refine (congrArg _ (cap_stableClass hy₁ θ₁ f)).trans ((map_stableClass _ _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (fun z ↦ StableClasses.map _ _ (cap hy₀ θ z))
    (map_stableClass _ _ _)).symm
  refine Eq.trans ?_ (congrArg _ (cap_stableClass hy₀ θ _)).symm
  refine Eq.trans ?_ (map_stableClass _ _ _).symm
  refine congrArg (fun k ↦ stableClass (.mk k)) ?_
  rw [repSmashMap_id, repSmashMap_id, repSmashMap_id]
  exact capMap_naturality h f

/-- The class along a diagonal map `θ : Y → K ∧ Y` of a composite `S^A ∧ K → S^A ∧ S⁰ → S^B ∧ S⁰` is
the smash product with `Y`. -/
theorem cap_counit {θ : PointedEquivariantMap G Y (Smash hk₀ hy₀) y₀ Smash.base}
    {ε : PointedEquivariantMap G K (ZeroSphere.{u}) k₀ (Sum.inr PUnit.unit)}
    (h : ∀ y, y = y₀ ∨ ∃ k, θ.1 y = Smash.mk k y ∧ ε.1 k = Sum.inl PUnit.unit)
    (z : StableClasses (suspBase A (ZeroSphere.fix.{u} G)) (suspBase B (ZeroSphere.fix.{u} G))) :
    cap hy₀ θ (StableClasses.map (repSmashMap hk₀ (ZeroSphere.fix.{u} G) A ε)
      (.id G Smash.base) z : StableClasses (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G))) =
        smashSpace hy₀ z := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  refine (congrArg _ (map_stableClass _ _ _)).trans ((cap_stableClass hy₀ θ _).trans ?_)
  refine Eq.trans ?_ (smashSpace_stableClass hy₀ f).symm
  refine congrArg (fun k ↦ stableClass (.mk k)) ?_
  rw [repSmashMap_id]
  exact capMap_counit h f

/-- The composite of the class along the diagonal of `K` with the map `K → S⁰`. -/
theorem map_counit_cap {θ : PointedEquivariantMap G K (Smash hk₀ hk₀) k₀ Smash.base}
    {ε : PointedEquivariantMap G K (ZeroSphere.{u}) k₀ (Sum.inr PUnit.unit)}
    (h : ∀ k, k = k₀ ∨ θ.1 k = Smash.mk k k ∧ ε.1 k = Sum.inl PUnit.unit)
    (z : StableClasses (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G))) :
    (StableClasses.map (.id G Smash.base) (repSmashMap hk₀ (ZeroSphere.fix.{u} G) B ε)
      (cap hk₀ θ z) : StableClasses (suspBase A hk₀) (suspBase B (ZeroSphere.fix.{u} G))) = z := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  refine (congrArg _ (cap_stableClass hk₀ θ f)).trans ((map_stableClass _ _ _).trans ?_)
  refine congrArg (fun k ↦ stableClass (.mk k)) ?_
  rw [repSmashMap_id]
  exact counit_comp_capMap h f

end StableClasses

end TopComb
