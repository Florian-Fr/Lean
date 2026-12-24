module

public import TopComb.EquivariantHomotopy.StableTheory.StableGroup

/-!
# Stable self-maps of the sphere `S⁰` and self-maps of representation spheres

Let `G` be a group. The set `ω₀ᴳ = ω₀ᴳ(S⁰; S⁰)` of T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, p. 155, is the direct limit of the sets `[S^V, S^V]⁰_G` over the complex
representations `V` of `G`. The general definition of `ω₀ᴳ(X; Y)` uses the pointed `G`-spaces
`S^V ∧ X`; for `X = S⁰` this file replaces `S^V ∧ S⁰` by `S^V`.

* `TopComb.SphereSelfMap G V`: the pointed `G`-maps `S^V → S^V`.
* `TopComb.sphereSmash`: the smash product `f ∧ g : S^W → S^W` of `f : S^U → S^U` and
  `g : S^V → S^V`, for an isomorphism `U ⊕ V ≅ W`. It is compatible with composition and with
  homotopies.
* `TopComb.StableStem G`: the set `ω₀ᴳ`, and `TopComb.stemClass f`, the element represented by `f`.
* `TopComb.stemClass_smash_id`, `TopComb.stemClass_eq_iff`: a map represents the same element as its
  suspensions, and two maps represent the same element if and only if they have homotopic
  suspensions.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval TauCeti

namespace TopComb

variable {G : Type*} [Group G]

variable (G) in
/-- The pointed `G`-maps `S^V → S^V` of the one-point compactification of a representation `V`. -/
abbrev SphereSelfMap (V : Type*) [NormedAddCommGroup V] [DistribMulAction G V] : Type _ :=
  PointedEquivariantMap G (OnePoint V) (OnePoint V) ∞ ∞

/-! ### The smash product of two self-maps -/

section Smash

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [DistribMulAction G U] [DistribMulAction G V] [DistribMulAction G W]
  (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [DistribMulAction G W] in
theorem sphereSmash_wedge (f : SphereSelfMap G U) (g : SphereSelfMap G V) :
    ∀ p ∈ {p : OnePoint U × OnePoint V | p.1 = ∞ ∨ p.2 = ∞},
      sphereAdd φ (f.1 p.1, g.1 p.2) = ∞ := fun _ hp ↦
  (sphereAdd_eq_infty_iff φ _).2 (hp.imp (fun h ↦ (congrArg f.1 h).trans f.2)
    fun h ↦ (congrArg g.1 h).trans g.2)

/-- **The smash product** `f ∧ g : S^W → S^W`, `φ(u, v) ↦ φ(f(u), g(v))`, of two self-maps
`f : S^U → S^U` and `g : S^V → S^V`, for an isomorphism `φ : U ⊕ V ≅ W` of representations. -/
def sphereSmash (f : SphereSelfMap G U) (g : SphereSelfMap G V) : SphereSelfMap G W :=
  ⟨⟨⟨(isCollapse_sphereAdd φ).desc fun p ↦ sphereAdd φ (f.1 p.1, g.1 p.2),
      ((isCollapse_sphereAdd φ).continuous_desc (T := Unit)
        (f := fun _ p ↦ sphereAdd φ (f.1 p.1, g.1 p.2)) (fun _ ↦ sphereSmash_wedge φ f g)
        ((continuous_sphereAdd φ).comp (((f.1.continuous.comp continuous_fst).prodMk
          (g.1.continuous.comp continuous_snd)).comp continuous_snd))).comp
        (continuous_const.prodMk continuous_id : Continuous fun z ↦ ((), z))⟩,
      fun k w ↦ by
        obtain ⟨p, rfl⟩ := (isCollapse_sphereAdd φ).isQuotientMap.surjective w
        change (isCollapse_sphereAdd φ).desc (fun p ↦ sphereAdd φ (f.1 p.1, g.1 p.2))
          (k • sphereAdd φ p) = k • (isCollapse_sphereAdd φ).desc
            (fun p ↦ sphereAdd φ (f.1 p.1, g.1 p.2)) (sphereAdd φ p)
        rw [← sphereAdd_smul φ hφ, IsCollapse.desc_apply _ (sphereSmash_wedge φ f g),
          IsCollapse.desc_apply _ (sphereSmash_wedge φ f g), ← sphereAdd_smul φ hφ]
        exact congrArg (sphereAdd φ) (Prod.ext (f.1.map_smul k p.1) (g.1.map_smul k p.2))⟩,
    (isCollapse_sphereAdd φ).desc_base (sphereSmash_wedge φ f g) ⟨(∞, ∞), .inl rfl⟩⟩

theorem sphereSmash_sphereAdd (f : SphereSelfMap G U) (g : SphereSelfMap G V)
    (p : OnePoint U × OnePoint V) :
    (sphereSmash φ hφ f g).1 (sphereAdd φ p) = sphereAdd φ (f.1 p.1, g.1 p.2) :=
  (isCollapse_sphereAdd φ).desc_apply (sphereSmash_wedge φ f g) p

theorem sphereSmash_id : sphereSmash φ hφ (.id G ∞) (.id G ∞) = .id G ∞ :=
  sphereExtend_ext φ fun p ↦ sphereSmash_sphereAdd φ hφ _ _ p

/-- The smash product is compatible with composition:
`(f ∘ f') ∧ (g ∘ g') = (f ∧ g) ∘ (f' ∧ g')`. -/
theorem sphereSmash_comp (f f' : SphereSelfMap G U) (g g' : SphereSelfMap G V) :
    sphereSmash φ hφ (f.comp f') (g.comp g') =
      (sphereSmash φ hφ f g).comp (sphereSmash φ hφ f' g') :=
  sphereExtend_ext φ fun p ↦ by
    rw [PointedEquivariantMap.comp_apply, sphereSmash_sphereAdd, sphereSmash_sphereAdd,
      sphereSmash_sphereAdd]
    rfl

/-- Exchanging the factors: `f ∧ g` with respect to `φ` is `g ∧ f` with respect to
`(v, u) ↦ φ(u, v)`. -/
theorem sphereSmash_swap (f : SphereSelfMap G U) (g : SphereSelfMap G V) :
    sphereSmash φ hφ f g = sphereSmash ((LinearEquiv.prodComm ℝ V U).trans φ)
      (fun k p ↦ hφ k (p.2, p.1)) g f := by
  have h (q : OnePoint U × OnePoint V) :
      sphereAdd φ q = sphereAdd ((LinearEquiv.prodComm ℝ V U).trans φ) (q.2, q.1) := by
    obtain ⟨q, q'⟩ := q
    cases q <;> cases q' <;> rfl
  refine sphereExtend_ext φ fun p ↦ ?_
  exact (sphereSmash_sphereAdd φ hφ f g p).trans ((h _).trans ((congrArg _ (h p)).trans
    (sphereSmash_sphereAdd _ (fun k p ↦ hφ k (p.2, p.1)) g f (p.2, p.1))).symm)

/-- The smash product of homotopic maps. -/
theorem sphereSmash_homotopic {f f' : SphereSelfMap G U} {g g' : SphereSelfMap G V}
    (h : PointedEquivariantHomotopic f f') (h' : PointedEquivariantHomotopic g g') :
    PointedEquivariantHomotopic (sphereSmash φ hφ f g) (sphereSmash φ hφ f' g') := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨L, hL⟩ := h'
  have hw : ∀ t, ∀ p ∈ {p : OnePoint U × OnePoint V | p.1 = ∞ ∨ p.2 = ∞},
      sphereAdd φ (K (t, p.1), L (t, p.2)) = ∞ := fun t p hp ↦ (sphereAdd_eq_infty_iff φ _).2
    (hp.imp (fun h ↦ (congrArg (fun u ↦ K (t, u)) h).trans (hK t))
      fun h ↦ (congrArg (fun u ↦ L (t, u)) h).trans (hL t))
  refine ⟨{
    toFun := fun q ↦ (isCollapse_sphereAdd φ).desc
      (fun p ↦ sphereAdd φ (K (q.1, p.1), L (q.1, p.2))) q.2
    continuous_toFun := (isCollapse_sphereAdd φ).continuous_desc hw
      ((continuous_sphereAdd φ).comp ((K.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (L.continuous.comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd)))))
    map_zero_left := fun w ↦ congrArg (fun f ↦ (isCollapse_sphereAdd φ).desc f w)
      (funext fun p ↦ congrArg (sphereAdd φ) (Prod.ext (K.apply_zero p.1) (L.apply_zero p.2)) :
        (fun p ↦ sphereAdd φ (K (0, p.1), L (0, p.2))) = fun p ↦ sphereAdd φ (f.1 p.1, g.1 p.2))
    map_one_left := fun w ↦ congrArg (fun f ↦ (isCollapse_sphereAdd φ).desc f w)
      (funext fun p ↦ congrArg (sphereAdd φ) (Prod.ext (K.apply_one p.1) (L.apply_one p.2)) :
        (fun p ↦ sphereAdd φ (K (1, p.1), L (1, p.2))) = fun p ↦ sphereAdd φ (f'.1 p.1, g'.1 p.2))
    prop' := fun t k w ↦ ?_ }, fun t ↦
      (isCollapse_sphereAdd φ).desc_base (hw t) ⟨(∞, ∞), .inl rfl⟩⟩
  obtain ⟨p, rfl⟩ := (isCollapse_sphereAdd φ).isQuotientMap.surjective w
  change (isCollapse_sphereAdd φ).desc (fun p ↦ sphereAdd φ (K (t, p.1), L (t, p.2)))
    (k • sphereAdd φ p) = k • (isCollapse_sphereAdd φ).desc
      (fun p ↦ sphereAdd φ (K (t, p.1), L (t, p.2))) (sphereAdd φ p)
  rw [← sphereAdd_smul φ hφ, IsCollapse.desc_apply _ (hw t), IsCollapse.desc_apply _ (hw t),
    ← sphereAdd_smul φ hφ]
  exact congrArg (sphereAdd φ) (Prod.ext (K.map_smul t k p.1) (L.map_smul t k p.2))

end Smash

/-! ### The smash product with `S⁰` -/

section Zero

variable (G) in
/-- The point of `S⁰ = {0, ∞}` which is not the base point. -/
def zeroPoint : SphereZero G := ((0 : TrivialRep G 0) : OnePoint (TrivialRep G 0))

instance : Finite (SphereZero G) :=
  have : Subsingleton (TrivialRep G 0) := inferInstanceAs (Subsingleton (Fin 0 → ℝ))
  inferInstanceAs (Finite (Option (TrivialRep G 0)))

omit [Group G] in
theorem sphereZero_cases (x : SphereZero G) : x = ∞ ∨ x = zeroPoint G := by
  cases x with
  | none => exact .inl rfl
  | some x =>
    have : Subsingleton (TrivialRep G 0) := inferInstanceAs (Subsingleton (Fin 0 → ℝ))
    exact .inr (congrArg OnePoint.some (Subsingleton.elim x 0))

theorem smul_zeroPoint (g : G) : g • zeroPoint G = zeroPoint G := rfl

variable (G) in
/-- The base point of `S⁰` is fixed. -/
theorem smul_infty_sphereZero (g : G) : g • (∞ : SphereZero G) = ∞ := onePoint_smul_infty g

variable {V : Type*} [NormedAddCommGroup V] [DistribMulAction G V]

/-- The map `S^V → S^V ∧ S⁰`, `z ↦ z ∧ 0`. -/
def smashZeroIn : PointedEquivariantMap G (OnePoint V)
    (RepSuspension G V (smul_infty_sphereZero G)) ∞ Smash.base :=
  ⟨⟨⟨fun z ↦ Smash.mk z (zeroPoint G),
    Collapse.continuous_mk.comp (continuous_id.prodMk continuous_const)⟩, fun _ _ ↦ rfl⟩,
    Smash.mk_left _⟩

/-- The map `S^V ∧ S⁰ → S^V`, `z ∧ 0 ↦ z`. -/
def smashZeroOut : PointedEquivariantMap G (RepSuspension G V (smul_infty_sphereZero G))
    (OnePoint V) Smash.base ∞ :=
  Smash.desc _ _ onePoint_smul_infty (fun z x ↦ x.elim ∞ fun _ ↦ z)
    (continuous_prod_of_discrete_right.2 fun x ↦ by
      cases x with
      | infty => exact continuous_const
      | coe x => exact continuous_id)
    (fun g z x ↦ by cases x <;> rfl) (fun x ↦ by cases x <;> rfl) fun _ ↦ rfl

theorem smashZeroOut_mk (z : OnePoint V) :
    (smashZeroOut (G := G)).1 (Smash.mk z (zeroPoint G)) = z := rfl

theorem smashZeroIn_out (w : RepSuspension G V (smul_infty_sphereZero G)) :
    smashZeroIn.1 (smashZeroOut.1 w) = w := by
  induction w using Collapse.induction with
  | hmk p =>
    obtain ⟨z, x⟩ := p
    rcases sphereZero_cases x with rfl | rfl
    · exact (Smash.mk_left _).trans (Smash.mk_right z).symm
    · rfl
  | hpt => exact Smash.mk_left _

/-- The map `f ∧ id : S^V ∧ S⁰ → S^V ∧ S⁰` of a self-map `f` of `S^V`. -/
def smashZeroMap (f : SphereSelfMap G V) :
    PointedEquivariantMap G (RepSuspension G V (smul_infty_sphereZero G))
      (RepSuspension G V (smul_infty_sphereZero G)) Smash.base Smash.base :=
  smashLeft onePoint_smul_infty onePoint_smul_infty (smul_infty_sphereZero G) f

theorem smashZeroMap_mk (f : SphereSelfMap G V) (z : OnePoint V) (x : SphereZero G) :
    (smashZeroMap f).1 (Smash.mk z x) = Smash.mk (f.1 z) x := rfl

/-- The self-map of `S^V` which corresponds to a self-map of `S^V ∧ S⁰`. -/
def ofSmashZero (F : PointedEquivariantMap G (RepSuspension G V (smul_infty_sphereZero G))
    (RepSuspension G V (smul_infty_sphereZero G)) Smash.base Smash.base) : SphereSelfMap G V :=
  smashZeroOut.comp (F.comp smashZeroIn)

theorem ofSmashZero_smashZeroMap (f : SphereSelfMap G V) : ofSmashZero (smashZeroMap f) = f := rfl

theorem smashZeroMap_ofSmashZero (F : PointedEquivariantMap G
    (RepSuspension G V (smul_infty_sphereZero G)) (RepSuspension G V (smul_infty_sphereZero G))
    Smash.base Smash.base) : smashZeroMap (ofSmashZero F) = F := by
  refine Smash.map_ext fun z x ↦ ?_
  rcases sphereZero_cases x with rfl | rfl
  · rw [Smash.map_mk_right, Smash.map_mk_right]
  · exact smashZeroIn_out _

theorem smashZeroMap_homotopic_iff {f f' : SphereSelfMap G V} :
    PointedEquivariantHomotopic (smashZeroMap f) (smashZeroMap f') ↔
      PointedEquivariantHomotopic f f' :=
  ⟨fun h ↦ (PointedEquivariantHomotopic.refl smashZeroOut).comp
      (h.comp (PointedEquivariantHomotopic.refl smashZeroIn)),
    fun h ↦ smashLeft_homotopic _ _ _ h⟩

theorem smashZeroMap_comp (f f' : SphereSelfMap G V) :
    smashZeroMap (f.comp f') = (smashZeroMap f).comp (smashZeroMap f') :=
  Smash.map_ext fun _ _ ↦ rfl

end Zero

/-! ### The set `ω₀ᴳ` -/

section Stem

variable (G) in
/-- **The set `ω₀ᴳ = ω₀ᴳ(S⁰; S⁰)`** of stable self-maps of `S⁰` (T. tom Dieck, *Transformation
Groups*, p. 155). -/
abbrev StableStem : Type _ :=
  StableClasses (smul_infty_sphereZero G) (smul_infty_sphereZero G)

variable {U V V' W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
  [SMulCommClass G ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V'] [DistribMulAction G V']
  [SMulCommClass G ℂ V']
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
  [SMulCommClass G ℂ W]

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
/-- The class in `[S^V ∧ S⁰, S^V ∧ S⁰]⁰_G` of a self-map of `S^V`. -/
def smashZeroClass (f : SphereSelfMap G V) :
    RepClasses (smul_infty_sphereZero G) (smul_infty_sphereZero G) V := .mk (smashZeroMap f)

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
theorem smashZeroClass_eq_iff {f f' : SphereSelfMap G V} :
    smashZeroClass f = smashZeroClass f' ↔ PointedEquivariantHomotopic f f' :=
  PointedEquivariantHomotopyClasses.mk_eq_mk_iff.trans smashZeroMap_homotopic_iff

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
theorem exists_smashZeroClass_eq
    (c : RepClasses (smul_infty_sphereZero G) (smul_infty_sphereZero G) V) :
    ∃ f : SphereSelfMap G V, smashZeroClass f = c := by
  induction c using Quotient.inductionOn with
  | h F => exact ⟨ofSmashZero F, congrArg _ (smashZeroMap_ofSmashZero F)⟩

/-- **The element of `ω₀ᴳ` represented by** a pointed `G`-map `f : S^V → S^V`. -/
def stemClass (f : SphereSelfMap G V) : StableStem G := stableClass (smashZeroClass f)

theorem stemClass_eq_of_homotopic {f f' : SphereSelfMap G V}
    (h : PointedEquivariantHomotopic f f') : stemClass f = stemClass f' :=
  congrArg stableClass (smashZeroClass_eq_iff.2 h)

/-- Each element of `ω₀ᴳ` is represented by a self-map of some `S^V`. -/
theorem exists_stemClass_eq (z : StableStem G) :
    ∃ (M : ComplexModule G) (f : SphereSelfMap G M.Space), stemClass f = z := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := exists_smashZeroClass_eq c
  exact ⟨M, f, rfl⟩

omit [SMulCommClass G ℂ U] [SMulCommClass G ℂ V] [FiniteDimensional ℂ W]
  [SMulCommClass G ℂ W] in
/-- The stabilization of the class of `f` is the class of the suspension `id ∧ f`. -/
theorem stab_smashZeroClass (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : SphereSelfMap G V) : stab φ hφ (smashZeroClass f) =
      smashZeroClass (sphereSmash (φ.restrictScalars ℝ) hφ (.id G ∞) f) := by
  refine congrArg PointedEquivariantHomotopyClasses.mk
    (eq_stabMap_of_translate _ _ (φ.restrictScalars ℝ) hφ _ fun u z ↦ ?_).symm
  induction z using RepSuspension.induction with
  | hbase => rw [translate_base, (smashZeroMap _).2, (smashZeroMap _).2, translate_base]
  | hmk v x =>
    have h1 := sphereSmash_sphereAdd (φ.restrictScalars ℝ) hφ (.id G ∞) f
      ((u : OnePoint U), (v : OnePoint V))
    rw [translate_mk_onePoint, smashZeroMap_mk, smashZeroMap_mk, translate_mk_onePoint]
    exact congrArg (fun z ↦ (Smash.mk z x : RepSuspension G W (smul_infty_sphereZero G))) h1

/-- **Suspension does not change the stable class**: `id ∧ f : S^{U ⊕ V} → S^{U ⊕ V}` and `f`
represent the same element of `ω₀ᴳ`. -/
theorem stemClass_id_smash (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : SphereSelfMap G V) :
    stemClass (sphereSmash (φ.restrictScalars ℝ) hφ (.id G ∞) f) = stemClass f :=
  (congrArg stableClass (stab_smashZeroClass φ hφ f)).symm.trans (stableClass_stab hφ _)

/-- Suspension on the other side: `f ∧ id : S^{U ⊕ V} → S^{U ⊕ V}` and `f` represent the same
element of `ω₀ᴳ`. -/
theorem stemClass_smash_id (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : SphereSelfMap G U) :
    stemClass (sphereSmash (φ.restrictScalars ℝ) hφ f (.id G ∞)) = stemClass f := by
  refine (congrArg stemClass (sphereSmash_swap (φ.restrictScalars ℝ) hφ f (.id G ∞))).trans ?_
  exact stemClass_id_smash ((LinearEquiv.prodComm ℂ V U).trans φ) (fun k p ↦ hφ k (p.2, p.1)) f

/-- **Equality in `ω₀ᴳ`**: two self-maps of `S^V` represent the same element if and only if their
suspensions by some `S^U` are homotopic. -/
theorem stemClass_eq_iff {f f' : SphereSelfMap G V} : stemClass f = stemClass f' ↔
    ∃ U : ComplexModule G, PointedEquivariantHomotopic
      (sphereSmash (LinearEquiv.refl ℝ (U.Space × V)) (fun (_ : G) _ ↦ rfl) (.id G ∞) f)
      (sphereSmash (LinearEquiv.refl ℝ (U.Space × V)) (fun (_ : G) _ ↦ rfl) (.id G ∞) f') := by
  constructor
  · intro h
    obtain ⟨U, hU⟩ := exists_stab_eq h
    have h1 := stab_smashZeroClass (LinearEquiv.refl ℂ (U.Space × V)) (fun (_ : G) _ ↦ rfl)
    exact ⟨U, smashZeroClass_eq_iff.1 ((h1 f).symm.trans (hU.trans (h1 f')))⟩
  · rintro ⟨U, hU⟩
    have h1 := stemClass_eq_of_homotopic hU
    have h2 := stemClass_id_smash (LinearEquiv.refl ℂ (U.Space × V)) (fun (_ : G) _ ↦ rfl)
    exact (h2 f).symm.trans (h1.trans (h2 f'))

end Stem

end TopComb
