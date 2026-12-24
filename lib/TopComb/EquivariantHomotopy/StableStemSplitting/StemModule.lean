module

public import TopComb.EquivariantHomotopy.StableStem.Ring
public import TopComb.EquivariantHomotopy.StableTheory.StableHom

/-!
# The groups of stable maps as modules over `ω₀ᴳ`

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(8.13), Exercise 9, p. 160. For pointed
`G`-spaces `X` and `Y` the group `ω₀ᴳ(X; Y)` is a module over the ring `ω₀ᴳ`. The product of the
class of `f : S^V → S^V` and the class of `F : S^V ∧ X → S^V ∧ Y` is represented by the composite
`(f ∧ id_Y) ∘ F`, or by `F ∘ (f ∧ id_X)`. If `f` is a self-map of `S^U`, then it is represented by
the smash product `f ∧ F : S^U ∧ S^V ∧ X → S^U ∧ S^V ∧ Y`.

* `TopComb.StableClasses.stemModule`: the module structure.
* `TopComb.stemSMul_stableClass`, `TopComb.stemSMul_stableClass'`, `TopComb.stemSMul_smash`: the
  three descriptions of the product.
* `TopComb.StableClasses.map_stemSMul`: the maps induced by pointed `G`-maps are linear.
* `TopComb.stemSMul_eq_mul`: for `X = Y = S⁰` this is the product of the ring `ω₀ᴳ`.

The module structure is a definition and not an instance, since `ω₀ᴳ(S⁰; S⁰)` is also a module over
itself by its ring structure.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}

/-! ### The two actions of a self-map of a sphere -/

section Real

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [DistribMulAction G U] [DistribMulAction G V] [DistribMulAction G W]

variable (hx₀) in
/-- The map `f ∧ id_X : S^V ∧ X → S^V ∧ X` of a self-map `f` of `S^V`. -/
def sphereSmashSpace (f : SphereSelfMap G V) : PointedEquivariantMap G (RepSuspension G V hx₀)
    (RepSuspension G V hx₀) Smash.base Smash.base :=
  smashLeft onePoint_smul_infty onePoint_smul_infty hx₀ f

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The map `f ∧ id_X` on points. -/
theorem sphereSmashSpace_mk (f : SphereSelfMap G V) (v : OnePoint V) (x : X) :
    (sphereSmashSpace hx₀ f).1 (Smash.mk v x) = Smash.mk (f.1 v) x := rfl

/-- The map `(id ∧ f) ∧ id_X` is the suspension of `f ∧ id_X`. -/
theorem sphereSmashSpace_translate (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : SphereSelfMap G V) (u : U) (z : RepSuspension G V hx₀) :
    (sphereSmashSpace hx₀ (sphereSmash φ hφ (.id G ∞) f)).1 (translate hx₀ φ u z) =
      translate hx₀ φ u ((sphereSmashSpace hx₀ f).1 z) := by
  induction z using RepSuspension.induction with
  | hbase => rw [translate_base, (sphereSmashSpace _ _).2, (sphereSmashSpace _ _).2, translate_base]
  | hmk v x =>
    rw [translate_mk_onePoint, sphereSmashSpace_mk, sphereSmashSpace_mk, translate_mk_onePoint]
    exact congrArg (fun z ↦ (Smash.mk z x : RepSuspension G W hx₀))
      (sphereSmash_sphereAdd φ hφ (.id G ∞) f ((u : OnePoint U), (v : OnePoint V)))

/-- The map `(f ∧ id) ∧ id_X` on the points over `u`, if `f(u)` is finite. -/
theorem sphereSmashSpace_translate_of_eq_coe (φ : (U × V) ≃ₗ[ℝ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (f : SphereSelfMap G U) {u u' : U}
    (h : f.1 (u : OnePoint U) = (u' : OnePoint U)) (z : RepSuspension G V hx₀) :
    (sphereSmashSpace hx₀ (sphereSmash φ hφ f (.id G ∞))).1 (translate hx₀ φ u z) =
      translate hx₀ φ u' z := by
  induction z using RepSuspension.induction with
  | hbase => rw [translate_base, (sphereSmashSpace _ _).2, translate_base]
  | hmk v x =>
    rw [translate_mk_onePoint, sphereSmashSpace_mk, translate_mk_onePoint]
    refine congrArg (fun z ↦ (Smash.mk z x : RepSuspension G W hx₀))
      ((sphereSmash_sphereAdd φ hφ f (.id G ∞) ((u : OnePoint U), (v : OnePoint V))).trans ?_)
    exact congrArg (fun a ↦ sphereAdd φ (a, (v : OnePoint V))) h

/-- The map `(f ∧ id) ∧ id_X` on the points over `u`, if `f(u) = ∞`. -/
theorem sphereSmashSpace_translate_of_eq_infty (φ : (U × V) ≃ₗ[ℝ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (f : SphereSelfMap G U) {u : U}
    (h : f.1 (u : OnePoint U) = ∞) (z : RepSuspension G V hx₀) :
    (sphereSmashSpace hx₀ (sphereSmash φ hφ f (.id G ∞))).1 (translate hx₀ φ u z) =
      Smash.base := by
  induction z using RepSuspension.induction with
  | hbase => rw [translate_base, (sphereSmashSpace _ _).2]
  | hmk v x =>
    rw [translate_mk_onePoint, sphereSmashSpace_mk]
    refine Eq.trans (congrArg (fun z ↦ (Smash.mk z x : RepSuspension G W hx₀))
      ((sphereSmash_sphereAdd φ hφ f (.id G ∞) ((u : OnePoint U), (v : OnePoint V))).trans ?_))
        (Smash.mk_left x)
    exact (sphereAdd_eq_infty_iff φ _).2 (.inl h)

/-- **The exchange of the two factors**: the maps `f ∧ id` and `id ∧ F` commute, for a self-map `f`
of `S^U` and a map `F : S^V ∧ X → S^V ∧ Y`. -/
theorem sphereSmashSpace_comp_stabMap (φ : (U × V) ≃ₗ[ℝ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (f : SphereSelfMap G U)
    (F : PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀) Smash.base
      Smash.base) :
    (sphereSmashSpace hy₀ (sphereSmash φ hφ f (.id G ∞))).comp (stabMap φ hφ F) =
      (stabMap φ hφ F).comp (sphereSmashSpace hx₀ (sphereSmash φ hφ f (.id G ∞))) := by
  refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
  obtain ⟨u, z, rfl⟩ := exists_translate_eq hx₀ φ z
  change (sphereSmashSpace hy₀ _).1 ((stabMap φ hφ F).1 _) =
    (stabMap φ hφ F).1 ((sphereSmashSpace hx₀ _).1 _)
  rw [stabMap_translate]
  cases h : f.1 (u : OnePoint U) with
  | infty =>
    rw [sphereSmashSpace_translate_of_eq_infty φ hφ f h,
      sphereSmashSpace_translate_of_eq_infty φ hφ f h, (stabMap φ hφ F).2]
  | coe u' =>
    rw [sphereSmashSpace_translate_of_eq_coe φ hφ f h,
      sphereSmashSpace_translate_of_eq_coe φ hφ f h, stabMap_translate]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Homotopic self-maps of `S^V` give homotopic maps of `S^V ∧ X`. -/
theorem sphereSmashSpace_homotopic {f f' : SphereSelfMap G V}
    (h : PointedEquivariantHomotopic f f') :
    PointedEquivariantHomotopic (sphereSmashSpace hx₀ f) (sphereSmashSpace hx₀ f') :=
  smashLeft_homotopic _ _ _ h

/-- The class of `(f ∧ id_Y) ∘ F`. -/
def sphereActLeft (f : SphereSelfMap G V) : RepClasses hx₀ hy₀ V → RepClasses hx₀ hy₀ V :=
  Quotient.map (fun F ↦ (sphereSmashSpace hy₀ f).comp F) fun _ _ h ↦
    (PointedEquivariantHomotopic.refl _).comp h

/-- The class of `F ∘ (f ∧ id_X)`. -/
def sphereActRight (f : SphereSelfMap G V) : RepClasses hx₀ hy₀ V → RepClasses hx₀ hy₀ V :=
  Quotient.map (fun F ↦ PointedEquivariantMap.comp F (sphereSmashSpace hx₀ f)) fun _ _ h ↦
    h.comp (PointedEquivariantHomotopic.refl _)

end Real

/-! ### The product of a class of a self-map and a stable class -/

section Complex

variable {U V V' W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
  [SMulCommClass G ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V'] [DistribMulAction G V']
  [SMulCommClass G ℂ V']
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
  [SMulCommClass G ℂ W]

omit [SMulCommClass G ℂ U] [SMulCommClass G ℂ V] [FiniteDimensional ℂ W]
  [SMulCommClass G ℂ W] in
/-- The stabilization of the class of `(f ∧ id_Y) ∘ F`. -/
theorem stab_sphereActLeft (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : SphereSelfMap G V) (c : RepClasses hx₀ hy₀ V) : stab φ hφ (sphereActLeft f c) =
      sphereActLeft (sphereSmash (φ.restrictScalars ℝ) hφ (.id G ∞) f) (stab φ hφ c) := by
  induction c using Quotient.inductionOn with
  | h F =>
    refine congrArg PointedEquivariantHomotopyClasses.mk
      (eq_stabMap_of_translate _ _ (φ.restrictScalars ℝ) hφ _ fun u z ↦ ?_).symm
    refine (congrArg (sphereSmashSpace hy₀ (sphereSmash (φ.restrictScalars ℝ) hφ (.id G ∞) f)).1
      (stabMap_translate _ _ (φ.restrictScalars ℝ) hφ F u z)).trans ?_
    exact sphereSmashSpace_translate (φ.restrictScalars ℝ) hφ f u (F.1 z)

omit [SMulCommClass G ℂ U] [SMulCommClass G ℂ V] [FiniteDimensional ℂ W]
  [SMulCommClass G ℂ W] in
/-- The stabilization of the class of `F ∘ (f ∧ id_X)`. -/
theorem stab_sphereActRight (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : SphereSelfMap G V) (c : RepClasses hx₀ hy₀ V) : stab φ hφ (sphereActRight f c) =
      sphereActRight (sphereSmash (φ.restrictScalars ℝ) hφ (.id G ∞) f) (stab φ hφ c) := by
  induction c using Quotient.inductionOn with
  | h F =>
    refine congrArg PointedEquivariantHomotopyClasses.mk
      (eq_stabMap_of_translate _ _ (φ.restrictScalars ℝ) hφ _ fun u z ↦ ?_).symm
    refine (congrArg (stabMap (φ.restrictScalars ℝ) hφ F).1
      (sphereSmashSpace_translate (φ.restrictScalars ℝ) hφ f u z)).trans ?_
    exact stabMap_translate _ _ (φ.restrictScalars ℝ) hφ F u _

omit [SMulCommClass G ℂ U] [SMulCommClass G ℂ V] [FiniteDimensional ℂ W]
  [SMulCommClass G ℂ W] in
/-- The two actions of `f ∧ id` on the stabilization of a class agree. -/
theorem sphereActLeft_stab (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : SphereSelfMap G U) (c : RepClasses hx₀ hy₀ V) :
    sphereActLeft (sphereSmash (φ.restrictScalars ℝ) hφ f (.id G ∞)) (stab φ hφ c) =
      sphereActRight (sphereSmash (φ.restrictScalars ℝ) hφ f (.id G ∞)) (stab φ hφ c) := by
  induction c using Quotient.inductionOn with
  | h F =>
    exact congrArg PointedEquivariantHomotopyClasses.mk
      (sphereSmashSpace_comp_stabMap (φ.restrictScalars ℝ) hφ f F)

/-- The class of `(f ∧ id_Y) ∘ F` depends only on the classes of `f` and `F`: the case of one
representation. -/
theorem stableClass_sphereActLeft_congr_same {f f' : SphereSelfMap G V}
    {c c' : RepClasses hx₀ hy₀ V} (h : stemClass f = stemClass f')
    (h' : stableClass c = stableClass c') :
    stableClass (sphereActLeft f c) = stableClass (sphereActLeft f' c') := by
  obtain ⟨U, hU⟩ := stemClass_eq_iff.1 h
  obtain ⟨U', hU'⟩ := exists_stab_eq h'
  have h1 : ∀ (g : G) p, LinearEquiv.refl ℂ (U.Space × V) (g • p) =
    g • LinearEquiv.refl ℂ (U.Space × V) p := fun _ _ ↦ rfl
  have h2 : ∀ (g : G) p, LinearEquiv.refl ℂ (U'.Space × V) (g • p) =
    g • LinearEquiv.refl ℂ (U'.Space × V) p := fun _ _ ↦ rfl
  trans stableClass (sphereActLeft f' c)
  · rw [← stableClass_stab h1 (sphereActLeft f c), ← stableClass_stab h1 (sphereActLeft f' c),
      stab_sphereActLeft, stab_sphereActLeft]
    refine congrArg stableClass ?_
    generalize stab (LinearEquiv.refl ℂ (U.Space × V)) h1 c = d
    induction d using Quotient.inductionOn with
    | h F => exact Quotient.sound ((sphereSmashSpace_homotopic hU).comp (.refl F))
  · rw [← stableClass_stab h2 (sphereActLeft f' c), ← stableClass_stab h2 (sphereActLeft f' c'),
      stab_sphereActLeft, stab_sphereActLeft, hU']

/-- **The class of** `(f ∧ id_Y) ∘ F` **depends only on the classes of** `f` **and** `F`. -/
theorem stableClass_sphereActLeft_congr {f : SphereSelfMap G V} {f' : SphereSelfMap G V'}
    {c : RepClasses hx₀ hy₀ V} {c' : RepClasses hx₀ hy₀ V'} (h : stemClass f = stemClass f')
    (h' : stableClass c = stableClass c') :
    stableClass (sphereActLeft f c) = stableClass (sphereActLeft f' c') := by
  have h1 : ∀ (g : G) p, LinearEquiv.refl ℂ (V' × V) (g • p) =
    g • LinearEquiv.refl ℂ (V' × V) p := fun _ _ ↦ rfl
  have h2 : ∀ (g : G) p, LinearEquiv.prodComm ℂ V V' (g • p) =
    g • LinearEquiv.prodComm ℂ V V' p := fun _ _ ↦ rfl
  rw [← stableClass_stab h1 (sphereActLeft f c), ← stableClass_stab h2 (sphereActLeft f' c'),
    stab_sphereActLeft, stab_sphereActLeft]
  refine stableClass_sphereActLeft_congr_same ?_ ?_
  · exact (stemClass_id_smash _ h1 f).trans (h.trans (stemClass_id_smash _ h2 f').symm)
  · exact (stableClass_stab h1 c).trans (h'.trans (stableClass_stab h2 c').symm)

/-- An element of `ω₀ᴳ` and two elements of `ω₀ᴳ(X; Y)` have representatives for the same
representation `ℂ ⊕ M`. -/
theorem exists_common_stemClass_stableClass (a b : StableStem G) (z w : StableClasses hx₀ hy₀) :
    ∃ (M : ComplexModule G) (f g : SphereSelfMap G (TrivialLine G × M.Space))
      (c d : RepClasses hx₀ hy₀ (TrivialLine G × M.Space)), stemClass f = a ∧ stemClass g = b ∧
        stableClass c = z ∧ stableClass d = w := by
  obtain ⟨M, f, g, rfl, rfl⟩ := exists_common_stemClass a b
  obtain ⟨M', c, d, rfl, rfl⟩ := StableClasses.exists_common₂ z w
  obtain ⟨N, e, he⟩ := exists_complexModule G (M'.Space × M.Space)
  have he' : ∀ (g : G) p, ((LinearEquiv.prodComm ℂ M.Space M'.Space).trans e) (g • p) =
    g • ((LinearEquiv.prodComm ℂ M.Space M'.Space).trans e) p := fun g p ↦ he g (p.2, p.1)
  exact ⟨N, _, _, _, _, stemClass_id_smash _ (lineIso_smul he) f,
    stemClass_id_smash _ (lineIso_smul he) g,
    (stableClass_stab (lineIso_smul he') (toLine c)).trans (stableClass_toLine c),
    (stableClass_stab (lineIso_smul he') (toLine d)).trans (stableClass_toLine d)⟩

namespace StableClasses

/-- The product of an element of `ω₀ᴳ` and an element of `ω₀ᴳ(X; Y)`: it is represented by the
composite `(f ∧ id_Y) ∘ F` of representatives `f : S^V → S^V` and `F : S^V ∧ X → S^V ∧ Y`. -/
def stemSMul (a : StableStem G) (z : StableClasses hx₀ hy₀) : StableClasses hx₀ hy₀ :=
  let h := (exists_common_stemClass_stableClass a a z z).choose_spec
  stableClass (sphereActLeft h.choose h.choose_spec.choose_spec.choose)

end StableClasses

/-- **The product by composition**: for `f : S^V → S^V` and `F : S^V ∧ X → S^V ∧ Y` the product of
the classes is represented by `(f ∧ id_Y) ∘ F`. -/
theorem stemSMul_stableClass (f : SphereSelfMap G V) (c : RepClasses hx₀ hy₀ V) :
    StableClasses.stemSMul (stemClass f) (stableClass c) = stableClass (sphereActLeft f c) := by
  have h := (exists_common_stemClass_stableClass (stemClass f) (stemClass f) (stableClass c)
    (stableClass c)).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact stableClass_sphereActLeft_congr h.1 h.2.2.1

/-- **The product by composition on the other side**: for `f : S^V → S^V` and
`F : S^V ∧ X → S^V ∧ Y` the product of the classes is represented by `F ∘ (f ∧ id_X)`. -/
theorem stemSMul_stableClass' (f : SphereSelfMap G V) (c : RepClasses hx₀ hy₀ V) :
    StableClasses.stemSMul (stemClass f) (stableClass c) = stableClass (sphereActRight f c) := by
  have h1 : ∀ (g : G) p, LinearEquiv.refl ℂ (V × V) (g • p) =
    g • LinearEquiv.refl ℂ (V × V) p := fun _ _ ↦ rfl
  rw [← stemClass_smash_id _ h1 f, ← stableClass_stab h1 c, stemSMul_stableClass,
    sphereActLeft_stab, ← stableClass_stab h1 (sphereActRight f c), stab_sphereActRight]
  obtain ⟨U, hU⟩ := stemClass_eq_iff.1
    ((stemClass_smash_id _ h1 f).trans (stemClass_id_smash _ h1 f).symm)
  have h2 : ∀ (g : G) p, LinearEquiv.refl ℂ (U.Space × (V × V)) (g • p) =
    g • LinearEquiv.refl ℂ (U.Space × (V × V)) p := fun _ _ ↦ rfl
  rw [← stableClass_stab h2 (sphereActRight _ (stab _ h1 c)),
    ← stableClass_stab h2 (sphereActRight (sphereSmash _ h1 (.id G ∞) f) (stab _ h1 c)),
    stab_sphereActRight, stab_sphereActRight]
  refine congrArg stableClass ?_
  generalize stab (LinearEquiv.refl ℂ (U.Space × (V × V))) h2
    (stab (LinearEquiv.refl ℂ (V × V)) h1 c) = d
  induction d using Quotient.inductionOn with
  | h F =>
    have h3 := sphereSmashSpace_homotopic (hx₀ := hx₀) hU
    exact Quotient.sound (PointedEquivariantHomotopic.comp (.refl F) h3)

/-- **The product by smash products**: for `f : S^U → S^U` and `F : S^V ∧ X → S^V ∧ Y` the product
of the classes is represented by the smash product `f ∧ F = (f ∧ id) ∘ (id ∧ F)`. -/
theorem stemSMul_smash (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (f : SphereSelfMap G U) (c : RepClasses hx₀ hy₀ V) :
    StableClasses.stemSMul (stemClass f) (stableClass c) =
      stableClass (sphereActLeft (sphereSmash (φ.restrictScalars ℝ) hφ f (.id G ∞))
        (stab φ hφ c)) := by
  rw [← stemSMul_stableClass, stemClass_smash_id, stableClass_stab]

end Complex

/-! ### The module structure -/

namespace StableClasses

/-- The unit acts as the identity. -/
theorem one_stemSMul (z : StableClasses hx₀ hy₀) : stemSMul 1 z = z := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [← stemClass_id (V := M.Space), stemSMul_stableClass]
  refine congrArg stableClass ?_
  induction c using Quotient.inductionOn with
  | h F =>
    refine congrArg PointedEquivariantHomotopyClasses.mk
      (Subtype.ext (EquivariantMap.ext fun z ↦ ?_))
    change (sphereSmashSpace hy₀ (.id G ∞)).1 (F.1 z) = F.1 z
    generalize F.1 z = y
    induction y using RepSuspension.induction with
    | hbase => exact (sphereSmashSpace _ _).2
    | hmk v x => rfl

/-- The product is associative. -/
theorem mul_stemSMul (a b : StableStem G) (z : StableClasses hx₀ hy₀) :
    stemSMul (a * b) z = stemSMul a (stemSMul b z) := by
  obtain ⟨M, f, g, c, d, rfl, rfl, rfl, h⟩ := exists_common_stemClass_stableClass a b z z
  rw [← stemClass_comp, stemSMul_stableClass, stemSMul_stableClass, stemSMul_stableClass]
  refine congrArg stableClass ?_
  induction c using Quotient.inductionOn with
  | h F =>
    refine congrArg PointedEquivariantHomotopyClasses.mk
      (Subtype.ext (EquivariantMap.ext fun z ↦ ?_))
    change (sphereSmashSpace hy₀ (f.comp g)).1 (F.1 z) =
      (sphereSmashSpace hy₀ f).1 ((sphereSmashSpace hy₀ g).1 (F.1 z))
    generalize F.1 z = y
    induction y using RepSuspension.induction with
    | hbase => rw [(sphereSmashSpace _ _).2, (sphereSmashSpace _ _).2, (sphereSmashSpace _ _).2]
    | hmk v x => rfl

/-- The product is additive in the second variable. -/
theorem stemSMul_add (a : StableStem G) (z w : StableClasses hx₀ hy₀) :
    stemSMul a (z + w) = stemSMul a z + stemSMul a w := by
  obtain ⟨M, f, g, c, d, rfl, -, rfl, rfl⟩ := exists_common_stemClass_stableClass a a z w
  rw [← stableClass_add, stemSMul_stableClass, stemSMul_stableClass, stemSMul_stableClass,
    ← stableClass_add]
  refine congrArg stableClass ?_
  induction c using Quotient.inductionOn with
  | h F =>
    induction d using Quotient.inductionOn with
    | h F' =>
      refine congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun v x ↦ ?_)
      rcases (complexPinch G M.Space).disj v with h | h
      · exact (congrArg (sphereSmashSpace hy₀ f).1 (pinchAdd_of_left _ _ _ F F' h x)).trans
          (pinchAdd_of_left (complexPinch G M.Space) OnePoint.isClosed_infty Smash.smul_base
            ((sphereSmashSpace hy₀ f).comp F) ((sphereSmashSpace hy₀ f).comp F') h x).symm
      · exact (congrArg (sphereSmashSpace hy₀ f).1 (pinchAdd_of_right _ _ _ F F' h x)).trans
          (pinchAdd_of_right (complexPinch G M.Space) OnePoint.isClosed_infty Smash.smul_base
            ((sphereSmashSpace hy₀ f).comp F) ((sphereSmashSpace hy₀ f).comp F') h x).symm

/-- The product is additive in the first variable. -/
theorem add_stemSMul (a b : StableStem G) (z : StableClasses hx₀ hy₀) :
    stemSMul (a + b) z = stemSMul a z + stemSMul b z := by
  obtain ⟨M, f, g, c, d, rfl, rfl, rfl, -⟩ := exists_common_stemClass_stableClass a b z z
  rw [← stemClass_sphereSum, stemSMul_stableClass', stemSMul_stableClass', stemSMul_stableClass',
    ← stableClass_add]
  refine congrArg stableClass ?_
  induction c using Quotient.inductionOn with
  | h F =>
    refine congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun v x ↦ ?_)
    change F.1 (Smash.mk ((sphereSum f g).1 v) x) = _
    rcases (complexPinch G M.Space).disj v with h | h
    · rw [sphereSum_of_left f g h]
      exact (pinchAdd_of_left (complexPinch G M.Space) OnePoint.isClosed_infty Smash.smul_base
        (F.comp (sphereSmashSpace hx₀ f)) (F.comp (sphereSmashSpace hx₀ g)) h x).symm
    · rw [sphereSum_of_right f g h]
      exact (pinchAdd_of_right (complexPinch G M.Space) OnePoint.isClosed_infty Smash.smul_base
        (F.comp (sphereSmashSpace hx₀ f)) (F.comp (sphereSmashSpace hx₀ g)) h x).symm

/-- The product with a fixed element of `ω₀ᴳ` as a homomorphism. -/
def stemSMulHom : StableStem G →+ StableClasses hx₀ hy₀ →+ StableClasses hx₀ hy₀ :=
  AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk' (stemSMul a) (stemSMul_add a)) fun a b ↦
    AddMonoidHom.ext fun z ↦ add_stemSMul a b z

/-- **The group** `ω₀ᴳ(X; Y)` **as a module over the ring** `ω₀ᴳ` (T. tom Dieck, *Transformation
Groups*, II.(8.13), Exercise 9, p. 160). -/
@[implicit_reducible]
def stemModule : Module (StableStem G) (StableClasses hx₀ hy₀) where
  smul := stemSMul
  one_smul := one_stemSMul
  mul_smul := mul_stemSMul
  smul_zero a := map_zero (stemSMulHom a)
  smul_add := stemSMul_add
  add_smul := add_stemSMul
  zero_smul z := DFunLike.congr_fun (map_zero stemSMulHom) z

variable {X' Y' : Type*} [TopologicalSpace X'] [MulAction G X'] {x₀' : X'}
  {hx₀' : ∀ g : G, g • x₀' = x₀'} [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
  {hy₀' : ∀ g : G, g • y₀' = y₀'}

/-- **The induced maps** `ω₀ᴳ(X; Y) → ω₀ᴳ(X'; Y')` **are linear** over `ω₀ᴳ`. -/
theorem map_stemSMul (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (a : StableStem G) (z : StableClasses hx₀ hy₀) :
    (StableClasses.map α β (stemSMul a z) : StableClasses hx₀' hy₀') =
      stemSMul a (StableClasses.map α β z) := by
  obtain ⟨M, f, g, c, d, rfl, -, rfl, -⟩ := exists_common_stemClass_stableClass a a z z
  rw [stemSMul_stableClass, map_stableClass_of, map_stableClass_of, stemSMul_stableClass]
  refine congrArg stableClass ?_
  induction c using Quotient.inductionOn with
  | h F =>
    refine congrArg PointedEquivariantHomotopyClasses.mk
      (Subtype.ext (EquivariantMap.ext fun z ↦ ?_))
    change (repSmashMap hy₀ hy₀' _ β).1 ((sphereSmashSpace hy₀ f).1 (F.1
      ((repSmashMap hx₀' hx₀ _ α).1 z))) = (sphereSmashSpace hy₀' f).1
        ((repSmashMap hy₀ hy₀' _ β).1 (F.1 ((repSmashMap hx₀' hx₀ _ α).1 z)))
    generalize F.1 ((repSmashMap hx₀' hx₀ _ α).1 z) = y
    induction y using RepSuspension.induction with
    | hbase => rw [(sphereSmashSpace _ _).2, (repSmashMap hy₀ hy₀' _ β).2, (sphereSmashSpace _ _).2]
    | hmk v x => rfl

end StableClasses

/-- **For** `X = Y = S⁰` **the product is the product of the ring** `ω₀ᴳ`. -/
theorem stemSMul_eq_mul (a b : StableStem G) : StableClasses.stemSMul a b = a * b := by
  obtain ⟨M, f, g, rfl, rfl⟩ := exists_common_stemClass a b
  rw [← stemClass_comp]
  refine (stemSMul_stableClass f (smashZeroClass g)).trans (congrArg stableClass ?_)
  exact congrArg PointedEquivariantHomotopyClasses.mk (smashZeroMap_comp f g).symm

end TopComb
