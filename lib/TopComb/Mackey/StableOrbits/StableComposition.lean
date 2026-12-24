module

public import TopComb.EquivariantHomotopy.StableStemSplitting.MapClasses

/-!
# Composition of stable classes

Let `G` be a group and let `X`, `Y`, `Z` be pointed `G`-spaces. Stable maps can be composed: the
composite of the classes of `F : S^V ∧ X → S^V ∧ Y` and `F' : S^V ∧ Y → S^V ∧ Z` is the class of
`F' ∘ F` (`TopComb.StableClasses.compose`, `TopComb.StableClasses.compose_stableClass`). The
composition is associative and biadditive, the classes of the identity maps are units, the maps
induced by pointed `G`-maps are compositions with the classes of these maps
(`TopComb.StableClasses.map_eq_compose`), and restriction to a subgroup is compatible with
composition (`TopComb.StableClasses.res_compose`).

This is the composition of the category of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
IV.(8.14), Exercise 3, p. 278.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G] {X Y Z T : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
  {hz₀ : ∀ g : G, g • z₀ = z₀} [TopologicalSpace T] [MulAction G T] {t₀ : T}
  {ht₀ : ∀ g : G, g • t₀ = t₀}

/-! ### Composition of representatives -/

section Rep

/-- Composition of homotopy classes of maps `S^V ∧ X → S^V ∧ Y → S^V ∧ Z`. -/
def composeRep {V : Type*} [NormedAddCommGroup V] [DistribMulAction G V]
    (d : RepClasses hy₀ hz₀ V) (c : RepClasses hx₀ hy₀ V) : RepClasses hx₀ hz₀ V :=
  Quotient.map₂ (fun (F' : PointedEquivariantMap G (RepSuspension G V hy₀) (RepSuspension G V hz₀)
    Smash.base Smash.base) (F : PointedEquivariantMap G (RepSuspension G V hx₀)
      (RepSuspension G V hy₀) Smash.base Smash.base) ↦ F'.comp F)
    (fun _ _ h' _ _ h ↦ PointedEquivariantHomotopic.comp h' h) d c

theorem composeRep_mk {V : Type*} [NormedAddCommGroup V] [DistribMulAction G V]
    (F' : PointedEquivariantMap G (RepSuspension G V hy₀) (RepSuspension G V hz₀) Smash.base
      Smash.base) (F : PointedEquivariantMap G (RepSuspension G V hx₀) (RepSuspension G V hy₀)
      Smash.base Smash.base) :
    composeRep (.mk F') (.mk F) = (.mk (F'.comp F) : RepClasses hx₀ hz₀ V) := rfl

variable {U V V' W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  [DistribMulAction G U] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  [DistribMulAction G V'] [NormedAddCommGroup W] [NormedSpace ℂ W] [DistribMulAction G W]

/-- Stabilization is compatible with composition. -/
theorem stab_composeRep (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (d : RepClasses hy₀ hz₀ V) (c : RepClasses hx₀ hy₀ V) :
    stab φ hφ (composeRep d c) = composeRep (stab φ hφ d) (stab φ hφ c) := by
  have : FiniteDimensional ℝ U := FiniteDimensional.complexToReal U
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  induction c using Quotient.inductionOn with
  | h F =>
    induction d using Quotient.inductionOn with
    | h F' =>
      exact congrArg PointedEquivariantHomotopyClasses.mk (eq_stabMap_of_translate hx₀ hz₀
        (φ.restrictScalars ℝ) hφ (F'.comp F) fun u z ↦ (congrArg
          (stabMap (φ.restrictScalars ℝ) hφ F').1 (stabMap_translate hx₀ hy₀ _ hφ F u z)).trans
            (stabMap_translate hy₀ hz₀ _ hφ F' u (F.1 z))).symm

variable [SMulCommClass G ℂ U] [SMulCommClass G ℂ V] [SMulCommClass G ℂ V']

/-- The class of the composite depends only on the stable classes of the two maps. -/
theorem stableClass_composeRep_congr {d : RepClasses hy₀ hz₀ V} {d' : RepClasses hy₀ hz₀ V'}
    {c : RepClasses hx₀ hy₀ V} {c' : RepClasses hx₀ hy₀ V'} (h : stableClass d = stableClass d')
    (h' : stableClass c = stableClass c') :
    (stableClass (composeRep d c) : StableClasses hx₀ hz₀) = stableClass (composeRep d' c') := by
  -- a common representation
  obtain ⟨M, e, he⟩ := exists_complexModule G (V' × V)
  let e' : (V × V') ≃ₗ[ℂ] M.Space := (LinearEquiv.prodComm ℂ V V').trans e
  have he' : ∀ (g : G) p, e' (g • p) = g • e' p := fun g p ↦ he g (p.2, p.1)
  rw [← stableClass_stab he (composeRep d c), ← stableClass_stab he' (composeRep d' c'),
    stab_composeRep, stab_composeRep]
  obtain ⟨A, hA⟩ := exists_stab_eq
    ((stableClass_stab he d).trans (h.trans (stableClass_stab he' d').symm))
  obtain ⟨B, hB⟩ := exists_stab_eq
    ((stableClass_stab he c).trans (h'.trans (stableClass_stab he' c').symm))
  obtain ⟨N, φ, φ', hφ, hφ'⟩ := exists_common_complexModule A B
  let ψ : (N.Space × M.Space) ≃ₗ[ℂ] (N.Space × M.Space) := .refl ℂ _
  have hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p := fun _ _ ↦ rfl
  rw [← stableClass_stab hψ (composeRep (stab _ he d) _),
    ← stableClass_stab hψ (composeRep (stab _ he' d') _), stab_composeRep, stab_composeRep,
    stab_eq_of_stab_eq hA φ hφ hψ, stab_eq_of_stab_eq hB φ' hφ' hψ]

end Rep

/-! ### The pinch in the direction of the real line and suspended maps -/

section Line

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V]

attribute [local instance] FiniteDimensional.complexToReal

/-- The isomorphism `ℂ ⊕ V = ℂ ⊕ V` as a real isomorphism. -/
abbrev lineRefl (G V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    (TrivialLine G × V) ≃ₗ[ℝ] (TrivialLine G × V) :=
  (LinearEquiv.refl ℂ (TrivialLine G × V)).restrictScalars ℝ

/-- The first map of the pinch of `S^{ℂ ⊕ V}` on the slice `{z} × S^V ∧ X`. -/
theorem smashLeft_complexPinch_left (z : TrivialLine G) (y : RepSuspension G V hx₀) :
    (smashLeft onePoint_smul_infty onePoint_smul_infty hx₀ (complexPinch G V).left).1
      (translate hx₀ (lineRefl G V) z y) = ((linePinch G).left.1
        (OnePoint.some (X := TrivialRep G 1) fun _ ↦ Complex.re z)).elim Smash.base
          fun r ↦ translate hx₀ (lineRefl G V) (⟨r 0, Complex.im z⟩ : ℂ) y := by
  induction y using RepSuspension.induction with
  | hbase =>
    rw [translate_base]
    refine (smashLeft _ _ _ _).2.trans ?_
    generalize (linePinch G).left.1 _ = r
    cases r with
    | infty => rfl
    | coe r => exact (translate_base hx₀ _ _).symm
  | hmk v x =>
    rw [translate_mk]
    refine (congrArg (fun w ↦ Smash.mk w x) (complexPinch_left_coe G V z v)).trans ?_
    generalize (linePinch G).left.1 _ = r
    cases r with
    | infty => exact Smash.mk_left x
    | coe r => exact (translate_mk hx₀ (lineRefl G V) _ v x).symm

/-- The second map of the pinch of `S^{ℂ ⊕ V}` on the slice `{z} × S^V ∧ X`. -/
theorem smashLeft_complexPinch_right (z : TrivialLine G) (y : RepSuspension G V hx₀) :
    (smashLeft onePoint_smul_infty onePoint_smul_infty hx₀ (complexPinch G V).right).1
      (translate hx₀ (lineRefl G V) z y) = ((linePinch G).right.1
        (OnePoint.some (X := TrivialRep G 1) fun _ ↦ Complex.re z)).elim Smash.base
          fun r ↦ translate hx₀ (lineRefl G V) (⟨r 0, Complex.im z⟩ : ℂ) y := by
  induction y using RepSuspension.induction with
  | hbase =>
    rw [translate_base]
    refine (smashLeft _ _ _ _).2.trans ?_
    generalize (linePinch G).right.1 _ = r
    cases r with
    | infty => rfl
    | coe r => exact (translate_base hx₀ _ _).symm
  | hmk v x =>
    rw [translate_mk]
    refine (congrArg (fun w ↦ Smash.mk w x) (complexPinch_right_coe G V z v)).trans ?_
    generalize (linePinch G).right.1 _ = r
    cases r with
    | infty => exact Smash.mk_left x
    | coe r => exact (translate_mk hx₀ (lineRefl G V) _ v x).symm

variable (F F' : PointedEquivariantMap G (RepSuspension G (TrivialLine G × V) hy₀)
  (RepSuspension G (TrivialLine G × V) hz₀) Smash.base Smash.base)

/-- The sum of two maps on a slice where the first map of the pinch is constant. -/
theorem pinchAdd_translate_of_left {z : TrivialLine G} (h : (linePinch G).left.1
    (OnePoint.some (X := TrivialRep G 1) fun _ ↦ Complex.re z) = ∞) (y : RepSuspension G V hy₀) :
    (pinchAdd (complexPinch G V) OnePoint.isClosed_infty Smash.smul_base F F').1
      (translate hy₀ (lineRefl G V) z y) =
        F'.1 ((smashLeft onePoint_smul_infty onePoint_smul_infty hy₀ (complexPinch G V).right).1
          (translate hy₀ (lineRefl G V) z y)) := by
  induction y using RepSuspension.induction with
  | hbase =>
    rw [translate_base, (pinchAdd _ _ _ _ _).2, (smashLeft _ _ _ _).2, F'.2]
  | hmk v x =>
    rw [translate_mk]
    exact pinchAdd_of_left _ _ _ F F' ((complexPinch_left_coe G V z v).trans (by rw [h]; rfl)) x

/-- The sum of two maps on a slice where the second map of the pinch is constant. -/
theorem pinchAdd_translate_of_right {z : TrivialLine G} (h : (linePinch G).right.1
    (OnePoint.some (X := TrivialRep G 1) fun _ ↦ Complex.re z) = ∞) (y : RepSuspension G V hy₀) :
    (pinchAdd (complexPinch G V) OnePoint.isClosed_infty Smash.smul_base F F').1
      (translate hy₀ (lineRefl G V) z y) =
        F.1 ((smashLeft onePoint_smul_infty onePoint_smul_infty hy₀ (complexPinch G V).left).1
          (translate hy₀ (lineRefl G V) z y)) := by
  induction y using RepSuspension.induction with
  | hbase =>
    rw [translate_base, (pinchAdd _ _ _ _ _).2, (smashLeft _ _ _ _).2, F.2]
  | hmk v x =>
    rw [translate_mk]
    exact pinchAdd_of_right _ _ _ F F' ((complexPinch_right_coe G V z v).trans (by rw [h]; rfl)) x

/-- **Sums and suspended maps**: `(F + F') ∘ (id_{S^ℂ} ∧ K) = F ∘ (id ∧ K) + F' ∘ (id ∧ K)`, since
the sum is formed in the direction of `S^ℂ`. -/
theorem pinchAdd_comp_stabMap (K : PointedEquivariantMap G (RepSuspension G V hx₀)
    (RepSuspension G V hy₀) Smash.base Smash.base) :
    (pinchAdd (complexPinch G V) OnePoint.isClosed_infty Smash.smul_base F F').comp
      (stabMap (lineRefl G V) (fun _ _ ↦ rfl) K) =
        pinchAdd (complexPinch G V) OnePoint.isClosed_infty Smash.smul_base
          (F.comp (stabMap (lineRefl G V) (fun _ _ ↦ rfl) K))
          (F'.comp (stabMap (lineRefl G V) (fun _ _ ↦ rfl) K)) := by
  refine Subtype.ext (EquivariantMap.ext fun p ↦ ?_)
  obtain ⟨z, y, rfl⟩ := exists_translate_eq hx₀ (lineRefl G V) p
  refine (congrArg (pinchAdd _ OnePoint.isClosed_infty Smash.smul_base F F').1
    (stabMap_translate hx₀ hy₀ (lineRefl G V) (fun _ _ ↦ rfl) K z y)).trans ?_
  rcases (linePinch G).disj (OnePoint.some (X := TrivialRep G 1) fun _ ↦ Complex.re z) with h | h
  · rw [pinchAdd_translate_of_left F F' h, pinchAdd_translate_of_left _ _ h,
      smashLeft_complexPinch_right, smashLeft_complexPinch_right]
    refine congrArg F'.1 ?_
    generalize (linePinch G).right.1 _ = r
    cases r with
    | infty => exact (stabMap _ _ K).2.symm
    | coe r => exact (stabMap_translate hx₀ hy₀ (lineRefl G V) (fun _ _ ↦ rfl) K _ y).symm
  · rw [pinchAdd_translate_of_right F F' h, pinchAdd_translate_of_right _ _ h,
      smashLeft_complexPinch_left, smashLeft_complexPinch_left]
    refine congrArg F.1 ?_
    generalize (linePinch G).left.1 _ = r
    cases r with
    | infty => exact (stabMap _ _ K).2.symm
    | coe r => exact (stabMap_translate hx₀ hy₀ (lineRefl G V) (fun _ _ ↦ rfl) K _ y).symm

end Line

namespace StableClasses

/-- Two stable maps `X → Y`, `Y → Z` have representatives for the same representation. -/
theorem exists_common_pair (w : StableClasses hy₀ hz₀) (z : StableClasses hx₀ hy₀) :
    ∃ (M : ComplexModule G) (d : RepClasses hy₀ hz₀ M.Space) (c : RepClasses hx₀ hy₀ M.Space),
      stableClass d = w ∧ stableClass c = z := by
  obtain ⟨M, d, rfl⟩ := exists_stableClass_eq w
  obtain ⟨M', c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨N, φ, φ', hφ, hφ'⟩ := exists_common_complexModule M M'
  exact ⟨N, _, _, stableClass_stab hφ d, stableClass_stab hφ' c⟩

/-- **The composite** of the stable maps `z ∈ ω₀ᴳ(X; Y)` and `w ∈ ω₀ᴳ(Y; Z)`: it is represented by
the composite of representatives for the same representation. -/
def compose (w : StableClasses hy₀ hz₀) (z : StableClasses hx₀ hy₀) : StableClasses hx₀ hz₀ :=
  let h := (exists_common_pair w z).choose_spec
  stableClass (composeRep h.choose h.choose_spec.choose)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V]

/-- **The composite of stable maps on representatives.** -/
theorem compose_stableClass (d : RepClasses hy₀ hz₀ V) (c : RepClasses hx₀ hy₀ V) :
    compose (stableClass d) (stableClass c) =
      (stableClass (composeRep d c) : StableClasses hx₀ hz₀) := by
  have h := (exists_common_pair (stableClass d) (stableClass c)).choose_spec.choose_spec.choose_spec
  exact stableClass_composeRep_congr h.1 h.2

/-- Composition of stable maps is associative. -/
theorem compose_assoc (u : StableClasses hz₀ ht₀) (w : StableClasses hy₀ hz₀)
    (z : StableClasses hx₀ hy₀) : compose (compose u w) z = compose u (compose w z) := by
  obtain ⟨M, a, b, rfl, rfl⟩ := exists_common_pair u w
  obtain ⟨M', c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨N, φ, φ', hφ, hφ'⟩ := exists_common_complexModule M M'
  rw [← stableClass_stab hφ a, ← stableClass_stab hφ b, ← stableClass_stab hφ' c]
  generalize stab _ hφ a = a
  generalize stab _ hφ b = b
  generalize stab _ hφ' c = c
  rw [compose_stableClass, compose_stableClass, compose_stableClass, compose_stableClass]
  induction a using Quotient.inductionOn with
  | h F =>
    induction b using Quotient.inductionOn with
    | h F' =>
      induction c using Quotient.inductionOn with
      | h F'' => rfl

/-- **The induced maps are compositions**: for pointed `G`-maps `α : X' → X` and `β : Y → Y'` the
induced map `ω₀ᴳ(X; Y) → ω₀ᴳ(X'; Y')` is `z ↦ [β] ∘ z ∘ [α]`. -/
theorem map_eq_compose (α : PointedEquivariantMap G T X t₀ x₀)
    (β : PointedEquivariantMap G Y Z y₀ z₀) (z : StableClasses hx₀ hy₀) :
    (StableClasses.map α β z : StableClasses ht₀ hz₀) =
      compose (classOfMap hy₀ hz₀ β) (compose z (classOfMap ht₀ hx₀ α)) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [← stableClass_mk_repSmashMap _ _ (V := M.Space) α,
    ← stableClass_mk_repSmashMap _ _ (V := M.Space) β,
    compose_stableClass, compose_stableClass, map_stableClass_of]
  induction c using Quotient.inductionOn with
  | h F => rfl

/-- The class of the identity is a left unit. -/
theorem id_compose (z : StableClasses hx₀ hy₀) :
    compose (classOfMap hy₀ hy₀ (.id G y₀)) z = z := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [← stableClass_mk_repSmashMap _ _ (V := M.Space), compose_stableClass, repSmashMap_id]
  induction c using Quotient.inductionOn with
  | h F => rfl

/-- The class of the identity is a right unit. -/
theorem compose_id (z : StableClasses hx₀ hy₀) :
    compose z (classOfMap hx₀ hx₀ (.id G x₀)) = z := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  rw [← stableClass_mk_repSmashMap _ _ (V := M.Space), compose_stableClass, repSmashMap_id]
  induction c using Quotient.inductionOn with
  | h F => rfl

/-- Composition with the class of a map on the left is the induced map. -/
theorem classOfMap_compose (β : PointedEquivariantMap G Y Z y₀ z₀) (z : StableClasses hx₀ hy₀) :
    compose (classOfMap hy₀ hz₀ β) z = StableClasses.map (.id G x₀) β z := by
  rw [map_eq_compose (hx₀ := hx₀), compose_id]

/-- Composition with the class of a map on the right is the induced map. -/
theorem compose_classOfMap (α : PointedEquivariantMap G T X t₀ x₀) (z : StableClasses hx₀ hy₀) :
    compose z (classOfMap ht₀ hx₀ α) = StableClasses.map α (.id G y₀) z := by
  rw [map_eq_compose (hy₀ := hy₀), id_compose]

/-- Induced maps on the target and composition. -/
theorem map_compose (α : PointedEquivariantMap G T X t₀ x₀) {Z' : Type*} [TopologicalSpace Z']
    [MulAction G Z'] {z₀' : Z'} {hz₀' : ∀ g : G, g • z₀' = z₀'}
    (β : PointedEquivariantMap G Z Z' z₀ z₀') (w : StableClasses hy₀ hz₀)
    (z : StableClasses hx₀ hy₀) :
    (StableClasses.map α β (compose w z) : StableClasses ht₀ hz₀') =
      compose (hy₀ := hy₀) (StableClasses.map (.id G y₀) β w)
        (StableClasses.map α (.id G y₀) z) := by
  rw [map_eq_compose, ← classOfMap_compose, ← compose_classOfMap, compose_assoc, compose_assoc]

/-- Induced maps on the middle space and composition. -/
theorem compose_map (β : PointedEquivariantMap G Y T y₀ t₀) (w : StableClasses ht₀ hz₀)
    (z : StableClasses hx₀ hy₀) : compose w (StableClasses.map (.id G x₀) β z) =
      compose (StableClasses.map β (.id G z₀) w) z := by
  rw [← classOfMap_compose, ← compose_classOfMap, compose_assoc]

/-- **Composition is additive in the first map.** -/
theorem compose_add (w : StableClasses hy₀ hz₀) (z z' : StableClasses hx₀ hy₀) :
    compose w (z + z') = compose w z + compose w z' := by
  obtain ⟨M, c, c', rfl, rfl⟩ := exists_common₂ z z'
  obtain ⟨M', d, rfl⟩ := exists_stableClass_eq w
  obtain ⟨N, φ, φ', hφ, hφ'⟩ := exists_common_complexModule M M'
  rw [← stableClass_stab hφ c, ← stableClass_stab hφ c', ← stableClass_stab hφ' d,
    ← stableClass_toLine (stab _ hφ c), ← stableClass_toLine (stab _ hφ c'),
    ← stableClass_toLine (stab _ hφ' d)]
  generalize toLine (stab _ hφ c) = c
  generalize toLine (stab _ hφ c') = c'
  generalize toLine (stab _ hφ' d) = d
  rw [← stableClass_add, compose_stableClass, compose_stableClass, compose_stableClass,
    ← stableClass_add]
  refine congrArg stableClass ?_
  induction c using Quotient.inductionOn with
  | h F =>
    induction c' using Quotient.inductionOn with
    | h F' =>
      induction d using Quotient.inductionOn with
      | h K =>
        refine congrArg PointedEquivariantHomotopyClasses.mk (Smash.map_ext fun v x ↦ ?_)
        rcases (complexPinch G N.Space).disj v with h | h
        · exact (congrArg K.1 (pinchAdd_of_left _ _ _ F F' h x)).trans
            (pinchAdd_of_left (complexPinch G N.Space) OnePoint.isClosed_infty Smash.smul_base
              (K.comp F) (K.comp F') h x).symm
        · exact (congrArg K.1 (pinchAdd_of_right _ _ _ F F' h x)).trans
            (pinchAdd_of_right (complexPinch G N.Space) OnePoint.isClosed_infty Smash.smul_base
              (K.comp F) (K.comp F') h x).symm

/-- **Composition is additive in the second map.** The representatives are chosen for the
representation `ℂ ⊕ V`, and the first map is the suspension with `S^ℂ` of a map for `V`. -/
theorem add_compose (w w' : StableClasses hy₀ hz₀) (z : StableClasses hx₀ hy₀) :
    compose (w + w') z = compose w z + compose w' z := by
  obtain ⟨M, d, d', rfl, rfl⟩ := exists_common₂ w w'
  obtain ⟨M', c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨N, φ, φ', hφ, hφ'⟩ := exists_common_complexModule M M'
  rw [← stableClass_stab hφ d, ← stableClass_stab hφ d', ← stableClass_stab hφ' c,
    ← stableClass_toLine (stab _ hφ d), ← stableClass_toLine (stab _ hφ d'),
    ← stableClass_toLine (stab _ hφ' c)]
  generalize toLine (stab _ hφ d) = d
  generalize toLine (stab _ hφ d') = d'
  generalize stab _ hφ' c = c
  rw [← stableClass_add, compose_stableClass, compose_stableClass, compose_stableClass,
    ← stableClass_add]
  refine congrArg stableClass ?_
  induction d using Quotient.inductionOn with
  | h F =>
    induction d' using Quotient.inductionOn with
    | h F' =>
      induction c using Quotient.inductionOn with
      | h K =>
        exact congrArg PointedEquivariantHomotopyClasses.mk (pinchAdd_comp_stabMap F F' K)

/-- **Restriction to a subgroup is compatible with composition.** -/
theorem res_compose (H : Subgroup G) (w : StableClasses hy₀ hz₀) (z : StableClasses hx₀ hy₀) :
    res H (compose w z) = compose (res H w) (res H z) := by
  obtain ⟨M, d, c, rfl, rfl⟩ := exists_common_pair w z
  rw [compose_stableClass, res_stableClass, res_stableClass, res_stableClass, compose_stableClass]
  refine congrArg stableClass ?_
  induction d using Quotient.inductionOn with
  | h F =>
    induction c using Quotient.inductionOn with
    | h F' =>
      refine congrArg PointedEquivariantHomotopyClasses.mk (Subtype.ext (EquivariantMap.ext
        fun x ↦ ?_))
      obtain ⟨x, rfl⟩ : ∃ y, (toRes H hx₀ M.Space).1 y = x := ⟨_, toRes_ofRes H hx₀ x⟩
      refine (resMap_toRes H (F.comp F') x).trans ?_
      refine Eq.symm ((congrArg (resMap H F).1 (resMap_toRes H F' x)).trans ?_)
      exact resMap_toRes H F (F'.1 x)

/-- Composition as a biadditive map. -/
def composeHom : StableClasses hy₀ hz₀ →+ StableClasses hx₀ hy₀ →+ StableClasses hx₀ hz₀ :=
  AddMonoidHom.mk' (fun w ↦ AddMonoidHom.mk' (compose w) (compose_add w)) fun w w' ↦
    AddMonoidHom.ext fun z ↦ add_compose w w' z

theorem compose_zero (w : StableClasses hy₀ hz₀) :
    compose w (0 : StableClasses hx₀ hy₀) = 0 := map_zero (composeHom w)

theorem zero_compose (z : StableClasses hx₀ hy₀) :
    compose (0 : StableClasses hy₀ hz₀) z = 0 :=
  DFunLike.congr_fun (map_zero (composeHom (hx₀ := hx₀) (hy₀ := hy₀) (hz₀ := hz₀))) z

end StableClasses

end TopComb
