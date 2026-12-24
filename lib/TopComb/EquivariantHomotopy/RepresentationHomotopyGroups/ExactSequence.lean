module

public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.RelCubeClasses

/-!
# Homotopy groups indexed by representations and their exact sequence

Let `G` be a topological group, `X` a pointed `G`-space, `V` a representation of `G` and `n ≥ 0`.
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (2.11), Exercise 7 (p. 110), considers
the pointed `G`-homotopy sets

* `π^G_{n+V}(X) = [S^{n+V}, X]⁰_G` (`TopComb.RepHomotopyGroup`), and
* `π^G_{(n+1)+V}(X, A) = [I ∧ S^{n+V}, ∂I ∧ S^{n+V}; X, A]⁰_G`
  (`TopComb.RelRepHomotopyGroup`) for an invariant subset `A` which contains the base point.

This module contains the group structures on `π^G_{n+V}(X)`, `n ≥ 1`, and `π^G_{n+V}(X, A)`,
`n ≥ 2`, which are abelian for `n ≥ 2` and `n ≥ 3`, the functoriality, and the exact sequence

`… → π^G_{(n+1)+V}(A) → π^G_{(n+1)+V}(X) → π^G_{(n+1)+V}(X, A) → π^G_{n+V}(A) → π^G_{n+V}(X)`

for all `n ≥ 0` (`TopComb.mem_range_inclusion_iff`, `TopComb.mem_range_toRelative_iff`,
`TopComb.mem_range_boundary_iff`). The space `V` may be any locally compact Hausdorff space with an
action of `G`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint unitInterval TauCeti CategoryTheory
open scoped Topology.Homotopy

universe u v w

namespace TopComb

/-! ### Absolute groups -/

section Absolute

variable {G : Type*} [Group G] (V : Type*) [TopologicalSpace V] [MulAction G V] (n : ℕ)
  {X Y Z : Type*} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
  [TopologicalSpace Z] [MulAction G Z] {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- The set `π^G_{n+V}(X) = [S^{n+V}, X]⁰_G` of pointed `G`-homotopy classes, where `S^{n+V}` is the
one-point compactification of `ℝⁿ ⊕ V` and the base point `x₀` of `X` is fixed by `G`
(tom Dieck, *Transformation Groups*, p. 110, Exercise 7). -/
def RepHomotopyGroup (_ : ∀ g : G, g • x₀ = x₀) : Type _ :=
  PointedEquivariantHomotopyClasses G (AddSphere G V n) X ∞ x₀

namespace RepHomotopyGroup

variable {V n} {hx₀ : ∀ g : G, g • x₀ = x₀} {hy₀ : ∀ g : G, g • y₀ = y₀}
  {hz₀ : ∀ g : G, g • z₀ = z₀}

/-- The element of `π^G_{n+V}(X)` which is represented by a pointed `G`-map `S^{n+V} → X`. -/
def mk (f : PointedEquivariantMap G (AddSphere G V n) X ∞ x₀) : RepHomotopyGroup V n hx₀ :=
  PointedEquivariantHomotopyClasses.mk f

theorem mk_surjective : Function.Surjective
    (mk : PointedEquivariantMap G (AddSphere G V n) X ∞ x₀ → RepHomotopyGroup V n hx₀) :=
  Quotient.mk_surjective

theorem mk_eq_mk_iff {f f' : PointedEquivariantMap G (AddSphere G V n) X ∞ x₀} :
    (mk f : RepHomotopyGroup V n hx₀) = mk f' ↔ PointedEquivariantHomotopic f f' :=
  PointedEquivariantHomotopyClasses.mk_eq_mk_iff

/-- The base point of `π^G_{n+V}(X)` is the class of the constant map. -/
instance : Inhabited (RepHomotopyGroup V n hx₀) := ⟨mk (.const ∞ hx₀)⟩

theorem default_eq : (default : RepHomotopyGroup V n hx₀) = mk (.const ∞ hx₀) := rfl

variable (V n) in
/-- The map `π^G_{n+V}(X) → π^G_{n+V}(Y)` which is induced by a pointed `G`-map `X → Y`. -/
def map (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀)
    (φ : PointedEquivariantMap G X Y x₀ y₀) :
    RepHomotopyGroup V n hx₀ → RepHomotopyGroup V n hy₀ := pointedPostcomp φ

@[simp]
theorem map_mk (φ : PointedEquivariantMap G X Y x₀ y₀)
    (f : PointedEquivariantMap G (AddSphere G V n) X ∞ x₀) :
    map V n hx₀ hy₀ φ (mk f) = mk (φ.comp f) := rfl

@[simp]
theorem map_default (φ : PointedEquivariantMap G X Y x₀ y₀) :
    map V n hx₀ hy₀ φ default = default := by
  rw [default_eq, map_mk, default_eq]
  exact congrArg mk (Subtype.ext (EquivariantMap.ext fun _ ↦ φ.2))

theorem map_id (a : RepHomotopyGroup V n hx₀) : map V n hx₀ hx₀ (.id G x₀) a = a := by
  obtain ⟨f, rfl⟩ := mk_surjective a
  rfl

theorem map_map (φ : PointedEquivariantMap G X Y x₀ y₀) (ψ : PointedEquivariantMap G Y Z y₀ z₀)
    (a : RepHomotopyGroup V n hx₀) :
    map V n hy₀ hz₀ ψ (map V n hx₀ hy₀ φ a) = map V n hx₀ hz₀ (ψ.comp φ) a := by
  obtain ⟨f, rfl⟩ := mk_surjective a
  rfl

/-- Homotopic pointed `G`-maps induce the same map. -/
theorem map_eq_of_homotopic {φ φ' : PointedEquivariantMap G X Y x₀ y₀}
    (h : PointedEquivariantHomotopic φ φ') (a : RepHomotopyGroup V n hx₀) :
    map V n hx₀ hy₀ φ a = map V n hx₀ hy₀ φ' a := by
  obtain ⟨f, rfl⟩ := mk_surjective a
  obtain ⟨K, hK⟩ := h
  exact mk_eq_mk_iff.2 ⟨⟨⟨⟨fun p ↦ K (p.1, f.1 p.2),
    K.continuous.comp (continuous_fst.prodMk (f.1.continuous.comp continuous_snd))⟩,
    fun _ ↦ K.apply_zero _, fun _ ↦ K.apply_one _⟩,
    fun t g z ↦ (congrArg (fun x ↦ K (t, x)) (f.1.map_smul g z)).trans (K.map_smul t g _)⟩,
    fun t ↦ (congrArg (fun x ↦ K (t, x)) f.2).trans (hK t)⟩

variable [T2Space V] [LocallyCompactSpace V]

variable (V n hx₀) in
/-- The bijection of `π^G_{n+V}(X)` with the homotopy group `π_n(M(X))` of the space `M(X)` of
pointed `G`-maps `S^V → X`. -/
def cubeEquiv : RepHomotopyGroup V n hx₀ ≃
    HomotopyGroup (Fin n) (BasedMapSpace G (∞ : OnePoint V) x₀) (BasedMapSpace.base ∞ hx₀) :=
  cubeClassesEquiv (Equiv.refl (Fin n)) hx₀

theorem cubeEquiv_map (φ : PointedEquivariantMap G X Y x₀ y₀) (a : RepHomotopyGroup V n hx₀) :
    cubeEquiv V n hy₀ (map V n hx₀ hy₀ φ a) = HomotopyGroup.map (BasedMapSpace.postcomp ∞ φ)
      (BasedMapSpace.postcomp_base hx₀ hy₀ φ) (cubeEquiv V n hx₀ a) :=
  (map_cubeClassesEquiv _ hx₀ hy₀ φ a).symm

theorem cubeClassesEquiv_default {N : Type*} (e : N ≃ Fin n) (hx₀ : ∀ g : G, g • x₀ = x₀) :
    cubeClassesEquiv (V := V) e hx₀ (.mk (.const ∞ hx₀)) = ⟦GenLoop.const⟧ :=
  (cubeClassesEquiv_mk e hx₀ _).trans (congrArg _ (GenLoop.ext _ _ fun _ ↦
    BasedMapSpace.ext fun _ ↦ rfl))

theorem cubeEquiv_default : cubeEquiv V n hx₀ default = ⟦GenLoop.const⟧ :=
  cubeClassesEquiv_default _ hx₀

/-- **The group structure on `π^G_{n+V}(X)` for `n ≥ 1`.** The product is the addition of maps with
respect to one of the coordinates of `ℝⁿ`. -/
instance group : Group (RepHomotopyGroup V (n + 1) hx₀) := (cubeEquiv V (n + 1) hx₀).group

/-- For `n ≥ 1` the group `π^G_{n+V}(X)` is the homotopy group `π_n(M(X))`. -/
def cubeMulEquiv : RepHomotopyGroup V (n + 1) hx₀ ≃*
    HomotopyGroup (Fin (n + 1)) (BasedMapSpace G (∞ : OnePoint V) x₀)
      (BasedMapSpace.base ∞ hx₀) := (cubeEquiv V (n + 1) hx₀).mulEquiv

@[simp]
theorem cubeMulEquiv_apply (a : RepHomotopyGroup V (n + 1) hx₀) :
    cubeMulEquiv a = cubeEquiv V (n + 1) hx₀ a := rfl

/-- **The group `π^G_{n+V}(X)` is abelian for `n ≥ 2`.** -/
instance commGroup : CommGroup (RepHomotopyGroup V (n + 2) hx₀) where
  mul_comm a b := cubeMulEquiv.injective <| by rw [map_mul, map_mul, mul_comm]

/-- The neutral element is the class of the constant map. -/
theorem one_eq_default : (1 : RepHomotopyGroup V (n + 1) hx₀) = default :=
  cubeMulEquiv.injective <| by
    rw [map_one, cubeMulEquiv_apply, cubeEquiv_default]
    exact HomotopyGroup.one_def

variable (V n) in
/-- A pointed `G`-map `X → Y` induces a homomorphism `π^G_{n+V}(X) → π^G_{n+V}(Y)`, `n ≥ 1`. -/
def mapHom (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀)
    (φ : PointedEquivariantMap G X Y x₀ y₀) :
    RepHomotopyGroup V (n + 1) hx₀ →* RepHomotopyGroup V (n + 1) hy₀ :=
  MonoidHom.mk' (map V (n + 1) hx₀ hy₀ φ) fun a b ↦ cubeMulEquiv.injective <| by
    rw [map_mul, cubeMulEquiv_apply, cubeMulEquiv_apply, cubeMulEquiv_apply, cubeEquiv_map,
      cubeEquiv_map, cubeEquiv_map, ← cubeMulEquiv_apply, ← cubeMulEquiv_apply,
      ← cubeMulEquiv_apply, map_mul]
    exact (HomotopyGroup.mapHom (BasedMapSpace.postcomp ∞ φ)
      (BasedMapSpace.postcomp_base hx₀ hy₀ φ)).map_mul _ _

@[simp]
theorem mapHom_apply (φ : PointedEquivariantMap G X Y x₀ y₀)
    (a : RepHomotopyGroup V (n + 1) hx₀) :
    mapHom V n hx₀ hy₀ φ a = map V (n + 1) hx₀ hy₀ φ a := rfl

end RepHomotopyGroup

end Absolute

/-! ### Relative groups -/

section Relative

variable {G : Type v} [Group G] (V : Type w) [TopologicalSpace V] [MulAction G V] (n : ℕ)
  {X Y Z : Type u} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
  [TopologicalSpace Z] [MulAction G Z] {A : SubMulAction G X} {B : SubMulAction G Y}
  {C : SubMulAction G Z} {a₀ : A} {b₀ : B} {c₀ : C}

/-- The set `π^G_{(n+1)+V}(X, A) = [I ∧ S^{n+V}, ∂I ∧ S^{n+V}; X, A]⁰_G` of homotopy classes of
pointed `G`-maps of pairs, where `0` is the base point of the interval `I` and the base point `a₀`
of `A` is fixed by `G` (tom Dieck, *Transformation Groups*, p. 110, Exercise 7). -/
def RelRepHomotopyGroup (_ : ∀ g : G, g • a₀ = a₀) : Type _ :=
  ConeClasses (∞ : AddSphere G V n) A a₀

namespace RelRepHomotopyGroup

variable {V n} {ha₀ : ∀ g : G, g • a₀ = a₀} {hb₀ : ∀ g : G, g • b₀ = b₀}
  {hc₀ : ∀ g : G, g • c₀ = c₀}

/-- The element of `π^G_{(n+1)+V}(X, A)` which is represented by a pointed `G`-map of pairs
`(I ∧ S^{n+V}, ∂I ∧ S^{n+V}) → (X, A)`. -/
def mk (f : ConeMap (∞ : AddSphere G V n) A a₀) : RelRepHomotopyGroup V n ha₀ := ConeClasses.mk f

theorem mk_surjective : Function.Surjective
    (mk : ConeMap (∞ : AddSphere G V n) A a₀ → RelRepHomotopyGroup V n ha₀) :=
  Quotient.mk_surjective

/-- The constant map of pairs. -/
def constCone (V : Type w) [TopologicalSpace V] [MulAction G V] (n : ℕ)
    (ha₀ : ∀ g : G, g • a₀ = a₀) : ConeMap (∞ : AddSphere G V n) A a₀ :=
  ⟨.const _ a₀, fun g _ _ ↦ (fixed_coe ha₀ g).symm, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ a₀.2⟩

/-- The base point of `π^G_{(n+1)+V}(X, A)` is the class of the constant map. -/
instance : Inhabited (RelRepHomotopyGroup V n ha₀) := ⟨mk (constCone V n ha₀)⟩

theorem default_eq : (default : RelRepHomotopyGroup V n ha₀) = mk (constCone V n ha₀) := rfl

variable (V n) in
/-- The map `π^G_{(n+1)+V}(X, A) → π^G_{(n+1)+V}(Y, B)` which is induced by a pointed `G`-map of
pairs `(X, A) → (Y, B)`. -/
def map (ha₀ : ∀ g : G, g • a₀ = a₀) (hb₀ : ∀ g : G, g • b₀ = b₀)
    (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B) :
    RelRepHomotopyGroup V n ha₀ → RelRepHomotopyGroup V n hb₀ := ConeClasses.map ∞ φ hφ

theorem map_default (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B) :
    map V n ha₀ hb₀ φ hφ default = default :=
  congrArg ConeClasses.mk (Subtype.ext (ContinuousMap.ext fun _ ↦ φ.2))

theorem map_id (a : RelRepHomotopyGroup V n ha₀) :
    map V n ha₀ ha₀ (.id G (a₀ : X)) (fun _ h ↦ h) a = a := by
  obtain ⟨f, rfl⟩ := mk_surjective a
  rfl

theorem map_map (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B)
    (ψ : PointedEquivariantMap G Y Z b₀ c₀) (hψ : ∀ b ∈ B, ψ.1 b ∈ C)
    (a : RelRepHomotopyGroup V n ha₀) :
    map V n hb₀ hc₀ ψ hψ (map V n ha₀ hb₀ φ hφ a) =
      map V n ha₀ hc₀ (ψ.comp φ) (fun a ha ↦ hψ _ (hφ a ha)) a := by
  obtain ⟨f, rfl⟩ := mk_surjective a
  rfl

variable (V n) in
/-- The map `∂ : π^G_{(n+1)+V}(X, A) → π^G_{n+V}(A)`: the restriction to `1 ∧ S^{n+V}`. -/
def boundary (ha₀ : ∀ g : G, g • a₀ = a₀) :
    RelRepHomotopyGroup V n ha₀ → RepHomotopyGroup V n ha₀ := coneBoundary ∞ A a₀

theorem boundary_mk (f : ConeMap (∞ : AddSphere G V n) A a₀) :
    boundary V n ha₀ (mk f) = RepHomotopyGroup.mk f.face := rfl

/-- The boundary map is natural in the pair. -/
theorem boundary_map (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B)
    (c : RelRepHomotopyGroup V n ha₀) : boundary V n hb₀ (map V n ha₀ hb₀ φ hφ c) =
      RepHomotopyGroup.map V n ha₀ hb₀ (restrictSub φ hφ) (boundary V n ha₀ c) :=
  coneBoundary_map φ hφ c

variable [T2Space V] [LocallyCompactSpace V]

variable (V n) in
/-- The map `π^G_{(n+1)+V}(X) → π^G_{(n+1)+V}(X, A)`: composition with the quotient map
`I ∧ S^{n+V} → S^{(n+1)+V}`. -/
def ofAbsolute (ha₀ : ∀ g : G, g • a₀ = a₀) :
    RepHomotopyGroup V (n + 1) (fixed_coe ha₀) → RelRepHomotopyGroup V n ha₀ :=
  coneOfSphere V n A a₀

/-- The map from absolute to relative groups is natural in the pair. -/
theorem ofAbsolute_map (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B)
    (c : RepHomotopyGroup V (n + 1) (fixed_coe ha₀)) :
    map V n ha₀ hb₀ φ hφ (ofAbsolute V n ha₀ c) =
      ofAbsolute V n hb₀ (RepHomotopyGroup.map V (n + 1) _ _ φ c) :=
  coneOfSphere_map φ hφ c

variable (V n ha₀) in
/-- The bijection of `π^G_{(n+1)+V}(X, A)` with the relative homotopy group
`π_{n+1}(M(X), M(A))` of the spaces of pointed `G`-maps from `S^V`. -/
def cubeEquiv : RelRepHomotopyGroup V n ha₀ ≃
    RelHomotopyGroup (Fin n) (mapSpacePair V A a₀ ha₀) :=
  relCubeClassesEquiv (Equiv.refl (Fin n)) ha₀

theorem cubeEquiv_default : cubeEquiv V n ha₀ default = default := by
  rw [RelHomotopyGroup.default_eq]
  refine congrArg RelHomotopyGroup.mk (RelGenLoop.ext fun y ↦ BasedMapSpace.ext fun s ↦ ?_)
  refine (toRelCubes_apply (Equiv.refl (Fin n)) ha₀ (constCone V n ha₀) y.1 y.2 s).trans ?_
  exact (congrArg (fun k : BasedMapSpace G (∞ : OnePoint V) (a₀ : X) ↦ k.1 s)
    (RelGenLoop.const_apply (X := mapSpacePair V A a₀ ha₀) y)).symm

theorem boundary_cubeEquiv (c : RelRepHomotopyGroup V n ha₀) :
    RelHomotopyGroup.boundary (cubeEquiv V n ha₀ c) =
      RepHomotopyGroup.cubeEquiv V n ha₀ (boundary V n ha₀ c) :=
  boundary_relCubeClassesEquiv _ ha₀ c

/-- The absolute group in the numbering of the coordinates which is used for the pair
`(M(X), M(A))`. -/
theorem cubeEquiv_ofAbsolute (c : RepHomotopyGroup V (n + 1) (fixed_coe ha₀)) :
    cubeEquiv V n ha₀ (ofAbsolute V n ha₀ c) =
      RelHomotopyGroup.ofHomotopyGroup (X := mapSpacePair V A a₀ ha₀)
        (HomotopyGroup.congrEquiv (finSuccEquiv n)
          (RepHomotopyGroup.cubeEquiv V (n + 1) (fixed_coe ha₀) c)) := by
  refine (relCubeClassesEquiv_coneOfSphere ha₀ c).trans (congrArg _ ?_)
  exact (congrEquiv_cubeClassesEquiv (Equiv.refl _) (finSuccEquiv n).symm (fixed_coe ha₀) c).symm

/-- The change of the numbering of the coordinates is compatible with the products. -/
theorem congrEquiv_cubeEquiv_mul (a b : RepHomotopyGroup V (n + 2) (fixed_coe ha₀)) :
    HomotopyGroup.congrEquiv (finSuccEquiv (n + 1))
        (RepHomotopyGroup.cubeEquiv V (n + 2) (fixed_coe ha₀) (a * b)) =
      HomotopyGroup.congrEquiv (finSuccEquiv (n + 1))
          (RepHomotopyGroup.cubeEquiv V (n + 2) (fixed_coe ha₀) a) *
        HomotopyGroup.congrEquiv (finSuccEquiv (n + 1))
          (RepHomotopyGroup.cubeEquiv V (n + 2) (fixed_coe ha₀) b) := by
  rw [← RepHomotopyGroup.cubeMulEquiv_apply, map_mul, ← HomotopyGroup.congrMulEquiv_apply,
    map_mul, HomotopyGroup.congrMulEquiv_apply, HomotopyGroup.congrMulEquiv_apply,
    RepHomotopyGroup.cubeMulEquiv_apply, RepHomotopyGroup.cubeMulEquiv_apply]

/-- **The group structure on `π^G_{(n+1)+V}(X, A)` for `n ≥ 1`.** The product is the addition of
maps with respect to one of the coordinates of `ℝⁿ`. -/
instance group : Group (RelRepHomotopyGroup V (n + 1) ha₀) := (cubeEquiv V (n + 1) ha₀).group

/-- For `n ≥ 1` the group `π^G_{(n+1)+V}(X, A)` is the group `π_{n+1}(M(X), M(A))`. -/
def cubeMulEquiv : RelRepHomotopyGroup V (n + 1) ha₀ ≃*
    RelHomotopyGroup (Fin (n + 1)) (mapSpacePair V A a₀ ha₀) := (cubeEquiv V (n + 1) ha₀).mulEquiv

@[simp]
theorem cubeMulEquiv_apply (a : RelRepHomotopyGroup V (n + 1) ha₀) :
    cubeMulEquiv a = cubeEquiv V (n + 1) ha₀ a := rfl

/-- **The group `π^G_{(n+1)+V}(X, A)` is abelian for `n ≥ 2`.** -/
instance commGroup : CommGroup (RelRepHomotopyGroup V (n + 2) ha₀) where
  mul_comm a b := cubeMulEquiv.injective <| by rw [map_mul, map_mul, mul_comm]

/-- The neutral element is the class of the constant map. -/
theorem one_eq_default : (1 : RelRepHomotopyGroup V (n + 1) ha₀) = default :=
  cubeMulEquiv.injective <| by
    rw [map_one, cubeMulEquiv_apply, cubeEquiv_default, RelHomotopyGroup.one_eq_default]

variable (V n) in
/-- A pointed `G`-map of pairs induces a homomorphism of the relative groups. -/
def mapHom (ha₀ : ∀ g : G, g • a₀ = a₀) (hb₀ : ∀ g : G, g • b₀ = b₀)
    (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B) :
    RelRepHomotopyGroup V (n + 1) ha₀ →* RelRepHomotopyGroup V (n + 1) hb₀ :=
  MonoidHom.mk' (map V (n + 1) ha₀ hb₀ φ hφ) fun a b ↦ cubeMulEquiv.injective <| by
    have h : ∀ c, cubeMulEquiv (map V (n + 1) ha₀ hb₀ φ hφ c) =
        RelHomotopyGroup.map (mapSpacePairMap ha₀ hb₀ φ hφ) (cubeMulEquiv c) := fun c ↦
      (map_relCubeClassesEquiv _ ha₀ hb₀ φ hφ c).symm
    rw [map_mul, h, h, h, map_mul, RelHomotopyGroup.map_mul]

@[simp]
theorem mapHom_apply (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B)
    (a : RelRepHomotopyGroup V (n + 1) ha₀) :
    mapHom V n ha₀ hb₀ φ hφ a = map V (n + 1) ha₀ hb₀ φ hφ a := rfl

variable (V n) in
/-- The boundary map as a homomorphism `π^G_{(n+1)+V}(X, A) → π^G_{n+V}(A)`, `n ≥ 1`. -/
def boundaryHom (ha₀ : ∀ g : G, g • a₀ = a₀) :
    RelRepHomotopyGroup V (n + 1) ha₀ →* RepHomotopyGroup V (n + 1) ha₀ :=
  MonoidHom.mk' (boundary V (n + 1) ha₀) fun a b ↦
    RepHomotopyGroup.cubeMulEquiv.injective <| by
      rw [map_mul, RepHomotopyGroup.cubeMulEquiv_apply, RepHomotopyGroup.cubeMulEquiv_apply,
        RepHomotopyGroup.cubeMulEquiv_apply, ← boundary_cubeEquiv, ← boundary_cubeEquiv,
        ← boundary_cubeEquiv, ← cubeMulEquiv_apply, ← cubeMulEquiv_apply, ← cubeMulEquiv_apply,
        map_mul]
      exact RelHomotopyGroup.boundary_mul _ _

@[simp]
theorem boundaryHom_apply (a : RelRepHomotopyGroup V (n + 1) ha₀) :
    boundaryHom V n ha₀ a = boundary V (n + 1) ha₀ a := rfl

variable (V n) in
/-- The map from absolute to relative groups as a homomorphism
`π^G_{(n+1)+V}(X) → π^G_{(n+1)+V}(X, A)`, `n ≥ 1`. -/
def ofAbsoluteHom (ha₀ : ∀ g : G, g • a₀ = a₀) :
    RepHomotopyGroup V (n + 2) (fixed_coe ha₀) →* RelRepHomotopyGroup V (n + 1) ha₀ :=
  MonoidHom.mk' (ofAbsolute V (n + 1) ha₀) fun a b ↦ cubeMulEquiv.injective <| by
    rw [map_mul, cubeMulEquiv_apply, cubeMulEquiv_apply, cubeMulEquiv_apply, cubeEquiv_ofAbsolute,
      cubeEquiv_ofAbsolute, cubeEquiv_ofAbsolute]
    refine Eq.trans (congrArg (RelHomotopyGroup.ofHomotopyGroup (X := mapSpacePair V A a₀ ha₀)) ?_)
      (RelHomotopyGroup.ofHomotopyGroup_mul (X := mapSpacePair V A a₀ ha₀) _ _)
    exact congrEquiv_cubeEquiv_mul (ha₀ := ha₀) a b

@[simp]
theorem ofAbsoluteHom_apply (a : RepHomotopyGroup V (n + 2) (fixed_coe ha₀)) :
    ofAbsoluteHom V n ha₀ a = ofAbsolute V (n + 1) ha₀ a := rfl

end RelRepHomotopyGroup

/-! ### The exact sequence -/

variable [T2Space V] [LocallyCompactSpace V]

/-- **Exactness at `π^G_{(n+1)+V}(X)`**: an element comes from `π^G_{(n+1)+V}(A)` if and only if its
image in `π^G_{(n+1)+V}(X, A)` is the base point. -/
theorem mem_range_inclusion_iff (ha₀ : ∀ g : G, g • a₀ = a₀)
    (a : RepHomotopyGroup V (n + 1) (fixed_coe ha₀)) :
    a ∈ range (RepHomotopyGroup.map V (n + 1) ha₀ (fixed_coe ha₀) (subInclusion A a₀)) ↔
      RelRepHomotopyGroup.ofAbsolute V n ha₀ a = default := by
  let e := (finSuccEquiv n).symm
  have h := RelHomotopyGroup.mem_range_homotopyGroupMap_iff (N := Fin n)
    (X := mapSpacePair V A a₀ ha₀) (a := cubeClassesEquiv e (fixed_coe ha₀) a)
  rw [← (RelRepHomotopyGroup.cubeEquiv V n ha₀).injective.eq_iff,
    RelRepHomotopyGroup.cubeEquiv_default]
  refine Iff.trans ?_ (h.trans (Eq.congr_left (relCubeClassesEquiv_coneOfSphere ha₀ a).symm))
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨cubeClassesEquiv e ha₀ b, map_cubeClassesEquiv e ha₀ (fixed_coe ha₀) _ b⟩
  · rintro ⟨c, hc⟩
    refine ⟨(cubeClassesEquiv e ha₀).symm c, (cubeClassesEquiv e (fixed_coe ha₀)).injective ?_⟩
    refine (map_cubeClassesEquiv e ha₀ (fixed_coe ha₀) (subInclusion A a₀) _).symm.trans ?_
    exact (congrArg _ ((cubeClassesEquiv e ha₀).apply_symm_apply c)).trans hc

/-- **Exactness at `π^G_{(n+1)+V}(X, A)`**: an element comes from `π^G_{(n+1)+V}(X)` if and only if
its boundary in `π^G_{n+V}(A)` is the base point. -/
theorem mem_range_toRelative_iff (ha₀ : ∀ g : G, g • a₀ = a₀) (c : RelRepHomotopyGroup V n ha₀) :
    c ∈ range (RelRepHomotopyGroup.ofAbsolute V n ha₀) ↔
      RelRepHomotopyGroup.boundary V n ha₀ c = default := by
  let e := (finSuccEquiv n).symm
  have h := RelHomotopyGroup.mem_range_ofHomotopyGroup_iff (N := Fin n)
    (X := mapSpacePair V A a₀ ha₀) (a := RelRepHomotopyGroup.cubeEquiv V n ha₀ c)
  rw [RelRepHomotopyGroup.boundary_cubeEquiv] at h
  rw [← (RepHomotopyGroup.cubeEquiv V n ha₀).injective.eq_iff, RepHomotopyGroup.cubeEquiv_default]
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨cubeClassesEquiv e (fixed_coe ha₀) b, (relCubeClassesEquiv_coneOfSphere ha₀ b).symm⟩
  · rintro ⟨b, hb⟩
    refine ⟨(cubeClassesEquiv e (fixed_coe ha₀)).symm b,
      (RelRepHomotopyGroup.cubeEquiv V n ha₀).injective ?_⟩
    refine (relCubeClassesEquiv_coneOfSphere ha₀ _).trans ?_
    exact (congrArg (RelHomotopyGroup.ofHomotopyGroup (X := mapSpacePair V A a₀ ha₀))
      ((cubeClassesEquiv e (fixed_coe ha₀)).apply_symm_apply b)).trans hb

/-- **Exactness at `π^G_{n+V}(A)`**: an element is a boundary if and only if its image in
`π^G_{n+V}(X)` is the base point. -/
theorem mem_range_boundary_iff (ha₀ : ∀ g : G, g • a₀ = a₀) (b : RepHomotopyGroup V n ha₀) :
    b ∈ range (RelRepHomotopyGroup.boundary V n ha₀) ↔
      RepHomotopyGroup.map V n ha₀ (fixed_coe ha₀) (subInclusion A a₀) b = default := by
  have h := RelHomotopyGroup.mem_range_boundary_iff (N := Fin n)
    (X := mapSpacePair V A a₀ ha₀) (b := RepHomotopyGroup.cubeEquiv V n ha₀ b)
  rw [← (RepHomotopyGroup.cubeEquiv V n (fixed_coe ha₀)).injective.eq_iff,
    RepHomotopyGroup.cubeEquiv_default, RepHomotopyGroup.cubeEquiv_map]
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, RelRepHomotopyGroup.boundary_cubeEquiv c⟩
  · rintro ⟨c, hc⟩
    refine ⟨(RelRepHomotopyGroup.cubeEquiv V n ha₀).symm c,
      (RepHomotopyGroup.cubeEquiv V n ha₀).injective ?_⟩
    rw [← RelRepHomotopyGroup.boundary_cubeEquiv, Equiv.apply_symm_apply]
    exact hc

end Relative

end TopComb
