module

public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.IsotropyStrata
public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.Products
public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.RepresentationExcision
public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.SquareSequence

/-!
# Chapter II, Section 2: homotopy groups of maps and homotopy groups indexed by representations

T. tom Dieck, *Transformation Groups*, Section II.2:

* the group structure of the sets `π_q(h, b)` of (2.2) and the exact homotopy sequence of a map
  `h : B → Y` (p. 105);
* (2.11), Exercise 6 (p. 110): `G`-homotopy equivalences are detected on the fixed point sets, for
  spaces with numerable isotropy strata;
* (2.11), Exercise 7 (p. 110): the sets `π^G_{i+V}(X)` and `π^G_{i+V}(X, A)`, their group
  structures and their exact sequence;
* (2.11), Exercise 8 (p. 111): equivariant excision for these sets.

The set `π^G_{n+V}(X) = [S^{n+V}, X]⁰_G` is `TopComb.RepHomotopyGroup V n`, and the set
`π^G_{(n+1)+V}(X, A) = [I ∧ S^{n+V}, ∂I ∧ S^{n+V}; X, A]⁰_G` is `TopComb.RelRepHomotopyGroup V n`.
The sphere `S^{n+V}` is the one-point compactification of `ℝⁿ ⊕ V`, where `G` acts trivially on
`ℝⁿ`, and a map on `I ∧ S` is given as a map on `I × S`. The base point of `I` is `0`. In the
statements of Exercise 7 the space `V` is any locally compact Hausdorff space with an action of `G`;
the additive structure of a representation is not used.
-/

public section

noncomputable section

open Set Topology unitInterval OnePoint Module TopComb
open scoped Topology.Homotopy

namespace TomDieck

/-! ### The sets `π_q(h, b)` -/

section Maps

variable {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y] {h : C(B, Y)} {b : B}

/-- **II §2, p. 105**: the set `π_q(h, b)`, `q = n + 1`, of homotopy classes of the diagrams (2.2)
is the relative homotopy group of the mapping cylinder of `h` and the copy of `B` in it. The class
of a map `p : (Dᵠ, S^{q-1}) → (Z_h, B)` corresponds to the class of the diagram which consists of
the restriction `S^{q-1} → B` of `p` and of the composition of `p` with the projection
`Z_h → Y`. -/
theorem unnumbered_II_2_p105_mappingCylinder (n : ℕ) :
    ∃ e : MapHomotopyGroup (Fin n) h b ≃ SquareHomotopySet h b (n + 1),
      (∀ p, e (TauCeti.RelHomotopyGroup.mk p) = squareClassOfLoop p) ∧ e default = default :=
  ⟨mapSquareEquiv h b n, mapSquareEquiv_mk, mapSquareEquiv_default⟩

/-- **II §2, p. 105**: the exact homotopy sequence
`… → π_q(B, b) → π_q(Y, h b) → π_q(h, b) → π_{q-1}(B, b) → π_{q-1}(Y, h b)` of a map `h : B → Y`,
for `q = n + 1 ≥ 1`. -/
theorem unnumbered_II_2_p105_exact (n : ℕ) :
    (∀ c : HomotopyGroup (Fin (n + 1)) Y (h b),
      c ∈ range (HomotopyGroup.map (x := b) h rfl) ↔ squareOfTarget h b n c = default) ∧
    (∀ c : SquareHomotopySet h b (n + 1),
      c ∈ range (squareOfTarget h b n) ↔ squareToSource h b n c = ⟦GenLoop.const⟧) ∧
    ∀ a : HomotopyGroup (Fin n) B b, a ∈ range (squareToSource h b n) ↔
      HomotopyGroup.map h rfl a = (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) Y (h b)) :=
  ⟨mem_range_map_iff_squareOfTarget, mem_range_squareOfTarget_iff, mem_range_squareToSource_iff⟩

/-- **II §2, p. 105**: the maps of the exact homotopy sequence. The map `π_q(Y, h b) → π_q(h, b)`
sends the class of `γ : (Iᵠ, ∂Iᵠ) → (Y, h b)` to the class of the diagram `(b, γ)`. Each element of
`π_q(h, b)` is represented by a diagram `(a, c)` for which `a` is constant on all faces of the cube
except one, and `π_q(h, b) → π_{q-1}(B, b)` sends its class to the class of the restriction of `a`
to this face. -/
theorem unnumbered_II_2_p105_maps (n : ℕ) :
    (∀ γ : Ω^ (Fin (n + 1)) Y (h b),
      squareOfTarget h b n ⟦γ⟧ = Quotient.mk _ (squareOfLoop γ)) ∧
    (∀ c : SquareHomotopySet h b (n + 1), ∃ s : PointedSquare h b (n + 1), Quotient.mk _ s = c ∧
      ∀ x : CubeDisk.boundary (n + 1), x.1 ∈ CubeDisk.openBox n → s.1.1 x = b) ∧
    ∀ (s : PointedSquare h b (n + 1))
      (hs : ∀ x : CubeDisk.boundary (n + 1), x.1 ∈ CubeDisk.openBox n → s.1.1 x = b),
      squareToSource h b n (Quotient.mk _ s) = ⟦faceOfSquare s hs⟧ :=
  ⟨squareOfTarget_mk, exists_square_openBox, squareToSource_mk⟩

/-- **II §2, p. 105**: `π_q(h, b)` is a group for `q ≥ 2`, with the class of the constant diagram as
neutral element, and the maps `π_q(Y, h b) → π_q(h, b) → π_{q-1}(B, b)` are homomorphisms. -/
theorem unnumbered_II_2_p105_group (n : ℕ) :
    (1 : SquareHomotopySet h b (n + 2)) = default ∧
    (∀ c c' : HomotopyGroup (Fin (n + 2)) Y (h b), squareOfTarget h b (n + 1) (c * c') =
      squareOfTarget h b (n + 1) c * squareOfTarget h b (n + 1) c') ∧
    ∀ c c' : SquareHomotopySet h b (n + 2), squareToSource h b (n + 1) (c * c') =
      squareToSource h b (n + 1) c * squareToSource h b (n + 1) c' := by
  refine ⟨SquareHomotopySet.one_eq_default, fun c c' ↦ ?_, (squareToSourceHom h b n).map_mul⟩
  rw [← squareOfTargetHom_apply, map_mul, squareOfTargetHom_apply, squareOfTargetHom_apply]

/-- **II §2, p. 105**: `π_q(h, b)` is an abelian group for `q ≥ 3`. -/
theorem unnumbered_II_2_p105_comm (n : ℕ) (c c' : SquareHomotopySet h b (n + 3)) :
    c * c' = c' * c := mul_comm c c'

end Maps

universe u v w

/-! ### Exercise 6 -/

/-- **Exercise II(2.11), 6** (p. 110). Let `G` be a compact group, let `X` and `Y` be Hausdorff
`G`-spaces with finitely many orbit types, and let `f : X → Y` be a `G`-map such that
`f^H : X^H → Y^H` is an ordinary homotopy equivalence for all closed subgroups `H` of `G`. Suppose
that for the isotropy groups `H` of `X` the space `X_H` of points with isotropy group `H` is a
numerable free `NH/H`-space and that `G (X^H ∖ X_H) ⊆ G X^H` is a `G`-cofibration, and suppose the
same for `Y`. Then `f` is a `G`-homotopy equivalence. -/
theorem exercise_II_2_11_6 {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {X : Type u} {Y : Type v} [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
    (hX : (range (orbitTypeOf G : X → OrbitType G)).Finite)
    (hY : (range (orbitTypeOf G : Y → OrbitType G)).Finite)
    (hXfree : ∀ H ∈ range (MulAction.stabilizer G : X → Subgroup G),
      MilnorJoin.IsNumerablePrincipal (NormalizerQuotient H) (exactIsotropy H X))
    (hYfree : ∀ H ∈ range (MulAction.stabilizer G : Y → Subgroup G),
      MilnorJoin.IsNumerablePrincipal (NormalizerQuotient H) (exactIsotropy H Y))
    (hXcof : ∀ H ∈ range (MulAction.stabilizer G : X → Subgroup G),
      IsGCofibration G (largerSaturation H X))
    (hYcof : ∀ H ∈ range (MulAction.stabilizer G : Y → Subgroup G),
      IsGCofibration G (largerSaturation H Y)) (f : GMap G X Y)
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) →
      ∃ e : ContinuousMap.HomotopyEquiv (MulAction.fixedPoints H X) (MulAction.fixedPoints H Y),
        e.toFun = fixedSetMap f.1 f.2 H) :
    ∃ q : GMap G Y X, IsGHomotopic G (q.1.comp f.1) (ContinuousMap.id X) ∧
      IsGHomotopic G (f.1.comp q.1) (ContinuousMap.id Y) :=
  HasNumerableStrata.exists_gHomotopyInverse
    ⟨hX, fun x ↦ hXfree _ ⟨x, rfl⟩, fun x ↦ hXcof _ ⟨x, rfl⟩⟩
    ⟨hY, fun y ↦ hYfree _ ⟨y, rfl⟩, fun y ↦ hYcof _ ⟨y, rfl⟩⟩ f hf

/-! ### Exercise 7 -/

section Exercise7

variable {G : Type v} [Group G] {V : Type w} [TopologicalSpace V] [MulAction G V]
  {X Y Z : Type u} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
  [TopologicalSpace Z] [MulAction G Z]

/-- **Exercise II(2.11), 7** (p. 110), the definitions: the elements of `π^G_{n+V}(X)`, `n ≥ 0`, are
the pointed `G`-homotopy classes of pointed `G`-maps `S^{n+V} → X`, and the elements of
`π^G_{(n+1)+V}(X, A)` are the classes of the maps of pairs
`(I ∧ S^{n+V}, ∂I ∧ S^{n+V}) → (X, A)` under homotopies through such maps. -/
theorem exercise_II_2_11_7_sets (n : ℕ) {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) {A : SubMulAction G X}
    {a₀ : A} (ha₀ : ∀ g : G, g • a₀ = a₀) :
    Function.Surjective (RepHomotopyGroup.mk (V := V) (n := n) (hx₀ := hx₀)) ∧
    (∀ f f' : PointedEquivariantMap G (AddSphere G V n) X ∞ x₀,
      (RepHomotopyGroup.mk f : RepHomotopyGroup V n hx₀) = .mk f' ↔
        PointedEquivariantHomotopic f f') ∧
    Function.Surjective (RelRepHomotopyGroup.mk (V := V) (n := n) (ha₀ := ha₀)) ∧
    ∀ f f' : ConeMap (∞ : AddSphere G V n) A a₀,
      (RelRepHomotopyGroup.mk f : RelRepHomotopyGroup V n ha₀) = .mk f' ↔
        f.1.HomotopicWith f'.1 (IsConeMap G ∞ A a₀) :=
  ⟨RepHomotopyGroup.mk_surjective, fun _ _ ↦ RepHomotopyGroup.mk_eq_mk_iff,
    RelRepHomotopyGroup.mk_surjective, fun _ _ ↦ ConeClasses.mk_eq_mk_iff⟩

/-- **Exercise II(2.11), 7** (p. 110), functoriality. A pointed `G`-map `φ : X → Y` induces maps
`π^G_{n+V}(X) → π^G_{n+V}(Y)`, and a pointed `G`-map of pairs induces maps of the relative sets.
This is compatible with identities and compositions, and homotopic pointed `G`-maps induce the same
map. -/
theorem exercise_II_2_11_7_functorial (n : ℕ) {A : SubMulAction G X} {B : SubMulAction G Y}
    {C : SubMulAction G Z} {a₀ : A} {b₀ : B} {c₀ : C} (ha₀ : ∀ g : G, g • a₀ = a₀)
    (hb₀ : ∀ g : G, g • b₀ = b₀) (hc₀ : ∀ g : G, g • c₀ = c₀)
    (φ φ' : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B)
    (ψ : PointedEquivariantMap G Y Z b₀ c₀) (hψ : ∀ b ∈ B, ψ.1 b ∈ C) :
    (∀ c, RepHomotopyGroup.map V n (fixed_coe ha₀) (fixed_coe ha₀) (.id G (a₀ : X)) c = c) ∧
    (∀ c, RepHomotopyGroup.map V n (fixed_coe hb₀) (fixed_coe hc₀) ψ
        (RepHomotopyGroup.map V n (fixed_coe ha₀) (fixed_coe hb₀) φ c) =
      RepHomotopyGroup.map V n (fixed_coe ha₀) (fixed_coe hc₀) (ψ.comp φ) c) ∧
    (PointedEquivariantHomotopic φ φ' →
      ∀ c, RepHomotopyGroup.map V n (fixed_coe ha₀) (fixed_coe hb₀) φ c =
        RepHomotopyGroup.map V n (fixed_coe ha₀) (fixed_coe hb₀) φ' c) ∧
    (∀ c, RelRepHomotopyGroup.map V n ha₀ ha₀ (.id G (a₀ : X)) (fun _ h ↦ h) c = c) ∧
    ∀ c, RelRepHomotopyGroup.map V n hb₀ hc₀ ψ hψ (RelRepHomotopyGroup.map V n ha₀ hb₀ φ hφ c) =
      RelRepHomotopyGroup.map V n ha₀ hc₀ (ψ.comp φ) (fun a ha ↦ hψ _ (hφ a ha)) c :=
  ⟨RepHomotopyGroup.map_id, RepHomotopyGroup.map_map φ ψ, fun h ↦
    RepHomotopyGroup.map_eq_of_homotopic h, RelRepHomotopyGroup.map_id,
    RelRepHomotopyGroup.map_map φ hφ ψ hψ⟩

variable [T2Space V] [LocallyCompactSpace V]

/-- **Exercise II(2.11), 7** (p. 110), the group structure of `π^G_{i+V}(X)` for `i = n + 1 ≥ 1`.
The neutral element is the class of the constant map. For each coordinate `j` of `ℝⁱ` the product of
the classes of `f` and `f'` is represented by the map which is `f'` on the half `x_j ≤ 1/2` and `f`
on the half `x_j ≥ 1/2` of the cube `Iⁱ`, at double speed; here `[x, s]` is the point of `S^{i+V}`
with the coordinates `x ∈ Iⁱ` and `s ∈ S^V`. -/
theorem exercise_II_2_11_7_group (n : ℕ) {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) :
    (1 : RepHomotopyGroup V (n + 1) hx₀) = .mk (.const ∞ hx₀) ∧
    ∀ (j : Fin (n + 1)) (f f' : PointedEquivariantMap G (AddSphere G V (n + 1)) X ∞ x₀),
      ∃ k : PointedEquivariantMap G (AddSphere G V (n + 1)) X ∞ x₀,
        (∀ x s, k.1 (cubeSphere G x s) = if (x j : ℝ) ≤ 1 / 2
          then f'.1 (cubeSphere G (Function.update x j (projIcc 0 1 zero_le_one (2 * x j))) s)
          else f.1
            (cubeSphere G (Function.update x j (projIcc 0 1 zero_le_one (2 * x j - 1))) s)) ∧
        (.mk f * .mk f' : RepHomotopyGroup V (n + 1) hx₀) = .mk k :=
  ⟨RepHomotopyGroup.one_eq_default, RepHomotopyGroup.mk_mul_mk⟩

/-- **Exercise II(2.11), 7** (p. 110): the group `π^G_{i+V}(X)` is abelian for `i ≥ 2`. -/
theorem exercise_II_2_11_7_comm (n : ℕ) {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (c c' : RepHomotopyGroup V (n + 2) hx₀) : c * c' = c' * c := mul_comm c c'

/-- **Exercise II(2.11), 7** (p. 110), the group structure of `π^G_{i+V}(X, A)` for
`i = n + 2 ≥ 2`. The neutral element is the class of the constant map, and the product is the
addition of maps with respect to any coordinate `j` of `ℝ^{i-1}`. -/
theorem exercise_II_2_11_7_relGroup (n : ℕ) {A : SubMulAction G X} {a₀ : A}
    (ha₀ : ∀ g : G, g • a₀ = a₀) :
    (1 : RelRepHomotopyGroup V (n + 1) ha₀) = .mk (RelRepHomotopyGroup.constCone V (n + 1) ha₀) ∧
    ∀ (j : Fin (n + 1)) (f f' : ConeMap (∞ : AddSphere G V (n + 1)) A a₀),
      ∃ k : ConeMap (∞ : AddSphere G V (n + 1)) A a₀,
        (∀ t x s, k.1 (t, cubeSphere G x s) = if (x j : ℝ) ≤ 1 / 2
          then f'.1
            (t, cubeSphere G (Function.update x j (projIcc 0 1 zero_le_one (2 * x j))) s)
          else f.1
            (t, cubeSphere G (Function.update x j (projIcc 0 1 zero_le_one (2 * x j - 1))) s)) ∧
        (.mk f * .mk f' : RelRepHomotopyGroup V (n + 1) ha₀) = .mk k :=
  ⟨RelRepHomotopyGroup.one_eq_default, RelRepHomotopyGroup.mk_mul_mk⟩

/-- **Exercise II(2.11), 7** (p. 110): the group `π^G_{i+V}(X, A)` is abelian for `i ≥ 3`. -/
theorem exercise_II_2_11_7_relComm (n : ℕ) {A : SubMulAction G X} {a₀ : A}
    (ha₀ : ∀ g : G, g • a₀ = a₀) (c c' : RelRepHomotopyGroup V (n + 2) ha₀) :
    c * c' = c' * c := mul_comm c c'

/-- **Exercise II(2.11), 7** (p. 110): the induced maps are homomorphisms, for the absolute groups
`π^G_{i+V}(X)`, `i ≥ 1`, and for the relative groups `π^G_{i+V}(X, A)`, `i ≥ 2`. -/
theorem exercise_II_2_11_7_map_mul (n : ℕ) {A : SubMulAction G X} {B : SubMulAction G Y} {a₀ : A}
    {b₀ : B} (ha₀ : ∀ g : G, g • a₀ = a₀) (hb₀ : ∀ g : G, g • b₀ = b₀)
    (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B) :
    (∀ c c', RepHomotopyGroup.map V (n + 1) (fixed_coe ha₀) (fixed_coe hb₀) φ (c * c') =
      RepHomotopyGroup.map V (n + 1) (fixed_coe ha₀) (fixed_coe hb₀) φ c *
        RepHomotopyGroup.map V (n + 1) (fixed_coe ha₀) (fixed_coe hb₀) φ c') ∧
    ∀ c c', RelRepHomotopyGroup.map V (n + 1) ha₀ hb₀ φ hφ (c * c') =
      RelRepHomotopyGroup.map V (n + 1) ha₀ hb₀ φ hφ c *
        RelRepHomotopyGroup.map V (n + 1) ha₀ hb₀ φ hφ c' :=
  ⟨(RepHomotopyGroup.mapHom V n _ _ φ).map_mul,
    (RelRepHomotopyGroup.mapHom V n ha₀ hb₀ φ hφ).map_mul⟩

/-- **Exercise II(2.11), 7** (p. 110), the exact sequence
`π^G_V(X) ← π^G_V(A) ← π^G_{1+V}(X, A) ← π^G_{1+V}(X) ← π^G_{1+V}(A) ← …`: exactness at
`π^G_{n+V}(A)`, `π^G_{(n+1)+V}(X, A)` and `π^G_{(n+1)+V}(X)` for all `n ≥ 0`. -/
theorem exercise_II_2_11_7_exact (n : ℕ) {A : SubMulAction G X} {a₀ : A}
    (ha₀ : ∀ g : G, g • a₀ = a₀) :
    (∀ c : RepHomotopyGroup V n ha₀, c ∈ range (RelRepHomotopyGroup.boundary V n ha₀) ↔
      RepHomotopyGroup.map V n ha₀ (fixed_coe ha₀) (subInclusion A a₀) c = default) ∧
    (∀ c : RelRepHomotopyGroup V n ha₀, c ∈ range (RelRepHomotopyGroup.ofAbsolute V n ha₀) ↔
      RelRepHomotopyGroup.boundary V n ha₀ c = default) ∧
    ∀ c : RepHomotopyGroup V (n + 1) (fixed_coe ha₀),
      c ∈ range (RepHomotopyGroup.map V (n + 1) ha₀ (fixed_coe ha₀) (subInclusion A a₀)) ↔
        RelRepHomotopyGroup.ofAbsolute V n ha₀ c = default :=
  ⟨mem_range_boundary_iff V n ha₀, mem_range_toRelative_iff V n ha₀,
    mem_range_inclusion_iff V n ha₀⟩

/-- **Exercise II(2.11), 7** (p. 110): the maps `π^G_{i+V}(X) → π^G_{i+V}(X, A) → π^G_{(i-1)+V}(A)`
of the exact sequence are homomorphisms for `i ≥ 2`. -/
theorem exercise_II_2_11_7_homomorphisms (n : ℕ) {A : SubMulAction G X} {a₀ : A}
    (ha₀ : ∀ g : G, g • a₀ = a₀) :
    (∀ c c', RelRepHomotopyGroup.ofAbsolute V (n + 1) ha₀ (c * c') =
      RelRepHomotopyGroup.ofAbsolute V (n + 1) ha₀ c *
        RelRepHomotopyGroup.ofAbsolute V (n + 1) ha₀ c') ∧
    ∀ c c', RelRepHomotopyGroup.boundary V (n + 1) ha₀ (c * c') =
      RelRepHomotopyGroup.boundary V (n + 1) ha₀ c *
        RelRepHomotopyGroup.boundary V (n + 1) ha₀ c' :=
  ⟨(RelRepHomotopyGroup.ofAbsoluteHom V n ha₀).map_mul,
    (RelRepHomotopyGroup.boundaryHom V n ha₀).map_mul⟩

/-- **Exercise II(2.11), 7** (p. 110): the exact sequence is natural for pointed `G`-maps of
pairs. -/
theorem exercise_II_2_11_7_natural (n : ℕ) {A : SubMulAction G X} {B : SubMulAction G Y} {a₀ : A}
    {b₀ : B} (ha₀ : ∀ g : G, g • a₀ = a₀) (hb₀ : ∀ g : G, g • b₀ = b₀)
    (φ : PointedEquivariantMap G X Y a₀ b₀) (hφ : ∀ a ∈ A, φ.1 a ∈ B) :
    (∀ c, RelRepHomotopyGroup.boundary V n hb₀ (RelRepHomotopyGroup.map V n ha₀ hb₀ φ hφ c) =
      RepHomotopyGroup.map V n ha₀ hb₀ (restrictSub φ hφ)
        (RelRepHomotopyGroup.boundary V n ha₀ c)) ∧
    ∀ c, RelRepHomotopyGroup.map V n ha₀ hb₀ φ hφ (RelRepHomotopyGroup.ofAbsolute V n ha₀ c) =
      RelRepHomotopyGroup.ofAbsolute V n hb₀
        (RepHomotopyGroup.map V (n + 1) (fixed_coe ha₀) (fixed_coe hb₀) φ c) :=
  ⟨RelRepHomotopyGroup.boundary_map φ hφ, RelRepHomotopyGroup.ofAbsolute_map φ hφ⟩

end Exercise7

/-! ### Exercise 8 -/

section Exercise8

variable {G : Type v} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V]
  [SMulCommClass G ℝ V] [FiniteDimensional ℝ V] [ContinuousConstSMul G V] (n : ℕ)
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {K : GCWComplex G (univ : Set X)} {X₁ X₂ : SubMulAction G X} (h₁ : K.IsSubcomplex X₁ ∅)
  (h₂ : K.IsSubcomplex X₂ ∅) (hcov : (X₁ : Set X) ∪ X₂ = univ) {a₀ : X}
  (ha₀ : ∀ g : G, g • a₀ = a₀) (ha₁ : a₀ ∈ X₁) (ha₂ : a₀ ∈ X₂) {p q : Subgroup G → ℕ}
  (hp : ∀ H, FixedPairVanishes (X₁ : Set X) (X₁ ∩ X₂) H (p H))
  (hq : ∀ H, FixedPairVanishes (X₂ : Set X) (X₁ ∩ X₂) H (q H))
include h₁ h₂ hcov hp hq

/-- **Exercise II(2.11), 8** (p. 111), the first statement. Let `G` be a finite group, let the
`G`-complex `X` be the union of the subcomplexes `X₁` and `X₂`, and let `X₀ = X₁ ∩ X₂`. Suppose that
`π_i(X₁^H, X₀^H) = 0` for `0 < i < p_H` and `π_i(X₂^H, X₀^H) = 0` for `0 < i < q_H`, for all
subgroups `H`. Let `W = (n + 1) + V` with `dim W^H < p_H + q_H - 2` for all `H`. Then
`i_W : π^G_W(X₂, X₀) → π^G_W(X, X₁)` is bijective. -/
theorem exercise_II_2_11_8_bijective
    (hV : ∀ H : Subgroup G,
      finrank ℝ (repFixed (TrivialRep G (n + 1) × V) H) + 2 < p H + q H) :
    Function.Bijective (RelRepHomotopyGroup.excision V n ha₀ ha₁ ha₂) := by
  refine RelRepHomotopyGroup.bijective_excision V n (h₁.relInter h₂)
    ((h₂.relInter h₁).copy rfl (inter_comm _ _)) hcov ha₀ ha₁ ha₂ hp hq fun H ↦ ?_
  have h := hV H
  rw [finrank_repFixed_trivialRep_prod] at h
  omega

/-- **Exercise II(2.11), 8** (p. 111), the second statement. In the situation of the first statement
let `W = n + V` with `dim W^H < p_H + q_H - 2` for all subgroups `H`; for `n = 0` this is any
representation `V`. Then `i_{1+W} : π^G_{1+W}(X₂, X₀) → π^G_{1+W}(X, X₁)` is surjective. -/
theorem exercise_II_2_11_8_surjective
    (hV : ∀ H : Subgroup G, finrank ℝ (repFixed (TrivialRep G n × V) H) + 2 < p H + q H) :
    Function.Surjective (RelRepHomotopyGroup.excision V n ha₀ ha₁ ha₂) := by
  refine RelRepHomotopyGroup.surjective_excision V n (h₁.relInter h₂)
    ((h₂.relInter h₁).copy rfl (inter_comm _ _)) hcov ha₀ ha₁ ha₂ hp hq fun H ↦ ?_
  have h := hV H
  rwa [finrank_repFixed_trivialRep_prod] at h

end Exercise8

end TomDieck
