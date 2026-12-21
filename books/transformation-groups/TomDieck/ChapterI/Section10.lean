module

public import TopComb.TransformationGroups.OrbitCategories

/-!
# Chapter I, Section 10: orbit categories (the definitions (10.1)–(10.6))

The categories of Section 10 of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 72–74),
for a topological group `G` (the book: a compact Lie group) and a `G`-space `X`; subgroups are
closed. The `G`-map `σ(g⁻¹) : G/H → G/K`, `u H ↦ u g⁻¹ K`, for `g H g⁻¹ ⊆ K`, is
`TopComb.homogeneousMap H K g`.

* (10.1) `TopComb.OrbitCat G`, the orbit category `Or(G)`; `TopComb.OrbitCat.restrict 𝔉`, the
  full subcategory `Or(G, 𝔉)`.
* (10.2) `TopComb.OrbitOver G X`, the orbit category `Or(G, X)` over `X`, with the forgetful
  functor `TopComb.OrbitOver.forget` to `Or(G)`.
* (10.3) `TopComb.OrbitComponent G X`, the component category `π₀(G, X)`.
* (10.4) `TopComb.Transport G X`, the transport category `Tr(G, X)`, with the functor
  `TopComb.Transport.toOrbitOver` to `Or(G, X)`.
* (10.5) `TopComb.ComponentTransport G X`, the category `Tr₀(G, X)`, with the functor
  `TopComb.ComponentTransport.toOrbitComponent` to `π₀(G, X)`.
* (10.6) `TopComb.ComponentQuotient G X`, the category `Q₀(G, X)`, with the quotient functor
  `TopComb.ComponentQuotient.ofComponentTransport` from `Tr₀(G, X)`.

The theorems below are the statements made in these definitions.
-/

@[expose] public section

open CategoryTheory Set Topology MulAction TopComb

namespace TomDieck

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Definition I.(10.1)** (p. 72), the statement in it: in the orbit category `Or(G)`, the
objects `G/H` and `G/K` are isomorphic exactly when `H` and `K` are conjugate. -/
theorem definition_I_10_1 (H K : OrbitCat G) :
    Nonempty (H ≅ K) ↔ ∃ g : G, ∀ h, h ∈ H.sub ↔ g * h * g⁻¹ ∈ K.sub :=
  OrbitCat.nonempty_iso_iff H K

variable {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **Definition I.(10.2)** (pp. 72–73), the statements in it, for the orbit category
`Or(G, X)` over `X`:
* the objects `x : G/H → X` correspond to the points `x(eH)` of `X^H` (see (3.8));
* a morphism `σ : x → y` is an isomorphism exactly when `σ : G/H → G/K` is one;
* for `n H n⁻¹ ⊆ H`, `σ(n⁻¹)` is an endomorphism of `x` exactly when `n` fixes `x(eH)`; with
  `Aut_G(G/H) ≅ N H / H`, the automorphism group of `x` is the isotropy group of `x(eH)` in
  `N H / H`. -/
theorem definition_I_10_2 :
    (∀ H : Subgroup G, ∃ e : EquivariantMap G (G ⧸ H) X ≃ {a : X // ∀ h ∈ H, h • a = a},
      ∀ x, (e x : X) = x ((1 : G) : G ⧸ H)) ∧
    (∀ (x y : OrbitOver G X) (σ : x ⟶ y), IsIso σ ↔ IsIso (OrbitOver.forget.map σ)) ∧
    ∀ (x : OrbitOver G X) (n : G) (hn : ∀ h ∈ x.sub, n * h * n⁻¹ ∈ x.sub),
      x.map.comp (homogeneousMap x.sub x.sub n hn) = x.map ↔
        n • x.map ((1 : G) : G ⧸ x.sub) = x.map ((1 : G) : G ⧸ x.sub) :=
  ⟨fun H => ⟨fixedPointEquiv H, fun _ => rfl⟩, fun _ _ σ => OrbitOver.isIso_iff σ,
    OrbitOver.comp_homogeneousMap_eq_iff⟩

/-- **Definition I.(10.3)** (p. 73), the statement in it: the objects `[x] : G/H → X` of the
component category `π₀(G, X)`, the `G`-homotopy classes of `G`-maps `G/H → X`, correspond to
the pairs `(H, c)` with `c ∈ π₀(X^H)` a path component of `X^H`, through `[x] ↦ [x(eH)]`. -/
theorem definition_I_10_3 (H : Subgroup G) :
    ∃ e : EquivariantHomotopyClasses G (G ⧸ H) X ≃ ZerothHomotopy {a : X // ∀ h ∈ H, h • a = a},
      ∀ x, e (EquivariantHomotopyClasses.mk x) =
        Quotient.mk _ ⟨x ((1 : G) : G ⧸ H), (fixedPointEquiv H x).2⟩ :=
  ⟨homotopyClassesEquiv H, fun _ => rfl⟩

omit [ContinuousSMul G X] in
/-- **Definition I.(10.4)** (p. 73), the statement in it: in the transport category `Tr(G, X)`,
an endomorphism `g` of `x : G/H → X` is an automorphism exactly when `g ∈ N H`, so that the
automorphism group of `x` is `{g ∈ N H | g x(eH) = x(eH)}`. -/
theorem definition_I_10_4 {x : Transport G X} (g : x ⟶ x) :
    IsIso g ↔ g.1 ∈ Subgroup.normalizer (OrbitOver.sub x : Set G) ∧
      g.1 • (OrbitOver.map x) ((1 : G) : G ⧸ OrbitOver.sub x) =
        (OrbitOver.map x) ((1 : G) : G ⧸ OrbitOver.sub x) :=
  Transport.isIso_iff g

/-- **Definition I.(10.5)** (p. 73), the statement in it: for `x : G/H → X`, `y : G/K → X` and
`g H g⁻¹ ⊆ K`, the condition `y σ(g⁻¹) ≃ x` for a morphism of `Tr₀(G, X)` says that `g⁻¹ y(eK)`
and `x(eH)` lie in one path component of `X^H`: left translation by `g⁻¹` maps the component
`d ∋ y(eK)` of `X^K` into the component `c ∋ x(eH)` of `X^H`. -/
theorem definition_I_10_5 {H K : Subgroup G} (x : EquivariantMap G (G ⧸ H) X)
    (y : EquivariantMap G (G ⧸ K) X) (g : G) (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ K) :
    (EquivariantHomotopyClasses.precomp (homogeneousMap H K g hg)
        (EquivariantHomotopyClasses.mk y) = EquivariantHomotopyClasses.mk x ↔
      Joined (fixedPointEquiv H (y.comp (homogeneousMap H K g hg))) (fixedPointEquiv H x)) ∧
    (fixedPointEquiv H (y.comp (homogeneousMap H K g hg)) : X) = g⁻¹ • y ((1 : G) : G ⧸ K) :=
  ⟨ComponentTransport.precomp_eq_iff x y g hg,
    ComponentTransport.fixedPointEquiv_comp_homogeneousMap y g hg⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **Definition I.(10.6)** (p. 74), the statement in it: two elements `g₁`, `g₂` induce the same
homomorphism `H → K`, `h ↦ g_i h g_i⁻¹`, exactly when they differ by an element of the
centralizer `C(H)`: `g₂⁻¹ g₁ ∈ C(H)`. -/
theorem definition_I_10_6 (H : Subgroup G) (g₁ g₂ : G) :
    (∀ h ∈ H, g₁ * h * g₁⁻¹ = g₂ * h * g₂⁻¹) ↔
      g₂⁻¹ * g₁ ∈ Subgroup.centralizer (H : Set G) :=
  conj_eq_conj_iff H g₁ g₂

end TomDieck
