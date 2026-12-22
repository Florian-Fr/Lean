module

public import Mathlib.RepresentationTheory.Coinduced
public import TopComb.TransformationGroups.InductionAdjunction
public import TopComb.TransformationGroups.InductionFormulas
public import TopComb.TransformationGroups.Coinduction
public import TopComb.TransformationGroups.MultiplicativePushforward
public import TopComb.TransformationGroups.PointedInduction

/-!
# Chapter I, Section 4: functorial properties

Statements of Section 4 of Chapter I of T. tom Dieck, *Transformation Groups* (pp. 32–36). For a
subgroup `H` of a topological group `G` and an `H`-space `X`, the induced `G`-space
`G ×_H X = ind_H^G X` (4.2) is `TopComb.TwistedProduct H X`, the quotient of `G × X` by
`(g h, x) ∼ (g, h x)`, with class `[g, x]` written `TopComb.TwistedProduct.mk g x` and `G` acting
by `g' [g, x] = [g' g, x]`. The restriction `res_H^G Y` (4.1) of a `G`-space `Y` is `Y` with the
action of the subgroup `H`, and `Top_G(X, Y)` is `EquivariantMap G X Y`. The set `[X, Y]_G` of
`G`-homotopy classes is `EquivariantHomotopyClasses G X Y`.

Pointed `G`-spaces (p. 34) are `G`-spaces `X` with a base point `x₀` fixed by `G`; pointed `G`-maps
are `PointedEquivariantMap G X Y x₀ y₀` and the set `[X, Y]^G_0` of pointed `G`-homotopy classes is
`PointedEquivariantHomotopyClasses G X Y x₀ y₀`. The smash product `X ∧ Y` is `TopComb.Smash`, the
space `Z₊` is `TopComb.AddBasepoint Z = Z ⊕ Unit`, and `G₊ ∧_H X` is `TopComb.PointedInduced x₀`,
the induced space `G ×_H X` with `G ×_H {x₀}` collapsed to the base point.
-/

@[expose] public section

open Set Topology MulAction TopComb TopComb.TwistedProduct

namespace TomDieck

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}

/-- **Proposition I.(4.3)** (p. 32). For an `H`-space `X` and a `G`-space `Y` there is a canonical
bijection `Top_G(G ×_H X, Y) ≅ Top_H(X, res Y)`: a `G`-map `F` goes to `x ↦ F [e, x]`, and an
`H`-map `f` comes from `[g, x] ↦ g f(x)`. -/
theorem proposition_I_4_3 {X : Type*} [TopologicalSpace X] [MulAction H X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    ∃ e : EquivariantMap G (TwistedProduct H X) Y ≃ EquivariantMap H X Y,
      (∀ F x, e F x = F (mk 1 x)) ∧ ∀ f g x, e.symm f (mk g x) = g • f x :=
  ⟨inductionEquiv, fun _ _ => rfl, inductionEquiv_symm_apply_mk⟩

/-- **Proposition I.(4.4)** (p. 33). Let `f : X → G/H` be a `G`-map and `A = f⁻¹(e H)`, an
`H`-subspace of `X`. The `G`-map `F : G ×_H A → X`, `[g, a] ↦ g a`, is bijective, and it is a
homeomorphism if (i) `G` is compact Hausdorff and `H` is closed. -/
theorem proposition_I_4_4 {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (f : X → G ⧸ H) (hfc : Continuous f) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    Function.Bijective (twistedSMul (fiberSubMulAction f hf)) ∧
      (CompactSpace G → T2Space G → IsClosed (H : Set G) →
        IsHomeomorph (twistedSMul (fiberSubMulAction f hf))) := by
  refine ⟨⟨twistedSMul_injective fun g s hgs => ?_, fun x => ?_⟩,
    fun _ _ hH => isHomeomorph_twistedSMul_fiber hH f hfc hf⟩
  · have h1 := mem_fiberSubMulAction.mp hgs
    rw [hf, mem_fiberSubMulAction.mp s.2, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one,
      QuotientGroup.eq] at h1
    simpa using h1
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (f x)
    have hx : g⁻¹ • x ∈ fiberSubMulAction f hf := by
      rw [mem_fiberSubMulAction, hf, ← hg, MulAction.Quotient.smul_coe, smul_eq_mul,
        inv_mul_cancel]
    exact ⟨mk g ⟨_, hx⟩, by simp⟩

/-- **Proposition I.(4.4)(ii)** (p. 33). Let `f : X → G/H` be a `G`-map. If `G → G/H` has a local
section at `eH`, the map `F : G ×_H f⁻¹(eH) → X`, `[g, a] ↦ g a`, is a homeomorphism. -/
theorem proposition_I_4_4_ii {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (hs : HasLocalSection H) (f : X → G ⧸ H) (hfc : Continuous f)
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    IsHomeomorph (twistedSMul (fiberSubMulAction f hf)) :=
  isHomeomorph_twistedSMul_fiber_of_hasLocalSection hs f hfc hf

/-- **The equivalence `H-Top ≃ G-Top_{G/H}`** (p. 33). (i) For a closed subgroup `H` and an
`H`-space `A`, `a ↦ [e, a]` is an `H`-equivariant embedding of `A` onto the fibre over `eH` of
`p : G ×_H A → G/H`, `[g, a] ↦ g H`. (ii) A `G`-space `X` over `G/H` is `G ×_H X_e` for its fibre
`X_e` over `eH` under the conditions (i) or (ii) of (4.4). (iii) When this holds, restriction to
the fibres over `eH` is a bijection from the `G`-maps `X → Y` over `G/H` to the `H`-maps
`X_e → Y_e`. -/
theorem equivalence_induction_fiber {A : Type*} [TopologicalSpace A] [MulAction H A]
    [ContinuousSMul H A] (hH : IsClosed (H : Set G))
    {X Y : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] {fX : X → G ⧸ H} {fY : Y → G ⧸ H}
    (hfXc : Continuous fX) (hfX : ∀ (g : G) (x : X), fX (g • x) = g • fX x)
    (hfY : ∀ (g : G) (y : Y), fY (g • y) = g • fY y) :
    (IsEmbedding (fun a : A => (mk 1 a : TwistedProduct H A)) ∧
        (∀ (h : H) (a : A), (mk 1 (h • a) : TwistedProduct H A) = (h : G) • mk 1 a) ∧
        Set.range (fun a : A => (mk 1 a : TwistedProduct H A)) =
          twistedProj ⁻¹' {((1 : G) : G ⧸ H)}) ∧
      ((CompactSpace G ∧ T2Space G) ∨ HasLocalSection H →
        IsHomeomorph (twistedSMul (fiberSubMulAction fX hfX))) ∧
      (IsHomeomorph (twistedSMul (fiberSubMulAction fX hfX)) →
        Function.Bijective (restrictFiber (Y := Y) hfX hfY)) := by
  refine ⟨⟨(isEmbedding_mk_one_fiber hH).1, mk_one_smul, (isEmbedding_mk_one_fiber hH).2⟩,
    ?_, bijective_restrictFiber hfX hfY⟩
  rintro (⟨_, _⟩ | hs)
  · exact isHomeomorph_twistedSMul_fiber hH fX hfXc hfX
  · exact isHomeomorph_twistedSMul_fiber_of_hasLocalSection hs fX hfXc hfX

/-- **Display I.(4.7)** (p. 34). For an `H`-space `X` and a `G`-space `Y`, the adjunction (4.3)
induces a bijection `[G ×_H X, Y]_G ≅ [X, res Y]_H` of equivariant homotopy classes. -/
theorem display_I_4_7 {X : Type*} [TopologicalSpace X] [MulAction H X] [ContinuousConstSMul H X]
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    ∃ e : EquivariantHomotopyClasses G (TwistedProduct H X) Y ≃ EquivariantHomotopyClasses H X Y,
      ∀ F, e (EquivariantHomotopyClasses.mk F) =
        EquivariantHomotopyClasses.mk (inductionEquiv F) :=
  ⟨inductionHomotopyEquiv, inductionHomotopyEquiv_mk⟩

/-- **Display I.(4.6)** (p. 34), the double coset formula, for a discrete group `G`. Let `H`,
`K` be subgroups, `X` an `H`-space, `g ∈ G`, `L = K ∩ g H g⁻¹` and `X_g` the `L`-space `X` with
`(u, x) ↦ g⁻¹ u g x` (`DoubleCosetSpace H K g X`). The map `K ×_L X_g → G ×_H X`,
`[k, x] ↦ [k g, x]`, is a `K`-equivariant open embedding onto `K g H ×_H X`, the classes `[y, x]`
with `y ∈ K g H`; these sets for different double cosets are disjoint, so `res_K (G ×_H X)` is the
disjoint union of the `K ×_L X_g` over the double cosets `K g H`. -/
theorem display_I_4_6 [DiscreteTopology G] (K : Subgroup G) {X : Type*} [TopologicalSpace X]
    [MulAction H X] [ContinuousConstSMul H X] (g : G) :
    IsOpenEmbedding (doubleCosetMap H K g X) ∧
      (∀ (k : K) (x : X), doubleCosetMap H K g X (mk k (ComapAction.mk _ X x)) =
        mk ((k : G) * g) x) ∧
      (∀ (k : K) z, doubleCosetMap H K g X (k • z) = (k : G) • doubleCosetMap H K g X z) ∧
      Set.range (doubleCosetMap H K g X) =
        {z | ∃ (k : K) (h : H) (x : X), z = mk ((k : G) * g * h) x} ∧
      ∀ (g' : G) (z : TwistedProduct H X), z ∈ Set.range (doubleCosetMap H K g X) →
        z ∈ Set.range (doubleCosetMap H K g' X) → ∃ (k : K) (h : H), g' = (k : G) * g * h :=
  ⟨isOpenEmbedding_doubleCosetMap, doubleCosetMap_mk, doubleCosetMap_smul,
    range_doubleCosetMap, fun _ _ hz hz' => exists_eq_of_mem_range_doubleCosetMap hz hz'⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **Proposition I.(4.5)** (p. 33), `p^* f_* = F_* P^*`. For `G`-maps `f : A → B`, `p : D → B`
with pull-back `C = A ×_B D` (`P : C → A`, `F : C → D` the projections) and a `G`-space `X` over
`A` (`q : X → A`), the pull-back along `p` of `X` regarded over `B` is `G`-homeomorphic over `D`
to the pull-back along `P` of `X`, regarded over `D`. -/
theorem proposition_I_4_5 {A B D X : Type*} [MulAction G A] [MulAction G B] [MulAction G D]
    [MulAction G X] [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace X]
    {f : A → B} {p : D → B} (hf : ∀ (a : G) (x : A), f (a • x) = a • f x)
    (hp : ∀ (a : G) (y : D), p (a • y) = a • p y) {q : X → A}
    (hq : ∀ (a : G) (x : X), q (a • x) = a • q x) (hqc : Continuous q) :
    ∃ Φ : fiberProduct (f ∘ q) p (comp_smul_of_smul hf hq) hp ≃ₜ
        fiberProduct q (fiberProductFst hf hp) hq (fiberProductFst_smul hf hp),
      (∀ (a : G) z, Φ (a • z) = a • Φ z) ∧
        ∀ z, fiberProductSnd hf hp (Φ z).1.2 = z.1.2 :=
  ⟨pullbackPushforwardHomeomorph hf hp hq hqc, pullbackPushforwardHomeomorph_smul hf hp hq hqc,
    pullbackPushforwardHomeomorph_snd hf hp hq hqc⟩

/-- **Definition I.(4.10)** (p. 35). For an open subgroup `H` of `G` and an `H`-space `X`, the
coinduced space `m_H^G X = Top_H(G, X)` (`Coinduced H X`, with the topology of pointwise
convergence and `(g f)(x) = f(x g)`) is a `G`-space. -/
theorem definition_I_4_10 {X : Type*} [TopologicalSpace X] [MulAction H X] [ContinuousSMul H X]
    (hH : IsOpen (H : Set G)) :
    (∀ (g : G) (f : Coinduced H X) (x : G), (g • f) x = f (x * g)) ∧
      ContinuousSMul G (Coinduced H X) :=
  ⟨fun _ _ _ => rfl, Coinduced.continuousSMul hH⟩

omit [IsTopologicalGroup G] in
/-- **Proposition I.(4.11)** (pp. 35–36). For a `G`-space `Y` and an `H`-space `X` there is a
natural bijection `Top_G(Y, m_H^G X) ≅ Top_H(res Y, X)`: `F ↦ (y ↦ F(y)(e))`, with inverse
`f ↦ (y ↦ (g ↦ f(g y)))`. -/
theorem proposition_I_4_11 {X : Type*} [TopologicalSpace X] [MulAction H X] {Y : Type*}
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    ∃ e : EquivariantMap G Y (Coinduced H X) ≃ EquivariantMap H Y X,
      (∀ F y, e F y = F y 1) ∧ ∀ f y g, e.symm f y g = f (g • y) :=
  ⟨Coinduced.equiv, Coinduced.equiv_apply, Coinduced.equiv_symm_apply⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **Example I.(4.12)** (p. 36). For a representation `V` of a subgroup `H` of `G`, the set
`m_H^G V = Top_H(G, V)` of `H`-maps `f : G → V`, `f(h x) = h f(x)`, is a vector space and a
`G`-representation by `(g f)(x) = f(x g)`: the induced (coinduced) representation
`Representation.coind`. The statement concerns the algebraic structure; the topology of
`m_H^G V` (4.10) is not part of it. -/
theorem example_I_4_12 {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k H V) :
    (∀ f : G → V, f ∈ Representation.coindV H.subtype ρ ↔
        ∀ (h : H) (x : G), f (h * x) = ρ h (f x))
      ∧ ∀ (g : G) (f : Representation.coindV H.subtype ρ) (x : G),
        (Representation.coind H.subtype ρ g f : G → V) x = (f : G → V) (x * g) :=
  ⟨fun _ => Iff.rfl, fun _ _ _ => rfl⟩

/-- **Definition I.(4.8)** (p. 34), the statements in it. Let `G` be locally compact.
* (i) For a `G`-space `Z`, `Z₊ = Z ⊔ {+}` is a `G`-space with `G`-fixed base point `+`.
* (ii) For pointed `G`-spaces `(X, x₀)` and `(Y, y₀)`, the smash product
  `X ∧ Y = X × Y / X ∨ Y` with `g (x ∧ y) = g x ∧ g y` is a pointed `G`-space.
* (iii) For a pointed `H`-space `(X, x₀)`, `G₊ ∧_H X` with `g' [g, x] = [g' g, x]` is a pointed
  `G`-space, and `[g h, x] = [g, h x]`. -/
theorem definition_I_4_8 [LocallyCompactSpace G] :
    (∀ (Z : Type*) [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z],
      ContinuousSMul G (AddBasepoint Z) ∧ ∀ g : G, g • (Sum.inr () : AddBasepoint Z) = Sum.inr ())
    ∧ (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
      [ContinuousSMul G X] [ContinuousSMul G Y] (x₀ : X) (y₀ : Y) (hx₀ : ∀ g : G, g • x₀ = x₀)
      (hy₀ : ∀ g : G, g • y₀ = y₀),
      ContinuousSMul G (Smash hx₀ hy₀) ∧ (∀ g : G, g • (Smash.base : Smash hx₀ hy₀) = Smash.base) ∧
        ∀ (g : G) (x : X) (y : Y), g • (Smash.mk x y : Smash hx₀ hy₀) = Smash.mk (g • x) (g • y))
    ∧ (∀ (X : Type*) [TopologicalSpace X] [MulAction H X] [ContinuousConstSMul H X] (x₀ : X),
      ContinuousSMul G (PointedInduced (H := H) x₀) ∧
        (∀ g : G, g • (PointedInduced.base : PointedInduced (H := H) x₀) = PointedInduced.base) ∧
        (∀ (g g' : G) (x : X), g • (PointedInduced.mk g' x : PointedInduced (H := H) x₀) =
          PointedInduced.mk (g * g') x) ∧
        ∀ (g : G) (h : H) (x : X),
          (PointedInduced.mk (g * h) x : PointedInduced (H := H) x₀) = PointedInduced.mk g (h • x))
    :=
  ⟨fun _ _ _ _ => ⟨AddBasepoint.continuousSMul, AddBasepoint.smul_base⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨inferInstance, Smash.smul_base, Smash.smul_mk⟩,
    fun _ _ _ _ _ => ⟨PointedInduced.continuousSMul, PointedInduced.smul_base,
      PointedInduced.smul_mk, PointedInduced.mk_mul_smul⟩⟩

/-- **Proposition I.(4.9)** (pp. 34–35). For a pointed `G`-space `(Y, y₀)` and a pointed `H`-space
`(X, x₀)` there is a bijection `[G₊ ∧_H X, Y]^G_0 ≅ [X, res Y]^H_0` of pointed homotopy classes:
the class of a pointed `G`-map `F` goes to the class of `x ↦ F [e, x]`, and the class of a pointed
`H`-map `f` comes from the class of `[g, x] ↦ g f(x)`. (The book assumes `G` locally compact, the
condition of (4.8) for `G₊ ∧_H X` to be a `G`-space; the bijection holds without it.) -/
theorem proposition_I_4_9 {X : Type*} [TopologicalSpace X] [MulAction H X]
    [ContinuousConstSMul H X] (x₀ : X) {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (y₀ : Y) (hy₀ : ∀ g : G, g • y₀ = y₀) :
    ∃ e : PointedEquivariantHomotopyClasses G (PointedInduced (H := H) x₀) Y
        PointedInduced.base y₀ ≃ PointedEquivariantHomotopyClasses H X Y x₀ y₀,
      (∀ F, e (PointedEquivariantHomotopyClasses.mk F) =
        PointedEquivariantHomotopyClasses.mk (PointedInduced.restrict F)) ∧
      (∀ (F : PointedEquivariantMap G (PointedInduced (H := H) x₀) Y PointedInduced.base y₀)
        (x : X), (PointedInduced.restrict F).1 x = F.1 (PointedInduced.mk 1 x)) ∧
      (∀ f, e.symm (PointedEquivariantHomotopyClasses.mk f) =
        PointedEquivariantHomotopyClasses.mk (PointedInduced.extend hy₀ f)) ∧
      ∀ (f : PointedEquivariantMap H X Y x₀ y₀) (g : G) (x : X),
        (PointedInduced.extend hy₀ f).1 (PointedInduced.mk g x) = g • f.1 x :=
  ⟨PointedInduced.homotopyEquiv hy₀, PointedInduced.homotopyEquiv_mk hy₀,
    PointedInduced.restrict_apply, PointedInduced.homotopyEquiv_symm_mk hy₀,
    PointedInduced.extend_apply hy₀⟩

open TopComb.MultiplicativePushforward in
omit [IsTopologicalGroup G] in
/-- **Display I.(4.13)** (p. 36), `p^* φ₍ₘ₎ = F₍ₘ₎ P^*`. Take `G`-maps `φ : A → B` and
`p : D → B` of finite discrete `G`-sets, and a `G`-space `X` over `A` via `q`. The projections
of `C = A ×_B D` are `P : C → A` and `F : C → D`. Read the multiplicative pushforward at `b`
as the product of the fibres `Xₐ` over `φ a = b`. The two spaces over `D` are `G`-homeomorphic,
with the coordinate at `a` carried to the coordinate at `(a, d)`. The proof only needs finiteness
of `A` and `D` for continuity of the actions. Naturality in `X` is
`TopComb.MultiplicativePushforward.baseChange_natural`. -/
theorem display_I_4_13 {A B D X : Type*} [MulAction G A] [MulAction G B] [MulAction G D]
    [MulAction G X] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    [TopologicalSpace X] [DiscreteTopology A] [DiscreteTopology B] [DiscreteTopology D]
    [Finite A] [Finite D] [ContinuousSMul G A] [ContinuousSMul G B] [ContinuousSMul G D]
    [ContinuousSMul G X] {φ : A → B} {p : D → B} {q : X → A}
    (hφ : ∀ (g : G) (a : A), φ (g • a) = g • φ a)
    (hq : ∀ (g : G) (x : X), q (g • x) = g • q x)
    (hp : ∀ (g : G) (d : D), p (g • d) = g • p d) :
    ContinuousSMul G (MultiplicativePushforward.Pullback hφ hq hp) ∧
    ContinuousSMul G (PushforwardPullback hφ hq hp) ∧
    ∃ Φ : MultiplicativePushforward.Pullback hφ hq hp ≃ₜ PushforwardPullback hφ hq hp,
      (∀ (g : G) z, Φ (g • z) = g • Φ z) ∧ (∀ z, proj (Φ z) = z.1.2) ∧
      ∀ z (c : fiberProduct φ p hφ hp) (hc : fiberProductSnd hφ hp c = (Φ z).1)
        (ha : φ c.1.1 = z.1.1.1), ((Φ z).2 ⟨c, hc⟩).1.1.1 = (z.1.1.2 ⟨c.1.1, ha⟩).1 :=
  ⟨inferInstance, inferInstance, baseChange hφ hq hp, baseChange_smul hφ hq hp,
    baseChange_proj hφ hq hp, baseChange_apply hφ hq hp⟩

end TomDieck
