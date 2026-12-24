module

public import TomDieck.ChapterI.Section6
public import TopComb.TransformationGroups.VectorBundle.OfVectorBundle
public import TopComb.TransformationGroups.VectorBundle.OrbitDescent
public import TopComb.TransformationGroups.VectorBundle.Slices

/-!
# Chapter I, Section 9: vector bundles

T. tom Dieck, *Transformation Groups*, I.9, (9.1)–(9.4), (9.8) and the statements of pp. 67 and 70
on the bundles over `G/H`. The decomposition (9.5) is in `Section9Isotypic.lean`.

A `G`-vector bundle over the `G`-space `X` (p. 67) is an object of
`TopComb.EquivariantVectorBundle 𝕜 G X`: a family of vector spaces over `X`, a topology on its total
space for which the projection to `X` is locally trivial with fibres `𝕜ⁿ`, and a continuous action
of `G` on the total space such that `g ∈ G` maps the fibre over `x` linearly to the fibre over
`g x`. The rank `n` is locally constant. Here `𝕜` is `ℝ` or `ℂ` (`RCLike 𝕜`). A bundle map is a
continuous equivariant map over `X` which is linear on the fibres; it is an isomorphism if and only
if it is bijective on each fibre (`EquivariantVectorBundle.isIso_iff_bijective`). A Mathlib vector
bundle with a continuous fibrewise linear action defines such an object
(`EquivariantVectorBundle.ofVectorBundle`), and the trivial bundle `X × V` of a representation `V`
is `EquivariantVectorBundle.trivial`.

The book assumes that `G` is a compact Lie group. Several statements hold for topological groups
`G` and subgroups `H` such that `G → G/H` has a local section
(`TopComb.TwistedProduct.HasLocalSection H`); for closed subgroups of compact Lie groups see
`hasLocalSection_I_9`.
-/

@[expose] public section

open Set Topology MulAction CategoryTheory TopComb TopComb.LinearBundle
  TopComb.EquivariantVectorBundle

open scoped Manifold ContDiff

namespace TomDieck

universe u v w t

section LocalSections

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  [CompactSpace G] [T2Space G]

include I

/-- For a closed subgroup `H` of the compact Lie group `G` the map `G → G/H` has a local section;
this is used on p. 68 in the proof of (9.2). -/
theorem hasLocalSection_I_9 (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    TwistedProduct.HasLocalSection H :=
  hasLocalSection_of_lieGroup I hH

end LocalSections

variable {𝕜 : Type w} [RCLike 𝕜]

/-! ### `G`-vector bundles and local objects, p. 67 -/

section Basic

variable {G : Type t} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)

/-- **`G`-vector bundles** (p. 67). The projection `p : E → X` is a `G`-map, the left translation by
`g ∈ G` maps each fibre `E_x` by a linear isomorphism to `E_{gx}`, and `G_x` acts linearly on `E_x`
by a continuous representation. -/
theorem vectorBundle_I_9 :
    (∀ (g : G) (e : E.Total), (g • e).proj = g • e.proj) ∧
      (∀ (g : G) (x : X), LinearEquivAt 𝕜 (fun e : E.Total => g • e) x (g • x)) ∧
      ∀ x : X, (Continuous fun p : stabilizer G x × E.Fiber x => E.stabilizerRep x p.1 p.2) ∧
        ∀ (h : stabilizer G x) (v : E.Fiber x),
          (⟨x, E.stabilizerRep x h v⟩ : E.Total) = (h : G) • ⟨x, v⟩ :=
  ⟨E.proj_smul, E.linearEquivAt_smul,
    fun x => ⟨E.continuous_stabilizerRep x, E.mk_stabilizerRep x⟩⟩

end Basic

section LocalObjects

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}

/-- **Local objects** (p. 67; also p. 70). For a representation `V` of `H`, the canonical map
`G ×_H V → G/H`, `[g, v] ↦ g H`, is a `G`-vector bundle: its total space is identified with
`G ×_H V` by a `G`-homeomorphism over `G/H`, and `v ↦ [g, v]` is a linear isomorphism from `V` to
the fibre over `g H`. -/
theorem localObject_I_9 (hs : TwistedProduct.HasLocalSection H) (V : Type v) [AddCommGroup V]
    [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
    [FiniteDimensional 𝕜 V] [DistribMulAction H V] [SMulCommClass H 𝕜 V] [ContinuousSMul H V] :
    ∃ (E : EquivariantVectorBundle.{t, v, w, t} 𝕜 G (G ⧸ H)) (Φ : E.Total ≃ₜ TwistedProduct H V),
      (∀ (g : G) e, Φ (g • e) = g • Φ e) ∧ (∀ e, TwistedProduct.twistedProj (Φ e) = e.proj) ∧
        ∀ g : G, ∃ L : V ≃ₗ[𝕜] E.Fiber (g : G ⧸ H),
          ∀ v, Φ.symm (TwistedProduct.mk g v) = ⟨(g : G ⧸ H), L v⟩ :=
  ⟨localObject 𝕜 V hs, localObjectHomeomorph 𝕜 V hs, localObjectHomeomorph_smul V hs,
    twistedProj_localObjectHomeomorph V hs, exists_localObject_fiber V hs⟩

/-- **Bundles over orbits** (p. 67; also p. 70). Let `E → G/H` be a `G`-vector bundle and `V` the
fibre over `e H`, considered as a representation of `H`. The canonical map `G ×_H V → E`,
`[g, v] ↦ g v`, is a homeomorphism and an isomorphism of `G`-vector bundles. -/
theorem bundleOverOrbit_I_9 (hs : TwistedProduct.HasLocalSection H)
    (E : EquivariantVectorBundle.{t, v, w, t} 𝕜 G (G ⧸ H)) :
    (∀ (g : G) (v : E.CosetFiber), E.cosetMap (TwistedProduct.mk g v) = g • E.cosetFiberMk v) ∧
      IsHomeomorph E.cosetMap ∧ ∃ i : localObject 𝕜 E.CosetFiber hs ≅ E,
        ∀ e, total i.hom e = E.cosetMap (localObjectHomeomorph 𝕜 _ hs e) :=
  ⟨E.cosetMap_mk, E.isHomeomorph_cosetMap hs, E.localObjectIso hs, fun _ => total_isoMk_hom ..⟩

end LocalObjects

/-! ### Definition (9.1) -/

section LocallyTrivial

variable {G : Type t} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)

/-- **Definition I.(9.1)** (p. 67), trivial bundles. For a compact Lie group `G`, the `G`-vector
bundle `E` is trivial over the `G`-set `U` if and only if the restriction `E_U` is induced by a
`G`-map `U → G/H` from a local object `G ×_H V → G/H`, `V` a representation of a closed
subgroup `H`. -/
theorem definition_I_9_1_trivialOver {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [FiniteDimensional ℝ EG] {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
    [I.Boundaryless] [IsTopologicalGroup G] [ChartedSpace HG G] [LieGroup I ∞ G] [CompactSpace G]
    [T2Space G] (U : SubMulAction G X) :
    E.IsTrivialOver U ↔ ∃ (H : Subgroup G) (hH : IsClosed (H : Set G)) (V : Type v)
      (_ : AddCommGroup V) (_ : Module 𝕜 V) (_ : TopologicalSpace V) (_ : IsTopologicalAddGroup V)
      (_ : ContinuousSMul 𝕜 V) (_ : T2Space V) (_ : FiniteDimensional 𝕜 V)
      (_ : DistribMulAction H V) (_ : SMulCommClass H 𝕜 V) (_ : ContinuousSMul H V)
      (f : EquivariantMap G U (G ⧸ H)),
        Nonempty (E.restrict U ≅ (localObject 𝕜 V (hasLocalSection_I_9 I H hH)).induced f) :=
  isTrivialOver_iff_localObject (hasLocalSection_I_9 I)

/-- **Definition I.(9.1)** (p. 67). `E` is locally trivial if each `x ∈ X` has a `G`-neighbourhood
`U` over which `E` is trivial. -/
theorem definition_I_9_1_locallyTrivial :
    E.IsLocallyTrivial ↔ ∀ x : X, ∃ U : SubMulAction G X, (U : Set X) ∈ 𝓝 x ∧ E.IsTrivialOver U :=
  Iff.rfl

/-- **Definition I.(9.1)** (p. 67). `E` is of finite type if it is trivial over the sets of a
finite open covering by `G`-sets. -/
theorem definition_I_9_1_finiteType :
    E.IsFiniteType ↔ ∃ (n : ℕ) (U : Fin n → SubMulAction G X), (∀ j, IsOpen (U j : Set X)) ∧
      (⋃ j, (U j : Set X)) = univ ∧ ∀ j, E.IsTrivialOver (U j) :=
  Iff.rfl

/-- **Definition I.(9.1)** (p. 67). `E` is numerable if it is trivial over the sets of a
`G`-numerable covering `(U_j)` of `X`: there is a locally finite partition of unity by `G`-invariant
functions `t_j` with `t_j⁻¹ ]0, 1] ⊆ U_j`. -/
theorem definition_I_9_1_numerable :
    E.IsNumerable ↔ ∃ (J : Type u) (U : J → SubMulAction G X) (t : PartitionOfUnity J X),
      (∀ j, IsOpen (U j : Set X)) ∧ (∀ j, Function.support (t j) ⊆ U j) ∧
        (∀ j (g : G) (x : X), t j (g • x) = t j x) ∧ ∀ j, E.IsTrivialOver (U j) :=
  Iff.rfl

end LocallyTrivial

/-! ### Proposition (9.2) -/

section Induction

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {S : Type u} [TopologicalSpace S] [MulAction H S] [ContinuousSMul H S]

variable (𝕜 S) in
/-- **Proposition I.(9.2)** (p. 67). Assigning to a `G`-vector bundle `p` over `G ×_H S` its
restriction `p_S` to `S = {[e, s]}` is an equivalence between the category of `G`-vector bundles
over `G ×_H S` and the category of `H`-vector bundles over `S`. The inverse equivalence maps
`E → S` to `G ×_H E → G ×_H S`. -/
theorem proposition_I_9_2 (hs : TwistedProduct.HasLocalSection H) :
    (restrictFiberFunctor.{u, v, w} 𝕜 H S).IsEquivalence ∧
      ∀ E : EquivariantVectorBundle.{u, v, w, u} 𝕜 H S,
        ∃ (E' : EquivariantVectorBundle.{u, v, w, u} 𝕜 G (TwistedProduct H S))
          (Φ : E'.Total ≃ₜ TwistedProduct H E.Total), (∀ (g : G) e, Φ (g • e) = g • Φ e) ∧
            (∀ e, E.induceProj (Φ e) = e.proj) ∧
              Nonempty ((restrictFiberFunctor 𝕜 H S).obj E' ≅ E) :=
  ⟨isEquivalence_restrictFiberFunctor hs, fun E => ⟨E.induce hs, E.induceHomeomorph hs,
    E.induceHomeomorph_smul hs, E.induceProj_induceHomeomorph hs,
    ⟨(E.restrictInduceIso hs).symm⟩⟩⟩

end Induction

/-! ### Corollary (9.3) -/

section Corollary

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) [I.Boundaryless]
  {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace HG G]
  [LieGroup I ∞ G] [CompactSpace G] [T2Space G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

include I

/-- **Corollary I.(9.3)** (p. 68). Let `G` be a compact Lie group. A `G`-vector bundle over a
`G`-space with a tube about each of its points and with closed isotropy groups is locally
trivial. -/
theorem corollary_I_9_3 (hX : IsStronglyLocallyTrivial G X)
    (hcl : ∀ x : X, IsClosed (stabilizer G x : Set G))
    (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) : E.IsLocallyTrivial := by
  refine E.isLocallyTrivial_of_tubes hcl (fun x => hasLocalSection_I_9 I _ (hcl x)) fun x => ?_
  obtain ⟨U, hUo, hxU, hU, f, hf, hfG⟩ := hX x
  exact ⟨⟨U, fun g {y} hy => hU g y hy⟩, hUo, hxU, ⟨⟨⟨f, hf⟩, hfG⟩⟩⟩

/-- **Corollary I.(9.3)** (p. 68) for completely regular Hausdorff `G`-spaces, which have tubes by
Theorem I.(5.7): over such a space every `G`-vector bundle is locally trivial. -/
theorem corollary_I_9_3_completelyRegular [CompletelyRegularSpace X] [T2Space X]
    (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) : E.IsLocallyTrivial :=
  E.isLocallyTrivial_of_lieGroup I

end Corollary

/-! ### Proposition (9.4) -/

section Free

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

variable (𝕜) in
/-- **Proposition I.(9.4)** (p. 68). Let `X` be a locally trivial free `G`-space: `X → X/G` is a
locally trivial principal `G`-bundle. Then `E ↦ E/G` is an equivalence between the category of
`G`-vector bundles over `X` and the category of vector bundles over `X/G`. -/
theorem proposition_I_9_4
    (h : HasEquivariantCharts G (Quotient.mk _ : X → orbitRel.Quotient G X)) :
    (orbitFunctor.{u, u, v, w, t} 𝕜 h).IsEquivalence :=
  isEquivalence_orbitFunctor h

/-- The bundle `E/G → X/G` (p. 68): its total space is the orbit space of `E`, the projection is
induced by `p`, the quotient map `E → E/G` is a linear isomorphism on each fibre, and `E` is
induced from `E/G` along `q : X → X/G`. -/
theorem orbitBundle_I_9 (h : HasEquivariantCharts G (Quotient.mk _ : X → orbitRel.Quotient G X))
    (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    ∃ Φ : orbitRel.Quotient G E.Total ≃ₜ ((orbitFunctor 𝕜 h).obj E).Total,
      (∀ e : E.Total, (Φ (Quotient.mk _ e)).proj = Quotient.mk _ e.proj) ∧
        (∀ x : X, LinearEquivAt 𝕜 (fun e : E.Total => Φ (Quotient.mk _ e)) x (Quotient.mk _ x)) ∧
          Nonempty (E ≅ ((orbitFunctor 𝕜 h).obj E).invariantPullback
            ⟨Quotient.mk _, h.continuous_proj⟩ h.proj_smul) :=
  ⟨E.orbitBundleHomeomorph h, fun _ => rfl, E.linearEquivAt_toOrbitBundle h,
    ⟨E.isoPullbackOrbitBundle h⟩⟩

end Free

/-! ### Isomorphisms of local objects, (9.8) -/

section Isomorphisms

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H K : Subgroup G}
  {V W : Type v} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V] [DistribMulAction H V]
  [SMulCommClass H 𝕜 V] [ContinuousSMul H V] [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul 𝕜 W] [T2Space W] [FiniteDimensional 𝕜 W]
  [DistribMulAction K W] [SMulCommClass K 𝕜 W] [ContinuousSMul K W]
  (hH : TwistedProduct.HasLocalSection H) (hK : TwistedProduct.HasLocalSection K)

/-- **Display I.(9.8)** (p. 70). Let `φ : G ×_H V → G ×_K W` be an isomorphism of bundles with
`φ [e, v] = [a, L v]`. Then `L` is linear, and bijective, `a⁻¹ H a = K`, and
`L (h v) = (a⁻¹ h a) L v` for `h ∈ H` and `v ∈ V`. -/
theorem display_I_9_8 {φ : TwistedProduct H V ≃ₜ TwistedProduct K W}
    (hφ : IsLocalObjectIso 𝕜 hH hK φ) {a : G} {L : V → W}
    (hL : ∀ v, φ (TwistedProduct.mk 1 v) = TwistedProduct.mk a (L v)) :
    IsLinearMap 𝕜 L ∧ Function.Bijective L ∧ ∃ h : ∀ g : G, g ∈ H ↔ a⁻¹ * g * a ∈ K,
      ∀ (k : H) (v : V), L (k • v) = (⟨a⁻¹ * k * a, (h k).1 k.2⟩ : K) • L v :=
  hφ.conj hH hK hL

/-- **Display I.(9.8)** (p. 70), the converse. A pair of `a ∈ G` and a linear isomorphism `L` with
`a⁻¹ H a = K` and `L (h v) = (a⁻¹ h a) L v` defines an isomorphism of bundles by
`φ [g, v] = [g a, L v]`. -/
theorem display_I_9_8_converse (a : G) (L : V ≃ₗ[𝕜] W) (h : ∀ g : G, g ∈ H ↔ a⁻¹ * g * a ∈ K)
    (hL : ∀ (k : H) (v : V), L (k • v) = (⟨a⁻¹ * k * a, (h k).1 k.2⟩ : K) • L v) :
    ∃ φ : TwistedProduct H V ≃ₜ TwistedProduct K W, IsLocalObjectIso 𝕜 hH hK φ ∧
      ∀ g v, φ (TwistedProduct.mk g v) = TwistedProduct.mk (g * a) (L v) :=
  exists_isLocalObjectIso hH hK a L h hL

end Isomorphisms

end TomDieck
