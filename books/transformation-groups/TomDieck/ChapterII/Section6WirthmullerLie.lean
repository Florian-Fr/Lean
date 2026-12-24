module

public import TomDieck.ChapterII.Section6Induction
public import TomDieck.ChapterII.Section6TheoriesLie
public import TopComb.EquivariantHomotopy.WirthmullerLie.StemInductionLie

/-!
# tom Dieck, Chapter II, Section 6: the theorem of Wirthmüller for compact Lie groups

T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, p. 147–151.

Let `H` be a closed subgroup of a compact Lie group `G` and let `L` be the representation of `H` on
the tangent space of `G/H` at the coset of `1`.

* (6.13), p. 148: the equivariant tubular neighbourhood `G ×_H W` of an orbit `G/H` in a
  representation `V`, the map `t : S^V → G₊ ∧_H S^W`, and the homomorphism
  `w : ω₀ᴴ(X; S^L ∧ Y) → ω₀ᴳ(X; G₊ ∧_H Y)`, for each pointed `G`-space `X` and each pointed
  `H`-space `Y`.
* (6.14), p. 148: `w` is an isomorphism.

Conventions.

* The stable groups are formed over the class `TopComb.AdmissibleReps.continuous G` of the
  continuous complex representations of `G`, as in `TomDieck.ChapterII.Section6LieStable`.
* The smooth structure of `G` is given by a model `I`. The representation of `H` on the tangent
  space of `G/H` is `TopComb.cosetIsotropyAction I hH` on `Subgroup.QuotientModelSpace I H`. The
  representation `L` is an `H`-module with an `H`-invariant norm together with an equivariant
  isomorphism `θ` with this tangent representation; `tangentRepresentation_II_6_13_lie` gives one.
* The tubular neighbourhood is `TopComb.OrbitTube s V W`. It consists of the points `g(v + w)` with
  `w ∈ W`, `‖w‖ ≤ 1`, for an `H`-module `W` with an invariant norm and an isomorphism `L ⊕ W ≅ V`.
  Here `s : L → G` is a local section of `G → G/H` of the form `l ↦ exp(r ι(l))`, where `r > 0` and
  `ι` is an equivariant lift of `θ` to the Lie algebra (`TopComb.IsTangentSection`).
* The radius of the tube is `1`, so that the homeomorphism of the open ball of `W` with `W` is
  `w ↦ w / (1 - ‖w‖)`, written `TopComb.ballExpand`.

For a finite group `L = 0`, and `finite_II_6_14_lie` gives the isomorphism of
`TomDieck.ChapterII.Section6Induction`.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti TopComb TopComb.StableClassesOver Module Manifold

open scoped ContDiff

namespace TomDieck

universe u

/-! ### The tangent representation and the tubular neighbourhood, p. 147–148 -/

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]
  [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G))

/-- **The representation `L`**, p. 147–148: there is a finite-dimensional representation `L` of `H`
with an invariant norm which is isomorphic to the representation of `H` on the tangent space of
`G/H` at the coset of `1`. -/
theorem tangentRepresentation_II_6_13_lie :
    ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : NormedSpace ℝ L) (_ : FiniteDimensional ℝ L)
      (_ : DistribMulAction H L) (_ : SMulCommClass H ℝ L)
      (θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H), (∀ (h : H) (l : L), ‖h • l‖ = ‖l‖) ∧
        letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l :=
  exists_tangent_representation I hH

variable {I hH} [T2Space G] {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [FiniteDimensional ℝ L] [DistribMulAction H L] [SMulCommClass H ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H}

/-- **The tubular neighbourhood of an orbit**, p. 148: let `v` be a point with isotropy group `H` in
a continuous representation `V` of `G`. There are a representation `W` of `H` with an invariant
norm, an isomorphism `L ⊕ W ≅ V`, and a tubular neighbourhood `{g(v + w) : ‖w‖ ≤ 1}` of the orbit
of `v`. -/
theorem tubularNeighbourhood_II_6_13_lie (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
    (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l) {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V]
    [SMulCommClass G ℝ V] [ContinuousSMul G V] {v : V} (hv : ∀ g : G, g • v = v ↔ g ∈ H) :
    ∃ (s : LocalSection H L) (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (_ : DistribMulAction H W) (_ : SMulCommClass H ℝ W)
      (T : OrbitTube s V W), IsTangentSection I hH θ s ∧ T.point = v :=
  exists_orbitTube_of_isotropy hL hθ hv

end Tube

/-- **The map** `t : S^V → G₊ ∧_H S^W`, p. 148: for a tubular neighbourhood of an orbit `G/H` in `V`
there is a pointed `G`-map `t` with `t(g(v + w)) = [g, w / (1 - ‖w‖)]` for `‖w‖ < 1`, which sends
the other points of `S^V` to the base point. -/
theorem collapse_II_6_13_lie {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {H : Subgroup G} {L : Type*} [NormedAddCommGroup L] [DistribMulAction H L]
    [NormedSpace ℝ L] [FiniteDimensional ℝ L] {s : LocalSection H L} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V] [ContinuousSMul G V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction H W]
    [SMulCommClass H ℝ W] (T : OrbitTube s V W) :
    (∀ (g : G) (w : W), ‖w‖ < 1 →
      T.collapse.1 ((g • (T.point + T.sum (0, w)) : V) : OnePoint V) =
        PointedInduced.mk g (((1 - ‖w‖)⁻¹ • w : W) : OnePoint W)) ∧
    ∀ a : OnePoint V, (∀ (g : G) (w : W), ‖w‖ < 1 →
      a ≠ ((g • (T.point + T.sum (0, w)) : V) : OnePoint V)) →
        T.collapse.1 a = PointedInduced.base :=
  ⟨fun g _ hw ↦ (T.collapse_apply g hw.le).trans (by rw [ballExpand_of_lt hw]),
    fun _ ha ↦ T.collapse_of_forall_ne ha⟩

/-! ### The homomorphism `w`, p. 148 -/

section Wirthmuller

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {H : Subgroup G} [CompactSpace H]
  {hH : IsClosed (H : Set G)} {L : Type*} [NormedAddCommGroup L]
  [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction H L] [SMulCommClass H ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I H}
  {Y : Type*} [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y] {y₀ : Y}
  {hy₀ : ∀ h : H, h • y₀ = y₀} {X : Type*} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀}
  (hL : ∀ (h : H) (l : L), ‖h • l‖ = ‖l‖)
  (hθ : letI := cosetIsotropyAction I hH; ∀ (h : H) l, θ (h • l) = h • θ l)

/-- **Display II(6.13)**, p. 148, for a closed subgroup `H` of a compact Lie group `G`: the
homomorphism `w : ω₀ᴴ(X; S^L ∧ Y) → ω₀ᴳ(X; G₊ ∧_H Y)`. Its description by representatives is
`description_II_6_13_lie`. -/
def display_II_6_13_lie :
    StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀) →+
      StableClassesOver (AdmissibleReps.continuous G) hx₀
        (PointedInduced.smul_base (H := H) (x₀ := y₀)) :=
  (wirthmullerCompactLie hL hθ).toAddMonoidHom

/-- **The definition of `w`**, p. 148, and its independence of the choices: for each tubular
neighbourhood of an orbit `G/H` in a representation `V`, with the map `t : S^V → G₊ ∧_H S^W`, and
each `H`-map `f : S^U ∧ X → S^U ∧ (S^L ∧ Y)`, where `U` is a representation of `G`, the element
`w[f]` is represented by the `G`-map
`F : S^V ∧ (S^U ∧ X) → S^V ∧ (S^U ∧ (G₊ ∧_H Y))` with the following values. If `t(a) = [g, b]` and
`f(g⁻¹ z) = u ∧ (l ∧ y)`, then `F(a ∧ z) = g(l + b) ∧ (g u ∧ [g, y])`; if `t(a)` is the base point,
then `F(a ∧ z)` is the base point. Each element of `ω₀ᴴ(X; S^L ∧ Y)` is represented by such a map
`f`. -/
theorem description_II_6_13_lie :
    (∀ {s : LocalSection H L}, IsTangentSection I hH θ s → ∀ {V : ComplexRep G}
      (hV : V ∈ AdmissibleReps.continuous G) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
      [FiniteDimensional ℝ W] [DistribMulAction H W] [SMulCommClass H ℝ W] [ContinuousSMul G V]
      (T : OrbitTube s V W) {U : ComplexRep G} (hU : U ∈ AdmissibleReps.continuous G)
      (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
        (RepSuspension H U (suspBase L hy₀)) Smash.base Smash.base),
      ∃ F : PointedEquivariantMap G (RepSuspension G V (suspBase U hx₀)) (RepSuspension G V
          (suspBase U (PointedInduced.smul_base (H := H) (x₀ := y₀)))) Smash.base Smash.base,
        (display_II_6_13_lie hL hθ (stableClassOver (V := U.res H.subtype)
          (AdmissibleReps.mem_comap.1 (continuous_le_comap_subtype H hU)) (.mk f)) :
            StableClassesOver (AdmissibleReps.continuous G) hx₀ PointedInduced.smul_base) =
          stableClassOver (V := V.prod U) (AdmissibleReps.prod_mem hV hU)
            (assocClasses (.mk F)) ∧
        (∀ (a : OnePoint V) (g : G) (b : OnePoint W) (z : RepSuspension G U hx₀) (u : OnePoint U)
          (l : OnePoint L) (y : Y), T.collapse.1 a = PointedInduced.mk g b →
            f.1 ((toRes H hx₀ U).1 (g⁻¹ • z)) = Smash.mk u (Smash.mk l y) →
              F.1 (Smash.mk a z) = Smash.mk (g • sphereAdd T.sum (l, b))
                (Smash.mk (g • u) (PointedInduced.mk g y))) ∧
        ∀ (a : OnePoint V) (z : RepSuspension G U hx₀), T.collapse.1 a = PointedInduced.base →
          F.1 (Smash.mk a z) = Smash.base) ∧
    ∀ z : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀),
      ∃ (U : ComplexRep G) (hU : U ∈ AdmissibleReps.continuous G)
        (f : PointedEquivariantMap H (RepSuspension H U (resFix H hx₀))
          (RepSuspension H U (suspBase L hy₀)) Smash.base Smash.base),
        stableClassOver (V := U.res H.subtype)
          (AdmissibleReps.mem_comap.1 (continuous_le_comap_subtype H hU)) (.mk f) = z := by
  refine ⟨fun {s} hs {V} hV {W} _ _ _ _ _ _ T {U} hU f ↦ ?_, fun z ↦ ?_⟩
  · have : ContinuousSMul G U := AdmissibleReps.mem_continuous_iff.1 hU
    refine ⟨T.suspendedMap hy₀ hx₀ f, wirthmullerCompactLie_stableClassOver hL hθ hs hV T hU f,
      fun a g b z u l y ha h ↦ T.suspendedMap_of_collapse hx₀ hy₀ f ha h, fun a z ha ↦ ?_⟩
    exact T.suspendedMap_of_collapse_eq_base hx₀ hy₀ f ha z
  · obtain ⟨U, hU, c, rfl⟩ := exists_res_eq (AdmissibleReps.isCofinalAlong_continuous hH)
      (continuous_le_comap_subtype H) z
    induction c using Quotient.inductionOn with
    | h f => exact ⟨U, hU, f, rfl⟩

/-- **Naturality of `w`**, p. 148: the homomorphism `w` is natural in `X` and in `Y`. -/
theorem naturality_II_6_13_lie {X' : Type*} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {x₀' : X'} {hx₀' : ∀ g : G, g • x₀' = x₀'} {Y' : Type*}
    [TopologicalSpace Y'] [MulAction H Y'] [ContinuousSMul H Y'] {y₀' : Y'}
    {hy₀' : ∀ h : H, h • y₀' = y₀'} (α : PointedEquivariantMap G X' X x₀' x₀)
    (β : PointedEquivariantMap H Y Y' y₀ y₀')
    (z : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀)) :
    (display_II_6_13_lie hL hθ (mapHom (α.res H) (repSmashMap hy₀ hy₀' L β) z :
      StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀') (suspBase L hy₀')) :
        StableClassesOver (AdmissibleReps.continuous G) hx₀' PointedInduced.smul_base) =
      mapHom α (InducedSpace.inducedMap β) (display_II_6_13_lie hL hθ z :
        StableClassesOver (AdmissibleReps.continuous G) hx₀ PointedInduced.smul_base) :=
  wirthmullerCompactLie_mapHom hL hθ α β z

/-! ### The theorem of Wirthmüller, p. 148–151 -/

/-- **Proposition II(6.14)**, p. 148, for a closed subgroup `H` of a compact Lie group `G`: the
homomorphism `w : ω₀ᴴ(X; S^L ∧ Y) → ω₀ᴳ(X; G₊ ∧_H Y)` is an isomorphism, for each pointed `G`-space
`X` and each pointed `H`-space `Y`. -/
theorem proposition_II_6_14_lie : Function.Bijective (display_II_6_13_lie hL hθ :
    StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀) →+
      StableClassesOver (AdmissibleReps.continuous G) hx₀
        (PointedInduced.smul_base (H := H) (x₀ := y₀))) :=
  (wirthmullerCompactLie hL hθ).bijective

/-- **The composite in the proof of II(6.14)**, p. 149–151: let
`p : G₊ ∧_H Y → S^L ∧ Y` be the `H`-map `[s(l) h, y] ↦ l / (1 - ‖l‖) ∧ h y` which collapses the
complement of a neighbourhood of `[H, Y]`, for a local section `s = exp(r ι(·))` of `G → G/H`. The
composite of `w` with the restriction to `H` and with `p_*` is the homomorphism which is induced by
the reflection `l ↦ -l` of `S^L`. In particular it is an isomorphism. -/
theorem inverse_II_6_14_lie {s : LocalSection H L} (hs : IsTangentSection I hH θ s)
    (z : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀)) :
    (∀ {l : L}, ‖l‖ ≤ 1 → ∀ (h : H) (y : Y), (s.project hy₀).1 (PointedInduced.mk (s l * h) y) =
      Smash.mk (ballExpand l) (h • y)) ∧
    (mapHom (.id H x₀) (s.project hy₀) (resHom H.subtype (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (continuous_le_comap_subtype H) (display_II_6_13_lie hL hθ z :
        StableClassesOver (AdmissibleReps.continuous G) hx₀
          (PointedInduced.smul_base (H := H) (x₀ := y₀))) :
            StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀)
              (resFix H PointedInduced.smul_base)) :
        StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀)) =
      mapHom (.id H x₀) (negSmash hy₀ L) z :=
  ⟨fun hl h y ↦ s.project_mk hy₀ hl h y, projectHom_wirthmullerCompactLie hL hθ hs z⟩

/-- **The case of a finite group**: for a finite group `G` with the discrete topology one has
`L = 0`. Under the identification `ω₀ᴴ(X; Y) ≅ ω₀ᴴ(X; S^L ∧ Y)` which is given by `y ↦ 0 ∧ y`, the
homomorphism `w` is the homomorphism `display_II_6_13` for finite groups. -/
theorem finite_II_6_14_lie [DiscreteTopology G] [Finite G] :
    Subsingleton L ∧
    Function.Bijective (mapHom (.id H x₀) (originMap L hy₀) :
      StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) hy₀ →
        StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) (suspBase L hy₀)) ∧
    ∀ z : StableClassesOver (AdmissibleReps.continuous H) (resFix H hx₀) hy₀,
      discreteEquiv (display_II_6_13_lie hL hθ (mapHom (.id H x₀) (originMap L hy₀) z) :
        StableClassesOver (AdmissibleReps.continuous G) hx₀ PointedInduced.smul_base) =
          display_II_6_13 (hx₀ := hx₀) (discreteEquiv z) := by
  have := subsingleton_quotientModelSpace I H
  have h : Subsingleton L := θ.injective.subsingleton
  exact ⟨h, bijective_mapHom_originMap hy₀, fun z ↦
    (discreteEquiv_wirthmullerCompactLie hL hθ z).trans (StableClasses.wirthmullerEquiv_apply _)⟩

end Wirthmuller

end TomDieck
