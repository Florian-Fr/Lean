module

public import TopComb.EquivariantHopf.SuspensionMaps.Degrees
public import TopComb.EquivariantHopf.SuspensionMaps.RationalCongruence

/-!
# Chapter II, Section 4: suspension maps and rational congruences

T. tom Dieck, *Transformation Groups*, Section II.4, pp. 129–130: the maps
`[X, Y]_G → [Σⁿ(σX), Σⁿ(σY)]⁰_G` and the rational congruence after (4.18).

**Suspensions.** The unreduced suspension `σX` is `TopComb.GUSuspension X`. It is constructed by
gluing `I × X` to two points along `{0, 1} × X`, so that `σ∅ = S⁰`. The base point is the pole
`0 × X`. The pointed `G`-space `Σⁿ(σX)` is `TopComb.iteratedSuspension G X n`, where `ΣA` is the
suspension `TopComb.GSuspension` which is also used in (4.15)–(4.18). All statements about these
spaces hold for arbitrary `G`-spaces `X` and `Y` and, except for the rational congruence, for all
locally compact groups `G`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TomDieck

open TopComb

section Maps

variable (G : Type) [Group G] [TopologicalSpace G] [LocallyCompactSpace G] (X Y : Type)
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y]

/-- **The unreduced suspension** (p. 129): `σ∅` consists of two points. -/
theorem suspension_II_4_empty [IsEmpty X] : Nat.card (GUSuspension X) = 2 := by
  have h : Function.Bijective (GUSuspension.pole X) := by
    constructor
    · intro b b' h
      have h1 := congrArg GUSuspension.height h
      rw [GUSuspension.height_pole, GUSuspension.height_pole] at h1
      cases b <;> cases b' <;> first | rfl | exact absurd h1 (by simp)
    · intro z
      rcases GUSuspension.mk_or_pole z with ⟨_, x, _⟩ | h
      · exact isEmptyElim x
      · exact h
  rw [← Nat.card_congr (Equiv.ofBijective _ h), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- **The suspension map** `[X, Y]_G → [Σⁿ(σX), Σⁿ(σY)]⁰_G`, `[f] ↦ [Σⁿ(σf)]` (p. 129). -/
def suspensionMap_II_4 (n : ℕ) : GHomotopySet G X Y →
    PointedGHomotopySet G (iteratedSuspension G X n).base (iteratedSuspension G Y n).base :=
  suspensionMap G X Y n

variable {X Y} in
/-- The maps `σf` and `Σf` are given by `[t, x] ↦ [t, f(x)]` (p. 129). -/
theorem suspensionMap_II_4_apply (f : GMap G X Y) :
    (∀ n, suspensionMap_II_4 G X Y n (Quotient.mk _ f) = .mk G (iteratedSuspensionMap f n)) ∧
    (∀ t x, (iteratedSuspensionMap f 0).1 (GUSuspension.mk t x) = GUSuspension.mk t (f.1 x)) ∧
    ∀ n t a, (iteratedSuspensionMap f (n + 1)).1
      (GSuspension.q (iteratedSuspension G X n).smul_base t a) =
        GSuspension.q (iteratedSuspension G Y n).smul_base t ((iteratedSuspensionMap f n).1 a) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- **The forgetful map** `[Σⁿ(σX), Σⁿ(σY)]⁰_G → [Σⁿ(σX), Σⁿ(σY)]_G` is bijective for `n ≥ 2`, and
the fixed set `(Σⁿ(σY))^G` is simply connected (p. 129). -/
theorem forget_II_4_suspension {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace (MulAction.fixedPoints G (iteratedSuspension G Y n).carrier) ∧
    Function.Bijective (PointedGHomotopySet.forget :
      PointedGHomotopySet G (iteratedSuspension G X n).base (iteratedSuspension G Y n).base →
        GHomotopySet G (iteratedSuspension G X n).carrier (iteratedSuspension G Y n).carrier) :=
  ⟨simplyConnected_fixedPoints_iteratedSuspension Y hn, bijective_forget_iteratedSuspension hn⟩

variable {G X Y} in
/-- **Suspension does not change degrees** (p. 130). Let `X^H` and `Y^H` be oriented in degree
`k ≥ 1`. The suspension isomorphisms `Hᵏ(X^H; ℤ) ≅ Hᵏ⁺ⁿ⁺¹((Σⁿ(σX))^H; ℤ)`, and the same for `Y`,
give orientations of the suspensions such that `d((Σⁿ(σf))^H) = d(f^H)` for all `G`-maps `f`. -/
theorem degree_II_4_suspension {H : Subgroup G} {k : ℕ} (hk : 0 < k)
    (oX : CohomologyOrientation (MulAction.fixedPoints H X) k)
    (oY : CohomologyOrientation (MulAction.fixedPoints H Y) k) (n : ℕ) :
    ∃ (oX' : CohomologyOrientation
        (MulAction.fixedPoints H (iteratedSuspension G X n).carrier) (k + n + 1))
      (oY' : CohomologyOrientation
        (MulAction.fixedPoints H (iteratedSuspension G Y n).carrier) (k + n + 1)),
      ∀ f : GMap G X Y, mapDegree oX' oY' ((iteratedSuspensionMap f n).toGMap.fixed H) =
        mapDegree oX oY (f.fixed H) :=
  ⟨oX.iteratedSuspension hk n, oY.iteratedSuspension hk n,
    fun f ↦ mapDegree_iteratedSuspension hk oX oY f n⟩

end Maps

section Congruence

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] {A : Type}
  [MulAction G A] [TopologicalSpace A] [T2Space A] [ContinuousSMul G A] {a₀ : A} {Y : Type}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  {ha : ∀ g : G, g • a₀ = a₀} {K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}}
  {n : Subgroup G → ℕ} {R : Set (Subgroup G)} [Fintype R]

/-- **The rational congruence after (4.18)** (p. 130) for finite `G`, if the trivial group belongs
to `φ(G, ΣA, Y)`. There are rational numbers `a_K` for the groups `K ≠ 1` in the set `R` of
representatives such that, for all pointed `G`-maps `f : ΣA → Y`, the number `∑ a_K d(f^K)` is an
integer and `d(f) ≡ ∑ a_K d(f^K)` modulo `|G|`. The number `a_1` is defined as `0`. -/
theorem congruence_II_4_18_rational (P : SuspensionHopf ha y₀ K n R)
    (h1 : (⊥ : Subgroup G) ∈ hopfSupport (GSuspension ha) Y n) :
    ∃ (h : ⊥ ∈ R) (a : R → ℚ), a ⟨⊥, h⟩ = 0 ∧ ∀ f : PointedGMap G (GSuspension.pt ha) y₀, ∃ m : ℤ,
      (m : ℚ) = ∑ H, a H * P.degreeVector f.toGMap H ∧
        P.degreeVector f.toGMap ⟨⊥, h⟩ ≡ m [ZMOD Nat.card G] :=
  ⟨P.bot_mem h1, P.exists_rational_congruence h1⟩

/-- **The rational congruence on `[ΣA_s, Y]⁰_G`** (p. 130), for finite `G ≠ 1`. The degrees
`d(u^K)`, `K ≠ 1`, are defined for `u` in `[ΣA_s, Y]⁰_G`. The number `∑ a_K d(u^K)` is an integer,
and `d(v) ≡ ∑ a_K d(u^K)` modulo `|G|` for all `v` in `[ΣA, Y]⁰_G` with restriction `u`. The residue
class of `d(v)` is `α(u)` in (4.17). -/
theorem congruence_II_4_18_singular [Nontrivial G] (P : SuspensionHopf ha y₀ K n R)
    (h1 : (⊥ : Subgroup G) ∈ hopfSupport (GSuspension ha) Y n) :
    ∃ δ : PointedGHomotopySet G (GSuspension.pt (smul_singularPt ha)) y₀ → R → ℤ,
      (∀ v (L : R), L.1 ≠ ⊥ → δ (SuspensionHopf.restrict ha y₀ v) L = P.classDegree v L) ∧
      ∃ a : R → ℚ, a ⟨⊥, P.bot_mem h1⟩ = 0 ∧ ∀ u, ∃ m : ℤ, (m : ℚ) = ∑ L, a L * δ u L ∧
        ∀ v, SuspensionHopf.restrict ha y₀ v = u → P.degree h1 v ≡ m [ZMOD Nat.card G] :=
  P.exists_rational_congruence_restrict h1

end Congruence

end TomDieck
