module

public import TopComb.GCW.HopfTheorem.DegreePullback

/-!
# Chapter II, Section 4: congruences between degrees

T. tom Dieck, *Transformation Groups*, Section II.4, pp. 129–130: Lemma (4.15), the degree
homomorphism (4.16), the pull-back diagram (4.17) and Proposition (4.18), for a finite group `G`.

**Pointed `G`-complexes.** A pointed `G`-complex `A` is a relative `G`-complex `(A, a₀)` for a fixed
point `a₀`. Its suspension `ΣA = S¹ ∧ A` is `TopComb.GSuspension`: the quotient of `I × A` in which
`{0, 1} × A ∪ I × a₀` becomes the base point. It is a `G`-complex, `TopComb.GSuspension.complex`.

**Pointed homotopy sets.** `[X, Y]⁰_G` is `TopComb.PointedGHomotopySet`. The sum on `[ΣA, Y]⁰_G` is
given by the sum of maps in the suspension coordinate, `TopComb.GSuspension.add`.

**The assumptions** `TopComb.SuspensionHopf` for (4.16)–(4.18) are: `X = ΣA` and `Y` satisfy (4.10),
`Y^G` is simply connected, `n(K)` depends only on the conjugacy class of `K`, and, for all `K` in
`φ(G, X, Y)`, `1 + dim X^{>K} < n(K)`, as in Theorem (4.11)(iv), and `n(K) ≠ 1`. The group `G` and
the groups `WK` are finite. The products over conjugacy classes are products over a set `R` of
representatives, `TopComb.HopfRepresentatives`; such sets exist
(`TopComb.exists_hopfRepresentatives`).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TomDieck

open TopComb

variable {G : Type} [Group G] [TopologicalSpace G] {A : Type} [MulAction G A] [TopologicalSpace A]
  [ContinuousSMul G A] {a₀ : A} {Y : Type} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {y₀ : Y}

/-- **Lemma (4.15)** (p. 129). For a pointed `G`-complex `A` and a pointed `G`-space `Y` with simply
connected `Y^G`, the forgetful map `[ΣA, Y]⁰_G → [ΣA, Y]_G` is bijective. The group `G` may be any
locally compact group. -/
theorem lemma_II_4_15 [LocallyCompactSpace G] (ha : ∀ g : G, g • a₀ = a₀)
    (K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}) (hy : y₀ ∈ MulAction.fixedPoints G Y)
    [SimplyConnectedSpace (MulAction.fixedPoints G Y)] :
    Function.Bijective (PointedGHomotopySet.forget :
      PointedGHomotopySet G (GSuspension.pt ha) y₀ → GHomotopySet G (GSuspension ha) Y) :=
  PointedGHomotopySet.bijective_forget (GSuspension.isGCofibration ha K) hy

variable [Finite G] [DiscreteTopology G] [T2Space A]
  {ha : ∀ g : G, g • a₀ = a₀} {K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}}
  {n : Subgroup G → ℕ} {R : Set (Subgroup G)}

/-- **(4.16)** (p. 130) for finite `G`. The degrees `f ↦ (d(f^H))` define an injective homomorphism
`φ : [ΣA, Y]⁰_G → ∏_{(H)} ℤ`, the product over the conjugacy classes in `φ(G, ΣA, Y)`. The sum in
the group `[ΣA, Y]⁰_G` is given by the sum of maps in the suspension coordinate. -/
theorem display_II_4_16 (P : SuspensionHopf ha y₀ K n R) :
    letI := P.addCommGroup
    (∀ f f' : PointedGMap G (GSuspension.pt ha) y₀,
      PointedGHomotopySet.mk G (GSuspension.add ha f f') = .mk G f + .mk G f') ∧
    Function.Injective P.degreeHom ∧
      ∀ (f : PointedGMap G (GSuspension.pt ha) y₀) (H : R), P.degreeHom (.mk G f) H =
        P.orientation.degree (P.representatives.subset H.2)
          (P.dim_above H (P.representatives.subset H.2)).1 f.toGMap :=
  ⟨fun _ _ ↦ rfl, P.classDegree_injective, fun _ _ ↦ rfl⟩

/-- **(4.17)** (p. 130) for finite `G ≠ 1`, if the trivial group belongs to `φ(G, ΣA, Y)`. Let `A_s`
be the singular part of `A` (with the base point). The degree `d` modulo `|G|` factors over the
restriction `r : [ΣA, Y]⁰_G → [ΣA_s, Y]⁰_G` and a homomorphism `α`, and the resulting square of
abelian groups is a pull-back: for `u` in `[ΣA_s, Y]⁰_G` and an integer `d` with `α(u) = d` in
`ℤ/|G|` there is exactly one `v` with `r(v) = u` and `d(v) = d`. The sum in the group
`[ΣA_s, Y]⁰_G` is given by the sum of maps, and `r` and `d` are homomorphisms. -/
theorem display_II_4_17 [Nontrivial G] (P : SuspensionHopf ha y₀ K n R)
    (h1 : (⊥ : Subgroup G) ∈ hopfSupport (GSuspension ha) Y n) :
    letI := P.addCommGroup
    letI := P.singularAddCommGroup
    (∀ g g' : PointedGMap G (GSuspension.pt (smul_singularPt ha)) y₀,
      PointedGHomotopySet.mk G (GSuspension.add (smul_singularPt ha) g g') =
        .mk G g + .mk G g') ∧
    (∀ v w, SuspensionHopf.restrict ha y₀ (v + w) =
      SuspensionHopf.restrict ha y₀ v + SuspensionHopf.restrict ha y₀ w) ∧
    (∀ v w, P.degree h1 (v + w) = P.degree h1 v + P.degree h1 w) ∧
    ∃ α : PointedGHomotopySet G (GSuspension.pt (smul_singularPt ha)) y₀ →+ ZMod (Nat.card G),
      (∀ v, α (SuspensionHopf.restrict ha y₀ v) = (P.degree h1 v : ZMod (Nat.card G))) ∧
      ∀ u (d : ℤ), α u = (d : ZMod (Nat.card G)) →
        ∃! v, SuspensionHopf.restrict ha y₀ v = u ∧ P.degree h1 v = d := by
  let := P.singularAddCommGroup
  obtain ⟨α, hα, h⟩ := P.exists_degree_pullback h1
  exact ⟨fun _ _ ↦ rfl, SuspensionHopf.restrict_add, P.degree_add h1, AddMonoidHom.mk' α hα, h⟩

/-- **Proposition (4.18)** (p. 130) for finite `G`. The cokernel of `φ` in (4.16) has order
`∏ |WH|`, the product over the conjugacy classes in `φ(G, ΣA, Y)`. -/
theorem proposition_II_4_18 [Fintype R] (P : SuspensionHopf ha y₀ K n R) :
    letI := P.addCommGroup
    Nat.card ((R → ℤ) ⧸ P.degreeHom.range) = ∏ H : R, Nat.card (NormalizerQuotient H.1) := by
  let := P.addCommGroup
  rw [P.range_degreeHom]
  exact P.index_degreeSubgroup

end TomDieck
