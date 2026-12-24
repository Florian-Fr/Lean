module

public import TopComb.EquivariantHopf.CircleTargets.Suspension
public import TopComb.GCW.HopfTheorem.DegreePullback

/-!
# Chapter II, Section 4: the case `n(K) = 1` of the equivariant Hopf theorem

T. tom Dieck, *Transformation Groups*, Section II.4, pp. 125–130, for a finite group `G`.

**Theorem (4.11).** `TomDieck.ChapterII.Section4Hopf` contains the statements (ii) and (iii) for
`n(K) ≥ 2`, and (iv) if no group `K` in `φ(G, X, Y)` has `n(K) = 1`. Here the statements are proved
for all `n(K) ≥ 1`. If `n(K) = 1`, the space `X^K` is a graph with `H¹(X^K; ℤ) ≅ ℤ`, and `Y^K` is
path connected with `π₁(Y^K) ≅ ℤ`; the higher homotopy groups of `Y^K` are arbitrary. In (ii) the
condition `dim X^{>K} < 1` says that `X^{>K}` is discrete, and in (iv) the condition
`1 + dim X^{>K} < 1` says that `X^{>K}` is empty. The book assumes `n(K) > 0` in (ii) and (iii), and
the condition in (iv) implies it.

**(4.16)–(4.18).** Here `Y^G` is simply connected and `X = ΣA` has a fixed point. Together with
`1 + dim X^{>K} < n(K)` this implies `n(K) ≠ 1` for all `K` in `φ(G, X, Y)`. Hence the assumption
`n(K) ≠ 1` in `TomDieck.ChapterII.Section4Congruences` can be omitted.
-/

@[expose] public section

noncomputable section

open TauCeti Set Topology unitInterval

namespace TomDieck

open TopComb

section Theorem411

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace X]
  [TopologicalSpace Y] [ContinuousSMul G X] [ContinuousSMul G Y]
  {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {n : Subgroup G → ℕ} {H : Subgroup G}

/-- **(4.10)(iii), last statement** (p. 125): `Q(K) = Hⁿ(Y^K; ℤ) ≅ ℤ` for `n = n(K) ≥ 1`. -/
theorem assumption_II_4_10_iii_general (A : HopfAssumptions K Y n) (hH : H ∈ hopfSupport X Y n)
    (h0 : 0 < n H) : Nonempty (CohomologyOrientation (MulAction.fixedPoints H Y) (n H)) :=
  A.nonempty_target_of_pos hH h0

variable [Finite G] [T2Space X]

/-- **Theorem (4.11)(ii)** (p. 126) for finite `G` and `n(K) ≥ 1`. Let `f : X → Y` be a `G`-map and
`K` in `φ(G, X, Y)` with `dim X^{>K} < n(K)`. If `d ≡ d(f^K)` modulo `|WK|`, there is a `G`-map
`h : X → Y` such that `d(h^K) = d` and `h | X^{>K} = f | X^{>K}`. -/
theorem theorem_II_4_11_ii_general (A : HopfAssumptions K Y n) (O : HopfOrientation G X Y n)
    (hH : H ∈ hopfSupport X Y n) (h0 : 0 < n H)
    (hdim : fixedAbove H X ⊆ K.skeletonLT (n H)) (f : GMap G X Y) (d : ℤ)
    (hd : d ≡ O.degree hH h0 f [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ h : GMap G X Y, O.degree hH h0 h = d ∧ ∀ x ∈ fixedAbove H X, h.1 x = f.1 x :=
  A.exists_degree_eq_of_pos O hH h0 hdim f hd

/-- **Theorem (4.11)(iii)** (p. 126) for finite `G` and `n(K) ≥ 1`. Let `K` be in `φ(G, X, Y)`. If
the restrictions of the `G`-maps `f₀` and `f₁` to `X^{>K}` are homotopic as `WK`-maps
`X^{>K} → Y^K`, then `d(f₀^K) ≡ d(f₁^K)` modulo `|WK|`. The homotopy is given as a function on
`I × X^K` which is continuous on `I × X^{>K}`. The condition `dim X^{>K} < n(K)` is not needed. -/
theorem theorem_II_4_11_iii_general (A : HopfAssumptions K Y n) (O : HopfOrientation G X Y n)
    (hH : H ∈ hopfSupport X Y n) (hn : 0 < n H) (f₀ f₁ : GMap G X Y)
    (h : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y)
    (hc : ContinuousOn h (univ ×ˢ ((↑) ⁻¹' fixedAbove H X)))
    (hG : ∀ (w : NormalizerQuotient H) t, ∀ x : MulAction.fixedPoints H X,
      (x : X) ∈ fixedAbove H X → h (t, w • x) = w • h (t, x))
    (h0 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (0, x) = f₀.fixed H x)
    (h1 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (1, x) = f₁.fixed H x) :
    O.degree hH hn f₀ ≡ O.degree hH hn f₁ [ZMOD Nat.card (NormalizerQuotient H)] :=
  A.degree_modEq_of_pos O hH hn f₀ f₁ h hc hG h0 h1

/-- **Theorem (4.11)(iv)** (p. 126) for finite `G`. Suppose that `1 + dim X^{>K} < n(K)` for all `K`
in `φ(G, X, Y)`. Two `G`-maps `f₀, f₁ : X → Y` are `G`-homotopic if and only if
`d(f₀^K) = d(f₁^K)` for all `K` in `φ(G, X, Y)`. As the dimension of the empty set is `-1`, the
condition includes `n(K) > 0`. -/
theorem theorem_II_4_11_iv_general (A : HopfAssumptions K Y n) (O : HopfOrientation G X Y n)
    (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H ∧ fixedAbove H X ⊆ K.skeletonLT (n H - 1))
    (f₀ f₁ : GMap G X Y) :
    IsGHomotopic G f₀.1 f₁.1 ↔ ∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n),
      O.degree hH (hdim H hH).1 f₀ = O.degree hH (hdim H hH).1 f₁ :=
  A.isGHomotopic_iff_of_pos O hdim f₀ f₁

end Theorem411

section Suspension

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] {A : Type}
  [MulAction G A] [TopologicalSpace A] [T2Space A] [ContinuousSMul G A] {a₀ : A} {Y : Type}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  {ha : ∀ g : G, g • a₀ = a₀} {K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}}
  {n : Subgroup G → ℕ} {R : Set (Subgroup G)}

omit [DiscreteTopology G] [Finite G] [T2Space A] [ContinuousSMul G Y] in
/-- **The assumptions for (4.16)–(4.18)** (p. 129): if `Y^G` is simply connected and
`1 + dim X^{>K} < n(K)` for `X = ΣA` and a group `K` in `φ(G, X, Y)`, then `n(K) ≠ 1`. -/
theorem assumption_II_4_16_ne_one (hY : SimplyConnectedSpace (MulAction.fixedPoints G Y))
    {H : Subgroup G} (hH : H ∈ hopfSupport (GSuspension ha) Y n)
    (hdim : fixedAbove H (GSuspension ha) ⊆ (GSuspension.complex ha K).skeletonLT (n H - 1)) :
    n H ≠ 1 :=
  ne_one_of_simplyConnected (GSuspension.complex ha K) (GSuspension.smul_pt ha) hY hH hdim

variable (B : HopfAssumptions (GSuspension.complex ha K) Y n)
  (O : HopfOrientation G (GSuspension ha) Y n) (hn : ∀ g H, n (mapConjSubgroup g H) = n H)
  (hdim : ∀ H ∈ hopfSupport (GSuspension ha) Y n, 0 < n H ∧
    fixedAbove H (GSuspension ha) ⊆ (GSuspension.complex ha K).skeletonLT (n H - 1))
  (hy : y₀ ∈ MulAction.fixedPoints G Y) (hY : SimplyConnectedSpace (MulAction.fixedPoints G Y))
  (hR : HopfRepresentatives (GSuspension ha) Y n R)

/-- **(4.16)** (p. 130) for finite `G`, without the condition `n(K) ≠ 1`. The degrees define an
injective homomorphism `φ : [ΣA, Y]⁰_G → ∏_{(H)} ℤ`, `[f] ↦ (d(f^H))`, the product over the
conjugacy classes in `φ(G, ΣA, Y)`. -/
theorem display_II_4_16_general :
    letI P := SuspensionHopf.ofSimplyConnected B O hn hdim hy hY hR
    letI := P.addCommGroup
    ∃ φ : PointedGHomotopySet G (GSuspension.pt ha) y₀ →+ (R → ℤ), Function.Injective φ ∧
      (∀ f f' : PointedGMap G (GSuspension.pt ha) y₀,
        PointedGHomotopySet.mk G (GSuspension.add ha f f') = .mk G f + .mk G f') ∧
      ∀ (f : PointedGMap G (GSuspension.pt ha) y₀) (H : R), φ (.mk G f) H =
        O.degree (hR.subset H.2) (hdim H (hR.subset H.2)).1 f.toGMap :=
  letI P := SuspensionHopf.ofSimplyConnected B O hn hdim hy hY hR
  letI := P.addCommGroup
  ⟨P.degreeHom, P.classDegree_injective, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- **(4.17)** (p. 130) for finite `G ≠ 1`, without the condition `n(K) ≠ 1`, if the trivial group
belongs to `φ(G, ΣA, Y)`. Let `A_s` be the singular part of `A`. There is a homomorphism `α` such
that the restriction `r : [ΣA, Y]⁰_G → [ΣA_s, Y]⁰_G`, the degree `d`, the map `α` and the reduction
`ℤ → ℤ/|G|` form a pull-back square. -/
theorem display_II_4_17_general [Nontrivial G]
    (h1 : (⊥ : Subgroup G) ∈ hopfSupport (GSuspension ha) Y n) :
    letI P := SuspensionHopf.ofSimplyConnected B O hn hdim hy hY hR
    letI := P.singularAddCommGroup
    ∃ α : PointedGHomotopySet G (GSuspension.pt (smul_singularPt ha)) y₀ →+ ZMod (Nat.card G),
      (∀ v, α (SuspensionHopf.restrict ha y₀ v) = (P.degree h1 v : ZMod (Nat.card G))) ∧
      ∀ u (d : ℤ), α u = (d : ZMod (Nat.card G)) →
        ∃! v, SuspensionHopf.restrict ha y₀ v = u ∧ P.degree h1 v = d := by
  let P := SuspensionHopf.ofSimplyConnected B O hn hdim hy hY hR
  let := P.singularAddCommGroup
  obtain ⟨α, hα, h⟩ := P.exists_degree_pullback h1
  exact ⟨AddMonoidHom.mk' α hα, h⟩

/-- **Proposition (4.18)** (p. 130) for finite `G`, without the condition `n(K) ≠ 1`. The cokernel
of `φ` in (4.16) has order `∏ |WH|`, the product over the conjugacy classes in `φ(G, ΣA, Y)`. -/
theorem proposition_II_4_18_general [Fintype R] :
    letI P := SuspensionHopf.ofSimplyConnected B O hn hdim hy hY hR
    letI := P.addCommGroup
    Nat.card ((R → ℤ) ⧸ P.degreeHom.range) = ∏ H : R, Nat.card (NormalizerQuotient H.1) := by
  let P := SuspensionHopf.ofSimplyConnected B O hn hdim hy hY hR
  let := P.addCommGroup
  rw [P.range_degreeHom]
  exact P.index_degreeSubgroup

end Suspension

end TomDieck
