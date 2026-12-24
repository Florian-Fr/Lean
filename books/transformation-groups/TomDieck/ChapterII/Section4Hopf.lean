module

public import TopComb.GCW.HopfTheorem.Conjugation

/-!
# Chapter II, Section 4: the equivariant Hopf theorem

T. tom Dieck, *Transformation Groups*, Section II.4, pp. 125–127: the assumptions (4.10), Theorem
(4.11) and the remarks after it. The book works with a compact Lie group `G`; here `G` is a finite
group. Then all groups `WK` are finite and every `G`-complex has finite orbit type.

**The assumptions (4.10)** are `TopComb.HopfAssumptions`, for a `G`-complex `X`, a `G`-space `Y` and
integers `n(K) ≥ 0`.

* `Iso(X)` and `φ(G, X, Y)` are sets of subgroups, `TopComb.isotropyTypes` and
  `TopComb.hopfSupport`; they contain all groups of a conjugacy class.
* The dimension of `X^K` is at most `n(K)`.
* The space `Y^K` is nonempty and `(n(K) - 1)`-connected for `K` in `Iso(X)`. For `n(K) = 0` the
  condition `Y^K ≠ ∅` follows from (4.10)(iii), where `π₀(Y^K)` is a set of two elements if it does
  not have exactly one element.
* The conditions on `P(K)`, `M(K)` and `Q(K)` are stated for `n(K) > 0`, where reduced and ordinary
  cohomology agree.

**Theorem (4.11).** Part (i) is proved in general. Parts (ii) and (iii) are proved for `n(K) ≥ 2`,
and part (iv) if no `K` in `φ(G, X, Y)` has `n(K) = 1`: the obstruction theory of Section II.3 is
available for maps to `(n - 1)`-connected spaces with `n ≥ 2`. The condition `dim X^{>K} < n(K)` is
the inclusion of `X^{>K}` in the skeleton of dimension `n(K) - 1`, which is `skeletonLT (n K)`.
-/

@[expose] public section

noncomputable section

open TauCeti Set Topology unitInterval

namespace TomDieck

open TopComb

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace X]
  [TopologicalSpace Y] [ContinuousSMul G X] [ContinuousSMul G Y]
  {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {n : Subgroup G → ℕ} {H : Subgroup G}

/-- **(4.10)(iii), last statement** (p. 125): `Q(K) = Hⁿ(Y^K; ℤ) ≅ ℤ`, here for
`n = n(K) ≥ 2`. -/
theorem assumption_II_4_10_iii (A : HopfAssumptions K Y n) (hH : H ∈ hopfSupport X Y n)
    (h2 : 2 ≤ n H) : Nonempty (CohomologyOrientation (MulAction.fixedPoints H Y) (n H)) :=
  A.nonempty_target hH h2

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- **The degrees** (p. 126): `(f^K)^* z(K, Y) = d(f^K) z(K, X)`. -/
theorem degree_II_4_10 (O : HopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n)
    (h0 : 0 < n H) (f : GMap G X Y) :
    integralPullback (f.fixed H) (n H) (O.target H hH h0).generator =
      O.degree hH h0 f • (O.source H hH h0).generator :=
  O.degree_spec hH h0 f

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- **Orientations and conjugation** (p. 126). If `n(K)` depends only on the conjugacy class of `K`,
the orientations can be chosen such that `d(f^K) = d(f^L)` for all `G`-maps `f` and all conjugate
`K` and `L`. -/
theorem orientation_II_4_10 [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (O : HopfOrientation G X Y n) (hn : ∀ g H, n (mapConjSubgroup g H) = n H) :
    ∃ O' : HopfOrientation G X Y n, ∀ (g : G) (H : Subgroup G) (hH : H ∈ hopfSupport X Y n)
      (hH' : mapConjSubgroup g H ∈ hopfSupport X Y n) (h0 : 0 < n H)
      (h0' : 0 < n (mapConjSubgroup g H)) (f : GMap G X Y),
      O'.degree hH' h0' f = O'.degree hH h0 f :=
  O.exists_invariant hn

/-- **Theorem (4.11)(i)** (p. 126). If `X` and `Y` satisfy (4.10), the set `[X, Y]_G` is not
empty. -/
theorem theorem_II_4_11_i (A : HopfAssumptions K Y n) : Nonempty (GHomotopySet G X Y) :=
  A.nonempty_gHomotopySet

variable [Finite G] [T2Space X]

/-- **Theorem (4.11)(ii)** (p. 126) for finite `G` and `n(K) ≥ 2`. Let `f : X → Y` be a `G`-map and
`K` in `φ(G, X, Y)` with `dim X^{>K} < n(K)`. If `d ≡ d(f^K)` modulo `|WK|`, there is a `G`-map
`h : X → Y` such that `d(h^K) = d` and `h | X^{>K} = f | X^{>K}`. -/
theorem theorem_II_4_11_ii (A : HopfAssumptions K Y n) (O : HopfOrientation G X Y n)
    (hH : H ∈ hopfSupport X Y n) (h2 : 2 ≤ n H)
    (hdim : fixedAbove H X ⊆ K.skeletonLT (n H)) (f : GMap G X Y) (d : ℤ)
    (hd : d ≡ O.degree hH (by omega) f [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ h : GMap G X Y, O.degree hH (by omega) h = d ∧ ∀ x ∈ fixedAbove H X, h.1 x = f.1 x :=
  A.exists_degree_eq O hH h2 hdim f hd

/-- **Theorem (4.11)(iii)** (p. 126) for finite `G` and `n(K) ≥ 2`. Let `K` be in `φ(G, X, Y)`. If
the restrictions of the `G`-maps `f₀` and `f₁` to `X^{>K}` are homotopic as `WK`-maps
`X^{>K} → Y^K`, then `d(f₀^K) ≡ d(f₁^K)` modulo `|WK|`. The homotopy is given as a function on
`I × X^K` which is continuous on `I × X^{>K}`. The condition `dim X^{>K} < n(K)` is not needed. -/
theorem theorem_II_4_11_iii (A : HopfAssumptions K Y n) (O : HopfOrientation G X Y n)
    (hH : H ∈ hopfSupport X Y n) (h2 : 2 ≤ n H) (f₀ f₁ : GMap G X Y)
    (h : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y)
    (hc : ContinuousOn h (univ ×ˢ ((↑) ⁻¹' fixedAbove H X)))
    (hG : ∀ (w : NormalizerQuotient H) t, ∀ x : MulAction.fixedPoints H X,
      (x : X) ∈ fixedAbove H X → h (t, w • x) = w • h (t, x))
    (h0 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (0, x) = f₀.fixed H x)
    (h1 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (1, x) = f₁.fixed H x) :
    O.degree hH (by omega) f₀ ≡ O.degree hH (by omega) f₁
      [ZMOD Nat.card (NormalizerQuotient H)] :=
  A.degree_modEq O hH h2 f₀ f₁ h hc hG h0 h1

/-- **Theorem (4.11)(iv)** (p. 126) for finite `G`, if `n(K) ≠ 1` for all `K` in `φ(G, X, Y)`.
Suppose that `1 + dim X^{>K} < n(K)` for all `K` in `φ(G, X, Y)`. Two `G`-maps `f₀, f₁ : X → Y` are
`G`-homotopic if and only if `d(f₀^K) = d(f₁^K)` for all `K` in `φ(G, X, Y)`. As the dimension of
the empty set is `-1`, the condition includes `n(K) > 0`. -/
theorem theorem_II_4_11_iv (A : HopfAssumptions K Y n) (O : HopfOrientation G X Y n)
    (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H ∧ fixedAbove H X ⊆ K.skeletonLT (n H - 1))
    (hone : ∀ H ∈ hopfSupport X Y n, n H ≠ 1) (f₀ f₁ : GMap G X Y) :
    IsGHomotopic G f₀.1 f₁.1 ↔ ∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n),
      O.degree hH (hdim H hH).1 f₀ = O.degree hH (hdim H hH).1 f₁ :=
  A.isGHomotopic_iff O hdim hone f₀ f₁

/-- **Remark (i) after (4.11)** (p. 126). If `φ(G, X, Y)` is empty, all `G`-maps `X → Y` are
`G`-homotopic. -/
theorem remark_II_4_11_i (A : HopfAssumptions K Y n) (he : hopfSupport X Y n = ∅)
    (f₀ f₁ : GMap G X Y) : IsGHomotopic G f₀.1 f₁.1 :=
  A.isGHomotopic_of_hopfSupport_eq_empty he f₀ f₁

end TomDieck
