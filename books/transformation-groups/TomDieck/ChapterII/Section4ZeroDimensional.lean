module

public import TomDieck.ChapterII.Section4Circles
public import TopComb.EquivariantHopf.ZeroDimensional.Classification
public import TopComb.EquivariantHopf.ZeroDimensional.Orientations
public import TopComb.EquivariantHopf.ZeroDimensional.Suspension

/-!
# Chapter II, Section 4: the theorem of Hopf for groups `K` with `n(K) = 0`

T. tom Dieck, *Transformation Groups*, Section II.4, (4.10), (4.11) and p. 129, for a finite group
`G`. The statements for `n(K) > 0` are in `Section4Hopf.lean`, `Section4Circles.lean` and
`Section4Stabilization.lean`.

**The assumptions (4.10).** `TopComb.ZeroHopfAssumptions K Y n` contains all conditions of (4.10).
For `K` in `φ(G, X, Y)` with `n(K) = 0` these are: `P(K) = H̃⁰(X^K; ℤ) ≅ ℤ`, the set `π₀(Y^K)` has
two elements, and `P(K)` and `Q(K) = H̃⁰(Y^K; ℤ)` are isomorphic `WK`-modules. The reduced group
`H̃⁰(U; ℤ)` is `TopComb.reducedCohomologyZero U`, the cokernel of `H⁰(pt; ℤ) → H⁰(U; ℤ)`. The space
`X^K` is required to have dimension at most `n(K)`, and `Y^K` is required to be nonempty for all
isotropy groups `K` of `X`, as before; without the second condition there is no `G`-map `X → Y`.

**What (4.11) contains for `n(K) = 0`.** Part (i) contains all groups. Parts (ii) and (iii) are
stated for the groups `K` with `n(K) > 0`; other groups `L` in `φ(G, X, Y)` may have `n(L) = 0`. In
(iv) the hypothesis `1 + dim X^{>K} < n(K)` implies `n(K) > 0`, as the empty set has dimension `-1`.
These statements are collected in `theorem_II_4_11_all`.

**What holds in addition for `n(K) = 0`.**

* The space `X^K` is discrete with two points, and `|WK| ≤ 2`. An element `w ≠ 1` of `WK`
  interchanges the points of `X^K` and the path components of `Y^K`.
* The degree `d(f^K)` is `-1`, `0` or `1`.
* The congruence of (iii) holds for all `G`-maps `f₀`, `f₁`.
* The conclusion of (ii) holds for the integers `d = -1, 0, 1` if `X^{>K} = ∅`.
* In (iv) one can admit groups `K` with `n(K) = 0` if the degree `d(f^K)` is replaced by the map
  `π₀(f^K)`. The degree determines `π₀(f^K)` if it is not zero, and this is the case for `WK ≠ 1`.
  Two maps of degree zero need not be homotopic (`example_II_4_11_iv_zero`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TomDieck

open TopComb

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {X Y : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {n : Subgroup G → ℕ}
  {H : Subgroup G}

section Assumptions

/-- **(4.10)(iii), last statement** (p. 125), for `n(K) = 0`: `Q(K) = H̃⁰(Y^K; ℤ) ≅ ℤ`. -/
theorem assumption_II_4_10_iii_zero (A : ZeroHopfAssumptions K Y n) (hH : H ∈ hopfSupport X Y n)
    (h0 : n H = 0) : Nonempty (ReducedOrientation (MulAction.fixedPoints H Y)) :=
  A.nonempty_target_zero hH h0

/-- **The meaning of `H̃⁰(U; ℤ) ≅ ℤ`** (p. 125): this holds if and only if `U` has two path
components. -/
theorem assumption_II_4_10_components (U : Type) [TopologicalSpace U] :
    Nonempty (reducedCohomologyZero U ≃ₗ[ℤ] ℤ) ↔ Nat.card (ZerothHomotopy U) = 2 :=
  nonempty_reducedOrientation_iff U

/-- **The assumptions (4.10) for `n(K) = 0`** (p. 125). Let `K` be in `φ(G, X, Y)` with `n(K) = 0`.
Then `X^K` is a discrete space with two points, and an element `w ≠ 1` of `WK` interchanges the
points of `X^K` and the path components of `Y^K`. -/
theorem assumption_II_4_10_zero [T2Space X] (A : ZeroHopfAssumptions K Y n)
    (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0) :
    DiscreteTopology (MulAction.fixedPoints H X) ∧ Nat.card (MulAction.fixedPoints H X) = 2 ∧
      ∀ w : NormalizerQuotient H, w ≠ 1 → (∀ x : MulAction.fixedPoints H X, w • x ≠ x) ∧
        ∀ y : MulAction.fixedPoints H Y, ¬ Joined (w • y) y :=
  ⟨A.discreteTopology hH.1 h0, A.card_fixedPoints hH h0, fun _ hw ↦
    ⟨A.smul_ne hH h0 hw, A.not_joined_smul hH h0 hw⟩⟩

/-- **The group `WK` for `n(K) = 0`** (p. 125): `|WK| ≤ 2`. -/
theorem assumption_II_4_10_zero_weyl [T2Space X] (A : ZeroHopfAssumptions K Y n)
    (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0) : Nat.card (NormalizerQuotient H) ≤ 2 :=
  A.card_normalizerQuotient_le hH h0

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- **The degrees** (p. 126) for `n(K) = 0`: `(f^K)^* z(K, Y) = d(f^K) z(K, X)` in `H̃⁰(X^K; ℤ)`,
and `d(f^K)` is `-1`, `0` or `1`. -/
theorem degree_II_4_10_zero (O : ZeroHopfOrientation G X Y n) (hH : H ∈ hopfSupport X Y n)
    (h0 : n H = 0) (f : GMap G X Y) :
    reducedPullback (f.fixed H) (O.target H hH h0).generator =
        O.degree hH h0 f • (O.source H hH h0).generator ∧
      (O.degree hH h0 f = -1 ∨ O.degree hH h0 f = 0 ∨ O.degree hH h0 f = 1) :=
  ⟨O.degree_spec hH h0 f, O.degree_mem hH h0 f⟩

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G X] [ContinuousSMul G Y] in
/-- **Orientations and conjugation** (p. 126), for `n(K) = 0`. If `n(K)` depends only on the
conjugacy class of `K`, the orientations can be chosen such that `d(f^K) = d(f^L)` for all `G`-maps
`f` and all conjugate `K` and `L`. -/
theorem orientation_II_4_10_zero [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (O : ZeroHopfOrientation G X Y n) (hn : ∀ g H, n (mapConjSubgroup g H) = n H) :
    ∃ O' : ZeroHopfOrientation G X Y n, ∀ (g : G) (H : Subgroup G) (hH : H ∈ hopfSupport X Y n)
      (hH' : mapConjSubgroup g H ∈ hopfSupport X Y n) (h0 : n H = 0)
      (h0' : n (mapConjSubgroup g H) = 0) (f : GMap G X Y),
      O'.degree hH' h0' f = O'.degree hH h0 f :=
  O.exists_invariant hn

end Assumptions

section Theorem411

variable [Finite G] [T2Space X]

/-- **Theorem (4.11)** (p. 126) for finite `G`, with the assumptions (4.10) including the groups `L`
in `φ(G, X, Y)` with `n(L) = 0`.

(i) The set `[X, Y]_G` is not empty.

(ii) Let `K` be in `φ(G, X, Y)` with `n(K) > 0` and `dim X^{>K} < n(K)`. If `d ≡ d(f^K)` modulo
`|WK|`, there is a `G`-map `h` with `d(h^K) = d` which agrees with `f` on `X^{>K}`.

(iii) Let `K` be in `φ(G, X, Y)` with `n(K) > 0`. If the restrictions of `f₀` and `f₁` to `X^{>K}`
are homotopic as `WK`-maps, then `d(f₀^K) ≡ d(f₁^K)` modulo `|WK|`.

(iv) If `1 + dim X^{>K} < n(K)` for all `K` in `φ(G, X, Y)`, then `f₀` and `f₁` are `G`-homotopic if
and only if `d(f₀^K) = d(f₁^K)` for all `K` in `φ(G, X, Y)`. -/
theorem theorem_II_4_11_all (A : ZeroHopfAssumptions K Y n) (O : HopfOrientation G X Y n) :
    Nonempty (GHomotopySet G X Y) ∧
    (∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : 0 < n H),
      fixedAbove H X ⊆ K.skeletonLT (n H) → ∀ (f : GMap G X Y) (d : ℤ),
      d ≡ O.degree hH h0 f [ZMOD Nat.card (NormalizerQuotient H)] →
      ∃ h : GMap G X Y, O.degree hH h0 h = d ∧ ∀ x ∈ fixedAbove H X, h.1 x = f.1 x) ∧
    (∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : 0 < n H) (f₀ f₁ : GMap G X Y)
      (h : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y),
      ContinuousOn h (univ ×ˢ ((↑) ⁻¹' fixedAbove H X)) →
      (∀ (w : NormalizerQuotient H) t, ∀ x : MulAction.fixedPoints H X,
        (x : X) ∈ fixedAbove H X → h (t, w • x) = w • h (t, x)) →
      (∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (0, x) = f₀.fixed H x) →
      (∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (1, x) = f₁.fixed H x) →
      O.degree hH h0 f₀ ≡ O.degree hH h0 f₁ [ZMOD Nat.card (NormalizerQuotient H)]) ∧
    ∀ (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H ∧ fixedAbove H X ⊆ K.skeletonLT (n H - 1))
      (f₀ f₁ : GMap G X Y), IsGHomotopic G f₀.1 f₁.1 ↔
        ∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n),
          O.degree hH (hdim H hH).1 f₀ = O.degree hH (hdim H hH).1 f₁ :=
  ⟨A.nonempty_gHomotopySet,
    fun _ hH h0 hdim f d hd ↦ theorem_II_4_11_ii_general A.1 O hH h0 hdim f d hd,
    fun _ hH h0 f₀ f₁ h hc hG h0' h1 ↦
      theorem_II_4_11_iii_general A.1 O hH h0 f₀ f₁ h hc hG h0' h1,
    fun hdim f₀ f₁ ↦ theorem_II_4_11_iv_general A.1 O hdim f₀ f₁⟩

/-- **Theorem (4.11)(ii) for `n(K) = 0`** (p. 126). Let `f : X → Y` be a `G`-map and `K` in
`φ(G, X, Y)` with `n(K) = 0` and `dim X^{>K} < n(K)`, that is, `X^{>K} = ∅`. If `d` is `-1`, `0` or
`1` and `d ≡ d(f^K)` modulo `|WK|`, there is a `G`-map `h : X → Y` with `d(h^K) = d`. Other integers
`d` are not degrees (`degree_II_4_10_zero`). -/
theorem theorem_II_4_11_ii_zero (A : ZeroHopfAssumptions K Y n) (O : ZeroHopfOrientation G X Y n)
    (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0) (hdim : fixedAbove H X ⊆ K.skeletonLT (n H))
    (f : GMap G X Y) (d : ℤ) (hd1 : d = -1 ∨ d = 0 ∨ d = 1)
    (hd : d ≡ O.degree hH h0 f [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ h : GMap G X Y, O.degree hH h0 h = d := by
  refine A.exists_degree_eq O hH h0 (subset_empty_iff.1 ?_) f hd1 hd
  rwa [h0, K.skeletonLT_zero] at hdim

/-- **Theorem (4.11)(iii) for `n(K) = 0`** (p. 126). If `K` is in `φ(G, X, Y)` with `n(K) = 0`, then
`d(f₀^K) ≡ d(f₁^K)` modulo `|WK|` for all `G`-maps `f₀, f₁ : X → Y`. -/
theorem theorem_II_4_11_iii_zero (A : ZeroHopfAssumptions K Y n) (O : ZeroHopfOrientation G X Y n)
    (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0) (f₀ f₁ : GMap G X Y) :
    O.degree hH h0 f₀ ≡ O.degree hH h0 f₁ [ZMOD Nat.card (NormalizerQuotient H)] :=
  A.degree_modEq O hH h0 f₀ f₁

/-- **Theorem (4.11)(iv) with groups `K` such that `n(K) = 0`** (p. 126). Suppose that
`1 + dim X^{>K} < n(K)` for all `K` in `φ(G, X, Y)` with `n(K) > 0`. Two `G`-maps `f₀, f₁ : X → Y`
are `G`-homotopic if and only if `d(f₀^K) = d(f₁^K)` for these `K` and, for all `K` in `φ(G, X, Y)`
with `n(K) = 0`, the maps `f₀^K` and `f₁^K` induce the same map `π₀(X^K) → π₀(Y^K)`. -/
theorem theorem_II_4_11_iv_zero (A : ZeroHopfAssumptions K Y n) (O : HopfOrientation G X Y n)
    (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H → fixedAbove H X ⊆ K.skeletonLT (n H - 1))
    (f₀ f₁ : GMap G X Y) : IsGHomotopic G f₀.1 f₁.1 ↔
      (∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : 0 < n H),
        O.degree hH h0 f₀ = O.degree hH h0 f₁) ∧
      ∀ H ∈ hopfSupport X Y n, n H = 0 → ∀ x : MulAction.fixedPoints H X,
        Joined (f₀.fixed H x) (f₁.fixed H x) :=
  A.isGHomotopic_iff_joined O hdim f₀ f₁

/-- **Theorem (4.11)(iv) with degrees for `n(K) = 0`** (p. 126). Suppose that
`1 + dim X^{>K} < n(K)` for all `K` in `φ(G, X, Y)` with `n(K) > 0`, and that `WK ≠ 1` or
`d(f₀^K) ≠ 0` for all `K` in `φ(G, X, Y)` with `n(K) = 0`. Then `f₀` and `f₁` are `G`-homotopic if
and only if `d(f₀^K) = d(f₁^K)` for all `K` in `φ(G, X, Y)`. -/
theorem theorem_II_4_11_iv_zero_degree (A : ZeroHopfAssumptions K Y n)
    (O : HopfOrientation G X Y n) (O' : ZeroHopfOrientation G X Y n)
    (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H → fixedAbove H X ⊆ K.skeletonLT (n H - 1))
    (f₀ f₁ : GMap G X Y)
    (hW : ∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0),
      Nontrivial (NormalizerQuotient H) ∨ O'.degree hH h0 f₀ ≠ 0) :
    IsGHomotopic G f₀.1 f₁.1 ↔
      (∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : 0 < n H),
        O.degree hH h0 f₀ = O.degree hH h0 f₁) ∧
      ∀ (H : Subgroup G) (hH : H ∈ hopfSupport X Y n) (h0 : n H = 0),
        O'.degree hH h0 f₀ = O'.degree hH h0 f₁ :=
  A.isGHomotopic_iff_degree O O' hdim f₀ f₁ hW

end Theorem411

/-- **An example for (4.11)(iv) with `n(K) = 0`** (p. 126). For every discrete group `G` there are a
`G`-complex `X` and a `G`-space `Y` which satisfy (4.10) with `n = 0`, namely two points with
trivial action, and `G`-maps `f₀, f₁ : X → Y` such that `d(f₀^K) = d(f₁^K) = 0` for all `K` in
`φ(G, X, Y)`, but `f₀` and `f₁` are not `G`-homotopic. -/
theorem example_II_4_11_iv_zero (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    ∃ K : RelGCWComplex.{0, 0} G (univ : Set SuspensionPole) ∅,
      ZeroHopfAssumptions K SuspensionPole (fun _ ↦ 0) ∧
      ∃ f₀ f₁ : GMap G SuspensionPole SuspensionPole,
        (∀ (O : ZeroHopfOrientation G SuspensionPole SuspensionPole fun _ ↦ 0) (H : Subgroup G)
          (hH : H ∈ hopfSupport SuspensionPole SuspensionPole fun _ ↦ 0),
          O.degree hH rfl f₀ = 0 ∧ O.degree hH rfl f₁ = 0) ∧ ¬ IsGHomotopic G f₀.1 f₁.1 :=
  ⟨TwoPoints.complex G, TwoPoints.assumptions, TwoPoints.exists_not_isGHomotopic⟩

section Suspension

/-- **The hypotheses (4.10) for the suspensions** (p. 129) for a discrete group `G`. If `X` and `Y`
satisfy (4.10), then `Σᵏ⁺²(σX)` and `Σᵏ⁺²(σY)` satisfy (4.10). The groups `K` in `φ(G, X, Y)` with
`n(K) = 0` are included. The dimensions are `n(K) + k + 3`, and `k + 2` for `K = G` if
`X^G = ∅`. -/
theorem unnumbered_II_4_p129_hypotheses_zero (A : ZeroHopfAssumptions K Y n) (k : ℕ) :
    ZeroHopfAssumptions (suspendedComplex K (k + 1)) (iteratedSuspension G Y (k + 2)).carrier
      (suspendedDimension X n (k + 2)) :=
  A.iteratedSuspension k

/-- **The set `φ(G, Σᵏ⁺²(σX), Σᵏ⁺²(σY))`** (p. 129) consists of the groups in `φ(G, X, Y)`,
including those with `n(K) = 0`, and, if `X^G = Y^G = ∅`, of the group `G`. -/
theorem unnumbered_II_4_p129_support_zero (A : ZeroHopfAssumptions K Y n) (k : ℕ)
    (H : Subgroup G) :
    H ∈ hopfSupport (iteratedSuspension G X (k + 2)).carrier
        (iteratedSuspension G Y (k + 2)).carrier (suspendedDimension X n (k + 2)) ↔
      H ∈ hopfSupport X Y n ∨ (H = ⊤ ∧ IsEmpty (MulAction.fixedPoints H X) ∧
        IsEmpty (MulAction.fixedPoints H Y)) :=
  A.mem_hopfSupport_iteratedSuspension_iff k H

omit [DiscreteTopology G] in
/-- **Suspension and degrees** (p. 130) for `n(K) = 0` and a locally compact group `G`:
`d((Σᵏ(σf))^K) = d(f^K)`, if the orientations in `Hᵏ⁺¹((Σᵏ(σX))^K; ℤ)` and `Hᵏ⁺¹((Σᵏ(σY))^K; ℤ)`
correspond to those in `H̃⁰(X^K; ℤ)` and `H̃⁰(Y^K; ℤ)` under suspension. -/
theorem unnumbered_II_4_p130_degree_zero [LocallyCompactSpace G]
    (oX : ReducedOrientation (MulAction.fixedPoints H X))
    (oY : ReducedOrientation (MulAction.fixedPoints H Y)) (f : GMap G X Y) (k : ℕ) :
    mapDegree (oX.iterated k) (oY.iterated k) ((iteratedSuspensionMap f k).toGMap.fixed H) =
      reducedDegree oX oY (f.fixed H) :=
  mapDegree_reducedIterated oX oY f k

end Suspension

end TomDieck
