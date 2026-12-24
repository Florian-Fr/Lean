module

public import TomDieck.ChapterII.Section4Sequences
public import TopComb.EquivariantHopf.CircleTargets.Obstruction
public import TopComb.EquivariantHopf.SuspendedPairs.MapCongruences

/-!
# Chapter II, Section 4: suspended pairs and the primary obstruction in degree 1

T. tom Dieck, *Transformation Groups*, Section II.4, pp. 122–123 and 129–130.

**The primary obstruction for `n(H) = 1`.** `Section4Sequences.lean` treats the displays (4.1)–(4.3)
for `n(H) ≥ 2`. For `n(H) = 1` the condition (4.1) says that `Y^H` is path connected and
`1`-simple, that is, that its fundamental group is commutative. The coefficients `π₁(Y^H)` are
written as `H₁(Y^H; ℤ)`. As before `G` is a finite group. The obstruction
`TomDieck.primaryObstructionOfTarget` is defined for all `n = m + 1 ≥ 1`.

**Suspended pairs.** The pointed `G`-space `Σᵏ(σX)` is `TopComb.iteratedSuspension G X k`, as in
`Section4Suspensions.lean`. If `X` is a `G`-complex, then `Σᵏ(σX)` is one
(`TopComb.suspendedComplex`). The hypotheses (4.10) for `X` and `Y` with the dimensions `n(K)` are
`TopComb.HopfAssumptions K Y n`. The dimensions for the suspensions are
`TopComb.suspendedDimension X n k`, which is `n(K) + k + 1` if `X^K ≠ ∅` and `k` if `X^K = ∅`.

**Congruences on `[X, Y]_G`.** The dimension hypothesis `1 + dim X^{>K} < n(K)` for the groups `K`
in `φ(G, X, Y)` is written as in (4.16): `n(K) > 0` and `X^{>K}` lies in the skeleton of dimension
`n(K) - 2`. The degrees `d(f^K)` for a set `R` of representatives of the conjugacy classes in
`φ(G, X, Y)` are `TopComb.HopfOrientation.degrees`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TomDieck

open TopComb RelGCWComplex Fundamental

attribute [local instance 2000] ModuleCat.instLinear

section Obstruction

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [ContinuousSMul G X] [ContinuousSMul G Y]
  (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (H : Subgroup G) {m : ℕ}

/-- The constant homotopy on `X^{>H}` between maps `f^H` and `h^H` which agree there. -/
def baseConstantOfTarget (f h : GMap G X Y)
    (hfh : ∀ x ∈ MulAction.fixedPoints H X, MulAction.stabilizer G x ≠ H → f.1 x = h.1 x) :
    ((weylComplex K H).ofWhole (f.fixed H) (fixedPointsMap_smul f.1 f.2 H) (m + 1)).baseMap.Homotopy
      ((weylComplex K H).ofWhole (h.fixed H) (fixedPointsMap_smul h.1 h.2 H) (m + 1)).baseMap where
  toFun p := f.fixed H p.2.1
  continuous_toFun := by fun_prop
  map_zero_left _ := rfl
  map_one_left x := Subtype.ext (hfh x.1 x.1.2 ((base_weylComplex H).le x.2))

section Target

variable [Nonempty (MulAction.fixedPoints H Y)]
  (hY : HurewiczTarget (MulAction.fixedPoints H Y) (m + 1)) (f h : GMap G X Y)
  (hfh : ∀ x ∈ MulAction.fixedPoints H X, MulAction.stabilizer G x ≠ H → f.1 x = h.1 x)

include hY hfh in
theorem exists_belowHomotopy_weylComplex :
    ∃ k : ((weylComplex K H).ofWhole (f.fixed H) (fixedPointsMap_smul f.1 f.2 H)
        (m + 1)).BelowHomotopy
        ((weylComplex K H).ofWhole (h.fixed H) (fixedPointsMap_smul h.1 h.2 H) (m + 1)),
      ∀ t x, k.atBase t x = f.fixed H x.1 :=
  (weylComplex K H).exists_belowHomotopy (free_weylComplex H) hY.connected _ _
    (baseConstantOfTarget K H f h hfh) fun w _ x ↦ fixedPointsMap_smul f.1 f.2 H w x.1

/-- **The primary obstruction (4.2)** (p. 123)
`γ(f^H, h^H) ∈ 𝔥ⁿ_{WH}(X^H, X^{>H}; πₙ(Y^H))` for all `n = m + 1 ≥ 1` and `G`-maps `f`, `h` which
agree on `X^{>H}`. -/
def primaryObstructionOfTarget :
    (weylComplex K H).cellularCohomology ℤ
      (homologyRep (NormalizerQuotient H) ℤ (MulAction.fixedPoints H Y) (m + 1)) (m + 1) :=
  (exists_belowHomotopy_weylComplex K H hY f h hfh).choose.gammaExtended
    ((weylComplex K H).ofWhole_extendable _ (fixedPointsMap_smul f.1 f.2 H) _)
    ((weylComplex K H).ofWhole_extendable _ (fixedPointsMap_smul h.1 h.2 H) _)

/-- Every homotopy on the skeleton of dimension `n - 1` which is constant on `X^{>H}` computes the
primary obstruction (4.2). -/
theorem primaryObstructionOfTarget_eq
    (k : ((weylComplex K H).ofWhole (f.fixed H) (fixedPointsMap_smul f.1 f.2 H)
        (m + 1)).BelowHomotopy
        ((weylComplex K H).ofWhole (h.fixed H) (fixedPointsMap_smul h.1 h.2 H) (m + 1)))
    (hk : ∀ t x, k.atBase t x = f.fixed H x.1) :
    primaryObstructionOfTarget K H hY f h hfh = k.gammaExtended
      ((weylComplex K H).ofWhole_extendable _ (fixedPointsMap_smul f.1 f.2 H) _)
      ((weylComplex K H).ofWhole_extendable _ (fixedPointsMap_smul h.1 h.2 H) _) :=
  hY.gammaExtended_eq_of_eqOnBase (free_weylComplex H) _ k _ _ fun t x ↦
    ((exists_belowHomotopy_weylComplex K H hY f h hfh).choose_spec t x).trans (hk t x).symm

/-- **Displays (4.1)–(4.3)** (p. 123) for all `n = m + 1 ≥ 1`. -/
theorem display_II_4_2_target (hX : MulAction.fixedPoints H X ⊆ K.skeletonLT (m + 2)) :
    primaryObstructionOfTarget K H hY f h hfh = 0 ↔
      ∃ F : C(I × MulAction.fixedPoints H X, MulAction.fixedPoints H Y),
        (∀ (w : NormalizerQuotient H) t x, F (t, w • x) = w • F (t, x)) ∧
        (∀ x, F (0, x) = f.fixed H x) ∧ (∀ x, F (1, x) = h.fixed H x) ∧
        ∀ t (x : MulAction.fixedPoints H X), MulAction.stabilizer G (x : X) ≠ H →
          F (t, x) = f.fixed H x := by
  have hd : univ ⊆ (weylComplex K H).skeletonLT (m + 2) :=
    (K.isSubcomplex_of_isClosedFamily isClosedFamily_aboveFamily).univ_subset_weylRel H hX
  have hk := (exists_belowHomotopy_weylComplex K H hY f h hfh).choose_spec
  refine (hY.gammaExtended_zero_iff (free_weylComplex H) _ _ _).trans ?_
  constructor
  · rintro ⟨F, hF, hFb⟩
    let j : C(I × MulAction.fixedPoints H X, I × (weylComplex K H).skeletonLT (m + 2)) :=
      ⟨fun p ↦ (p.1, ⟨p.2, hd (mem_univ _)⟩), by fun_prop⟩
    refine ⟨F.toContinuousMap.comp j, fun w t x ↦ hF w t ⟨x, hd (mem_univ _)⟩, fun x ↦ ?_,
      fun x ↦ ?_, fun t x hx ↦
        (hFb t ⟨x, (base_weylComplex H).ge hx⟩).trans (hk t ⟨x, (base_weylComplex H).ge hx⟩)⟩
    · exact F.map_zero_left _
    · exact F.map_one_left _
  · rintro ⟨F, hF, hF0, hF1, hFb⟩
    exact ⟨⟨F.comp ⟨fun p ↦ (p.1, p.2.1), by fun_prop⟩, fun x ↦ hF0 x.1, fun x ↦ hF1 x.1⟩,
      fun w t x ↦ hF w t x.1,
      fun t x ↦ (hFb t x.1 ((base_weylComplex H).le x.2)).trans (hk t x).symm⟩

end Target

/-- **Displays (4.1)–(4.3)** (p. 123) for finite `G` and `n = n(H) = 1`. Let `Y^H` be path connected
with commutative fundamental group (4.1), and let `X^H` have dimension at most `1` (4.3). For
`G`-maps `f`, `h` which agree on `X^{>H}`, the primary obstruction (4.2) is the only obstruction
against a `WH`-homotopy between `f^H` and `h^H` relative to `X^{>H}`. -/
theorem display_II_4_2_one [PathConnectedSpace (MulAction.fixedPoints H Y)]
    (hc : ∀ (y : MulAction.fixedPoints H Y) (a b : FundamentalGroup (MulAction.fixedPoints H Y) y),
      a * b = b * a)
    (hX : MulAction.fixedPoints H X ⊆ K.skeletonLT 2) (f h : GMap G X Y)
    (hfh : ∀ x ∈ MulAction.fixedPoints H X, MulAction.stabilizer G x ≠ H → f.1 x = h.1 x) :
    primaryObstructionOfTarget (m := 0) K H (.one hc) f h hfh = 0 ↔
      ∃ F : C(I × MulAction.fixedPoints H X, MulAction.fixedPoints H Y),
        (∀ (w : NormalizerQuotient H) t x, F (t, w • x) = w • F (t, x)) ∧
        (∀ x, F (0, x) = f.fixed H x) ∧ (∀ x, F (1, x) = h.fixed H x) ∧
        ∀ t (x : MulAction.fixedPoints H X), MulAction.stabilizer G (x : X) ≠ H →
          F (t, x) = f.fixed H x :=
  display_II_4_2_target K H (.one hc) f h hfh hX

end Obstruction

section SuspendedPairs

variable {G : Type} [Group G] [TopologicalSpace G] {X Y : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  {n : Subgroup G → ℕ}

/-- **The isotropy groups of `Σᵏ(σX)`** (p. 129), for a locally compact group `G`: they are the
isotropy groups of `X`, and in addition only the group `G` in the case `X^G = ∅`. -/
theorem unnumbered_II_4_p129_isotropy [LocallyCompactSpace G] (k : ℕ) (H : Subgroup G) :
    H ∈ isotropyTypes G (iteratedSuspension G X k).carrier ↔
      H ∈ isotropyTypes G X ∨ (H = ⊤ ∧ IsEmpty (MulAction.fixedPoints H X)) :=
  mem_isotropyTypes_iteratedSuspension

/-- **The fixed point set for `X^G = ∅`** (p. 129): `(Σᵏ(σX))^G = Sᵏ`. The statement holds for every
subgroup `H` with `X^H = ∅`. -/
theorem unnumbered_II_4_p129_sphere [LocallyCompactSpace G] {H : Subgroup G}
    (hX : IsEmpty (MulAction.fixedPoints H X)) (k : ℕ) :
    Nonempty (MulAction.fixedPoints H (iteratedSuspension G X k).carrier ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  nonempty_homeomorph_iteratedSuspension hX k

variable [DiscreteTopology G] {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅}

/-- **The hypotheses (4.10) for the suspensions** (p. 129) for a discrete group `G`. If `X` and `Y`
satisfy (4.10), and `n(K) > 0` for the groups `K` in `φ(G, X, Y)`, then `Σᵏ⁺²(σX)` and `Σᵏ⁺²(σY)`
satisfy (4.10). -/
theorem unnumbered_II_4_p129_hypotheses (A : HopfAssumptions K Y n)
    (h0 : ∀ H ∈ hopfSupport X Y n, 0 < n H) (k : ℕ) :
    HopfAssumptions (suspendedComplex K (k + 1)) (iteratedSuspension G Y (k + 2)).carrier
      (suspendedDimension X n (k + 2)) :=
  A.iteratedSuspension h0 k

variable [Finite G] {R : Set (Subgroup G)}

/-- **The set `φ(G, Σᵏ⁺²(σX), Σᵏ⁺²(σY))`** (p. 129) consists of the groups in `φ(G, X, Y)` and, if
`X^G = Y^G = ∅`, of the group `G`. -/
theorem unnumbered_II_4_p129_support (A : HopfAssumptions K Y n)
    (h0 : ∀ H ∈ hopfSupport X Y n, 0 < n H) (k : ℕ) (H : Subgroup G) :
    H ∈ hopfSupport (iteratedSuspension G X (k + 2)).carrier
        (iteratedSuspension G Y (k + 2)).carrier (suspendedDimension X n (k + 2)) ↔
      H ∈ hopfSupport X Y n ∨ (H = ⊤ ∧ IsEmpty (MulAction.fixedPoints H X) ∧
        IsEmpty (MulAction.fixedPoints H Y)) := by
  rw [A.hopfSupport_iteratedSuspension h0 k]
  rfl

variable [T2Space X] (A : HopfAssumptions K Y n) (O : HopfOrientation G X Y n)
  (hn : ∀ g H, n (mapConjSubgroup g H) = n H)
  (hdim : ∀ H ∈ hopfSupport X Y n, 0 < n H ∧ fixedAbove H X ⊆ K.skeletonLT (n H - 1))
  (hR : HopfRepresentatives X Y n R)

include A hn in
/-- **Congruences between mapping degrees on `[X, Y]_G`** (p. 130), the general case, for finite
`G`. For every group `H` in the set `R` of representatives there are rational numbers `a_L`,
`L ∈ R`, `a_H = 0`, and `c` such that for all `G`-maps `f : X → Y` the number
`m = c + ∑ a_L d(f^L)` is an integer and `d(f^H) ≡ m` modulo `|WH|`. If `X^G` or `Y^G` is not empty,
then `c = 0`. In the case `X^G = Y^G = ∅` the number `c` is the contribution of the degree of
`(Σ²(σf))^G`, which is the same for all `f`. -/
theorem congruence_II_4_general [Fintype R] (H : R) :
    ∃ (a : R → ℚ) (c : ℚ), a H = 0 ∧
      (Nonempty (MulAction.fixedPoints G X) ∨ Nonempty (MulAction.fixedPoints G Y) → c = 0) ∧
      ∀ f : GMap G X Y, ∃ m : ℤ,
        (m : ℚ) = c + ∑ L, a L * O.degrees hR (fun H h ↦ (hdim H h).1) f L ∧
        O.degrees hR (fun H h ↦ (hdim H h).1) f H ≡ m
          [ZMOD Nat.card (NormalizerQuotient H.1)] :=
  A.exists_rational_congruence O hn hdim hR H

include A hn in
/-- **The number of the congruences on `[X, Y]_G`** (p. 130), for finite `G`. There is a subgroup of
index `∏ |WH|`, `H ∈ R`, in `ℤ^R` which contains the differences of the systems of degrees of any
two `G`-maps `X → Y`. -/
theorem congruence_II_4_general_index [Fintype R] :
    ∃ D : AddSubgroup (R → ℤ), D.index = ∏ H : R, Nat.card (NormalizerQuotient H.1) ∧
      ∀ f f' : GMap G X Y, O.degrees hR (fun H h ↦ (hdim H h).1) f -
        O.degrees hR (fun H h ↦ (hdim H h).1) f' ∈ D :=
  A.exists_index_degree_sub O hn hdim hR

end SuspendedPairs

end TomDieck
