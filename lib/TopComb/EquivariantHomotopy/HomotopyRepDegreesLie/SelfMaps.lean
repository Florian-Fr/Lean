module

public import TopComb.BurnsideRingLie.Congruences
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.IsotropyInduction
public import TopComb.EquivariantHomotopy.HomotopyRepPicard.BurnsideDegrees

/-!
# Degree functions of self-maps and the Burnside ring of a compact Lie group

Let `G` be a compact Lie group. The set `φ(G)` of the conjugacy classes of closed subgroups `H` with
finite `WH` is a compact space, `C(G)` is the ring of the continuous functions `φ(G) → ℤ`, and the
Burnside ring `A(G)` is identified with a subring of `C(G)`.

* `TopComb.HomotopyRep.SphericalSpace.degreeLocallyConstant`: the degree function of a `G`-map
  between coherently oriented spaces as an element of `C(G)`.
* `TopComb.HomotopyRep.CellModel.card_dvd_finsum_degreeFunction`: for a self-map `f` of a space with
  a cell model and a closed subgroup `K` with finite `WK`, the sum of the degrees of `f` at the
  groups `⟨w⟩K`, for `w ∈ WK`, is divisible by `|WK|`.
* `TopComb.HomotopyRep.CellModel.degreeLocallyConstant_mem_range_ghost`: the degree function of a
  self-map belongs to `A(G)` (T. tom Dieck, *Transformation Groups*, II (10.28), Exercise 6).
* `TopComb.LieCongruences.modEq`: the values of an element of `A(G)` at the groups larger than `K`
  determine the value at `K` modulo `|WK|` (compare II (10.23)).

The congruences are those for the finite groups `WK`, applied to homotopy representations of `WK`
which are `WK`-homotopy equivalent to the fixed sets of `K`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

/-! ### Congruences at one group -/

section Congruences

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Let `m` divide the sums of two finite families of integers. If all terms except one are
congruent modulo `m`, then all terms are. -/
theorem modEq_of_dvd_finsum [Finite G] {m : ℤ} {a b : G → ℤ} (ha : m ∣ ∑ᶠ w, a w)
    (hb : m ∣ ∑ᶠ w, b w) (w₀ : G) (h : ∀ w ≠ w₀, a w ≡ b w [ZMOD m]) : a w₀ ≡ b w₀ [ZMOD m] := by
  classical
  have := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)] at ha hb
  have h1 : ∑ w ∈ Finset.univ.erase w₀, a w ≡ ∑ w ∈ Finset.univ.erase w₀, b w [ZMOD m] := by
    rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun w hw => Int.modEq_iff_dvd.mp (h w (Finset.ne_of_mem_erase hw))
  exact Int.ModEq.add_right_cancel h1
    ((Int.modEq_zero_iff_dvd.mpr ha).trans (Int.modEq_zero_iff_dvd.mpr hb).symm)

/-- **The values at the larger groups determine the value at `K` modulo `|WK|`.** Let `z` and `z'`
satisfy the congruences of the Burnside ring, and let `m` divide `|WK|`. If
`z(⟨w⟩K) ≡ z'(⟨w⟩K) mod m` for all elements `w ≠ 1` of `WK`, then `z(K) ≡ z'(K) mod m`. -/
theorem LieCongruences.modEq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {z z' : finiteWeylClasses G → ℤ} (hz : LieCongruences z) (hz' : LieCongruences z')
    (K : SubgroupSpace G) (hK : Finite (NormalizerQuotient K.toSubgroup)) {m : ℤ}
    (hm : m ∣ Nat.card (NormalizerQuotient K.toSubgroup))
    (h : ∀ w ≠ 1, z (weylSpanClass hG K hK w) ≡ z' (weylSpanClass hG K hK w) [ZMOD m]) :
    z ⟨.mk K, hK⟩ ≡ z' ⟨.mk K, hK⟩ [ZMOD m] := by
  have h1 : (weylSpanClass hG K hK 1) = ⟨.mk K, hK⟩ :=
    Subtype.ext (congrArg SubgroupClassSpace.mk K.weylSpan_one)
  have key {z : finiteWeylClasses G → ℤ} (hz : LieCongruences z) :
      m ∣ ∑ᶠ w, z (weylSpanClass hG K hK w) :=
    finsum_lieCongruenceCoeff hG K hK z ▸ hm.trans (hz K hK)
  exact h1 ▸ modEq_of_dvd_finsum (key hz) (key hz') 1 h

/-- The constant function one satisfies the congruences. -/
theorem lieCongruences_one [T2Space G] [Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] :
    LieCongruences (1 : finiteWeylClasses G → ℤ) :=
  (LieBurnsideRing.mem_range_ghost_iff 1).mp (one_mem _)

end Congruences

namespace HomotopyRep

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {T T' : Type} [TopologicalSpace T]
  [MulAction G T] [TopologicalSpace T'] [MulAction G T'] {d : Subgroup G → ℕ}

/-! ### The degree function as an element of `C(G)` -/

section Degree

variable [IsTopologicalGroup G]

include hG

/-- **The degree function** of a `G`-map between coherently oriented spaces with spherical fixed
sets as an element of the ring `C(G)` of the continuous integral functions on `φ(G)`. -/
def SphericalSpace.degreeLocallyConstant [ContinuousConstSMul G T] [ContinuousConstSMul G T']
    (hT : SphericalSpace T d) (hT' : SphericalSpace T' d) {oT : RepOrientation T d}
    {oT' : RepOrientation T' d} (ho : Coherent oT oT') (f : GMap G T T') :
    LocallyConstant (finiteWeylClasses G) ℤ :=
  ⟨fun c => hT.degreeClassFunction ho f c.1,
    (hT.isLocallyConstant_degreeClassFunction hG hT' ho f).comp_continuous continuous_subtype_val⟩

/-- The value at the class of `K` is the degree of `f^K`. -/
theorem SphericalSpace.degreeLocallyConstant_mk [ContinuousConstSMul G T]
    [ContinuousConstSMul G T'] (hT : SphericalSpace T d) (hT' : SphericalSpace T' d)
    {oT : RepOrientation T d} {oT' : RepOrientation T' d} (ho : Coherent oT oT') (f : GMap G T T')
    (K : SubgroupSpace G) (hK : SubgroupClassSpace.mk K ∈ finiteWeylClasses G) :
    hT.degreeLocallyConstant hG hT' ho f ⟨.mk K, hK⟩ = degreeFunction oT oT' f K.toSubgroup := rfl

end Degree

omit [TopologicalSpace G] [CompactSpace G] in
/-- Orientations of a space are coherent with themselves. -/
theorem Coherent.refl [ContinuousConstSMul G T] (oT : RepOrientation T d) : Coherent oT oT :=
  fun _ _ _ _ _ _ _ => rfl

/-! ### Self-maps -/

variable (M : CellModel G T d) (oT : RepOrientation T d)

include hG M

omit [CompactSpace G] in
/-- **The congruence for the degrees of a self-map.** For a `G`-map `f : T → T` and a closed
subgroup `K` with finite `WK`, `∑_{w ∈ WK} d(f^{⟨w⟩K}) ≡ 0 mod |WK|`. -/
theorem CellModel.card_dvd_finsum_degreeFunction (f : GMap G T T) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (hW : Finite (NormalizerQuotient K)) :
    (Nat.card (NormalizerQuotient K) : ℤ) ∣ ∑ᶠ w : NormalizerQuotient K,
      degreeFunction oT oT f (weylPreimage K (Subgroup.zpowers w)) := by
  have := hG.isTopologicalGroup
  have := discreteTopology_normalizerQuotient hK
  obtain ⟨Z, i1, i2, hZ, oZ, F, hF⟩ := M.exists_weylMap_self oT hK hW f
  obtain ⟨a, ha⟩ := exists_mark_eq_selfDegree hZ F
  have h1 := BurnsideRing.card_dvd_finsum_mark_zpowers a
  refine h1.trans (dvd_of_eq (finsum_congr fun w => ?_))
  rw [ha, ← degreeFunction_self (fun L => hZ.spheres L (isClosed_discrete _)) oZ, hF]

/-- The degree function of a self-map satisfies the congruences of the Burnside ring. -/
theorem CellModel.lieCongruences_degreeLocallyConstant [IsTopologicalGroup G]
    [ContinuousConstSMul G T] (f : GMap G T T) :
    LieCongruences (M.spherical.degreeLocallyConstant hG M.spherical (Coherent.refl oT) f) := by
  intro K hK
  rw [finsum_lieCongruenceCoeff hG K hK]
  refine (M.card_dvd_finsum_degreeFunction hG oT f K.isClosed hK).trans
    (dvd_of_eq (finsum_congr fun w => ?_))
  exact congrArg (degreeFunction oT oT f) (K.toSubgroup_weylSpan w).symm

omit hG in
/-- **Exercise II (10.28), 6** (T. tom Dieck, *Transformation Groups*): the degree function of a
self-map of a homotopy representation belongs to the Burnside ring `A(G)`. -/
theorem CellModel.degreeLocallyConstant_mem_range_ghost [IsTopologicalGroup G] [T2Space G]
    [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] [ContinuousConstSMul G T]
    (f : GMap G T T) :
    M.spherical.degreeLocallyConstant hG.out M.spherical (Coherent.refl oT) f ∈
      (LieBurnsideRing.ghost G).range :=
  (LieBurnsideRing.mem_range_ghost_iff _).mpr
    (M.lieCongruences_degreeLocallyConstant hG.out oT f)

omit [CompactSpace G] in
/-- If the degrees of a self-map `f` at the closed subgroups larger than `K` are congruent to one
modulo a divisor `m` of `|WK|`, then so is the degree at `K` (compare T. tom Dieck, *Transformation
Groups*, II (10.23)). -/
theorem CellModel.degreeFunction_modEq_one (f : GMap G T T) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (hW : Finite (NormalizerQuotient K)) {m : ℤ}
    (hm : m ∣ Nat.card (NormalizerQuotient K))
    (h : ∀ L : Subgroup G, IsClosed (L : Set G) → K < L →
      degreeFunction oT oT f L ≡ 1 [ZMOD m]) :
    degreeFunction oT oT f K ≡ 1 [ZMOD m] := by
  have := hG.isTopologicalGroup
  have := Fintype.ofFinite (NormalizerQuotient K)
  have h1 := modEq_of_dvd_finsum (hm.trans (M.card_dvd_finsum_degreeFunction hG oT f hK hW))
    (b := fun _ => 1) (by simpa [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] using hm)
    1 fun w hw => h _ (isClosed_weylPreimage hK _)
      (lt_of_le_of_ne (le_weylPreimage K _) fun h => hw
        (Subgroup.zpowers_eq_bot.mp (weylPreimage_injective K
          ((weylPreimage_trivial K).trans h)).symm))
  rwa [Subgroup.zpowers_one_eq_bot, weylPreimage_trivial] at h1

end HomotopyRep

end TopComb
