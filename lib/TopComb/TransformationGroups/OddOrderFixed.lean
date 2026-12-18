module

public import TopComb.Cech.FixedSetOrientation
public import TopComb.TransformationGroups.ClosedSubgroupInduction
public import Mathlib.GroupTheory.QuotientGroup.Simple

@[expose] public section

/-!
# Orientability of fixed sets of groups of odd order and of tori

Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.2.1 (p. 175): for a locally
smooth action of a finite solvable group of odd order
(`TopComb.exists_isOrientable_connectedComponentIn_fixedPoints_of_odd`) or of a torus
(`TopComb.exists_isOrientable_connectedComponentIn_fixedPoints_torus`) on a space containing a
clopen connected `ℤ`-orientable `n`-manifold `N`, the component of the fixed set through a point
of `N` is a `ℤ`-orientable manifold of dimension `r ≤ n`. Groups of odd order are handled by
induction through a normal subgroup of prime index (`TopComb.exists_normal_index_prime`), tori
through the finite `3`-subgroups `T[3ᵏ]`.
-/

noncomputable section

open Set Topology MulAction
open scoped Pointwise

namespace TopComb

universe u w

/-! ### Normal subgroups of prime index -/

/-- **A finite solvable nontrivial group has a normal subgroup of prime index**: a maximal
subgroup containing the commutator subgroup (which is proper, the group being solvable) is
normal, with simple commutative quotient, of prime order. -/
theorem exists_normal_index_prime {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    [Nontrivial G] : ∃ H : Subgroup G, H.Normal ∧ H.index.Prime := by
  have : IsCoatomic (Subgroup G) := Finite.to_isCoatomic
  obtain ⟨H, hH, hcH⟩ := (eq_top_or_exists_le_coatom (commutator G)).resolve_left
    (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have hn : H.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff]
    refine eq_top_iff.2 (Subgroup.le_normalizer_iff_commutator_le_left.2 ?_)
    exact (Subgroup.commutator_mono le_top le_rfl).trans (by rw [← commutator_def]; exact hcH)
  have hs : IsSimpleGroup (G ⧸ H) := Group.isSimpleGroup_of_isCoatom hH
  let _ : CommGroup (G ⧸ H) :=
    { (inferInstance : Group (G ⧸ H)) with
      mul_comm := fun a b => by
        induction a using QuotientGroup.induction_on with | H a => ?_
        induction b using QuotientGroup.induction_on with | H b => ?_
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        refine hcH ?_
        rw [commutator_def]
        convert Subgroup.commutator_mem_commutator (Subgroup.mem_top b⁻¹)
          (Subgroup.mem_top a⁻¹) using 1
        group }
  exact ⟨H, hn, CommGroup.is_simple_iff_prime_card.1 hs⟩

/-! ### Components as subsets -/

section Components

variable {M : Type u} [TopologicalSpace M]

/-- A subset `A` of a subspace `S` is homeomorphic to its image in `M`. -/
def homeomorphImageVal {S : Set M} (A : Set S) : A ≃ₜ (Subtype.val '' A : Set M) :=
  (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]))

/-- **The component of `x` in `S ⊆ M`**: the component of `x` in the subspace `S` is homeomorphic to
the component `connectedComponentIn S x`. -/
def connectedComponentHomeomorph {S : Set M} {x : M} (hx : x ∈ S) :
    connectedComponent (⟨x, hx⟩ : S) ≃ₜ connectedComponentIn S x :=
  (homeomorphImageVal _).trans (Homeomorph.setCongr (connectedComponentIn_eq_image hx).symm)

end Components

/-! ### Groups of odd order -/

section OddOrder

variable {M : Type u} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
  [SecondCountableTopology M] {N : Set M} (hNc : IsClopen N) (hNp : IsPreconnected N) {n : ℕ}
  (hNe : Cech.IsLocallyEuclidean n N) (hNo : Cech.IsOrientable ℤ n N)

include hNc hNp hNe hNo in
/-- The induction of `TopComb.exists_isOrientable_connectedComponentIn_fixedPoints_of_odd`, for the
components of the fixed set as a subspace. -/
theorem exists_isOrientable_connectedComponent_fixedPoints_of_odd_aux (k : ℕ) :
    ∀ (G : Type w) [Group G] [TopologicalSpace G] [Finite G] [Group.IsSolvable G], Nat.card G = k →
      Odd k → TopologicalGroup.IsFiniteDimRealLieGroup G → ∀ [MulAction G M]
      [ContinuousSMul G M], IsLocallySmooth G M → ∀ (x : fixedPoints G M), (x : M) ∈ N →
      ∃ r ≤ n, Cech.IsLocallyEuclidean r (connectedComponent x) ∧
        Cech.IsOrientable ℤ r (connectedComponent x) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro G _ _ _ _ hk hodd hG _ _ hM x hx
  have : PreconnectedSpace (connectedComponent x) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
  have : Nonempty (connectedComponent x) := ⟨⟨x, mem_connectedComponent⟩⟩
  rcases subsingleton_or_nontrivial G with _ | _
  · -- the trivial group: the component is `N`
    let e := Cech.fixedPointsHomeomorphOfSubsingleton G M
    have hC : e '' connectedComponent x = N := by
      rw [Cech.image_connectedComponent_homeomorph]
      exact (isPreconnected_connectedComponent.subset_isClopen hNc
        ⟨_, mem_connectedComponent, hx⟩).antisymm (hNp.subset_connectedComponent hx)
    let φ : connectedComponent x ≃ₜ N := (e.image _).trans (Homeomorph.setCongr hC)
    exact ⟨n, le_rfl, hNe.homeomorph φ.symm, Cech.IsOrientable.of_homeomorph φ hNo⟩
  · -- a normal subgroup `H` of prime index `q`, and `G/H ≅ ℤ_q` acting on `M^H`
    obtain ⟨H, hHn, hHp⟩ := exists_normal_index_prime (G := G)
    have : Fact H.index.Prime := ⟨hHp⟩
    have hcard : Nat.card H * H.index = k := hk ▸ H.card_mul_index
    have hlt : Nat.card H < k := by
      rw [← hcard]
      exact lt_mul_of_one_lt_right Nat.card_pos hHp.one_lt
    have hodd' : Odd (Nat.card H * H.index) := hcard ▸ hodd
    have hq2 : H.index ≠ 2 := fun h => by
      have := Nat.Odd.of_mul_right hodd'
      rw [h] at this
      exact (Nat.not_even_iff_odd.2 this) even_two
    have := hG.t2Space
    have := hG.isTopologicalGroup
    have hHc : IsClosed (H : Set G) := (Set.toFinite _).isClosed
    have hMH : IsLocallySmooth H M := hM.subgroup hG H hHc
    let y : fixedPoints H M := ⟨x.1, fun h => x.2 h⟩
    obtain ⟨n', hn', hF'e, hF'o⟩ := ih _ hlt H rfl (Nat.Odd.of_mul_left hodd')
      (isFiniteDimRealLieGroup_subgroup_of_isClosed hG H hHc) hMH y hx
    have : IsCyclic (G ⧸ H) := isCyclic_of_prime_card (p := H.index) rfl
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G ⧸ H)
    have hF'c : IsClopen (connectedComponent y) :=
      ⟨isClosed_connectedComponent, hMH.isOpen_connectedComponent_fixedPoints y⟩
    let x' : fixedPoints (G ⧸ H) (fixedPoints H M) :=
      ⟨y, (mem_fixedPoints_quotient_iff H y).2 x.2⟩
    obtain ⟨r, hr, hFe, hFo⟩ := Cech.exists_isOrientable_connectedComponent_fixedPoints
      (p := H.index) rfl hg hq2 (hM.hasLinearFixedCells_quotient H) hF'c
      isPreconnected_connectedComponent hF'e hF'o x' (mem_connectedComponent (x := y))
    let ψ := Cech.fixedPointsQuotientHomeomorph M H
    have hC : ψ '' connectedComponent x' = connectedComponent x := by
      rw [Cech.image_connectedComponent_homeomorph]
      rfl
    let φ : connectedComponent x' ≃ₜ connectedComponent x :=
      (ψ.image _).trans (Homeomorph.setCongr hC)
    have : PreconnectedSpace (connectedComponent x') :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
    exact ⟨r, hr.trans hn', hFe.homeomorph φ, Cech.IsOrientable.of_homeomorph φ.symm hFo⟩

include hNc hNp hNe hNo in
/-- **Theorem IV.2.1 for finite solvable groups of odd order** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem IV.2.1, p. 175), local to a clopen connected set: let a finite
solvable group `G` of odd order (a compact Lie group) act locally smoothly on a locally compact,
Hausdorff, second countable space `M`, and let `N ⊆ M` be clopen, connected, locally Euclidean
of dimension `n` and `ℤ`-orientable. Then for `x ∈ N ∩ M^G` the component of `M^G` through `x`
is locally Euclidean of some dimension `r ≤ n` and `ℤ`-orientable. By induction on `|G|`
through a normal subgroup `H` of prime index: `M^G = (M^H)^{G/H}`, the component of `M^H`
through `x` is an orientable manifold invariant under `G/H ≅ ℤ_q`, `q` odd
(`Cech.exists_isOrientable_connectedComponent_fixedPoints`). -/
theorem exists_isOrientable_connectedComponentIn_fixedPoints_of_odd {G : Type w} [Group G]
    [TopologicalSpace G] [Finite G] [Group.IsSolvable G] (hodd : Odd (Nat.card G))
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [MulAction G M] [ContinuousSMul G M]
    (hM : IsLocallySmooth G M) {x : M} (hx : x ∈ fixedPoints G M) (hxN : x ∈ N) :
    ∃ r ≤ n, Cech.IsLocallyEuclidean r (connectedComponentIn (fixedPoints G M) x) ∧
      Cech.IsOrientable ℤ r (connectedComponentIn (fixedPoints G M) x) := by
  obtain ⟨r, hr, hFe, hFo⟩ := exists_isOrientable_connectedComponent_fixedPoints_of_odd_aux
    hNc hNp hNe hNo _ G rfl hodd hG hM ⟨x, hx⟩ hxN
  have : PreconnectedSpace (connectedComponent (⟨x, hx⟩ : fixedPoints G M)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
  have : Nonempty (connectedComponentIn (fixedPoints G M) x) :=
    ⟨⟨x, mem_connectedComponentIn hx⟩⟩
  have : PreconnectedSpace (connectedComponentIn (fixedPoints G M) x) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  let φ := connectedComponentHomeomorph hx
  exact ⟨r, hr, hFe.homeomorph φ, Cech.IsOrientable.of_homeomorph φ.symm hFo⟩

/-! ### Tori -/

include hNc hNp hNe hNo in
/-- **Theorem IV.2.1 for tori** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.2.1, p. 175), local to a clopen connected set: let a torus `T` act locally smoothly
on a locally compact, Hausdorff, second countable space `M`, and let `N ⊆ M` be clopen,
connected, locally Euclidean of dimension `n` and `ℤ`-orientable. Then for `x ∈ N ∩ M^T` the
component of `M^T` through `x` is locally Euclidean of some dimension `r ≤ n` and
`ℤ`-orientable: it is a component of the fixed set of the finite `3`-group `T[3ᵏ]` for some `k`
(`TopComb.exists_connectedComponentIn_fixedPoints_torsionByIn_eq`). -/
theorem exists_isOrientable_connectedComponentIn_fixedPoints_torus {T : Type w} [CommGroup T]
    [TopologicalSpace T] [CompactSpace T] [ConnectedSpace T]
    (hT : TopologicalGroup.IsFiniteDimRealLieGroup T) [MulAction T M] [ContinuousSMul T M]
    (hM : IsLocallySmooth T M) {x : M} (hx : x ∈ fixedPoints T M) (hxN : x ∈ N) :
    ∃ r ≤ n, Cech.IsLocallyEuclidean r (connectedComponentIn (fixedPoints T M) x) ∧
      Cech.IsOrientable ℤ r (connectedComponentIn (fixedPoints T M) x) := by
  obtain ⟨k, hk⟩ := exists_connectedComponentIn_fixedPoints_torsionByIn_eq hT hM
    Nat.prime_three hx
  rw [← hk]
  set P := torsionByIn (⊤ : Subgroup T) (3 ^ k)
  have : Finite P := finite_torsionByIn hT (pow_pos (by norm_num) k)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨j, hj⟩ := (isPGroup_torsionByIn (⊤ : Subgroup T) (q := 3) k).exists_card_eq
  have := hT.t2Space
  have := hT.isTopologicalGroup
  have hPc : IsClosed (P : Set T) := (Set.toFinite _).isClosed
  exact exists_isOrientable_connectedComponentIn_fixedPoints_of_odd hNc hNp hNe hNo
    (G := P) (hj ▸ (by decide : Odd 3).pow) (isFiniteDimRealLieGroup_subgroup_of_isClosed hT P hPc)
    (hM.subgroup hT P hPc) (fun h => hx h) hxN

end OddOrder

end TopComb
