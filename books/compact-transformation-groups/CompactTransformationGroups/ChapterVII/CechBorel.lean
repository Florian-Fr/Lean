module

public import TopComb.CechBorel.FibreAction
public import TopComb.CechBorel.FixedSequence
public import TopComb.CechBorel.Ranks

/-!
# Chapter VII, Section 1: the cohomology of `X_G` for groups of prime order

Bredon, *Introduction to Compact Transformation Groups*, Proposition VII.1.1, the exact sequences
(1.2) and (1.3) (p. 371) and Theorems VII.1.5 and VII.1.6 (p. 374), for a group `G` of prime order
`p` (`Nat.card G = p`) that acts by homeomorphisms on a paracompact Hausdorff space `X`;
"finitistic" is `TopComb.Cech.Finitistic X`.

* `Ȟⁿ_G(X, A; M)`, the book's `Ȟⁿ(X_G, A_G; M)`, is `TopComb.CechBorel.cohomology A`: the direct
  limit, over the coverings of `X` that are invariant under `G`, of the equivariant cohomology of
  their nerves with a combinatorial model of `EG`. It is not defined through the spaces
  `X ×_G E_G^N`. The coefficients `M` with trivial action are `trivialCoeff G M`; `ℤ_p` is
  `Fp p`, and `HG p G A n` is `Ȟⁿ_G(X, A; ℤ_p)`.
* `H^*(BG; R)`, `classifyingCohomology G R`, is the group `Ȟ_G^*` of a point; `act` is its action on
  `Ȟ_G^*(X, A; M)`.
* `F` is the fixed set, as a `G`-space `fixedSub G X`, with the subset
  `A ∩ F = Subtype.val ⁻¹' A`. `Ȟⁿ(F, A ∩ F; ℤ_p)` is `fixedPointsCohomology G X p (Fp p) A n`.
* `X* = X/G` is `MulAction.orbitRel.Quotient G X`. The set `A* ∪ F` of the book is the image of
  `A ∪ F` in `X*`.
* `(X, A)` is totally nonhomologous to zero (p. 373), `TotallyNonhomologous p A`, if the restriction
  `toCech : Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ(X, A; ℤ_p)` to the fibre is onto for all `n`.

The results:

* Proposition VII.1.1: `proposition_VII_1_1`.
* (1.2) and (1.3): `equation_VII_1_2`, `equation_VII_1_3`.
* Theorem VII.1.5: `theorem_VII_1_5`, `theorem_VII_1_5_injective`.
* Theorem VII.1.6: `theorem_VII_1_6`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction TopComb TopComb.Cech TopComb.CechBorel
open scoped Pointwise

namespace CompactTransformationGroups

universe u v

variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p) {X : Type u}
  [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

include hG in
/-- **Proposition VII.1.1** (p. 371). Let `G` have prime order `p`, and let `A ⊆ X` be closed and
invariant. Then the projection `X_G → X*` induces an isomorphism
`φ^* : Ȟⁿ(X*, A* ∪ F; M) → Ȟⁿ_G(X, A ∪ F; M)` for all `n` and arbitrary coefficients `M`.

The book states this also for the circle group `G = S¹` with rational coefficients; see
`proposition_VII_1_1_circle`. -/
theorem proposition_VII_1_1 {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) {A : Set X}
    (_hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A) (n : ℕ) :
    IsIso (fromOrbits (G := G) (A ∪ fixedPoints G X) M n) :=
  isIso_fromOrbits_fixedPoints hG A hA' M n

/-- **The exact sequence (1.3)** (p. 371). Let `G` have prime order, let `A ⊆ X` be closed and
invariant, and let `M` be arbitrary coefficients. The sequence
`0 → Ȟ⁰(X*, A* ∪ F; M) → ⋯ → Ȟⁿ(X*, A* ∪ F; M) → Ȟⁿ_G(X, A; M) → Ȟⁿ_G(F, A ∩ F; M) →
Ȟⁿ⁺¹(X*, A* ∪ F; M) → ⋯` is exact.

Its maps are `i^* = orbitProjection`, induced by the projection `(X_G, A_G) → (X*, A* ∪ F)`,
`j^* = fixedRestriction`, the restriction to `F`, and `δ^* = fixedConnecting`, the connecting map of
the triple `(X, A ∪ F, A)` up to the isomorphism of Proposition VII.1.1 and excision. They are
linear over `H^*(BG; R)`, the connecting map up to the sign `(−1)^q` for classes of degree `q`;
`orbitAct` is the action on `Ȟ^*(X*, A* ∪ F; M)` that Proposition VII.1.1 gives. -/
theorem equation_VII_1_3 {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) {A : Set X}
    (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A) :
    Function.Injective (orbitProjection G M 0 (Set.subset_union_left : A ⊆ A ∪ fixedPoints G X)).hom
      ∧ (∀ n,
        Function.Exact
          (orbitProjection G M n (Set.subset_union_left : A ⊆ A ∪ fixedPoints G X)).hom
          (fixedRestriction (G := G) A M n).hom ∧
        Function.Exact (fixedRestriction (G := G) A M n).hom
          (fixedConnecting hG hA hA' rfl M n) ∧
        Function.Exact (fixedConnecting hG hA hA' rfl M n)
          (orbitProjection G M (n + 1) (Set.subset_union_left : A ⊆ A ∪ fixedPoints G X)).hom) ∧
      ∀ {q r n : ℕ} (h : q + r = n) (a : classifyingCohomology.{u} G R q),
        (∀ x, (orbitProjection G M n (Set.subset_union_left : A ⊆ A ∪ fixedPoints G X)).hom
            (orbitAct hG hA' rfl M h a x) = act _ _ _ h a ((orbitProjection G M r
              (Set.subset_union_left : A ⊆ A ∪ fixedPoints G X)).hom x)) ∧
        (∀ x, (fixedRestriction (G := G) A M n).hom (act _ _ _ h a x) =
          act _ _ _ h a ((fixedRestriction (G := G) A M r).hom x)) ∧
        ∀ y, fixedConnecting hG hA hA' rfl M n (act _ _ _ h a y) = (-1 : R) ^ q •
          orbitAct hG hA' rfl M (by omega) a (fixedConnecting hG hA hA' rfl M r y) :=
  ⟨(exact_fixedSequence hG hA hA' rfl M 0).1, fun n => (exact_fixedSequence hG hA hA' rfl M n).2,
    fun h a => fixedSequence_act hG hA hA' rfl M h a⟩

/-- **The exact sequence (1.2)** (p. 371), the case `A = ∅` of (1.3):
`0 → Ȟ⁰(X*, F; M) → ⋯ → Ȟⁿ(X*, F; M) → Ȟⁿ_G(X; M) → Ȟⁿ_G(F; M) → Ȟⁿ⁺¹(X*, F; M) → ⋯`
is exact for `G` of prime order and arbitrary coefficients `M`, and its maps `i^*`, `j^*`, `δ^*`
are linear over `H^*(BG; R)`, the connecting map up to the sign `(−1)^q` for classes of degree
`q`. -/
theorem equation_VII_1_2 {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) :
    Function.Injective (orbitProjection G M 0 (Set.empty_subset (fixedPoints G X))).hom ∧
      (∀ n,
        Function.Exact (orbitProjection G M n (Set.empty_subset (fixedPoints G X))).hom
          (fixedRestriction (G := G) (∅ : Set X) M n).hom ∧
        Function.Exact (fixedRestriction (G := G) (∅ : Set X) M n).hom
          (fixedConnecting (X := X) hG isClosed_empty smul_empty_subset (Set.empty_union _) M n) ∧
        Function.Exact
          (fixedConnecting (X := X) hG isClosed_empty smul_empty_subset (Set.empty_union _) M n)
          (orbitProjection G M (n + 1) (Set.empty_subset (fixedPoints G X))).hom) ∧
      ∀ {q r n : ℕ} (h : q + r = n) (a : classifyingCohomology.{u} G R q),
        (∀ x, (orbitProjection G M n (Set.empty_subset (fixedPoints G X))).hom
            (orbitAct hG smul_empty_subset (Set.empty_union _) M h a x) =
          act _ _ _ h a ((orbitProjection G M r (Set.empty_subset (fixedPoints G X))).hom x)) ∧
        (∀ x, (fixedRestriction (G := G) (∅ : Set X) M n).hom (act _ _ _ h a x) =
          act _ _ _ h a ((fixedRestriction (G := G) (∅ : Set X) M r).hom x)) ∧
        ∀ y, fixedConnecting (X := X) hG isClosed_empty smul_empty_subset (Set.empty_union _) M n
            (act _ _ _ h a y) = (-1 : R) ^ q •
          orbitAct hG smul_empty_subset (Set.empty_union _) M (by omega) a
            (fixedConnecting (X := X) hG isClosed_empty smul_empty_subset (Set.empty_union _) M r
              y) :=
  ⟨(exact_fixedSequence hG isClosed_empty smul_empty_subset (Set.empty_union _) M 0).1,
    fun n => (exact_fixedSequence hG isClosed_empty smul_empty_subset (Set.empty_union _) M n).2,
    fun h a => fixedSequence_act hG isClosed_empty smul_empty_subset (Set.empty_union _) M h a⟩

variable {A : Set X} (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A) (hX : Finitistic X)

include hG hA hA' hX

/-- **Theorem VII.1.5, first part** (p. 374). Let `G` of prime order `p` act on the finitistic space
`X`, let `A ⊆ X` be closed and invariant, and suppose that `Ȟⁱ(X, A; ℤ_p) = 0` for `i > n`. Then
`j^* : Ȟᵏ_G(X, A; ℤ_p) → Ȟᵏ_G(F, A ∩ F; ℤ_p)` is an isomorphism for `k > n`.

The book states this also for the circle group with rational coefficients; see
`theorem_VII_1_5_circle` and `theorem_VII_1_5_circle_injective`. -/
theorem theorem_VII_1_5 (n : ℕ)
    (hn : ∀ i > n, Subsingleton (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i)) (k : ℕ) (hk : n < k) :
    IsIso (fixedRestriction (G := G) A (Fp.{u} p) k) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ((fixedRestriction_localization p hG A hA hA' hX).1 n hn k hk)

/-- **Theorem VII.1.5, second part** (p. 374). Let `G` of prime order `p` act on the finitistic
space `X`, and let `A ⊆ X` be closed and invariant. If `(X, A)` is totally nonhomologous to zero
mod `p`, then `j^*` is a monomorphism for all `k`, so that the sequence
`0 → Ȟᵏ_G(X, A; ℤ_p) → Ȟᵏ_G(F, A ∩ F; ℤ_p) → Ȟᵏ⁺¹(X*, A* ∪ F; ℤ_p) → 0` is exact. The vanishing of
`Ȟⁱ(X, A; ℤ_p)` in high degrees is not needed. -/
theorem theorem_VII_1_5_injective (hT : TotallyNonhomologous (G := G) p A) (k : ℕ) :
    Function.Injective (fixedRestriction (G := G) A (Fp.{u} p) k).hom ∧
      Function.Exact (fixedRestriction (G := G) A (Fp.{u} p) k).hom
        (fixedConnecting hG hA hA' rfl (Fp.{u} p) k) ∧
      Function.Surjective (fixedConnecting hG hA hA' rfl (Fp.{u} p) k) := by
  have hj := (fixedRestriction_localization p hG A hA hA' hX).2 hT
  have h := exact_fixedSequence hG hA hA' rfl (Fp.{u} p)
  refine ⟨hj k, (h k).2.2.1, fun y => ((h k).2.2.2 y).1 (hj (k + 1) ?_)⟩
  rw [(h (k + 1)).2.1.apply_apply_eq_zero, map_zero]

/-- **Theorem VII.1.6** (p. 374). Let `G` of prime order `p` act on the finitistic space `X`, let
`A ⊆ X` be closed and invariant, and suppose that `∑ rk Ȟⁱ(X, A; ℤ_p) < ∞`. Then the following
statements are equivalent:

(a) `(X, A)` is totally nonhomologous to zero mod `p`;

(b) `G` acts trivially on `Ȟ^*(X, A; ℤ_p)`, and every class of `Ȟ^*(X, A; ℤ_p)` is the restriction
of a class of `Ȟ_G^*(X, A; ℤ_p)`;

(c) `∑ rk Ȟⁱ(X, A; ℤ_p) = ∑ rk Ȟⁱ(F, A ∩ F; ℤ_p)`.

In the book the second condition of (b) is that the spectral sequence
`E₂^{s,t} = H^s(BG; Ȟ^t(X, A; ℤ_p)) ⟹ Ȟ_G^{s+t}(X, A; ℤ_p)` degenerates. If `G` acts trivially, the
classes of the fibre are the elements of `E₂^{0,t}`, those that lift are the permanent cocycles, and
the book deduces the degeneration from their being all of `E₂^{0,t}` by the multiplicative structure
(p. 375). The condition is stated here in terms of the classes that lift, without the spectral
sequence.

The book states this also for the circle group with rational coefficients; see
`theorem_VII_1_6_circle`. Ranks are `rankENat` in `ℕ∞`, and the sums are over all degrees. -/
theorem theorem_VII_1_6
    (hfin : ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i) < ⊤) :
    List.TFAE [
      TotallyNonhomologous (G := G) p A,
      (∀ (g : G) (n : ℕ), smulCohomologyMap (Fp.{u} p) n hA' g = 𝟙 _) ∧
        ∀ (n : ℕ) (y : Cech.cohomology PUnit.{1} X A (Fp.{u} p) n),
          ∃ x : HG p G A n, (toCech (G := G) A (Fp.{u} p) n).hom x = y,
      ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i) =
        ∑' i, rankENat (ZMod p) (fixedPointsCohomology G X p (Fp.{u} p) A i)] := by
  tfae_have 1 → 2 := fun hT => ⟨fun g n => smulCohomologyMap_eq_id p hA' hT g n, hT⟩
  tfae_have 2 → 1 := fun h => h.2
  tfae_have 3 ↔ 1 := tsum_rankENat_fixed_eq_iff p hG A hA hA' hX hfin
  tfae_finish

end CompactTransformationGroups
