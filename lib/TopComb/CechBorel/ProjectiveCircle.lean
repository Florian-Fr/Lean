module

public import TopComb.CechBorel.ProjectiveTorsion
public import TopComb.Cech.SmithGysinGeneral
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Circle actions on integral cohomology projective spaces

Let the circle `𝕋 = S¹` act with finitely many orbit types on a finitistic space `X ∼_ℤ Pʰ(n)`,
`n` even, with `X/𝕋` finitistic. Then `F = X^𝕋` is nonempty, its components are open and closed,
finite in number and integral cohomology projective spaces `Pʰⁱ(nᵢ)` with `nᵢ ≤ n` even and
`∑ (hᵢ + 1) = h + 1`; if `nᵢ = n` and `hᵢ ≥ 1`, the restriction in degree `n` is an isomorphism
(`TopComb.CechBorel.exists_circle_fixed_projective_components`). This is Theorem VII.5.1 of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 393.

The proof compares `F` with the fixed sets of the groups `ℤ_{pʳ} ⊂ 𝕋` for all primes `p`.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum MulAction Set
open scoped Pointwise

universe u

namespace TopComb.CechBorel

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra

section Roots

/-- The group of the `m`-th roots of unity in the circle has order `m`. -/
theorem card_circleRoots (m : ℕ) [NeZero m] : Nat.card (Cech.circleRoots m) = m := by
  have h1 : Nat.card (Cech.circleRoots m) = Nat.card (rootsOfUnity m Circle) :=
    Nat.card_congr ((toUnits (G := Circle)).toEquiv.subtypeEquiv fun z => by
      rw [mem_rootsOfUnity, Cech.mem_circleRoots]
      change z ^ m = 1 ↔ toUnits z ^ m = 1
      rw [← map_pow, map_eq_one_iff toUnits toUnits.injective])
  rw [h1, HasEnoughRootsOfUnity.natCard_rootsOfUnity]

variable {X : Type u} [MulAction Circle X]

/-- For large `m` the points fixed by the `m`-th roots of unity are the points fixed by the
circle. -/
theorem fixedPoints_circleRoots {N : ℕ} (hN : 0 < N)
    (hH : ∀ x : X, stabilizer Circle x ≠ ⊤ → stabilizer Circle x ≤ Cech.circleRoots N) {m : ℕ}
    (hm : N < m) : fixedPoints (Cech.circleRoots m) X = fixedPoints Circle X := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero N := ⟨hN.ne'⟩
  have : Finite (Cech.circleRoots N) := Cech.finite_circleRoots hN
  refine Subset.antisymm (fun x hx => ?_) fun x hx g => hx g
  by_contra hne
  have h1 : stabilizer Circle x ≠ ⊤ := fun h => hne fun g => by
    have h2 : g ∈ stabilizer Circle x := h ▸ Subgroup.mem_top g
    exact h2
  have h2 : Cech.circleRoots m ≤ Cech.circleRoots N :=
    le_trans (fun g hg => hx ⟨g, hg⟩) (hH x h1)
  have h3 := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h2)
  rw [card_circleRoots, card_circleRoots] at h3
  omega

end Roots

section Transport

variable {p : ℕ} [Fact p.Prime] {X : Type u} [TopologicalSpace X]

/-- A component of the subspace `S`, as a subspace of `X`. -/
theorem exists_homeomorph_componentSet (S : Set X) (x : S) :
    ∃ e : Cech.componentSet (ConnectedComponents.mk x) ≃ₜ connectedComponentIn S (x : X),
      ∀ w, ((e w : X)) = ((w : S) : X) := by
  have h1 : (Subtype.val : S → X) '' Cech.componentSet (ConnectedComponents.mk x) =
      connectedComponentIn S (x : X) := by
    rw [Cech.componentSet_mk, connectedComponentIn_eq_image x.2]
  exact ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr h1),
    fun _ => rfl⟩

/-- The components of the fixed set of a `p`-group on `X ∼_p Pʰ(n)`. -/
theorem exists_isProjectivePiece_componentSet {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q)
    [T2Space X] [ParacompactSpace X] [MulAction Q X] [ContinuousConstSMul Q X]
    (hX : Cech.Finitistic X) {h n : ℕ} (hn : 1 ≤ n)
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h n) {S : Set X}
    (hS : fixedPoints Q X = S) (C : ConnectedComponents S) :
    ∃ k m, IsProjectivePiece p (continuous_subtype_val.comp continuous_subtype_val : Continuous
      ((Subtype.val : S → X) ∘ (Subtype.val : Cech.componentSet C → S))) n k m := by
  subst hS
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨k, m, h1⟩ := exists_isProjectivePiece_pGroup hQ hX hn hP x.2
  obtain ⟨e, he⟩ := exists_homeomorph_componentSet (fixedPoints Q X) x
  exact ⟨k, m, h1.of_homeomorph e _ fun w => (he w).symm⟩

/-- The total rank of `Ȟ^*(X; ℤ_p)` for `X ∼_p Pʰ(n)`. -/
theorem tsum_rank_projective {h n : ℕ} (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h n) :
    ∑' j, rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) X j) = ((h + 1 : ℕ) : ℕ∞) := by
  obtain ⟨a, ha⟩ := hP
  have hfd : FiniteDimensional (ZMod p) (Cech.CohomologyRing (ZMod p) X) :=
    Module.Finite.equiv (LinearEquiv.ofBijective (Fintype.linearCombination (ZMod p)
      fun j : Fin (h + 1) => DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a ^ (j : ℕ))
        ha.bijective)
  obtain ⟨N, hN⟩ := exists_forall_subsingleton (ZMod p) (Cech.CohomologyGroup (ZMod p) X)
  have hfdi : ∀ i, FiniteDimensional (ZMod p) (Cech.CohomologyGroup (ZMod p) X i) :=
    finiteDimensional_degree
  rw [Cech.tsum_rank_eq_finrank hN, ha.finrank_eq]

/-- The Euler characteristic of `X ∼_p Pʰ(n)` is `h + 1` if `n` is even. -/
theorem gradedEulerChar_projective {h n : ℕ} (hn : Even n)
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h n) :
    gradedEulerChar (ZMod p) (fun j => (Cech.CohomologyGroup (ZMod p) X j : Type u)) =
      ((h + 1 : ℕ) : ℤ) := by
  obtain ⟨a, ha⟩ := hP
  have hfd : FiniteDimensional (ZMod p) (Cech.CohomologyRing (ZMod p) X) :=
    Module.Finite.equiv (LinearEquiv.ofBijective (Fintype.linearCombination (ZMod p)
      fun j : Fin (h + 1) => DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a ^ (j : ℕ))
        ha.bijective)
  obtain ⟨N, hN⟩ := exists_forall_subsingleton (ZMod p) (Cech.CohomologyGroup (ZMod p) X)
  have hfdi : ∀ i, FiniteDimensional (ZMod p) (Cech.CohomologyGroup (ZMod p) X i) :=
    finiteDimensional_degree
  rw [gradedEulerChar_eq_sum N hN, ← ha.finrank_eq, finrank_eq_sum_of_bounded hN, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd i with hi | hi
  · rw [hi.neg_one_pow, one_mul]
  · have := subsingleton_of_bijective_powers ha.bijective (i := i) fun j _ hij => by
      rw [hij] at hi
      exact Nat.not_even_iff_odd.2 hi (hn.mul_left j)
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- The absolute value of the Euler characteristic is at most the total rank. -/
theorem abs_gradedEulerChar_le {m : ℕ}
    (hm : ∑' j, rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) X j) ≤ (m : ℕ∞)) :
    ∃ r : ℕ, ∑' j, rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) X j) = (r : ℕ∞) ∧
      |gradedEulerChar (ZMod p) (fun j => (Cech.CohomologyGroup (ZMod p) X j : Type u))| ≤ r := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top m) hm)
  have h0 := tsum_Ici_lt_top_of_tsum_lt_top (hr ▸ ENat.natCast_lt_top r) 0
  obtain ⟨N, hN⟩ := exists_forall_ge_eq_zero_of_tsum_Ici_lt_top
    (f := fun j => rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) X j)) h0
  have hN' : ∀ j, N ≤ j → Subsingleton (Cech.CohomologyGroup (ZMod p) X j) := fun j hj =>
    rank_zero_iff.mp (Cardinal.toENat_eq_zero.mp (hN j hj))
  have hfd : ∀ i, FiniteDimensional (ZMod p) (Cech.CohomologyGroup (ZMod p) X i) := fun i => by
    have h1 : rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) X i) < ⊤ :=
      (le_tsum_Ici (fun j => rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) X j)) i).trans_lt
        (tsum_Ici_lt_top_of_tsum_lt_top (hr ▸ ENat.natCast_lt_top r) i)
    exact Module.rank_lt_aleph0_iff.1 (Cardinal.toENat_lt_top.1 h1)
  refine ⟨r, hr.symm, ?_⟩
  have h1 : r = ∑ i ∈ Finset.range N,
      Module.finrank (ZMod p) (Cech.CohomologyGroup (ZMod p) X i) := by
    refine Nat.cast_injective (R := ℕ∞) (hr.trans ?_)
    rw [Cech.tsum_rank_eq_finrank hN', finrank_eq_sum_of_bounded hN']
  rw [gradedEulerChar_eq_sum N hN', h1, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Int.natCast_nonneg _)]

/-- The integral cohomology of `X ∼_ℤ Pʰ(n)` is finitely generated. -/
theorem cohomologyFG_projective {h n : ℕ} (hn : 1 ≤ n)
    (hP : Cech.IsCohomologyProjectiveSpace ℤ X h n) :
    Cech.CohomologyFG X ∅ Cech.intCoeff.{u} := by
  obtain ⟨a, ha⟩ := (isTruncatedPolynomial_iff hn).1 hP
  have hf : Module.Finite ℤ (Cech.CohomologyRing ℤ X) :=
    Module.Finite.equiv (LinearEquiv.ofBijective (Fintype.linearCombination ℤ
      fun j : Fin (h + 1) => DirectSum.of (Cech.CohomologyGroup ℤ X) n a ^ (j : ℕ)) ha)
  refine ⟨fun i => ?_, h * n, fun i hi => subsingleton_of_bijective_powers ha fun j hj hij => ?_⟩
  · exact Module.Finite.of_surjective (DirectSum.component ℤ ℕ (Cech.CohomologyGroup ℤ X) i)
      fun x => ⟨DirectSum.lof ℤ ℕ (Cech.CohomologyGroup ℤ X) i x,
        DFinsupp.single_eq_same (β := Cech.CohomologyGroup ℤ X)⟩
  · have := Nat.mul_le_mul_right n hj
    omega

end Transport

section Circle

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X]

/-- **The rank inequality for the roots of unity**, for the fixed set of the circle. -/
theorem tsum_rank_circle_le {p r : ℕ} [Fact p.Prime] (hX : Cech.Finitistic X) {S : Set X}
    (hS : fixedPoints (Cech.circleRoots (p ^ r)) X = S) :
    ∑' j, rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) S j) ≤
      ∑' j, rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) X j) := by
  subst hS
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Finite (Cech.circleRoots (p ^ r)) := Cech.finite_circleRoots (Nat.pos_of_neZero _)
  exact Cech.tsum_rank_pGroup_le (IsPGroup.of_card (card_circleRoots (p ^ r))) _ hX
    (A := ∅) isClosed_empty fun g => by rw [Set.smul_set_empty]

/-- **The congruence of Euler characteristics for the roots of unity**, for the fixed set of the
circle. -/
theorem gradedEulerChar_circle_modEq {p r : ℕ} [Fact p.Prime] (hX : Cech.Finitistic X) {S : Set X}
    (hS : fixedPoints (Cech.circleRoots (p ^ r)) X = S)
    (hfin : ∑' j, rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) X j) < ⊤) :
    gradedEulerChar (ZMod p) (fun j => (Cech.CohomologyGroup (ZMod p) S j : Type u)) ≡
      gradedEulerChar (ZMod p) (fun j => (Cech.CohomologyGroup (ZMod p) X j : Type u))
        [ZMOD p] := by
  subst hS
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Finite (Cech.circleRoots (p ^ r)) := Cech.finite_circleRoots (Nat.pos_of_neZero _)
  exact (Cech.floyd_pGroup (IsPGroup.of_card (card_circleRoots (p ^ r))) _ hX
    (A := ∅) isClosed_empty (fun g => by rw [Set.smul_set_empty]) hfin).2

/-- **Circle actions on integral cohomology projective spaces** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.5.1 (p. 393)). Let the circle act with finitely many orbit
types on the paracompact Hausdorff space `X ∼_ℤ Pʰ(n)`, `n ≥ 1` even, with `X` and `X/S¹`
finitistic. Then the fixed set `F` is nonempty and has finitely many components, each of them open
and closed. The component `C` satisfies `C ∼_ℤ P^{h_C}(n_C)`, where `n_C ≤ n` is even and
`∑ (h_C + 1) = h + 1`. If `n_C = n` and `h_C ≥ 1`, then `Ȟⁿ(X; ℤ) → Ȟⁿ(C; ℤ)` is an
isomorphism. -/
theorem exists_circle_fixed_projective_components
    (hfin : (Set.range fun x : X => stabilizer Circle x).Finite) (hX : Cech.Finitistic X)
    (hB : Cech.Finitistic (orbitRel.Quotient Circle X)) {h n : ℕ} (hn : 1 ≤ n) (hne : Even n)
    (hP : Cech.IsCohomologyProjectiveSpace ℤ X h n) :
    (fixedPoints Circle X).Nonempty ∧ Finite (ConnectedComponents (fixedPoints Circle X)) ∧
      (∀ C : ConnectedComponents (fixedPoints Circle X), IsClopen (Cech.componentSet C)) ∧
      ∃ h' n' : ConnectedComponents (fixedPoints Circle X) → ℕ,
        (∀ C, Cech.IsCohomologyProjectiveSpace ℤ (Cech.componentSet C) (h' C) (n' C)) ∧
        ∑ᶠ C, (h' C + 1) = h + 1 ∧ (∀ C, 1 ≤ n' C ∧ n' C ≤ n ∧ Even (n' C)) ∧
        ∀ C, 1 ≤ h' C → n' C = n → Function.Bijective (Cech.groupMap (R := ℤ)
          (continuous_subtype_val.comp continuous_subtype_val : Continuous
            ((Subtype.val : fixedPoints Circle X → X) ∘
              (Subtype.val : Cech.componentSet C → fixedPoints Circle X))) n) := by
  obtain ⟨N, hN, hH⟩ := Cech.exists_stabilizer_le_circleRoots hfin
  have hS : ∀ m, N < m → fixedPoints (Cech.circleRoots m) X = fixedPoints Circle X :=
    fun m hm => fixedPoints_circleRoots hN hH hm
  have hpow : ∀ p : ℕ, p.Prime → N < p ^ N := fun p hp => Nat.lt_pow_self hp.one_lt
  have hFG : Cech.CohomologyFG (fixedPoints Circle X) ∅ Cech.intCoeff.{u} :=
    (Cech.cohomologyFG_fixed_orbit_of_intCohomologyFG (A := (∅ : Set X))
      (fun g => by rw [Set.smul_set_empty]) isClosed_empty hB hfin hX
      (cohomologyFG_projective hn hP)).1
  have hring := Cech.finite_cohomologyRing hFG
  obtain ⟨B, hBt⟩ := exists_forall_prime_torsion (Cech.CohomologyRing ℤ (fixedPoints Circle X))
  -- a large prime
  obtain ⟨q, hqle, hq⟩ := Nat.exists_infinite_primes (N + B + 2 * h + 5)
  have : Fact q.Prime := ⟨hq⟩
  have hPq := hP.reduce q hn
  have hSq : fixedPoints (Cech.circleRoots (q ^ 1)) X = fixedPoints Circle X :=
    hS _ (by rw [pow_one]; omega)
  have hqt : ∀ i (x : Cech.CohomologyGroup ℤ (fixedPoints Circle X) i), q • x = 0 → x = 0 := by
    intro i x hx
    refine DirectSum.of_injective (β := Cech.CohomologyGroup ℤ (fixedPoints Circle X)) i ?_
    rw [map_zero]
    refine hBt q hq (by omega) _ ?_
    rw [← map_nsmul, hx, map_zero]
  -- the total rank of `F` modulo `q`
  have hrq : ((h + 1 : ℕ) : ℕ∞) ≤
      ∑' j, rankENat (ZMod q) (Cech.CohomologyGroup (ZMod q) (fixedPoints Circle X) j) := by
    have h1 := (tsum_rank_circle_le hX hSq).trans (tsum_rank_projective hPq).le
    obtain ⟨r, hr, hχ⟩ := abs_gradedEulerChar_le h1
    have h2 := gradedEulerChar_circle_modEq hX hSq
      ((tsum_rank_projective hPq).trans_lt (ENat.natCast_lt_top _))
    rw [gradedEulerChar_projective hne hPq] at h2
    rw [hr] at h1 ⊢
    have h3 : r ≤ h + 1 := Nat.cast_le.1 h1
    refine Nat.cast_le.2 ?_
    have h4 := abs_le.1 hχ
    have h5 := Int.eq_zero_of_abs_lt_dvd h2.dvd (abs_lt.2 (by push_cast; omega))
    push_cast at h5
    omega
  have hF : (fixedPoints Circle X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    have : IsEmpty (fixedPoints Circle X) := Set.isEmpty_coe_sort.2 h0
    have h1 : ∑' j, rankENat (ZMod q)
        (Cech.CohomologyGroup (ZMod q) (fixedPoints Circle X) j) = 0 :=
      (tsum_congr fun j => Cech.rankENat_cohomology_of_isEmpty q ∅ j).trans tsum_zero
    rw [h1] at hrq
    have h2 := Nat.cast_le.1 (hrq.trans_eq Nat.cast_zero.symm)
    omega
  -- the integral cohomology of `F` is torsion free
  have htf : ∀ p : ℕ, p.Prime → ∀ i (x : Cech.CohomologyGroup ℤ (fixedPoints Circle X) i),
      p • x = 0 → x = 0 := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    exact Cech.torsion_free_of_tsum_rank_le hFG p q hqt
      (((tsum_rank_circle_le hX (hS _ (hpow p hp))).trans
        (tsum_rank_projective (hP.reduce p hn)).le).trans hrq)
  -- the pieces for all primes
  have hpiece : ∀ (p : ℕ) [Fact p.Prime] (C : ConnectedComponents (fixedPoints Circle X)),
      ∃ k m, IsProjectivePiece p (continuous_subtype_val.comp continuous_subtype_val : Continuous
        ((Subtype.val : fixedPoints Circle X → X) ∘
          (Subtype.val : Cech.componentSet C → fixedPoints Circle X))) n k m := by
    intro p _ C
    have h1 : NeZero (p ^ N) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    have h2 : Finite (Cech.circleRoots (p ^ N)) := Cech.finite_circleRoots (Nat.pos_of_neZero _)
    exact exists_isProjectivePiece_componentSet (IsPGroup.of_card (card_circleRoots (p ^ N))) hX hn
      (hP.reduce p hn) (hS _ (hpow p Fact.out)) C
  -- the components of `F`
  have hcomp : Finite (ConnectedComponents (fixedPoints Circle X)) ∧
      (∀ C : ConnectedComponents (fixedPoints Circle X), IsClopen (Cech.componentSet C)) ∧
      ∃ h' n' : ConnectedComponents (fixedPoints Circle X) → ℕ,
        (∀ C, Cech.IsCohomologyProjectiveSpace (ZMod q) (Cech.componentSet C) (h' C) (n' C)) ∧
        ∑ᶠ C, (h' C + 1) = h + 1 := by
    have h1 : NeZero (q ^ 1) := ⟨pow_ne_zero _ hq.ne_zero⟩
    have h2 : Finite (Cech.circleRoots (q ^ 1)) := Cech.finite_circleRoots (Nat.pos_of_neZero _)
    rw [← hSq] at hF ⊢
    obtain h3 | ⟨h3, -, h4, h', n', h5, h6, -⟩ := exists_fixed_projective_components
      ((card_circleRoots (q ^ 1)).trans (pow_one q)) hX hn hPq
    · exact absurd h3 hF.ne_empty
    · exact ⟨h3, h4, h', n', h5, h6⟩
  obtain ⟨hc1, hc2, h', n₁, hc3, hc4⟩ := hcomp
  choose k m hkm using fun C => hpiece q C
  have hk : ∀ C, k C = h' C := by
    intro C
    obtain ⟨a, ha⟩ := (hkm C).projective
    obtain ⟨b, hb⟩ := hc3 C
    exact Nat.succ_injective (ha.finrank_eq.symm.trans hb.finrank_eq)
  have hCFG : ∀ C : ConnectedComponents (fixedPoints Circle X),
      Cech.CohomologyFG (Cech.componentSet C) ∅ Cech.intCoeff.{u} := fun C =>
    Cech.cohomologyFG_of_isClopen hFG (hc2 C) (Cech.nonempty_componentSet C)
  have hCtf : ∀ (C : ConnectedComponents (fixedPoints Circle X)) (p : ℕ), p.Prime →
      ∀ i (x : Cech.CohomologyGroup ℤ (Cech.componentSet C) i), p • x = 0 → x = 0 := fun C p hp =>
    Cech.torsion_free_of_isClopen (htf p hp) (hc2 C) (Cech.nonempty_componentSet C)
  refine ⟨hF, hc1, hc2, h', m, fun C => ?_, hc4, fun C => ⟨(hkm C).one_le, (hkm C).le,
    (hkm C).even (by omega) hne⟩, fun C hC hCn => ?_⟩
  · rw [← hk C]
    exact Cech.isCohomologyProjectiveSpace_int (hCFG C) (hCtf C) (fun p _ => by
      obtain ⟨k', m', h1⟩ := hpiece p C
      exact ⟨k', m', h1.one_le, h1.projective⟩) (hkm C).one_le (hkm C).projective
  · have hf : Module.Finite ℤ (Cech.CohomologyGroup ℤ (Cech.componentSet C) n) := (hCFG C).1 n
    have hh : 1 ≤ h := by
      have := Fintype.ofFinite (ConnectedComponents (fixedPoints Circle X))
      rw [finsum_eq_sum_of_fintype] at hc4
      have h1 := Finset.single_le_sum (f := fun C => h' C + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ C)
      have h2 := h1.trans_eq hc4
      omega
    refine Cech.bijective_groupMap_int hh hn hP _ fun p _ => ?_
    obtain ⟨k', m', h1⟩ := hpiece p C
    obtain ⟨h2, h3⟩ := Cech.projective_numbers_unique (hCFG C) (hCtf C) (hkm C).one_le h1.one_le
      (hkm C).projective h1.projective
    exact h1.bijective (by rw [h2, hk]; exact hC) ((h3 (by rw [hk]; exact hC)).trans hCn)

end Circle

end TopComb.CechBorel
