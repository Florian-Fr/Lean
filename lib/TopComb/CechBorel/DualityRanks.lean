module

public import TopComb.CechBorel.DualityTheorem
public import TopComb.CechBorel.ProjectiveStructure

/-!
# Total ranks of open and closed parts and of fixed point sets

* `Cech.totalRank_eq_add_compl`, `Cech.totalRank_union`: the total rank
  `∑ᵢ dim Ȟⁱ(Y; k)` is additive for decompositions into open and closed parts;
* `Cech.exists_decomposition_of_finrank_four`: a space of total rank four that is not connected is
  the union of two open and closed parts of total rank two, or it has a component of total rank
  three;
* `Cech.IsPoincareDualityPair.of_homeomorph`: homeomorphic images of Poincaré duality spaces;
* `CechBorel.finiteDimensional_and_sum_finrank_fixedPoints_le`: Theorem III.7.9 of Bredon,
  *Introduction to Compact Transformation Groups* (p. 144), in terms of dimensions;
* `CechBorel.totalRank_fixedPoints_modEq`: the total ranks of a finitistic space with an
  involution and of its fixed point set are congruent modulo two (from Theorem III.7.10, p. 145).
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith Module Set
open scoped Pointwise

universe u

namespace TopComb

namespace Cech

section Additivity

variable {k : Type} [Field k] {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
  [hfin : ∀ i, FiniteDimensional k (PairGroup k Y ∅ i)]

theorem finiteDimensional_of_isClopen {D : Set Y} (hD : IsClopen D) (i : ℕ) :
    FiniteDimensional k (PairGroup k D ∅ i) := by
  let e := clopenEquiv (k := k) isClosed_empty hD i
  exact Module.Finite.of_surjective (LinearMap.fst k (PairGroup k D (Subtype.val ⁻¹' ∅) i)
    (PairGroup k ↥Dᶜ (Subtype.val ⁻¹' ∅) i) ∘ₗ e.toLinearMap)
      (Prod.fst_surjective.comp e.surjective)

theorem finrank_eq_add_compl {D : Set Y} (hD : IsClopen D) (i : ℕ) :
    finrank k (PairGroup k Y ∅ i) = finrank k (PairGroup k D ∅ i) +
      finrank k (PairGroup k ↥Dᶜ ∅ i) := by
  have h₁ : FiniteDimensional k (PairGroup k D (Subtype.val ⁻¹' ∅) i) :=
    finiteDimensional_of_isClopen hD i
  have h₂ : FiniteDimensional k (PairGroup k ↥Dᶜ (Subtype.val ⁻¹' ∅) i) :=
    finiteDimensional_of_isClopen hD.compl i
  exact (clopenEquiv (k := k) isClosed_empty hD i).finrank_eq.trans finrank_prod

omit hfin in
theorem subsingleton_of_isClopen {D : Set Y} (hD : IsClopen D) {i : ℕ}
    (h : Subsingleton (PairGroup k Y ∅ i)) : Subsingleton (PairGroup k D ∅ i) :=
  (injective_extendZero (k := k) isClosed_empty hD i).subsingleton

variable (k Y) in
/-- The total rank `∑_{i ≤ N} dim Ȟⁱ(Y; k)`. -/
def totalRank (N : ℕ) : ℕ := ∑ i ∈ Finset.range (N + 1), finrank k (PairGroup k Y ∅ i)

/-- **The total rank is additive** for an open and closed subset and its complement. -/
theorem totalRank_eq_add_compl {D : Set Y} (hD : IsClopen D) (N : ℕ) :
    totalRank k Y N = totalRank k D N + totalRank k ↥Dᶜ N := by
  rw [totalRank, totalRank, totalRank, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => finrank_eq_add_compl hD i

/-- **The total rank of a disjoint union** of open and closed subsets. -/
theorem totalRank_union {C D : Set Y} (hC : IsClopen C) (hD : IsClopen D) (h : Disjoint C D)
    (N : ℕ) : totalRank k ↥(C ∪ D) N = totalRank k C N + totalRank k D N := by
  have hU := hC.union hD
  have key : ∀ i, finrank k (PairGroup k Y ∅ i) = finrank k (PairGroup k C ∅ i) +
      finrank k (PairGroup k D ∅ i) + finrank k (PairGroup k ↥(C ∪ D)ᶜ ∅ i) := fun i => by
    have e := rankENat_cohomology_eq_sum (Finset.univ : Finset (Fin 3))
      (Smith.fieldCoeff.{0, u} k) (![C, D, (C ∪ D)ᶜ]) (A := (∅ : Set Y)) isClosed_empty
      (fun j _ => by
        fin_cases j
        · exact hC.isClosed
        · exact hD.isClosed
        · exact hU.compl.isClosed)
      (fun j _ j' _ hne => by
        have h₁ : Disjoint C (C ∪ D)ᶜ := disjoint_compl_right.mono_left subset_union_left
        have h₂ : Disjoint D (C ∪ D)ᶜ := disjoint_compl_right.mono_left subset_union_right
        fin_cases j <;> fin_cases j' <;>
          first
          | exact absurd rfl hne
          | exact h
          | exact h.symm
          | exact h₁
          | exact h₁.symm
          | exact h₂
          | exact h₂.symm)
      (eq_univ_of_forall fun y => by
        by_cases hy : y ∈ C
        · exact mem_iUnion₂.2 ⟨0, Finset.mem_univ _, hy⟩
        by_cases hy' : y ∈ D
        · exact mem_iUnion₂.2 ⟨1, Finset.mem_univ _, hy'⟩
        · exact mem_iUnion₂.2 ⟨2, Finset.mem_univ _, fun h => h.elim hy hy'⟩) i
    have h₁ := finiteDimensional_of_isClopen (k := k) hC i
    have h₂ := finiteDimensional_of_isClopen (k := k) hD i
    have h₃ := finiteDimensional_of_isClopen (k := k) hU.compl i
    rw [Fin.sum_univ_three] at e
    have e₁ : rankENat k (PairGroup k Y ∅ i) = rankENat k (PairGroup k C ∅ i) +
      rankENat k (PairGroup k D ∅ i) + rankENat k (PairGroup k ↥(C ∪ D)ᶜ ∅ i) := e
    rw [rankENat_eq_finrank, rankENat_eq_finrank, rankENat_eq_finrank, rankENat_eq_finrank] at e₁
    exact_mod_cast e₁
  rw [totalRank, totalRank, totalRank, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e₁ := finrank_eq_add_compl (k := k) hU i
  have e₂ := key i
  omega

omit [T2Space Y] [ParacompactSpace Y] in
/-- A nonempty space has positive total rank. -/
theorem totalRank_pos [Nonempty Y] (N : ℕ) : 0 < totalRank k Y N := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have h0 := Finset.sum_eq_zero_iff.1 h 0 (Finset.mem_range.2 (Nat.succ_pos N))
  exact one_ne_zero_of_nonempty (k := k) (Y := Y)
    (@Subsingleton.elim _ (finrank_zero_iff.1 h0) _ _)

/-- **Decomposition of spaces of total rank four**: if such a space `Y` is not connected, then it
has an open and closed subset `D` such that `D` and `Y ∖ D` have total rank two, or a component of
total rank three. -/
theorem exists_decomposition_of_finrank_four [Finite k] [Nonempty Y] {N : ℕ}
    (hs : totalRank k Y N = 4) :
    ConnectedSpace Y ∨
      (∃ D : Set Y, IsClopen D ∧ totalRank k D N = 2 ∧ totalRank k ↥Dᶜ N = 2) ∨
      ∃ y : Y, totalRank k (connectedComponent y) N = 3 ∧
        totalRank k ↥(connectedComponent y)ᶜ N = 1 := by
  have hC : ∀ y : Y, IsClopen (connectedComponent y) := fun y =>
    isClopen_connectedComponent_of_finite (k := k) y
  have hadd := fun y => (totalRank_eq_add_compl (k := k) (hC y) N).symm.trans hs
  have hpos : ∀ y : Y, 0 < totalRank k (connectedComponent y) N := fun y => by
    have : Nonempty (connectedComponent y) := ⟨⟨y, mem_connectedComponent⟩⟩
    have := finiteDimensional_of_isClopen (k := k) (hC y)
    have := (hC y).isClosed.isClosedEmbedding_subtypeVal.paracompactSpace
    exact totalRank_pos N
  have hcase : ∀ y : Y, totalRank k (connectedComponent y) N = 2 ∨
      totalRank k (connectedComponent y) N = 3 →
      (∃ D : Set Y, IsClopen D ∧ totalRank k D N = 2 ∧ totalRank k ↥Dᶜ N = 2) ∨
      ∃ y : Y, totalRank k (connectedComponent y) N = 3 ∧
        totalRank k ↥(connectedComponent y)ᶜ N = 1 := fun y hy => by
    have := hadd y
    rcases hy with hy | hy
    · exact Or.inl ⟨_, hC y, hy, by omega⟩
    · exact Or.inr ⟨y, hy, by omega⟩
  obtain ⟨x⟩ := ‹Nonempty Y›
  by_cases hx : connectedComponent x = univ
  · exact Or.inl (connectedSpace_iff_univ.2 (hx ▸ isConnected_connectedComponent))
  refine Or.inr ?_
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).1 hx
  have hne : ∀ {x y : Y}, y ∉ connectedComponent x →
      totalRank k (connectedComponent x) N ≤ 3 := fun {x y} hy => by
    have : Nonempty ↥(connectedComponent x)ᶜ := ⟨⟨y, hy⟩⟩
    have := finiteDimensional_of_isClopen (k := k) (hC x).compl
    have := (hC x).compl.isClosed.isClosedEmbedding_subtypeVal.paracompactSpace
    have := totalRank_pos (k := k) (Y := ↥(connectedComponent x)ᶜ) N
    have := hadd x
    omega
  have hdis : Disjoint (connectedComponent x) (connectedComponent y) := by
    refine connectedComponent_disjoint fun h => hy ?_
    rw [h]
    exact mem_connectedComponent
  have hy' : x ∉ connectedComponent y := fun h =>
    Set.disjoint_left.1 hdis mem_connectedComponent h
  have p₁ := hpos x
  have p₂ := hpos y
  have q₁ := hne hy
  have q₂ := hne hy'
  by_cases h₁ : totalRank k (connectedComponent x) N = 1
  · by_cases h₂ : totalRank k (connectedComponent y) N = 1
    · have e := totalRank_union (k := k) (hC x) (hC y) hdis N
      have e' := (totalRank_eq_add_compl (k := k) ((hC x).union (hC y)) N).symm.trans hs
      exact Or.inl ⟨_, (hC x).union (hC y), by omega, by omega⟩
    · exact hcase y (by omega)
  · exact hcase x (by omega)

end Additivity

section Homeomorph

variable {k : Type} [Field k] {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The isomorphism of a homeomorphism in cohomology. -/
def groupEquiv (e : Y ≃ₜ Z) (i : ℕ) : PairGroup k Z ∅ i ≃ₗ[k] PairGroup k Y ∅ i :=
  LinearEquiv.ofLinearMap (groupMap e.continuous i) (groupMap e.symm.continuous i)
    (LinearMap.ext fun x => by
      have h : ∀ (f : Y → Y) (hf : Continuous f), f = id → groupMap (R := k) hf i x = x := by
        rintro f hf rfl
        exact groupMap_id hf x
      exact (groupMap_comp e.continuous e.symm.continuous
        (e.symm.continuous.comp e.continuous) x).symm.trans
          (h _ _ (funext e.symm_apply_apply)))
    (LinearMap.ext fun x => by
      have h : ∀ (f : Z → Z) (hf : Continuous f), f = id → groupMap (R := k) hf i x = x := by
        rintro f hf rfl
        exact groupMap_id hf x
      exact (groupMap_comp e.symm.continuous e.continuous
        (e.continuous.comp e.symm.continuous) x).symm.trans
          (h _ _ (funext e.apply_symm_apply)))

/-- **Homeomorphic images of Poincaré duality spaces** are Poincaré duality spaces. -/
theorem IsPoincareDualityPair.of_homeomorph {n : ℕ} (hP : IsPoincareDualityPair k Y ∅ n)
    (e : Y ≃ₜ Z) : IsPoincareDualityPair k Z ∅ n := by
  let E := fun i => groupEquiv (k := k) e i
  have hsub : ∀ i > n, Subsingleton (PairGroup k Z ∅ i) := fun i hi =>
    have := hP.subsingleton i hi
    (E i).toEquiv.subsingleton
  have hcup : ∀ {i j : ℕ} (h : i + j = n) (a : PairGroup k Z ∅ i) (x : PairGroup k Z ∅ j),
      E n (pairCup h a x) = pairCup h (E i a) (E j x) := fun h a x =>
    groupMap_cup e.continuous h a x
  refine ⟨isClosed_empty, fun i => ?_, hsub, (E n).finrank_eq.trans hP.finrank_top,
    fun {i j} h => ⟨fun a ha => ?_, fun x hx => ?_⟩, hsub⟩
  · have := hP.finite i
    exact Module.Finite.equiv (E i).symm
  · refine (E i).injective (Eq.trans ((hP.nondegenerate h).1 _ fun x => ?_) (map_zero _).symm)
    obtain ⟨x, rfl⟩ := (E j).surjective x
    rw [← hcup, ha x, map_zero]
  · refine (E j).injective (Eq.trans ((hP.nondegenerate h).2 _ fun a => ?_) (map_zero _).symm)
    obtain ⟨a, rfl⟩ := (E i).surjective a
    rw [← hcup, hx a, map_zero]

end Homeomorph

end Cech

namespace CechBorel

open TopComb.Cech

section Floyd

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (hG : Nat.card G = p) {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X]
  (hX : Finitistic X) {N : ℕ} (hN : ∀ i > N, Subsingleton (PairGroup (ZMod p) X ∅ i))
  [∀ i, FiniteDimensional (ZMod p) (PairGroup (ZMod p) X ∅ i)]

omit [∀ i, FiniteDimensional (ZMod p) (PairGroup (ZMod p) X ∅ i)] in
include hG hX hN in
theorem subsingleton_fixedPoints {i : ℕ} (hi : N < i) :
    Subsingleton (PairGroup (ZMod p) (MulAction.fixedPoints G X) ∅ i) :=
  subsingleton_fixed_of_large p hG ∅ isClosed_empty (smul_empty_subset (G := G)) hX N hN i hi

include hG hX hN in
/-- **Theorem III.7.9** (Bredon, *Introduction to Compact Transformation Groups*, p. 144) in terms
of dimensions: the groups `Ȟⁱ(F; ℤ_p)` of the fixed point set have finite dimension, and
`∑_{i ≥ j} dim Ȟⁱ(F; ℤ_p) ≤ ∑_{i ≥ j} dim Ȟⁱ(X; ℤ_p)`. -/
theorem finiteDimensional_and_sum_finrank_fixedPoints_le :
    (∀ i, FiniteDimensional (ZMod p) (PairGroup (ZMod p) (MulAction.fixedPoints G X) ∅ i)) ∧
    ∀ j, ∑ i ∈ Finset.Ico j (N + 1),
        finrank (ZMod p) (PairGroup (ZMod p) (MulAction.fixedPoints G X) ∅ i) ≤
      ∑ i ∈ Finset.Ico j (N + 1), finrank (ZMod p) (PairGroup (ZMod p) X ∅ i) := by
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hp : 1 ≤ p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hV := fun i (hi : N < i) => subsingleton_fixedPoints hG hX hN hi
  have e₁ : ∀ j, ∑' i : Set.Ici j, rankENat (ZMod p) (PairGroup (ZMod p) X ∅ i) =
      ((∑ i ∈ Finset.Ico j (N + 1), finrank (ZMod p) (PairGroup (ZMod p) X ∅ i) : ℕ) : ℕ∞) :=
    fun j => by
      rw [tsum_Ici_eq_sum_Ico (f := fun i => rankENat (ZMod p) (PairGroup (ZMod p) X ∅ i)) j (N + 1)
        fun i hi => by have := hN i hi; exact rankENat_eq_zero, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => rankENat_eq_finrank
  have e₂ : ∀ j, ∑' i : Set.Ici j, rankENat (ZMod p)
      (PairGroup (ZMod p) (MulAction.fixedPoints G X) ∅ i) = ∑ i ∈ Finset.Ico j (N + 1),
        rankENat (ZMod p) (PairGroup (ZMod p) (MulAction.fixedPoints G X) ∅ i) := fun j =>
    tsum_Ici_eq_sum_Ico (f := fun i => rankENat (ZMod p)
      (PairGroup (ZMod p) (MulAction.fixedPoints G X) ∅ i)) j (N + 1)
        fun i hi => by have := hV i hi; exact rankENat_eq_zero
  have hle : ∀ j, ∑ i ∈ Finset.Ico j (N + 1), rankENat (ZMod p)
      (PairGroup (ZMod p) (MulAction.fixedPoints G X) ∅ i) ≤
        ((∑ i ∈ Finset.Ico j (N + 1), finrank (ZMod p) (PairGroup (ZMod p) X ∅ i) : ℕ) : ℕ∞) :=
    fun j => by
      rw [← e₁, ← e₂]
      exact le_add_self.trans (floyd_rank_inequality (smul_empty_subset (G := G)) (Fp.{u} p)
        isClosed_empty hG hg hX le_rfl hp j)
  have hf : ∀ i, FiniteDimensional (ZMod p)
      (PairGroup (ZMod p) (MulAction.fixedPoints G X) ∅ i) := fun i => by
    by_cases hi : i ≤ N
    · refine finiteDimensional_of_rankENat_lt_top (lt_of_le_of_lt ?_
        ((hle 0).trans_lt (ENat.natCast_lt_top _)))
      exact Finset.single_le_sum (f := fun i => rankENat (ZMod p)
        (PairGroup (ZMod p) (MulAction.fixedPoints G X) ∅ i)) (fun _ _ => zero_le)
          (Finset.mem_Ico.2 ⟨Nat.zero_le i, by omega⟩)
    · have := hV i (not_le.1 hi)
      infer_instance
  refine ⟨hf, fun j => ?_⟩
  have h := hle j
  rw [Finset.sum_congr rfl fun i _ => rankENat_eq_finrank] at h
  exact_mod_cast h

/-- The Euler characteristic is congruent to the total rank modulo two. -/
theorem gradedEulerChar_modEq_two {k : Type*} [Field k] {V : ℕ → Type u}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (h : ∀ i > N, Subsingleton (V i)) :
    gradedEulerChar k V ≡ ((∑ i ∈ Finset.range (N + 1), finrank k (V i) : ℕ) : ℤ) [ZMOD 2] := by
  have e : gradedEulerChar k V = ∑ i ∈ Finset.range (N + 1), (-1) ^ i * (finrank k (V i) : ℤ) := by
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    by_contra hi'
    have := h i (by simpa using hi')
    refine hi ?_
    dsimp only
    rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  rw [e, Nat.cast_sum, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rcases Nat.even_or_odd i with hi | hi
  · rw [hi.neg_one_pow, one_mul, sub_self]
    exact dvd_zero _
  · rw [hi.neg_one_pow]
    exact ⟨finrank k (V i), by ring⟩

end Floyd

section Involution

variable {G : Type} [Group G] (hG : Nat.card G = 2) {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X]
  (hX : Finitistic X) {N : ℕ} (hN : ∀ i > N, Subsingleton (PairGroup (ZMod 2) X ∅ i))
  [∀ i, FiniteDimensional (ZMod 2) (PairGroup (ZMod 2) X ∅ i)]

include hG hX hN in
/-- **The total ranks of `X` and of the fixed point set of an involution** are congruent modulo
two, by Theorem III.7.10 of Bredon, *Introduction to Compact Transformation Groups* (p. 145). -/
theorem totalRank_fixedPoints_modEq :
    totalRank (ZMod 2) (MulAction.fixedPoints G X) N ≡ totalRank (ZMod 2) X N [MOD 2] := by
  have := finite_of_card hG
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hfin : ∑' j, rankENat (ZMod 2) (PairGroup (ZMod 2) X ∅ j) < ⊤ := by
    rw [tsum_eq_sum (s := Finset.range (N + 1)) fun i hi => by
      have := hN i (by simpa using hi)
      exact rankENat_eq_zero]
    rw [Finset.sum_congr rfl fun i _ => rankENat_eq_finrank, ← Nat.cast_sum]
    exact ENat.natCast_lt_top _
  have h := floyd_euler_modEq (smul_empty_subset (G := G)) (Fp.{u} 2) isClosed_empty hG hg hX hfin
  have h₁ := gradedEulerChar_modEq_two (k := ZMod 2)
    (V := fun j => PairGroup (ZMod 2) (MulAction.fixedPoints G X) ∅ j)
    (fun i hi => subsingleton_fixedPoints hG hX hN hi)
  have h₂ := gradedEulerChar_modEq_two (k := ZMod 2) (V := fun j => PairGroup (ZMod 2) X ∅ j) hN
  exact (Int.natCast_modEq_iff (n := 2)).1 (h₁.symm.trans (h.trans h₂))

end Involution

end CechBorel

end TopComb
