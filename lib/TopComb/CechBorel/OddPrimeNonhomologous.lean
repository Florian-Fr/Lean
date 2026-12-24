module

public import TopComb.CechBorel.DualityInvolution
public import TopComb.CechBorel.OddPrimeEvaluation
public import TopComb.CechBorel.OddPrimeRingParts

/-!
# Products of two spheres that are totally nonhomologous to zero, for odd primes

Let a group `G` of odd prime order `p` act on a finitistic space `X` with the cohomology ring of
`Sⁿ × Sᵐ`, `n ≤ m`, `0 < m`, coefficients in `ℤ_p`, such that `X` is totally nonhomologous to zero.
The restrictions of lifts of the two generators to the fixed point set `F` give, with `s = 0` and
`t = 1`, two elements `A`, `B` of `Ȟ^*(F; ℤ_p)` such that `1, A, B, A B` is a basis
(`CechBorel.exists_generators_fixedPoints`). This determines the ring `Ȟ^*(F; ℤ_p)`
(`CechBorel.sphereProduct_of_totallyNonhomologous`): the cases (1)–(4) of Bredon, *Introduction to
Compact Transformation Groups*, Theorem VII.9.1 (p. 416).
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith Module
open scoped Pointwise

universe u

namespace TopComb

namespace Cech

open OddPrime

variable {k : Type} [Field k] {Y : Type u} [TopologicalSpace Y]

/-- **Graded commutativity** of the cohomology ring, on homogeneous elements. -/
theorem cohomologyRing_of_mul_of_comm {i j : ℕ} (x : CohomologyGroup k Y i)
    (y : CohomologyGroup k Y j) :
    DirectSum.of (CohomologyGroup k Y) i x * DirectSum.of (CohomologyGroup k Y) j y =
      (-1 : k) ^ (i * j) •
        (DirectSum.of (CohomologyGroup k Y) j y * DirectSum.of (CohomologyGroup k Y) i x) := by
  rw [of_mul_of_eq rfl, of_mul_of_eq (add_comm j i)]
  refine (congrArg _ (pairCup_comm rfl (add_comm j i) x y)).trans ?_
  exact map_smul (DirectSum.lof k ℕ (CohomologyGroup k Y) (i + j)) _ _

/-- Classes are determined by the restrictions to an open and closed part and its complement. -/
theorem ext_cohomologyRingMap_of_isClopen [T2Space Y] [ParacompactSpace Y] {D : Set Y}
    (hD : IsClopen D) {x y : CohomologyRing k Y}
    (h : cohomologyRingMap (R := k) (continuous_subtype_val : Continuous (Subtype.val : D → Y)) x =
      cohomologyRingMap continuous_subtype_val y)
    (h' : cohomologyRingMap (R := k)
      (continuous_subtype_val : Continuous (Subtype.val : ↥Dᶜ → Y)) x =
        cohomologyRingMap continuous_subtype_val y) : x = y := by
  refine DFinsupp.ext fun i => ext_relRestrict isClosed_empty hD ?_ ?_
  · have e := congrArg (fun y : CohomologyRing k D => y i) h
    exact (cohomologyRingMap_apply _ x i).symm.trans (e.trans (cohomologyRingMap_apply _ y i))
  · have e := congrArg (fun y : CohomologyRing k ↥Dᶜ => y i) h'
    exact (cohomologyRingMap_apply _ x i).symm.trans (e.trans (cohomologyRingMap_apply _ y i))

/-- The cohomology ring of a mod `p` cohomology sphere. -/
theorem IsModCohomologySphere.isSphereAlgebra {p : ℕ} [Fact p.Prime] [Nonempty Y] {q : ℕ}
    (h : IsModCohomologySphere p Y q) :
    IsSphereAlgebra (ZMod p) (CohomologyGroup (ZMod p) Y) q := by
  have hf : ∀ i, finrank (ZMod p) (CohomologyGroup (ZMod p) Y i) =
      (if i = 0 then 1 else 0) + if i = q then 1 else 0 := fun i => by
    have h₁ : FiniteDimensional (ZMod p) (CohomologyGroup (ZMod p) Y i) :=
      finiteDimensional_of_rankENat_lt_top ((h i).trans_lt (ENat.natCast_lt_top _))
    have h₂ := (rankENat_eq_finrank (M := CohomologyGroup (ZMod p) Y i)).symm.trans (h i)
    exact_mod_cast h₂
  have hf' : ∀ i, FiniteDimensional (ZMod p) (CohomologyGroup (ZMod p) Y i) := fun i =>
    finiteDimensional_of_rankENat_lt_top ((h i).trans_lt (ENat.natCast_lt_top _))
  refine ⟨fun {t v} hv => ?_, fun hq x => ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h₁ := hf t
    rw [ite_eq_right hc.1, ite_eq_right hc.2] at h₁
    have := finrank_zero_iff.1 h₁
    exact hv (Subsingleton.elim _ _)
  · obtain ⟨c, hc⟩ := exists_smul_one_eq_of_finrank_eq_one (k := ZMod p) (Y := Y)
      ((hf 0).trans (by rw [ite_eq_left rfl, ite_eq_right (by omega)])) x
    refine ⟨c, ?_⟩
    rw [hc]
    exact map_smul (DirectSum.lof (ZMod p) ℕ (CohomologyGroup (ZMod p) Y) 0) c _
  · refine (finrank_pos_iff_exists_ne_zero (R := ZMod p)).1 (Nat.pos_of_ne_zero fun h0 => ?_)
    rw [hf q, ite_eq_left (rfl : q = q)] at h0
    omega

end Cech

namespace OddPrime

/-- A surjective homomorphism preserves generating pairs. -/
theorem SpannedByPair.map {k R R' : Type*} [Field k] [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
    {A B : R} (h : SpannedByPair k A B) (f : R →ₐ[k] R') (hf : Function.Surjective f) :
    SpannedByPair k (f A) (f B) := fun y => by
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨c₀, c₁, c₂, c₃, rfl⟩ := h x
  exact ⟨c₀, c₁, c₂, c₃, by simp only [map_add, map_smul, map_one, map_mul]⟩

end OddPrime

namespace CechBorel

open TopComb.Cech OddPrime

attribute [local instance] fixedAction

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (hG : Nat.card G = p) (hp : p ≠ 2)
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [T2Space X]
  [ParacompactSpace X] (hX : Finitistic X) {n m : ℕ} (hnm : n ≤ m) (hm : 0 < m)

include hG hp hX hnm hm in
/-- **Generators of the cohomology of the fixed point set**: if `X` is totally nonhomologous to zero
with the cohomology ring of `Sⁿ × Sᵐ`, then there are `A, B ∈ Ȟ^*(F; ℤ_p)`, with components in
degrees at most `n` and `m` of the parities of `n` and `m`, such that `1, A, B, A B` span
`Ȟ^*(F; ℤ_p)` and `A²` is a combination of `1, A, B`. For `n ≥ 1` the component of degree `n` of
`A` has square zero. -/
theorem exists_generators_fixedPoints (h : IsCohomologySphereProduct (ZMod p) X n m)
    (hT : TotallyNonhomologous (G := G) p (∅ : Set X)) :
    ∃ A B : CohomologyRing (ZMod p) (MulAction.fixedPoints G X), SpannedByPair (ZMod p) A B ∧
      (∀ i, A i ≠ 0 → i ≤ n ∧ (Even i ↔ Even n)) ∧ (∀ i, B i ≠ 0 → i ≤ m ∧ (Even i ↔ Even m)) ∧
      (∃ c₀ c c' : ZMod p, A * A = c₀ • 1 + c • A + c' • B) ∧
      (1 ≤ n → DirectSum.of (CohomologyGroup (ZMod p) (MulAction.fixedPoints G X)) n (A n) *
        DirectSum.of (CohomologyGroup (ZMod p) (MulAction.fixedPoints G X)) n (A n) = 0) := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  have hN := fun i (hi : i > n + m) => h.subsingleton hi
  obtain ⟨a, b, hb, ha2, -⟩ := h
  obtain ⟨α, hα⟩ := hT n a
  obtain ⟨β, hβ⟩ := hT m b
  let φ : ∀ k, BorelGroup p G X k →ₗ[ZMod p] CohomologyRing (ZMod p) (MulAction.fixedPoints G X) :=
    fun k => fixedEvenEval W hG X ∘ₗ DirectSum.lof (ZMod p) ℕ (BorelGroup p G X) k
  have hφw : ∀ {k j : ℕ}, j ≤ k → ∀ z, φ k (wAct W k j z) = if Even (k - j) then φ j z else 0 :=
    fun h z => fixedEvenEval_wAct W hG hp h z
  have hφ1 : φ 0 borelOne = 1 := fixedEvenEval_one W hG
  have hφm : ∀ {i j k : ℕ} (h : i + j = k) x y, φ k (borelCup h x y) = φ i x * φ j y :=
    fun h x y => (congrArg _ (borelOf_mul_of_eq h x y).symm).trans (fixedEvenEval_mul W hG hp _ _)
  have hφd : ∀ {k j : ℕ} {z : BorelGroup p G X k}, φ k z j ≠ 0 → j ≤ k ∧ (Even j ↔ Even k) :=
    fun h => fixedEvenEval_apply_ne_zero W hG h
  let L₄ : (Fin 4 → ZMod p) →ₗ[ZMod p] CohomologyRing (ZMod p) (MulAction.fixedPoints G X) :=
    Fintype.linearCombination (ZMod p) ![1, φ n α, φ m β, φ n α * φ m β]
  let L₃ : (Fin 3 → ZMod p) →ₗ[ZMod p] CohomologyRing (ZMod p) (MulAction.fixedPoints G X) :=
    Fintype.linearCombination (ZMod p) ![1, φ n α, φ m β]
  have hL₄ : ∀ c, L₄ c = c 0 • 1 + c 1 • φ n α + c 2 • φ m β + c 3 • (φ n α * φ m β) := fun c => by
    simp [L₄, Fintype.linearCombination_apply, Fin.sum_univ_four]
  have hL₃ : ∀ c, L₃ c = c 0 • 1 + c 1 • φ n α + c 2 • φ m β := fun c => by
    simp [L₃, Fintype.linearCombination_apply, Fin.sum_univ_three]
  have hab0 : ringCup (rfl : n + m = n + m) a b ≠ 0 := fun h0 => by
    have e := congrFun (hb.1 (a₁ := ![0, 0, 0, 1]) (a₂ := 0) (by
      simp only [Fin.sum_univ_four, Matrix.cons_val, Pi.zero_apply, zero_smul, add_zero, zero_add,
        one_smul]
      rw [of_mul_of_eq rfl, h0, map_zero])) 3
    exact one_ne_zero e
  refine ⟨φ n α, φ m β, ?_, fun i hi => hφd hi, fun i hi => hφd hi, ?_, fun hn => ?_⟩
  · -- the span
    have hall : ∀ {k : ℕ} (z : BorelGroup p G X k), φ k z ∈ LinearMap.range L₄ := fun {k} z => by
      refine mem_of_lifts W hG (fun g => smul_empty_subset g)
        (fun k => (LinearMap.range L₄).comap (φ k)) (fun {k j} hjk z hz => ?_) (fun k x => ?_) z
      · refine (congrArg (· ∈ LinearMap.range L₄) (hφw hjk z)).mpr ?_
        split_ifs
        exacts [hz, zero_mem _]
      · refine mem_of_sphereProduct_basis hb (fun k => ((LinearMap.range L₄).comap (φ k)).map
          (toCech (G := G) (∅ : Set X) (Fp.{u} p) k).hom)
          ⟨borelOne, ⟨![1, 0, 0, 0], ?_⟩, toCech_borelOne⟩ ⟨α, ⟨![0, 1, 0, 0], ?_⟩, hα⟩
          ⟨β, ⟨![0, 0, 1, 0], ?_⟩, hβ⟩ ⟨borelCup rfl α β, ⟨![0, 0, 0, 1], ?_⟩,
            (toCech_borelCup rfl α β).trans (by rw [hα, hβ])⟩ x
        · rw [hL₄]
          simpa using hφ1.symm
        · rw [hL₄]
          simp
        · rw [hL₄]
          simp
        · rw [hL₄]
          simpa using (hφm rfl α β).symm
    have htop : ∀ y, y ∈ LinearMap.range L₄ := fun y => by
      induction y using DirectSum.induction_on with
      | zero => exact zero_mem _
      | add x y hx hy => exact add_mem hx hy
      | of i y =>
        obtain ⟨z, hz⟩ := exists_fixedEvenEval_eq W hG hX hN (k := i + 2 * (n + m + 1)) (by omega)
          (DirectSum.of _ i y) fun j hj => by
            by_cases hij : j = i
            · rw [hij, Nat.even_add, iff_true_right (even_two_mul _)]
            · exact absurd (DirectSum.of_eq_of_ne _ _ _ hij) hj
        exact (congrArg (· ∈ LinearMap.range L₄) hz).mp (hall z)
    intro y
    obtain ⟨c, rfl⟩ := htop y
    exact ⟨c 0, c 1, c 2, c 3, hL₄ c⟩
  · -- the square of `A`
    let P : ∀ k, Submodule (ZMod p) (BorelGroup p G X k) := fun k =>
      { carrier := {z | ∃ c : ZMod p, φ k z - c • (φ n α * φ m β) ∈ LinearMap.range L₃ ∧
          (k < n + m → c = 0) ∧ (1 ≤ n → ∀ h : n + m = k,
            (toCech (G := G) (∅ : Set X) (Fp.{u} p) k).hom z = c • ringCup h a b)}
        zero_mem' := ⟨0, by rw [map_zero, zero_smul, sub_zero]; exact zero_mem _, fun _ => rfl,
          fun _ h => by rw [map_zero, zero_smul]⟩
        add_mem' := by
          rintro z z' ⟨c, h₁, h₂, h₃⟩ ⟨c', h₁', h₂', h₃'⟩
          refine ⟨c + c', ?_, fun h => by rw [h₂ h, h₂' h, add_zero], fun hn h => ?_⟩
          · have e : φ k (z + z') - (c + c') • (φ n α * φ m β) =
                (φ k z - c • (φ n α * φ m β)) + (φ k z' - c' • (φ n α * φ m β)) := by
              rw [map_add]
              module
            rw [e]
            exact add_mem h₁ h₁'
          · rw [map_add, h₃ hn h, h₃' hn h, add_smul]
        smul_mem' := by
          rintro r z ⟨c, h₁, h₂, h₃⟩
          refine ⟨r * c, ?_, fun h => by rw [h₂ h, mul_zero], fun hn h => ?_⟩
          · have e : φ k (r • z) - (r * c) • (φ n α * φ m β) =
                r • (φ k z - c • (φ n α * φ m β)) := by
              rw [map_smul]
              module
            rw [e]
            exact Submodule.smul_mem _ r h₁
          · rw [map_smul, h₃ hn h, mul_smul] }
    have hall : ∀ {k : ℕ} (z : BorelGroup p G X k), z ∈ P k := fun {k} z => by
      refine mem_of_lifts W hG (fun g => smul_empty_subset g) P (fun {k j} hjk z hz => ?_)
        (fun k x => ?_) z
      · rcases hjk.lt_or_eq with hlt | rfl
        · obtain ⟨c, h₁, h₂, h₃⟩ := hz
          have h₀ : (toCech (G := G) (∅ : Set X) (Fp.{u} p) k).hom (wAct W k j z) = 0 :=
            toCech_wAct W hG (fun g => smul_empty_subset g) hlt z
          by_cases he : Even (k - j)
          · refine ⟨c, ?_, fun h => h₂ (by omega), fun hn h => ?_⟩
            · rw [hφw hjk, ite_eq_left he]
              exact h₁
            · rw [h₀, h₂ (by omega), zero_smul]
          · refine ⟨0, ?_, fun _ => rfl, fun _ _ => by rw [h₀, zero_smul]⟩
            rw [hφw hjk, ite_eq_right he, zero_smul, sub_zero]
            exact zero_mem _
        · rwa [wAct_self]
      · refine mem_of_sphereProduct_basis hb (fun k => (P k).map
          (toCech (G := G) (∅ : Set X) (Fp.{u} p) k).hom)
          ⟨borelOne, ⟨0, ⟨![1, 0, 0], ?_⟩, fun _ => rfl, fun _ h => by omega⟩, toCech_borelOne⟩
          ⟨α, ⟨0, ⟨![0, 1, 0], ?_⟩, fun _ => rfl, fun _ h => by omega⟩, hα⟩
          ⟨β, ⟨0, ⟨![0, 0, 1], ?_⟩, fun _ => rfl, fun _ h => by omega⟩, hβ⟩
          ⟨borelCup rfl α β, ⟨1, ⟨0, ?_⟩, fun h => absurd h (lt_irrefl _), fun _ _ => ?_⟩,
            (toCech_borelCup rfl α β).trans (by rw [hα, hβ])⟩ x
        · rw [hL₃, zero_smul, sub_zero]
          simpa using hφ1.symm
        · rw [hL₃, zero_smul, sub_zero]
          simp
        · rw [hL₃, zero_smul, sub_zero]
          simp
        · rw [map_zero, one_smul, hφm rfl α β, sub_self]
        · rw [one_smul]
          exact (toCech_borelCup rfl α β).trans (by rw [hα, hβ])
    obtain ⟨c, ⟨d, hd⟩, h₂, h₃⟩ := hall (borelCup rfl α α)
    have hc : c = 0 := by
      by_cases hlt : n + n < n + m
      · exact h₂ hlt
      · obtain rfl : n = m := by omega
        have e₁ : ringCup (rfl : n + n = n + n) a a = 0 := by
          rw [ite_eq_right (by omega), of_mul_of_eq rfl] at ha2
          exact DirectSum.of_injective _ (ha2.trans (map_zero _).symm)
        have e₂ := h₃ (by omega) rfl
        rw [(toCech_borelCup rfl α α).trans (by rw [hα]), e₁] at e₂
        exact (smul_eq_zero.1 e₂.symm).resolve_right hab0
    rw [hc, zero_smul, sub_zero, hφm rfl α α, hL₃] at hd
    exact ⟨d 0, d 1, d 2, hd.symm⟩
  · -- the component of degree `n`
    have e : φ n α n = groupMap (R := ZMod p) (X := MulAction.fixedPoints G X)
        continuous_subtype_val n a :=
      (fixedEvenEval_apply_self W hG n α).trans (by rw [hα])
    rw [ite_eq_right (by omega)] at ha2
    rw [e, ← cohomologyRingMap_of, ← map_mul, ha2, map_zero]

include hG hp hX hnm hm in
/-- **The totally nonhomologous case of Theorem VII.9.1** (Bredon, *Introduction to Compact
Transformation Groups*, p. 416): let `X` be a finitistic space with the cohomology ring of
`Sⁿ × Sᵐ`, `n ≤ m`, `0 < m`, coefficients in `ℤ_p`, `p` odd. If `X` is totally nonhomologous to zero
for an action of a group of order `p`, then the fixed point set has the cohomology ring of
`S^q × S^r`, `P³(q)`, the disjoint union of a point and `P²(q)`, or the disjoint union of `S^q` and
`S^r`, with the restrictions on the degrees listed in the cases (1)–(4) of the theorem. -/
theorem sphereProduct_of_totallyNonhomologous (h : IsCohomologySphereProduct (ZMod p) X n m)
    (hT : TotallyNonhomologous (G := G) p (∅ : Set X)) :
    (∃ q ≤ n, ∃ r ≤ m, Even (n - q) ∧ Even (m - r) ∧
      IsCohomologySphereProduct (ZMod p) (MulAction.fixedPoints G X) q r) ∨
    (Even n ∧ Even m ∧ ∃ q, 1 ≤ q ∧ q < n ∧ Even q ∧
      IsCohomologyProjectiveSpace (ZMod p) (MulAction.fixedPoints G X) 3 q) ∨
    (Even n ∧ Even m ∧ ∃ q, 1 ≤ q ∧ q < n ∧ Even q ∧
      ∃ D : Set (MulAction.fixedPoints G X), IsClopen D ∧ IsModCohomologyDisk p ↥Dᶜ ∅ 0 ∧
        IsCohomologyProjectiveSpace (ZMod p) D 2 q) ∨
    ∃ q r, ((Even n ∧ Even m ∧ Even q ∧ Even r ∧ q ≤ m ∧ r ≤ m) ∨
        (Even n ∧ Odd m ∧ Odd q ∧ Odd r ∧ q ≤ m ∧ r ≤ m) ∨
        (Odd n ∧ Even m ∧ Odd q ∧ Odd r ∧ q ≤ n ∧ r ≤ n)) ∧
      ∃ D : Set (MulAction.fixedPoints G X), IsClopen D ∧ IsModCohomologySphere p D q ∧
        IsModCohomologySphere p ↥Dᶜ r := by
  have hN := fun i (hi : i > n + m) => h.subsingleton hi
  have := fun i => (h.finrank_eq i).1
  have hf := (finiteDimensional_and_sum_finrank_fixedPoints_le hG hX hN).1
  have hV := fun i (hi : n + m < i) => subsingleton_fixedPoints hG hX hN hi
  have hr : totalRank (ZMod p) (MulAction.fixedPoints G X) (n + m) = 4 :=
    ((sum_finrank_fixed_eq_iff p hG ∅ isClosed_empty (smul_empty_subset (G := G)) hX (n + m)
      hN).2 hT).trans h.totalRank_eq
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hp' := (Fact.out : p.Prime)
    intro h0
    have h₁ : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    exact hp ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 p).1 h₁))
  obtain ⟨A, B, hS, hA, hB, ⟨c₀, c, c', hAA⟩, hAn⟩ :=
    exists_generators_fixedPoints hG hp hX hnm hm h hT
  have hind := hS.independent hV hr
  have : Nonempty (MulAction.fixedPoints G X) := by
    by_contra hne
    have := not_nonempty_iff.1 hne
    rw [totalRank_of_isEmpty] at hr
    omega
  have hA' : ∀ {D : Set (MulAction.fixedPoints G X)} {Z : CohomologyRing (ZMod p)
      (MulAction.fixedPoints G X)} {d : ℕ}, (∀ i, Z i ≠ 0 → i ≤ d ∧ (Even i ↔ Even d)) →
      ∀ i, (cohomologyRingMap (R := ZMod p) (continuous_subtype_val :
        Continuous (Subtype.val : D → MulAction.fixedPoints G X)) Z) i ≠ 0 →
          i ≤ d ∧ (Even i ↔ Even d) := fun hZ i hi => hZ i fun h0 => hi (by
    rw [cohomologyRingMap_apply, h0, map_zero])
  have hsp : (∃ D : Set (MulAction.fixedPoints G X), IsClopen D ∧
      totalRank (ZMod p) D (n + m) = 2 ∧ totalRank (ZMod p) ↥Dᶜ (n + m) = 2) →
      ∃ q r, ((Even n ∧ Even m ∧ Even q ∧ Even r ∧ q ≤ m ∧ r ≤ m) ∨
        (Even n ∧ Odd m ∧ Odd q ∧ Odd r ∧ q ≤ m ∧ r ≤ m) ∨
        (Odd n ∧ Even m ∧ Odd q ∧ Odd r ∧ q ≤ n ∧ r ≤ n)) ∧
      ∃ D : Set (MulAction.fixedPoints G X), IsClopen D ∧ IsModCohomologySphere p D q ∧
        IsModCohomologySphere p ↥Dᶜ r := by
    rintro ⟨D, hD, h₁, h₂⟩
    have key : ∀ E : Set (MulAction.fixedPoints G X), IsClopen E →
        totalRank (ZMod p) E (n + m) = 2 → E.Nonempty ∧ ∃ q, IsModCohomologySphere p E q :=
      fun E hE hr => by
        have hne : Nonempty E := by
          by_contra hne
          have := not_nonempty_iff.1 hne
          rw [totalRank_of_isEmpty] at hr
          omega
        obtain ⟨q, -, hq⟩ := exists_isModCohomologySphere p (Y := E) (N := n + m)
          (finiteDimensional_of_isClopen hE) (fun i hi => subsingleton_of_isClopen hE (hV i hi)) hr
        exact ⟨Set.nonempty_coe_sort.1 hne, q, hq⟩
    obtain ⟨hne, q, hq⟩ := key D hD h₁
    obtain ⟨hne', r, hr'⟩ := key Dᶜ hD.compl h₂
    have := hne.to_subtype
    have := hne'.to_subtype
    refine ⟨q, r, ?_, D, hD, hq, hr'⟩
    refine two_spheres hq.isSphereAlgebra hr'.isSphereAlgebra hnm (hA' hA) (hA' hB) (hA' hA)
      (hA' hB) (hS.map _ (surjective_cohomologyRingMap_of_isClopen hD hne))
      (hS.map _ (surjective_cohomologyRingMap_of_isClopen hD.compl hne')) fun c₁ c₂ c₃ e e' => ?_
    refine (hind 0 c₁ c₂ c₃ (ext_cohomologyRingMap_of_isClopen hD ?_ ?_)).2
    · rw [map_zero, ← e]
      simp only [map_add, map_smul, map_mul, zero_smul, zero_add]
    · rw [map_zero, ← e']
      simp only [map_add, map_smul, map_mul, zero_smul, zero_add]
  have hconst : ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
      (x : CohomologyGroup (ZMod p) Y 0), ∃ c : ZMod p,
        DirectSum.of (CohomologyGroup (ZMod p) Y) 0 x = c • 1 := fun {Y} _ _ _ x => by
    obtain ⟨c, rfl⟩ := exists_smul_one_eq_of_connectedSpace (k := ZMod p) x
    exact ⟨c, map_smul (DirectSum.lof (ZMod p) ℕ (CohomologyGroup (ZMod p) Y) 0) c _⟩
  rcases exists_decomposition_of_finrank_four hr with hc | hD | ⟨y, hy, hy'⟩
  · -- a connected fixed point set
    rcases connected_classification hV hr cohomologyRing_of_mul_of_comm h2 hA hB hAn hconst hS
      hAA with ⟨q, r, hq, hqn, hqe, hr, hrm, hre, a, b, ha, hb, hab⟩ |
        ⟨q, hq, hqn, hn, hm, hqe, hP⟩
    · refine Or.inl ⟨q, hqn, r, hrm, (Nat.even_sub hqn).2 hqe.symm, (Nat.even_sub hrm).2 hre.symm,
        a, b, hab, ?_, ?_⟩
      · rw [ite_eq_right (by omega), ha]
      · rw [ite_eq_right (by omega), hb]
    · exact Or.inr (Or.inl ⟨hn, hm, q, hq, hqn, hqe, hP⟩)
  · exact Or.inr (Or.inr (Or.inr (hsp hD)))
  · -- a component of total rank three
    have hD : IsClopen (connectedComponent y) :=
      isClopen_connectedComponent_of_finite (k := ZMod p) y
    have : ConnectedSpace (connectedComponent y) :=
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have hne' : Nonempty ↥(connectedComponent y)ᶜ := by
      by_contra hne
      have := not_nonempty_iff.1 hne
      rw [totalRank_of_isEmpty] at hy'
      omega
    have hfC := fun i => finiteDimensional_of_isClopen (k := ZMod p) hD.compl i
    have hfD := fun i => finiteDimensional_of_isClopen (k := ZMod p) hD i
    have e := finrank_of_totalRank_one hfC
      (fun i hi => subsingleton_of_isClopen hD.compl (hV i hi)) hy'
    have hC := exists_eq_algebraMap (k := ZMod p) (Y := ↥(connectedComponent y)ᶜ)
      ((e 0).trans (ite_eq_left rfl)) fun i hi =>
        finrank_zero_iff.1 ((e i).trans (ite_eq_right hi.ne'))
    let f := cohomologyRingMap (R := ZMod p) (continuous_subtype_val :
      Continuous (Subtype.val : connectedComponent y → MulAction.fixedPoints G X))
    let g := cohomologyRingMap (R := ZMod p) (continuous_subtype_val :
      Continuous (Subtype.val : ↥(connectedComponent y)ᶜ → MulAction.fixedPoints G X))
    obtain ⟨a, ha⟩ := hC (g A)
    obtain ⟨b, hb⟩ := hC (g B)
    rw [Algebra.algebraMap_eq_smul_one] at ha hb
    have hgA : g (A - a • 1) = 0 := by rw [map_sub, map_smul, map_one, ha, sub_self]
    have hgB : g (B - b • 1) = 0 := by rw [map_sub, map_smul, map_one, hb, sub_self]
    have hAA' : (A - a • 1) * (A - a • 1) = (c₀ + c * a + c' * b - a * a) • 1 +
        ((c - 2 * a) • (A - a • 1) + c' • (B - b • 1)) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hAA]
      module
    have hc0 : c₀ + c * a + c' * b - a * a = 0 := by
      have e₁ := congrArg g hAA'
      simp only [map_mul, map_add, map_smul, hgA, hgB, map_one, smul_zero, add_zero,
        mul_zero] at e₁
      refine (smul_eq_zero.1 e₁.symm).resolve_right fun h1 => ?_
      have h1' : DirectSum.of (CohomologyGroup (ZMod p) ↥(connectedComponent y)ᶜ) 0
        (one PUnit.{1} _ (ZMod p)) = 0 := h1
      exact one_ne_zero_of_nonempty (k := ZMod p) (Y := ↥(connectedComponent y)ᶜ)
        (DirectSum.of_injective 0 (h1'.trans (map_zero _).symm))
    rw [hc0, zero_smul, zero_add] at hAA'
    have hz : ∀ (Z : CohomologyRing (ZMod p) (MulAction.fixedPoints G X)) (z : ZMod p) (d : ℕ),
        1 ≤ d → (Z - z • 1) d = Z d := fun Z z d hd => by
      have e₁ : (1 : CohomologyRing (ZMod p) (MulAction.fixedPoints G X)) d = 0 :=
        DirectSum.of_eq_of_ne (β := CohomologyGroup (ZMod p) (MulAction.fixedPoints G X)) 0 d
          (one PUnit.{1} (MulAction.fixedPoints G X) (ZMod p)) (by omega)
      have e₂ : (z • (1 : CohomologyRing (ZMod p) (MulAction.fixedPoints G X))) d =
        z • (1 : CohomologyRing (ZMod p) (MulAction.fixedPoints G X)) d := rfl
      rw [DirectSum.sub_apply, e₂, e₁, smul_zero, sub_zero]
    have hZ : ∀ {Z : CohomologyRing (ZMod p) (MulAction.fixedPoints G X)} (z : ZMod p) {d : ℕ},
        (∀ i, Z i ≠ 0 → i ≤ d ∧ (Even i ↔ Even d)) → ∀ i, 1 ≤ i → f (Z - z • 1) i ≠ 0 →
          i ≤ d ∧ (Even i ↔ Even d) := fun {Z} z {d} hZ i hi hi' => hZ i fun h0 => hi' (by
      rw [cohomologyRingMap_apply, hz Z z i hi, h0, map_zero])
    have hind' := hind.sub a b
    obtain ⟨q, hq, hqn, hn, hm, hqe, hP⟩ := projective_part (k := ZMod p)
      (V := CohomologyGroup (ZMod p) (connectedComponent y)) (N := n + m)
      (fun i hi => subsingleton_of_isClopen hD (hV i hi)) hy cohomologyRing_of_mul_of_comm h2 hconst
      (n := n) (m := m) (A := f (A - a • 1)) (B := f (B - b • 1)) (hZ a hA) (hZ b hB)
      (fun hn => by
        rw [cohomologyRingMap_apply, hz A a n hn, ← cohomologyRingMap_of, ← map_mul, hAn hn,
          map_zero])
      (fun c₁ c₂ c₃ e => (hind' 0 c₁ c₂ c₃ (ext_cohomologyRingMap_of_isClopen hD (by
          rw [map_zero, ← e]
          simp only [f, map_add, map_smul, map_mul, zero_smul, zero_add]) (by
          change g _ = g 0
          simp only [map_add, map_smul, map_mul, zero_smul, map_zero, zero_add, hgA, hgB,
            smul_zero, mul_zero]))).2)
      (l := c - 2 * a) (l' := c') (by rw [← map_mul, hAA', map_add, map_smul, map_smul])
    refine Or.inr (Or.inr (Or.inl ⟨hn, hm, q, hq, hqn, hqe, _, hD, fun i => ?_, hP⟩))
    exact (rankENat_eq_finrank (M := PairGroup (ZMod p) ↥(connectedComponent y)ᶜ ∅ i)).trans
      (congrArg _ (e i))

end CechBorel

end TopComb
