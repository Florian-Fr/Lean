module

public import TopComb.CechBorel.PowerRing

/-!
# The equation of the reduced power for the fixed set on a cohomology quaternionic projective space

Let `p` be an odd prime, let `G` have order `p` and act on the finitistic space `X ∼_p Pʰ(4)` with
nonempty fixed set `F`, let `α ∈ Ȟ⁴_G(X; ℤ_p)` be a lift of the generator `a` of `Ȟ⁴(X; ℤ_p)`, and
let `u ∈ Ȟ^*(F; ℤ_p)` be the value of `α | F` at `t = 1`. In `Ȟ_G^*(X; ℤ_p)`
`P¹ α = ∑ⱼ Aⱼ t^{p + 1 - 2j} αʲ` with `j ≤ (p + 1) / 2`, and at `t = 1` this gives
`∑ⱼ Aⱼ uʲ = P¹ u + 2 u₀ + u₂` (`CechBorel.exists_quaternionic_equation`).

This is the equation in the proofs of Theorems VII.3.4, VII.3.5 and VII.3.6 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), pp. 385–387.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum Finset TopComb.Smith

universe u

namespace TopComb.CechBorel

section Combination

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X] (W : ClassifyingGenerators.{u} p G)
  (hG : Nat.card G = p) {h n : ℕ} {a : Cech.CohomologyGroup (ZMod p) X n}
  (ha : Function.Bijective fun c : Fin (h + 1) → ZMod p =>
    ∑ j, c j • DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a ^ (j : ℕ))
  {α : BorelGroup p G X n} (hα : (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom α = a)

include hG ha hα in
/-- **The classes of `Ȟᴺ_G(X; ℤ_p)`**, `X ∼_p Pʰ(n)`, are the combinations of the classes
`w_{N - jn} αʲ` with `j ≤ h` and `jn ≤ N`. -/
theorem exists_combination_powers {N M : ℕ} (hM : N < M * n) (z : BorelGroup p G X N) :
    ∃ A : ℕ → ZMod p, (∀ j, h < j → A j = 0) ∧ (∀ j, N < j * n → A j = 0) ∧
      DirectSum.of (BorelGroup p G X) N z = ∑ j ∈ range M,
        A j • (W.pull X (N - j * n) * DirectSum.of (BorelGroup p G X) n α ^ j) := by
  obtain ⟨l, hl, hl'⟩ := exists_power_lifts ha hα
  obtain ⟨x, hx⟩ := (bijective_of_lifts p (∅ : Set X) hG l hl smul_empty_subset W.w W.ne_zero N).2 z
  have hx' : DirectSum.of (BorelGroup p G X) N z = ∑ i : Fin (N + 1), W.pull X (N - i) *
      DirectSum.of (BorelGroup p G X) i (l i (x i)) := by
    rw [← hx, map_sum]
    exact Finset.sum_congr rfl fun i _ => of_act W _ _
  let S : Submodule (ZMod p) (ℕ → ZMod p) :=
    { carrier := {A | (∀ j, h < j → A j = 0) ∧ ∀ j, N < j * n → A j = 0}
      add_mem' := fun {A B} hA hB => ⟨
        fun j hj => by rw [Pi.add_apply, hA.1 j hj, hB.1 j hj, add_zero],
        fun j hj => by rw [Pi.add_apply, hA.2 j hj, hB.2 j hj, add_zero]⟩
      zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      smul_mem' := fun r A hA => ⟨fun j hj => by rw [Pi.smul_apply, hA.1 j hj, smul_zero],
        fun j hj => by rw [Pi.smul_apply, hA.2 j hj, smul_zero]⟩ }
  let Φ : (ℕ → ZMod p) →ₗ[ZMod p] BorelRing p G X := ∑ j ∈ range M,
    (LinearMap.toSpanSingleton (ZMod p) (BorelRing p G X)
      (W.pull X (N - j * n) * DirectSum.of (BorelGroup p G X) n α ^ j)) ∘ₗ LinearMap.proj j
  have hΦ : ∀ A, Φ A = ∑ j ∈ range M,
      A j • (W.pull X (N - j * n) * DirectSum.of (BorelGroup p G X) n α ^ j) := fun A => by
    rw [LinearMap.sum_apply]
    rfl
  suffices H : DirectSum.of (BorelGroup p G X) N z ∈ S.map Φ by
    obtain ⟨A, hA, e⟩ := H
    exact ⟨A, hA.1, hA.2, e.symm.trans (hΦ A)⟩
  rw [hx']
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨c, hc⟩ := hl' i (x i)
  rw [hc, Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  by_cases hij : (i : ℕ) = j * n
  · have hjN : (j : ℕ) * n ≤ N := hij ▸ Nat.lt_succ_iff.1 i.2
    rw [hij, degreePart_pow_same]
    refine ⟨Pi.single (j : ℕ) 1, ⟨fun k hk => ?_, fun k hk => ?_⟩, ?_⟩
    · exact Pi.single_eq_of_ne (by have := j.2; omega) _
    · exact Pi.single_eq_of_ne (by rintro rfl; omega) _
    · rw [hΦ, sum_eq_single (j : ℕ), Pi.single_eq_same, one_smul]
      · intro k _ hk
        rw [Pi.single_eq_of_ne hk, zero_smul]
      · intro hj
        refine absurd (mem_range.2 ?_) hj
        by_contra hlt
        have := Nat.mul_le_mul_right n (not_lt.1 hlt)
        omega
  · rw [degreePart_pow_ne α hij, mul_zero]
    exact Submodule.zero_mem _

end Combination

section Equation

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **The equation of the reduced power `P¹`** for the fixed set `F` on `X ∼_p Pʰ(4)`, `p` odd.
There are a generator `a` of `Ȟ^*(X; ℤ_p)`, an element `u` of `Ȟ^*(F; ℤ_p)` whose powers
`1, u, …, uʰ` are a basis, and numbers `Aⱼ` with `P¹ a = A_{(p+1)/2} a^{(p+1)/2}` and
`∑_{j ≤ (p+1)/2} Aⱼ uʲ = P¹ u + 2 u₀ + u₂`. The component `u₄` is the restriction of `a`, and `u`
has no components in odd degrees and in degrees above `4`. -/
theorem exists_quaternionic_equation (hp : p ≠ 2) (hG : Nat.card G = p) (hX : Cech.Finitistic X)
    {h : ℕ} (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h 4)
    (hF : (MulAction.fixedPoints G X).Nonempty) :
    ∃ (a : Cech.CohomologyGroup (ZMod p) X 4) (u : Cech.CohomologyRing (ZMod p) (fixedSub G X))
      (A : ℕ → ZMod p), IsTruncatedGenerator (ZMod p) h
        (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 a) ∧
      (Function.Bijective fun d : Fin (h + 1) → ZMod p => ∑ j, d j • u ^ (j : ℕ)) ∧
      (∀ i > 4, u i = 0) ∧
      u 4 = Cech.groupMap (continuous_subtype_val :
        Continuous (Subtype.val : fixedSub G X → X)) 4 a ∧
      (∀ i, Odd i → Subsingleton (Cech.CohomologyGroup (ZMod p) (fixedSub G X) i)) ∧
      (∀ j, h < j → A j = 0) ∧
      Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 a) =
        A ((p + 1) / 2) • DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 a ^ ((p + 1) / 2) ∧
      ∑ j ∈ range ((p + 1) / 2 + 1), A j • u ^ j = Cech.ringPower 1 u +
        (2 : ZMod p) • degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) (fixedSub G X)) 0 u +
          degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) (fixedSub G X)) 2 u := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  obtain ⟨a, haT⟩ := hP
  have ha := haT.bijective
  obtain ⟨α, hα⟩ := exists_lift_generator hG (by norm_num) ha hF
  obtain ⟨q, hq⟩ : ∃ q, p = 2 * q + 1 := (Fact.out : p.Prime).odd_of_ne_two hp
  have hq2 : (p + 1) / 2 = q + 1 := by omega
  let β : BorelGroup p G (fixedSub G X) 4 := borelGroupMap
    (f := (Subtype.val : fixedSub G X → X)) continuous_subtype_val (fun _ _ => rfl) 4 α
  have hβ : fixedRingMap p G X (DirectSum.of (BorelGroup p G X) 4 α) =
      DirectSum.of (BorelGroup p G (fixedSub G X)) 4 β := fixedRingMap_of 4 α
  have hFt := fixedSub_smul (G := G) (X := X)
  have hodd : ∀ i, Odd i → Subsingleton (Cech.CohomologyGroup (ZMod p) (fixedSub G X) i) := by
    obtain ⟨l, hl, -⟩ := exists_power_lifts ha hα
    refine subsingleton_fixed_of_odd p hG (∅ : Set X) hp isClosed_empty smul_empty_subset hX
      (fun i x => ⟨l i x, hl i x⟩) (tsum_rank_lt_top p ha) fun i hi => ?_
    refine subsingleton_of_bijective_powers ha fun j _ hij => ?_
    exact Nat.not_even_iff_odd.2 hi (hij ▸ (by decide : Even 4).mul_left j)
  have hpow : ∀ (N j : ℕ), Even N → dehomogenize W hG hFt (W.pull _ N *
      DirectSum.of (BorelGroup p G (fixedSub G X)) 4 β ^ j) =
        dehomogenize W hG hFt (DirectSum.of (BorelGroup p G (fixedSub G X)) 4 β) ^ j :=
    fun N j hN => by
      rw [dehomogenize_pull_mul W hG hFt (Or.inr hN)]
      exact (dehomogenize_pow W hG hFt
        (of_mem_evenPart W hG hFt (Or.inr ⟨by decide, hodd⟩) β) j).2
  obtain ⟨A, hA₁, -, hA⟩ := exists_combination_powers W hG ha hα (N := 4 + 2 * 1 * (p - 1))
    (M := (p + 1) / 2 + 1) (by omega) ((reducedPower Set.univ ∅ 1 4 _ rfl).hom α)
  rw [← ringPower_of] at hA
  refine ⟨a, dehomogenize W hG hFt (DirectSum.of (BorelGroup p G (fixedSub G X)) 4 β), A, haT, ?_,
    fun i hi => dehomogenize_of_apply_of_gt W hG hFt hi β, ?_, hodd, hA₁, ?_, ?_⟩
  · refine bijective_powers_fixed W hG ha hα hX _ fun M => ⟨2 * M, by omega, fun j _ => ?_⟩
    rw [hβ]
    exact hpow _ j (even_tsub (even_two_mul M) ((by decide : Even 4).mul_left j))
  · rw [← hα, ← toCech_borelGroupMap]
    exact dehomogenize_of_apply_self W hG hFt 4 β
  · have e := congrArg (fibreRingMap p G X) hA
    rw [fibreRingMap_ringPower, fibreRingMap_of, hα, map_sum, sum_range_succ,
      sum_eq_zero fun j hj => ?_] at e
    · rw [zero_add, map_smul, map_mul, map_pow, fibreRingMap_of, hα,
        show 4 + 2 * 1 * (p - 1) - (p + 1) / 2 * 4 = 0 by omega, pull_zero, map_one, one_mul] at e
      exact e
    · have hj' := mem_range.1 hj
      rw [map_smul, map_mul, fibreRingMap_pull W (by omega), zero_mul, smul_zero]
  · have e := congrArg (fun z => dehomogenize W hG hFt (fixedRingMap p G X z)) hA
    rw [show fixedRingMap p G X (ringPower 1 (DirectSum.of (BorelGroup p G X) 4 α)) =
        ringPower 1 (fixedRingMap p G X (DirectSum.of (BorelGroup p G X) 4 α)) from
          borelRingMap_ringPower _ _ _ _, hβ,
      dehomogenize_ringPower_one W hG hFt hp (by decide) hodd,
      map_sum, map_sum] at e
    rw [add_assoc]
    refine Eq.trans (sum_congr rfl fun j hj => ?_) (e.symm.trans (congrArg _ ?_))
    · rw [map_smul, map_smul, map_mul, map_pow, hβ]
      rw [show fixedRingMap p G X (W.pull X _) = W.pull (fixedSub G X) _ from
        borelRingMap_pull W _ _ _, hpow]
      have h₁ : 4 + 2 * 1 * (p - 1) = 2 * (2 * q + 2) := by omega
      rw [h₁]
      exact even_tsub (even_two_mul _) ((by decide : Even 4).mul_left j)
    · have h₁ : ∀ i, Odd i → degreePart (ZMod p)
          (Cech.CohomologyGroup (ZMod p) (fixedSub G X)) i (dehomogenize W hG hFt
            (DirectSum.of (BorelGroup p G (fixedSub G X)) 4 β)) = 0 := fun i hi => by
        have := hodd i hi
        rw [degreePart_apply, Subsingleton.elim (dehomogenize W hG hFt
          (DirectSum.of (BorelGroup p G (fixedSub G X)) 4 β) i) 0, map_zero]
      simp [sum_range_succ, h₁ 1 (by decide), h₁ 3 (by decide)]

end Equation

end TopComb.CechBorel
