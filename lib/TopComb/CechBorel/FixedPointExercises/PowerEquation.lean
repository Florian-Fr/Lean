module

public import TopComb.CechBorel.QuaternionicPrime

/-!
# The reduced power `P¹` and the fixed set on cohomology projective spaces

Let `p` be an odd prime, let `G` have order `p` and act on the finitistic space `X ∼_p Pʰ(n)`, `n`
even, with a fixed point, let `α ∈ Ȟⁿ_G(X; ℤ_p)` be a lift of a generator `a` of `Ȟⁿ(X; ℤ_p)`, and
let `u ∈ Ȟ^*(F; ℤ_p)` be the value of `α | F` at `t = 1`. In `Ȟ_G^*(X; ℤ_p)` the class `P¹ α` is a
combination of the classes `αʲ` with coefficients in `H^*(BG; ℤ_p)`, and at `t = 1` this gives
`f(u) = P¹ u + ∑ⱼ ((n - j) / 2) uⱼ` for a polynomial `f` over `ℤ_p`
(`CechBorel.exists_power_equation`).

For a component `C` of `F` with `C ∼_p P^{h_C}(n_C)`, on which `u` has the value `v_C` in degree
zero, it follows that `f(v_C) = (n / 2) v_C`, and `f'(v_C) = (n - n_C) / 2` if `h_C ≥ 1`
(`CechBorel.exists_component_equations`).

For `n = 4` this is the argument in G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), pp. 385–387; for `n = 8` it is used for actions on cohomology Cayley planes
(Exercises VII.1 and VII.10, pp. 428–429).
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum Finset Polynomial TopComb.Smith

universe u

namespace TopComb.CechBorel

variable {p : ℕ} [Fact p.Prime]

section Equation

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **The equation of the reduced power `P¹`** for the fixed set `F` on `X ∼_p Pʰ(n)`, `p` odd, `n`
even. There are a generator `a` of `Ȟ^*(X; ℤ_p)`, an element `u` of `Ȟ^*(F; ℤ_p)` whose powers
`1, u, …, uʰ` are a basis, and numbers `Aⱼ`, which are zero unless `j ≤ h` and
`j n ≤ n + 2 (p - 1)`, such that `P¹ a = A_m a^m` if `m n = n + 2 (p - 1)` and
`∑ⱼ Aⱼ uʲ = P¹ u + ∑_{j ≤ n} ((n - j) / 2) uⱼ`. The element `u` has no components in odd degrees and
in degrees above `n`. -/
theorem exists_power_equation (hp : p ≠ 2) (hG : Nat.card G = p) (hX : Cech.Finitistic X)
    {h n : ℕ} (hn : 1 ≤ n) (hn' : Even n) (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h n)
    (hF : (MulAction.fixedPoints G X).Nonempty) {M : ℕ} (hM : n + 2 * (p - 1) < M * n) :
    ∃ (a : Cech.CohomologyGroup (ZMod p) X n) (u : Cech.CohomologyRing (ZMod p) (fixedSub G X))
      (A : ℕ → ZMod p), IsTruncatedGenerator (ZMod p) h
        (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a) ∧
      (Function.Bijective fun d : Fin (h + 1) → ZMod p => ∑ j, d j • u ^ (j : ℕ)) ∧
      (∀ i > n, u i = 0) ∧
      (∀ i, Odd i → Subsingleton (Cech.CohomologyGroup (ZMod p) (fixedSub G X) i)) ∧
      (∀ j, h < j → A j = 0) ∧ (∀ j, n + 2 * (p - 1) < j * n → A j = 0) ∧
      (∀ m, m * n = n + 2 * (p - 1) →
        Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a) =
          A m • DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a ^ m) ∧
      ∑ j ∈ range M, A j • u ^ j = Cech.ringPower 1 u +
        ∑ j ∈ range (n + 1), (((n - j) / 2 : ℕ) : ZMod p) •
          degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) (fixedSub G X)) j u := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  obtain ⟨a, haT⟩ := hP
  have ha := haT.bijective
  obtain ⟨α, hα⟩ := exists_lift_generator hG hn ha hF
  let β : BorelGroup p G (fixedSub G X) n := borelGroupMap
    (f := (Subtype.val : fixedSub G X → X)) continuous_subtype_val (fun _ _ => rfl) n α
  have hβ : fixedRingMap p G X (DirectSum.of (BorelGroup p G X) n α) =
      DirectSum.of (BorelGroup p G (fixedSub G X)) n β := fixedRingMap_of n α
  have hFt := fixedSub_smul (G := G) (X := X)
  have hodd : ∀ i, Odd i → Subsingleton (Cech.CohomologyGroup (ZMod p) (fixedSub G X) i) := by
    obtain ⟨l, hl, -⟩ := exists_power_lifts ha hα
    refine subsingleton_fixed_of_odd p hG (∅ : Set X) hp isClosed_empty smul_empty_subset hX
      (fun i x => ⟨l i x, hl i x⟩) (tsum_rank_lt_top p ha) fun i hi => ?_
    refine subsingleton_of_bijective_powers ha fun j _ hij => ?_
    exact Nat.not_even_iff_odd.2 hi (hij ▸ hn'.mul_left j)
  have hpow : ∀ (N j : ℕ), Even N → dehomogenize W hG hFt (W.pull _ N *
      DirectSum.of (BorelGroup p G (fixedSub G X)) n β ^ j) =
        dehomogenize W hG hFt (DirectSum.of (BorelGroup p G (fixedSub G X)) n β) ^ j :=
    fun N j hN => by
      rw [dehomogenize_pull_mul W hG hFt (Or.inr hN)]
      exact (dehomogenize_pow W hG hFt
        (of_mem_evenPart W hG hFt (Or.inr ⟨hn', hodd⟩) β) j).2
  obtain ⟨A, hA₁, hA₂, hA⟩ := exists_combination_powers W hG ha hα (N := n + 2 * 1 * (p - 1))
    (M := M) (by simpa using hM) ((reducedPower Set.univ ∅ 1 n _ rfl).hom α)
  rw [← ringPower_of] at hA
  refine ⟨a, dehomogenize W hG hFt (DirectSum.of (BorelGroup p G (fixedSub G X)) n β), A, haT, ?_,
    fun i hi => dehomogenize_of_apply_of_gt W hG hFt hi β, hodd, hA₁, hA₂, fun m hm => ?_, ?_⟩
  · refine bijective_powers_fixed W hG ha hα hX _ fun M => ⟨2 * M, by omega, fun j _ => ?_⟩
    rw [hβ]
    exact hpow _ j (even_tsub (even_two_mul M) (hn'.mul_left j))
  · have e := congrArg (fibreRingMap p G X) hA
    have hmM : m < M := by
      by_contra hle
      have := Nat.mul_le_mul_right n (not_lt.1 hle)
      omega
    rw [fibreRingMap_ringPower, fibreRingMap_of, hα, map_sum,
      sum_eq_single m (fun j hj hjm => ?_) fun h => absurd (mem_range.2 hmM) h] at e
    · rw [map_smul, map_mul, map_pow, fibreRingMap_of, hα,
        show n + 2 * 1 * (p - 1) - m * n = 0 by omega, pull_zero, map_one, one_mul] at e
      exact e
    · rw [map_smul]
      rcases lt_or_gt_of_ne hjm with hlt | hlt
      · have := Nat.mul_lt_mul_of_pos_right hlt hn
        rw [map_mul, fibreRingMap_pull W (by omega), zero_mul, smul_zero]
      · have := Nat.mul_lt_mul_of_pos_right hlt hn
        rw [hA₂ j (by omega), zero_smul]
  · have e := congrArg (fun z => dehomogenize W hG hFt (fixedRingMap p G X z)) hA
    rw [show fixedRingMap p G X (ringPower 1 (DirectSum.of (BorelGroup p G X) n α)) =
        ringPower 1 (fixedRingMap p G X (DirectSum.of (BorelGroup p G X) n α)) from
          borelRingMap_ringPower _ _ _ _, hβ,
      dehomogenize_ringPower_one W hG hFt hp hn' hodd, map_sum, map_sum] at e
    refine Eq.trans (sum_congr rfl fun j hj => ?_) e.symm
    rw [map_smul, map_smul, map_mul, map_pow, hβ]
    rw [show fixedRingMap p G X (W.pull X _) = W.pull (fixedSub G X) _ from
      borelRingMap_pull W _ _ _, hpow]
    refine even_tsub (hn'.add ?_) (hn'.mul_left j)
    rw [mul_one]
    exact even_two_mul _

end Equation

section Component

variable {C : Type u} [TopologicalSpace C]

/-- If `x` has no components in the degrees `0 < j < m`, then `P¹ x` has no component of degree
`m`. -/
theorem degreePart_ringPower_one_eq_zero {x : Cech.CohomologyRing (ZMod p) C} {m : ℕ}
    (hx : ∀ j < m, j ≠ 0 → degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) j x = 0) :
    degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) m (Cech.ringPower 1 x) = 0 := by
  classical
  have := (Fact.out : p.Prime).two_le
  conv_lhs => rw [← DirectSum.sum_support_of x, map_sum, map_sum]
  refine sum_eq_zero fun j _ => ?_
  by_cases hm : m = j + 2 * 1 * (p - 1)
  · by_cases hj : j = 0
    · rw [Cech.ringPower_eq_zero (by omega), map_zero]
    · have h := hx j (by omega) hj
      rw [degreePart_apply] at h
      rw [h, map_zero, map_zero]
  · exact Cech.degreePart_ringPower_of_ne hm _

variable {f : (ZMod p)[X]} {x : Cech.CohomologyRing (ZMod p) C} {v : ZMod p} {n : ℕ}
  (h0 : degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 0 x = algebraMap (ZMod p) _ v)
  (hE : aeval x f = Cech.ringPower 1 x + ∑ j ∈ range (n + 1), (((n - j) / 2 : ℕ) : ZMod p) •
    degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) j x)

include h0 hE

/-- **The equation in degree zero**: `f(v) = (n / 2) v`. -/
theorem eval_eq_half_mul [Nonempty C] : f.eval v = ((n / 2 : ℕ) : ZMod p) * v := by
  have : Nontrivial (Cech.CohomologyRing (ZMod p) C) :=
    ⟨DirectSum.of _ 0 (Cech.one PUnit.{1} _ (ZMod p)), 0, fun h =>
      Cech.one_ne_zero_of_nonempty (k := ZMod p) (Y := C)
        (DirectSum.of_injective 0 (h.trans (map_zero _).symm))⟩
  have h := congrArg (degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) 0) hE
  rw [degreePart_zero_aeval h0, map_add, degreePart_ringPower_one_eq_zero (by omega), zero_add,
    map_sum, sum_eq_single 0 (fun j _ hj => by
      rw [map_smul, degreePart_degreePart_ne hj.symm, smul_zero]) (by simp), map_smul,
    degreePart_degreePart_same, h0, Algebra.smul_def, ← map_mul, Nat.sub_zero] at h
  exact (algebraMap (ZMod p) (Cech.CohomologyRing (ZMod p) C)).injective h

/-- **The equation in the lowest positive degree** `m ≤ n` of `x`: `f'(v) = (n - m) / 2`. -/
theorem derivative_eval_eq_half {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hx : ∀ j < m, j ≠ 0 → degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) j x = 0)
    (hxm : degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) m x ≠ 0) :
    f.derivative.eval v = (((n - m) / 2 : ℕ) : ZMod p) := by
  have h := congrArg (degreePart (ZMod p) (Cech.CohomologyGroup (ZMod p) C) m) hE
  rw [degreePart_aeval_of_lt h0 f hx (by omega) (by omega), map_add,
    degreePart_ringPower_one_eq_zero hx, zero_add, map_sum,
    sum_eq_single m (fun j _ hj => by
      rw [map_smul, degreePart_degreePart_ne hj.symm, smul_zero])
      (fun h => absurd (mem_range.2 (by omega)) h), map_smul, degreePart_degreePart_same] at h
  by_contra h3
  exact (sub_ne_zero.2 h3) ((smul_eq_zero.1 (by rw [sub_smul, h, sub_self])).resolve_right hxm)

end Component

section Relations

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **The equations for the components of the fixed set** on `X ∼_p Pʰ(n)`, `p` odd, `n` even: there
are a generator `a` of `Ȟⁿ(X; ℤ_p)`, a polynomial `f` over `ℤ_p` with coefficients `Aⱼ = 0` unless
`j ≤ h` and `j n ≤ n + 2 (p - 1)`, different numbers `v_C ∈ ℤ_p` for the components `C`, and types
`C ∼_p P^{h_C}(n_C)` such that `P¹ a = A_m a^m` if `m n = n + 2 (p - 1)`, `f(v_C) = (n / 2) v_C`,
and, if `h_C ≥ 1`, `n_C` is even and `f'(v_C) = (n - n_C) / 2`. -/
theorem exists_component_equations (hp : p ≠ 2) (hG : Nat.card G = p) (hX : Cech.Finitistic X)
    {h n : ℕ} (hn : 1 ≤ n) (hn' : Even n) (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h n)
    (hF : (MulAction.fixedPoints G X).Nonempty) :
    ∃ (a : Cech.CohomologyGroup (ZMod p) X n) (f : (ZMod p)[X])
      (v : ConnectedComponents (MulAction.fixedPoints G X) → ZMod p)
      (h' n' : ConnectedComponents (MulAction.fixedPoints G X) → ℕ),
      IsTruncatedGenerator (ZMod p) h (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a) ∧
      (∀ j, h < j → f.coeff j = 0) ∧ (∀ j, n + 2 * (p - 1) < j * n → f.coeff j = 0) ∧
      (∀ m, m * n = n + 2 * (p - 1) →
        Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a) =
          f.coeff m • DirectSum.of (Cech.CohomologyGroup (ZMod p) X) n a ^ m) ∧
      Finite (ConnectedComponents (MulAction.fixedPoints G X)) ∧
      (∀ C : ConnectedComponents (MulAction.fixedPoints G X), IsClopen (Cech.componentSet C)) ∧
      Function.Injective v ∧ (∀ C, f.eval (v C) = ((n / 2 : ℕ) : ZMod p) * v C) ∧
      (∀ C, Cech.IsCohomologyProjectiveSpace (ZMod p) (Cech.componentSet C) (h' C) (n' C)) ∧
      ∑ᶠ C, (h' C + 1) = h + 1 ∧
      ∀ C, 1 ≤ h' C → 1 ≤ n' C ∧ n' C ≤ n ∧ Even (n' C) ∧
        f.derivative.eval (v C) = (((n - n' C) / 2 : ℕ) : ZMod p) := by
  have hM : n + 2 * (p - 1) < (n + 2 * (p - 1) + 1) * n :=
    (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right _ hn)
  obtain ⟨a, u, A, ha, hu, hun, hodd, hA₁, hA₂, hA, hE⟩ :=
    exists_power_equation hp hG hX hn hn' hP hF hM
  set M := n + 2 * (p - 1) + 1
  have hadj : Algebra.adjoin (ZMod p) {u} = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨l, rfl⟩ := hu.2 x
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) _) _
  have hclosed : IsClosed (fixedSub G X : Set X) :=
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have : ParacompactSpace (fixedSub G X) := hclosed.isClosedEmbedding_subtypeVal.paracompactSpace
  have hne : Nonempty (fixedSub G X) := hF.to_subtype
  obtain ⟨h1, -, h3, h', n', h4, h5, h6, -, h8⟩ := Cech.exists_projective_components u hu hun
  let r := fun D : ConnectedComponents (fixedSub G X) => Cech.cohomologyRingMap (R := ZMod p)
    (continuous_subtype_val : Continuous (Subtype.val : Cech.componentSet D → fixedSub G X))
  have hr : ∀ D i, degreePart (ZMod p) _ i (r D u) = r D (degreePart (ZMod p) _ i u) :=
    fun D i => by
      rw [degreePart_apply, degreePart_apply, Cech.cohomologyRingMap_of,
        Cech.cohomologyRingMap_apply]
  have hr' : ∀ D i, r D u i = Cech.groupMap (continuous_subtype_val :
      Continuous (Subtype.val : Cech.componentSet D → fixedSub G X)) i (u i) := fun D i =>
    Cech.cohomologyRingMap_apply _ _ _
  choose v hv using fun D => Cech.exists_algebraMap_eq_of_connectedSpace (k := ZMod p) (r D u 0)
  let f : (ZMod p)[X] := ∑ j ∈ range M, monomial j (A j)
  have hfc : ∀ j, f.coeff j = A j := fun j => by
    rw [finsetSum_coeff]
    by_cases hj : j < M
    · rw [sum_eq_single j (fun i _ hi => coeff_monomial_of_ne _ hi.symm)
        (fun h => absurd (mem_range.2 hj) h), coeff_monomial_same]
    · rw [sum_eq_zero fun i hi => coeff_monomial_of_ne _ (by
        have := mem_range.1 hi
        omega), hA₂ j ?_]
      exact (Nat.lt_of_succ_le (not_lt.1 hj)).trans_le (Nat.le_mul_of_pos_right _ hn)
  have hEf : ∀ D, aeval (r D u) f = Cech.ringPower 1 (r D u) +
      ∑ j ∈ range (n + 1), (((n - j) / 2 : ℕ) : ZMod p) • degreePart (ZMod p) _ j (r D u) := by
    intro D
    rw [← Cech.cohomologyRingMap_ringPower]
    refine Eq.trans ?_ ((congrArg (r D) hE).trans ((map_add _ _ _).trans
      (congrArg _ ((map_sum _ _ _).trans (sum_congr rfl fun j _ => by rw [map_smul, hr])))))
    rw [map_sum, map_sum]
    exact sum_congr rfl fun j _ => by
      rw [aeval_monomial, map_smul, map_pow, Algebra.smul_def]
  have hC : ∀ D : ConnectedComponents (fixedSub G X), Nonempty (Cech.componentSet D) := fun D =>
    (Cech.nonempty_componentSet D).to_subtype
  refine ⟨a, f, v, h', n', ha, fun j hj => (hfc j).trans (hA₁ j hj),
    fun j hj => (hfc j).trans (hA₂ j hj), fun m hm => (hfc m).symm ▸ hA m hm, h1, h3, ?_, ?_,
    h4, h6, fun D hD => ?_⟩
  · intro D D' hDD
    by_contra hne
    exact Cech.value_ne_of_adjoin hadj h3 hne (hv D) (hv D') hDD
  · intro D
    have := hC D
    exact eval_eq_half_mul (hv D) (hEf D)
  · obtain ⟨h9, h10⟩ := h8 D hD
    refine ⟨h9, h5 D, ?_, derivative_eval_eq_half (hv D) (hEf D) h9 (h5 D) ?_ ?_⟩
    · refine Nat.not_odd_iff_even.1 fun ho => h10 ?_
      have := hodd _ ho
      rw [Subsingleton.elim (u (n' D)) 0, map_zero]
    · intro j hj hj0
      obtain ⟨b, hb⟩ := h4 D
      have := subsingleton_of_bijective_powers hb.bijective (i := j) fun i _ hi => by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact hj0 (by rw [hi, zero_mul])
        · have := Nat.le_mul_of_pos_left (n' D) hi0
          omega
      rw [degreePart_apply, Subsingleton.elim (r D u j) 0, map_zero]
    · intro h
      refine h10 ((hr' D _).symm.trans (DirectSum.of_injective _ (h.trans (map_zero _).symm)))

end Relations

end TopComb.CechBorel
