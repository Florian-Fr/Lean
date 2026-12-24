module

public import TopComb.CechBorel.ProjectiveReductionRing
public import TopComb.CechBorel.ProjectiveGenerator
public import TopComb.CechBorel.ProjectiveFixedSet
public import TopComb.Algebra.BorelProjectiveIntegral
public import TopComb.EulerCharacteristic.Basic

/-!
# Integral cohomology projective spaces

Relations between `X ∼_ℤ Pʰ(n)` and `X ∼_q Pʰ(n)` for the primes `q`.

* `TopComb.Cech.IsCohomologyProjectiveSpace.reduce`: `X ∼_ℤ Pʰ(n)` implies `X ∼_q Pʰ(n)`;
* `TopComb.Cech.isCohomologyProjectiveSpace_int`: if `Ȟ^*(Y; ℤ)` is finitely generated and
  torsion free and `Y` is a cohomology projective space modulo every prime, then `Y ∼_ℤ Pᵏ(m)`
  with the numbers `k`, `m` of any of the primes;
* `TopComb.Cech.bijective_groupMap_int`: a map to `X ∼_ℤ Pʰ(n)`, `h ≥ 1`, which induces
  isomorphisms on `Ȟⁿ` modulo all primes induces an isomorphism on `Ȟⁿ( · ; ℤ)`.

These are the last steps of the proof of Theorem VII.5.1 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 394.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum

universe u

namespace TopComb.Cech

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra
  instMulActionIntOfSubtractionMonoid instSMulWithZeroInt AddGroup.intSMulWithZero

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

section Reduce

variable (q : ℕ) [Fact q.Prime]

/-- Reduction of a combination of powers. -/
theorem reduceRingHom_sum_pow {m l : ℕ} (a : CohomologyGroup ℤ Y m) (c : Fin l → ℤ) :
    reduceRingHom q Y (∑ j, c j • DirectSum.of (CohomologyGroup ℤ Y) m a ^ (j : ℕ)) =
      ∑ j, ((c j : ℤ) : ZMod q) • DirectSum.of (CohomologyGroup (ZMod q) Y) m
        (reduceHom q ∅ m a) ^ (j : ℕ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [reduceRingHom_smul, map_pow, reduceRingHom_of]

/-- **Reduction of a basis of powers**: if `1, a, …, aʰ` is a basis of `Ȟ^*(Y; ℤ)`, then the
powers of the reduction of `a` are a basis of `Ȟ^*(Y; ℤ_q)`. -/
theorem bijective_powers_reduce {l m : ℕ} {a : CohomologyGroup ℤ Y m}
    (ha : Function.Bijective fun c : Fin l → ℤ =>
      ∑ j, c j • DirectSum.of (CohomologyGroup ℤ Y) m a ^ (j : ℕ)) :
    Function.Bijective fun c : Fin l → ZMod q => ∑ j, c j •
      DirectSum.of (CohomologyGroup (ZMod q) Y) m (reduceHom q ∅ m a) ^ (j : ℕ) := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hlin : ∀ d : Fin l → ℤ, ∑ j, ((q : ℤ) * d j) • DirectSum.of (CohomologyGroup ℤ Y) m a ^
      (j : ℕ) = (q : ℤ) • ∑ j, d j • DirectSum.of (CohomologyGroup ℤ Y) m a ^ (j : ℕ) :=
    fun d => sum_mul_smul_pow a (q : ℤ) d
  constructor
  · refine (injective_iff_map_eq_zero (Fintype.linearCombination (ZMod q) fun j : Fin l =>
      DirectSum.of (CohomologyGroup (ZMod q) Y) m (reduceHom q ∅ m a) ^ (j : ℕ))).2 fun c hc => ?_
    choose d hd using fun j => ZMod.intCast_surjective (c j)
    obtain rfl : (fun j => ((d j : ℤ) : ZMod q)) = c := funext hd
    obtain ⟨y, hy⟩ := (reduceRingHom_eq_zero_iff q _).1 ((reduceRingHom_sum_pow q a d).trans hc)
    obtain ⟨e, rfl⟩ := ha.2 y
    have h1 : (fun j => (q : ℤ) * e j) = d := ha.1 ((hlin e).trans hy)
    funext j
    rw [← h1]
    simp
  · have htf : ∀ i (x : CohomologyGroup ℤ Y i), q • x = 0 → x = 0 := by
      intro i x hx
      obtain ⟨d, hd⟩ := ha.2 (DirectSum.of (CohomologyGroup ℤ Y) i x)
      have h1 : (fun j => (q : ℤ) * d j) = 0 := by
        refine ha.1 ((hlin d).trans ?_)
        have h2 : (q : ℤ) • ∑ j, d j • DirectSum.of (CohomologyGroup ℤ Y) m a ^ (j : ℕ) = 0 := by
          refine (congrArg ((q : ℤ) • ·) hd).trans ?_
          rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hx, map_zero]
        exact h2.trans (sum_zero_smul_pow a).symm
      have h3 : d = 0 := funext fun j => (mul_eq_zero.1 (congrFun h1 j)).resolve_left hq0
      refine DirectSum.of_injective i (hd.symm.trans ?_)
      rw [h3, map_zero]
      exact sum_zero_smul_pow a
    have hsurj : Function.Surjective (reduceRingHom q Y) := by
      intro y
      induction y using DirectSum.induction_on with
      | zero => exact ⟨0, map_zero _⟩
      | of i y =>
        obtain ⟨x, rfl⟩ := surjective_reduceHom q (htf (i + 1)) y
        exact ⟨_, reduceRingHom_of q i x⟩
      | add x y hx hy =>
        obtain ⟨x', rfl⟩ := hx
        obtain ⟨y', rfl⟩ := hy
        exact ⟨x' + y', map_add _ _ _⟩
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨c, rfl⟩ := ha.2 x
    exact ⟨_, (reduceRingHom_sum_pow q a c).symm⟩

/-- **`X ∼_ℤ Pʰ(n)` implies `X ∼_q Pʰ(n)`** for every prime `q`. -/
theorem IsCohomologyProjectiveSpace.reduce {h n : ℕ} (hn : 1 ≤ n)
    (hY : IsCohomologyProjectiveSpace ℤ Y h n) : IsCohomologyProjectiveSpace (ZMod q) Y h n := by
  obtain ⟨a, ha⟩ := (isTruncatedPolynomial_iff hn).1 hY
  exact (isTruncatedPolynomial_iff hn).2 ⟨_, bijective_powers_reduce q ha⟩

end Reduce

/-- The integral cohomology ring is finitely generated as a group if the groups are finitely
generated and vanish in high degrees. -/
theorem finite_cohomologyRing (h : CohomologyFG Y ∅ intCoeff.{u}) :
    Module.Finite ℤ (CohomologyRing ℤ Y) := by
  obtain ⟨hf, N, hN⟩ := h
  have hf' : ∀ i, Module.Finite ℤ (CohomologyGroup ℤ Y i) := hf
  refine Module.Finite.of_surjective (∑ i : Fin (N + 1),
    DirectSum.lof ℤ ℕ (CohomologyGroup ℤ Y) i ∘ₗ
    (LinearMap.proj i : (∀ i : Fin (N + 1), CohomologyGroup ℤ Y i) →ₗ[ℤ] _)) ?_
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro x _
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
  | of i x =>
    by_cases hi : i < N + 1
    · refine ⟨Pi.single ⟨i, hi⟩ x, ?_⟩
      rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => ?_)
        fun h => absurd (Finset.mem_univ _) h]
      · exact congrArg (DirectSum.of (CohomologyGroup ℤ Y) i) (Pi.single_eq_same (M := fun i :
          Fin (N + 1) => CohomologyGroup ℤ Y i) ⟨i, hi⟩ x)
      · exact (congrArg (DirectSum.of (CohomologyGroup ℤ Y) j) (Pi.single_eq_of_ne (M := fun i :
          Fin (N + 1) => CohomologyGroup ℤ Y i) hj x)).trans (map_zero _)
    · have h0 : x = 0 := (hN i (by omega)).elim _ _
      rw [h0, map_zero]
      exact Submodule.zero_mem _

/-- **A basis of powers modulo all primes is a basis of powers over `ℤ`.** -/
theorem bijective_powers_of_forall_prime (h : CohomologyFG Y ∅ intCoeff.{u}) {l m : ℕ}
    (a : CohomologyGroup ℤ Y m) (ha : ∀ q : ℕ, [Fact q.Prime] → Function.Bijective
      fun c : Fin l → ZMod q => ∑ j, c j •
        DirectSum.of (CohomologyGroup (ZMod q) Y) m (reduceHom q ∅ m a) ^ (j : ℕ)) :
    Function.Bijective fun c : Fin l → ℤ =>
      ∑ j, c j • DirectSum.of (CohomologyGroup ℤ Y) m a ^ (j : ℕ) := by
  have := finite_cohomologyRing h
  refine bijective_of_forall_prime (fun j : Fin l => DirectSum.of (CohomologyGroup ℤ Y) m a ^
    (j : ℕ)) (fun q hq c hc j => ?_) fun q hq x => ?_
  · have : Fact q.Prime := ⟨hq⟩
    obtain ⟨y, hy⟩ := hc
    have h1 := (reduceRingHom_sum_pow q a c).symm.trans
      ((reduceRingHom_eq_zero_iff q _).2 ⟨y, hy⟩)
    have h2 := congrFun (@(ha q).1 (fun j => ((c j : ℤ) : ZMod q)) 0 (h1.trans
      (sum_zero_smul_pow (R := ZMod q) (l := l) (V := CohomologyGroup (ZMod q) Y)
        (reduceHom q ∅ m a)).symm)) j
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2
  · have : Fact q.Prime := ⟨hq⟩
    obtain ⟨c, hc⟩ := (ha q).2 (reduceRingHom q Y x)
    choose d hd using fun j => ZMod.intCast_surjective (c j)
    obtain rfl : (fun j => ((d j : ℤ) : ZMod q)) = c := funext hd
    obtain ⟨y, hy⟩ := (reduceRingHom_eq_zero_iff q (x - ∑ j, d j •
      DirectSum.of (CohomologyGroup ℤ Y) m a ^ (j : ℕ))).1 (by
        rw [map_sub, reduceRingHom_sum_pow, sub_eq_zero]; exact hc.symm)
    refine ⟨d, y, ?_⟩
    rw [hy, add_sub_cancel]

/-- **Universal coefficients for torsion-free cohomology**: `rk_q Ȟⁱ(Y; ℤ_q) = rk Ȟⁱ(Y; ℤ)`. -/
theorem finrank_mod_eq_finrank_int (q : ℕ) [Fact q.Prime] (h : CohomologyFG Y ∅ intCoeff.{u})
    (htf : ∀ i (x : CohomologyGroup ℤ Y i), q • x = 0 → x = 0) (i : ℕ) :
    Module.finrank (ZMod q) (CohomologyGroup (ZMod q) Y i) =
      Module.finrank ℤ (CohomologyGroup ℤ Y i) := by
  have hker : ∀ i, Nat.card (nsmulAddMonoidHom (α := CohomologyGroup ℤ Y i) q).ker = 1 := by
    intro i
    rw [show (nsmulAddMonoidHom (α := CohomologyGroup ℤ Y i) q).ker = ⊥ from
      (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => htf i x hx]
    exact Nat.card_unique
  have h1 := card_cohomology_mod q h i
  have : Module.Finite (ZMod q) (CohomologyGroup (ZMod q) Y i) := (gradedFG_cohomology_mod q h).1 i
  have h2 : Nat.card (CohomologyGroup (ZMod q) Y i) =
      q ^ Module.finrank ℤ (CohomologyGroup ℤ Y i) :=
    h1.trans ((congrArg₂ (fun a b => q ^ Module.finrank ℤ (CohomologyGroup ℤ Y i) * a * b)
      (hker i) (hker (i + 1))).trans (by rw [mul_one, mul_one]))
  rw [Module.natCard_eq_pow_finrank (K := ZMod q), Nat.card_zmod] at h2
  exact Nat.pow_right_injective (Fact.out : q.Prime).two_le h2

section Primes

variable (h : CohomologyFG Y ∅ intCoeff.{u})
  (htf : ∀ q : ℕ, q.Prime → ∀ i (x : CohomologyGroup ℤ Y i), q • x = 0 → x = 0)
include h htf

/-- **The numbers `k` and `m` do not depend on the prime.** -/
theorem projective_numbers_unique {q q' : ℕ} [Fact q.Prime] [Fact q'.Prime] {k m k' m' : ℕ}
    (hm : 1 ≤ m) (hm' : 1 ≤ m') (hY : IsCohomologyProjectiveSpace (ZMod q) Y k m)
    (hY' : IsCohomologyProjectiveSpace (ZMod q') Y k' m') : k' = k ∧ (1 ≤ k → m' = m) := by
  have hr : ∀ i, Module.finrank (ZMod q) (CohomologyGroup (ZMod q) Y i) =
      Module.finrank (ZMod q') (CohomologyGroup (ZMod q') Y i) := fun i =>
    (finrank_mod_eq_finrank_int q h (htf q Fact.out) i).trans
      (finrank_mod_eq_finrank_int q' h (htf q' Fact.out) i).symm
  have hsum : ∀ (q : ℕ) [Fact q.Prime] {k m : ℕ}, IsCohomologyProjectiveSpace (ZMod q) Y k m →
      ∃ N, ∀ M ≥ N, ∑ i ∈ Finset.range M,
        Module.finrank (ZMod q) (CohomologyGroup (ZMod q) Y i) = k + 1 := by
    intro q _ k m hY
    obtain ⟨N, hN⟩ := (gradedFG_cohomology_mod q h).2
    have : ∀ i, FiniteDimensional (ZMod q) (CohomologyGroup (ZMod q) Y i) :=
      (gradedFG_cohomology_mod q h).1
    refine ⟨N + 1, fun M hM => ?_⟩
    obtain ⟨a, ha⟩ := hY
    rw [← ha.finrank_eq]
    exact (finrank_eq_sum_of_bounded fun i hi => hN i (by omega)).symm
  obtain ⟨N, hN⟩ := hsum q hY
  obtain ⟨N', hN'⟩ := hsum q' hY'
  have hk : k' = k := by
    have h1 := hN (max N N') (le_max_left _ _)
    have h2 := hN' (max N N') (le_max_right _ _)
    rw [Finset.sum_congr rfl fun i _ => hr i, h2] at h1
    omega
  subst hk
  refine ⟨rfl, fun hk => ?_⟩
  have hle : ∀ (q q' : ℕ) [Fact q.Prime] [Fact q'.Prime] {m m' : ℕ}, 1 ≤ m → 1 ≤ m' →
      IsCohomologyProjectiveSpace (ZMod q) Y k' m → IsCohomologyProjectiveSpace (ZMod q') Y k' m' →
      (∀ i, Module.finrank (ZMod q) (CohomologyGroup (ZMod q) Y i) =
        Module.finrank (ZMod q') (CohomologyGroup (ZMod q') Y i)) → m' ≤ m := by
    intro q q' _ _ m m' hm hm' hY hY' hr
    by_contra hlt
    obtain ⟨a, ha⟩ := hY'
    have h1 := CechBorel.subsingleton_of_bijective_powers ha.bijective (i := m) fun j _ hij => by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · omega
      · have := Nat.le_mul_of_pos_left m' hj
        omega
    have h2 := (hr m).symm.trans (CechBorel.finrank_cohomologyGroup_eq_one hY hk hm)
    rw [Module.finrank_zero_of_subsingleton] at h2
    omega
  exact le_antisymm (hle q q' hm hm' hY hY' hr) (hle q' q hm' hm hY' hY fun i => (hr i).symm)

/-- **Integral cohomology projective spaces from the primes** (Bredon, *Introduction to Compact
Transformation Groups*, p. 394). Let `Ȟ^*(Y; ℤ)` be finitely generated and torsion free, and assume
that `Y` is a cohomology projective space modulo every prime, `Y ∼_q Pᵏ(m)` for one prime `q`.
Then `Y ∼_ℤ Pᵏ(m)`. -/
theorem isCohomologyProjectiveSpace_int
    (hp : ∀ p : ℕ, [Fact p.Prime] → ∃ k m, 1 ≤ m ∧ IsCohomologyProjectiveSpace (ZMod p) Y k m)
    {q : ℕ} [Fact q.Prime] {k m : ℕ} (hm : 1 ≤ m)
    (hY : IsCohomologyProjectiveSpace (ZMod q) Y k m) : IsCohomologyProjectiveSpace ℤ Y k m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine (isTruncatedPolynomial_iff hm).2 ⟨0, bijective_powers_of_forall_prime h _ ?_⟩
    intro p _
    obtain ⟨k', m', hm', hY'⟩ := hp p
    obtain ⟨rfl, -⟩ := projective_numbers_unique h htf hm hm' hY hY'
    obtain ⟨b, hb⟩ := hY'
    refine (congrArg Function.Bijective (funext fun c => ?_)).mp hb.bijective
    exact Finset.sum_congr rfl fun j _ => by
      obtain rfl : j = 0 := Fin.ext (by omega)
      rw [Fin.val_zero, pow_zero, pow_zero]
  · have hfin : Module.Finite ℤ (CohomologyGroup ℤ Y m) := h.1 m
    obtain ⟨b, hb⟩ := exists_generator_of_finrank_one (CohomologyGroup ℤ Y m)
      (fun p hp => htf p hp m) ((finrank_mod_eq_finrank_int q h (htf q Fact.out) m).symm.trans
        (CechBorel.finrank_cohomologyGroup_eq_one hY hk hm))
    refine (isTruncatedPolynomial_iff hm).2 ⟨b, bijective_powers_of_forall_prime h b ?_⟩
    intro p _
    obtain ⟨k', m', hm', hY'⟩ := hp p
    obtain ⟨rfl, h2⟩ := projective_numbers_unique h htf hm hm' hY hY'
    obtain rfl := h2 hk
    obtain ⟨c, hc⟩ := (isTruncatedPolynomial_iff hm').1 hY'
    obtain ⟨x, rfl⟩ := surjective_reduceHom p (htf p Fact.out (m' + 1)) c
    obtain ⟨r, rfl⟩ := hb x
    have hr : ((r : ℤ) : ZMod p) ≠ 0 := by
      intro hr0
      have h3 : reduceHom p ∅ m' (r • b) = 0 := by
        obtain ⟨s, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hr0
        exact (reduceHom_eq_zero_iff p _).2 ⟨s • b,
          (Nat.cast_smul_eq_nsmul ℤ p (s • b)).symm.trans (mul_smul (p : ℤ) s b).symm⟩
      have h4 := smul_eq_zero_of_bijective_powers hk hc (r := 1)
        ((one_smul _ _).trans h3)
      exact one_ne_zero h4
    have h5 := bijective_powers_smul hc (Units.mk0 _ hr)⁻¹
    refine (congrArg Function.Bijective (funext fun c => ?_)).mp h5
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    have h6 : reduceHom p ∅ m' (r • b) = ((r : ℤ) : ZMod p) •
        (reduceHom p ∅ m' b : CohomologyGroup (ZMod p) Y m') := by
      exact map_intCast_smul (reduceHom p (∅ : Set Y) m') ℤ (ZMod p) r b
    rw [h6]
    refine ((DirectSum.lof (ZMod p) ℕ (CohomologyGroup (ZMod p) Y) m').map_smul _ _).symm.trans ?_
    refine congrArg _ ?_
    rw [smul_smul, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ hr, one_smul]

end Primes

/-- **Isomorphisms modulo all primes** (Bredon, *Introduction to Compact Transformation Groups*,
p. 394): let `X ∼_ℤ Pʰ(n)`, `h, n ≥ 1`, and let `f : Y → X` be a map with `Ȟⁿ(Y; ℤ)` finitely
generated. If `f^* : Ȟⁿ(X; ℤ_p) → Ȟⁿ(Y; ℤ_p)` is an isomorphism for every prime `p`, then so is
`f^* : Ȟⁿ(X; ℤ) → Ȟⁿ(Y; ℤ)`. -/
theorem bijective_groupMap_int {h n : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n)
    (hX : IsCohomologyProjectiveSpace ℤ X h n) {f : Y → X} (hf : Continuous f)
    [Module.Finite ℤ (CohomologyGroup ℤ Y n)] (hp : ∀ p : ℕ, [Fact p.Prime] →
      Function.Bijective (groupMap (R := ZMod p) hf n)) :
    Function.Bijective (groupMap (R := ℤ) hf n) := by
  obtain ⟨a, ha⟩ := (isTruncatedPolynomial_iff hn).1 hX
  have hred : ∀ (p : ℕ) [Fact p.Prime] (r : ℤ),
      reduceHom p ∅ n (r • groupMap hf n a) = groupMap (R := ZMod p) hf n
        (((r : ℤ) : ZMod p) • (reduceHom p ∅ n a : CohomologyGroup (ZMod p) X n)) := by
    intro p _ r
    refine (map_intCast_smul (reduceHom p (∅ : Set Y) n) ℤ (ZMod p) r _).trans ?_
    refine Eq.trans ?_ (map_smul (groupMap (R := ZMod p) hf n) _ _).symm
    exact congrArg _ (reduceHom_groupMap p hf n a)
  have key := bijective_of_forall_prime (fun _ : Fin 1 => groupMap (R := ℤ) hf n a) ?_ ?_
  · have h1 : ∀ r : ℤ, ∑ j : Fin 1, (fun _ : Fin 1 => r) j • groupMap (R := ℤ) hf n a =
        groupMap (R := ℤ) hf n (r • a) := fun r => by
      rw [Fin.sum_univ_one, map_smul]
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨r, rfl⟩ := exists_smul_eq_of_bijective_powers hh hn ha x
      have h2 : (fun _ : Fin 1 => r) = 0 := key.1 ((h1 r).trans (hx.trans
        ((h1 0).trans ((congrArg _ (zero_smul ℤ a)).trans (map_zero _))).symm))
      obtain rfl : r = 0 := congrFun h2 0
      exact zero_smul ℤ a
    · intro y
      obtain ⟨c, hc⟩ := key.2 y
      have h2 : (fun _ : Fin 1 => c 0) = c := funext fun j => congrArg c (Subsingleton.elim _ _)
      refine ⟨c 0 • a, (h1 (c 0)).symm.trans ?_⟩
      rw [h2]
      exact hc
  · intro p hpr c hc j
    have : Fact p.Prime := ⟨hpr⟩
    obtain ⟨y, hy⟩ := hc
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [Fin.sum_univ_one] at hy
    have h1 := (reduceHom_eq_zero_iff p (A := (∅ : Set Y)) _).2
      ⟨y, (Nat.cast_smul_eq_nsmul ℤ p y).symm.trans hy⟩
    rw [hred] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (smul_eq_zero_of_bijective_powers hh
      (bijective_powers_reduce p ha) ((hp p).1 (h1.trans (map_zero _).symm)))
  · intro p hpr y
    have : Fact p.Prime := ⟨hpr⟩
    obtain ⟨x, hx⟩ := (hp p).2 (reduceHom p ∅ n y)
    obtain ⟨r, rfl⟩ := exists_smul_eq_of_bijective_powers hh hn (bijective_powers_reduce p ha) x
    obtain ⟨s, rfl⟩ := ZMod.intCast_surjective r
    obtain ⟨z, hz⟩ := (reduceHom_eq_zero_iff p (A := (∅ : Set Y))
      (y - s • groupMap (R := ℤ) hf n a)).1 (by rw [map_sub, hred, hx, sub_self])
    refine ⟨fun _ => s, z, ?_⟩
    rw [Nat.cast_smul_eq_nsmul]
    refine Eq.trans ?_ (congrArg (_ + ·) hz.symm)
    rw [Fin.sum_univ_one, add_sub_cancel]

end TopComb.Cech
