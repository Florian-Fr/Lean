module

public import TopComb.CechBorel.DualityInvolution
public import TopComb.CechBorel.FixedPointExercises.SquareRestrictions
public import TopComb.CechBorel.SphereProductDegrees

/-!
# Involutions on cohomology products of two spheres with a projective 3-space as fixed set

Let `ℤ₂` act on a finitistic space `X` with the mod 2 cohomology ring of `Sⁿ × Sᵐ`, `n ≤ m`, such
that the fixed set `F` has the mod 2 cohomology ring of `P³(q)`, `q ≥ 1`. Then `q < n`, and if
`n < 2q`, then `2q ≤ m < 3q` (`CechBorel.degrees_of_fixedPoints_projective_three`).

**Proof.** The ranks relative to a fixed point `x₀` are one in the degrees `n`, `m`, `n + m` and in
the degrees `q`, `2q`, `3q`. The ranks above the degree `2q` give `2q ≤ m` for `n < 2q`. In this
case a lift `α ∈ Ȟⁿ_G(X, x₀)` of the generator of degree `n` restricts to `t^{n - q} x` in
`Ȟ_G^*(F, x₀)`, where `x` is the generator of degree `q`, and the coefficient of `Sq^q α` in
`Ȟ^{2q}(F, x₀)` is `Sq^q x = x² ≠ 0`. All classes of degree less than `m` are multiples of `α`, and
their coefficient in `Ȟ^{2q}(F, x₀)` is zero. Hence `n + q ≥ m`, and `n = q` is excluded, since
then `Sqⁿ α` restricts to zero on the fibre and is a multiple of `t`.

This is Exercise VII.5 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 429.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

attribute [local instance] fixedAction

section Pairs

variable {G : Type} [Group G] (hG : Nat.card G = 2)
  {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] {A : Set X}
  [ContinuousConstSMul G X] [ParacompactSpace X] (hX : Finitistic X) (hA : IsClosed A)
  (hA' : ∀ g : G, g • A ⊆ A) {n m N q : ℕ}
  (hN : ∀ i > N, Subsingleton (PairGroup (ZMod 2) X A i))
  (hT : TotallyNonhomologous (G := G) 2 A)
  (hr : Module.rank (ZMod 2) (PairGroup (ZMod 2) X A n) = 1)
  (hlow : ∀ i < m, i ≠ n → Subsingleton (PairGroup (ZMod 2) X A i))
  (hF : Module.rank (ZMod 2)
    (PairGroup (ZMod 2) (MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) q) = 1)
  (hF' : ∀ l < 2 * q, l ≠ q → Subsingleton
    (PairGroup (ZMod 2) (MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) l))
  (hSq : Cech.sq (Subtype.val ⁻¹' A : Set (MulAction.fixedPoints G X)) q q (q + q)
    (Nat.add_comm q q) ≠ 0) (hn : n < 2 * q)

include hG hX hA hA' hN hT hr hlow hF hF' hSq hn

/-- The comparison of the degrees for pairs: `q ≤ n`, `m ≤ n + q`, and `Sqⁿ ≠ 0` on `Ȟⁿ(X, A; ℤ₂)`
if `q = n` and `2n ≤ m`. -/
theorem degrees_of_sq_fixed_ne_zero : q ≤ n ∧ m ≤ n + q ∧
    (q = n → 2 * n ≤ m → Cech.sq A n n (n + n) rfl ≠ 0) := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} 2 hG
  have hq0 : 0 < q := by omega
  obtain ⟨a, ha⟩ : ∃ a : PairGroup (ZMod 2) X A n, a ≠ 0 := by
    have : Nontrivial (PairGroup (ZMod 2) X A n) :=
      rank_pos_iff_nontrivial.1 (hr ▸ zero_lt_one)
    exact exists_ne 0
  obtain ⟨α, rfl⟩ := hT n a
  have h0 : ∀ l, l ≠ q → fixedCoord W hG l n α = 0 := fun l hl => by
    by_cases hl' : l < 2 * q
    · have := hF' l hl' hl
      exact Subsingleton.elim _ _
    · exact fixedCoord_of_lt W hG (by omega) α
  have hq : fixedCoord W hG q n α ≠ 0 := fun hq => ha (by
    rw [ext_fixedCoord W hG hX hA hA' hN hT (z := α) (z' := 0) fun l => by
      rw [map_zero]
      by_cases hl : l = q
      · rw [hl, hq]
      · exact h0 l hl, map_zero])
  have hqn : q ≤ n := by
    by_contra h
    exact hq (fixedCoord_of_lt W hG (not_le.1 h) α)
  have hx : (Cech.sq (Subtype.val ⁻¹' A : Set (MulAction.fixedPoints G X)) q q (q + q)
      (Nat.add_comm q q)).hom (fixedCoord W hG q n α) ≠ 0 := fun h => hSq (by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨d, rfl⟩ := exists_smul_of_rank_one hF hq x
    exact (map_smul _ _ _).trans ((congrArg (d • ·) h).trans (smul_zero d)))
  have hco := (fixedCoord_sq_of_two W hG hq0 (α := α) (fun l hl _ => h0 l hl) q).2
  rw [h0 (q + q) (by omega), smul_zero, zero_add, ite_eq_left le_rfl, Nat.sub_self,
    Nat.choose_zero_right, Nat.cast_one, one_smul] at hco
  have hsp := exists_smul_of_rank_one hr ha
  -- the coefficient of degree `2q` is zero below the degree `m`
  have key : ∀ {i : ℕ}, i < m → ∀ z : HG 2 G A i, fixedCoord W hG (q + q) i z = 0 := by
    intro i hi z
    obtain ⟨c, rfl⟩ := exists_eq_smul_wAct hG W hA' hT hsp hlow hi z
    rcases le_or_gt n i with h | h
    · rw [map_smul, fixedCoord_wAct W hG h, h0 _ (by omega), smul_zero]
    · exact fixedCoord_of_lt W hG (by omega) _
  refine ⟨hqn, not_lt.1 fun h => hx (hco.symm.trans (key h _)), ?_⟩
  rintro rfl hm h
  have h4 := toCech_sq_apply (A := A) q q (q + q) rfl α
  rw [h] at h4
  obtain ⟨j, hj⟩ : ∃ j, q + q = j + 1 := ⟨q + q - 1, by omega⟩
  have key' : ∀ {i : ℕ} (hi : i = j + 1) (z : HG 2 G A i),
      (toCech (G := G) A (Fp.{u} 2) i).hom z = 0 → fixedCoord W hG (q + q) i z = 0 := by
    rintro i rfl z hz
    obtain ⟨y, rfl⟩ := exists_eq_wAct_of_toCech_eq_zero hG hA' W hz
    rw [fixedCoord_wAct W hG (Nat.le_succ j), key (by omega)]
  exact hx (hco.symm.trans (key' hj _ h4))

end Pairs

section Absolute

/-- `Sq^q` is nonzero on `Ȟ^q(Y; ℤ₂)` for `Y ∼₂ Pʰ(q)`, `h ≥ 2`, `q ≥ 1`. -/
theorem sq_projective_ne_zero {Y : Type u} [TopologicalSpace Y] {h q m : ℕ}
    (hP : IsCohomologyProjectiveSpace (ZMod 2) Y h q) (hh : 2 ≤ h) (hq : 1 ≤ q) (hm : q + q = m) :
    Cech.sq (∅ : Set Y) q q m hm ≠ 0 := by
  subst hm
  intro h0
  have h1 := (hP.low_degrees hh hq hq le_rfl).2
  have : Subsingleton (Cech.CohomologyGroup (ZMod 2) Y q) := by
    refine subsingleton_of_forall_eq 0 fun u => h1 u ?_
    rw [of_mul_of_eq rfl u u, show ringCup rfl u u = 0 from
      ((Cech.sq_self rfl u).symm.trans (by rw [h0]; rfl)), map_zero]
  have h2 := (hP.hasDegrees hq q).2
  rw [finrank_zero_of_subsingleton, eq_comm, Multiset.count_eq_zero] at h2
  exact h2 (Multiset.mem_map.2 ⟨1, Multiset.mem_range.2 (by omega), one_mul q⟩)

/-- `Sqⁿ` is zero on `Ȟⁿ(X; ℤ₂)` for `X ∼₂ Sⁿ × Sᵐ`, `1 ≤ n < m`. -/
theorem sq_sphereProduct_eq_zero {X : Type u} [TopologicalSpace X] {n m : ℕ}
    (h : IsCohomologySphereProduct (ZMod 2) X n m) (hn : 1 ≤ n) (hnm : n < m) :
    Cech.sq (∅ : Set X) n n (n + n) rfl = 0 := by
  have hr := (h.finrank_eq n).2
  rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
    at hr
  have h2 := h.finrank_eq (n + n)
  obtain ⟨a, b, hb, ha2, -⟩ := h
  rw [ite_eq_right (by omega), of_mul_of_eq rfl a a] at ha2
  have ha2 : ringCup rfl a a = 0 := DirectSum.of_injective _ (ha2.trans (map_zero _).symm)
  have ha0 : a ≠ 0 := by
    rintro rfl
    have e := congrFun (hb.1 (a₁ := Pi.single 1 1) (a₂ := 0) (by
      simp)) 1
    simp at e
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' a ha0).1 hr x
  exact (map_smul _ _ _).trans ((congrArg (c • ·) ((Cech.sq_self rfl a).trans ha2)).trans
    (smul_zero c))

variable {G : Type} [Group G] (hG : Nat.card G = 2) {X : Type u} [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X] [ParacompactSpace X] (hX : Finitistic X) {n m q : ℕ}

include hG hX in
/-- **Involutions on `X ∼₂ Sⁿ × Sᵐ` with `F ∼₂ P³(q)`** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise VII.5, p. 429): let `q ≥ 1`. Then `q < n`, and if
`n < 2q`, then `2q ≤ m < 3q`. -/
theorem degrees_of_fixedPoints_projective_three (hq : 1 ≤ q)
    (h : IsCohomologySphereProduct (ZMod 2) X n m)
    (hF : IsCohomologyProjectiveSpace (ZMod 2) (MulAction.fixedPoints G X) 3 q) :
    q < n ∧ (n < 2 * q → 2 * q ≤ m ∧ m < 3 * q) := by
  suffices key : n < 2 * q → q < n ∧ 2 * q ≤ m ∧ m < 3 * q by
    rcases lt_or_ge n (2 * q) with hn | hn
    · exact ⟨(key hn).1, fun _ => (key hn).2⟩
    · exact ⟨by omega, fun h => absurd h (not_lt.2 hn)⟩
  intro hn
  have hN := fun i (hi : i > n + m) => h.subsingleton hi
  have := fun i => (h.finrank_eq i).1
  obtain ⟨hf, hle⟩ := finiteDimensional_and_sum_finrank_fixedPoints_le hG hX hN
  have hV := fun i (hi : n + m < i) => subsingleton_fixedPoints hG hX hN hi
  -- the ranks
  have eF : ∀ i, finrank (ZMod 2) (Cech.CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X) i) =
      (if i = 0 then 1 else 0) + (((if i = q then 1 else 0) + if i = 2 * q then 1 else 0) +
        if i = 3 * q then 1 else 0) := fun i => by
    rw [(hF.hasDegrees hq i).2]
    simp only [Multiset.range_succ, Multiset.map_cons, Multiset.range_zero, Multiset.map_zero,
      Multiset.count_cons, Multiset.count_zero, zero_mul, one_mul]
    ring
  have h3 : 3 * q ≤ n + m := by
    by_contra hlt
    have := hV (3 * q) (by omega)
    have e := eF (3 * q)
    rw [finrank_zero_of_subsingleton, ite_eq_left (rfl : 3 * q = 3 * q)] at e
    omega
  have hm : 2 * q ≤ m := by
    by_contra hlt
    have h₁ := hle (2 * q)
    rw [h.sum_Ico, Finset.sum_congr rfl fun i _ => eF i, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, sum_Ico_ite, sum_Ico_ite, sum_Ico_ite,
      sum_Ico_ite] at h₁
    split_ifs at h₁ <;> omega
  -- the pair of `X` and a fixed point
  obtain ⟨x⟩ : Nonempty (MulAction.fixedPoints G X) := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 := (rankENat_eq_finrank (k := ZMod 2)).symm.trans
      (rankENat_cohomology_of_isEmpty 2 (X := MulAction.fixedPoints G X) ∅ 0)
    have h2 := Nat.cast_injective (R := ℕ∞) (h1.trans Nat.cast_zero.symm)
    have h3 := eF 0
    rw [ite_eq_left rfl] at h3
    exact absurd (h2.symm.trans h3) (by omega)
  have hx : ∀ g : G, g • ({x.1} : Set X) ⊆ {x.1} := fun g => by
    rw [Set.smul_set_singleton, x.2 g]
  have hx' : (Subtype.val ⁻¹' {x.1} : Set (MulAction.fixedPoints G X)) = {x} :=
    Set.ext fun y => Subtype.ext_iff.symm
  have r₁ : ∀ i, Module.rank (ZMod 2) (PairGroup (ZMod 2) X {x.1} i) =
      (((if i = n then 1 else 0) + if i = m then 1 else 0) + if i = n + m then 1 else 0 : ℕ) :=
    rank_pair_singleton x.1 fun i => by
      rw [rankENat_eq_finrank, (h.finrank_eq i).2, add_assoc, add_assoc, add_assoc]
  have r₂ : ∀ i, Module.rank (ZMod 2) (PairGroup (ZMod 2) (MulAction.fixedPoints G X)
      (Subtype.val ⁻¹' {x.1}) i) =
      (((if i = q then 1 else 0) + if i = 2 * q then 1 else 0) + if i = 3 * q then 1 else 0 :
        ℕ) := by
    rw [hx']
    exact rank_pair_singleton x fun i => by rw [rankENat_eq_finrank, eF i]
  have : ∀ i, FiniteDimensional (ZMod 2) (PairGroup (ZMod 2) X {x.1} i) := fun i =>
    Module.rank_lt_aleph0_iff.1 ((r₁ i).trans_lt (Cardinal.natCast_lt_aleph0))
  have hN' : ∀ i > n + m, Subsingleton (PairGroup (ZMod 2) X {x.1} i) := fun i hi =>
    rank_zero_iff.1 ((r₁ i).trans (by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact Nat.cast_zero))
  have hT : TotallyNonhomologous (G := G) 2 ({x.1} : Set X) := by
    refine (sum_finrank_fixed_eq_iff 2 hG _ isClosed_singleton hx hX (n + m) hN').1 ?_
    rw [Finset.sum_congr rfl fun i _ => finrank_eq_of_rank_eq (r₁ i),
      Finset.sum_congr rfl fun i _ => finrank_eq_of_rank_eq (r₂ i), Finset.range_eq_Ico,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, sum_Ico_ite, sum_Ico_ite, sum_Ico_ite, sum_Ico_ite, sum_Ico_ite,
      sum_Ico_ite]
    split_ifs <;> omega
  have hsq := sq_projective_ne_zero hF (by omega) hq rfl
  rw [Ne, ← sq_singleton_eq_zero_iff x hq, ← hx'] at hsq
  obtain ⟨h4, h5, h6⟩ := degrees_of_sq_fixed_ne_zero (m := m) hG hX isClosed_singleton hx hN' hT
    ((r₁ n).trans (by
      rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; exact Nat.cast_one))
    (fun i hi hin => rank_zero_iff.1 ((r₁ i).trans (by
      rw [ite_eq_right hin, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact Nat.cast_zero)))
    ((r₂ q).trans (by
      rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; exact Nat.cast_one))
    (fun i hi hin => rank_zero_iff.1 ((r₂ i).trans (by
      rw [ite_eq_right hin, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact Nat.cast_zero))) hsq hn
  refine ⟨lt_of_le_of_ne h4 fun hqn => h6 hqn (by omega) ?_, hm, by omega⟩
  exact (sq_singleton_eq_zero_iff x.1 (by omega) _).2 (sq_sphereProduct_eq_zero h (by omega)
    (by omega))

end Absolute

end TopComb.CechBorel
