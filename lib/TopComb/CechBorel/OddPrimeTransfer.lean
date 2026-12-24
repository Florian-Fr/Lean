module

public import TopComb.CechBorel.OddPrimeClasses
public import TopComb.CechBorel.OddPrimeDifference
public import TopComb.CechBorel.OddPrimeExceptional
public import TopComb.CechBorel.OddPrimeRanks

/-!
# Nonzero products for actions on cohomology products of two spheres

Let a group `G` of odd prime order `p` with generator `g` act on the finitistic space `X` with the
cohomology ring of `Sⁿ × Sᵐ`, `n ≤ m`, `0 < m`, coefficients in `ℤ_p`. Let `F` be the fixed point
set.

* `CechBorel.totallyNonhomologous_of_eq`: if `g^* = 1` and `n = m`, `F ≠ ∅`, then `X` is totally
  nonhomologous to zero;
* `CechBorel.hasNonzeroProducts_of_even`: if `g^* = 1`, `n < m` and `m − n` is even, then there are
  classes of degrees `n` and `m + 1` that vanish at given fixed points and whose product does not
  vanish on `F`;
* `CechBorel.hasNonzeroProducts_of_translationDiff`: if `g^* ≠ 1`, then `n = m` is odd, and there
  are such classes of degrees `n` and `n + 1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith Module
open scoped Pointwise

universe u

namespace TopComb.CechBorel

open TopComb.Cech OddPrime

attribute [local instance] fixedAction

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] (hG : Nat.card G = p) {g : G}
  (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [T2Space X] {n m : ℕ} (hnm : n ≤ m) (hm : 0 < m)
  (h : IsCohomologySphereProduct (ZMod p) X n m)

include hG hnm hm h in
/-- **Lifts of classes of degree `n`** that vanish at a fixed point `x`. -/
theorem exists_lift_of_sphereProduct (W : ClassifyingGenerators.{u} p G)
    (x : MulAction.fixedPoints G X) (a : CohomologyGroup (ZMod p) X n)
    (ha : translationDiff p hg X n a = 0) :
    ∃ (α : BorelGroup p G X n) (c : ZMod p), atPoint x n α = 0 ∧
      (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom α = a - c •
        (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom (wAct W n 0 borelOne) := by
  have hfin := fun i => (h.finrank_eq i).1
  refine exists_lift_atPoint_eq_zero W hG hg x ha (fun hn y => ?_) fun j hj hjn => ?_
  · have : Nonempty X := ⟨x.1⟩
    obtain ⟨c, hc⟩ := exists_smul_one_eq_of_finrank_eq_one (k := ZMod p) (Y := X) (by
      rw [(h.finrank_eq 0).2]
      split_ifs <;> omega) y
    exact ⟨c, hc.symm⟩
  · refine (finrank_zero_iff (R := ZMod p)).1 ((h.finrank_eq j).2.trans ?_)
    split_ifs <;> omega

omit [Finite G] in
include hG in
/-- The restriction of `w_n` to the fibre is zero for `n ≥ 1` and one for `n = 0`. -/
theorem toCech_wAct_one (W : ClassifyingGenerators.{u} p G) {n : ℕ} (hn : 0 < n) :
    (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom (wAct W n 0 borelOne) = 0 :=
  toCech_wAct W hG (smul_empty_subset (G := G)) hn _

variable [ParacompactSpace X] (hX : Finitistic X)

omit [Finite G] [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X] in
/-- If the two generators are restrictions of classes of `Ȟ_G^*(X; ℤ_p)`, then `X` is totally
nonhomologous to zero. -/
theorem totallyNonhomologous_of_lifts {a : CohomologyGroup (ZMod p) X n}
    {b : CohomologyGroup (ZMod p) X m} (hb : Function.Bijective fun c : Fin 4 → ZMod p =>
      ∑ j, c j • (![1, DirectSum.of (CohomologyGroup (ZMod p) X) n a,
        DirectSum.of (CohomologyGroup (ZMod p) X) m b,
        DirectSum.of (CohomologyGroup (ZMod p) X) n a *
          DirectSum.of (CohomologyGroup (ZMod p) X) m b] : Fin 4 → CohomologyRing (ZMod p) X) j)
    {α : BorelGroup p G X n} {β : BorelGroup p G X m}
    (hα : (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom α = a)
    (hβ : (toCech (G := G) (∅ : Set X) (Fp.{u} p) m).hom β = b) :
    TotallyNonhomologous (G := G) p (∅ : Set X) := fun _ y =>
  mem_of_sphereProduct_basis hb
    (fun i => LinearMap.range (toCech (G := G) (∅ : Set X) (Fp.{u} p) i).hom)
    ⟨borelOne, toCech_borelOne⟩ ⟨α, hα⟩ ⟨β, hβ⟩
    ⟨borelCup rfl α β, (toCech_borelCup rfl α β).trans (by rw [hα, hβ])⟩ y

omit [ParacompactSpace X] in
include hG hnm hm h in
/-- **The case `n = m`**: if `g^* = 1`, `n = m` and the fixed point set is not empty, then `X` is
totally nonhomologous to zero. -/
theorem totallyNonhomologous_of_eq [Nonempty (MulAction.fixedPoints G X)] (hmn : n = m)
    (h0 : ∀ i x, translationDiff p hg X i x = 0) : TotallyNonhomologous (G := G) p (∅ : Set X) := by
  subst hmn
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  obtain ⟨x⟩ := ‹Nonempty (MulAction.fixedPoints G X)›
  have hl : ∀ a : CohomologyGroup (ZMod p) X n, a ∈ LinearMap.range
      (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom := fun a => by
    obtain ⟨α, c, -, hα⟩ := exists_lift_of_sphereProduct hG hg hnm hm h W x a (h0 n a)
    rw [toCech_wAct_one hG W hm, smul_zero, sub_zero] at hα
    exact ⟨α, hα⟩
  obtain ⟨a, b, hb, -, -⟩ := h
  obtain ⟨α, hα⟩ := hl a
  obtain ⟨β, hβ⟩ := hl b
  exact totallyNonhomologous_of_lifts hb hα hβ

omit [ParacompactSpace X] in
include hG in
/-- **The images of the generators**: if `g^* = 1` and `n ≤ k`, `m = k + 1`, then there are a class
`α` that vanishes at the fixed point `x` and restricts to `a − c · w_n`, and a multiple of
`w_{k−n} α` whose image in `Ȟ_Gᵐ(X; I)` is `π(b)`. -/
theorem exists_lift_and_connecting (W : ClassifyingGenerators.{u} p G)
    (x : MulAction.fixedPoints G X) {k : ℕ} (hnk : n ≤ k)
    (h : IsCohomologySphereProduct (ZMod p) X n (k + 1)) {a : CohomologyGroup (ZMod p) X n}
    {b : CohomologyGroup (ZMod p) X (k + 1)} (hb : Function.Bijective fun c : Fin 4 → ZMod p =>
      ∑ j, c j • (![1, DirectSum.of (CohomologyGroup (ZMod p) X) n a,
        DirectSum.of (CohomologyGroup (ZMod p) X) (k + 1) b,
        DirectSum.of (CohomologyGroup (ZMod p) X) n a * DirectSum.of (CohomologyGroup (ZMod p) X)
          (k + 1) b] : Fin 4 → CohomologyRing (ZMod p) X) j)
    (h0 : ∀ i x, translationDiff p hg X i x = 0) :
    ∃ (α : BorelGroup p G X n) (c c' : ZMod p), atPoint x n α = 0 ∧
      (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom α = a - c •
        (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom (wAct W n 0 borelOne) ∧
      (diffToKernel (p := p) (G := G) (∅ : Set X) smul_empty_subset hg (k + 1)).hom b =
        (toKernelConnecting p ∅ smul_empty_subset k).hom
          (c' • wAct W k n α : BorelGroup p G X k) := by
  obtain ⟨α, c, hα, hαa⟩ :=
    exists_lift_of_sphereProduct hG hg (by omega) (Nat.succ_pos k) h W x a (h0 n a)
  have hlow : ∀ j ≤ k, ∀ z : CohomologyGroup (ZMod p) X j, ∃ y ∈ liftSpan W α j,
      (toCech (G := G) (∅ : Set X) (Fp.{u} p) j).hom y = z := fun j hj z => by
    let Q : ∀ i, Submodule (ZMod p) (CohomologyGroup (ZMod p) X i) := fun i =>
      if i ≤ k then (liftSpan W α i).map (toCech (G := G) (∅ : Set X) (Fp.{u} p) i).hom else ⊤
    have hQ₁ : ∀ {i}, i ≤ k → Q i = _ := fun hi => ite_eq_left hi
    have hQ₂ : ∀ {i}, ¬i ≤ k → Q i = ⊤ := fun hi => ite_eq_right hi
    have h1 : (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom (wAct W n 0 borelOne) ∈ Q n := by
      rw [hQ₁ (by omega)]
      exact ⟨_, Submodule.subset_span (.inl rfl), rfl⟩
    have hz := mem_of_sphereProduct_basis hb Q (by
        rw [hQ₁ (Nat.zero_le k)]
        exact ⟨wAct W 0 0 borelOne, Submodule.subset_span (.inl rfl), by
          rw [wAct_self]; exact toCech_borelOne⟩)
      (by
        have h2 : (toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom α ∈ Q n := by
          rw [hQ₁ (by omega)]
          exact ⟨wAct W n n α, Submodule.subset_span (.inr rfl), by rw [wAct_self]⟩
        rw [hαa] at h2
        exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ c h1)).1 h2)
      (by rw [hQ₂ (by omega)]; trivial) (by rw [hQ₂ (by omega)]; trivial) z
    rwa [hQ₁ hj] at hz
  obtain ⟨c', hc'⟩ := exists_connecting_eq_smul W hG hg x hα hnk hlow (h0 (k + 1) b)
  exact ⟨α, c, c', hα, hαa, hc'⟩

include hG hnm hm h hX in
/-- **The case of even `m − n`**: if `g^* = 1`, `n < m` and `m − n` is even, then there are nonzero
products of classes that vanish at given fixed points. -/
theorem hasNonzeroProducts_of_even (hp : p ≠ 2) (hlt : n < m) (he : Even (m - n))
    (h0 : ∀ i x, translationDiff p hg X i x = 0) : HasNonzeroProducts p G X n (m + 1) := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  intro x y
  have hN := fun i (hi : i > n + m) => h.subsingleton hi
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h' := h
  obtain ⟨a, b, hb, -, -⟩ := h
  obtain ⟨α, c, c', hα, hαa, hc'⟩ := exists_lift_and_connecting hG hg W x (by omega) h' hb h0
  have htr := finiteTransfer_eq_zero_of_eq W hG hp smul_empty_subset hg
    (Nat.sub_add_cancel (by omega : n ≤ k)) (a := k - n)
    (Nat.not_even_iff_odd.1 fun h' => by
      rw [show k + 1 - n = (k - n) + 1 by omega, Nat.even_add_one] at he
      exact he h') (c' • α) b (by
        rw [hc', wAct_eq W (Nat.sub_add_cancel (by omega : n ≤ k))]
        exact congrArg _ (map_smul _ c' α).symm)
  obtain ⟨γ, hγ, hαγ⟩ := exists_cup_ne_zero W hG hg hX hN (h0 (n + (k + 1))) y α rfl htr
    fun h' => by
      have e : DirectSum.of (CohomologyGroup (ZMod p) X) n a * DirectSum.of _ (k + 1) b -
          c • (DirectSum.of (CohomologyGroup (ZMod p) X) n
            ((toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom (wAct W n 0 borelOne)) *
              DirectSum.of _ (k + 1) b) = 0 := by
        rw [of_mul_of_eq rfl, of_mul_of_eq rfl,
          ← map_zero (DirectSum.of (CohomologyGroup (ZMod p) X) (n + (k + 1))), ← h',
          hαa, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_sub]
        exact congrArg _
          (map_smul (DirectSum.lof (ZMod p) ℕ (CohomologyGroup (ZMod p) X) _) c _).symm
      obtain ⟨c'', hc''⟩ : ∃ c'' : ZMod p, c • (DirectSum.of (CohomologyGroup (ZMod p) X) n
            ((toCech (G := G) (∅ : Set X) (Fp.{u} p) n).hom (wAct W n 0 borelOne)) *
              DirectSum.of _ (k + 1) b) = c'' • DirectSum.of _ (k + 1) b := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · refine ⟨c, ?_⟩
          rw [wAct_self, toCech_borelOne]
          exact congrArg _ (one_mul _)
        · refine ⟨0, ?_⟩
          rw [toCech_wAct_one hG W hn, map_zero, zero_mul, smul_zero, zero_smul]
      rw [hc''] at e
      refine one_ne_zero (congrFun (hb.1 (a₁ := ![0, 0, -c'', 1]) (a₂ := 0) ?_) 3)
      simp only [Fin.sum_univ_four, Matrix.cons_val, Pi.zero_apply, zero_smul, add_zero, zero_add,
        one_smul, neg_smul]
      rw [← e]
      abel
  exact ⟨α, γ, hα, hγ, hαγ⟩

omit [ParacompactSpace X] in
include hG hg in
/-- **The transfer followed by the restriction** is zero on a class `b` with `(g^* − 1)² b = 0`, if
`p` is odd. -/
theorem toCech_finiteTransfer_eq_zero (hp : p ≠ 2) {i : ℕ} (b : CohomologyGroup (ZMod p) X i)
    (hb : translationDiff p hg X i (translationDiff p hg X i b) = 0) :
    (toCech (G := G) (∅ : Set X) (Fp.{u} p) i).hom
      ((finiteTransfer (G := G) p ∅ smul_empty_subset i).hom b) = 0 := by
  let _ := Fintype.ofFinite G
  set a := translationDiff p hg X i b with ha
  let T : G → CohomologyGroup (ZMod p) X i → CohomologyGroup (ZMod p) X i := fun h =>
    (smulCohomologyMap (Fp.{u} p) i (smul_empty_subset (X := X)) h).hom
  have hg' : ∀ x, T g x = x + translationDiff p hg X i x := fun x => by
    rw [translationDiff_apply, add_sub_cancel]
    rfl
  have hmul : ∀ h k x, T (h * k) x = T k (T h x) := fun h k x =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (smulCohomologyMap_mul (M := Fp.{u} p) (n := i) (smul_empty_subset (X := X)) h k)) x
  have hpow : ∀ j : ℕ, T (g ^ j) b = b + j • a := fun j => by
    induction j with
    | zero =>
      rw [pow_zero, zero_smul, add_zero]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (smulCohomologyMap_one (M := Fp.{u} p) (n := i) (smul_empty_subset (X := X)))) b
    | succ j ih =>
      rw [pow_succ, hmul, ih, hg', map_add, map_nsmul, ← ha, hb, smul_zero, add_zero, succ_nsmul,
        add_assoc]
  have hpz : ∀ x : CohomologyGroup (ZMod p) X i, p • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), CharP.cast_eq_zero, zero_smul]
  have hsum := sum_hom_eq_zero (G := G) (fun h => T h b - b) (fun h k => by
      obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hg h)
      obtain ⟨l, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hg k)
      dsimp only
      rw [← pow_add, hpow, hpow, hpow, add_sub_cancel_left, add_sub_cancel_left,
        add_sub_cancel_left, add_smul]) ((Fact.out : p.Prime).odd_of_ne_two hp) fun h => hpz _
  refine (toCech_finiteTransfer smul_empty_subset hg i b).trans ((sub_eq_zero.1
    ((Finset.sum_sub_distrib (fun h => T h b) fun _ => b).symm.trans hsum)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hG]
  exact hpz b

include hG hnm hm h hX in
/-- **The case `g^* ≠ 1`**: then `n = m` is odd, and there are nonzero products of classes that
vanish at given fixed points. -/
theorem hasNonzeroProducts_of_translationDiff (hp : p ≠ 2)
    (hne : ∃ i x, translationDiff p hg X i x ≠ 0) :
    n = m ∧ Odd n ∧ HasNonzeroProducts p G X n (n + 1) := by
  obtain ⟨rfl, ho, b, hb, hab⟩ := exists_translationDiff_ne_zero hg hG hp hnm hm h hne
  refine ⟨rfl, ho, fun x y => ?_⟩
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  have hfin := fun i => (h.finrank_eq i).1
  obtain ⟨α, c, hα, hαa⟩ := exists_lift_of_sphereProduct hG hg hnm hm h W x _ hb
  rw [toCech_wAct_one hG W hm, smul_zero, sub_zero] at hαa
  have hS : (0 : BorelGroup p G X n) ∈ liftSpan W (0 : BorelGroup p G X n) n := zero_mem _
  have : Nonempty X := ⟨x.1⟩
  have hmem := mem_of_lifts_of_lt hG smul_empty_subset _
    (act_mem_liftSpan W hG (0 : BorelGroup p G X n)) (k := n) (fun j hj z => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · obtain ⟨c, rfl⟩ := exists_smul_one_eq_of_finrank_eq_one (k := ZMod p) (Y := X) (by
          rw [(h.finrank_eq 0).2]
          split_ifs <;> omega) z
        refine ⟨c • wAct W 0 0 borelOne,
          Submodule.smul_mem _ c (Submodule.subset_span (.inl rfl)), ?_⟩
        rw [map_smul, wAct_self, toCech_borelOne]
      · have : Subsingleton (CohomologyGroup (ZMod p) X j) :=
          (finrank_zero_iff (R := ZMod p)).1 ((h.finrank_eq j).2.trans (by split_ifs <;> omega))
        exact ⟨0, zero_mem _, Subsingleton.elim _ _⟩)
    ((finiteTransfer (G := G) p ∅ smul_empty_subset n).hom b)
    ⟨0, hS, (map_zero _).trans (toCech_finiteTransfer_eq_zero hG hg hp b hb).symm⟩
  obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.1 hmem
  have hc₁ := eq_zero_of_tTwo_act W hG g hg x (map_zero (atPoint x n)) le_rfl (c := c₁)
    (c' := c₂) (by
    rw [hc, tTwo_act p ∅ smul_empty_subset hG g hg n]
    refine (congrArg _ ((exact_transfer_toKernel p ∅ smul_empty_subset n _).2 ⟨b, rfl⟩)).trans
      (map_zero _))
  rw [hc₁, map_zero, zero_smul, smul_zero, add_zero] at hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨γ, hγ, hαγ⟩ := exists_cup_ne_zero W hG hg hX (d := k + 1 + (k + 1))
    (fun i hi => h.subsingleton hi)
    (eq_zero_of_finrank_le_one (iterate_translationDiff hg hG (k + 1 + (k + 1))) (by
      refine (h.finrank_eq (k + 1 + (k + 1))).2.trans_le ?_
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]))
    y α rfl hc.symm fun h' => hab (by
        rw [of_mul_of_eq rfl, ← hαa, h', map_zero])
  exact ⟨α, γ, hα, hγ, hαγ⟩

end TopComb.CechBorel
