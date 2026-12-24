module

public import TopComb.CechBorel.OddPrimeClasses
public import TopComb.CechBorel.OddPrimeNonhomologous

/-!
# Products of classes that vanish at fixed points

Let a group `G` of odd prime order `p` act on `X` with fixed point set `F`. Suppose that for all
`x, y ∈ F` there are classes `α ∈ Ȟ_Gⁿ(X; ℤ_p)` and `γ ∈ Ȟ_Gᵏ(X; ℤ_p)` that vanish at `x` and `y`,
respectively, such that `α γ` does not vanish on `F` (`CechBorel.HasNonzeroProducts`). This
restricts the cohomology of `F`:

* `CechBorel.HasNonzeroProducts.false_of_sphere`: `F` is not acyclic for even `n`, and it is not a
  mod `p` cohomology sphere of odd dimension for odd `n`;
* `CechBorel.HasNonzeroProducts.cases_of_even`: if `n` is odd, `k` is even, the cohomology of `F` is
  concentrated in even degrees and its total rank is three, then `F` is a cohomology projective
  plane `P²(q)`, or the disjoint union of an acyclic space and a cohomology sphere of dimension `q`,
  with `q` even and `q < n`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith Module
open scoped Pointwise

universe u

namespace TopComb

namespace CechBorel

open TopComb.Cech OddPrime

attribute [local instance] fixedAction

section Points

variable {k : Type} [Field k] {Y : Type u} [TopologicalSpace Y]

/-- If the classes of degree zero are the constants, then the component of degree zero of a class
that vanishes at a point is zero. -/
theorem apply_zero_eq_zero (h0 : ∀ v : CohomologyGroup k Y 0, ∃ c : k, c • one PUnit.{1} Y k = v)
    (y : Y) {Z : CohomologyRing k Y}
    (hZ : cohomologyRingMap (R := k) (X := PUnit.{u + 1}) (continuous_const (y := y)) Z = 0) :
    Z 0 = 0 := by
  obtain ⟨c, hc⟩ := h0 (Z 0)
  have e := (cohomologyRingMap_apply (R := k) (X := PUnit.{u + 1}) (continuous_const (y := y))
    Z 0).symm.trans (congrArg (fun z : CohomologyRing k PUnit.{u + 1} => z 0) hZ)
  rw [← hc, map_smul, groupMap_one] at e
  rw [← hc, (smul_eq_zero.1 e).resolve_right one_ne_zero_of_nonempty, zero_smul]

end Points

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

section Products

variable (X : Type u) [TopologicalSpace X] [MulAction G X]

variable (p G) in
/-- **Nonzero products on the fixed point set**: for all fixed points `x`, `y` there are classes
`α ∈ Ȟ_Gⁿ(X; ℤ_p)` and `γ ∈ Ȟ_Gᵏ(X; ℤ_p)` that vanish at `x` and at `y`, respectively, such that
`α γ` does not vanish on the fixed point set. -/
def HasNonzeroProducts (n k : ℕ) : Prop :=
  ∀ x y : MulAction.fixedPoints G X, ∃ (α : BorelGroup p G X n) (γ : BorelGroup p G X k),
    atPoint x n α = 0 ∧ atPoint y k γ = 0 ∧
      pairPull (p := p) (G := G) (Y := MulAction.fixedPoints G X) continuous_subtype_val
        val_smul_fixed (Set.empty_subset _) (n + k) (borelCup rfl α γ) ≠ 0

end Products

variable (W : ClassifyingGenerators.{u} p G) (hG : Nat.card G = p) {X : Type u}
  [TopologicalSpace X] [MulAction G X] [T2Space X]

/-- The value of a product with a second factor whose components have the parity of the degree. -/
theorem fixedDehomogenize_mul_ne_zero {n k : ℕ} {α : BorelGroup p G X n} {γ : BorelGroup p G X k}
    (h : pairPull (p := p) (G := G) (Y := MulAction.fixedPoints G X) continuous_subtype_val
      val_smul_fixed (Set.empty_subset _) (n + k) (borelCup rfl α γ) ≠ 0)
    (hγ : ∀ i, fixedDehomogenize W hG X (DirectSum.of (BorelGroup p G X) k γ) i ≠ 0 →
      (Even i ↔ Even k)) :
    fixedDehomogenize W hG X (DirectSum.of (BorelGroup p G X) n α) *
      fixedDehomogenize W hG X (DirectSum.of (BorelGroup p G X) k γ) ≠ 0 := fun h0 => by
  refine h (pairPull_eq_zero_of_fixedDehomogenize W hG ?_)
  rw [← borelOf_mul_of_eq rfl, ← h0]
  refine (congrArg (dehomogenize W hG fixedAction_smul) (map_mul (borelRingMap (p := p) (G := G)
    (X := MulAction.fixedPoints G X) continuous_subtype_val val_smul_fixed)
      (DirectSum.of (BorelGroup p G X) n α) (DirectSum.of (BorelGroup p G X) k γ))).trans ?_
  refine dehomogenize_mul_right W hG fixedAction_smul _ ?_
  rw [borelRingMap_of]
  refine mem_evenPart_of_parity W hG fixedAction_smul _ fun i hi => hγ i fun h' => hi ?_
  rw [← h']
  exact congrArg (fun z => dehomogenize W hG fixedAction_smul z i)
    (borelRingMap_of continuous_subtype_val val_smul_fixed k γ).symm

/-- The value of a product with a first factor whose components have the parity of the degree. -/
theorem fixedDehomogenize_mul_ne_zero' {n k : ℕ} {α : BorelGroup p G X n} {γ : BorelGroup p G X k}
    (h : pairPull (p := p) (G := G) (Y := MulAction.fixedPoints G X) continuous_subtype_val
      val_smul_fixed (Set.empty_subset _) (n + k) (borelCup rfl α γ) ≠ 0)
    (hα : ∀ i, fixedDehomogenize W hG X (DirectSum.of (BorelGroup p G X) n α) i ≠ 0 →
      (Even i ↔ Even n)) :
    fixedDehomogenize W hG X (DirectSum.of (BorelGroup p G X) k γ) *
      fixedDehomogenize W hG X (DirectSum.of (BorelGroup p G X) n α) ≠ 0 := by
  refine fixedDehomogenize_mul_ne_zero W hG (fun h0 => h ?_) hα
  refine pairPull_eq_zero_of_fixedDehomogenize W hG ?_
  rw [← borelOf_mul_of_eq rfl, borelOf_mul_comm_sign, map_smul, borelOf_mul_of_eq rfl]
  refine (congrArg _ ?_).trans (smul_zero _)
  refine (congrArg (dehomogenize W hG fixedAction_smul)
    (borelRingMap_of continuous_subtype_val val_smul_fixed (k + n) _)).trans ?_
  exact (congrArg (fun z => dehomogenize W hG fixedAction_smul (DirectSum.of (BorelGroup p G
    (MulAction.fixedPoints G X)) (k + n) z)) h0).trans (by rw [map_zero, map_zero])

/-- The components of the values at `s = t = 1` have degree at most `n`. -/
theorem le_of_fixedDehomogenize_apply_ne_zero {n i : ℕ} {α : BorelGroup p G X n}
    (h : fixedDehomogenize W hG X (DirectSum.of (BorelGroup p G X) n α) i ≠ 0) : i ≤ n := by
  by_contra hi
  refine h ((congrArg (fun z => dehomogenize W hG fixedAction_smul z i)
    (borelRingMap_of continuous_subtype_val val_smul_fixed n α)).trans ?_)
  exact dehomogenize_apply_of_lt_prime W hG fixedAction_smul (by omega) _

namespace HasNonzeroProducts

variable {n k : ℕ} (h : HasNonzeroProducts p G X n k)

include hG h in
/-- **Spheres of odd dimension are excluded**: if `F` is not empty, the classes of degree zero are
constant and `Ȟⁱ(F; ℤ_p) = 0` for `i ≠ 0, q`, `q` odd, then `n` is even and
`Ȟ^q(F; ℤ_p) ≠ 0`. -/
theorem false_of_sphere [Nonempty (MulAction.fixedPoints G X)]
    (h0 : ∀ v : CohomologyGroup (ZMod p) (MulAction.fixedPoints G X) 0,
      ∃ c : ZMod p, c • one PUnit.{1} _ (ZMod p) = v) {q : ℕ} (hq : Odd q)
    (hF : ∀ i, i ≠ 0 → i ≠ q →
      Subsingleton (CohomologyGroup (ZMod p) (MulAction.fixedPoints G X) i))
    (hn : Odd n ∨ Subsingleton (CohomologyGroup (ZMod p) (MulAction.fixedPoints G X) q)) :
    False := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  obtain ⟨x⟩ := ‹Nonempty (MulAction.fixedPoints G X)›
  obtain ⟨α, γ, hα, hγ, hne⟩ := h x x
  have key : ∀ {j : ℕ} {β : BorelGroup p G X j}, atPoint x j β = 0 → ∀ i,
      fixedDehomogenize W hG X (DirectSum.of (BorelGroup p G X) j β) i ≠ 0 → i = q :=
    fun {j β} hβ i hi => by
      by_contra hiq
      by_cases hi0 : i = 0
      · subst hi0
        exact hi (apply_zero_eq_zero h0 x (restrict_fixedDehomogenize_eq_zero W hG x hβ))
      · have := hF i hi0 hiq
        exact hi (Subsingleton.elim _ _)
  obtain ⟨i, j, hij⟩ := exists_mul_ne_zero (fixedDehomogenize_mul_ne_zero' W hG hne fun i hi => by
    obtain rfl := key hα i hi
    rcases hn with hn | hn
    · exact iff_of_false (Nat.not_even_iff_odd.2 hq) (Nat.not_even_iff_odd.2 hn)
    · exact absurd (Subsingleton.elim _ _) hi)
  obtain ⟨h₁, h₂, -, v, hv, -⟩ := ne_zero_of_mul_ne_zero hij
  obtain rfl := key hγ i h₁
  obtain rfl := key hα j h₂
  have := hF (j + j) (by have := hq.pos; omega) (by have := hq.pos; omega)
  exact hv (Subsingleton.elim _ _)

variable [ContinuousConstSMul G X] [ParacompactSpace X] {N : ℕ}
  (hN : ∀ i > N, Subsingleton (CohomologyGroup (ZMod p) (MulAction.fixedPoints G X) i))
  [hf : ∀ i, FiniteDimensional (ZMod p) (CohomologyGroup (ZMod p) (MulAction.fixedPoints G X) i)]

include hG h hN hf in
/-- **Total rank three in even degrees.** Let `n` be odd and `k` even, let `Ȟⁱ(F; ℤ_p) = 0` for odd
`i` and let the total rank of `Ȟ^*(F; ℤ_p)` be three. Then `F` has the cohomology ring of a
projective plane `P²(q)`, or it is the disjoint union of a mod `p` cohomology sphere of dimension
`q` and an acyclic space, with `q` even and `q < n`. -/
theorem cases_of_even (hn : Odd n) (hk : Even k)
    (hodd : ∀ i, Odd i → Subsingleton (CohomologyGroup (ZMod p) (MulAction.fixedPoints G X) i))
    (hr : totalRank (ZMod p) (MulAction.fixedPoints G X) N = 3) :
    (∃ q, 1 ≤ q ∧ q < n ∧ Even q ∧
      IsCohomologyProjectiveSpace (ZMod p) (MulAction.fixedPoints G X) 2 q) ∨
    ∃ q < n, Even q ∧ ∃ D : Set (MulAction.fixedPoints G X), IsClopen D ∧
      IsModCohomologyDisk p ↥Dᶜ ∅ 0 ∧ IsModCohomologySphere p D q := by
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  have heven : ∀ {i : ℕ} {v : CohomologyGroup (ZMod p) (MulAction.fixedPoints G X) i}, v ≠ 0 →
      Even i := fun {i v} hv => by
    by_contra hi
    have := hodd i (Nat.not_even_iff_odd.1 hi)
    exact hv (Subsingleton.elim _ _)
  have hmul : ∀ x y : MulAction.fixedPoints G X, ∃ (α : BorelGroup p G X n)
      (γ : BorelGroup p G X k), atPoint x n α = 0 ∧ atPoint y k γ = 0 ∧
        fixedDehomogenize W hG X (DirectSum.of (BorelGroup p G X) n α) *
          fixedDehomogenize W hG X (DirectSum.of (BorelGroup p G X) k γ) ≠ 0 := fun x y => by
    obtain ⟨α, γ, hα, hγ, hne⟩ := h x y
    exact ⟨α, γ, hα, hγ, fixedDehomogenize_mul_ne_zero W hG hne fun i hi =>
      iff_of_true (heven hi) hk⟩
  have hne : Nonempty (MulAction.fixedPoints G X) := by
    by_contra hne
    have := not_nonempty_iff.1 hne
    rw [totalRank_of_isEmpty] at hr
    omega
  by_cases hc : ConnectedSpace (MulAction.fixedPoints G X)
  · obtain ⟨x⟩ := hne
    obtain ⟨α, γ, hα, hγ, hne⟩ := hmul x x
    have key : ∀ {j : ℕ} {β : BorelGroup p G X j}, atPoint x j β = 0 →
        fixedDehomogenize W hG X (DirectSum.of (BorelGroup p G X) j β) 0 = 0 := fun hβ =>
      apply_zero_eq_zero exists_smul_one_eq_of_connectedSpace x
        (restrict_fixedDehomogenize_eq_zero W hG x hβ)
    obtain ⟨i, j, hij⟩ := exists_mul_ne_zero hne
    obtain ⟨h₁, h₂, -⟩ := ne_zero_of_mul_ne_zero hij
    have hi : 1 ≤ i := Nat.one_le_iff_ne_zero.2 fun h0 => h₁ (by subst h0; exact key hα)
    have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.2 fun h0 => h₂ (by subst h0; exact key hγ)
    have hP := (isTruncatedPolynomial_two_of_mul_ne_zero hN hr hi hj hij).2.2.1
    refine Or.inl ⟨i, hi, lt_of_le_of_ne (le_of_fixedDehomogenize_apply_ne_zero W hG h₁) ?_,
      heven h₁, hP⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hn) (heven h₁)
  · -- a decomposition into parts of total rank two and one
    obtain ⟨D, hD, hD₁, hD₂⟩ : ∃ D : Set (MulAction.fixedPoints G X), IsClopen D ∧
        totalRank (ZMod p) D N = 2 ∧ totalRank (ZMod p) ↥Dᶜ N = 1 := by
      obtain ⟨y⟩ := hne
      have hC := isClopen_connectedComponent_of_finite (k := ZMod p) y
      have hadd := (totalRank_eq_add_compl (k := ZMod p) hC N).symm.trans hr
      have h₁ : 0 < totalRank (ZMod p) (connectedComponent y) N := by
        have : Nonempty (connectedComponent y) := ⟨⟨y, mem_connectedComponent⟩⟩
        have := finiteDimensional_of_isClopen (k := ZMod p) hC
        have := hC.isClosed.isClosedEmbedding_subtypeVal.paracompactSpace
        exact totalRank_pos N
      have h₂ : 0 < totalRank (ZMod p) ↥(connectedComponent y)ᶜ N := by
        have : Nonempty ↥(connectedComponent y)ᶜ := by
          by_contra hne
          have hu : connectedComponent y = Set.univ :=
            Set.compl_empty_iff.1 (Set.not_nonempty_iff_eq_empty.1 fun h =>
              hne (Set.nonempty_coe_sort.2 h))
          exact hc (connectedSpace_iff_univ.2 (hu ▸ isConnected_connectedComponent))
        have := finiteDimensional_of_isClopen (k := ZMod p) hC.compl
        have := hC.compl.isClosed.isClosedEmbedding_subtypeVal.paracompactSpace
        exact totalRank_pos N
      by_cases h3 : totalRank (ZMod p) (connectedComponent y) N = 2
      · exact ⟨_, hC, h3, by omega⟩
      · refine ⟨_, hC.compl, by omega, ?_⟩
        rw [compl_compl]
        omega
    have hpos : ∀ E : Set (MulAction.fixedPoints G X), totalRank (ZMod p) E N ≠ 0 →
        Nonempty E := fun E hE => by
      by_contra hne
      have := not_nonempty_iff.1 hne
      exact hE (totalRank_of_isEmpty N)
    have hD₁' := hpos D (by omega)
    have hD₂' := hpos Dᶜ (by omega)
    obtain ⟨q, -, hq⟩ := exists_isModCohomologySphere p (Y := D) (N := N)
      (finiteDimensional_of_isClopen hD) (fun i hi => subsingleton_of_isClopen hD (hN i hi)) hD₁
    have e := finrank_of_totalRank_one (finiteDimensional_of_isClopen (k := ZMod p) hD.compl)
      (fun i hi => subsingleton_of_isClopen hD.compl (hN i hi)) hD₂
    have hqD : ∀ i, finrank (ZMod p) (CohomologyGroup (ZMod p) D i) =
        (if i = 0 then 1 else 0) + if i = q then 1 else 0 := fun i => by
      have := finiteDimensional_of_isClopen (k := ZMod p) hD i
      have e := (rankENat_eq_finrank (M := PairGroup (ZMod p) D ∅ i)).symm.trans (hq i)
      exact_mod_cast e
    have hqe : Even q := by
      by_contra hqo
      have := subsingleton_of_isClopen (k := ZMod p) hD (hodd q (Nat.not_even_iff_odd.1 hqo))
      have := (hqD q).symm.trans (finrank_zero_of_subsingleton (R := ZMod p)
        (M := CohomologyGroup (ZMod p) D q))
      rw [ite_eq_left (rfl : q = q)] at this
      omega
    refine Or.inr ⟨q, ?_, hqe, D, hD, fun i => ?_, hq⟩
    · by_contra hqn
      obtain ⟨x⟩ := id hD₁'
      obtain ⟨y⟩ := id hD₂'
      obtain ⟨α, γ, hα, hγ, hne⟩ := hmul x y
      have hres : ∀ {E : Set (MulAction.fixedPoints G X)} (z : E) {j : ℕ}
          {β : BorelGroup p G X j}, atPoint (z : MulAction.fixedPoints G X) j β = 0 →
          cohomologyRingMap (R := ZMod p) (X := PUnit.{u + 1}) (continuous_const (y := z))
            (cohomologyRingMap (R := ZMod p) (continuous_subtype_val :
              Continuous (Subtype.val : E → MulAction.fixedPoints G X))
                (fixedDehomogenize W hG X (DirectSum.of (BorelGroup p G X) j β))) = 0 :=
        fun {E} z {j β} hβ => (cohomologyRingMap_comp continuous_const continuous_subtype_val
          (continuous_const (y := (z : MulAction.fixedPoints G X))) _).symm.trans
            (restrict_fixedDehomogenize_eq_zero W hG _ hβ)
      refine hne (ext_cohomologyRingMap_of_isClopen hD ?_ ?_)
      · rw [map_mul, map_zero]
        refine (congrArg (· * _) ?_).trans (zero_mul _)
        refine DFinsupp.ext fun i => ?_
        by_cases hi : i = 0
        · subst hi
          refine apply_zero_eq_zero (fun v => ?_) x (hres x hα)
          obtain ⟨c, hc⟩ := exists_smul_one_eq_of_finrank_eq_one ((hqD 0).trans (by
            rw [ite_eq_left (rfl : 0 = 0), ite_eq_right (by have := hn.pos; omega)])) v
          exact ⟨c, hc.symm⟩
        · refine (cohomologyRingMap_apply _ _ i).trans ?_
          by_cases h0 : fixedDehomogenize W hG X (DirectSum.of (BorelGroup p G X) n α) i = 0
          · rw [h0, map_zero]
            rfl
          · have hin := le_of_fixedDehomogenize_apply_ne_zero W hG h0
            have hiq : i ≠ q := fun h' => (Nat.not_even_iff_odd.2 hn)
              ((by omega : i = n) ▸ heven h0)
            have := finiteDimensional_of_isClopen (k := ZMod p) hD i
            have := (finrank_zero_iff (R := ZMod p)).1 ((hqD i).trans (by
              rw [ite_eq_right hi, ite_eq_right hiq]))
            exact Subsingleton.elim _ _
      · rw [map_mul, map_zero]
        refine (congrArg (_ * ·) ?_).trans (mul_zero _)
        refine DFinsupp.ext fun i => ?_
        by_cases hi : i = 0
        · subst hi
          refine apply_zero_eq_zero (fun v => ?_) y (hres y hγ)
          obtain ⟨c, hc⟩ := exists_smul_one_eq_of_finrank_eq_one
            ((e 0).trans (ite_eq_left rfl)) v
          exact ⟨c, hc.symm⟩
        · have := finiteDimensional_of_isClopen (k := ZMod p) hD.compl i
          have := (finrank_zero_iff (R := ZMod p)).1 ((e i).trans (ite_eq_right hi))
          exact Subsingleton.elim (α := CohomologyGroup (ZMod p) ↥Dᶜ i) _ _
    · have := finiteDimensional_of_isClopen (k := ZMod p) hD.compl i
      exact (rankENat_eq_finrank (M := PairGroup (ZMod p) ↥Dᶜ ∅ i)).trans (congrArg _ (e i))

end HasNonzeroProducts

end CechBorel

end TopComb
