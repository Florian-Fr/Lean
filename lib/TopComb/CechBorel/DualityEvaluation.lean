module

public import TopComb.CechBorel.DualityTheorem

/-!
# Restriction of equivariant classes to the fixed point set, with `t = 1`

For an action of a group `G` of order two on `X` with fixed point set `F` the ring `Ȟ_G^*(F; ℤ₂)` is
`Ȟ^*(F; ℤ₂)[t]`, `deg t = 1`. The restriction to `F` followed by `t ↦ 1` is a homomorphism
`Ȟ_G^*(X; ℤ₂) → Ȟ^*(F; ℤ₂)`, which is not graded:

* `CechBorel.fixedEval`: the homomorphism; it is multiplicative (`CechBorel.fixedEval_mul`) and
  does not change under multiplication with `t` (`CechBorel.fixedEval_act`);
* `CechBorel.fixedEval_apply_of_lt`, `CechBorel.fixedEval_apply_self`: the image of a class `z` of
  degree `k` has only components in degrees `≤ k`; its component in degree `k` is the restriction of
  the class `i^*(z) ∈ Ȟᵏ(X; ℤ₂)`;
* `CechBorel.exists_fixedEval_eq`, `CechBorel.injective_fixedEval`: for a finitistic space with
  cohomology of bounded degree the homomorphism is onto `Ȟ^*(F; ℤ₂)` in large degrees, and it is
  injective in each degree if `X` is totally nonhomologous to zero;
* `CechBorel.mem_of_lifts`: generation of `Ȟ_G^*(X, A; ℤ_p)` over `H^*(BG; ℤ_p)` by lifts.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

section Generation

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (W : ClassifyingGenerators.{u} p G)
  {X : Type u} [TopologicalSpace X] [MulAction G X] {A : Set X} [ContinuousConstSMul G X]
  [T2Space X] (hG : Nat.card G = p) (hA : ∀ g : G, g • A ⊆ A)

include hG hA in
/-- **Generation by lifts**: if the subspaces `Pᵢ ⊆ Ȟⁱ_G(X, A; ℤ_p)` are closed under the products
with the classes `w_a` of `BG` and are mapped onto `Ȟⁱ(X, A; ℤ_p)`, then `Pᵢ = Ȟⁱ_G(X, A; ℤ_p)`. -/
theorem mem_of_lifts (P : ∀ i, Submodule (ZMod p) (HG p G A i))
    (hw : ∀ {m i : ℕ}, i ≤ m → ∀ z ∈ P i, wAct W m i z ∈ P m)
    (hs : ∀ i (x : PairGroup (ZMod p) X A i), ∃ z ∈ P i,
      (toCech (G := G) A (Fp.{u} p) i).hom z = x) {m : ℕ} (z : HG p G A m) : z ∈ P m := by
  have h : ∀ i, ∃ l : PairGroup (ZMod p) X A i →ₗ[ZMod p] P i, ∀ x,
      ((toCech (G := G) A (Fp.{u} p) i).hom ∘ₗ (P i).subtype) (l x) = x := fun i =>
    exists_section fun x => by
      obtain ⟨z, hz, h⟩ := hs i x
      exact ⟨⟨z, hz⟩, h⟩
  choose l hl using h
  rw [← sum_wAct_coord W hG hA (fun i => (P i).subtype ∘ₗ l i) hl m z]
  exact Submodule.sum_mem _ fun i hi =>
    hw (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) _ (l i _).2

end Generation

variable {G : Type} [Group G] (W : ClassifyingGenerators.{u} 2 G) (hG : Nat.card G = 2)

section Trivial

variable {F : Type u} [TopologicalSpace F] [T2Space F] [MulAction G F]
  (hF : ∀ (g : G) (x : F), g • x = x)

omit [T2Space F] in
theorem sum_of_apply {n : ℕ} (y : ∀ i : Fin (n + 1), CohomologyGroup (ZMod 2) F i) (j : ℕ) :
    (∑ i : Fin (n + 1), DirectSum.of (CohomologyGroup (ZMod 2) F) i (y i)) j =
      if h : j < n + 1 then y ⟨j, h⟩ else 0 := by
  rw [DirectSum.sum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j, h⟩ : Fin (n + 1))]
    · exact DirectSum.of_eq_same _ _
    · exact fun i _ hi => DirectSum.of_eq_of_ne _ _ _ fun h => hi (Fin.ext h.symm)
    · exact fun h => absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun i _ => DirectSum.of_eq_of_ne _ _ _ (by omega)

theorem dehomogenize_apply_of_lt {n j : ℕ} (hj : n < j) (z : BorelGroup 2 G F n) :
    dehomogenize W hG hF (DirectSum.of (BorelGroup 2 G F) n z) j = 0 := by
  obtain ⟨x, rfl⟩ := (trivialEquiv W hG hF ∅ n).surjective z
  rw [dehomogenize_of_trivialEquiv, sum_of_apply, dite_eq_right (by omega)]

theorem dehomogenize_apply_self (n : ℕ) (z : BorelGroup 2 G F n) :
    dehomogenize W hG hF (DirectSum.of (BorelGroup 2 G F) n z) n =
      (toCech (G := G) (∅ : Set F) (Fp.{u} 2) n).hom z := by
  have := continuousConstSMul_of_trivial hF
  obtain ⟨x, rfl⟩ := (trivialEquiv W hG hF ∅ n).surjective z
  rw [dehomogenize_of_trivialEquiv, sum_of_apply, dite_eq_left (Nat.lt_succ_self n),
    trivialEquiv_apply, map_sum, Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
  · have key : ∀ {a : ℕ} (h : a + n = n) (z : BorelGroup 2 G F n),
        act Set.univ (∅ : Set F) (trivialCoeff G (Fp.{u} 2)) h (W.w a) z = z := fun {a} h z => by
      obtain rfl : a = 0 := by omega
      rw [W.w_zero, one_act]
    exact (toCech_fromBase hF n _).symm.trans (congrArg _ (key _ _).symm)
  · intro i _
    have hi := i.2
    exact (congrArg _ (wAct_eq W (Nat.sub_add_cancel hi.le) _).symm).trans
      (toCech_wAct W hG (fun g => smul_empty_subset g) hi _)

end Trivial

attribute [local instance] fixedAction

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [T2Space X]

variable (X) in
/-- **The restriction to the fixed point set with `t = 1`**:
`Ȟ_G^*(X; ℤ₂) → Ȟ_G^*(F; ℤ₂) = Ȟ^*(F; ℤ₂)[t] → Ȟ^*(F; ℤ₂)`. -/
def fixedEval : BorelRing 2 G X →ₗ[ZMod 2] CohomologyRing (ZMod 2) (MulAction.fixedPoints G X) :=
  dehomogenize W hG fixedAction_smul ∘ₗ
    (borelRingMap (p := 2) (G := G) (X := MulAction.fixedPoints G X)
      continuous_subtype_val val_smul_fixed).toLinearMap

omit [ContinuousConstSMul G X] in
theorem fixedEval_mul (x y : BorelRing 2 G X) :
    fixedEval W hG X (x * y) = fixedEval W hG X x * fixedEval W hG X y := by
  refine (congrArg (dehomogenize W hG fixedAction_smul) (map_mul (borelRingMap (p := 2) (G := G)
    (X := MulAction.fixedPoints G X) continuous_subtype_val val_smul_fixed) x y)).trans ?_
  exact (dehomogenize_mul W hG _ (mem_evenPart_two W hG _ _) (mem_evenPart_two W hG _ _)).2

omit [ContinuousConstSMul G X] in
theorem fixedEval_one : fixedEval W hG X 1 = 1 :=
  (congrArg (dehomogenize W hG fixedAction_smul) (map_one (borelRingMap (p := 2) (G := G)
    (X := MulAction.fixedPoints G X) continuous_subtype_val val_smul_fixed))).trans
      (dehomogenize_one W hG _)

omit [ContinuousConstSMul G X] in
/-- The products with the classes of `BG` do not change the value. -/
theorem fixedEval_wAct {m i : ℕ} (h : i ≤ m) (z : BorelGroup 2 G X i) :
    fixedEval W hG X (DirectSum.of (BorelGroup 2 G X) m (wAct W m i z)) =
      fixedEval W hG X (DirectSum.of (BorelGroup 2 G X) i z) := by
  rw [wAct_eq W (Nat.sub_add_cancel h)]
  refine (congrArg (fixedEval W hG X) (of_act W _ z)).trans ?_
  rw [fixedEval_mul]
  have h1 : fixedEval W hG X (W.pull X (m - i)) = 1 :=
    (congrArg (dehomogenize W hG fixedAction_smul) (borelRingMap_pull W continuous_subtype_val
      val_smul_fixed (m - i))).trans (dehomogenize_pull W hG _ _)
  rw [h1, one_mul]

omit [ContinuousConstSMul G X] in
theorem fixedEval_of {k : ℕ} (z : BorelGroup 2 G X k) :
    fixedEval W hG X (DirectSum.of (BorelGroup 2 G X) k z) =
      dehomogenize W hG fixedAction_smul
        (DirectSum.of (BorelGroup 2 G (MulAction.fixedPoints G X)) k
          (borelGroupMap continuous_subtype_val val_smul_fixed k z)) :=
  congrArg (dehomogenize W hG fixedAction_smul)
    (borelRingMap_of continuous_subtype_val val_smul_fixed k z)

omit [ContinuousConstSMul G X] in
theorem fixedEval_apply_of_lt {k j : ℕ} (h : k < j) (z : BorelGroup 2 G X k) :
    fixedEval W hG X (DirectSum.of (BorelGroup 2 G X) k z) j = 0 := by
  rw [fixedEval_of]
  exact dehomogenize_apply_of_lt W hG _ h _

omit [ContinuousConstSMul G X] in
/-- The component of highest degree is the restriction of the class `i^*(z)` to `F`. -/
theorem fixedEval_apply_self (k : ℕ) (z : BorelGroup 2 G X k) :
    fixedEval W hG X (DirectSum.of (BorelGroup 2 G X) k z) k =
      groupMap (R := ZMod 2) (X := MulAction.fixedPoints G X) continuous_subtype_val k
        ((toCech (G := G) (∅ : Set X) (Fp.{u} 2) k).hom z) := by
  rw [fixedEval_of, dehomogenize_apply_self]
  exact toCech_pairPull continuous_subtype_val val_smul_fixed (subset_refl _) z

variable [ParacompactSpace X] (hX : Finitistic X) {N : ℕ}
  (hN : ∀ i > N, Subsingleton (PairGroup (ZMod 2) X ∅ i))

include hX hN in
/-- **The restriction with `t = 1` is onto** in large degrees. -/
theorem exists_fixedEval_eq (y : CohomologyRing (ZMod 2) (MulAction.fixedPoints G X)) :
    ∃ z : BorelGroup 2 G X (N + 1),
      fixedEval W hG X (DirectSum.of (BorelGroup 2 G X) (N + 1) z) = y := by
  have hV := subsingleton_fixed_of_large 2 hG ∅ isClosed_empty (smul_empty_subset (G := G)) hX N hN
  obtain ⟨z, hz⟩ := (bijective_pairPull_fixed hG hX isClosed_empty (smul_empty_subset (G := G)) hN
    (N + 1) (Nat.lt_succ_self N)).2 (trivialEquiv W hG fixedAction_smul ∅ (N + 1) fun i => y i)
  refine ⟨z, (fixedEval_of W hG z).trans ((congrArg (fun z => dehomogenize W hG fixedAction_smul
    (DirectSum.of (BorelGroup 2 G (MulAction.fixedPoints G X)) (N + 1) z)) hz).trans ?_)⟩
  rw [dehomogenize_of_trivialEquiv]
  refine DFinsupp.ext fun j => (sum_of_apply _ j).trans ?_
  split_ifs with h
  · rfl
  · have : Subsingleton (CohomologyGroup (ZMod 2) (MulAction.fixedPoints G X) j) := hV j (by omega)
    exact Subsingleton.elim _ _

include hX hN in
/-- **The restriction with `t = 1` is injective** in each degree, if `X` is totally nonhomologous to
zero. -/
theorem injective_fixedEval (hT : TotallyNonhomologous (G := G) 2 (∅ : Set X)) {k : ℕ}
    {z : BorelGroup 2 G X k}
    (hz : fixedEval W hG X (DirectSum.of (BorelGroup 2 G X) k z) = 0) : z = 0 := by
  have h₁ : wAct W (k + N + 1) k z = 0 := by
    refine (bijective_pairPull_fixed hG hX isClosed_empty (smul_empty_subset (G := G)) hN
      (k + N + 1) (by omega)).1 (Eq.trans ?_ (map_zero _).symm)
    refine injective_dehomogenize_of W hG fixedAction_smul (k + N + 1) ?_
    dsimp only
    rw [map_zero, map_zero]
    exact (fixedEval_of W hG _).symm.trans ((fixedEval_wAct W hG (by omega) z).trans hz)
  choose l hl using fun i => exists_section (hT i)
  rw [← sum_wAct_coord W hG (fun g => smul_empty_subset g) l hl k z]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h₂ := coord_act W hG (fun g => smul_empty_subset g) l hl
    (by omega : (N + 1) + k = k + N + 1) hi' z
  rw [wSign_eq_one (Or.inl rfl), one_smul, ← wAct_eq W, h₁, map_zero] at h₂
  rw [← h₂, map_zero, map_zero]

end TopComb.CechBorel
