module

public import TopComb.CechBorel.OddPrimeFreeSphere
public import TopComb.CechBorel.OddPrimeTransfer

/-!
# Cohomology products of two spheres of dimensions `n` odd and `m` even

Let a group `G` of odd prime order `p` act on a space `X` with the cohomology ring of `Sⁿ × Sᵐ`,
`n < m`, `n` odd and `m` even, such that `g^* = 1`, and with a fixed point. Then `X` is totally
nonhomologous to zero (`CechBorel.totallyNonhomologous_of_odd_of_even`).

For the proof let `b` be the generator of degree `m`, `α` a lift of the generator `a` of degree `n`,
and let `T` be a sphere of dimension `m − n` with a free action. If `b` does not lift, then `π(b)`
is a nonzero multiple of the image of `w_{m−1−n} α`. On `T × X` this image is `± π(a σ)` for the
generator `σ` of `T`, so that `b' = b − c a σ` lifts for a constant `c ≠ 0`. Then
`b'² = − 2 c a σ b` is a nonzero class in the highest degree that lifts. This is impossible
(`CechBorel.kernelToCech_eq_zero_of_tTorsion`), since a power of `t` is zero on `T × X`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module TensorProduct
open scoped Pointwise

universe u

namespace TopComb

namespace Cech

variable {k : Type} [Field k] {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  (h : Function.Bijective (crossMap k Y (∅ : Set Z)))

include h

/-- The products of homogeneous classes of the factors generate the cohomology of `Y × Z`. -/
theorem mem_of_crossMap_surjective (Q : Submodule k (CohomologyRing k (Y × Z)))
    (hQ : ∀ i j (y : CohomologyGroup k Y i) (z : CohomologyGroup k Z j),
      DirectSum.of (CohomologyGroup k (Y × Z)) i (groupMap (R := k) continuous_fst i y) *
        DirectSum.of (CohomologyGroup k (Y × Z)) j (groupMap (R := k) continuous_snd j z) ∈ Q)
    (x : CohomologyRing k (Y × Z)) : x ∈ Q := by
  obtain ⟨w, rfl⟩ := h.2 x
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => rw [map_add]; exact add_mem hw hw'
  | tmul y z =>
    refine (congrArg (· ∈ Q) (crossMap_tmul (k := k) y z)).mpr ?_
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero, zero_mul]; exact zero_mem _
    | add y y' hy hy' => rw [map_add, add_mul]; exact add_mem hy hy'
    | of i y =>
      induction z using DirectSum.induction_on with
      | zero => rw [map_zero, mul_zero]; exact zero_mem _
      | add z z' hz hz' => rw [map_add, mul_add]; exact add_mem hz hz'
      | of j z =>
        rw [cohomologyRingMap_of, cohomologyRingMap_of]
        exact hQ i j y z

/-- Products of nonzero classes of the two factors are not zero. -/
theorem cohomologyRingMap_mul_ne_zero {y : CohomologyRing k Y} {z : CohomologyRing k Z} (hy : y ≠ 0)
    (hz : z ≠ 0) :
    cohomologyRingMap (R := k) (continuous_fst : Continuous (Prod.fst : Y × Z → Y)) y *
      cohomologyRingMap (R := k) (continuous_snd : Continuous (Prod.snd : Y × Z → Z)) z ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hy
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k hz
  intro h0
  have h₁ : (y ⊗ₜ[k] z : CohomologyRing k Y ⊗[k] CohomologyRing k Z) = 0 :=
    h.1 ((crossMap_tmul (k := k) y z).trans (h0.trans (map_zero _).symm))
  have h₂ := congrArg (TensorProduct.lift ((LinearMap.mul k k).compl₁₂ φ ψ)) h₁
  rw [TensorProduct.lift.tmul, map_zero, LinearMap.compl₁₂_apply, hφ, hψ, LinearMap.mul_apply',
    mul_one] at h₂
  exact one_ne_zero h₂

end Cech

namespace CechBorel

open OddPrime

attribute [local instance] fixedAction

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

/-- The image of a class annihilated by a power of `t` under an equivariant map. -/
theorem TTorsion.pull {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]
    [MulAction G Y] {hG : Nat.card G = p} {g : G} {hg : ∀ x : G, x ∈ Subgroup.zpowers g} {f : Y → X}
    (hf : Continuous f) (hfe : ∀ (g : G) y, f (g • y) = g • f y) {e : ℕ} {z : BorelGroup p G X e}
    (hz : TTorsion p hG g hg (∅ : Set X) z) :
    TTorsion p hG g hg (∅ : Set Y) (pairPull hf hfe (Set.empty_subset _) e z) := by
  induction hz with
  | zero e => rw [map_zero]; exact .zero e
  | step z _ ih =>
    refine .step _ ?_
    rw [← pairPull_act]
    exact ih

variable [Finite G] (hG : Nat.card G = p) {g : G} (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [T2Space X]

omit [ContinuousConstSMul G X] [T2Space X] in
/-- **The connecting map on `w_{k−n} α`** as a product with the class `w_{2j}`, `k = n + 2 j`. -/
theorem toKernelConnecting_wAct (W : ClassifyingGenerators.{u} p G) {n j : ℕ}
    (α : BorelGroup p G X n) :
    (toKernelConnecting p (∅ : Set X) smul_empty_subset (n + 2 * j)).hom
        (wAct W (n + 2 * j) n α) =
      (-1 : ZMod p) ^ n • kernelCup p (by omega : n + (2 * j + 1) = n + 2 * j + 1) α
        ((toKernelConnecting p (∅ : Set X) smul_empty_subset (2 * j)).hom
          (wAct W (2 * j) 0 borelOne)) := by
  rw [← toKernelConnecting_pairCup smul_empty_subset rfl]
  refine congrArg _ ?_
  have e := pairCup_act (A := (∅ : Set X)) (add_zero (2 * j)) rfl (add_zero n)
    (by omega : 2 * j + n = n + 2 * j) (W.w (2 * j)) α borelOne
  rw [((even_two_mul j).mul_right n).neg_one_pow, one_smul] at e
  rw [wAct_eq W (by omega : 2 * j + n = n + 2 * j), wAct_eq W (add_zero (2 * j)), e]
  refine congrArg _ ?_
  refine ((borelCup_comm (add_zero n) (zero_add n) α borelOne).trans ?_).symm
  rw [Nat.mul_zero, pow_zero, one_smul]
  exact borelOne_pairCup _ _

section Products

variable [ParacompactSpace X] {T : Type u} [TopologicalSpace T] [MulAction G T] {j : ℕ}
  (hT : IsFreeSphere p G T j)

include hT in
omit [Finite G] [MulAction G X] [ContinuousConstSMul G X] in
/-- The cohomology of `T × X` vanishes above the sum of the dimensions. -/
theorem subsingleton_freeSphere_prod {d : ℕ}
    (hd : ∀ i > d, Subsingleton (CohomologyGroup (ZMod p) X i)) (i : ℕ) (hi : 2 * j + 1 + d < i) :
    Subsingleton (CohomologyGroup (ZMod p) (T × X) i) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx := mem_of_crossMap_surjective (hT.bijective_crossMap X)
    (LinearMap.ker (DirectSum.component (ZMod p) ℕ (CohomologyGroup (ZMod p) (T × X)) i))
    (fun i₁ i₂ y z => ?_) (DirectSum.of _ i x)
  · exact (DirectSum.of_eq_same i x).symm.trans hx
  · refine LinearMap.mem_ker.2 ?_
    have h0 : i₁ + i₂ = i → y = 0 ∨ z = 0 := fun h => by
      by_cases h₂ : d < i₂
      · have := hd i₂ h₂
        exact .inr (Subsingleton.elim _ _)
      · have := IsModCohomologySphere.finiteDimensional hT.sphere i₁
        have := (finrank_zero_iff (R := ZMod p)).1
          ((IsModCohomologySphere.finrank_eq hT.sphere i₁).trans (by
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]))
        exact .inl (Subsingleton.elim _ _)
    by_cases h : i₁ + i₂ = i
    · rcases h0 h with rfl | rfl
      · rw [map_zero, map_zero, zero_mul, map_zero]
      · rw [map_zero, map_zero, mul_zero, map_zero]
    · rw [of_mul_of_eq rfl]
      exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)

variable [ContinuousConstSMul G T] [T2Space T]

include hT hG in
/-- If `g^* = 1` on the cohomology of `X`, then `g^* = 1` on the cohomology of `T × X`. -/
theorem translationDiff_freeSphere_prod (h0 : ∀ i x, translationDiff p hg X i x = 0) (i : ℕ)
    (x : CohomologyGroup (ZMod p) (T × X) i) : translationDiff p hg (T × X) i x = 0 := by
  have hT0 : ∀ i x, translationDiff p hg T i x = 0 := fun i x => by
    have := IsModCohomologySphere.finiteDimensional hT.sphere i
    refine eq_zero_of_finrank_le_one (iterate_translationDiff hg hG i) ?_ x
    rw [IsModCohomologySphere.finrank_eq hT.sphere]
    split_ifs <;> omega
  let S := cohomologyRingMap (R := ZMod p)
    (continuous_const_smul g : Continuous (g • · : T × X → T × X))
  have hS : ∀ x, x ∈ LinearMap.ker (S.toLinearMap - LinearMap.id) := fun x => by
    refine mem_of_crossMap_surjective (hT.bijective_crossMap X) _ (fun i₁ i₂ y z => ?_) x
    refine LinearMap.mem_ker.2 (sub_eq_zero.2 ?_)
    have key : S (DirectSum.of (CohomologyGroup (ZMod p) (T × X)) i₁
          (groupMap (R := ZMod p) continuous_fst i₁ y)) =
          DirectSum.of _ i₁ (groupMap continuous_fst i₁ y) ∧
        S (DirectSum.of (CohomologyGroup (ZMod p) (T × X)) i₂
          (groupMap (R := ZMod p) continuous_snd i₂ z)) =
          DirectSum.of _ i₂ (groupMap continuous_snd i₂ z) := by
      constructor
      · rw [← cohomologyRingMap_of (R := ZMod p) continuous_fst,
          ← cohomologyRingMap_comp (continuous_const_smul g) continuous_fst
            (continuous_fst.comp (continuous_const_smul g))]
        refine (cohomologyRingMap_comp continuous_fst (continuous_const_smul g)
          ((continuous_const_smul g).comp continuous_fst) _).trans (congrArg _ ?_)
        rw [cohomologyRingMap_smul_of hg, hT0, map_zero, add_zero]
      · rw [← cohomologyRingMap_of (R := ZMod p) continuous_snd,
          ← cohomologyRingMap_comp (continuous_const_smul g) continuous_snd
            (continuous_snd.comp (continuous_const_smul g))]
        refine (cohomologyRingMap_comp continuous_snd (continuous_const_smul g)
          ((continuous_const_smul g).comp continuous_snd) _).trans (congrArg _ ?_)
        rw [cohomologyRingMap_smul_of hg, h0, map_zero, add_zero]
    exact (map_mul S _ _).trans (congrArg₂ (· * ·) key.1 key.2)
  have h := sub_eq_zero.1 (LinearMap.mem_ker.1 (hS (DirectSum.of _ i x)))
  refine DirectSum.of_injective (β := CohomologyGroup (ZMod p) (T × X)) i ?_
  rw [map_zero]
  exact left_eq_add.1 (h.symm.trans (cohomologyRingMap_smul_of hg i x))

end Products

section Exclusion

variable [ParacompactSpace X] {n m : ℕ}

include hG hg in
/-- **The case of odd `n` and even `m`**: if `p` is odd, `g^* = 1` and the fixed point set is not
empty, then `X` is totally nonhomologous to zero. -/
theorem totallyNonhomologous_of_odd_of_even (hp : p ≠ 2) (hnm : n ≤ m) (hn : Odd n) (hm : Even m)
    (h : IsCohomologySphereProduct (ZMod p) X n m) [Nonempty (MulAction.fixedPoints G X)]
    (h0 : ∀ i x, translationDiff p hg X i x = 0) : TotallyNonhomologous (G := G) p (∅ : Set X) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = n + 2 * j + 1 := by
    obtain ⟨r, rfl⟩ := hn
    obtain ⟨s, rfl⟩ := hm
    exact ⟨s - r - 1, by omega⟩
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  obtain ⟨x⟩ := ‹Nonempty (MulAction.fixedPoints G X)›
  have hd := fun i (hi : i > n + (n + 2 * j + 1)) => h.subsingleton hi
  have h' := h
  obtain ⟨a, b, hb, ha2, hb2⟩ := h
  obtain ⟨α, c₀, c, -, hαa, hc⟩ := exists_lift_and_connecting hG hg W x (by omega) h' hb h0
  rw [toCech_wAct_one hG W hn.pos, smul_zero, sub_zero] at hαa
  by_contra hT'
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, map_zero] at hc
    obtain ⟨β, hβ⟩ := (exact_toCech_diff p ∅ smul_empty_subset hg _ b).1 hc
    exact hT' (totallyNonhomologous_of_lifts hb hαa hβ)
  obtain ⟨T, _, _, hT⟩ := exists_freeSphere.{u} hG j
  have := hT.compactSpace
  have := hT.t2Space
  have := hT.continuousConstSMul
  obtain ⟨σ, hσ0, hσ⟩ := exists_connecting_sphere hT hG W hg
  have hsnd : Continuous (Prod.snd : T × X → X) := continuous_snd
  have hfst : Continuous (Prod.fst : T × X → T) := continuous_fst
  let αY : BorelGroup p G (T × X) n := pairPull hsnd (fun _ _ => rfl) (Set.empty_subset _) n α
  let u : CohomologyGroup (ZMod p) (T × X) (n + 2 * j + 1) :=
    ringCup (by omega : n + (2 * j + 1) = n + 2 * j + 1) (groupMap hsnd n a)
      (groupMap hfst (2 * j + 1) σ)
  -- the images of the classes in the cohomology with coefficients in the kernel
  have hπb : (diffToKernel (p := p) (G := G) (∅ : Set (T × X)) smul_empty_subset hg _).hom
      (groupMap hsnd _ b) = c • (toKernelConnecting p ∅ smul_empty_subset (n + 2 * j)).hom
        (wAct W (n + 2 * j) n αY : BorelGroup p G (T × X) _) := by
    refine (diffToKernel_natural hsnd (fun _ _ => rfl) (Set.empty_subset _) smul_empty_subset
      smul_empty_subset hg _ b).symm.trans ?_
    rw [hc, toKernelConnecting_natural _ _ _ _ smul_empty_subset, map_smul, map_smul, pairPull_wAct]
  have hπσ : (diffToKernel (p := p) (G := G) (∅ : Set (T × X)) smul_empty_subset hg _).hom
      (groupMap hfst _ σ) = (toKernelConnecting p ∅ smul_empty_subset (2 * j)).hom
        (wAct W (2 * j) 0 borelOne : BorelGroup p G (T × X) _) := by
    refine (diffToKernel_natural hfst (fun _ _ => rfl) (Set.empty_subset _) smul_empty_subset
      smul_empty_subset hg _ σ).symm.trans ?_
    rw [hσ, toKernelConnecting_natural _ _ _ _ smul_empty_subset, pairPull_wAct]
    exact congrArg (fun z => (toKernelConnecting p ∅ smul_empty_subset (2 * j)).hom
      (wAct W (2 * j) 0 z)) (borelGroupMap_one hfst fun _ _ => rfl)
  have hres : (toCech (G := G) (∅ : Set (T × X)) (Fp.{u} p) n).hom αY = groupMap hsnd n a :=
    (toCech_pairPull hsnd (fun _ _ => rfl) (Set.empty_subset _) α).trans (congrArg _ hαa)
  have hsq : (-1 : ZMod p) ^ n * (-1 : ZMod p) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hπu : (diffToKernel (p := p) (G := G) (∅ : Set (T × X)) smul_empty_subset hg _).hom u =
      (-1 : ZMod p) ^ n • (toKernelConnecting p ∅ smul_empty_subset (n + 2 * j)).hom
        (wAct W (n + 2 * j) n αY : BorelGroup p G (T × X) _) := by
    rw [toKernelConnecting_wAct, smul_smul, hsq, one_smul, ← hπσ,
      ← diffToKernel_pairCup smul_empty_subset hg, hres]
  -- the class `b' = b − c a σ` lifts
  let d : ZMod p := c * (-1) ^ n
  let w : CohomologyGroup (ZMod p) (T × X) (n + 2 * j + 1) := groupMap hsnd _ b - d • u
  have hw : (diffToKernel (p := p) (G := G) (∅ : Set (T × X)) smul_empty_subset hg _).hom w =
      0 := by
    rw [map_sub, map_smul, hπb, hπu, smul_smul, mul_assoc, hsq, mul_one, sub_self]
  obtain ⟨B, hB⟩ := (exact_toCech_diff p ∅ smul_empty_subset hg _ w).1 hw
  -- the square of this class is zero
  have hww : ringCup (rfl : _ = n + 2 * j + 1 + (n + 2 * j + 1)) w w = 0 := by
    obtain ⟨z, hz⟩ := (exact_kernelToCech_transfer p (G := G) (∅ : Set (T × X)) smul_empty_subset _
      (ringCup (rfl : _ = n + 2 * j + 1 + (n + 2 * j + 1)) w w)).1 (by
        have := transfer_toCech p (∅ : Set (T × X)) smul_empty_subset hG (borelCup rfl B B)
        rwa [toCech_borelCup rfl, hB] at this)
    rw [← hz]
    refine kernelToCech_eq_zero_of_tTorsion hG hg smul_empty_subset
      (fun i hi => subsingleton_freeSphere_prod hT hd i (by omega))
      (translationDiff_freeSphere_prod hG hg hT h0 _) ?_
    have h1 := (tTorsion_of_free hG finitistic_of_compactSpace hT.free g hg
      (borelOne (p := p) (X := T))).pull (Y := T × X) hfst fun _ _ => rfl
    have h2 := h1.pairCup hG g hg (add_zero _)
      ((fromKernelConnecting (p := p) (∅ : Set (T × X)) smul_empty_subset hg _).hom z)
    refine (congrArg (TTorsion p hG g hg (∅ : Set (T × X))) ?_).mp h2
    refine (congrArg _ (borelGroupMap_one hfst fun _ _ => rfl)).trans ?_
    refine (borelCup_comm (add_zero _) (zero_add _) _ borelOne).trans ?_
    rw [Nat.mul_zero, pow_zero, one_smul]
    exact borelOne_pairCup _ _
  -- the square is a nonzero multiple of the product of `σ` and `a b`
  let f := cohomologyRingMap (R := ZMod p) hsnd
  let S := cohomologyRingMap (R := ZMod p) hfst (DirectSum.of _ _ σ)
  have hSe : S = DirectSum.of _ _ (groupMap hfst _ σ) := cohomologyRingMap_of hfst _ σ
  have hab : DirectSum.of (CohomologyGroup (ZMod p) X) n a * DirectSum.of _ _ b ≠ 0 := fun h => by
    refine one_ne_zero (congrFun (hb.1 (a₁ := ![0, 0, 0, 1]) (a₂ := 0) ?_) 3)
    simp only [Fin.sum_univ_four, Matrix.cons_val, Pi.zero_apply, zero_smul, add_zero, zero_add,
      one_smul]
    exact h
  refine cohomologyRingMap_mul_ne_zero (hT.bijective_crossMap X)
    (fun h => hσ0 (DirectSum.of_injective _ (h.trans (map_zero _).symm))) hab ?_
  have hu : DirectSum.of (CohomologyGroup (ZMod p) (T × X)) _ u = f (DirectSum.of _ n a) * S := by
    rw [hSe, cohomologyRingMap_of]
    exact (of_mul_of_eq _ _ _).symm
  have hAA : f (DirectSum.of _ n a) * f (DirectSum.of _ n a) = 0 := by
    rw [← map_mul, ha2, ite_eq_right hn.pos.ne', map_zero]
  have hBB : f (DirectSum.of _ _ b) * f (DirectSum.of _ _ b) = 0 := by
    rw [← map_mul, hb2, ite_eq_right (Nat.succ_ne_zero _), map_zero]
  have hSA : S * f (DirectSum.of _ n a) =
      (-1 : ZMod p) ^ ((2 * j + 1) * n) • (f (DirectSum.of _ n a) * S) := by
    rw [hSe, cohomologyRingMap_of]
    exact cohomologyRing_of_mul_of_comm _ _
  have hBU : f (DirectSum.of _ _ b) * (f (DirectSum.of _ n a) * S) =
      f (DirectSum.of _ n a) * S * f (DirectSum.of _ _ b) := by
    rw [← hu, cohomologyRingMap_of, cohomologyRing_of_mul_of_comm, (hm.mul_right _).neg_one_pow,
      one_smul]
  have hUU : f (DirectSum.of _ n a) * S * (f (DirectSum.of _ n a) * S) = 0 := by
    rw [mul_assoc, ← mul_assoc S, hSA, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← mul_assoc, hAA,
      zero_mul, zero_mul, smul_zero]
  have hW : DirectSum.of (CohomologyGroup (ZMod p) (T × X)) _ w =
      f (DirectSum.of _ _ b) - d • (f (DirectSum.of _ n a) * S) := by
    rw [map_sub, ← hu, cohomologyRingMap_of]
    exact congrArg _ (map_smul (DirectSum.lof (ZMod p) ℕ (CohomologyGroup (ZMod p) (T × X)) _) d u)
  have hWW := (of_mul_of_eq (R := ZMod p) rfl w w).trans ((congrArg _ hww).trans (map_zero _))
  rw [hW, sub_mul, mul_sub, mul_sub, hBB, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, hUU, hBU, smul_zero, smul_zero, sub_zero, zero_sub, ← neg_add',
    ← two_smul (ZMod p), neg_eq_zero, smul_smul] at hWW
  have hUB := (smul_eq_zero.1 hWW).resolve_left (mul_ne_zero (two_ne_zero_of_ne_two hp)
    (mul_ne_zero hc0 (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))))
  refine (congrArg (S * ·) (map_mul f _ _)).trans ?_
  rw [← mul_assoc, hSA, smul_mul_assoc, hUB, smul_zero]

end Exclusion

end CechBorel

end TopComb
