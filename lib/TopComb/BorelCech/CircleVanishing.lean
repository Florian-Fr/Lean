module

public import TopComb.BorelCech.CircleSequence
public import TopComb.BorelCech.TrivialActions
public import TopComb.GysinModules.Coordinates

/-!
# Vanishing theorems for circle actions

Let the circle act on a paracompact Hausdorff space `X` with finitistic orbit space `X*`, let `F` be
the fixed set and `A ⊆ X` closed and invariant. The coefficients `M` are a module over a
`ℚ`-algebra, and `t ∈ H²(BS¹)` is the generator.

* `BorelCech.exists_tPow_eq_zero_of_fixedPoints_eq_empty`: without fixed points every class of
  `Ȟ^*_G(X, A; M)` is annihilated by a power of `t`.
* `BorelCech.exists_tPow_eq_zero`: every class of `Ȟ^*_G(X, A ∪ F; M)` is annihilated by a power of
  `t`.
* `BorelCech.subsingleton_unionFixed_of_vanishing`: if `Ȟⁱ(X, A; M) = 0` for `i > n`, then
  `Ȟⁱ_G(X, A ∪ F; M) = 0` for `i ≥ n`.

**Proof.** Without fixed points `Ȟ^*_G(X, A; M)` is `Ȟ^*(X*, A*; M)` (Proposition VII.1.1), `t`
comes from `Ȟ²(X*)`, and products of positive degree on a finitistic space are nilpotent
(Lemma III.10.8 of Bredon, *Introduction to Compact Transformation Groups*). A class of
`Ȟⁱ_G(X, A ∪ F; M)` comes, by tautness, from `Ȟⁱ_G(X, A ∪ N; M)` for an invariant closed
neighbourhood `N` of `F`, and `Ȟⁱ_G(X, A ∪ N; M)` maps injectively to a group over the complement of
the interior of `N`. For the vanishing let `v ∈ Ȟⁱ_G(X, A ∪ F; M)`, `i ≥ n`, and `tᵏ v = 0`. By the
Gysin sequence `t` is injective on `Ȟⁱ_G(X, A; M)`, so `v` maps to `0` there, and `v = δ y` with
`y ∈ Ȟⁱ⁻¹_G(F, A ∩ F; M)`. As `δ(tᵏ y) = 0`, `tᵏ y` is the restriction of a class `tᵏ w` of
`Ȟ^*_G(X, A; M)`, `t` being onto; since `t` is injective on `Ȟ^*_G(F, A ∩ F; M)`, `y` is the
restriction of `w`, and `v = 0`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages TopComb.GysinModules
  Pointwise

universe v

namespace TopComb.GysinModules

variable {R : Type*} [CommRing R] {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
  {d : ℕ} (t : ∀ i n, d + i = n → H i →ₗ[R] H n)

/-- If `t` is injective in the degrees `≥ i`, its powers are injective in degree `i`. -/
theorem injective_tPow_of_le (hd : 0 < d) {i : ℕ}
    (ht : ∀ j n h, i ≤ j → Function.Injective (t j n h)) (k : ℕ) :
    Function.Injective (tPow t i (d * k + i)) := by
  induction k with
  | zero =>
    have : ∀ m, i = m → Function.Injective (tPow t i m) := by
      rintro _ rfl x y h
      rwa [tPow_self t hd, tPow_self t hd] at h
    exact this _ (by omega)
  | succ k ih =>
    have h' : d + (d * k + i) = d * (k + 1) + i := by rw [Nat.mul_succ]; omega
    intro x y h
    rw [← t_tPow t hd h' (by omega), ← t_tPow t hd h' (by omega)] at h
    exact ih (ht _ _ h' (by omega) h)

/-- If `t` is onto from the degrees `≥ i`, its powers are onto from degree `i`. -/
theorem surjective_tPow_of_le (hd : 0 < d) {i : ℕ}
    (ht : ∀ j n h, i ≤ j → Function.Surjective (t j n h)) (k : ℕ) :
    Function.Surjective (tPow t i (d * k + i)) := by
  induction k with
  | zero =>
    have : ∀ m, i = m → Function.Surjective (tPow t i m) := by
      rintro _ rfl x
      exact ⟨x, tPow_self t hd i x⟩
    exact this _ (by omega)
  | succ k ih =>
    have h' : d + (d * k + i) = d * (k + 1) + i := by rw [Nat.mul_succ]; omega
    intro y
    obtain ⟨z, rfl⟩ := ht _ _ h' (by omega) y
    obtain ⟨x, rfl⟩ := ih z
    exact ⟨x, (t_tPow t hd h' (by omega) x).symm⟩

end TopComb.GysinModules

namespace TopComb.BorelCech

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] {R : Type v} [CommRing R]

/-- **The powers of** `t` on `Ȟ^*_G(X, A; M)` for the circle, from degree `i` to degree `m`. -/
abbrev circleTPow (A : Set X) (M : ModuleCat.{v} R) (i m : ℕ) :
    cohomology Circle X A M i →ₗ[R] cohomology Circle X A M m :=
  tPow (H := fun n => cohomology Circle X A M n) (d := 2) (fun _ _ h => act h (circleClass R)) i m

/-- Equivariant maps commute with the powers of `t`. -/
theorem map_circleTPow {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] {A : Set X} {B : Set Y}
    {M : ModuleCat.{v} R} (g : ∀ n, cohomology Circle X A M n →ₗ[R] cohomology Circle Y B M n)
    (hg : ∀ i n (h : 2 + i = n) x, g n (act h (circleClass R) x) = act h (circleClass R) (g i x))
    (i m : ℕ) (x : cohomology Circle X A M i) :
    g m (circleTPow A M i m x) = circleTPow B M i m (g i x) :=
  map_tPow (H := fun n => cohomology Circle X A M n) (H' := fun n => cohomology Circle Y B M n)
    _ two_pos (fun n => g n) (fun n => map_zero (g n)) hg i m x

variable [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X] [Algebra ℚ R]
  (hB : Finitistic (orbitRel.Quotient Circle X)) {A : SubMulAction Circle X}
  (hA : IsClosed (A : Set X)) {M : ModuleCat.{v} R}

include hB hA

/-- **Nilpotence of** `t` **without fixed points**: if the circle acts without fixed points, every
class of `Ȟⁱ_G(X, A; M)` is annihilated by a power of `t`. -/
theorem exists_tPow_eq_zero_of_fixedPoints_eq_empty (hF : fixedPoints Circle X = ∅) {i : ℕ}
    (x : cohomology Circle X (A : Set X) M i) :
    ∃ k, circleTPow (A : Set X) M i (2 * k + i) x = 0 := by
  -- `t` comes from the orbit space
  let φ := toOrbitsOver Circle (MilnorJoin Circle) X
  have h₀ : orbitSet Circle (MilnorJoin Circle) (∅ : Set X) ⊆ φ ⁻¹' ∅ := orbitSet_empty.subset
  obtain ⟨e, he⟩ : ∃ e : Cech.cohomology PUnit.{1} (orbitRel.Quotient Circle X) ∅
      (Smith.fieldCoeff.{v, 0} R) 2, (Cech.cohomologyMap .rel _ 2 φ.continuous
        (punit_equivariant _) h₀).hom e = (fromPoint Circle (MilnorJoin Circle) R X 2).hom
          (circleClass R) := by
    obtain ⟨e, he⟩ := (bijective_fromOrbits_circle (Smith.fieldCoeff.{v, 0} R) hB
      (B := (⊥ : SubMulAction Circle X)) isClosed_empty hF.subset 2).2
        ((fromPoint Circle (MilnorJoin Circle) R X 2).hom (circleClass R))
    refine ⟨(Cech.cohomologyMap .rel _ 2 continuous_id (punit_equivariant _)
      (empty_subset _)).hom e, ?_⟩
    exact (cohomologyMap_cohomologyMap_apply _ 2 φ.continuous continuous_id φ.continuous
      (fun _ => rfl) _ _ _ e).trans he
  have key : ∀ k (i m : ℕ) (h : 2 * k + i = m) (w : Cech.cohomology PUnit.{1}
      (orbitRel.Quotient Circle X) (orbitMk Circle X '' (A : Set X)) M i),
      circleTPow (A : Set X) M i m ((fromOrbits Circle (A : Set X) M i).hom w) =
        (fromOrbits Circle (A : Set X) M m).hom (Cech.cup (Smith.smulPairing R M)
          (subset_union_right (s := ∅)) h (Cech.cupPow e k) w) := by
    intro k
    induction k with
    | zero =>
      intro i m h w
      obtain rfl : i = m := by omega
      refine (tPow_self (H := fun n => cohomology Circle X (A : Set X) M n) _ two_pos i _).trans ?_
      exact congrArg (fromOrbits Circle (A : Set X) M i).hom (Cech.one_cup w).symm
    | succ k ih =>
      intro i m h w
      have h' : 2 * k + (2 + i) = m := by omega
      rw [circleTPow, ← tPow_t (H := fun n => cohomology Circle X (A : Set X) M n) _ two_pos
        (j := 2 + i) rfl h', act_apply, ← he]
      have h₁ := Cech.cohomologyMap_cup φ.continuous (fun _ _ => rfl) (Smith.smulPairing R M)
        (subset_union_right (s := ∅)) (orbitSet_subset_union (subset_union_right (s := ∅))) h₀
        (orbitSet_subset_preimage_toOrbitsOver Circle (MilnorJoin Circle) (A : Set X))
        (orbitSet_subset_preimage_toOrbitsOver Circle (MilnorJoin Circle) (A : Set X))
        (rfl : 2 + i = 2 + i) e w
      refine (congrArg (circleTPow (A : Set X) M (2 + i) m) h₁.symm).trans ((ih _ m h' _).trans ?_)
      refine congrArg (fromOrbits Circle (A : Set X) M m).hom ?_
      exact (Cech.cup_assoc _ _ _ _ _ _ _ _ (fun (a b : ULift.{0} R) c =>
        mul_smul a.down b.down c) rfl h rfl h' _ _ w).symm
  obtain ⟨w, rfl⟩ := (bijective_fromOrbits_circle M hB hA (hF.subset.trans (empty_subset _)) i).2 x
  obtain ⟨k, hk⟩ := Cech.cupPow_cup_eq_zero hB two_pos e w
  exact ⟨k, (key k i _ rfl w).trans ((congrArg _ (hk k le_rfl)).trans (map_zero _))⟩

/-- **Nilpotence of** `t` **relative to the fixed set**: every class of `Ȟⁱ_G(X, A ∪ F; M)` is
annihilated by a power of `t`. -/
theorem exists_tPow_eq_zero {S : Set X} (hS : (A : Set X) ∪ fixedPoints Circle X = S) {i : ℕ}
    (v : cohomology Circle X S M i) : ∃ k, circleTPow S M i (2 * k + i) v = 0 := by
  have := Lashof.borel_paracompact Circle X
  have := Lashof.borel_t2 Circle X
  have : T2Space (orbitRel.Quotient Circle X) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient Circle X) := paracompactSpace_orbitRel_quotient
  have hSc : IsClosed S := hS ▸ hA.union TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have hL : IsClosed (orbitMk Circle X '' S) := isClosedMap_orbitMk_circle _ hSc
  obtain ⟨w, rfl⟩ := (circleOrbitsEquiv hB hA hS M i).surjective v
  obtain ⟨N, hN, y, rfl⟩ := (tautSystem_union_of_subset (image_mono (hS ▸ subset_union_right) :
    orbitMk Circle X '' fixedPoints Circle X ⊆ orbitMk Circle X '' S)).exists_restrictMap_eq M i w
  -- the class over `S* ∪ N`, and the complement of the interior of `N`
  let S' : SubMulAction Circle X := orbitPreimage (orbitMk Circle X '' S ∪ N)
  let K : SubMulAction Circle X := orbitPreimage (interior N)ᶜ
  have hS' : IsClosed (S' : Set X) := (hL.union hN.1).preimage (orbitMk Circle X).continuous
  have hK : IsClosed (K : Set X) :=
    isOpen_interior.isClosed_compl.preimage (orbitMk Circle X).continuous
  have hSS' : S ⊆ S' := fun x hx => Or.inl ⟨x, hx, rfl⟩
  have hu : (S' : Set X) ∪ K = univ := eq_univ_of_forall fun x =>
    (em (orbitMk Circle X x ∈ interior N)).imp (fun h => Or.inr (interior_subset h)) id
  have hL' : orbitSet Circle (MilnorJoin Circle) (S' : Set X) ⊆
      toOrbitsOver Circle (MilnorJoin Circle) X ⁻¹' (orbitMk Circle X '' S ∪ N) := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  let x : cohomology Circle X (S' : Set X) M i := (Cech.cohomologyMap .rel M i
    (toOrbitsOver Circle (MilnorJoin Circle) X).continuous (punit_equivariant _) hL').hom y
  have hx : (mapOfSubset hSS' M i).hom x = circleOrbitsEquiv hB hA hS M i
      ((Cech.restrictMap M i (subset_union_left :
        orbitMk Circle X '' S ⊆ orbitMk Circle X '' S ∪ N)).hom y) := by
    rw [mapOfSubset, mapOfSubsetOver_eq, Cech.restrictMap,
      ← Cech.cohomologyMap_id_eq_cohomologyMapOfSubset]
    exact cohomologyMap_apply_eq_apply continuous_id
      (toOrbitsOver Circle (MilnorJoin Circle) X).continuous
      (toOrbitsOver Circle (MilnorJoin Circle) X).continuous continuous_id (fun _ => rfl) _ _ _ _ y
    exact subset_union_left
  have : ParacompactSpace K := hK.isClosedEmbedding_subtypeVal.paracompactSpace
  have hKF : fixedPoints Circle K = ∅ := eq_empty_of_forall_notMem fun z hz => z.2
    (subset_interior_iff_mem_nhdsSet.2 hN.2 ⟨z.1, fun g => congrArg Subtype.val (hz g), rfl⟩)
  obtain ⟨k, hk⟩ := exists_tPow_eq_zero_of_fixedPoints_eq_empty (X := K) (A := traceSub S' K)
    ((hB.subtype_of_isClosed isOpen_interior.isClosed_compl).of_homeomorph
      (orbitPreimageQuotientHomeomorph _).symm) (hS'.preimage continuous_subtype_val) hKF
    ((subspaceMapOver (MilnorJoin Circle) K (S' : Set X) M i).hom x)
  have h₀ : circleTPow (S' : Set X) M i (2 * k + i) x = 0 := by
    have h₁ := (map_circleTPow (B := (traceSub S' K : Set K))
      (fun n => (subspaceMapOver (MilnorJoin Circle) K (S' : Set X) M n).hom)
      (fun _ _ h z => subspaceMapOver_act K _ h _ z) i (2 * k + i) x).trans hk
    obtain ⟨z, hz⟩ := (exact_subspace₁ hu hK hS' M _ _).1 h₁
    have h₂ : orbitSet Circle (MilnorJoin Circle) (univ : Set X) = univ := by
      rw [orbitSet, preimage_univ, image_univ, Quotient.mk_surjective.range_eq]
    have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1}) h₂ .rel M (2 * k + i)
    rw [← hz, Subsingleton.elim z 0, map_zero]
  refine ⟨k, ?_⟩
  rw [← hx, ← map_circleTPow (fun n => (mapOfSubset hSS' M n).hom)
    (fun _ _ h z => mapOfSubsetOver_act hSS' h _ z), h₀, map_zero]

/-- **Vanishing relative to the fixed set**: if `Ȟⁱ(X, A; M) = 0` for `i > n`, then
`Ȟⁱ_G(X, A ∪ F; M) = 0` for `i ≥ n`. With Proposition VII.1.1 this is `Ȟⁱ(X*, A* ∪ F; M) = 0`
(Bredon, *Introduction to Compact Transformation Groups*, Proposition III.10.7, p. 162). -/
theorem subsingleton_unionFixed_of_vanishing {S : Set X}
    (hS : (A : Set X) ∪ fixedPoints Circle X = S) {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (Cech.cohomology PUnit.{1} X (A : Set X) M i)) {i : ℕ}
    (hi : n ≤ i) : Subsingleton (cohomology Circle X S M i) := by
  have := Lashof.borel_paracompact Circle X
  have := Lashof.borel_t2 Circle X
  have hFc : IsClosed (CechBorel.fixedSub Circle X : Set X) :=
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have := hFc.isClosedEmbedding_subtypeVal.paracompactSpace
  have hAS : (A : Set X) ⊆ S := hS ▸ subset_union_left
  have hG := isGysinSequence_circle hA M
  have hAF : IsClosed (traceSub A (CechBorel.fixedSub Circle X) :
    Set (CechBorel.fixedSub Circle X)) := hA.preimage continuous_subtype_val
  have hGF := fun (j k m : ℕ) (h : 2 * k + j = m) => (isGysinSequence_circle hAF M).injective_tPow
    (totallyNonhomologous_of_trivial (CechBorel.fixedSub_smul (G := Circle) (X := X)) _ M) h
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨k, hk⟩ := exists_tPow_eq_zero hB hA hS v
  -- `t` is injective from the degrees `≥ n`
  have h₁ : (mapOfSubset hAS M i).hom v = 0 := by
    refine injective_tPow_of_le (H := fun n => cohomology Circle X (A : Set X) M n) (d := 2)
      (fun _ _ h => act h (circleClass R)) two_pos (fun j m h hj => ?_) k ?_
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain rfl : j + 1 + 1 = m := by omega
      have := hX (j + 1) (by omega)
      obtain ⟨z, rfl⟩ := (hG.exact_δ_t h x).1 hx
      rw [Subsingleton.elim z 0, map_zero]
    · refine (map_circleTPow (fun n => (mapOfSubset hAS M n).hom)
        (fun _ _ h z => mapOfSubsetOver_act hAS h _ z) i _ v).symm.trans ?_
      rw [hk, map_zero, map_zero]
  cases i with
  | zero =>
    refine (injective_iff_map_eq_zero _).1 ?_ v h₁
    rw [mapOfSubset, mapOfSubsetOver_eq, Cech.cohomologyMap_id_eq_cohomologyMapOfSubset
      (h := orbitSet_mono hAS)]
    exact Cech.injective_cohomologyMapOfSubset_zero .rel _ M
  | succ i =>
    obtain ⟨y, rfl⟩ := (exact_subspace₃ (K := CechBorel.fixedSub Circle X) hS hFc hA M i v).1 h₁
    have h₂ : subspaceConnectingOver (K := CechBorel.fixedSub Circle X) (MilnorJoin Circle) hFc hA
        hS M (2 * k + i) (act rfl (circlePow R k) y) = 0 := by
      rw [subspaceConnectingOver_act hS hFc hA M rfl rfl, circlePow, act_eulerPow]
      exact (congrArg _ hk).trans (smul_zero _)
    obtain ⟨w', hw'⟩ := (exact_subspace₂ (K := CechBorel.fixedSub Circle X) hS hFc hA M _ _).1 h₂
    -- `t` is onto from the degrees `≥ n − 1`
    obtain ⟨w, rfl⟩ := surjective_tPow_of_le (H := fun n => cohomology Circle X (A : Set X) M n)
      (d := 2) (fun _ _ h => act h (circleClass R)) two_pos (i := i) (fun j m h hj x => by
        have := hX m (by omega)
        exact (hG.exact_t_π h x).1 (Subsingleton.elim _ _)) k w'
    have hy : y = (fixedRestriction (G := Circle) (A : Set X) M i).hom w := by
      refine hGF i k _ rfl ?_
      have e₁ := (act_eulerPow (isThomGroup_circle R) rfl y).symm.trans hw'.symm
      have e₂ := map_circleTPow (B := (traceSub A (CechBorel.fixedSub Circle X) :
          Set (CechBorel.fixedSub Circle X)))
        (fun n => (fixedRestriction (G := Circle) (A : Set X) M n).hom)
        (fun _ _ h z => fixedRestriction_act (A : Set X) h _ z) i (2 * k + i) w
      exact e₁.trans e₂
    rw [hy]
    exact (exact_subspace₂ (K := CechBorel.fixedSub Circle X) hS hFc hA M i).apply_apply_eq_zero w

end TopComb.BorelCech
