module

public import TopComb.CechBorel.DualityEvaluation
public import TopComb.CechBorel.ProjectiveSquares
public import TopComb.CechBorel.SquaresFibre

/-!
# Steenrod squares and the components of equivariant classes of the fixed point set

Let the group `G` of order two act trivially on `F`. A class `z ∈ Ȟⁿ_G(F, A; ℤ₂)` is a sum
`∑ⱼ tⁿ⁻ʲ zⱼ` with unique components `zⱼ ∈ Ȟʲ(F, A; ℤ₂)`, `j ≤ n`.

* `CechBorel.sq_classifying`: `Sqⁱ tᵃ = C(a, i) tᵃ⁺ⁱ` in `H^*(BG; ℤ₂)`;
* `CechBorel.trivialCoord`: the component `z ↦ zⱼ`;
* `CechBorel.trivialCoord_sq`: `(Sqᵏ z)ₗ = ∑ᵢ C(n - (l - i), k - i) Sqⁱ z_{l-i}`;
* `CechBorel.fixedCoord`: for an action on `X` with fixed point set `F` the component of the
  restriction `j^*(z) ∈ Ȟⁿ_G(F, A ∩ F; ℤ₂)` of a class `z ∈ Ȟⁿ_G(X, A; ℤ₂)`, with the formula for
  the squares `CechBorel.fixedCoord_sq`.

These are the formulas for `j^*(Sqᵏ α)` in the proofs of Theorems VII.8.2 and VII.11.1 of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), pp. 412, 426.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u

section Classifying

variable {G : Type} [Group G] (W : ClassifyingGenerators.{u} 2 G)

/-- **`Sqⁱ tᵃ = C(a, i) tᵃ⁺ⁱ`** in the ring `Ȟ_G^*(X; ℤ₂)`. -/
theorem single_pull {X : Type u} [TopologicalSpace X] [MulAction G X] (i a : ℕ) :
    (borelSquares G X).single i (W.pull X a) = (a.choose i : ZMod 2) • W.pull X (a + i) := by
  induction a generalizing i with
  | zero =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [SquareFamily.single_zero, Nat.choose_self, Nat.cast_one, one_smul]
    · rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, zero_smul]
      exact (borelSquares G X).single_of_eq_zero hi _
  | succ a ih =>
    have h2 : ∀ a b, W.pull X a * W.pull X b = W.pull X (a + b) := fun a b =>
      pull_mul W (Or.inl rfl)
    rw [← h2 a 1, SquareFamily.single_mul]
    rcases i with - | i
    · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, SquareFamily.single_zero,
        SquareFamily.single_zero, h2, Nat.choose_zero_right, Nat.cast_one, one_smul]
    · have hz : ∀ q ∈ Finset.antidiagonal i, q ≠ (i, 0) →
          (borelSquares G X).single q.1 (W.pull X a) *
            (borelSquares G X).single (q.2 + 1) (W.pull X 1) = 0 := fun q hq hq' => by
        have hq := Finset.mem_antidiagonal.1 hq
        have h : 1 < q.2 + 1 := by
          by_contra h
          exact hq' (Prod.ext (by simp only; omega) (by simp only; omega))
        exact (congrArg _ ((borelSquares G X).single_of_eq_zero h _)).trans (mul_zero _)
      rw [Finset.Nat.sum_antidiagonal_succ']
      refine (congrArg _ (Finset.sum_eq_single_of_mem (i, 0) (Finset.mem_antidiagonal.2 rfl)
        hz)).trans ?_
      simp only
      rw [SquareFamily.single_zero, zero_add, single_one_pull_one, ih, ih, smul_mul_assoc,
        smul_mul_assoc, h2, h2, Nat.choose_succ_succ, Nat.cast_add, add_smul, add_comm,
        show a + (i + 1) + 1 = a + 1 + (i + 1) by omega, show a + i + 2 = a + 1 + (i + 1) by omega]

/-- **`Sqⁱ tᵃ = C(a, i) tᵃ⁺ⁱ`** in `H^*(BG; ℤ₂)`. -/
theorem sq_classifying (i a : ℕ) {m : ℕ} (h : i + a = m) :
    (sq Set.univ ∅ i a m h).hom (W.w a) = (a.choose i : ZMod 2) • W.w m := by
  subst h
  have e : ∀ n, W.pull PUnit.{u + 1} n = DirectSum.of (BorelGroup 2 G PUnit.{u + 1}) n (W.w n) :=
    fun n => congrArg (DirectSum.of (BorelGroup 2 G PUnit.{u + 1}) n)
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInMap_id _ _ _ _ _)) (W.w n))
  have h := single_pull W (X := PUnit.{u + 1}) i a
  rw [e, SquareFamily.single_of, Nat.add_comm a i, e] at h
  refine DirectSum.of_injective (β := BorelGroup 2 G PUnit.{u + 1}) (i + a) (h.trans ?_)
  exact (map_smul (DirectSum.lof (ZMod 2) ℕ (BorelGroup 2 G PUnit.{u + 1}) (i + a)) _ _).symm

end Classifying

section Trivial

variable {G : Type} [Group G] (W : ClassifyingGenerators.{u} 2 G) (hG : Nat.card G = 2)
  {F : Type u} [TopologicalSpace F] [T2Space F] [MulAction G F]
  (hF : ∀ (g : G) (x : F), g • x = x) {A : Set F}

/-- **The component `zₗ ∈ Ȟˡ(F, A; ℤ₂)` of a class** `z = ∑ⱼ tⁿ⁻ʲ zⱼ ∈ Ȟⁿ_G(F, A; ℤ₂)`, for a
trivial action on `F`; it is zero for `l > n`. -/
def trivialCoord (l n : ℕ) : HG 2 G A n →ₗ[ZMod 2] PairGroup (ZMod 2) F A l :=
  haveI := continuousConstSMul_of_trivial hF
  coord W hG (smul_subset_of_trivial hF A) (fun i => (fromBase 2 A hF i).hom)
    (toCech_fromBase hF) l n

/-- The components of `tᵃ x`, `x ∈ Ȟˢ(F, A; ℤ₂)`. -/
theorem trivialCoord_act {a s n : ℕ} (h : a + s = n) (x : PairGroup (ZMod 2) F A s) :
    (∀ l, l ≠ s → trivialCoord W hG hF l n
      (act Set.univ A (trivialCoeff G (Fp.{u} 2)) h (W.w a) ((fromBase 2 A hF s).hom x)) = 0) ∧
    trivialCoord W hG hF s n
      (act Set.univ A (trivialCoeff G (Fp.{u} 2)) h (W.w a) ((fromBase 2 A hF s).hom x)) = x := by
  have := continuousConstSMul_of_trivial hF
  have h1 := fun l => coord_wAct_lift W hG (smul_subset_of_trivial hF A)
    (fun i => (fromBase 2 A hF i).hom) (toCech_fromBase hF) (n := l) (by omega : s ≤ n) x
  simp only [wAct_eq W h] at h1
  exact ⟨fun l hl => (h1 l).1 hl.symm, (h1 s).2 rfl⟩

/-- Classes with the same components are equal. -/
theorem ext_trivialCoord {n : ℕ} {z z' : HG 2 G A n}
    (h : ∀ l ≤ n, trivialCoord W hG hF l n z = trivialCoord W hG hF l n z') : z = z' := by
  have := continuousConstSMul_of_trivial hF
  have h1 := sum_wAct_coord W hG (smul_subset_of_trivial hF A)
    (fun i => (fromBase 2 A hF i).hom) (toCech_fromBase hF) n
  rw [← h1 z, ← h1 z']
  exact Finset.sum_congr rfl fun i hi => congrArg _ (congrArg _
    (h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))

theorem trivialCoord_of_lt {l n : ℕ} (h : n < l) (z : HG 2 G A n) :
    trivialCoord W hG hF l n z = 0 := by
  rw [trivialCoord, coord, dite_eq_right (by omega), LinearMap.zero_apply]

/-- The products with the classes of `BG` do not change the components. -/
theorem trivialCoord_wAct {l n m : ℕ} (h : n ≤ m) (z : HG 2 G A n) :
    trivialCoord W hG hF l m (wAct W m n z) =
      if l ≤ n then trivialCoord W hG hF l n z else 0 := by
  have := continuousConstSMul_of_trivial hF
  split_ifs with hl
  · rw [wAct_eq W (Nat.sub_add_cancel h)]
    exact (coord_act W hG _ _ _ _ hl z).trans (by rw [wSign_eq_one (Or.inl rfl), one_smul]; rfl)
  · exact coord_wAct_of_lt W hG _ _ _ (not_le.1 hl) z

/-- The components of `Sqᵏ (tᵃ x)`, `x ∈ Ȟʲ(F, A; ℤ₂)`: the component of degree `i + j` is
`C(a, k - i) Sqⁱ x` for `i ≤ k`, and the other components are zero. -/
theorem trivialCoord_sq_act {a j n k m : ℕ} (h : a + j = n) (hm : k + n = m)
    (x : PairGroup (ZMod 2) F A j) :
    (∀ l, (∀ i ≤ k, l ≠ i + j) → trivialCoord W hG hF l m ((sq Set.univ A k n m hm).hom
      (act Set.univ A (twoCoeff.{u} G) h (W.w a) ((fromBase 2 A hF j).hom x))) = 0) ∧
    ∀ i ≤ k, trivialCoord W hG hF (i + j) m ((sq Set.univ A k n m hm).hom
      (act Set.univ A (twoCoeff.{u} G) h (W.w a) ((fromBase 2 A hF j).hom x))) =
        (a.choose (k - i) : ZMod 2) • (Cech.sq A i j (i + j) rfl).hom x := by
  have e : (sq Set.univ A k n m hm).hom
      (act Set.univ A (twoCoeff.{u} G) h (W.w a) ((fromBase 2 A hF j).hom x)) =
      ∑ i : Fin (k + 1), (a.choose i : ZMod 2) •
        act Set.univ A (twoCoeff.{u} G) (show (i + a) + ((k - i) + j) = m by omega)
          (W.w (i + a)) ((fromBase 2 A hF (k - i + j)).hom
            ((Cech.sq A (k - i) j (k - i + j) rfl).hom x)) := by
    rw [sq_act h hm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq_classifying, map_smul, LinearMap.smul_apply, fromBase_sq_apply]
  rw [e]
  refine ⟨fun l hl => ?_, fun i hi => ?_⟩
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, (trivialCoord_act W hG hF _ _).1 l (hl _ (Nat.sub_le _ _)), smul_zero]
  · obtain ⟨i', rfl⟩ : ∃ i', i' + i = k := ⟨k - i, by omega⟩
    rw [map_sum, Finset.sum_eq_single (⟨i', by omega⟩ : Fin (i' + i + 1))]
    · have key : ∀ (i₁ : ℕ) (h₁ : i₁ = i) (h₂ : i' + a + (i₁ + j) = m),
          trivialCoord W hG hF (i + j) m (act Set.univ A (twoCoeff.{u} G) h₂ (W.w (i' + a))
            ((fromBase 2 A hF (i₁ + j)).hom ((Cech.sq A i₁ j (i₁ + j) rfl).hom x))) =
          (Cech.sq A i j (i + j) rfl).hom x := by
        rintro _ rfl h₂
        exact (trivialCoord_act W hG hF h₂ _).2
      rw [map_smul, key _ (Nat.add_sub_cancel_left _ _), Nat.add_sub_cancel]
    · intro i₂ _ hne
      have hne' : (i₂ : ℕ) ≠ i' := fun h => hne (Fin.ext h)
      have := i₂.2
      rw [map_smul, (trivialCoord_act W hG hF _ _).1 _ (by omega), smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- **The components of a Steenrod square**: for `z ∈ Ȟⁿ_G(F, A; ℤ₂)` the component of degree `l` of
`Sqᵏ z` is `∑ᵢ C(n - (l - i), k - i) Sqⁱ z_{l-i}`, the sum over `i ≤ k`, `i ≤ l`. -/
theorem trivialCoord_sq {k n m : ℕ} (hm : k + n = m) (l : ℕ) (z : HG 2 G A n) :
    trivialCoord W hG hF l m ((sq Set.univ A k n m hm).hom z) = ∑ i ∈ Finset.range (k + 1),
      if h : i ≤ l then ((n - (l - i)).choose (k - i) : ZMod 2) •
        (Cech.sq A i (l - i) l (Nat.add_sub_of_le h)).hom (trivialCoord W hG hF (l - i) n z)
      else 0 := by
  -- both sides are linear
  let R : HG 2 G A n →ₗ[ZMod 2] PairGroup (ZMod 2) F A l := ∑ i ∈ Finset.range (k + 1),
      if h : i ≤ l then ((n - (l - i)).choose (k - i) : ZMod 2) •
        (Cech.sq A i (l - i) l (Nat.add_sub_of_le h)).hom ∘ₗ trivialCoord W hG hF (l - i) n
      else 0
  have hR : ∀ z, R z = ∑ i ∈ Finset.range (k + 1),
      if h : i ≤ l then ((n - (l - i)).choose (k - i) : ZMod 2) •
        (Cech.sq A i (l - i) l (Nat.add_sub_of_le h)).hom (trivialCoord W hG hF (l - i) n z)
      else 0 := fun z => by
    refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    split_ifs <;> rfl
  rw [← hR]
  obtain ⟨x, rfl⟩ := exists_sum_fromBase hF hG W z
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [wAct_eq W (Nat.sub_add_cancel hj), hR]
  obtain ⟨h₀, h₁⟩ := trivialCoord_act W hG hF (Nat.sub_add_cancel hj) (x j)
  obtain ⟨h₂, h₃⟩ := trivialCoord_sq_act W hG hF (Nat.sub_add_cancel hj) hm (x j)
  by_cases hl : ∃ i ≤ k, l = i + j
  · obtain ⟨i, hi, rfl⟩ := hl
    refine (h₃ i hi).trans (Eq.symm ?_)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 (by omega)) fun i' hi' hne => ?_,
      dite_eq_left (Nat.le_add_right i j)]
    · have key : ∀ (j' : ℕ) (hj' : j' = j) (h' : i + j' = i + j),
          ((n - j').choose (k - i) : ZMod 2) • (Cech.sq A i j' (i + j) h').hom
            (trivialCoord W hG hF j' n (act Set.univ A (trivialCoeff G (Fp.{u} 2))
              (Nat.sub_add_cancel hj) (W.w (n - j)) ((fromBase 2 A hF j).hom (x j)))) =
          ((n - j).choose (k - i) : ZMod 2) • (Cech.sq A i j (i + j) rfl).hom (x j) := by
        intro j' hj' h'
        subst hj'
        rw [h₁]
      exact key _ (Nat.add_sub_cancel_left i j) _
    · split_ifs with h
      · rw [h₀ _ (by omega), map_zero, smul_zero]
      · rfl
  · push Not at hl
    refine (h₂ l hl).trans (Eq.symm (Finset.sum_eq_zero fun i hi => ?_))
    have hi := Finset.mem_range.1 hi
    split_ifs with h
    · rw [h₀ _ fun h' => hl i (by omega) (by omega), map_zero, smul_zero]
    · rfl

/-- For `A = ∅` the components are those of the homomorphism `t ↦ 1`. -/
theorem trivialCoord_eq_dehomogenize (l n : ℕ) (z : BorelGroup 2 G F n) :
    trivialCoord W hG hF l n z = dehomogenize W hG hF (DirectSum.of (BorelGroup 2 G F) n z) l := by
  obtain ⟨x, rfl⟩ := (trivialEquiv W hG hF ∅ n).surjective z
  rw [dehomogenize_of_trivialEquiv, sum_of_apply, trivialEquiv_apply, map_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (⟨l, h⟩ : Fin (n + 1)) (Finset.mem_univ _) fun i _ hi => ?_]
    · exact (trivialCoord_act W hG hF (Nat.sub_add_cancel (by omega)) _).2
    · exact (trivialCoord_act W hG hF (Nat.sub_add_cancel (by omega)) _).1 l
        fun h => hi (Fin.ext h.symm)
  · exact Finset.sum_eq_zero fun i _ =>
      (trivialCoord_act W hG hF (Nat.sub_add_cancel (by omega)) _).1 l (by omega)

end Trivial

attribute [local instance] fixedAction

section Fixed

variable {G : Type} [Group G] (W : ClassifyingGenerators.{u} 2 G) (hG : Nat.card G = 2)
  {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] {A : Set X}

/-- The restriction `j^* : Ȟⁿ_G(X, A; ℤ₂) → Ȟⁿ_G(F, A ∩ F; ℤ₂)` to the fixed point set `F`. -/
def restrictFixed (n : ℕ) : HG 2 G A n →ₗ[ZMod 2]
    HG 2 G (Subtype.val ⁻¹' A : Set (MulAction.fixedPoints G X)) n :=
  pairPull continuous_subtype_val val_smul_fixed (subset_refl _) n

/-- **The component `zₗ ∈ Ȟˡ(F, A ∩ F; ℤ₂)` of the restriction** `j^*(z) = ∑ⱼ tⁿ⁻ʲ zⱼ` of a class
`z ∈ Ȟⁿ_G(X, A; ℤ₂)` to the fixed point set `F`. -/
def fixedCoord (l n : ℕ) : HG 2 G A n →ₗ[ZMod 2]
    PairGroup (ZMod 2) (MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) l :=
  trivialCoord W hG fixedAction_smul l n ∘ₗ restrictFixed n

theorem fixedCoord_of_lt {l n : ℕ} (h : n < l) (z : HG 2 G A n) : fixedCoord W hG l n z = 0 :=
  trivialCoord_of_lt W hG _ h _

/-- The products with the classes of `BG` do not change the components. -/
theorem fixedCoord_wAct {l n m : ℕ} (h : n ≤ m) (z : HG 2 G A n) :
    fixedCoord W hG l m (wAct W m n z) = fixedCoord W hG l n z := by
  have e : restrictFixed m (wAct W m n z) = wAct W m n (restrictFixed n z) := by
    rw [wAct_eq W (Nat.sub_add_cancel h), wAct_eq W (Nat.sub_add_cancel h)]
    exact pairPull_act continuous_subtype_val val_smul_fixed (subset_refl _) _ _ z
  refine (congrArg _ e).trans ((trivialCoord_wAct W hG _ h _).trans ?_)
  split_ifs with hl
  · rfl
  · exact (fixedCoord_of_lt W hG (not_le.1 hl) z).symm

/-- **The components of the restriction of a Steenrod square to the fixed point set**: for
`z ∈ Ȟⁿ_G(X, A; ℤ₂)` the component of degree `l` of `Sqᵏ z` is
`∑ᵢ C(n - (l - i), k - i) Sqⁱ z_{l-i}`, the sum over `i ≤ k`, `i ≤ l`. -/
theorem fixedCoord_sq {k n m : ℕ} (hm : k + n = m) (l : ℕ) (z : HG 2 G A n) :
    fixedCoord W hG l m ((sq Set.univ A k n m hm).hom z) = ∑ i ∈ Finset.range (k + 1),
      if h : i ≤ l then ((n - (l - i)).choose (k - i) : ZMod 2) •
        (Cech.sq _ i (l - i) l (Nat.add_sub_of_le h)).hom (fixedCoord W hG (l - i) n z)
      else 0 :=
  (congrArg _ (cohomologyInMap_sq (α := MonoidHom.id G) continuous_subtype_val val_smul_fixed
    (Set.subset_univ _) (subset_refl _) k n m hm z)).trans
      (trivialCoord_sq W hG fixedAction_smul hm l (restrictFixed n z))

/-- The components of `Sqⁱ α` if `α` has components in the degrees `q` and `q + r`, `r > 0`, only:
they are `C(n - q, i) α_q` and `C(n - q - r, i) α_{q+r} + C(n - q, i - r) Sqʳ α_q`. -/
theorem fixedCoord_sq_of_two {n q r : ℕ} (hr0 : 0 < r) {α : HG 2 G A n}
    (hz : ∀ l, l ≠ q → l ≠ q + r → fixedCoord W hG l n α = 0) (i : ℕ) :
    fixedCoord W hG q (n + i) ((sq Set.univ A i n (n + i) (Nat.add_comm i n)).hom α) =
        ((n - q).choose i : ZMod 2) • fixedCoord W hG q n α ∧
      fixedCoord W hG (q + r) (n + i) ((sq Set.univ A i n (n + i) (Nat.add_comm i n)).hom α) =
        ((n - (q + r)).choose i : ZMod 2) • fixedCoord W hG (q + r) n α +
          if r ≤ i then ((n - q).choose (i - r) : ZMod 2) •
            (Cech.sq _ r q (q + r) (Nat.add_comm r q)).hom (fixedCoord W hG q n α) else 0 := by
  have h0 : ∀ l (x : PairGroup (ZMod 2) (MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) l),
      (Cech.sq _ 0 l l (Nat.zero_add l)).hom x = x := fun l =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Cech.sq_zero l))
  constructor
  · rw [fixedCoord_sq, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.succ_pos i))
      fun j _ hj => ?_]
    · rw [dite_eq_left (Nat.zero_le q)]
      exact congrArg _ (h0 q _)
    · split_ifs with h
      · rw [hz (q - j) (by omega) (by omega), map_zero, smul_zero]
      · rfl
  · rw [fixedCoord_sq, Finset.sum_range_succ']
    refine (add_comm _ _).trans ?_
    refine congrArg₂ _ ((dite_eq_left (Nat.zero_le _)).trans (congrArg _ (h0 (q + r) _))) ?_
    have key : ∀ (q' : ℕ) (hq : q' = q) (h : r + q' = q + r),
        ((n - q').choose (i - r) : ZMod 2) • (Cech.sq _ r q' (q + r) h).hom
          (fixedCoord W hG q' n α) = ((n - q).choose (i - r) : ZMod 2) •
            (Cech.sq _ r q (q + r) (Nat.add_comm r q)).hom (fixedCoord W hG q n α) := by
      rintro _ rfl _
      rfl
    have hj : ∀ j, j + 1 ≠ r → (if h : j + 1 ≤ q + r then
        ((n - (q + r - (j + 1))).choose (i - (j + 1)) : ZMod 2) •
          (Cech.sq _ (j + 1) (q + r - (j + 1)) (q + r) (Nat.add_sub_of_le h)).hom
            (fixedCoord W hG (q + r - (j + 1)) n α) else 0) = 0 := fun j hj => by
      split_ifs with h
      · rw [hz _ (by omega) (by omega), map_zero, smul_zero]
      · rfl
    obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    split_ifs with hri
    · rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.2 hri) fun j _ h => hj j (by omega),
        dite_eq_left (by omega)]
      exact key _ (by omega) _
    · exact Finset.sum_eq_zero fun j h => hj j (by have := Finset.mem_range.1 h; omega)

/-- For `A = ∅` the components are those of the restriction to the fixed point set with `t = 1`. -/
theorem fixedCoord_eq_fixedEval (l n : ℕ) (z : BorelGroup 2 G X n) :
    fixedCoord W hG l n z = fixedEval W hG X (DirectSum.of (BorelGroup 2 G X) n z) l := by
  rw [fixedEval_of]
  exact trivialCoord_eq_dehomogenize W hG fixedAction_smul l n _

variable [ContinuousConstSMul G X] [ParacompactSpace X] (hX : Finitistic X)
  (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A) {N : ℕ}
  (hN : ∀ i > N, Subsingleton (PairGroup (ZMod 2) X A i))

include hX hA hA' hN in
/-- **The components determine a class**, if the pair `(X, A)` is totally nonhomologous to zero. -/
theorem ext_fixedCoord (hT : TotallyNonhomologous (G := G) 2 A) {n : ℕ} {z z' : HG 2 G A n}
    (h : ∀ l, fixedCoord W hG l n z = fixedCoord W hG l n z') : z = z' := by
  have h₁ : wAct W (n + N + 1) n z = wAct W (n + N + 1) n z' := by
    refine (bijective_pairPull_fixed hG hX hA hA' hN (n + N + 1) (by omega)).1
      (ext_trivialCoord W hG fixedAction_smul fun l _ => ?_)
    exact (fixedCoord_wAct W hG (by omega) z).trans
      ((h l).trans (fixedCoord_wAct W hG (by omega) z').symm)
  choose l hl using fun i => exists_section (hT i)
  rw [← sum_wAct_coord W hG hA' l hl n z, ← sum_wAct_coord W hG hA' l hl n z']
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h₂ := coord_act W hG hA' l hl (by omega : (N + 1) + n = n + N + 1) hi'
  simp only [wSign_eq_one (Or.inl rfl), one_smul] at h₂
  rw [← h₂ z, ← h₂ z', ← wAct_eq W, ← wAct_eq W, h₁]

include hX hA hA' hN in
/-- **Every family of components is that of a class** of the degree `N + 1`, where the cohomology of
`(X, A)` is zero above the degree `N`. -/
theorem exists_fixedCoord_eq
    (y : ∀ l, PairGroup (ZMod 2) (MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) l) :
    ∃ z : HG 2 G A (N + 1), ∀ l, fixedCoord W hG l (N + 1) z = y l := by
  have hV := subsingleton_fixed_of_large 2 hG A hA hA' hX N hN
  obtain ⟨z, hz⟩ := (bijective_pairPull_fixed hG hX hA hA' hN (N + 1) (Nat.lt_succ_self N)).2
    (∑ i ∈ Finset.range (N + 1 + 1), wAct W (N + 1) i
      ((fromBase (G := G) 2 (Subtype.val ⁻¹' A) fixedAction_smul i).hom (y i)))
  refine ⟨z, fun l => (congrArg (trivialCoord W hG fixedAction_smul l (N + 1)) hz).trans ?_⟩
  by_cases hl : l ≤ N
  · rw [map_sum, Finset.sum_eq_single_of_mem l (Finset.mem_range.2 (by omega)) fun i hi hne => ?_]
    · rw [wAct_eq W (Nat.sub_add_cancel (by omega))]
      exact (trivialCoord_act W hG fixedAction_smul _ _).2
    · have := Finset.mem_range.1 hi
      rw [wAct_eq W (Nat.sub_add_cancel (by omega))]
      exact (trivialCoord_act W hG fixedAction_smul _ _).1 l hne.symm
  · have := hV l (not_le.1 hl)
    exact Subsingleton.elim _ _

end Fixed

end TopComb.CechBorel
