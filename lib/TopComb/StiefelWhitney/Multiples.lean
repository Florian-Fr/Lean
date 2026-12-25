module

public import TopComb.StiefelWhitney.Whitney

/-!
# Multiples of a vector bundle

The direct sum `k E` of `k` copies of a vector bundle `E`, given as a family of projections
(`ProjectionBundle.copies`), and its Stiefel–Whitney classes:

* `ProjectionBundle.HasRank.totalSW_copies`: `w(k E) = w(E)^k`;
* `ProjectionBundle.HasRank.sw_copies_line`: `w_i(k L) = C(k, i) w₁(L)ⁱ` for a line bundle `L`.
-/

@[expose] public section

noncomputable section

open Module
open scoped RealInnerProductSpace
open TopComb.Height

namespace TopComb.ProjectionBundle

variable {X Y V W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The operator `(v₁, …, v_k) ↦ (a v₁, …, a v_k)`. -/
def copiesOp (k : ℕ) (a : V →L[ℝ] W) :
    PiLp 2 (fun _ : Fin k => V) →L[ℝ] PiLp 2 (fun _ : Fin k => W) :=
  LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 fun i => a (v i)
      map_add' v w := by ext i; exact map_add a (v i) (w i)
      map_smul' c v := by ext i; exact map_smul a c (v i) }

@[simp] theorem copiesOp_apply (k : ℕ) (a : V →L[ℝ] W) (v : PiLp 2 (fun _ : Fin k => V))
    (i : Fin k) : copiesOp k a v i = a (v i) := rfl

theorem continuous_copiesOp (k : ℕ) (a : C(X, V →L[ℝ] W)) :
    Continuous fun x => copiesOp k (a x) :=
  continuous_clm_apply.2 fun _ => (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => a.continuous.clm_apply continuous_const)

/-- The direct sum of `k` copies of a bundle. -/
def copies (E : ProjectionBundle X V) (k : ℕ) :
    ProjectionBundle X (PiLp 2 (fun _ : Fin k => V)) where
  pr := ⟨fun x => copiesOp k (E.pr x), continuous_copiesOp k E.pr⟩
  idem x v := by ext i; exact E.idem x (v i)
  symm x v w := by
    change ⟪copiesOp k (E.pr x) v, w⟫ = ⟪v, copiesOp k (E.pr x) w⟫
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => E.symm x (v i) (w i)

variable {E : ProjectionBundle X V} {r : ℕ}

theorem mem_fiber_copies {k : ℕ} {x : X} {v : PiLp 2 (fun _ : Fin k => V)} :
    v ∈ (E.copies k).fiber x ↔ ∀ i, v i ∈ E.fiber x := by
  simp only [mem_fiber]
  exact ⟨fun h i => congrArg (fun w => w i) h, fun h => PiLp.ext h⟩

/-- The fibres of `k E` are the powers of the fibres of `E`. -/
def fiberCopiesEquiv (E : ProjectionBundle X V) (k : ℕ) (x : X) :
    (E.copies k).fiber x ≃ₗ[ℝ] (Fin k → E.fiber x) where
  toFun v i := ⟨v.1 i, mem_fiber_copies.1 v.2 i⟩
  invFun v := ⟨WithLp.toLp 2 fun i => (v i : V), mem_fiber_copies.2 fun i => (v i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem HasRank.copies (hr : E.HasRank r) (k : ℕ) : (E.copies k).HasRank (k * r) := fun x => by
  rw [(E.fiberCopiesEquiv k x).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, hr x]

/-- The sum of `k` copies of a fibrewise injective map. -/
def FiberMap.copies [FiniteDimensional ℝ W] {E' : ProjectionBundle Y W} {g : C(X, Y)}
    (φ : FiberMap g E E') (k : ℕ) : FiberMap g (E.copies k) (E'.copies k) where
  op := ⟨fun x => copiesOp k (φ.op x), continuous_copiesOp k φ.op⟩
  mem x _ hv := mem_fiber_copies.2 fun i => φ.mem x _ (mem_fiber_copies.1 hv i)
  inj x _ hv h := PiLp.ext fun i =>
    φ.inj x _ (mem_fiber_copies.1 hv i) (congrArg (fun w => w i) h)

/-- The isomorphism `(k + 1) E ≅ k E ⊕ E`. -/
def FiberMap.copiesSucc (E : ProjectionBundle X V) (k : ℕ) :
    FiberMap (.id X) (E.copies (k + 1)) ((E.copies k).sum E) where
  op := .const X (LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 (WithLp.toLp 2 fun i : Fin k => v i.castSucc, v (Fin.last k))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl })
  mem _ _ hv := (E.copies k).mem_fiber_sum.2
    ⟨mem_fiber_copies.2 fun i => mem_fiber_copies.1 hv i.castSucc, mem_fiber_copies.1 hv _⟩
  inj _ v _ h := PiLp.ext fun i => by
    induction i using Fin.lastCases with
    | last => exact congrArg WithLp.snd h
    | cast i => exact congrFun (congrArg WithLp.ofLp (congrArg WithLp.fst h)) i

/-- **The total Stiefel–Whitney class of a multiple**, `w(k E) = w(E)^k`. -/
theorem HasRank.totalSW_copies (hr : E.HasRank r) (k : ℕ) :
    (hr.copies k).totalSW = hr.totalSW ^ k := by
  induction k with
  | zero =>
    refine DFinsupp.ext fun n => ?_
    rw [totalSW_apply, pow_zero, ← cls_one]
    cases n with
    | zero => exact (cls_apply_same _ _).symm
    | succ n =>
      rw [sw_eq_zero _ (by omega), cls_apply_ne (by omega)]
  | succ k ih =>
    rw [pow_succ, ← ih, ← totalSW_sum]
    have h : ((E.copies k).sum E).HasRank ((k + 1) * r) := by
      rw [Nat.succ_mul]
      exact (hr.copies k).sum hr
    have h1 : ∀ m (h : ((E.copies k).sum E).HasRank m), m = (k + 1) * r → ∀ n,
        (hr.copies (k + 1)).sw n = h.sw n := by
      rintro _ h rfl n
      exact (hr.copies (k + 1)).sw_eq_of_fiberMap h (.copiesSucc E k) n
    refine DFinsupp.ext fun n => ?_
    rw [totalSW_apply, totalSW_apply]
    exact h1 _ _ (Nat.succ_mul k r).symm n

/-- **The Stiefel–Whitney classes of a multiple of a line bundle**, `w_i(k L) = C(k, i) w₁(L)ⁱ`. -/
theorem HasRank.sw_copies_line (hr : E.HasRank 1) (k i : ℕ) :
    (hr.copies k).sw i = (k.choose i : F) • mono (hr.sw 1) i := by
  have h : hr.totalSW = cls 1 (hr.sw 1) + 1 := by
    rw [totalSW, Finset.sum_range_succ, Finset.sum_range_one, sw_zero, cls_one, add_comm]
  have h1 : ∀ j, (cls 1 (hr.sw 1) ^ j * 1 ^ (k - j) * (k.choose j : HRing X)) =
      cls j ((k.choose j : F) • mono (hr.sw 1) j) := fun j => by
    rw [one_pow, mul_one, ← cls_mono, map_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_comm]
  rw [← totalSW_apply, hr.totalSW_copies, h, add_pow, Finset.sum_congr rfl fun j _ => h1 j,
    DFinsupp.finsetSum_apply]
  by_cases hi : i ≤ k
  · rw [Finset.sum_eq_single i fun j _ hj => cls_apply_ne hj.symm _, cls_apply_same]
    exact fun h => absurd (Finset.mem_range.2 (by omega)) h
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 hi), Nat.cast_zero, zero_smul]
    exact Finset.sum_eq_zero fun j hj => cls_apply_ne (by have := Finset.mem_range.1 hj; omega) _

end TopComb.ProjectionBundle
