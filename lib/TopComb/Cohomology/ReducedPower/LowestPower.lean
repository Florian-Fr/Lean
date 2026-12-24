module

public import TopComb.Cohomology.ReducedPower.Operations
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-!
# The lowest power operation

In cohomology the power operation from degree `k` to degree `k` is the multiplication by a nonzero
element of `ZMod p`, and the operations to lower degrees vanish.

* `ReducedPower.power_mem_cob_of_lt`: the operations to degrees `m < k`.
* `ReducedPower.exists_power_self`: the operation to degree `k`.

The resolving family is made zero in the degrees below `k`, one degree after the other. If the
operation to degree `k` were zero in cohomology, this could be continued to the top degree, and the
power `c ↦ cᵖ` would be a coboundary.
-/

noncomputable section

open Finset

namespace TopComb.ReducedPower

variable {p : ℕ} [Fact p.Prime]

instance finite_cell (k m : ℕ) : Finite (Cell k m) :=
  Finite.of_injective (fun f : Cell k m => (f : Fin (k + 1) → Fin (m + 1)))
    DFunLike.coe_injective

theorem norm_eq_zero_of_step {M : CosimplicialModule (ZMod p)} (R : CyclicAction p M) (j : ℕ)
    {m : ℕ} {x : M.obj m} (h : (R.step j).app m x = 0) : R.norm.app m x = 0 := by
  by_cases hj : Even j
  · rwa [CyclicAction.step_of_even hj] at h
  · rw [CyclicAction.step_of_odd hj, CyclicAction.diff_apply, sub_eq_zero] at h
    have h' : ∀ a : ZMod p, (R.act a).app m x = x := by
      have key : ∀ i : ℕ, (R.act (i : ZMod p)).app m x = x := by
        intro i
        induction i with
        | zero => rw [Nat.cast_zero, R.act_zero]
        | succ i ih => rw [Nat.cast_succ, R.act_add, h, ih]
      intro a
      rw [← ZMod.natCast_zmod_val a, key]
    rw [CyclicAction.norm_apply, sum_congr rfl fun a _ => h' a, sum_const, card_univ, ZMod.card,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

/-- **The diagonal of an operation annihilated by the resolution is linear.** -/
theorem exists_linear_diag {V : SimplicialModule (ZMod p)} (j : ℕ) {m : ℕ}
    (φ : (multi V (CosimplicialModule.unit (ZMod p)) (ZMod p)).obj m)
    (h : ((rotation p V _).step j).app m φ = 0) :
    ∃ l : V.obj m →ₗ[ZMod p] ZMod p, ∀ c, l c = φ fun _ => c := by
  obtain ⟨S, s, hS⟩ := exists_diag_add_eq (p := p) (V := V)
    (M := CosimplicialModule.unit (ZMod p))
  have hadd : ∀ x y : V.obj m, (φ fun _ => x + y : ZMod p) = (φ fun _ => x) + φ fun _ => y := by
    intro x y
    have e := congrFun (hS φ) (x, y)
    rw [norm_eq_zero_of_step _ j h] at e
    refine e.trans (add_eq_left.2 ?_)
    rw [Finset.sum_apply]
    exact sum_eq_zero fun t _ => rfl
  exact ⟨(AddMonoidHom.mk' (fun c => (φ fun _ => c : ZMod p)) hadd).toZModLinearMap p,
    fun c => rfl⟩

/-- The power of a linear form as a multilinear operation. -/
def linearPower {V : SimplicialModule (ZMod p)} {m : ℕ} (η : V.obj m →ₗ[ZMod p] ZMod p) :
    (multi V (CosimplicialModule.unit (ZMod p)) (ZMod p)).obj m :=
  (MultilinearMap.mkPiAlgebra (ZMod p) (ZMod p) (ZMod p)).compLinearMap fun _ => η

theorem act_linearPower {V : SimplicialModule (ZMod p)} {m : ℕ} (η : V.obj m →ₗ[ZMod p] ZMod p)
    (a : ZMod p) : ((rotation p V _).act a).app m (linearPower η) = linearPower η :=
  MultilinearMap.ext fun _ => Fintype.prod_equiv (Equiv.addRight a) _ _ fun _ => rfl

theorem step_linearPower {V : SimplicialModule (ZMod p)} {m : ℕ} (η : V.obj m →ₗ[ZMod p] ZMod p)
    (j : ℕ) : ((rotation p V _).step j).app m (linearPower η) = 0 := by
  by_cases hj : Even j
  · rw [CyclicAction.step_of_even hj, CyclicAction.norm_apply,
      sum_congr rfl fun a _ => act_linearPower η a, sum_const, card_univ, ZMod.card,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  · rw [CyclicAction.step_of_odd hj, CyclicAction.diff_apply, act_linearPower, sub_self]

theorem diag_linearPower {V : SimplicialModule (ZMod p)} {m : ℕ} (η : V.obj m →ₗ[ZMod p] ZMod p) :
    (diag V _ (ZMod p)).app m (linearPower η) = fun c => (η c : ZMod p) := by
  funext c
  change ∏ _i : ZMod p, η c = η c
  rw [prod_const, card_univ, ZMod.card, ZMod.pow_card]

/-- The linear maps among all functions. -/
def toFunctions (V : SimplicialModule (ZMod p)) (M : CosimplicialModule (ZMod p)) :
    CosimplicialModule.Hom (hom V M) (functions V M) where
  app _ := { toFun := fun φ c => φ c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  naturality _ _ := rfl

/-- **One step of the reduction**: if the lowest term of a resolving family restricts to a
coboundary of linear operations on the diagonal, it can be made zero. -/
theorem exists_clear {k m : ℕ} {A : ∀ i, (Operations p k).obj i}
    (hA : (operationRotation p k).IsResolving A) (h₀ : ∀ i < m, A i = 0)
    (hs : ((operationRotation p k).step (m + 1)).app m (A m) = 0)
    {l : (hom (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p))).obj m}
    (hl : ∀ c, (l : (cocycles (ZMod p) k).obj m →ₗ[ZMod p] ZMod p) c = A m fun _ => c)
    (hc : l ∈ (hom (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p))).cob m) :
    ∃ B : ∀ i, (Operations p k).obj i, (operationRotation p k).IsResolving B ∧
      (∀ i < m + 1, B i = 0) ∧ (∀ i, m + 1 < i → B i = A i) ∧
      ∀ i, (diag _ _ _).app i (B i) - (diag _ _ _).app i (A i) ∈ (Functions p k).cob i := by
  classical
  -- a coboundary `ξ` with the same diagonal
  obtain ⟨ξ, hξ, hξs, hξd⟩ : ∃ ξ : (Operations p k).obj m, ξ ∈ (Operations p k).cob m ∧
      ((operationRotation p k).step (m + 1)).app m ξ = 0 ∧
        (diag _ _ _).app m ξ = (diag _ _ _).app m (A m) := by
    have hA' : (diag _ _ _).app m (A m) = (toFunctions _ _).app m l :=
      funext fun c => (hl c).symm
    cases m with
    | zero =>
      refine ⟨0, Submodule.zero_mem _, map_zero _, ?_⟩
      rw [hA', (CosimplicialModule.mem_cob_zero _).1 hc, map_zero, map_zero]
    | succ m =>
      obtain ⟨η, rfl⟩ := (CosimplicialModule.mem_cob_succ _).1 hc
      refine ⟨(Operations p k).d m (linearPower η), CosimplicialModule.d_mem_cob _ _, ?_, ?_⟩
      · rw [CosimplicialModule.Hom.app_d, step_linearPower, map_zero]
      · rw [hA', CosimplicialModule.Hom.app_d, CosimplicialModule.Hom.app_d, diag_linearPower]
        rfl
  obtain ⟨b, hb⟩ := exists_eq_step (m + 1) (A m - ξ) (by rw [map_sub, hs, hξs, sub_zero])
    (by rw [map_sub, hξd, sub_self])
  rw [show (rotation p (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p))).step (m + 1 + 1) =
    (operationRotation p k).step m from CyclicAction.step_add_two m] at hb
  refine ⟨Function.update (Function.update A m 0) (m + 1) (A (m + 1) - (Operations p k).d m b),
    ?_, ?_, ?_, ?_⟩
  · intro i
    rcases lt_trichotomy i m with hi | rfl | hi
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h₀ i hi, map_zero,
        Function.update_of_ne (by omega)]
      by_cases hi' : i + 1 = m
      · subst hi'
        rw [Function.update_self, map_zero]
      · rw [Function.update_of_ne hi', h₀ (i + 1) (by omega), map_zero]
    · rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self, map_zero,
        map_sub, ← hA i, CosimplicialModule.Hom.app_d, ← hb, map_sub,
        CosimplicialModule.d_eq_zero_of_mem_cob _ hξ, sub_zero, sub_self]
    · rw [Function.update_of_ne (show i + 1 ≠ m + 1 by omega),
        Function.update_of_ne (show i + 1 ≠ m by omega)]
      by_cases hi' : i = m + 1
      · subst hi'
        rw [Function.update_self, map_sub, CosimplicialModule.d_d, sub_zero, hA]
      · rw [Function.update_of_ne hi', Function.update_of_ne (by omega), hA]
  · intro i hi
    rw [Function.update_of_ne (by omega)]
    by_cases hi' : i = m
    · subst hi'
      rw [Function.update_self]
    · rw [Function.update_of_ne hi', h₀ i (by omega)]
  · intro i hi
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · intro i
    by_cases hi : i = m + 1
    · subst hi
      rw [Function.update_self, ← map_sub, sub_sub_cancel_left, map_neg]
      exact Submodule.neg_mem _ (CosimplicialModule.Hom.app_mem_cob _
        (CosimplicialModule.d_mem_cob _ _))
    · rw [Function.update_of_ne hi]
      by_cases hi' : i = m
      · subst hi'
        rw [Function.update_self, map_zero, zero_sub, ← hξd]
        exact Submodule.neg_mem _ (CosimplicialModule.Hom.app_mem_cob _ hξ)
      · rw [Function.update_of_ne hi', sub_self]
        exact Submodule.zero_mem _

theorem concentrated_linear (k : ℕ) :
    (hom (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p))).Concentrated k :=
  concentrated_hom_cocycles CosimplicialModule.concentrated_unit k

/-- The lowest term of a resolving family that vanishes below degree `m` restricts to a cocycle of
linear operations on the diagonal. -/
theorem exists_lowest {k m : ℕ} (hk : 0 < k) {A : ∀ i, (Operations p k).obj i}
    (hA : (operationRotation p k).IsResolving A) (h₀ : ∀ i < m, A i = 0) :
    ((operationRotation p k).step (m + 1)).app m (A m) = 0 ∧
      ∃ l : (hom (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p))).obj m,
        (∀ c, (l : (cocycles (ZMod p) k).obj m →ₗ[ZMod p] ZMod p) c = A m fun _ => c) ∧
          (hom (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p))).d m l = 0 := by
  have hs : ((operationRotation p k).step (m + 1)).app m (A m) = 0 := by
    cases m with
    | zero =>
      rw [CyclicAction.step_of_odd (by decide)]
      exact hA.diff_zero ((concentrated_operations k).exactAt 0
        (Nat.mul_pos (Fact.out (p := p.Prime)).pos hk).ne)
    | succ m =>
      have h := hA m
      rw [h₀ m (Nat.lt_succ_self m), map_zero] at h
      rw [CyclicAction.step_add_two, ← h]
  refine ⟨hs, ?_⟩
  obtain ⟨l, hl⟩ := exists_linear_diag (m + 1) (A m) hs
  refine ⟨l, hl, LinearMap.ext fun c => ?_⟩
  have e : (toFunctions _ _).app m l = (diag _ _ _).app m (A m) := funext hl
  have h := congrArg ((Functions p k).d m) e
  rw [← CosimplicialModule.Hom.app_d, ← CosimplicialModule.Hom.app_d, hA m,
    diag_step (ZMod.natCast_self p)] at h
  exact congrFun h c

/-- **The reduction**: the resolving family can be made zero below degree `m` if the linear
operations have no cohomology below degree `m`, or if the operation to degree `k` vanishes. -/
theorem exists_reduced {k : ℕ} (hk : Even k) (h₀ : 0 < k) (m : ℕ)
    (hm : m ≤ k ∨ power p k k ∈ (Functions p k).cob k ∧
      ∀ l : (hom (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p))).obj k,
        (hom (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p))).d k l = 0 →
          (toFunctions _ _).app k l ∈ (Functions p k).cob k →
            l ∈ (hom (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p))).cob k) :
    ∃ A : ∀ i, (Operations p k).obj i, (operationRotation p k).IsResolving A ∧
      (∀ i < m, A i = 0) ∧
      ∀ i, (diag _ _ _).app i (A i) - power p k i ∈ (Functions p k).cob i := by
  induction m with
  | zero =>
    exact ⟨powerFamily p k, (isPowerFamily hk).resolving, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i => by rw [power, sub_self]; exact Submodule.zero_mem _⟩
  | succ m ih =>
    obtain ⟨A, h₁, h₂, h₃⟩ := ih (hm.imp (fun h => by omega) id)
    obtain ⟨hs, l, hl, hld⟩ := exists_lowest h₀ h₁ h₂
    have hc : l ∈ (hom (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p))).cob m := by
      by_cases hmk : m = k
      · subst hmk
        obtain ⟨h, h'⟩ := hm.resolve_left (by omega)
        refine h' l hld ?_
        have e : (toFunctions _ _).app m l = (diag _ _ _).app m (A m) := funext hl
        rw [e]
        have := Submodule.add_mem _ (h₃ m) h
        rwa [sub_add_cancel] at this
      · exact (concentrated_linear k).exactAt m hmk l hld
    obtain ⟨B, hB₁, hB₂, -, hB₃⟩ := exists_clear h₁ h₂ hs hl hc
    refine ⟨B, hB₁, hB₂, fun i => ?_⟩
    have := Submodule.add_mem _ (hB₃ i) (h₃ i)
    rwa [sub_add_sub_cancel] at this

/-- **The power operations to degrees below `k` vanish in cohomology.** -/
theorem power_mem_cob_of_lt {k m : ℕ} (hm : m < k) : power p k m ∈ (Functions p k).cob m := by
  by_cases hk : Even k
  · obtain ⟨A, -, h₂, h₃⟩ := exists_reduced (p := p) hk (by omega) k (Or.inl le_rfl)
    have := h₃ m
    rw [h₂ m hm, map_zero, zero_sub] at this
    exact (Submodule.neg_mem_iff _).1 this
  · rw [power_of_odd hk]
    exact Submodule.zero_mem _

variable (p) in
/-- **The tautological function** `c ↦ c` on the cocycles of degree `k`. -/
def tautological (k : ℕ) : (hom (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p))).obj k :=
  LinearMap.proj (OrderHom.id : Cell k k) ∘ₗ (LinearMap.ker (cochainD (ZMod p) k k)).subtype

omit [Fact p.Prime] in
theorem d_tautological (k : ℕ) :
    (hom (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p))).d k (tautological p k) = 0 :=
  LinearMap.ext fun c => (hom_d_apply (V := cocycles (ZMod p) k)
    (M := CosimplicialModule.unit (ZMod p)) (tautological p k) c).trans
      (cocycles_sum c OrderHom.id)

theorem tautological_notMem_cob (j : ℕ) :
    (toFunctions _ _).app _ (tautological p (j * 2)) ∉ (Functions p (j * 2)).cob (j * 2) := by
  intro h
  refine one_ne_zero (α := ZMod p) (Eq.trans ?_ (detect_eq_zero (ZMod.natCast_self p)
    (carryPower (ZMod p) p j) (N := j) (by ring) h))
  exact (sum_isPowerOn (N := j) (p := p) (F := ZMod p)
    fun s => isPowerOn_carryPower (n := j * 2) s j).symm

/-- **The power operation from degree `k` to degree `k`** is the multiplication by a nonzero
scalar in cohomology. -/
theorem exists_power_self {k : ℕ} (hk : Even k) : ∃ u : ZMod p, u ≠ 0 ∧
    power p k k - u • (toFunctions _ _).app k (tautological p k) ∈ (Functions p k).cob k := by
  rcases Nat.eq_zero_or_pos k with rfl | h₀
  · refine ⟨1, one_ne_zero, ?_⟩
    have e : power p 0 0 = (toFunctions _ _).app 0 (tautological p 0) := by
      funext c
      refine (power_top (p := p) hk c).trans ?_
      have h : ∀ i, (OrderHom.id : Cell 0 0).comp (seg 0 (i * 0) (p * 0)) = OrderHom.id :=
        fun i => cell_ext fun x => by
          have h₁ := (((OrderHom.id : Cell 0 0).comp (seg 0 (i * 0) (p * 0))) x).2
          have h₂ := ((OrderHom.id : Cell 0 0) x).2
          omega
      rw [cupPower, prod_congr rfl fun i _ => congrArg c.1 (h i), prod_const, card_range,
        ZMod.pow_card]
      rfl
    rw [e, one_smul, sub_self]
    exact Submodule.zero_mem _
  obtain ⟨j, rfl⟩ : ∃ j, k = j * 2 := by
    obtain ⟨j, rfl⟩ := hk
    exact ⟨j, by ring⟩
  -- every linear cocycle is a multiple of the tautological one
  have hlin : ∀ l : (hom (cocycles (ZMod p) (j * 2)) (CosimplicialModule.unit (ZMod p))).obj
      (j * 2), (hom (cocycles (ZMod p) (j * 2)) (CosimplicialModule.unit (ZMod p))).d _ l = 0 →
        ∃ u : ZMod p, l - u • tautological p (j * 2) ∈
          (hom (cocycles (ZMod p) (j * 2)) (CosimplicialModule.unit (ZMod p))).cob (j * 2) := by
    intro l hl
    obtain ⟨a, b, hab, hc⟩ := (concentrated_linear (p := p) (j * 2)).dependent l
      (tautological p (j * 2)) hl (d_tautological _)
    have ha : a ≠ 0 := by
      rintro rfl
      have hb : b ≠ 0 := hab.resolve_left fun h => h rfl
      refine tautological_notMem_cob (p := p) j ?_
      have := (toFunctions _ _).app_mem_cob (Submodule.smul_mem _ b⁻¹ hc)
      rwa [zero_smul, zero_add, smul_smul, inv_mul_cancel₀ hb, one_smul] at this
    refine ⟨-(a⁻¹ * b), ?_⟩
    have := Submodule.smul_mem _ a⁻¹ hc
    rwa [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul, ← sub_neg_eq_add,
      ← neg_smul] at this
  obtain ⟨A, h₁, h₂, h₃⟩ := exists_reduced (p := p) hk h₀ (j * 2) (Or.inl le_rfl)
  obtain ⟨-, l, hl, hld⟩ := exists_lowest h₀ h₁ h₂
  obtain ⟨u, hu⟩ := hlin l hld
  have hmem : power p (j * 2) (j * 2) - u • (toFunctions _ _).app _ (tautological p (j * 2)) ∈
      (Functions p (j * 2)).cob (j * 2) := by
    have e : (toFunctions _ _).app _ l = (diag _ _ _).app _ (A (j * 2)) := funext hl
    have h := (toFunctions _ _).app_mem_cob hu
    rw [map_sub, map_smul, e] at h
    have := Submodule.sub_mem _ h (h₃ (j * 2))
    rwa [sub_sub_sub_cancel_left, ← neg_sub, ← neg_sub (power p (j * 2) (j * 2)),
      neg_sub, neg_sub] at this
  refine ⟨u, ?_, hmem⟩
  rintro rfl
  rw [zero_smul, sub_zero] at hmem
  -- the reduction reaches the top degree
  obtain ⟨B, hB₁, hB₂, hB₃⟩ := exists_reduced (p := p) hk h₀ (p * (j * 2)) (Or.inr ⟨hmem, by
    intro l hl hl'
    obtain ⟨v, hv⟩ := hlin l hl
    by_cases hv₀ : v = 0
    · rwa [hv₀, zero_smul, sub_zero] at hv
    · exfalso
      refine tautological_notMem_cob (p := p) j ?_
      have h := (toFunctions _ _).app_mem_cob hv
      rw [map_sub, map_smul] at h
      have := Submodule.smul_mem _ v⁻¹ (Submodule.sub_mem _ hl' h)
      rwa [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hv₀, one_smul] at this⟩)
  obtain ⟨-, l', hl', hld'⟩ := exists_lowest h₀ hB₁ hB₂
  have hp : j * 2 < p * (j * 2) := by
    have := (Fact.out (p := p.Prime)).two_le
    nlinarith
  have h := (toFunctions _ _).app_mem_cob
    ((concentrated_linear (p := p) (j * 2)).exactAt _ hp.ne' l' hld')
  have e : (toFunctions _ _).app _ l' = (diag _ _ _).app _ (B (p * (j * 2))) := funext hl'
  rw [e] at h
  have h' := Submodule.sub_mem _ h (hB₃ (p * (j * 2)))
  rw [sub_sub_cancel, power, (isPowerFamily hk).top] at h'
  exact diag_topOperation_notMem_cob (F := ZMod p) (ZMod.natCast_self p) j h'

end TopComb.ReducedPower
