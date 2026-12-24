module

public import TopComb.Cohomology.ReducedPower.Detection
public import TopComb.Cohomology.ReducedPower.Rotation

@[expose] public section

/-!
# The power operations on cocycles

Let `p` be a prime number and `k` an even number. The multilinear operation `(c_s) ↦ ∏ₛ c_s` in `p`
cocycles of degree `k` is the term of degree `p k` of a resolving family for the rotation of the
variables. The restrictions of its terms to the diagonal are the natural functions
`ReducedPower.power p k m`, which take cocycles of degree `k` to cocycles of degree `m`. They are
the components of Steenrod's external power, restricted along the diagonal.

* `ReducedPower.d_power`: the values are cocycles.
* `ReducedPower.power_top`: in degree `p k` the value is the cup power `cᵖ`.
* `ReducedPower.power_add_mem_cob`: the operations are additive up to coboundaries of natural
  functions.
* `ReducedPower.power_coboundary_mem_cob`: they take coboundaries to coboundaries.
* `ReducedPower.power_mem_cob_of_not_dvd`: they vanish in cohomology unless `p − 1` divides
  `(p k + 1 − m) / 2`.
-/

noncomputable section

open Finset

namespace TopComb.ReducedPower

/-- Two cocycles in the degree of concentration that are not separated by a natural map agree up to
a coboundary. -/
theorem sub_mem_cob_of_concentrated {F : Type} [Field F] {M N : CosimplicialModule F} {n : ℕ}
    (h : M.Concentrated n) (δ : CosimplicialModule.Hom M N) {x y : M.obj n} (hx : M.d n x = 0)
    (hy : M.d n y = 0) (hδ : ∀ a b : F, δ.app n (a • x + b • y) ∈ N.cob n → a + b = 0) :
    x - y ∈ M.cob n := by
  obtain ⟨a, b, hab, hc⟩ := h.dependent x y hx hy
  have e : b = -a := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hδ a b (δ.app_mem_cob hc)
  subst e
  have ha : a ≠ 0 := by
    rcases hab with h | h
    · exact h
    · exact neg_ne_zero.1 h
  have := (M.cob n).smul_mem a⁻¹ hc
  rwa [neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_smul, inv_mul_cancel₀ ha, one_smul] at this

variable (p : ℕ) [Fact p.Prime]

/-- **The scalar-valued operations** in `p` cocycles of degree `k`. -/
abbrev Operations (k : ℕ) : CosimplicialModule (ZMod p) :=
  multi (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p)) (ZMod p)

/-- **The natural functions** on cocycles of degree `k` with scalar values. -/
abbrev Functions (k : ℕ) : CosimplicialModule (ZMod p) :=
  functions (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p))

variable {p}

theorem concentrated_operations (k : ℕ) : (Operations p k).Concentrated (p * k) :=
  concentrated_multi_cocycles k CosimplicialModule.concentrated_unit (ZMod.card p)

variable (p) in
/-- The rotation of the variables of the scalar-valued operations. -/
abbrev operationRotation (k : ℕ) : CyclicAction p (Operations p k) :=
  rotation p (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p))

/-- **Resolving families for the power** in degree `k`. -/
structure IsPowerFamily (k : ℕ) (A : ∀ m, (Operations p k).obj m) : Prop where
  resolving : (operationRotation p k).IsResolving A
  top : A (p * k) = topOperation (ZMod p) p k
  above : ∀ m, p * k < m → A m = 0

theorem sub_topOperation_mem_cob {k : ℕ} (hk : Even k) {φ : (Operations p k).obj (p * k)}
    (hφ : (Operations p k).d (p * k) φ = 0)
    (hd : (diag _ _ _).app _ φ = (diag _ _ _).app _ (topOperation (ZMod p) p k)) :
    φ - topOperation (ZMod p) p k ∈ (Operations p k).cob (p * k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j * 2 := by
    obtain ⟨j, rfl⟩ := hk
    exact ⟨j, by ring⟩
  refine sub_mem_cob_of_concentrated (concentrated_operations _) (diag _ _ _) hφ
    (d_topOperation p _) fun a b h => ?_
  rw [map_add, map_smul, map_smul, hd, ← add_smul] at h
  by_contra hab
  refine diag_topOperation_notMem_cob (F := ZMod p) (ZMod.natCast_self p) j ?_
  have := Submodule.smul_mem _ (a + b)⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hab, one_smul] at this

/-- **Existence of the resolving family.** -/
theorem exists_isPowerFamily {k : ℕ} (hk : Even k) :
    ∃ A : ∀ m, (Operations p k).obj m, IsPowerFamily k A := by
  obtain ⟨A, h₁, h₂, h₃⟩ := CyclicAction.exists_resolving
    (R := rotation p (cocycles (ZMod p) k) (CosimplicialModule.unit (ZMod p))) (hk.mul_left p)
    (fun m hm => (concentrated_operations k).exactAt m hm.ne) (d_topOperation p k)
    (sub_topOperation_mem_cob hk (by
      rw [← CosimplicialModule.Hom.app_d, d_topOperation, map_zero]) (diag_rotation _ _))
  exact ⟨A, h₃, h₁, h₂⟩

variable (p) in
/-- **The resolving family of the power** in degree `k`, for `k` even. -/
def powerFamily (k : ℕ) : ∀ m, (Operations p k).obj m :=
  if hk : Even k then (exists_isPowerFamily (p := p) hk).choose else 0

theorem isPowerFamily {k : ℕ} (hk : Even k) : IsPowerFamily k (powerFamily p k) := by
  rw [powerFamily, dite_eq_left hk]
  exact (exists_isPowerFamily hk).choose_spec

theorem powerFamily_of_odd {k : ℕ} (hk : ¬ Even k) : powerFamily p k = 0 :=
  dite_eq_right hk

variable (p) in
/-- **The power operation** from cocycles of degree `k` to cocycles of degree `m`, as a natural
function. -/
def power (k m : ℕ) : (Functions p k).obj m :=
  (diag _ _ _).app m (powerFamily p k m)

theorem power_apply {k m : ℕ} (c : (cocycles (ZMod p) k).obj m) :
    power p k m c = powerFamily p k m fun _ => c :=
  rfl

theorem power_of_odd {k : ℕ} (hk : ¬ Even k) (m : ℕ) : power p k m = 0 := by
  rw [power, powerFamily_of_odd hk, Pi.zero_apply, map_zero]

/-- **The values of the power operations are cocycles.** -/
theorem d_power (k m : ℕ) : (Functions p k).d m (power p k m) = 0 := by
  by_cases hk : Even k
  · rw [power, ← CosimplicialModule.Hom.app_d, (isPowerFamily hk).resolving m,
      diag_step (ZMod.natCast_self p)]
  · rw [power_of_odd hk, map_zero]

/-- **The top power operation** is the cup power `cᵖ`. -/
theorem power_top {k : ℕ} (hk : Even k) (c : (cocycles (ZMod p) k).obj (p * k)) :
    power p k (p * k) c = cupPower k p (fun _ => c.1) OrderHom.id := by
  rw [power_apply, (isPowerFamily hk).top]
  exact topOperation_apply _

theorem power_above {k m : ℕ} (hm : p * k < m) : power p k m = 0 := by
  by_cases hk : Even k
  · rw [power, (isPowerFamily hk).above m hm, map_zero]
  · exact power_of_odd hk m

theorem norm_powerFamily_mem_cob {k : ℕ} (hk : Even k) (m : ℕ) :
    (operationRotation p k).norm.app m
      (powerFamily p k m) ∈ (Operations p k).cob m := by
  have h := isPowerFamily (p := p) hk
  refine h.resolving.norm_mem_cob (ZMod.natCast_self p) (hk.mul_left p)
    (fun m hm => (concentrated_operations k).exactAt m hm.ne) h.above ?_ m
  rw [h.top]
  exact sub_topOperation_mem_cob hk (by
      rw [← CosimplicialModule.Hom.app_d, d_topOperation, map_zero]) (diag_rotation _ _)

/-! ### Additivity -/

/-- The addition as a natural map. -/
def SimplicialModule.Hom.add {F : Type} [CommRing F] (V : SimplicialModule F) :
    SimplicialModule.Hom (V.prod V) V where
  app m := LinearMap.fst F (V.obj m) (V.obj m) + LinearMap.snd F (V.obj m) (V.obj m)
  naturality f _ := (map_add (V.map f) _ _).symm

/-- **The additivity defect of a multilinear operation** on the diagonal consists of values of its
norm. -/
theorem exists_diag_add_eq {V : SimplicialModule (ZMod p)} {M : CosimplicialModule (ZMod p)} :
    ∃ (S : Finset (ZMod p → Bool)) (s : Bool → SimplicialModule.Hom (V.prod V) V),
      ∀ {m : ℕ} (φ : (multi V M (ZMod p)).obj m),
      (pullFunctions (SimplicialModule.Hom.add V) M).app m ((diag V M (ZMod p)).app m φ) =
        (pullFunctions (SimplicialModule.Hom.fst V V) M).app m ((diag V M (ZMod p)).app m φ) +
        (pullFunctions (SimplicialModule.Hom.snd V V) M).app m ((diag V M (ZMod p)).app m φ) +
          ∑ t ∈ S, (evaluate M fun i => s (t i)).app m ((rotation p V M).norm.app m φ) := by
  obtain ⟨S, hS⟩ := exists_sum_eq (p := p) (V := V) (W := V.prod V) (M := M) (β := Bool)
  refine ⟨S, fun b => if b then SimplicialModule.Hom.fst V V else SimplicialModule.Hom.snd V V,
    fun {m} φ => ?_⟩
  have h := hS (fun b => if b then SimplicialModule.Hom.fst V V else SimplicialModule.Hom.snd V V) φ
  rw [Fintype.sum_bool] at h
  refine Eq.trans (funext fun x => ?_) h
  rw [Finset.sum_apply]
  refine Eq.trans ?_ (φ.map_sum fun _ (b : Bool) =>
    ((if b then SimplicialModule.Hom.fst V V else SimplicialModule.Hom.snd V V :
      SimplicialModule.Hom (V.prod V) V).app m x))
  refine congrArg φ (funext fun i => ?_)
  rw [Fintype.sum_bool]
  rfl

/-- **The power operations are additive** up to coboundaries of natural functions. -/
theorem power_add_mem_cob (k m : ℕ) :
    (pullFunctions (SimplicialModule.Hom.add _) _).app m (power p k m) -
      ((pullFunctions (SimplicialModule.Hom.fst _ _) _).app m (power p k m) +
        (pullFunctions (SimplicialModule.Hom.snd _ _) _).app m (power p k m)) ∈
      (functions ((cocycles (ZMod p) k).prod (cocycles (ZMod p) k))
        (CosimplicialModule.unit (ZMod p))).cob m := by
  by_cases hk : Even k
  · obtain ⟨S, s, h⟩ := exists_diag_add_eq (p := p) (V := cocycles (ZMod p) k)
      (M := CosimplicialModule.unit (ZMod p))
    rw [power, h, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun t _ =>
      CosimplicialModule.Hom.app_mem_cob _ (norm_powerFamily_mem_cob hk m)
  · rw [power_of_odd hk, map_zero, map_zero, map_zero, add_zero, sub_zero]
    exact Submodule.zero_mem _

/-! ### Coboundaries -/

variable (p) in
/-- The coboundary of cochains as a natural map. -/
def coboundaryHom (k : ℕ) :
    SimplicialModule.Hom (cochains (ZMod p) k) (cocycles (ZMod p) (k + 1)) where
  app m := coboundary k m
  naturality f x := coboundary_map f x

/-- **The power operations take coboundaries to coboundaries.** -/
theorem power_coboundary_mem_cob (k m : ℕ) :
    (pullFunctions (coboundaryHom p k) _).app m (power p (k + 1) m) ∈
      (functions (cochains (ZMod p) k) (CosimplicialModule.unit (ZMod p))).cob m := by
  by_cases hk : Even (k + 1)
  · rcases lt_or_ge (p * (k + 1)) m with hm | hm
    · rw [power_above hm, map_zero]
      exact Submodule.zero_mem _
    have h := isPowerFamily (p := p) hk
    have hA : (rotation p (cochains (ZMod p) k) (CosimplicialModule.unit (ZMod p))).IsResolving
        fun m => (pull (coboundaryHom p k) _ _).app m (powerFamily p (k + 1) m) := by
      intro m
      dsimp only
      rw [← CosimplicialModule.Hom.app_d, h.resolving m]
      by_cases hm : Even m
      · rw [CyclicAction.step_of_even hm, CyclicAction.step_of_even hm, CyclicAction.norm_apply,
          CyclicAction.norm_apply, map_sum]
        rfl
      · rw [CyclicAction.step_of_odd hm, CyclicAction.step_of_odd hm]
        rfl
    have hc : ∀ i, (multi (cochains (ZMod p) k) (CosimplicialModule.unit (ZMod p))
        (ZMod p)).ExactAt i := exactAt_multi_cochains k _
    obtain ⟨b, hb⟩ := hA.exists_sub_step_mem_cob (n := p * (k + 1)) (fun i _ => hc i)
      (hc _ _ (by
        dsimp only
        rw [← CosimplicialModule.Hom.app_d, h.top, d_topOperation, map_zero])) m hm
    have := (diag _ _ _).app_mem_cob hb
    rwa [map_sub, diag_step (ZMod.natCast_self p), sub_zero, diag_pull] at this
  · rw [power_of_odd hk, map_zero]
    exact Submodule.zero_mem _

/-! ### Vanishing of the operations in most degrees -/

/-- The multiplication by a unit of `ZMod p` as a renaming of the variables. -/
def scaleVariables (V : SimplicialModule (ZMod p)) (M : CosimplicialModule (ZMod p))
    (s : (ZMod p)ˣ) : CosimplicialModule.Hom (multi V M (ZMod p)) (multi V M (ZMod p)) :=
  rename V M (Units.mulLeft s)

theorem scaleVariables_act {V : SimplicialModule (ZMod p)} {M : CosimplicialModule (ZMod p)}
    (s : (ZMod p)ˣ) (a : ZMod p) {m : ℕ} (φ : (multi V M (ZMod p)).obj m) :
    (scaleVariables V M s).app m (((rotation p V M).act a).app m φ) =
      ((rotation p V M).act (s * a)).app m ((scaleVariables V M s).app m φ) :=
  MultilinearMap.ext fun x => congrArg φ (funext fun i => congrArg x (mul_add (s : ZMod p) i a))

theorem scaleVariables_step {V : SimplicialModule (ZMod p)} {M : CosimplicialModule (ZMod p)}
    (s : (ZMod p)ˣ) (j : ℕ) {m : ℕ} (φ : (multi V M (ZMod p)).obj m) :
    (scaleVariables V M s).app m (((rotation p V M).step j).app m φ) =
      (((rotation p V M).twist s).step j).app m ((scaleVariables V M s).app m φ) := by
  by_cases h : Even j
  · rw [CyclicAction.step_of_even h, CyclicAction.step_of_even h, CyclicAction.norm_apply,
      CyclicAction.norm_apply, map_sum]
    exact sum_congr rfl fun a _ => scaleVariables_act s a φ
  · rw [CyclicAction.step_of_odd h, CyclicAction.step_of_odd h, CyclicAction.diff_apply,
      CyclicAction.diff_apply, map_sub, scaleVariables_act]
    rfl

theorem diag_step_twist {V : SimplicialModule (ZMod p)} {M : CosimplicialModule (ZMod p)}
    (s : ZMod p) (j : ℕ) {m : ℕ} (φ : (multi V M (ZMod p)).obj m) :
    (diag V M (ZMod p)).app m ((((rotation p V M).twist s).step j).app m φ) = 0 := by
  by_cases h : Even j
  · rw [CyclicAction.step_of_even h, CyclicAction.norm_apply, map_sum]
    refine (sum_congr rfl fun a _ => diag_rotation (s * a) φ).trans ?_
    rw [sum_const, card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self,
      zero_smul]
  · rw [CyclicAction.step_of_odd h, CyclicAction.diff_apply, map_sub]
    exact sub_self _

theorem diag_partialPow {V : SimplicialModule (ZMod p)} {M : CosimplicialModule (ZMod p)}
    (s g : ℕ) {m : ℕ} (φ : (multi V M (ZMod p)).obj m) :
    (diag V M (ZMod p)).app m ((rotation p V M).partialPow s g φ) =
      (s : ZMod p) ^ g • (diag V M (ZMod p)).app m φ := by
  induction g with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ g ih =>
    rw [CyclicAction.partialPow_succ, CyclicAction.partialNorm_apply, map_sum]
    refine (sum_congr rfl fun (a : ℕ) _ => diag_rotation (V := V) (M := M) (a : ZMod p) _).trans ?_
    rw [sum_const, card_range, ih, ← Nat.cast_smul_eq_nsmul (ZMod p), smul_smul, pow_succ']

/-- The scaling relation: `D_m = s ^ ((p k + 1 − m) / 2) D_m` in cohomology. -/
theorem power_sub_smul_mem_cob {k : ℕ} (hk : Even k) (m : ℕ) (s : (ZMod p)ˣ) :
    power p k m - (s : ZMod p) ^ ((p * k + 1 - m) / 2) • power p k m ∈ (Functions p k).cob m := by
  rcases lt_or_ge (p * k) m with hm | hm
  · rw [power_above hm, smul_zero, sub_zero]
    exact Submodule.zero_mem _
  have h := isPowerFamily (p := p) hk
  have hs : (((s : ZMod p).val : ℕ) : ZMod p) = s := ZMod.natCast_zmod_val _
  have h₁ := h.resolving.twist (hk.mul_left p) h.above (s := (s : ZMod p).val)
    (by rw [hs]; exact s.isUnit)
  rw [hs] at h₁
  have h₂ : ((operationRotation p k).twist
      s).IsResolving fun m => (scaleVariables _ _ s : CosimplicialModule.Hom (Operations p k)
        (Operations p k)).app m (powerFamily p k m) -
        (operationRotation p k).partialPow (s : ZMod p).val ((p * k + 1 - m) / 2)
          (powerFamily p k m) := by
    intro m
    dsimp only
    rw [map_sub, map_sub, ← h₁ m, ← CosimplicialModule.Hom.app_d, h.resolving m,
      scaleVariables_step]
  obtain ⟨b, hb⟩ := h₂.exists_sub_step_mem_cob (n := p * k)
    (fun m hm => (concentrated_operations k).exactAt m hm.ne) (by
      dsimp only
      rw [show (p * k + 1 - p * k) / 2 = 0 by omega, h.top]
      exact sub_topOperation_mem_cob hk (by
        rw [← CosimplicialModule.Hom.app_d, d_topOperation, map_zero]) rfl) m hm
  have := (diag _ _ _).app_mem_cob hb
  rwa [map_sub, diag_step_twist, sub_zero, map_sub, diag_partialPow, hs] at this

/-- **The power operations vanish in cohomology** unless `p − 1` divides `(p k + 1 − m) / 2`. -/
theorem power_mem_cob_of_not_dvd {k m : ℕ} (hm : ¬ p - 1 ∣ (p * k + 1 - m) / 2) :
    power p k m ∈ (Functions p k).cob m := by
  by_cases hk : Even k
  · obtain ⟨s, hs⟩ : ∃ s : (ZMod p)ˣ, (s : ZMod p) ^ ((p * k + 1 - m) / 2) ≠ 1 := by
      by_contra h
      push Not at h
      refine hm ?_
      rw [show p - 1 = Fintype.card (ZMod p) - 1 by rw [ZMod.card]]
      refine (FiniteField.forall_pow_eq_one_iff (ZMod p) _).1 fun s => Units.ext ?_
      rw [Units.val_pow_eq_pow_val, h s, Units.val_one]
    have h := power_sub_smul_mem_cob hk m s
    have e : power p k m - (s : ZMod p) ^ ((p * k + 1 - m) / 2) • power p k m =
        (1 - (s : ZMod p) ^ ((p * k + 1 - m) / 2)) • power p k m := by
      rw [sub_smul, one_smul]
    rw [e] at h
    have h' := Submodule.smul_mem _ (1 - (s : ZMod p) ^ ((p * k + 1 - m) / 2))⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hs.symm), one_smul] at h'
  · rw [power_of_odd hk]
    exact Submodule.zero_mem _

end TopComb.ReducedPower
