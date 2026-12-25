module

public import TopComb.GenusLocalization.RestrictedTubes
public import TopComb.StageTangent.TangentTubes

/-!
# The normal bundle of a fixed set over the fixed components of the circle

Let `w` be an element of the circle, let `φ : ξ → M` be the tube of an invariant submanifold `A` on
which `w` acts trivially, such that `w` fixes no vector `v ≠ 0` of `ξ`, and let `B ⊆ A` be a set of
fixed points of the circle. The restriction of `ξ` to `B` is the sum of the parts of the weights
`i ≥ 1` of `TM ⊗ ℂ` with `wⁱ ≠ 1` (`TopComb.GenusLocalization.exists_weightModel_restricted`).
-/

@[expose] public section

noncomputable section

open Set Function Manifold MulAction TauCeti Module Bundle Topology

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb.GenusLocalization

open ComplexProjectionBundle StageLocalization StageTangent

variable {n : ℕ} {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] [MulAction Circle M]

/-- Let `v` be fixed by the conjugation. If its part of the weight `a ≥ 0` is zero, then the
coordinates of the weights `a` and `-a` are zero. -/
theorem apply_eq_zero_of_natAbs {X : Type} [TopologicalSpace X] [MulAction Circle X]
    {E : CircleBundle X n} (J : RealStructure E) {v : EuclideanSpace ℂ (Fin n)} (hv : J.op v = v)
    {i : Fin n} (h : coordProj E.weight {((E.weight i).natAbs : ℤ)} v = 0) : v i = 0 := by
  rcases (E.weight i).natAbs_eq with hm | hm
  · rw [← coordProj_apply_mem (A := {((E.weight i).natAbs : ℤ)}) v (mem_singleton_iff.2 hm), h,
      PiLp.zero_apply]
  · have h₁ := J.op_coordProj {((E.weight i).natAbs : ℤ)} v
    rw [h, map_zero, hv] at h₁
    rw [← coordProj_apply_mem (A := Neg.neg ⁻¹' {((E.weight i).natAbs : ℤ)}) v
      (show -E.weight i = (E.weight i).natAbs by omega), ← h₁, PiLp.zero_apply]

variable [IsManifold IM ∞ M] {E : CircleBundle M n} (T : TangentModel IM E)
  {EA : Type} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type} [TopologicalSpace A] [ChartedSpace HA A]
  [MulAction Circle A] [IsManifold IA ∞ A] {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  {HC : Type} [TopologicalSpace HC] {I₁ : ModelWithCorners ℝ EC HC} [ChartedSpace HC Circle]

include T in
/-- **The normal bundle of the fixed set of `w` over fixed points of the circle.** Let `A` be an
invariant submanifold on which `w` acts trivially, with an equivariant tube `φ : ξ → M` such that
`w` fixes no vector `v ≠ 0` of `ξ`, and let `ι : B → A` be the inclusion of a set of fixed points of
the circle. If all weights of `E ≅ TM ⊗ ℂ` are at most `m`, then the parts of the weights
`i = 1, …, m` with `wⁱ ≠ 1` of the restriction of `E` to `B` are the summands of `ι^* ξ`. The
isomorphism is given by the parts of `L` of the vertical derivative of `φ`. If `r_i` are the ranks
of these parts, then the real rank of `ξ` over `B` is twice their sum. -/
theorem exists_weightModel_restricted (ξ : SmoothGVectorBundle.{0, 0, 0} I₁ IA Circle A)
    {f : A → M} (hf : ∀ (g : Circle) x, f (g • x) = g • f x) {φ : ξ.Total → M}
    (hφ : IsInvariantTube Circle IA IM f φ)
    (hM : ∀ g : Circle, MDifferentiable IM IM (g • · : M → M)) {w : Circle}
    (hw : ∀ x : A, w • x = x)
    (hξ : ∀ x (v : ξ.Fiber x), w • (⟨x, v⟩ : ξ.Total) = ⟨x, v⟩ → v = 0)
    {B : SubMulAction Circle M} [ContinuousSMul Circle B]
    (hB : ∀ (g : Circle) (x : B), g • x = x) (ι : C(B, A))
    (hι : ∀ (g : Circle) x, ι (g • x) = g • ι x) (hfι : ∀ x, f (ι x) = x)
    {m : ℕ} (hm : ∀ i, |E.weight i| ≤ m) [DecidablePred fun i : Fin m ↦ w ^ ((i : ℕ) + 1) ≠ 1] :
    (∃ W : WeightModel (restrictedTube ξ hι)
        (fun i : {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1} ↦ ((i : Fin m) : ℕ) + 1) (fun i ↦
          ((E.restrict B).weightPart hB (((i : Fin m) : ℕ) + 1 : ℕ)).bundle),
      ∀ i (q : RestrictedTotal ξ hι), W.map i q =
        coordProj E.weight {((((i : Fin m) : ℕ) + 1 : ℕ) : ℤ)}
          (T.map (verticalDerivative IM φ (RestrictedTotal.toTotal ξ hι q)))) ∧
    ∀ r : Fin m → ℕ,
      (∀ i : Fin m, ((E.restrict B).weightPart hB ((i : ℕ) + 1 : ℕ)).bundle.HasRank (r i)) →
        ∀ x, finrank ℝ (ξ.Fiber (ι x)) =
          2 * ∑ i : {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1}, r i := by
  let κ := {i : Fin m // w ^ ((i : ℕ) + 1) ≠ 1}
  have hφs := hφ.isLocalDiffeomorph.contMDiff
  let S (y : A) : ξ.Fiber y →ₗ[ℝ] EuclideanSpace ℂ (Fin n) :=
    (T.fiberMap _).comp (verticalMap (IA := IA) (IM := IM) φ y)
  let V : C(ξ.Total, EuclideanSpace ℂ (Fin n)) :=
    T.map.comp ⟨_, continuous_verticalDerivative (IA := IA) hφs⟩
  have hV (y : A) (v : ξ.Fiber y) : V ⟨y, v⟩ = S y v :=
    congrArg T.map (verticalDerivative_eq (IA := IA) hφs y v)
  have hVJ (p) : T.op (V p) = V p := T.op_map _
  have hVg (g : Circle) (p : ξ.Total) : V (g • p) = weightOp E.weight g (V p) :=
    (congrArg T.map (verticalDerivative_smul (IA := IA) hφs g (hM g) (hφ.map_smul g)
      (fun t p ↦ fiberScale_circle_smul ξ t g p) p)).trans (T.map_smul g _ _)
  have hS (y : A) : Injective (S y) := by
    refine Injective.comp (g := T.fiberMap (φ ⟨y, 0⟩)) ?_
      (verticalMap_injective hφ.isLocalDiffeomorph y)
    exact (injective_iff_map_eq_zero _).2 fun v hv ↦ T.eq_zero _ v hv
  have hVE (x : B) (v : ξ.Fiber (ι x)) : V ⟨ι x, v⟩ ∈ (E.restrict B).bundle.fiber x := by
    change _ ∈ E.bundle.fiber (x : M)
    rw [← hfι x, ← hφ.map_zero (ι x), hV]
    exact T.map_mem _ _
  let P (i : κ) := coordProj E.weight {((((i : Fin m) : ℕ) + 1 : ℕ) : ℤ)}
  have hinj (y : A) (v : ξ.Fiber y) (h : ∀ i, P i (V ⟨y, v⟩) = 0) : v = 0 := by
    refine hξ y v ?_
    have h₁ (l) (hl : w ^ E.weight l ≠ 1) : V ⟨y, v⟩ l = 0 := by
      refine apply_eq_zero_of_natAbs T.toRealStructure (hVJ _) ?_
      have h₂ : (E.weight l).natAbs ≤ m := by
        have := abs_le.1 (hm l)
        omega
      have h₃ : E.weight l ≠ 0 := fun h ↦ hl (by rw [h, zpow_zero])
      obtain ⟨a, ha⟩ : ∃ a : ℕ, (E.weight l).natAbs = a + 1 := ⟨(E.weight l).natAbs - 1, by omega⟩
      have h₄ : w ^ (a + 1) ≠ 1 := fun h₄ ↦ hl (by
        rcases (E.weight l).natAbs_eq with h | h <;> rw [h, ha]
        · rw [zpow_natCast, h₄]
        · rw [zpow_neg, zpow_natCast, h₄, inv_one])
      rw [ha]
      exact h ⟨⟨a, by omega⟩, h₄⟩
    have h₂ : V (w • ⟨y, v⟩) = V ⟨y, v⟩ := by
      rw [hVg]
      ext l
      rw [weightOp_apply]
      by_cases hl : w ^ E.weight l = 1
      · rw [hl, Circle.coe_one, one_mul]
      · rw [h₁ l hl, mul_zero]
    obtain ⟨z, u, hu⟩ : ∃ z u, w • (⟨y, v⟩ : ξ.Total) = ⟨z, u⟩ := ⟨_, _, rfl⟩
    obtain rfl : z = y :=
      (congrArg TotalSpace.proj hu).symm.trans ((ξ.isGBundle.proj_smul w _).trans (hw y))
    rw [hu] at h₂ ⊢
    rw [hV, hV] at h₂
    rw [hS _ h₂]
  have hsurj (x : B) (e : κ → EuclideanSpace ℂ (Fin n))
      (he : ∀ i : κ, e i ∈
        ((E.restrict B).weightPart hB (((i : Fin m) : ℕ) + 1 : ℕ)).bundle.fiber x) :
      ∃ v : ξ.Fiber (ι x), ∀ i, P i (V ⟨ι x, v⟩) = e i := by
    have he' (i) := (CircleBundle.mem_fiber_weightPart hB).1 (he i)
    obtain ⟨a, ha⟩ := T.exists_coordProj_eq (k := fun i : κ ↦ ((i : Fin m) : ℕ) + 1)
      (fun i j h ↦ Subtype.ext (Fin.ext (Nat.succ_injective h))) (fun j ↦ Nat.succ_pos _)
      (φ ⟨ι x, 0⟩) (e := e)
      (fun i ↦ by rw [hφ.map_zero, hfι]; exact (he' i).1) fun i ↦ (he' i).2
    obtain ⟨u, v, huv⟩ := exists_add_verticalMap hφ.isLocalDiffeomorph (ι x) a
    refine ⟨v, fun i ↦ ?_⟩
    let q : A → M := fun y ↦ φ ⟨y, 0⟩
    have hu : weightOp E.weight w (T.map ⟨q (ι x), mfderiv IA IM q (ι x) u⟩) =
        T.map ⟨q (ι x), mfderiv IA IM q (ι x) u⟩ := by
      have hq : MDifferentiable IA IM q := (hφs.comp
        (Bundle.contMDiff_zeroSection ℝ ξ.Fiber (IB := IA) (n := ∞))).mdifferentiable (by simp)
      have hgq : (w • · : M → M) ∘ q = q := funext fun y ↦ by
        change w • φ ⟨y, 0⟩ = φ ⟨y, 0⟩
        rw [hφ.map_zero, ← hf, hw]
      have h₁ := tangentMap_comp_at (⟨ι x, u⟩ : TangentBundle IA A) (hM w (q (ι x))) (hq (ι x))
      rw [hgq] at h₁
      exact (T.map_smul w _ _).symm.trans (congrArg T.map h₁).symm
    have hu₀ : P i (T.map ⟨q (ι x), mfderiv IA IM q (ι x) u⟩) = 0 := by
      refine PiLp.ext fun l ↦ ?_
      by_cases hl : E.weight l ∈ ({((((i : Fin m) : ℕ) + 1 : ℕ) : ℤ)} : Set ℤ)
      · refine (coordProj_apply_mem _ hl).trans ?_
        by_contra h₀
        have h₁ := congrFun (congrArg WithLp.ofLp hu) l
        rw [weightOp_apply, mem_singleton_iff.1 hl, zpow_natCast] at h₁
        exact i.2 (Circle.coe_injective (mul_right_cancel₀ h₀ (h₁.trans (one_mul _).symm)))
      · exact coordProj_apply_notMem _ hl
    rw [← ha i, ← huv]
    refine Eq.trans ?_ (congrArg (P i) (map_add (T.fiberMap (φ ⟨ι x, 0⟩)) _ _)).symm
    rw [map_add, hV]
    exact ((congrArg (· + _) hu₀).trans (zero_add _)).symm
  have hPV (i : κ) (x : B) (v : ξ.Fiber (ι x)) : P i (V ⟨ι x, v⟩) ∈
      ((E.restrict B).weightPart hB (((i : Fin m) : ℕ) + 1 : ℕ)).bundle.fiber x :=
    CircleBundle.coordProj_mem_part _ (hVE x v)
  have hmk (q : RestrictedTotal ξ hι) : ∃ x v, q = RestrictedTotal.mk ξ hι x v := by
    obtain ⟨⟨x, ⟨y, v⟩⟩, h⟩ := q
    obtain rfl : y = ι x := h
    exact ⟨x, v, rfl⟩
  refine ⟨⟨⟨fun i ↦ (⟨P i, (P i).continuous⟩ : C(_, _)).comp
    (V.comp (RestrictedTotal.toTotal ξ hι)), fun i q ↦ ?_, fun i g q ↦ ?_, fun i x ↦ ?_,
    fun x e he ↦ ?_⟩, fun _ _ ↦ rfl⟩, fun r hr x ↦ ?_⟩
  · obtain ⟨x, v, rfl⟩ := hmk q
    exact hPV i x v
  · change P i (V (g • RestrictedTotal.toTotal ξ hι q)) = _ • P i (V _)
    refine ((congrArg (P i) (hVg g _)).trans (coordProj_weightOp _ _ g _)).trans ?_
    ext l
    rw [weightOp_apply, PiLp.smul_apply, smul_eq_mul]
    change _ * P i _ l = _ * P i _ l
    by_cases hl : E.weight l ∈ ({((((i : Fin m) : ℕ) + 1 : ℕ) : ℤ)} : Set ℤ)
    · rw [mem_singleton_iff.1 hl, zpow_natCast]
      rfl
    · have h₀ (v) : P i v l = 0 := coordProj_apply_notMem _ hl
      rw [h₀, h₀, mul_zero, mul_zero]
  · change P i (V ⟨ι x, 0⟩) = 0
    rw [hV, map_zero, map_zero]
  · obtain ⟨v, hv⟩ := hsurj x e he
    refine ⟨RestrictedTotal.mk ξ hι x v, ⟨rfl, hv⟩, ?_⟩
    rintro q ⟨hq, hq'⟩
    obtain ⟨x', v', rfl⟩ := hmk q
    obtain rfl : x' = x := hq
    refine congrArg _ (sub_eq_zero.1 (hinj _ _ fun i ↦ ?_))
    have h₁ : P i (V ⟨ι x', v'⟩) = e i := hq' i
    rw [hV, map_sub, ← hV, ← hV, map_sub, h₁, hv, sub_self]
  · let N (i : κ) := ((E.restrict B).weightPart hB (((i : Fin m) : ℕ) + 1 : ℕ)).bundle.fiber x
    have hN (v : ξ.Fiber (ι x)) (i : κ) : P i (S (ι x) v) ∈ N i := by
      rw [← hV]
      exact hPV i x v
    let e : ξ.Fiber (ι x) →ₗ[ℝ] ∀ i : κ, N i := LinearMap.pi fun i ↦
      (((P i).toLinearMap.restrictScalars ℝ).comp (S (ι x))).codRestrict
        ((N i).restrictScalars ℝ) fun v ↦ hN v i
    have he (v i) : (e v i : EuclideanSpace ℂ (Fin n)) = P i (V ⟨ι x, v⟩) :=
      congrArg (P i) (hV (ι x) v).symm
    have he' : Bijective e := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun v h ↦ hinj (ι x) v fun i ↦ ?_, fun u ↦ ?_⟩
      · rw [← he, h]
        rfl
      · obtain ⟨v, hv⟩ := hsurj x (fun i ↦ u i) fun i ↦ (u i).2
        exact ⟨v, funext fun i ↦ Subtype.ext ((he v i).trans (hv i))⟩
    rw [(LinearEquiv.ofBijective e he').finrank_eq, finrank_pi_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [finrank_real_of_complex, hr i x]

end TopComb.GenusLocalization
