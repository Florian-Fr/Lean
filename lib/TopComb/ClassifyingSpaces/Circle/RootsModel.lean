module

public import TopComb.ClassifyingSpaces.Circle.ChernAdditive

/-!
# The classifying space of a finite cyclic group over `BS¹`

Let `μ_m ⊂ S¹` be the group of the `m`-th roots of unity, `m ≥ 1`. A numerable principal circle
space is a numerable principal space for `μ_m`. Hence the orbit space `ES¹/μ_m` is a model of
`Bμ_m`, and under this identification the projection `ES¹/μ_m → BS¹` is the map induced by the
inclusion `μ_m ⊂ S¹` (T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.2, p. 185).

* `TopComb.CircleNumeration.isNumerablePrincipal_roots`: restriction of the group to `μ_m`;
* `TopComb.rootsClassifyingEquiv`: the homotopy equivalence `Bμ_m ≃ ES¹/μ_m`;
* `TopComb.rootsProj_rootsClassifyingEquiv`: its compatibility with the maps to `BS¹`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

namespace CircleNumeration

/-- The two points `1` and `-1` of the circle. -/
private def sgn (ε : Bool) : Circle := if ε then 1 else Circle.exp Real.pi

/-- The function `(1 ± Re w)/2` on the circle. -/
private def bump (ε : Bool) (w : Circle) : ℝ := (1 + ((sgn ε * w : Circle) : ℂ).re) / 2

private theorem sgn_mul_self (ε : Bool) : sgn ε * sgn ε = 1 := by
  cases ε
  · refine Circle.ext ?_
    simp [sgn, Circle.coe_exp]
  · exact one_mul _

private theorem bump_nonneg (ε : Bool) (w : Circle) : 0 ≤ bump ε w := by
  have h := (abs_le.1 (Complex.abs_re_le_norm ((sgn ε * w : Circle) : ℂ))).1
  rw [Circle.norm_coe] at h
  unfold bump
  linarith

private theorem bump_le (ε : Bool) (w : Circle) : bump ε w ≤ 1 := by
  have h := (abs_le.1 (Complex.abs_re_le_norm ((sgn ε * w : Circle) : ℂ))).2
  rw [Circle.norm_coe] at h
  unfold bump
  linarith

private theorem bump_add (w : Circle) : bump true w + bump false w = 1 := by
  simp only [bump, sgn, ite_true, one_mul, Bool.false_eq_true, ite_false, Circle.coe_mul,
    Circle.coe_exp, Complex.exp_pi_mul_I, neg_mul, Complex.neg_re]
  ring

private theorem continuous_bump (ε : Bool) : Continuous (bump ε) := by
  unfold bump
  fun_prop

private theorem mem_slitPlane {ε : Bool} {w : Circle} (h : 0 < bump ε w) :
    ((sgn ε * w : Circle) : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! hc
  obtain ⟨h₁, h₂⟩ := hc
  have h₃ := Circle.normSq_coe (sgn ε * w)
  rw [Complex.normSq_apply, h₂] at h₃
  unfold bump at h
  nlinarith

variable {P : Type*} [TopologicalSpace P] [MulAction Circle P] (N : CircleNumeration P) (m : ℕ)

/-- The refinement of the partition of unity over which an `m`-th root can be chosen. -/
private def rootFun (k : ℕ × Bool) (x : P) : ℝ := N.rho k.1 x * bump k.2 (N.c k.1 x ^ m)

private theorem rootFun_nonneg (k : ℕ × Bool) (x : P) : 0 ≤ N.rootFun m k x :=
  mul_nonneg (N.rho.nonneg _ _) (bump_nonneg _ _)

private theorem continuous_rootFun (k : ℕ × Bool) : Continuous (N.rootFun m k) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases (N.rho.nonneg k.1 x).lt_or_eq with h | h
  · refine (N.rho k.1).continuous.continuousAt.mul ((continuous_bump k.2).continuousAt.comp ?_)
    exact ((N.continuousOn_c k.1).continuousAt ((N.isOpen_pos k.1).mem_nhds h)).pow m
  · have h₀ : N.rootFun m k x = 0 := by rw [rootFun, ← h, zero_mul]
    rw [ContinuousAt, h₀]
    refine squeeze_zero (N.rootFun_nonneg m k) (g := N.rho k.1) (fun y ↦ ?_) ?_
    · exact mul_le_of_le_one_right (N.rho.nonneg _ _) (bump_le _ _)
    · rw [h]
      exact (N.rho k.1).continuous.continuousAt

private theorem finsum_rootFun (x : P) : ∑ᶠ k : ℕ × Bool, N.rootFun m k x = 1 := by
  rw [finsum_eq_sum_of_support_subset (s := N.rho.finsupport x ×ˢ Finset.univ)]
  · rw [Finset.sum_product]
    refine Eq.trans (Finset.sum_congr rfl fun n _ ↦ ?_) (N.rho.sum_finsupport (mem_univ x))
    rw [Fintype.sum_bool]
    unfold rootFun
    rw [← mul_add, bump_add, mul_one]
  · intro k hk
    refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩)
    exact (N.rho.mem_finsupport x).2 fun h ↦ hk (by
      exact mul_eq_zero_of_left h _)

private def rootPartition : PartitionOfUnity (ℕ × Bool) P where
  toFun k := ⟨N.rootFun m k, N.continuous_rootFun m k⟩
  locallyFinite' x := by
    obtain ⟨U, hU, hf⟩ := N.rho.locallyFinite x
    refine ⟨U, hU, (hf.prod (Set.finite_univ (α := Bool))).subset ?_⟩
    rintro k ⟨y, hy, hyU⟩
    exact ⟨⟨y, fun h ↦ hy (by change N.rho k.1 y * _ = 0; rw [h, zero_mul]), hyU⟩, mem_univ _⟩
  nonneg' k x := N.rootFun_nonneg m k x
  sum_eq_one' x _ := N.finsum_rootFun m x
  sum_le_one' x := (N.finsum_rootFun m x).le

variable {m}

include N in
/-- **Restriction of the group to the roots of unity.** A numerable principal circle space is a
numerable principal space for the group `μ_m` of the `m`-th roots of unity, `m ≥ 1`. -/
theorem isNumerablePrincipal_roots (hm : m ≠ 0) :
    MilnorJoin.IsNumerablePrincipal (circleRoots m) P := by
  have hpos {k : ℕ × Bool} {x : P} (h : 0 < N.rootPartition m k x) :
      0 < N.rho k.1 x ∧ 0 < bump k.2 (N.c k.1 x ^ m) := by
    have h' : 0 < N.rho k.1 x * bump k.2 (N.c k.1 x ^ m) := h
    exact ⟨pos_of_mul_pos_left h' (bump_nonneg _ _), pos_of_mul_pos_right h' (N.rho.nonneg _ _)⟩
  have hsmul {k : ℕ × Bool} {x : P} (g : circleRoots m) (h : 0 < N.rho k.1 x) :
      N.c k.1 (g • x) ^ m = N.c k.1 x ^ m := by
    rw [show g • x = (g : Circle) • x from rfl, N.c_smul h, mul_pow, mem_circleRoots.1 g.2, one_mul]
  choose δ hδ using fun ε ↦ exists_circle_pow_eq hm (sgn ε)
  let r (ε : Bool) (w : Circle) : Circle :=
    δ ε * Circle.exp (Complex.arg ((sgn ε * w : Circle) : ℂ) / m)
  have hr (ε : Bool) (w : Circle) : r ε w ^ m = w := by
    change (δ ε * Circle.exp _) ^ m = w
    rw [mul_pow, hδ, ← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm),
      Circle.exp_arg, ← mul_assoc, sgn_mul_self, one_mul]
  refine Dold.isNumerablePrincipal_of_partition (N.rootPartition m) (fun k g x ↦ ?_) fun k ↦ ?_
  · change N.rho k.1 (g • x) * bump k.2 (N.c k.1 (g • x) ^ m) = N.rho k.1 x * bump k.2 _
    have h₁ : N.rho k.1 (g • x) = N.rho k.1 x := N.rho_smul k.1 g.1 x
    rw [h₁]
    rcases (N.rho.nonneg k.1 x).lt_or_eq with h | h
    · rw [hsmul g h]
    · rw [← h, zero_mul, zero_mul]
  · have hc : Continuous fun x : {x : P // 0 < N.rootPartition m k x} ↦ N.c k.1 x.1 :=
      (N.continuousOn_c k.1).comp_continuous continuous_subtype_val fun x ↦ (hpos x.2).1
    refine ⟨⟨fun x ↦ ⟨N.c k.1 x.1 * (r k.2 (N.c k.1 x.1 ^ m))⁻¹, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_circleRoots, mul_pow, inv_pow, hr, mul_inv_cancel]
    · refine (hc.mul (Continuous.inv (continuous_const.mul (Circle.exp.continuous.comp
        (Continuous.div_const (continuous_iff_continuousAt.2 fun x ↦ ?_) _))))).subtype_mk _
      exact ContinuousAt.comp (f := fun x : {x : P // 0 < N.rootPartition m k x} ↦
        ((sgn k.2 * N.c k.1 x.1 ^ m : Circle) : ℂ))
        (Complex.continuousAt_arg (mem_slitPlane (hpos x.2).2))
        (continuous_subtype_val.comp (continuous_const.mul (hc.pow m))).continuousAt
    · intro g x hx
      refine Subtype.ext ?_
      change N.c k.1 (g • x.1) * (r k.2 (N.c k.1 (g • x.1) ^ m))⁻¹ =
        g.1 * (N.c k.1 x.1 * (r k.2 (N.c k.1 x.1 ^ m))⁻¹)
      rw [hsmul g (hpos x.2).1, show g • x.1 = (g : Circle) • x.1 from rfl, N.c_smul (hpos x.2).1,
        mul_assoc]

end CircleNumeration

section Model

variable (m : ℕ)

/-- The inclusion of the `m`-th roots of unity into the circle. -/
def rootsIncl : circleRoots m →ₜ* Circle where
  toMonoidHom := (circleRoots m).subtype
  continuous_toFun := continuous_subtype_val

/-- The map `Eμ_m → ES¹` is equivariant. -/
theorem mapHom_rootsIncl_smul (g : circleRoots m) (x) :
    MilnorJoin.mapHom (rootsIncl m) (g • x) = g • MilnorJoin.mapHom (rootsIncl m) x :=
  MilnorJoin.mapHom_smul (rootsIncl m) g x

variable {m} (hm : m ≠ 0)

/-- An equivariant map `ES¹ → Eμ_m`. -/
def rootsBackward : C(MilnorJoin Circle, MilnorJoin (circleRoots m)) :=
  (universalNumeration.isNumerablePrincipal_roots hm).choose

/-- The map `ES¹ → Eμ_m` is equivariant. -/
theorem rootsBackward_smul (g : circleRoots m) (x) :
    rootsBackward hm (g • x) = g • rootsBackward hm x :=
  (universalNumeration.isNumerablePrincipal_roots hm).choose_spec g x

/-- **The space `ES¹/μ_m` is a model of `Bμ_m`** (T. tom Dieck, *Transformation Groups*, III.2,
p. 185): the homotopy equivalence induced by `Eμ_m → ES¹`. -/
def rootsClassifyingEquiv : ContinuousMap.HomotopyEquiv (MilnorJoin.Base (circleRoots m))
    (orbitRel.Quotient (circleRoots m) (MilnorJoin Circle)) :=
  { toFun := MilnorJoin.onOrbits (MilnorJoin.mapHom (rootsIncl m)) (mapHom_rootsIncl_smul m)
    invFun := MilnorJoin.onOrbits (rootsBackward hm) (rootsBackward_smul hm)
    left_inv := MilnorJoin.homotopy_onOrbits
      (F₀ := (rootsBackward hm).comp (MilnorJoin.mapHom (rootsIncl m)))
      (F₁ := ContinuousMap.id _) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (MilnorJoin.equivariant_homotopy (fun a x ↦ by
        simp only [ContinuousMap.comp_apply, mapHom_rootsIncl_smul, rootsBackward_smul])
          fun _ _ ↦ rfl)
    right_inv := MilnorJoin.homotopy_onOrbits
      (F₀ := (MilnorJoin.mapHom (rootsIncl m)).comp (rootsBackward hm))
      (F₁ := ContinuousMap.id _) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (MilnorJoin.equivariant_homotopy (K := circleRoots m) (L := Circle) (fun a x ↦ by
        simp only [ContinuousMap.comp_apply, mapHom_rootsIncl_smul, rootsBackward_smul])
          fun _ _ ↦ rfl) }

/-- Under the identification `Bμ_m ≃ ES¹/μ_m` the projection `ES¹/μ_m → BS¹` is the map `Bμ_m → BS¹`
induced by the inclusion. -/
theorem rootsProj_rootsClassifyingEquiv (x : MilnorJoin.Base (circleRoots m)) :
    CircleNumeration.rootsProj m (rootsClassifyingEquiv hm x) = classifyingMap (rootsIncl m) x :=
  Quotient.inductionOn x fun _ ↦ rfl

end Model

end TopComb
