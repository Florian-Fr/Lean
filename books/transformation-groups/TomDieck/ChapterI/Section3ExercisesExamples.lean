module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul
public import TopComb.TransformationGroups.BasicExamples.IntervalActions
public import TopComb.TransformationGroups.ProperActions

/-!
# Chapter I, Section 3: exercises on particular spaces

Exercises of (3.25) in Chapter I of T. tom Dieck, *Transformation Groups* (pp. 30–32), on particular
groups and spaces: periodic functions, irrational rotations and dense lines in the torus, compact
groups acting on an interval, the homeomorphism group of `[0, 1]`, the rotation group of the sphere,
isometry groups, and the action of `SL(2, ℂ)` on the Riemann sphere. The circle `S¹` is Mathlib's
`Circle`, the torus `ℝ²/ℤ²` is `UnitAddCircle × UnitAddCircle`, the interval `[0, 1]` is
`unitInterval`, and the Riemann sphere `ℂ ∪ {∞}` is `OnePoint ℂ`.
-/

@[expose] public section

open Set Topology Pointwise MulAction

namespace TomDieck

section Circle

/-- **Exercise I.(3.25).2** (p. 30). Let `ω₁`, `ω₂` be a basis of `ℂ` over `ℝ`. The continuous
functions `f` on `ℂ` with the periods `ω₁` and `ω₂` correspond to the continuous functions `F` on
`S¹ × S¹`, by `f (s ω₁ + t ω₂) = F (exp (2πis), exp (2πit))`. The values may lie in any space
`Y`. -/
theorem exercise_I_3_25_2 {Y : Type*} [TopologicalSpace Y] {ω₁ ω₂ : ℂ}
    (hω : LinearIndependent ℝ ![ω₁, ω₂]) :
    ∃ e : {f : C(ℂ, Y) // ∀ z, f (z + ω₁) = f z ∧ f (z + ω₂) = f z} ≃ C(Circle × Circle, Y),
      ∀ f (s t : ℝ), e f (Circle.exp (2 * Real.pi * s), Circle.exp (2 * Real.pi * t)) =
        f.1 (s * ω₁ + t * ω₂) := by
  let L₀ : ℝ × ℝ →ₗ[ℝ] ℂ :=
    (LinearMap.toSpanSingleton ℝ ℂ ω₁).coprod (LinearMap.toSpanSingleton ℝ ℂ ω₂)
  have hL₀ : ∀ s t : ℝ, L₀ (s, t) = s * ω₁ + t * ω₂ := fun s t => by simp [L₀]
  have hinj : Function.Injective L₀ := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun ⟨s, t⟩ h => ?_)
    have := LinearIndependent.pair_iff.1 hω s t (by simpa [L₀] using h)
    exact Prod.ext this.1 this.2
  let L : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    (LinearEquiv.ofInjectiveOfFinrankEq L₀ hinj
      (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
  have hL : ∀ s t : ℝ, L (s, t) = s * ω₁ + t * ω₂ := hL₀
  clear_value L
  let q : C(ℝ × ℝ, Circle × Circle) :=
    ⟨fun p => (Circle.exp (2 * Real.pi * p.1), Circle.exp (2 * Real.pi * p.2)), by fun_prop⟩
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hq₁ : IsOpenQuotientMap fun s : ℝ => Circle.exp (2 * Real.pi * s) :=
    IsOpenQuotientMap.comp ⟨Circle.exp_surjective, Circle.exp.continuous,
      isLocalHomeomorph_circleExp.isOpenMap⟩ (Homeomorph.mulLeft₀ _ hpi).isOpenQuotientMap
  have hq : IsQuotientMap q := (hq₁.prodMap hq₁).isQuotientMap
  have hker : ∀ s s' : ℝ, Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * s') →
      ∃ m : ℤ, s = s' + m := fun s s' h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    exact ⟨m, mul_left_cancel₀ hpi (by rw [hm]; ring)⟩
  have hexp : ∀ s : ℝ, Circle.exp (2 * Real.pi * (s + 1)) = Circle.exp (2 * Real.pi * s) :=
    fun s => Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  have hfac : ∀ f : {f : C(ℂ, Y) // ∀ z, f (z + ω₁) = f z ∧ f (z + ω₂) = f z},
      Function.FactorsThrough (f.1.comp ⟨L, L.continuous⟩) q := by
    rintro ⟨f, hf⟩ ⟨s, t⟩ ⟨s', t'⟩ h
    obtain ⟨m, rfl⟩ := hker s s' (congrArg Prod.fst h)
    obtain ⟨n, rfl⟩ := hker t t' (congrArg Prod.snd h)
    have h1 : Function.Periodic f (m * ω₁) := Function.Periodic.int_mul (fun z => (hf z).1) m
    have h2 : Function.Periodic f (n * ω₂) := Function.Periodic.int_mul (fun z => (hf z).2) n
    change f (L _) = f (L _)
    rw [hL, hL, ← h1 (s' * ω₁ + t' * ω₂), ← h2 (s' * ω₁ + t' * ω₂ + m * ω₁)]
    congr 1
    push_cast
    ring
  have hlift : ∀ f p, hq.lift _ (hfac f) (q p) = f.1 (L p) := fun f p =>
    DFunLike.congr_fun (hq.lift_comp _ (hfac f)) p
  have hLsymm : ∀ z, L (L.symm z) = z := L.apply_symm_apply
  have hL₁ : ∀ z, L.symm (z + ω₁) = L.symm z + (1, 0) := fun z => by
    rw [L.symm_apply_eq, map_add, hLsymm, hL]
    simp
  have hL₂ : ∀ z, L.symm (z + ω₂) = L.symm z + (0, 1) := fun z => by
    rw [L.symm_apply_eq, map_add, hLsymm, hL]
    simp
  let back : C(Circle × Circle, Y) →
      {f : C(ℂ, Y) // ∀ z, f (z + ω₁) = f z ∧ f (z + ω₂) = f z} := fun F =>
    ⟨F.comp (q.comp ⟨L.symm, L.symm.continuous⟩), fun z => by
      constructor
      · refine congrArg F ?_
        change q (L.symm (z + ω₁)) = q (L.symm z)
        rw [hL₁]
        exact Prod.ext (hexp _) (by simp [q])
      · refine congrArg F ?_
        change q (L.symm (z + ω₂)) = q (L.symm z)
        rw [hL₂]
        exact Prod.ext (by simp [q]) (hexp _)⟩
  refine ⟨{
    toFun := fun f => hq.lift _ (hfac f)
    invFun := back
    left_inv := fun f => Subtype.ext (ContinuousMap.ext fun z => ?_)
    right_inv := fun F => ContinuousMap.ext fun w => ?_ }, fun f s t => ?_⟩
  · exact (hlift f _).trans (congrArg f.1 (hLsymm z))
  · obtain ⟨p, rfl⟩ := hq.surjective w
    refine (hlift (back F) p).trans ?_
    change F (q (L.symm (L p))) = F (q p)
    rw [L.symm_apply_apply]
  · exact (hlift f _).trans (congrArg f.1 (hL s t))

/-- **Exercise I.(3.25).3** (p. 30). For the action `(x, (y, z)) ↦ (x + y, z)` of `ℝ` on `ℝ²` there
are closed sets `A ⊆ ℝ` and `B ⊆ ℝ²` such that `A B` is not closed: `A = ℝ` and the hyperbola
`B = {(y, z) | y z = 1}`. -/
theorem exercise_I_3_25_3 :
    ∃ (A : Set ℝ) (B : Set (ℝ × ℝ)), IsClosed A ∧ IsClosed B ∧
      ¬ IsClosed {p : ℝ × ℝ | ∃ x ∈ A, ∃ b ∈ B, p = (x + b.1, b.2)} := by
  refine ⟨univ, {p | p.1 * p.2 = 1}, isClosed_univ,
    isClosed_eq (by fun_prop) continuous_const, fun h => ?_⟩
  have h1 : {p : ℝ × ℝ | ∃ x ∈ (univ : Set ℝ), ∃ b ∈ {p : ℝ × ℝ | p.1 * p.2 = 1},
      p = (x + b.1, b.2)} = {p | p.2 ≠ 0} := by
    ext ⟨a, c⟩
    constructor
    · rintro ⟨x, -, ⟨y, z⟩, hb, hp⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj hp
      exact right_ne_zero_of_mul_eq_one (show y * c = 1 from hb)
    · intro (hc : c ≠ 0)
      exact ⟨a - c⁻¹, mem_univ _, (c⁻¹, c), inv_mul_cancel₀ hc, by simp⟩
  rw [h1] at h
  have h2 : IsClosed {z : ℝ | z ≠ 0} := h.preimage (Continuous.prodMk_right (0 : ℝ))
  have h3 := h2.isOpen_compl
  rw [show {z : ℝ | z ≠ 0}ᶜ = {0} by ext; simp] at h3
  exact not_isOpen_singleton (0 : ℝ) h3

/-- The action `(n, z) ↦ exp (2πinλ) z` of `ℤ` on the circle. The group `ℤ` is written
multiplicatively. -/
noncomputable abbrev rotationMulAction (lam : ℝ) : MulAction (Multiplicative ℤ) Circle where
  smul n z := Circle.exp (2 * Real.pi * lam) ^ n.toAdd * z
  one_smul z := by change _ ^ (0 : ℤ) * z = z; simp
  mul_smul m n z := by
    change _ ^ (m.toAdd + n.toAdd) * z = _ ^ m.toAdd * (_ ^ n.toAdd * z)
    rw [zpow_add, mul_assoc]

theorem circleExp_zpow_ne_one {lam : ℝ} (hlam : Irrational lam) {n : ℤ} (hn : n ≠ 0) :
    Circle.exp (2 * Real.pi * lam) ^ n ≠ 1 := by
  rw [← Circle.exp_zsmul, zsmul_eq_mul, ne_eq, Circle.exp_eq_one]
  rintro ⟨m, hm⟩
  refine (hlam.intCast_mul hn).ne_int m (mul_right_cancel₀ (b := 2 * Real.pi) (by positivity) ?_)
  rw [← hm]
  ring

/-- **Exercise I.(3.25).4** (p. 30). Let `λ` be irrational. The action `(n, z) ↦ exp (2πinλ) z` of
the discrete group `G = ℤ` on the circle is continuous and free, and for no point `z` is the
canonical map `G/G_z → G z` a homeomorphism. -/
theorem exercise_I_3_25_4 {lam : ℝ} (hlam : Irrational lam) :
    letI := rotationMulAction lam
    ContinuousSMul (Multiplicative ℤ) Circle ∧
      (∀ z : Circle, stabilizer (Multiplicative ℤ) z = ⊥) ∧
      ∀ z : Circle, ¬ IsHomeomorph (orbitEquivQuotientStabilizer (Multiplicative ℤ) z).symm := by
  let := rotationMulAction lam
  have hfree : ∀ (n : Multiplicative ℤ) (z : Circle), n • z = z → n = 1 := fun n z h => by
    by_contra hn
    exact circleExp_zpow_ne_one hlam (n := n.toAdd) (fun h0 => hn h0)
      (mul_eq_right.1 (show Circle.exp (2 * Real.pi * lam) ^ n.toAdd * z = z from h))
  refine ⟨⟨continuous_prod_of_discrete_left.2 fun n => ?_⟩, fun z => ?_, fun z hz => ?_⟩
  · change Continuous fun z : Circle => Circle.exp (2 * Real.pi * lam) ^ n.toAdd * z
    exact continuous_const_mul _
  · exact (Subgroup.eq_bot_iff_forall _).2 fun n hn => hfree n z hn
  · have h0 : DiscreteTopology (Multiplicative ℤ ⧸ stabilizer (Multiplicative ℤ) z) :=
      QuotientGroup.discreteTopology (isOpen_discrete _)
    have h1 : DiscreteTopology (orbit (Multiplicative ℤ) z) :=
      hz.homeomorph.symm.isEmbedding.discreteTopology
    let Γ := Subgroup.zpowers (Circle.exp (2 * Real.pi * lam))
    let φ : Γ → orbit (Multiplicative ℤ) z := fun γ => ⟨γ * z, by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 γ.2
      exact ⟨Multiplicative.ofAdd n, by rw [← hn]; rfl⟩⟩
    have hφ : Continuous φ := Continuous.subtype_mk (by fun_prop) _
    have h2 : DiscreteTopology Γ := .of_continuous_injective hφ fun a b hab =>
      Subtype.ext (mul_right_cancel (congrArg Subtype.val hab))
    have h3 : CompactSpace Γ :=
      isCompact_iff_compactSpace.1 (Γ.isClosed_of_discreteTopology.isCompact)
    have h4 : Finite Γ := finite_of_compact_of_discrete
    obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.1 (finite_zpowers.1 h4)
    exact circleExp_zpow_ne_one hlam (n := n) (by exact_mod_cast hn.ne') (by simpa using hn1)

end Circle

section Torus

/-- **Exercise I.(3.25).5** (p. 30). Let `λ` be irrational and let `H` be the image of the line
`{(x, λ x)}` in the torus `G = ℝ²/ℤ²`. The subgroup `H` is dense in `G`, the orbit space `G/H` is
not Hausdorff, and no isotropy group of the `G`-space `G/H` is closed in `G`. -/
theorem exercise_I_3_25_5 {lam : ℝ} (hlam : Irrational lam) :
    ∃ H : AddSubgroup (UnitAddCircle × UnitAddCircle),
      (∀ p, p ∈ H ↔ ∃ x : ℝ, ((x : UnitAddCircle), ((lam * x : ℝ) : UnitAddCircle)) = p) ∧
      Dense (H : Set (UnitAddCircle × UnitAddCircle)) ∧
      ¬ T2Space ((UnitAddCircle × UnitAddCircle) ⧸ H) ∧
      ∀ q : (UnitAddCircle × UnitAddCircle) ⧸ H,
        ¬ IsClosed (AddAction.stabilizer (UnitAddCircle × UnitAddCircle) q :
          Set (UnitAddCircle × UnitAddCircle)) := by
  let φ : ℝ →+ UnitAddCircle × UnitAddCircle :=
    { toFun := fun x => ((x : UnitAddCircle), ((lam * x : ℝ) : UnitAddCircle))
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add] }
  have hdense : Dense (φ.range : Set (UnitAddCircle × UnitAddCircle)) := by
    rintro ⟨a, b⟩
    induction a using QuotientAddGroup.induction_on with | H a =>
    induction b using QuotientAddGroup.induction_on with | H b =>
    have hint : ∀ m : ℤ, ((m : ℝ) : UnitAddCircle) = 0 := fun m =>
      (AddCircle.coe_eq_zero_iff 1).2 ⟨m, by simp⟩
    let ψ : ℝ → UnitAddCircle × UnitAddCircle := fun u => ((a : UnitAddCircle),
      ((lam * a + u : ℝ) : UnitAddCircle))
    have hψ : Continuous ψ := continuous_const.prodMk
      ((AddCircle.continuous_mk' 1).comp (by fun_prop))
    have hd : Dense (AddSubgroup.closure {lam, 1} : Set ℝ) :=
      dense_addSubgroupClosure_pair_iff.2 (by simpa using hlam)
    have hsub : (AddSubgroup.closure {lam, 1} : Set ℝ) ⊆ ψ ⁻¹' closure φ.range := by
      intro u hu
      obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hu
      refine subset_closure ⟨a + m, Prod.ext ?_ ?_⟩
      · change ((a + m : ℝ) : UnitAddCircle) = a
        rw [AddCircle.coe_add, hint, add_zero]
      · change ((lam * (a + m) : ℝ) : UnitAddCircle) =
          ((lam * a + (m • lam + n • (1 : ℝ)) : ℝ) : UnitAddCircle)
        rw [show lam * a + (m • lam + n • (1 : ℝ)) = lam * (a + m) + n by simp; ring,
          AddCircle.coe_add (p := 1) (lam * (a + m)), hint, add_zero]
    have huniv := (isClosed_closure.preimage hψ).closure_subset_iff.2 hsub
    rw [hd.closure_eq] at huniv
    have := huniv (mem_univ (b - lam * a))
    simpa [ψ] using this
  have hne : φ.range ≠ ⊤ := fun htop => by
    obtain ⟨x, hx⟩ : ((0 : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)) ∈ φ.range :=
      htop ▸ AddSubgroup.mem_top _
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 (congrArg Prod.fst hx)
    have hn' : (n : ℝ) = x := by simpa using hn
    have h2 : ((lam * x - 1 / 2 : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrArg Prod.snd hx
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h2
    have hm' : lam * n = (2 * m + 1 : ℤ) / (2 : ℤ) := by
      rw [hn']
      push_cast
      have : (m : ℝ) = lam * x - 1 / 2 := by simpa using hm
      linarith
    rcases eq_or_ne n 0 with rfl | hn0
    · have h3 : ((2 * m + 1 : ℤ) : ℝ) = 0 := by
        have := hm'
        simp only [Int.cast_zero, mul_zero] at this
        push_cast at this ⊢
        linarith
      have h4 : 2 * m + 1 = 0 := by exact_mod_cast h3
      omega
    · refine (hlam.mul_intCast hn0).ne_rat (((2 * m + 1 : ℤ) : ℚ) / (2 : ℤ)) ?_
      rw [hm']
      push_cast
      ring
  have hncl : ¬ IsClosed (φ.range : Set (UnitAddCircle × UnitAddCircle)) := fun hcl =>
    hne (SetLike.coe_injective (hcl.closure_eq.symm.trans hdense.closure_eq))
  refine ⟨φ.range, fun p => Iff.rfl, hdense, fun h => hncl ?_, fun q => ?_⟩
  · have h1 : (φ.range : Set (UnitAddCircle × UnitAddCircle)) =
        (QuotientAddGroup.mk : _ → (UnitAddCircle × UnitAddCircle) ⧸ φ.range) ⁻¹' {0} := by
      ext p
      exact (QuotientAddGroup.eq_zero_iff p).symm
    rw [h1]
    exact isClosed_singleton.preimage QuotientAddGroup.continuous_mk
  · have h1 : AddAction.stabilizer (UnitAddCircle × UnitAddCircle) q = φ.range := by
      ext g
      induction q using QuotientAddGroup.induction_on with | H x =>
      rw [AddAction.mem_stabilizer_iff]
      change ((g + x : UnitAddCircle × UnitAddCircle) : _ ⧸ φ.range) = x ↔ _
      rw [QuotientAddGroup.mk_add, add_eq_right, QuotientAddGroup.eq_zero_iff]
    rwa [h1]

end Torus

section Interval

/-- **Exercise I.(3.25).9** (p. 30). A compact group with an effective action on `[0, 1)` is
trivial. -/
theorem exercise_I_3_25_9 {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MulAction G (Ico (0 : ℝ) 1)] [ContinuousSMul G (Ico (0 : ℝ) 1)]
    [FaithfulSMul G (Ico (0 : ℝ) 1)] : Subsingleton G :=
  TopComb.subsingleton_of_faithfulSMul_Ico

/-- **Exercise I.(3.25).10** (p. 30). Let the compact group `G` act effectively on `[0, 1]`. Either
`G` is trivial, or `G` is isomorphic to `ℤ/2` (given as `{1, -1}`) and the action is isomorphic to
`x ↦ 1 - x`. -/
theorem exercise_I_3_25_10 {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MulAction G unitInterval] [ContinuousSMul G unitInterval] [FaithfulSMul G unitInterval] :
    Subsingleton G ∨ ∃ (e : G ≃* ℤˣ) (h : unitInterval ≃ₜ unitInterval), ∀ (g : G) x,
      (h (g • x) : ℝ) = if e g = 1 then (h x : ℝ) else 1 - h x := by
  refine TopComb.subsingleton_or_exists_reflection.imp id fun ⟨e, h, heh⟩ => ⟨e, h, fun g x => ?_⟩
  rw [heh]
  split_ifs <;> simp

/-- **Exercise I.(3.25).11** (p. 30). The homeomorphism group of `[0, 1]` with the compact-open
topology has two components, namely the component of the identity and its complement, and the
component of the identity is contractible. -/
theorem exercise_I_3_25_11 :
    (∃ s : TopComb.CompactOpenHomeo unitInterval, connectedComponent s =
      (connectedComponent (1 : TopComb.CompactOpenHomeo unitInterval))ᶜ) ∧
      ContractibleSpace (connectedComponent (1 : TopComb.CompactOpenHomeo unitInterval)) := by
  rw [TopComb.connectedComponent_one_unitInterval]
  exact ⟨⟨_, TopComb.connectedComponent_reflection_unitInterval⟩, inferInstance⟩

end Interval

section Rotations

open Matrix

/-- The unit sphere `S²`, as the space of the vectors `x ∈ ℝ³` with `x · x = 1`. -/
abbrev UnitVectors : Type :=
  {x : Fin 3 → ℝ // x ⬝ᵥ x = 1}

/-- The standard action of `SO(3)` on `S²`, `(A, x) ↦ A x`. -/
abbrev rotationSphereMulAction : MulAction (specialOrthogonalGroup (Fin 3) ℝ) UnitVectors where
  smul A x := ⟨A.1 *ᵥ x.1, by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      (mem_orthogonalGroup_iff' _ _).1 (mem_specialOrthogonalGroup_iff.1 A.2).1, one_mulVec, x.2]⟩
  one_smul x := Subtype.ext (one_mulVec _)
  mul_smul A B x := Subtype.ext (by
    change (A.1 * B.1) *ᵥ x.1 = A.1 *ᵥ (B.1 *ᵥ x.1)
    rw [mulVec_mulVec])

/-- **Exercise I.(3.25).20 (ii)** (p. 31). For the standard action of `SO(3)` on `S²`, the fixed
point set of the trivial subgroup is `S²`, and it is not the fixed point set of an isotropy group:
the rotation by the angle `π` about the axis through `x` fixes `x` and moves other points. -/
theorem exercise_I_3_25_20_ii :
    letI := rotationSphereMulAction
    fixedPoints (⊥ : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) UnitVectors = univ ∧
      ∀ x : UnitVectors,
        fixedPoints (stabilizer (specialOrthogonalGroup (Fin 3) ℝ) x) UnitVectors ≠
          fixedPoints (⊥ : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) UnitVectors := by
  let := rotationSphereMulAction
  have h0 : fixedPoints (⊥ : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) UnitVectors = univ :=
    eq_univ_of_forall fun x => fun ⟨g, hg⟩ => by
      obtain rfl := Subgroup.mem_bot.1 hg
      exact one_smul _ x
  refine ⟨h0, fun x hx => ?_⟩
  have hx1 : x.1 0 * x.1 0 + x.1 1 * x.1 1 + x.1 2 * x.1 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using x.2
  obtain ⟨a, ha⟩ : ∃ a, a = x.1 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = x.1 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = x.1 2 := ⟨_, rfl⟩
  rw [← ha, ← hb, ← hc] at hx1
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![2 * a * a - 1, 2 * a * b, 2 * a * c;
    2 * b * a, 2 * b * b - 1, 2 * b * c; 2 * c * a, 2 * c * b, 2 * c * c - 1]
  have hA : A ∈ specialOrthogonalGroup (Fin 3) ℝ := by
    refine mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
      · linear_combination 4 * a * a * hx1
      · linear_combination 4 * a * b * hx1
      · linear_combination 4 * a * c * hx1
      · linear_combination 4 * b * a * hx1
      · linear_combination 4 * b * b * hx1
      · linear_combination 4 * b * c * hx1
      · linear_combination 4 * c * a * hx1
      · linear_combination 4 * c * b * hx1
      · linear_combination 4 * c * c * hx1
    · simp [A, det_fin_three]
      linear_combination 2 * hx1
  have hAx : (⟨A, hA⟩ : specialOrthogonalGroup (Fin 3) ℝ) • x = x := by
    refine Subtype.ext (funext fun i => ?_)
    change (A *ᵥ x.1) i = x.1 i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three, ← ha, ← hb, ← hc]
    · linear_combination 2 * a * hx1
    · linear_combination 2 * b * hx1
    · linear_combination 2 * c * hx1
  have hdiag : ∀ i, A i i = 1 := fun i => by
    have hmem : (⟨Pi.single i 1, by simp⟩ : UnitVectors) ∈
        fixedPoints (stabilizer (specialOrthogonalGroup (Fin 3) ℝ) x) UnitVectors := by
      rw [hx, h0]
      trivial
    have h1 := congrArg Subtype.val (hmem ⟨⟨A, hA⟩, hAx⟩)
    have h2 : A *ᵥ Pi.single i 1 = Pi.single i 1 := h1
    simpa using congrFun h2 i
  have h1 := hdiag 0
  have h2 := hdiag 1
  have h3 := hdiag 2
  simp [A] at h1 h2 h3
  linarith

end Rotations

section IsometryGroups

/-- Two copies of the real line. -/
@[ext]
structure TwoLines where
  /-- The number of the line. -/
  line : Bool
  /-- The coordinate on the line. -/
  coord : ℝ

namespace TwoLines

/-- The metric on two copies of the real line: the distance of two points on the same line is
`min (|x - y|, 1)`, and points on different lines have distance `1`. -/
noncomputable instance : MetricSpace TwoLines where
  dist p q := if p.line = q.line then min |p.coord - q.coord| 1 else 1
  dist_self p := by simp
  dist_comm p q := by simp only [eq_comm (a := p.line), abs_sub_comm p.coord]
  dist_triangle p q r := by
    have h := abs_sub_le p.coord q.coord r.coord
    have h1 := abs_nonneg (p.coord - q.coord)
    have h2 := abs_nonneg (q.coord - r.coord)
    obtain ⟨a, x⟩ := p
    obtain ⟨b, y⟩ := q
    obtain ⟨c, z⟩ := r
    cases a <;> cases b <;> cases c <;> simp at h h1 h2 ⊢ <;> grind
  eq_of_dist_eq_zero := fun {p q} h => by
    split_ifs at h with h1
    · rcases min_eq_iff.1 h with h2 | h2
      · exact TwoLines.ext h1 (sub_eq_zero.1 (abs_eq_zero.1 h2.1))
      · exact absurd h2.1 one_ne_zero
    · exact absurd h one_ne_zero

theorem dist_def (p q : TwoLines) :
    dist p q = if p.line = q.line then min |p.coord - q.coord| 1 else 1 :=
  rfl

/-- The space of two lines is homeomorphic to the product of a discrete space with two points and
`ℝ`. -/
def homeomorph : TwoLines ≃ₜ Bool × ℝ where
  toFun p := (p.line, p.coord)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h1 : IsLocallyConstant TwoLines.line := (IsLocallyConstant.iff_eventually_eq _).2 fun p =>
      Metric.eventually_nhds_iff.2 ⟨1, one_pos, fun q hq => by
        by_contra h
        rw [dist_def, ite_eq_right h] at hq
        exact lt_irrefl _ hq⟩
    refine h1.continuous.prodMk (Metric.continuous_iff.2 fun p ε hε =>
      ⟨min ε 1, by positivity, fun q hq => ?_⟩)
    rw [dist_def] at hq
    split_ifs at hq with h
    · change |q.coord - p.coord| < ε
      grind
    · exact absurd hq (not_lt.2 (min_le_right _ _))
  continuous_invFun := by
    refine continuous_prod_of_discrete_left.2 fun b => ?_
    change Continuous fun x : ℝ => (⟨b, x⟩ : TwoLines)
    refine Metric.continuous_iff.2 fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
    have h : dist (⟨b, y⟩ : TwoLines) ⟨b, x⟩ = min |y - x| 1 := by simp [dist_def]
    rw [h]
    exact (min_le_left _ _).trans_lt hy

/-- The isometry which translates the first line by `t` and fixes the second line. -/
def translate (t : ℝ) : TwoLines ≃ᵢ TwoLines where
  toFun p := ⟨p.line, if p.line then p.coord + t else p.coord⟩
  invFun p := ⟨p.line, if p.line then p.coord - t else p.coord⟩
  left_inv p := by obtain ⟨a, x⟩ := p; cases a <;> simp
  right_inv p := by obtain ⟨a, x⟩ := p; cases a <;> simp
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    obtain ⟨a, x⟩ := p
    obtain ⟨b, y⟩ := q
    cases a <;> cases b <;> simp [dist_def]

end TwoLines

/-- On **Exercise I.(3.25).26** (p. 31). The exercise states that the isometry group `I(X)` of a
locally compact metric space `X` with finitely many components acts properly on `X`. For spaces with
more than one component a further hypothesis on the metric is needed: let `X` be the space of two
lines, with `dist (x, y) = min (|x - y|, 1)` on each line and distance `1` between points of
different lines. Then `X` is a locally compact metric space with two components, and the isotropy
group in `I(X)`, with the compact-open topology, of a point on one line contains all translations of
the other line and is not compact. Hence `I(X)` does not act properly on `X`, by (3.19). -/
theorem exercise_I_3_25_26_twoLines :
    letI : TopologicalSpace (TwoLines ≃ᵢ TwoLines) :=
      .induced (fun f => (⟨f, f.continuous⟩ : C(TwoLines, TwoLines))) inferInstance
    LocallyCompactSpace TwoLines ∧
      (∀ p q : TwoLines, connectedComponent p = connectedComponent q ↔ p.line = q.line) ∧
      ¬ IsCompact {f : TwoLines ≃ᵢ TwoLines | f ⟨false, 0⟩ = ⟨false, 0⟩} := by
  let : TopologicalSpace (TwoLines ≃ᵢ TwoLines) :=
    .induced (fun f => (⟨f, f.continuous⟩ : C(TwoLines, TwoLines))) inferInstance
  have hc : Continuous TwoLines.line := continuous_fst.comp TwoLines.homeomorph.continuous
  refine ⟨TwoLines.homeomorph.isClosedEmbedding.locallyCompactSpace, fun p q => ⟨fun h => ?_,
    fun h => ?_⟩, fun hK => ?_⟩
  · have hq : q ∈ connectedComponent p := h ▸ mem_connectedComponent
    exact (isPreconnected_connectedComponent.constant hc.continuousOn mem_connectedComponent hq)
  · refine connectedComponent_eq (IsPreconnected.subset_connectedComponent (isPreconnected_range
      (f := fun x : ℝ => (⟨p.line, x⟩ : TwoLines)) ?_) ⟨p.coord, rfl⟩ ⟨q.coord, by rw [h]⟩)
    exact TwoLines.homeomorph.symm.continuous.comp (Continuous.prodMk_right p.line)
  · have h0 : Continuous fun f : TwoLines ≃ᵢ TwoLines =>
        (⟨f, f.continuous⟩ : C(TwoLines, TwoLines)) := continuous_induced_dom
    have hev : Continuous fun f : TwoLines ≃ᵢ TwoLines => |(f ⟨true, 0⟩).coord| :=
      (continuous_snd.comp TwoLines.homeomorph.continuous).abs.comp
        ((continuous_eval_const (F := C(TwoLines, TwoLines)) (⟨true, 0⟩ : TwoLines)).comp h0)
    obtain ⟨C, hC⟩ := (hK.image hev).bddAbove
    have h1 : |(TwoLines.translate (|C| + 1) ⟨true, 0⟩).coord| ≤ C :=
      hC ⟨TwoLines.translate (|C| + 1), by simp [TwoLines.translate], rfl⟩
    have h2 : |(TwoLines.translate (|C| + 1) ⟨true, 0⟩).coord| = |C| + 1 := by
      change |if true then (0 : ℝ) + (|C| + 1) else 0| = _
      simp only [ite_true, zero_add]
      exact abs_of_nonneg (by positivity)
    rw [h2] at h1
    linarith [le_abs_self C]

end IsometryGroups

section RiemannSphere

open Matrix MatrixGroups OnePoint

/-- The action of `SL(2, ℂ)` on the Riemann sphere by `(A, z) ↦ (a z + b) / (c z + d)`. -/
noncomputable abbrev moebiusMulAction : MulAction SL(2, ℂ) (OnePoint ℂ) :=
  MulAction.compHom (OnePoint ℂ) (Matrix.SpecialLinearGroup.toGL : SL(2, ℂ) →* GL (Fin 2) ℂ)

/-- A subgroup of `SL(2, ℂ)` which contains the matrices `(1 n; 0 1)`, `n ∈ ℕ`, does not act
properly on the Riemann sphere: the isotropy group of `∞` is not compact. -/
theorem not_properSMul_of_translations (Γ : Subgroup SL(2, ℂ))
    (hΓ : ∀ n : ℕ, ∃ g ∈ Γ, g.1 = !![1, (n : ℂ); 0, 1]) :
    letI := moebiusMulAction
    ¬ ProperSMul Γ (OnePoint ℂ) := by
  let := moebiusMulAction
  intro hp
  have hK := TopComb.ProperSMul.isCompact_stabilizer (G := Γ) (∞ : OnePoint ℂ)
  have hc : Continuous fun g : Γ => ‖g.1.1 0 1‖ := by fun_prop
  obtain ⟨C, hC⟩ := (hK.image hc).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt C
  obtain ⟨g, hg, hgn⟩ := hΓ n
  have hmem : (⟨g, hg⟩ : Γ) ∈ stabilizer Γ (∞ : OnePoint ℂ) := by
    change (Matrix.SpecialLinearGroup.toGL g : GL (Fin 2) ℂ) • (∞ : OnePoint ℂ) = ∞
    rw [OnePoint.smul_infty_eq_self_iff]
    change g.1 1 0 = 0
    simp [hgn]
  have := hC ⟨_, hmem, rfl⟩
  simp only [hgn] at this
  simp at this
  linarith

/-- **Exercise I.(3.25).27** (pp. 31–32). The action of `SL(2, ℂ)` on the Riemann sphere
`ℂ ∪ {∞}` by `z ↦ (a z + b) / (c z + d)` is continuous, and it is not proper. -/
theorem exercise_I_3_25_27 :
    letI := moebiusMulAction
    (∀ (A : SL(2, ℂ)) (z : ℂ), A 1 0 * z + A 1 1 ≠ 0 →
      A • (z : OnePoint ℂ) = ((A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) : ℂ)) ∧
      ContinuousSMul SL(2, ℂ) (OnePoint ℂ) ∧ ¬ ProperSMul SL(2, ℂ) (OnePoint ℂ) := by
  let := moebiusMulAction
  refine ⟨fun A z hz => ?_, ⟨?_⟩, fun hp => ?_⟩
  · change (Matrix.SpecialLinearGroup.toGL A : GL (Fin 2) ℂ) • (z : OnePoint ℂ) = _
    rw [OnePoint.smul_some_eq_ite, ite_eq_right]
    · rfl
    · exact hz
  · have h : Continuous (Matrix.SpecialLinearGroup.toGL : SL(2, ℂ) →* GL (Fin 2) ℂ) := by
      fun_prop
    exact (h.comp continuous_fst).smul continuous_snd
  · have : IsClosed ((⊤ : Subgroup SL(2, ℂ)) : Set SL(2, ℂ)) := isClosed_univ
    refine not_properSMul_of_translations ⊤ (fun n => ⟨⟨!![1, (n : ℂ); 0, 1], ?_⟩, trivial, rfl⟩)
      inferInstance
    simp [Matrix.det_fin_two]

/-- **Exercise I.(3.25).27**, the Picard group (p. 32). The group `SL(2, ℤ[i])` is a discrete
subgroup of `SL(2, ℂ)`, and its action on the Riemann sphere is not proper. -/
theorem exercise_I_3_25_27_picard :
    letI := moebiusMulAction
    DiscreteTopology (Matrix.SpecialLinearGroup.map (n := Fin 2) GaussianInt.toComplex).range ∧
      ¬ ProperSMul (Matrix.SpecialLinearGroup.map (n := Fin 2) GaussianInt.toComplex).range
        (OnePoint ℂ) := by
  let := moebiusMulAction
  refine ⟨discreteTopology_of_isOpen_singleton_one ?_, not_properSMul_of_translations _ fun n =>
    ⟨_, ⟨⟨!![1, (n : GaussianInt); 0, 1], by simp [Matrix.det_fin_two]⟩, rfl⟩, ?_⟩⟩
  · have hsmall : ∀ z w : GaussianInt, ‖(z : ℂ) - w‖ < 1 → z = w := fun z w h => by
      have h1 : ((z - w).norm : ℝ) < 1 := by
        rw [GaussianInt.intCast_real_norm, map_sub, Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg ((z : ℂ) - w)]
      have h2 : (z - w).norm = 0 :=
        le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h1)) (GaussianInt.norm_nonneg _)
      exact sub_eq_zero.1 ((GaussianInt.norm_eq_zero).1 h2)
    have ho : IsOpen {g : (Matrix.SpecialLinearGroup.map (n := Fin 2) GaussianInt.toComplex).range |
        ∀ i j, ‖g.1.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ < 1} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_lt (by fun_prop) continuous_const
    convert ho using 1
    ext ⟨g, ⟨A, rfl⟩⟩
    constructor
    · rintro h i j
      rw [mem_singleton_iff] at h
      rw [h]
      simp
    · intro h
      refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))
      have h1 : A.1 i j = (1 : Matrix (Fin 2) (Fin 2) GaussianInt) i j := hsmall _ _ (by
        have h2 : (((1 : Matrix (Fin 2) (Fin 2) GaussianInt) i j : GaussianInt) : ℂ) =
            (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
          simp only [Matrix.one_apply, apply_ite GaussianInt.toComplex, map_one, map_zero]
        rw [h2]
        exact h i j)
      change GaussianInt.toComplex (A.1 i j) = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      rw [h1]
      simp only [Matrix.one_apply, apply_ite GaussianInt.toComplex, map_one, map_zero]
  · ext i j
    change GaussianInt.toComplex (!![1, (n : GaussianInt); 0, 1] i j) = _
    fin_cases i <;> fin_cases j <;> simp

end RiemannSphere

end TomDieck
