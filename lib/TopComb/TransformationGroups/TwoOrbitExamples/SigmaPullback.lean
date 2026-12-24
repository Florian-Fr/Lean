module

public import TopComb.TransformationGroups.TwoOrbitExamples.PullbackSpaces
public import TopComb.TransformationGroups.TwoOrbitExamples.SigmaClassification
public import TopComb.TransformationGroups.OverHigherDisksTrivial
public import TopComb.ClassifyingSpaces.Circle.PowerLine
public import TopComb.TransformationGroups.Homogeneous
public import TopComb.Homotopy.DiskHomeomorphismCircle

/-!
# `Σ_k^{2n-1}` as a branched cyclic covering

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Example V.6.3
(pp. 258–260): for the map `f_k : D² → D²`, `z ↦ z^k`, `k ≥ 1`, the pull-back `f_k^* Σ_j^{2n-1}` is
`Σ_{jk}^{2n-1}`. So the `k`-th roots of unity act on `Σ_k^{2n-1} = f_k^* Σ_1^{2n-1}` over the
rotations of `D²`, commuting with `O(n)`.

* `TopComb.equivalent_of_natAbs_circleMapDegree_eq`: `O(n)`-spaces over `D²` with cross sections
  whose boundary maps have the same degree up to sign are equivalent.
* `TopComb.sigmaSpaceOver_pullback_equivalent`: `f_k^* Σ_j ≅ Σ_{jk}` over `D²`.
* `TopComb.exists_cyclic_action_sigmaSpace`: the action of `ℤ_k × O(n)` on `Σ_k^{2n-1}`; `ℤ_k`
  leaves the orbit over `0` pointwise fixed and is free on the other orbits.
  For `k ≥ 2`, `F(ℤ_k, Σ_k^{2n-1}) ≅ O(n)/O(n - 2)`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix TauCeti

open scoped TopComb.SecondClassification

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n)

/-! ### Equivalence from the degree -/

/-- **Boundary maps of the same degree up to sign give equivalent `O(n)`-spaces** (Bredon,
*Introduction to Compact Transformation Groups*, Example V.6.3 (p. 257)). -/
theorem equivalent_of_natAbs_circleMapDegree_eq {W W' : Type} [TopologicalSpace W]
    [MulAction (orthogonalGroup (Fin n) ℝ) W] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    [T2Space W] [TopologicalSpace W'] [MulAction (orthogonalGroup (Fin n) ℝ) W']
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W'] [T2Space W']
    {s : SpaceOver (diskOrbitStructure n) W} {s' : SpaceOver (diskOrbitStructure n) W'}
    {x : C(closedBall (0 : ℂ) 1, W)} {x' : C(closedBall (0 : ℂ) 1, W')}
    {g g' : C(Circle, OrthogonalNormalizerCosets hn)}
    (hx : s.IsCrossSection (orthogonalStabilizer_two_le_one hn) diskCollar x g)
    (hx' : s'.IsCrossSection (orthogonalStabilizer_two_le_one hn) diskCollar x' g')
    (h : (circleMapDegree (orthogonalCircle hn) g).natAbs =
      (circleMapDegree (orthogonalCircle hn) g').natAbs) : s.Equivalent s' := by
  have := t2Space_normalizerQuotient (isClosed_orthogonalStabilizer_two hn)
  have : T2Space (ProductRegular (orthogonalStabilizer n 2) diskCollar) :=
    TrivialPrincipal.homeomorph.symm.isEmbedding.t2Space
  obtain ⟨Ψ, -, hΨ, -⟩ := secondClassification_orthogonal_sigma hn
    (hasEquivariantCharts_productRegular (orthogonalStabilizer n 2) diskCollar)
  have h1 := (hΨ s x g hx).trans (h.trans (hΨ s' x' g' hx').symm)
  exact Quotient.exact (Ψ.injective h1)

/-! ### The maps `z ↦ z^k` -/

/-- **The map `f_k : D² → D²`, `z ↦ z^k`.** -/
def diskPow (k : ℕ) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨(z : ℂ) ^ k, by
    rw [mem_closedBall_zero_iff, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)⟩, by fun_prop⟩

theorem coe_diskPow (k : ℕ) (z : closedBall (0 : ℂ) 1) : (diskPow k z : ℂ) = (z : ℂ) ^ k :=
  rfl

theorem norm_diskPow_eq_one_iff {k : ℕ} (hk : k ≠ 0) (z : closedBall (0 : ℂ) 1) :
    ‖(diskPow k z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  rw [coe_diskPow, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) hk]

theorem diskOrbitStructure_diskPow {k : ℕ} (hk : k ≠ 0) (z : closedBall (0 : ℂ) 1) :
    diskOrbitStructure n z = diskOrbitStructure n (diskPow k z) := by
  simp only [diskOrbitStructure, norm_diskPow_eq_one_iff hk]

theorem forall_ne_diskCollar_iff (z : closedBall (0 : ℂ) 1) :
    (∀ b, z ≠ diskCollar.onI (b, 0)) ↔ ‖(z : ℂ)‖ ≠ 1 := by
  constructor
  · intro h h1
    exact h ⟨z, mem_sphere_zero_iff_norm.2 h1⟩
      (Subtype.ext (coe_diskCollar_onI_zero ⟨z, mem_sphere_zero_iff_norm.2 h1⟩).symm)
  · rintro h b rfl
    exact h (by rw [coe_diskCollar_onI_zero, Circle.norm_coe])

/-- **`f_k^* Σ_j^{2n-1} ≅ Σ_{jk}^{2n-1}`** as `O(n)`-spaces over `D²`, `k ≥ 1` (Bredon,
*Introduction to Compact Transformation Groups*, Example V.6.3 (pp. 258–260)). -/
theorem sigmaSpaceOver_pullback_equivalent {k : ℕ} (hk : k ≠ 0) (j : ℤ) :
    ((sigmaSpaceOver hn j).pullback (diskPow k) (diskOrbitStructure_diskPow hk)).Equivalent
      (sigmaSpaceOver hn (j * k)) := by
  have h1 := (isCrossSection_sigmaSection hn j).pullback (c' := diskCollar) (diskPow k)
    (diskOrbitStructure_diskPow hk) ⟨fun z => z ^ (k : ℤ), continuous_zpow _⟩ (fun b => by
      refine Subtype.ext ?_
      rw [coe_diskPow, coe_diskCollar_onI_zero, coe_diskCollar_onI_zero, ContinuousMap.coe_mk,
        zpow_natCast, Circle.coe_pow]) fun y hy => by
      rw [forall_ne_diskCollar_iff] at hy ⊢
      rwa [Ne, norm_diskPow_eq_one_iff hk]
  refine equivalent_of_natAbs_circleMapDegree_eq hn h1 (isCrossSection_sigmaSection hn _) ?_
  have h2 : circleMapDegree (orthogonalCircle hn) ((sigmaBoundaryMap hn j).comp
      ⟨fun z => z ^ (k : ℤ), continuous_zpow _⟩) = -j * k := by
    rw [circleMapDegree, ← ContinuousMap.comp_assoc, circleDegree_comp,
      ContinuousMap.circleDegree_zpow]
    exact congrArg (· * (k : ℤ)) (circleMapDegree_sigmaBoundaryMap hn j)
  rw [h2, circleMapDegree_sigmaBoundaryMap, neg_mul]

/-! ### The action of the `k`-th roots of unity -/

/-- The rotation `z ↦ ζ z` of `D²`. -/
def diskRotation (ζ : Circle) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨ζ * z, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 z.2⟩, by fun_prop⟩

theorem diskPow_diskRotation {k : ℕ} (ζ : circleRoots k) (z : closedBall (0 : ℂ) 1) :
    diskPow k (diskRotation ζ z) = diskPow k z := by
  refine Subtype.ext ?_
  change ((ζ : Circle) * (z : ℂ)) ^ k = (z : ℂ) ^ k
  rw [mul_pow, ← Circle.coe_pow, mem_circleRoots.1 ζ.2, Circle.coe_one, one_mul]

theorem exists_circleRoots_ne_one {k : ℕ} (hk : 2 ≤ k) : ∃ ζ : circleRoots k, ζ ≠ 1 := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  refine ⟨⟨Circle.exp (2 * Real.pi / k), ?_⟩, fun h => ?_⟩
  · rw [mem_circleRoots, ← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hk0, Circle.exp_two_pi]
  · obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (congrArg Subtype.val h)
    have h1 : (m : ℝ) * k = 1 := by
      have h2 : 2 * Real.pi * (m * k) = 2 * Real.pi * 1 := by
        rw [div_eq_iff hk0] at hm
        linear_combination -hm
      exact mul_left_cancel₀ (by positivity) h2
    have h3 : m * (k : ℤ) = 1 := by exact_mod_cast h1
    have h4 := Int.eq_one_or_neg_one_of_mul_eq_one' h3
    omega

/-- **The orbit over a point with isotropy group `H` is `G/H`** (Proposition I.4.1 of Bredon,
*Introduction to Compact Transformation Groups*). -/
theorem SpaceOver.exists_homeomorph_fiber {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {X : Type*} [TopologicalSpace X] {τ : X → OrbitType G}
    {W : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
    (s : SpaceOver τ W) (w : W) {H : Subgroup G} (hH : stabilizer G w = H) {F : Set W}
    (hF : ∀ w', w' ∈ F ↔ s.proj w' = s.proj w) :
    ∃ e : G ⧸ H ≃ₜ F, ∀ g : G, (e (g : G ⧸ H) : W) = g • w := by
  subst hH
  have h : orbit G w = F := by
    ext w'
    rw [hF]
    constructor
    · rintro ⟨g, rfl⟩
      exact s.proj_smul g w
    · intro h
      exact s.mem_orbit_of_proj_eq h.symm
  exact ⟨(quotientStabilizerHomeomorphOrbit w).trans (Homeomorph.setCongr h),
    fun g => quotientStabilizerHomeomorphOrbit_mk w g⟩

/-- **The action of `ℤ_k × O(n)` on `Σ_k^{2n-1}`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.6.3 (pp. 259–260)), `k ≥ 1`, `n ≥ 2`. The group `ℤ_k` of the
`k`-th roots of unity acts on `Σ_k^{2n-1}`, commuting with `O(n)`, over the rotations `z ↦ ζ z` of
`D² = Σ_k^{2n-1}/O(n)`. It leaves each point of the orbit over `0` fixed, and it takes no other
point into itself (and no other orbit) by a nontrivial element. For `k ≥ 2` the fixed set of `ℤ_k`
is `O(n)/O(n - 2)`. -/
theorem exists_cyclic_action_sigmaSpace {k : ℕ} (hk : k ≠ 0) :
    ∃ (_ : MulAction (circleRoots k) (SigmaSpace n k)),
      ContinuousSMul (circleRoots k) (SigmaSpace n k) ∧
      (∀ (ζ : circleRoots k) (A : orthogonalGroup (Fin n) ℝ) (w : SigmaSpace n k),
        ζ • A • w = A • ζ • w) ∧
      (∀ (ζ : circleRoots k) (w : SigmaSpace n k),
        ((sigmaSpaceOver hn k).proj (ζ • w) : ℂ) = ζ * (sigmaSpaceOver hn k).proj w) ∧
      (∀ (ζ : circleRoots k) (w : SigmaSpace n k),
        ζ • w = w ↔ ζ = 1 ∨ ((sigmaSpaceOver hn k).proj w : ℂ) = 0) ∧
      (2 ≤ k → ∃ e : orthogonalGroup (Fin n) ℝ ⧸ orthogonalStabilizer n 2 ≃ₜ
        fixedPoints (circleRoots k) (SigmaSpace n k),
          ∀ (A : orthogonalGroup (Fin n) ℝ) q, (e (A • q) : SigmaSpace n k) = A • (e q).1) := by
  have he : ((sigmaSpaceOver hn 1).pullback (diskPow k) (diskOrbitStructure_diskPow hk)).Equivalent
      (sigmaSpaceOver hn k) := by
    have := sigmaSpaceOver_pullback_equivalent hn hk 1
    rwa [one_mul] at this
  obtain ⟨θ, hθ⟩ := he.symm
  let R (ζ : circleRoots k) := (sigmaSpaceOver hn 1).pullbackMap (diskPow k) (diskRotation ζ)
    (diskPow_diskRotation ζ)
  let act (ζ : circleRoots k) (w : SigmaSpace n k) : SigmaSpace n k := θ.symm (R ζ (θ w))
  have hθact : ∀ ζ w, θ (act ζ w) = R ζ (θ w) := fun ζ w => θ.apply_symm_apply _
  let F := Pullback.fst ((sigmaSpaceOver hn 1).classifyingMap (diskPow k))
  have hact : Continuous fun p : circleRoots k × SigmaSpace n k => act p.1 p.2 := by
    have h1 : Continuous fun p : circleRoots k × SigmaSpace n k => F (θ p.2) :=
      F.continuous.comp (θ.continuous.comp continuous_snd)
    have h3 : Continuous fun ζ : circleRoots k => ((ζ : Circle) : ℂ) := by fun_prop
    have h2 : Continuous fun p : circleRoots k × SigmaSpace n k =>
        diskRotation p.1 (F (θ p.2)) :=
      Continuous.subtype_mk ((h3.comp continuous_fst).mul (continuous_subtype_val.comp h1)) _
    exact θ.symm.continuous.comp (Continuous.subtype_mk (h2.prodMk
      ((Pullback.snd _).continuous.comp (θ.continuous.comp continuous_snd))) _)
  let _ : MulAction (circleRoots k) (SigmaSpace n k) :=
    { smul := act
      one_smul := fun w => by
        refine θ.injective ((hθact 1 w).trans (Pullback.ext (Subtype.ext ?_) rfl))
        exact one_mul _
      mul_smul := fun ζ ζ' w => by
        refine θ.injective ((hθact _ w).trans ?_)
        refine Eq.trans ?_ ((hθact ζ (act ζ' w)).trans (congrArg (R ζ) (hθact ζ' w))).symm
        exact Pullback.ext (Subtype.ext (mul_assoc _ _ _)) rfl }
  have hsmul : ∀ (ζ : circleRoots k) (w : SigmaSpace n k), θ (ζ • w) = R ζ (θ w) := hθact
  have hproj : ∀ w : SigmaSpace n k, F (θ w) = (sigmaSpaceOver hn k).proj w := hθ
  have hfix : ∀ (ζ : circleRoots k) (w : SigmaSpace n k),
      ζ • w = w ↔ ζ = 1 ∨ ((sigmaSpaceOver hn k).proj w : ℂ) = 0 := fun ζ w => by
    have hinj : ζ • w = w ↔ θ (ζ • w) = θ w := ⟨fun h => congrArg θ h, fun h => θ.injective h⟩
    rw [← hproj, hinj, hsmul]
    constructor
    · intro h
      have h1 : ((ζ : Circle) : ℂ) * (F (θ w) : ℂ) = F (θ w) :=
        congrArg (fun z => (F z : ℂ)) h
      by_cases h2 : (F (θ w) : ℂ) = 0
      · exact Or.inr h2
      · exact Or.inl (Subtype.ext (Circle.ext ((mul_eq_right₀ h2).1 h1)))
    · rintro (rfl | h)
      · exact Pullback.ext (Subtype.ext (one_mul _)) rfl
      · refine Pullback.ext (Subtype.ext ?_) rfl
        change ((ζ : Circle) : ℂ) * (F (θ w) : ℂ) = F (θ w)
        rw [h, mul_zero]
  refine ⟨inferInstance, ⟨?_⟩, fun ζ A w => ?_, fun ζ w => ?_, hfix, fun hk2 => ?_⟩
  · exact hact
  · refine θ.injective ?_
    change θ (ζ • A • w) = θ (A • ζ • w)
    rw [hsmul, θ.map_smul, θ.map_smul, hsmul]
    rfl
  · rw [← hproj, ← hproj, hsmul]
    rfl
  · let o : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
    have ho : ∀ b, o ≠ diskCollar.onI (b, 0) :=
      (forall_ne_diskCollar_iff o).2 (by simp [o])
    have hx := isCrossSection_sigmaSection hn k
    obtain ⟨ζ, hζ⟩ := exists_circleRoots_ne_one hk2
    obtain ⟨e, he⟩ := (sigmaSpaceOver hn k).exists_homeomorph_fiber (sigmaSection hn k o)
      (hx.stabilizer_eq o ho) (F := fixedPoints (circleRoots k) (SigmaSpace n k)) fun w => by
        rw [hx.proj_apply, mem_fixedPoints]
        constructor
        · intro h
          exact Subtype.ext (((hfix ζ w).1 (h ζ)).resolve_left hζ)
        · intro h ζ'
          exact (hfix ζ' w).2 (Or.inr (congrArg Subtype.val h))
    refine ⟨e, fun A q => ?_⟩
    obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MulAction.Quotient.smul_mk, he, he, smul_eq_mul, mul_smul]

end TopComb
