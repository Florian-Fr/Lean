module

public import TopComb.TransformationGroups.KnotSpaceFundamental
public import TopComb.TransformationGroups.LensClassificationTheorem

/-!
# Spaces of Gram matrices over the disk

Let `S` be a family of Gram matrices over the unit disk `D² ⊆ ℂ`, of rank one on the circle `S¹` and
of rank two inside. The `O(n)`-space `W(S)` over `D²` has orbit types `O(n)/O(n - 1)` on `S¹` and
`O(n)/O(n - 2)` inside, and is determined by the absolute value of the degree of the angle
`S¹ → S¹` of `S` (`TopComb.gramSpaceOver_disk_equivalent_iff`). By Theorem V.6.4 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 260, it is one of the
spaces `Σ_k^{2n-1}`, `k ≥ 0`, and `k` is the absolute value of the degree
(`TopComb.sigmaSpace_equivalent_gramSpace_iff`). For the proof the Brieskorn manifold
`W_k^{2n-1}` is written as `W(S)`, `S` with the angle `y ↦ -y^k` (`TopComb.exists_brieskornFamily`).
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Metric

namespace TopComb

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-- The circle `S¹` in the disk `D²`. -/
def diskCircle : Set (closedBall (0 : ℂ) 1) := {y | ‖(y : ℂ)‖ = 1}

theorem isClosed_diskCircle : IsClosed diskCircle := isClosed_eq (by fun_prop) continuous_const

theorem knotStructure_diskCircle (n : ℕ) :
    knotStructure n diskCircle ∅ = diskOrbitStructure n := by
  funext y
  rw [knotStructure, ite_eq_right (notMem_empty y)]
  rfl

/-- The homeomorphism of the circle onto `S¹ ⊆ D²`. -/
def diskCircleHomeomorph : Circle ≃ₜ ↥(diskCircle \ ∅) where
  toFun z := ⟨⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩, z.norm_coe, id⟩
  invFun y := ⟨y.1.1, mem_sphere_zero_iff_norm.2 y.2.1⟩
  left_inv z := rfl
  right_inv y := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {n : ℕ} (hn : 2 ≤ n) {S S' : C(closedBall (0 : ℂ) 1, gramCone)}

/-- **The degree of the angle** of a family over the disk on the boundary circle. -/
def diskDegree (h : IsGramFamily diskCircle ∅ S) : ℤ :=
  ((gramAngle h).comp (diskCircleHomeomorph : C(Circle, ↥(diskCircle \ ∅)))).circleDegree

theorem homotopic_iff_diskDegree {γ δ : C(↥(diskCircle \ ∅), Circle)} :
    γ.Homotopic δ ↔ (γ.comp (diskCircleHomeomorph : C(Circle, ↥(diskCircle \ ∅)))).circleDegree =
      (δ.comp (diskCircleHomeomorph : C(Circle, ↥(diskCircle \ ∅)))).circleDegree := by
  rw [← ContinuousMap.homotopic_iff_circleDegree_eq]
  refine ⟨fun h => h.comp (.refl _), fun h => ?_⟩
  have h₁ := h.comp (.refl (diskCircleHomeomorph.symm : C(↥(diskCircle \ ∅), Circle)))
  have h₂ : (diskCircleHomeomorph : C(Circle, ↥(diskCircle \ ∅))).comp
      (diskCircleHomeomorph.symm : C(↥(diskCircle \ ∅), Circle)) = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => diskCircleHomeomorph.apply_symm_apply x
  rwa [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, h₂, ContinuousMap.comp_id,
    ContinuousMap.comp_id] at h₁

theorem isPreconnected_compl_diskCircle : IsPreconnected diskCircleᶜ := by
  refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
  convert (convex_ball (0 : ℂ) 1).isPreconnected using 1
  ext y
  rw [mem_ball_zero_iff]
  exact ⟨fun ⟨x, hx, h⟩ => h ▸ lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) hx,
    fun h => ⟨⟨y, mem_closedBall_zero_iff.2 h.le⟩, h.ne, rfl⟩⟩

/-- **Classification over the disk by the degree**: `W(S) ≅ W(S')` over `D²` if and only if the
degrees of the angles on `S¹` agree up to sign. -/
theorem gramSpaceOver_disk_equivalent_iff (h : IsGramFamily diskCircle ∅ S)
    (h' : IsGramFamily diskCircle ∅ S') :
    (gramSpaceOver hn S (h.knotStructure_eq (n := n))).Equivalent
      (gramSpaceOver hn S' (h'.knotStructure_eq (n := n))) ↔
    (diskDegree h').natAbs = (diskDegree h).natAbs := by
  have hinv : (((gramAngle h)⁻¹).comp
      (diskCircleHomeomorph : C(Circle, ↥(diskCircle \ ∅)))).circleDegree = -diskDegree h :=
    ContinuousMap.circleDegree_inv ((gramAngle h).comp _)
  rw [Int.natAbs_eq_natAbs_iff]
  constructor
  · intro e
    have : ContractibleSpace (closedBall (0 : ℂ) 1) := contractibleSpace_closedBall_one ℂ
    have : ContractibleSpace ↥(∅ : Set (closedBall (0 : ℂ) 1))ᶜ :=
      ((Homeomorph.setCongr compl_empty).trans
        (Homeomorph.Set.univ _)).toHomotopyEquiv.contractibleSpace
    refine (homotopic_of_gramSpaceOver_equivalent hn (empty_subset _)
      isPreconnected_compl_diskCircle h h' e).imp (fun h₁ => ?_) fun h₁ => ?_
    · exact homotopic_iff_diskDegree.1 h₁
    · exact (homotopic_iff_diskDegree.1 h₁).trans hinv
  · intro e
    refine gramSpaceOver_equivalent_of_homotopic hn isClosed_diskCircle isClosed_empty
      (empty_subset _) h h' (e.imp (fun h₁ => ?_) fun h₁ => ?_)
    · exact homotopic_iff_diskDegree.2 h₁
    · exact homotopic_iff_diskDegree.2 (h₁.trans hinv.symm)

/-! ### The Brieskorn manifolds -/

/-- The pair `(Re z, Im z)` of a point of `ℂⁿ`. -/
def reImPair (z : EuclideanSpace ℂ (Fin n)) : FramePair n := (reVec z, imVec z)

theorem pairGram_reImPair (z : EuclideanSpace ℂ (Fin n)) :
    pairGram (reImPair z) = (∑ j, ‖z j‖ ^ 2, ∑ j, z j ^ 2) := by
  have h := orthInvariant_eq z
  refine Prod.ext (sum_norm_sq_eq z).symm ?_
  refine Eq.trans ?_ (congrArg Prod.snd h).symm
  apply Complex.ext <;> simp [pairGram, reImPair, -Complex.ofReal_pow]

/-- **The Brieskorn manifold as a space of Gram matrices**: for `k ≥ 1` the `O(n)`-space
`W_k^{2n-1}` over `D²` is equivalent to `W(S)` for a family `S` whose angle on `S¹` has degree
`k`. -/
theorem exists_brieskornFamily {k : ℕ} (hk : 1 ≤ k) :
    ∃ (S : C(closedBall (0 : ℂ) 1, gramCone)) (h : IsGramFamily diskCircle ∅ S),
      diskDegree h = k ∧ ∃ θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ)
        (OrthBrieskorn n k 1) (GramSpace hn S),
        ∀ w, Pullback.fst _ (θ w) = (orthBrieskornSpaceOver hn hk).proj w := by
  let s := orthBrieskornSpaceOver hn hk
  let μ : OrthBrieskorn n k 1 → FramePair n := fun w => reImPair w.1.2
  have hμ : Continuous μ := (continuous_reVec.prodMk continuous_imVec).comp
    (continuous_snd.comp continuous_subtype_val)
  have hμs (g : orthogonalGroup (Fin n) ℝ) (w : OrthBrieskorn n k 1) : μ (g • w) = g • μ w :=
    Prod.ext (reVec_orthSmul g _) (imVec_orthSmul g _)
  let f : orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (OrthBrieskorn n k 1) → gramCone :=
    Quotient.lift (fun w => ⟨pairGram (μ w), pairGram_mem _⟩) fun a b hab => by
      obtain ⟨A, hA⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
      refine Subtype.ext ?_
      change pairGram (μ a) = pairGram (μ b)
      rw [← hA, hμs, pairGram_smul]
  have hf : Continuous f :=
    ((continuous_pairGram.comp hμ).subtype_mk _).quotient_lift _
  let S : C(closedBall (0 : ℂ) 1, gramCone) := ⟨f ∘ s.homeo.symm, hf.comp s.homeo.symm.continuous⟩
  have hS (w) : (S (s.proj w)).1 = (1 - ‖w.1.1‖ ^ 2, -w.1.1 ^ k) := by
    change (f (s.homeo.symm (s.homeo (Quotient.mk _ w)))).1 = _
    rw [s.homeo.symm_apply_apply]
    change pairGram (reImPair w.1.2) = _
    rw [pairGram_reImPair, w.sum_norm_sq, eq_neg_of_add_eq_zero_right w.2.2]
  have hsurj (y) : ∃ w, s.proj w = y := by
    obtain ⟨w, hw⟩ := Quotient.mk_surjective (s.homeo.symm y)
    exact ⟨w, by change s.homeo (Quotient.mk _ w) = y; rw [hw, s.homeo.apply_symm_apply]⟩
  have hnorm (w) : ‖(s.proj w : ℂ)‖ = ‖w.1.1‖ ^ 2 + ‖w.1.1‖ ^ k := norm_orthRadial hk _
  have h : IsGramFamily diskCircle ∅ S :=
    { zero := fun _ h => h.elim
      pos := fun y _ => by
        obtain ⟨w, rfl⟩ := hsurj y
        rw [hS]
        have h₁ := w.sq_add_pow_le
        change 0 < 1 - ‖w.1.1‖ ^ 2
        by_contra! h₂
        have h₃ : 1 ≤ ‖w.1.1‖ :=
          (one_le_pow_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
        have h₄ := one_le_pow₀ h₃ (n := k)
        linarith
      boundary := fun y hy => by
        obtain ⟨w, rfl⟩ := hsurj y
        have h₁ : ‖(s.proj w : ℂ)‖ = 1 := hy
        rw [hnorm] at h₁
        rw [hS, norm_neg, norm_pow]
        linarith
      interior := fun y hy => by
        obtain ⟨w, rfl⟩ := hsurj y
        have h₁ : ‖(s.proj w : ℂ)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 (s.proj w).2) hy
        rw [hnorm] at h₁
        rw [hS, norm_neg, norm_pow]
        linarith }
  refine ⟨S, h, ?_, ?_⟩
  · -- the angle is `y ↦ -y^k`
    let a : Circle := ⟨-1, by simp [Submonoid.unitSphere]⟩
    have h₁ : (gramAngle h).comp (diskCircleHomeomorph : C(Circle, ↥(diskCircle \ ∅))) =
        ⟨fun z => a * (⟨(· ^ (k : ℤ)), continuous_zpow _⟩ : C(Circle, Circle)) z,
          continuous_const.mul (continuous_zpow _)⟩ := by
      refine ContinuousMap.ext fun z => Subtype.ext ?_
      obtain ⟨w, hw⟩ := hsurj (diskCircleHomeomorph z).1
      have hz : (z : ℂ) = s.proj w := (congrArg Subtype.val hw).symm
      have hr : ‖w.1.1‖ ^ 2 + ‖w.1.1‖ ^ k = 1 := by rw [← hnorm, ← hz, z.norm_coe]
      change (S (diskCircleHomeomorph z).1).1.2 / ((S (diskCircleHomeomorph z).1).1.1 : ℂ) =
        -1 * ((z ^ (k : ℤ) : Circle) : ℂ)
      rw [← hw, hS, zpow_natCast, Circle.coe_pow, hz, orthBrieskornSpaceOver_proj, orthRadial,
        mul_pow]
      have h₂ : 1 - ‖w.1.1‖ ^ 2 = ‖w.1.1‖ ^ k := by linarith
      have h₃ : (‖w.1.1‖ + ‖w.1.1‖ ^ (k - 1)) * ‖w.1.1‖ = 1 := by
        have h₄ := pow_succ ‖w.1.1‖ (k - 1)
        rw [Nat.sub_add_cancel hk] at h₄
        linear_combination hr - h₄
      have h₄ : ((‖w.1.1‖ + ‖w.1.1‖ ^ (k - 1) : ℝ) : ℂ) ^ k * ((‖w.1.1‖ : ℝ) : ℂ) ^ k = 1 := by
        rw [← mul_pow, ← Complex.ofReal_mul, h₃, Complex.ofReal_one, one_pow]
      have h₅ : ((‖w.1.1‖ : ℝ) : ℂ) ^ k ≠ 0 := right_ne_zero_of_mul (h₄ ▸ one_ne_zero)
      change -w.1.1 ^ k / ((1 - ‖w.1.1‖ ^ 2 : ℝ) : ℂ) = _
      rw [h₂, Complex.ofReal_pow, div_eq_iff h₅]
      linear_combination (w.1.1 ^ k) * h₄
    rw [diskDegree, h₁]
    exact (ContinuousMap.circleDegree_mul_left a _).trans (ContinuousMap.circleDegree_zpow _)
  · have hσ (x) : diskOrbitStructure n x = coneStructure n (S x) := by
      rw [← knotStructure_diskCircle]
      exact h.knotStructure_eq x
    exact equivalent_gramSpaceOver hn s S hσ hμ hμs fun w => by
      change pairGram (μ w) = (f (s.homeo.symm (s.homeo (Quotient.mk _ w)))).1
      rw [s.homeo.symm_apply_apply]
      rfl

/-- **The space of a family over the disk is `Σ_k^{2n-1}`, `k` the absolute value of the degree** of
its angle on `S¹`: for `m ≥ 0` the `O(n)`-spaces `Σ_m^{2n-1}` and `W(S)` are equivalent if and only
if the degree is `±m`. The equivalence is then one over `D²`. -/
theorem sigmaSpace_equivalent_gramSpace_iff (h : IsGramFamily diskCircle ∅ S) (m : ℕ) :
    Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (GramSpace hn S)
      (SigmaSpace n m)) ↔ (diskDegree h).natAbs = m := by
  have hT2 (S : C(closedBall (0 : ℂ) 1, gramCone)) : T2Space (GramSpace hn S) :=
    inferInstanceAs (T2Space (Subtype _))
  have hσ {S : C(closedBall (0 : ℂ) 1, gramCone)} (h : IsGramFamily diskCircle ∅ S) (x) :
      diskOrbitStructure n x = coneStructure n (S x) := by
    rw [← knotStructure_diskCircle]
    exact h.knotStructure_eq x
  -- the index of `W(S)`
  obtain ⟨l, ⟨θ, hθ⟩⟩ := exists_sigmaSpaceOver_equivalent_of_spaceOver hn
    (gramSpaceOver hn S (hσ h))
  -- the index determines the degree when it is positive
  have key (k : ℕ) (hk : 1 ≤ k) : l = k ↔ (diskDegree h).natAbs = k := by
    obtain ⟨T, hT, hTk, η, hη⟩ := exists_brieskornFamily hn hk
    obtain ⟨ζ, hζ⟩ := sigmaSpaceOver_equivalent_orthBrieskornSpaceOver hn hk
    have h₁ : l = k ↔ (gramSpaceOver hn S (h.knotStructure_eq (n := n))).Equivalent
        (gramSpaceOver hn T (hT.knotStructure_eq (n := n))) := by
      rw [← sigmaSpaceOver_equivalent_iff_eq hn]
      constructor
      · rintro ⟨ξ, hξ⟩
        refine ⟨(θ.symm.trans ξ).trans (ζ.trans η), fun w => ?_⟩
        refine (hη _).trans ((hζ _).trans ((hξ _).trans ?_))
        exact (hθ (θ.symm w)).symm.trans
          (congrArg (gramSpaceOver hn S (hσ h)).proj (θ.apply_symm_apply w))
      · rintro ⟨ξ, hξ⟩
        refine ⟨(θ.trans ξ).trans (ζ.trans η).symm, fun w => ?_⟩
        rw [← hζ, ← hη]
        change Pullback.fst _ ((ζ.trans η) ((ζ.trans η).symm (ξ (θ w)))) = _
        rw [(ζ.trans η).apply_symm_apply]
        exact (hξ _).trans (hθ w)
    rw [h₁, gramSpaceOver_disk_equivalent_iff hn h hT, hTk, Int.natAbs_natCast, eq_comm]
  have hl : (diskDegree h).natAbs = l := by
    rcases Nat.eq_zero_or_pos l with h₀ | h₀
    · by_contra h₁
      have h₂ := (key _ (Nat.one_le_iff_ne_zero.2 (h₀ ▸ h₁))).2 rfl
      exact h₁ h₂.symm
    · exact (key l h₀).1 rfl
  rw [hl]
  constructor
  · rintro ⟨ξ⟩
    obtain ⟨e₁⟩ := nonempty_addEquiv_singularH₁_fixedPoints_sigmaSpace hn l
    obtain ⟨e₂⟩ := nonempty_addEquiv_singularH₁_fixedPoints_sigmaSpace hn m
    obtain ⟨e₃⟩ := nonempty_addEquiv_singularH₁_fixedPoints (θ.trans ξ) (orthogonalStabilizer n 2)
    exact eq_of_addEquiv_zmod ((e₁.symm.trans e₃).trans e₂)
  · rintro rfl
    exact ⟨θ.symm⟩

end TopComb
