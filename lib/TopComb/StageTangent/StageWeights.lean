module

public import TopComb.StageTangent.StageExtension

/-!
# The Chern polynomials of the bundles over a stage

Let `E` be an equivariant complex vector bundle over `X`, and let finitely many disjoint sets `A_j`
of integers cover its weights. If the parts `E_{A_j}` exist, then the Chern polynomial of `E_N` is
the product of the Chern polynomials of the bundles `(E_{A_j})_N`.

If the circle acts trivially on `F`, then the part `E_m` of the weight `m ≥ 0` gives the bundle
`E_m ⊗ Lᵐ` over the stage, with the Chern polynomial `C_{E_m}(T + m u)`. A conjugation of `E` gives
a conjugate linear isomorphism of the bundles for `A` and `-A`.

* `TopComb.StageTangent.CircleBundle.polyOf_stage_eq_prod`: the product formula;
* `TopComb.StageTangent.CircleBundle.stage_weightPart`,
  `TopComb.StageTangent.CircleBundle.polyOf_stage_weightPart`: the parts of one weight;
* `TopComb.StageTangent.RealStructure.stageConjugation`,
  `TopComb.StageTangent.RealStructure.polyOf_stage_neg`: the parts for `A` and `-A`.
-/

@[expose] public section

noncomputable section

open Set Function Module

open scoped InnerProductSpace ComplexConjugate

namespace TopComb.StageTangent

open ComplexProjectionBundle StageLocalization

variable {n N : ℕ} {X : Type} [TopologicalSpace X] [MulAction Circle X] {E : CircleBundle X n}

instance [Nonempty X] : Nonempty (Stage (ScalarSphere N) X) :=
  ⟨stageMk (Classical.choice inferInstance, Classical.arbitrary X)⟩

namespace CircleBundle

/-! ### Products -/

/-- The parts of a part. -/
theorem isSplit_part {A B : Set ℤ} (hB : E.IsSplit B) (hA : E.IsSplit A) :
    (E.part B hB).IsSplit A := fun x v hv ↦ by
  obtain ⟨h₁, h₂⟩ := mem_fiber_part.1 hv
  refine mem_fiber_part.2 ⟨hA x v h₁, ?_⟩
  change coordProj E.weight B (coordProj E.weight A v) = coordProj E.weight A v
  rw [coordProj_coordProj, inter_comm, ← coordProj_coordProj, h₂]

theorem fiber_part_part {A B C : Set ℤ} (hB : E.IsSplit B) (hA : (E.part B hB).IsSplit A)
    (hC : E.IsSplit C) (h : ∀ i, E.weight i ∈ C ↔ E.weight i ∈ A ∧ E.weight i ∈ B) :
    ((E.part B hB).part A hA).bundle = (E.part C hC).bundle := by
  refine ext_fiber fun x ↦ Submodule.ext fun v ↦ ?_
  rw [mem_fiber_part, mem_fiber_part, mem_fiber_part, and_assoc]
  refine and_congr_right fun _ ↦ ?_
  rw [coordProj_eq_self_iff, coordProj_eq_self_iff, coordProj_eq_self_iff]
  change _ ∧ (∀ i, E.weight i ∉ A → v i = 0) ↔ _
  refine ⟨fun h' i hi ↦ ?_, fun h' ↦ ⟨fun i hi ↦ h' i fun hC ↦ hi ((h i).1 hC).2,
    fun i hi ↦ h' i fun hC ↦ hi ((h i).1 hC).1⟩⟩
  by_cases hA : E.weight i ∈ A
  · exact h'.1 i fun hB ↦ hi ((h i).2 ⟨hA, hB⟩)
  · exact h'.2 i hA

variable (K : Type) [CommRing K]

/-- **The product formula** over the stage: if every weight of `E` lies in exactly one of the sets
`A_j`, then the Chern polynomial of `E_N` is the product of those of the `(E_{A_j})_N`. -/
theorem polyOf_stage_eq_prod [Nonempty X] {ι : Type} [Fintype ι] {A : ι → Set ℤ}
    (h : ∀ j, E.IsSplit (A j)) (hA : ∀ i, ∃! j, E.weight i ∈ A j) {r : ι → ℕ}
    (hr : ∀ j, (E.part (A j) (h j)).bundle.HasRank (r j)) :
    polyOf K (E.stage N) = ∏ j, polyOf K ((E.part (A j) (h j)).stage N) := by
  have h₁ (w : PiLp 2 fun _ : Fin (N + 1) ↦ EuclideanSpace ℂ (Fin n)) :
      ∑ j, stageProjOp N E.weight (A j) w = w := by
    ext l i
    obtain ⟨j, hj, hu⟩ := hA i
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · exact coordProj_apply_mem _ hj
    · exact fun j' _ hj' ↦ coordProj_apply_notMem _ fun H ↦ hj' (hu j' H)
    · exact fun H ↦ absurd (Finset.mem_univ j) H
  have h₂ (j j' : ι) (w : PiLp 2 fun _ : Fin (N + 1) ↦ EuclideanSpace ℂ (Fin n)) (hj : j ≠ j') :
      stageProjOp N E.weight (A j) (stageProjOp N E.weight (A j') w) = 0 := by
    ext l i
    refine (congrFun (congrArg WithLp.ofLp (coordProj_coordProj E.weight (A j) (A j') (w l)))
      i).trans (coordProj_apply_notMem _ fun H ↦ hj ?_)
    obtain ⟨j₀, -, hu⟩ := hA i
    exact (hu j H.1).trans (hu j' H.2).symm
  have hr' (j : ι) : (compress (E.stage N) _ ((h j).isPart_stage N)).HasRank (r j) := by
    rw [← stage_part (h j) N]
    exact hasRank_stage (hr j) N
  rw [polyOf_eq_prod_compress K (fun j ↦ (h j).isPart_stage N) h₁ h₂ hr']
  exact Finset.prod_congr rfl fun j _ ↦ by rw [stage_part (h j) N]

/-! ### Trivial actions -/

section Trivial

variable (hX : ∀ (g : Circle) (x : X), g • x = x)

/-- The part of the weight `m` of an equivariant bundle over a space with trivial action. -/
abbrev weightPart (E : CircleBundle X n) (m : ℤ) : CircleBundle X n :=
  E.part {m} (isSplit_of_trivial hX _)

theorem mem_fiber_weightPart {m : ℤ} {x : X} {v : EuclideanSpace ℂ (Fin n)} :
    v ∈ (E.weightPart hX m).bundle.fiber x ↔
      v ∈ E.bundle.fiber x ∧ ∀ i, E.weight i ≠ m → v i = 0 :=
  mem_fiber_part.trans (and_congr_right fun _ ↦ coordProj_eq_self_iff)

theorem hasRank_weightPart_zero {m : ℤ} (hm : ∀ i, E.weight i ≠ m) :
    (E.weightPart hX m).bundle.HasRank 0 := fun x ↦ by
  have h : (E.weightPart hX m).bundle.fiber x = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
    ext i
    exact ((mem_fiber_weightPart hX).1 hv).2 i (hm i)
  rw [h, finrank_bot]

/-- **The bundle over the stage given by the part of the weight** `m ≥ 0` is `E_m ⊗ Lᵐ`. -/
theorem stage_weightPart (m N : ℕ) :
    (E.weightPart hX m).stage N = stageTwist hX (E.weightPart hX m).bundle m N := by
  refine ext_fiber fun w ↦ ?_
  induction w using Quotient.inductionOn with | _ z
  have key (v : EuclideanSpace ℂ (Fin n)) (hv : v ∈ (E.weightPart hX m).bundle.fiber z.2) :
      matVec (stageCoord N E.weight X z) v =
        (((weightNorm N m z.1)⁻¹ : ℝ) : ℂ) • tensorVec (powerCoord N m X z) v := by
    ext l i
    change (((weightNorm N (E.weight i) z.1)⁻¹ : ℝ) : ℂ) *
      weightCoord (E.weight i) (z.1.vec l) * v i =
        (((weightNorm N m z.1)⁻¹ : ℝ) : ℂ) * (conj (z.1.vec l) ^ m * v i)
    by_cases hi : E.weight i = m
    · rw [hi, weightCoord, ite_eq_left (Int.natCast_nonneg m), Int.natAbs_natCast, mul_assoc]
    · rw [((mem_fiber_weightPart hX).1 hv).2 i hi, mul_zero, mul_zero, mul_zero]
  have hc : (((weightNorm N m z.1)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (inv_ne_zero (weightNorm_pos _ _).ne')
  have hs (c : ℂ) (v : EuclideanSpace ℂ (Fin n)) :
      c • tensorVec (powerCoord N m X z) v = tensorVec (powerCoord N m X z) (c • v) := by
    ext l i
    exact mul_left_comm _ _ _
  ext w
  refine mem_fiber_stage.trans (Iff.trans ⟨?_, ?_⟩ (mem_fiber_stageTwist hX).symm)
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, Submodule.smul_mem _ _ hv, ((key v hv).trans (hs _ _)).symm⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨_, Submodule.smul_mem _ (((weightNorm N m z.1)⁻¹ : ℝ) : ℂ)⁻¹ hv, ?_⟩
    refine (key _ (Submodule.smul_mem _ _ hv)).trans ?_
    rw [hs, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- **The Chern polynomial over the stage of the part of the weight** `m ≥ 0` is
`C_{E_m}(T + m u)`. -/
theorem polyOf_stage_weightPart [Nonempty X] {m r : ℕ}
    (hr : (E.weightPart hX m).bundle.HasRank r) (N : ℕ) :
    polyOf K ((E.weightPart hX m).stage N) =
      ((polyOf K (E.weightPart hX m).bundle).map (stageCoeff hX K N)).comp
        (Polynomial.X + Polynomial.C (m • evenClass even_two (stageUnit X N K))) := by
  rw [stage_weightPart, polyOf_eq K (hasRank_stageTwist hX hr m N), polyOf_eq K hr,
    chernPoly_stageTwist]

end Trivial

end CircleBundle

/-! ### Conjugation -/

namespace RealStructure

variable (J : RealStructure E) {A : Set ℤ} (h : E.IsSplit A) (h' : E.IsSplit (Neg.neg ⁻¹' A))

theorem op_ne_zero {v : EuclideanSpace ℂ (Fin n)} (hv : J.op v = 0) : v = 0 := by
  rw [← J.op_op v, hv, map_zero]

theorem op_mem_part {x : X} {v : EuclideanSpace ℂ (Fin n)}
    (hv : v ∈ (E.part A h).bundle.fiber x) : J.op v ∈ (E.part _ h').bundle.fiber x := by
  obtain ⟨h₁, h₂⟩ := CircleBundle.mem_fiber_part.1 hv
  exact CircleBundle.mem_fiber_part.2 ⟨J.op_mem x v h₁, by rw [← J.op_coordProj, h₂]⟩

include J in
/-- The parts for `A` and `-A` have the same rank. -/
theorem hasRank_neg {r : ℕ} (hr : (E.part A h).bundle.HasRank r) :
    (E.part _ h').bundle.HasRank r := fun x ↦ by
  let f : (E.part A h).bundle.fiber x →ₗ[ℝ] (E.part _ h').bundle.fiber x :=
    { toFun := fun v ↦ ⟨J.op v, J.op_mem_part h h' v.2⟩
      map_add' := fun v w ↦ Subtype.ext (map_add J.op _ _)
      map_smul' := fun c v ↦ Subtype.ext (J.op_real_smul c _) }
  have hf : Bijective f := by
    refine ⟨fun v w hvw ↦ Subtype.ext ?_, fun w ↦ ⟨⟨J.op w, ?_⟩, Subtype.ext (J.op_op w)⟩⟩
    · rw [← J.op_op v, ← J.op_op w]
      exact congrArg J.op (congrArg Subtype.val hvw)
    · obtain ⟨h₁, h₂⟩ := CircleBundle.mem_fiber_part.1 w.2
      refine CircleBundle.mem_fiber_part.2 ⟨J.op_mem x _ h₁, ?_⟩
      have h₃ := J.op_coordProj (Neg.neg ⁻¹' A) (w : EuclideanSpace ℂ (Fin n))
      rw [h₂, ← preimage_comp, neg_comp_neg, preimage_id] at h₃
      exact h₃.symm
  have h₁ := (LinearEquiv.ofBijective f hf).finrank_eq
  rw [finrank_real_of_complex, finrank_real_of_complex, hr x] at h₁
  exact (Nat.eq_of_mul_eq_mul_left two_pos h₁).symm

/-- **The conjugation of the bundles over the stage** given by the parts for `A` and `-A`. -/
def stageConjugation (N : ℕ) :
    Conjugation ((E.part A h).stage N) ((E.part _ h').stage N) where
  op _ :=
    { toFun := fun w ↦ WithLp.toLp 2 fun l ↦ J.op (w l)
      map_add' := fun v w ↦ PiLp.ext fun l ↦ map_add J.op (v l) (w l)
      map_smul' := fun c v ↦ PiLp.ext fun l ↦ map_smulₛₗ J.op c (v l) }
  continuous_op := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦
    J.continuous_op.comp ((PiLp.continuous_apply 2 _ l).comp continuous_snd))
  mem w _ hw := by
    induction w using Quotient.inductionOn with | _ z
    obtain ⟨v, hv, rfl⟩ := CircleBundle.mem_fiber_stage.1 hw
    refine CircleBundle.mem_fiber_stage.2 ⟨J.op v, J.op_mem_part h h' hv, ?_⟩
    refine PiLp.ext fun l ↦ ?_
    refine Eq.trans ?_ (J.op_diagonal (fun m ↦ (((weightNorm N m z.1)⁻¹ : ℝ) : ℂ) *
      weightCoord m (z.1.vec l)) v).symm
    ext i
    change (((weightNorm N (E.weight i) z.1)⁻¹ : ℝ) : ℂ) * weightCoord (E.weight i) (z.1.vec l) *
      J.op v i = conj ((((weightNorm N (-E.weight i) z.1)⁻¹ : ℝ) : ℂ) *
        weightCoord (-E.weight i) (z.1.vec l)) * J.op v i
    rw [map_mul, Complex.conj_ofReal, weightNorm_neg, conj_weightCoord, neg_neg]
  inj w v _ h₀ := by
    refine PiLp.ext fun l ↦ J.op_ne_zero ?_
    exact congrFun (congrArg WithLp.ofLp h₀) l

include J in
/-- **The Chern polynomials of the parts** for `A` and `-A` over the stage. -/
theorem polyOf_stage_neg (K : Type) [CommRing K] [Nonempty X] {r : ℕ}
    (hr : (E.part A h).bundle.HasRank r) (N : ℕ) :
    polyOf K ((E.part _ h').stage N) =
      (-1) ^ r * (polyOf K ((E.part A h).stage N)).comp (-Polynomial.X) := by
  rw [polyOf_conjugation K (J.stageConjugation h h' N) (CircleBundle.hasRank_stage hr N)
    (CircleBundle.hasRank_stage (J.hasRank_neg h h' hr) N)]
  have h₁ (P : Polynomial (EvenCohomology K (TopCat.of (Stage (ScalarSphere N) X)))) :
      (-1) ^ r * ((-1) ^ r * P.comp (-Polynomial.X)).comp (-Polynomial.X) = P := by
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.neg_comp, Polynomial.one_comp,
      Polynomial.comp_assoc, Polynomial.X_comp, neg_neg, Polynomial.comp_X]
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact (h₁ _).symm

end RealStructure

end TopComb.StageTangent
