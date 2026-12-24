module

public import TopComb.TransformationGroups.KnotSpaceHalfBallSlice
public import TopComb.TransformationGroups.KnotSpaceDisk

/-!
# The invariants of families of Gram matrices over the half ball

Let `A` be a finite set of points of the spherical part `B` of `∂D³₊` with `z > 0`, let `s` be the
south pole of `S²` and `A₊ = A ∪ {s} ⊆ S²`. A map `γ : B - A → S¹` has the invariant
`TopComb.HalfBall.inv γ : A₊ → ℤ`, the values of `γ ∘ ρ` on the meridians of `A₊`, `ρ : S² - A₊ →
B - A` the normalization of `(x, max(z, 0))`.

* `TopComb.HalfBall.inv_eq_iff_homotopic`: the invariants classify the maps `γ` up to homotopy;
* `TopComb.HalfBall.exists_inv_south`: the invariant at `s` is, up to a sign, the degree of `γ` on
  the circle `B ∩ {z = 0}`;
* `TopComb.HalfBall.exists_slices_iff`: `W(S)` has linear slices at all points with `z > 0` if and
  only if the invariants at the points of `A` are `±1`.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
  Section V.10, pp. 285–286.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Metric TauCeti Module

namespace TopComb

open AlexanderDuality BoundaryCollar

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-- **A finite set of points is orientable.** -/
theorem nonempty_orientation_points (A : Type) [TopologicalSpace A] [DiscreteTopology A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) A] :
    Nonempty (HomologicalOrientation A (EuclideanSpace ℝ (Fin 0)) 0) := by
  refine ⟨⟨fun x => (exists_localOrientation_of_zero_dim_chart x finrank_euclideanSpace_fin).some,
    fun {x y} f => ?_⟩⟩
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  induction f using Quotient.inductionOn with
  | h p =>
    have h₀ (t) : p t = x := (p.continuous.isConst_of_preconnectedSpace t 0).trans p.source
    obtain rfl : y = x := p.target.symm.trans (h₀ 1)
    obtain rfl : p = Path.refl y := Path.ext (funext h₀)
    exact congrArg (fun e : _ ≃ _ => e _) (localOrientationTransport_id _ _ _ _)

namespace HalfBall

instance : SimplyConnectedSpace S2 := simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl

/-! ### Charts at the poles -/

/-- The central projection `ζ ↦ (ζ, σ)/|(ζ, σ)|` of the plane `z = σ`, `σ ≠ 0`, to `S²`. -/
def pole {σ : ℝ} (hσ : σ ≠ 0) : C(EuclideanSpace ℝ (Fin 0) × ℂ, S2) :=
  have h (p : EuclideanSpace ℝ (Fin 0) × ℂ) : sqNorm (p.2, σ) ≠ 0 := by
    unfold sqNorm
    positivity
  ⟨fun p => ofCoord (unit (p.2, σ)) (sqNorm_unit (h p)),
    continuous_ofCoord (continuousOn_unit.comp_continuous (by fun_prop) h) _⟩

theorem sqNorm_pole_pos {σ : ℝ} (hσ : σ ≠ 0) (ζ : ℂ) : 0 < sqNorm (ζ, σ) := by
  unfold sqNorm
  positivity

theorem pr_pole {σ : ℝ} (hσ : σ ≠ 0) (p) : pr (pole hσ p) = unit (p.2, σ) :=
  pr_ofCoord _ (sqNorm_unit (sqNorm_pole_pos hσ p.2).ne')

theorem isOpenEmbedding_pole {σ : ℝ} (hσ : σ ≠ 0) : IsOpenEmbedding (pole hσ) := by
  refine (pole hσ).continuous.isOpenEmbedding_of_injective (E := EuclideanSpace ℝ (Fin 0) × ℂ)
    (F := EuclideanSpace ℝ (Fin 2)) (fun p q h => Prod.ext (Subsingleton.elim _ _) ?_) (by simp)
  have h₁ := congrArg pr h
  rw [pr_pole, pr_pole] at h₁
  have h₂ : (√(sqNorm (p.2, σ)))⁻¹ * σ = (√(sqNorm (q.2, σ)))⁻¹ * σ := (Prod.ext_iff.1 h₁).2
  have h₃ : (√(sqNorm (p.2, σ)))⁻¹ • p.2 = (√(sqNorm (q.2, σ)))⁻¹ • q.2 := (Prod.ext_iff.1 h₁).1
  rw [mul_right_cancel₀ hσ h₂] at h₃
  exact smul_right_injective _ (inv_ne_zero (Real.sqrt_pos.2 (sqNorm_pole_pos hσ q.2)).ne') h₃

variable {A : Set HalfBall} (hA : IsClosed (plus A)) (hz : ∀ a ∈ A, 0 < (a : HalfBall).1.2)

include hz in
theorem snd_pos_of_mem_lift {q : S2} (hq : q ∈ lift A) : 0 < (pr q).2 := by
  obtain ⟨a, ha, h⟩ := hq
  rw [h]
  exact hz a ha

theorem snd_pole_south (p) : (pr (pole (neg_ne_zero.2 one_ne_zero) p)).2 < 0 := by
  rw [pr_pole]
  exact mul_neg_of_pos_of_neg (inv_pos.2 (Real.sqrt_pos.2
    (sqNorm_pole_pos (neg_ne_zero.2 one_ne_zero) p.2))) (by norm_num)

include hz in
theorem pole_mem_plus (p) : pole (neg_ne_zero.2 one_ne_zero) p ∈ plus A ↔ p.2 = 0 := by
  have h₀ := snd_pole_south p
  constructor
  · rintro (h | h)
    · rw [h, pr_south] at h₀
      have h₁ := congrArg (fun q => (pr q).1) h
      simp only [pr_pole, pr_south] at h₁
      exact (smul_eq_zero.1 h₁).resolve_left (inv_ne_zero (Real.sqrt_pos.2
        (sqNorm_pole_pos (neg_ne_zero.2 one_ne_zero) p.2)).ne')
    · exact absurd (snd_pos_of_mem_lift hz h) h₀.not_gt
  · intro h
    refine .inl (eq_south ?_ h₀)
    rw [pr_pole, h]
    exact smul_zero _

/-- The circle `B ∩ {z = 0}`. -/
def equator : C(Circle, ↥(cap \ A)) :=
  ⟨fun z => ⟨⟨(z, 0), by simp [sqNorm], le_rfl⟩, by simp [cap, sqNorm],
    fun h => lt_irrefl _ (hz _ h)⟩, by fun_prop⟩

/-! ### The invariants -/

variable [ChartedSpace (EuclideanSpace ℝ (Fin 0)) (plus A)]
  (oS : HomologicalOrientation S2 (EuclideanSpace ℝ (Fin (0 + 2))) (0 + 2))
  (oA : HomologicalOrientation (plus A) (EuclideanSpace ℝ (Fin 0)) 0)

/-- **The invariant** `A₊ → ℤ` of a map `γ : B - A → S¹`. -/
def inv (γ : C(↥(cap \ A), Circle)) (a : plus A) : ℤ :=
  circlePairing (γ.comp (capMap hA hz)) (knotMeridian oS hA oA a)

instance : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin (0 + 2 + 1))) 1) :=
  contractibleSpace_closedBall_one _

/-- The collar of `S²` in `D³`. -/
abbrev ball : BoundaryCollar S2 (closedBall (0 : EuclideanSpace ℝ (Fin (0 + 2 + 1))) 1) :=
  closedBallCollar _

/-- The interior of `D³` as a manifold. -/
instance ballCharts : ChartedSpace (EuclideanSpace ℝ (Fin (0 + 3))) ↥(range ball.bottom)ᶜ :=
  have : Nonempty ↥(range ball.bottom)ᶜ := ⟨⟨0, mem_closedBall_self zero_le_one⟩, by
    rintro ⟨y, hy⟩
    have h := mem_sphere_zero_iff_norm.1 y.2
    rw [(closedBallCollar_bottom _ y).symm.trans (congrArg Subtype.val hy), norm_zero] at h
    exact zero_ne_one h⟩
  (isOpenEmbedding_interior_closedBallCollar (EuclideanSpace ℝ
    (Fin (0 + 2 + 1)))).singletonChartedSpace

/-- **The invariants are those of `S² - A₊`**: `inv (γ ∘ i) = ⟨γ, ·⟩`, `i : B - A → S² - A₊`. -/
theorem inv_capIncl (γ : C(complOpens hA, Circle)) (a : plus A) :
    inv hA hz oS oA (γ.comp (capIncl hA)) a = circlePairing γ (knotMeridian oS hA oA a) := by
  have := ball.pathConnectedSpace_compl hA oS oA
  exact DFunLike.congr_fun (circlePairing_congr
    ((ContinuousMap.Homotopic.refl γ).comp (homotopic_capMap hA hz))) _

/-- **The invariants classify the maps `B - A → S¹`** up to homotopy. -/
theorem inv_eq_iff_homotopic {γ δ : C(↥(cap \ A), Circle)} :
    inv hA hz oS oA γ = inv hA hz oS oA δ ↔ γ.Homotopic δ := by
  have := ball.pathConnectedSpace_compl hA oS oA
  refine ⟨fun h => ?_, fun h => funext fun a =>
    DFunLike.congr_fun (circlePairing_congr (h.comp (.refl _))) _⟩
  have h₁ := ((ball.homotopic_iff_meridian oS hA oA).2 (congrFun h)).comp (.refl (capIncl hA))
  rwa [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, capMap_capIncl, ContinuousMap.comp_id,
    ContinuousMap.comp_id] at h₁

theorem inv_inv (γ : C(↥(cap \ A), Circle)) (a : plus A) :
    inv hA hz oS oA γ⁻¹ a = -inv hA hz oS oA γ a := by
  have := ball.pathConnectedSpace_compl hA oS oA
  exact DFunLike.congr_fun (circlePairing_inv (γ.comp (capMap hA hz))) _

/-- **The invariant at the south pole** is, up to a sign, the degree on the circle `z = 0`. -/
theorem exists_inv_south : ∃ u : ℤˣ, ∀ γ : C(↥(cap \ A), Circle),
    inv hA hz oS oA γ ⟨south, .inl rfl⟩ = u * (γ.comp (equator hz)).circleDegree := by
  have := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨g, hg, hgm⟩ := exists_meridian_eq oS finrank_euclideanSpace_fin hA oA
    finrank_euclideanSpace_fin rfl (isOpenEmbedding_pole (neg_ne_zero.2 one_ne_zero))
    (pole_mem_plus hz) 0 (a := ⟨south, .inl rfl⟩)
    (eq_south (by rw [pr_pole]; exact smul_zero _) (snd_pole_south _)).symm
  obtain ⟨u, hu⟩ := exists_circlePairing_generator hg
  refine ⟨u, fun γ => (congrArg (circlePairing _) hgm).trans
    ((circlePairing_map _ _ _).trans ((hu _).trans ?_))⟩
  congr 2
  refine ContinuousMap.ext fun z => congrArg γ (Subtype.ext (Subtype.ext ?_))
  change pr (capHom hA hz (1, _)) = ((z : ℂ), (0 : ℝ))
  rw [pr_capHom]
  change unit (raise 1 (pr (pole (neg_ne_zero.2 one_ne_zero) (0, (z : ℂ))))) = _
  have h₀ : 0 < (√(sqNorm ((z : ℂ), -1)))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (sqNorm_pole_pos (neg_ne_zero.2 one_ne_zero) _))
  have h₁ : raise 1 (unit ((z : ℂ), -1)) = (√(sqNorm ((z : ℂ), -1)))⁻¹ • ((z : ℂ), (0 : ℝ)) := by
    refine Prod.ext rfl ?_
    change (√(sqNorm ((z : ℂ), -1)))⁻¹ * -1 + ((1 : unitInterval) : ℝ) *
      max 0 (-((√(sqNorm ((z : ℂ), -1)))⁻¹ * -1)) = (√(sqNorm ((z : ℂ), -1)))⁻¹ * 0
    rw [max_eq_right (by linarith), Set.Icc.coe_one]
    ring
  rw [pr_pole, h₁, unit_smul h₀, unit_of_sqNorm_eq_one (by simp [sqNorm])]

/-! ### Slices over the points with `z > 0` -/

variable {n : ℕ} (hn : 2 ≤ n) {S : C(HalfBall, gramCone)}

/-- **Linear slices over the points with `z > 0`**: `W(S)` has linear slices at all the points over
`{z > 0}` if and only if the invariants of the angle of `S` at the points of `A` are `±1`. -/
theorem exists_slices_iff (h : IsGramFamily cap A S) (hAc : A ⊆ cap) (hAcl : IsClosed A) :
    (∀ p : GramSpace hn S, 0 < (Pullback.fst _ p).1.2 →
      ∃ F : Set (GramSpace hn S), IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F) ↔
    ∀ a : plus A, (a : S2) ∈ lift A → IsUnit (inv hA hz oS oA (gramAngle h) a) := by
  have : DiscreteTopology (plus A) := discreteTopology_of_chartedSpace_zero _
  obtain ⟨T, hT, hTγ⟩ := ball.exists_knotAngle_eq hA ((gramAngle h).comp (capMap hA hz))
  have hdeg (a) : ball.knotDegree hA oS oA hT a = inv hA hz oS oA (gramAngle h) a := by
    rw [knotDegree, hTγ, inv]
  -- the half ball `{z > 0}` in `D³₊` and in `D³`
  let U := {p : HalfBall // 0 < p.1.2}
  let j : C(U, HalfBall) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := (isOpen_lt continuous_const
    (by fun_prop : Continuous fun p : HalfBall => p.1.2)).isOpenEmbedding_subtypeVal
  have hn₁ (p : HalfBall) : ‖coord.symm p.1‖ ^ 2 = sqNorm p := by
    rw [norm_sq_eq_sqNorm, coord.apply_symm_apply]
  let j' : C(U, closedBall (0 : EuclideanSpace ℝ (Fin (0 + 2 + 1))) 1) :=
    ⟨fun p : U => ⟨coord.symm p.1.1, mem_closedBall_zero_iff.2
      ((pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((hn₁ p.1).trans_le p.1.2.1))⟩,
      (coord.symm.continuous.comp (continuous_subtype_val.comp j.continuous)).subtype_mk _⟩
  have hj' : IsOpenEmbedding j' := by
    refine ⟨.of_comp j'.continuous continuous_subtype_val (coord.symm.isEmbedding.comp
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)), ?_⟩
    convert isOpen_lt continuous_const (continuous_snd.comp (coord.continuous.comp
      (continuous_subtype_val (p := (· ∈ closedBall
        (0 : EuclideanSpace ℝ (Fin (0 + 2 + 1))) 1))))) using 1
    ext q
    refine ⟨?_, fun hq => ⟨⟨⟨coord q, ?_, le_of_lt hq⟩, hq⟩,
      Subtype.ext (coord.symm_apply_apply _)⟩⟩
    · rintro ⟨p, rfl⟩
      change 0 < (coord (coord.symm p.1.1)).2
      rw [coord.apply_symm_apply]
      exact p.2
    rw [← norm_sq_eq_sqNorm]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 q.2)
  let B' : Set U := {p | p.1 ∈ cap}
  let A' : Set U := {p | p.1 ∈ A}
  have hbot (q : S2) (p : U) : ball.bottom q = j' p ↔ pr q = p.1.1 := by
    rw [Subtype.ext_iff, closedBallCollar_bottom, ← coord.injective.eq_iff]
    change _ = coord (coord.symm p.1.1) ↔ _
    rw [coord.apply_symm_apply]
    rfl
  have hB' (p : U) : p ∈ B' ↔ j' p ∈ range ball.bottom :=
    ⟨fun hp => ⟨ofCoord p.1.1 hp, (hbot _ p).2 (pr_ofCoord _ _)⟩,
      fun ⟨q, hq⟩ => by
        change sqNorm p.1.1 = 1
        rw [← (hbot q p).1 hq, sqNorm_pr]⟩
  have hA' (p : U) : p ∈ A' ↔ j' p ∈ ball.bottom '' plus A := by
    refine ⟨fun hp => ⟨ofCoord p.1.1 (hAc hp), .inr ⟨p.1, hp, pr_ofCoord _ _⟩,
      (hbot _ p).2 (pr_ofCoord _ _)⟩, ?_⟩
    rintro ⟨q, hq | ⟨a, ha, hqa⟩, hqp⟩ <;> rw [hbot] at hqp
    · have := p.2
      rw [← hqp, hq, pr_south] at this
      norm_num at this
    · obtain rfl : a = p.1 := Subtype.ext (hqa.symm.trans hqp)
      exact ha
  have h₁ := h.comap j (fun _ => Iff.rfl : ∀ p, p ∈ A' ↔ _) (fun _ => Iff.rfl : ∀ p, p ∈ B' ↔ _)
  have h₂ := hT.comap j' hA' hB'
  have hB'c : IsClosed B' := isClosed_cap.preimage continuous_subtype_val
  have hA'c : IsClosed A' := hAcl.preimage continuous_subtype_val
  have hang : gramAngle h₁ = gramAngle h₂ := by
    refine ContinuousMap.ext fun p => ?_
    let q : complOpens hA := ⟨ofCoord p.1.1.1 p.2.1, fun hq => p.2.2 ((hA' p.1).2
      ⟨_, hq, (hbot _ p.1).2 (pr_ofCoord _ p.2.1)⟩)⟩
    have hq : ball.bottom q = j' p.1 := (hbot _ p.1).2 (pr_ofCoord _ p.2.1)
    have h₃ := congrArg Subtype.val (DFunLike.congr_fun hTγ q)
    refine Subtype.ext (Eq.trans ?_ ((h₃.symm.trans ?_)))
    · change ((gramAngle h ⟨p.1.1, p.2⟩ : Circle) : ℂ) = gramAngle h (capMap hA hz q)
      congr 3
      refine Subtype.ext ?_
      change p.1.1.1 = pr (capHom hA hz (1, q))
      rw [pr_capHom, show pr (q : S2) = p.1.1.1 from pr_ofCoord _ p.2.1,
        raise_of_nonneg _ p.1.1.2.2, unit_of_sqNorm_eq_one p.2.1]
    · change (T (ball.bottom q)).1.2 / ((T (ball.bottom q)).1.1 : ℂ) = _
      rw [hq]
      rfl
  have hsT : (∀ p : GramSpace hn S, 0 < (Pullback.fst _ p).1.2 →
      ∃ F : Set (GramSpace hn S), IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F) ↔
      ∀ (u : U) (p : GramSpace hn T), Pullback.fst _ p = j' u →
        ∃ F : Set (GramSpace hn T), IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F := by
    have hAB : A' ⊆ B' := fun p hp => hAc hp
    constructor
    · exact fun hs u => exists_isLinearSlice_transfer hn hj' hj hB'c hA'c hAB h₂ h₁
        (.inl (hang ▸ .refl _)) fun q hq => hs q (by rw [hq]; exact u.2)
    · exact fun hs p hp => exists_isLinearSlice_transfer hn hj hj' hB'c hA'c hAB h₁ h₂
        (.inl (hang ▸ .refl _)) (t := ⟨_, hp⟩) (hs _) p rfl
  rw [hsT]
  constructor
  · rintro hs a ⟨b, hb, hab⟩
    have hba : ball.bottom a = j' ⟨b, hz b hb⟩ := (hbot _ _).2 hab
    let p : GramSpace hn T := GramSpace.mk _ _ (pairGram_gramSection hn (T (ball.bottom a)).2)
    obtain ⟨F, hF⟩ := hs ⟨b, hz b hb⟩ p hba
    rw [← hdeg]
    exact (ball.isLocallyFlatAt_of_gramSpace oS hA oA hn hT (p := p) rfl hF).2
  · intro hu u p hp
    by_cases huA : u ∈ A'
    · obtain ⟨q, hq, hqu⟩ := (hA' u).1 huA
      obtain ⟨e, he, heA, hea⟩ := isLocallyFlatAt_points (⟨q, hq⟩ : plus A)
      refine ball.exists_isLinearSlice_flat hn hA hT he heA ((ball.isUnit_knotDegree_iff oS hA oA
        hT he heA hea.symm).1 ?_) p (by rw [hp, ← hqu, hea])
      rw [hdeg]
      exact hu _ ⟨u.1, huA, (hbot q u).1 hqu⟩
    · have : T2Space (GramSpace hn T) := inferInstanceAs (T2Space (Subtype _))
      refine ball.exists_isLinearSlice_of_notMem hn oS hA oA
        (gramSpaceOver hn T (hT.knotStructure_eq (n := n))) fun h => huA ((hA' u).2 ?_)
      rwa [gramSpaceOver_proj, hp] at h

end HalfBall

end TopComb
