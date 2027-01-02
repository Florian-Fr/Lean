import SphericalRips.RipsModelHomCircle
import TopComb.MetricThickening.CriticalSphere.RotationQuotientFirstHomology

/-!
# The space `A = SO(3)/C₃` of regular tetrahedra with a marked apex

In the manuscript (Section `sec:marked`) `A = SO(3)/C₃ = SO(3) ×_{SO(2)} SO(2)/C₃`: the associated
bundle over `S²` with fibre the circle `K ⧸ C₃` of regular triangles. This module computes its
integral homology in the degrees used by `prop:Wpmodels`:

* `isZero_A_of_four_le`: `H_k(A) = 0` for `k ≥ 4`;
* `ATopIso`: `H_3(A) ≅ H_1(K ⧸ C₃) ≅ ℤ` (Wang);
* `finite_HOne_A`: `H_1(A)` is finite. The simply connected group `Spin(3)` covers
  `SO(3)/C₃ ≅ A` with the finite deck group the inverse image of `C₃`, and `H_1` is the
  abelianization of the fundamental group (Hurewicz). (It is `ℤ/6`; finiteness suffices here.)
* `isZero_A_two`: `H_2(A) = 0`, from the Wang sequence and the finiteness of `H_1(A)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits Topology Set

namespace SphericalRips.ModelHom

instance instMulActionQuotC3 : MulAction K (K ⧸ C3) := MulAction.quotient K C3

instance instContinuousSMulQuotC3 : ContinuousSMul K (K ⧸ C3) :=
  QuotientGroup.instContinuousSMul

/-- The space `A = SO(3) ×_{SO(2)} SO(2)/C₃` of regular tetrahedra with a marked apex. -/
abbrev Amark : Type := Bun (K ⧸ C3)

/-- The image of `C₃` in `SO(3)`. -/
def C3G : Subgroup SO3 := C3.map K.subtype

theorem finite_C3 : Finite C3 := by
  let S : Finset ℂ := (Polynomial.nthRoots 3 (1 : ℂ)).toFinset
  refine Finite.of_injective (β := S) (fun k ↦ ⟨(angle k.1 : ℂ), ?_⟩) ?_
  · rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num), ← Circle.coe_pow,
      (mem_C3 k.1).1 k.2, Circle.coe_one]
  · intro k l h
    have h0 : ((angle k.1 : Circle) : ℂ) = angle l.1 := by simpa using congrArg Subtype.val h
    have h' : angle k.1 = angle l.1 := Circle.coe_injective h0
    exact Subtype.ext (by rw [← toK_angle k.1, ← toK_angle l.1, h'])

theorem finite_C3G : (C3G : Set SO3).Finite := by
  have := finite_C3
  exact (Set.finite_range fun k : C3 ↦ (k : K).1).subset (by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩)

/-! ### The first homology of `SO(3)/C₃` is finite -/

section Spin

open TopComb.CriticalSphere CliffordAlgebra TauCeti

/-- The quotient `SO(3)/C₃`. -/
abbrev Aq : Type := SO3 ⧸ C3G

/-- The Spin projection `Spin(3) → SO(3)`. -/
abbrev spin3 : realCliffordSpinGroupZero (2 + 1) →ₜ* SO3 := spinProjection 2

/-- The inverse image of `C₃` in `Spin(3)`. -/
abbrev SpinC3 : Subgroup (realCliffordSpinGroupZero (2 + 1)) :=
  C3G.comap (spin3 : realCliffordSpinGroupZero (2 + 1) →* SO3)

theorem finite_SpinC3 : (SpinC3 : Set (realCliffordSpinGroupZero (2 + 1))).Finite := by
  let d := realCliffordSpinDoubleCoverZero (2 + 1)
  let : Finite d.rightHom.ker := Set.finite_coe_iff.mpr (by
    rw [← d.range_inl_eq_ker_rightHom, MonoidHom.coe_range]
    exact Set.finite_range _)
  have hQ := isQuotientCoveringMap_realCliffordSpinDoubleCoverZero_rightHom (2 + 1)
  have hfin y : Set.Finite ((spin3) ⁻¹' {y}) := by
    let e := QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm (2 + 1)
    have he : ((spin3) ⁻¹' {y}) =
        ((realCliffordSpinDoubleCoverZero (2 + 1)).rightHom ⁻¹' {e y}) := by
      ext x
      simp [spin3, spinProjection, e, ContinuousMulEquiv.symm_apply_eq]
    rw [he]
    exact Set.finite_coe_iff.mp (hQ.finite_fiber (e y))
  convert finite_C3G.biUnion (fun y _ ↦ hfin y) using 1
  ext x
  simp [SpinC3]

/-- `Spin(3)` covers `SO(3)/C₃`, with deck group the inverse image of `C₃`. -/
theorem spinC3Covering :
    IsQuotientCoveringMap ((QuotientGroup.mk : SO3 → Aq) ∘ spin3) SpinC3.op := by
  have hquot : Topology.IsQuotientMap (spin3) :=
    Topology.IsQuotientMap.of_surjective_continuous (spinProjection_surjective 2)
      (spinProjection 2).continuous
  refine ((QuotientGroup.isQuotientMap_mk C3G).comp hquot).isQuotientCoveringMap_of_subgroupOp _
    finite_SpinC3.isDiscrete ?_
  intro a b
  change QuotientGroup.mk (spin3 a) = QuotientGroup.mk (spin3 b) ↔ _
  rw [QuotientGroup.eq]
  change (spin3 a)⁻¹ * spin3 b ∈ C3G ↔ spin3 (a⁻¹ * b) ∈ C3G
  rw [map_mul, map_inv]

instance : PathConnectedSpace Aq :=
  inferInstanceAs (PathConnectedSpace (Quotient (QuotientGroup.leftRel C3G)))

/-- **The first integral homology of `SO(3)/C₃` is finite.** -/
theorem finite_HOne_Aq : Finite (HS (TopCat.of Aq) 1) := by
  let : SimplyConnectedSpace (realCliffordSpinGroupZero (2 + 1)) :=
    simplyConnectedSpace_realCliffordSpinGroupZero _ (by norm_num)
  let x : Aq := QuotientGroup.mk (1 : SO3)
  let c := spinC3Covering
  let e : FundamentalGroup Aq x ≃* SpinC3 :=
    (c.fundamentalGroupEquiv ⟨1, by simp [x]⟩).trans SpinC3.mulEquivOpMop.symm
  have : Finite SpinC3 := finite_SpinC3.to_subtype
  have : Finite (FundamentalGroup Aq x) := Finite.of_equiv _ e.symm.toEquiv
  have : Finite (Group.Abelianization (FundamentalGroup Aq x)) :=
    Finite.of_surjective _ (QuotientGroup.mk_surjective)
  exact Finite.of_equiv _ (HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of Aq) x).toEquiv

end Spin

/-! ### `A` as the quotient `SO(3)/C₃` -/

instance : CompactSpace SO3 := TopComb.CriticalSphere.RegularFrame.compactSpace_rotation 2

/-- `(g, kC₃) ↦ g k C₃` on `SO(3) × K ⧸ C₃`. -/
def toAqPre (p : SO3 × (K ⧸ C3)) : Aq :=
  Quotient.liftOn' p.2 (fun k : K ↦ (QuotientGroup.mk (p.1 * (k : SO3)) : Aq)) (by
    intro k k' h
    rw [QuotientGroup.leftRel_apply] at h
    apply QuotientGroup.eq.2
    rw [show (p.1 * (k : SO3))⁻¹ * (p.1 * (k' : SO3)) = ((k⁻¹ * k' : K) : SO3) by
      simp [mul_assoc]]
    exact Subgroup.mem_map.2 ⟨_, h, rfl⟩)

theorem continuous_toAqPre : Continuous toAqPre :=
  (QuotientGroup.isQuotientMap_mk C3).continuous_lift_prod_right
    (QuotientGroup.continuous_mk.comp (continuous_fst.mul
      (continuous_subtype_val.comp continuous_snd)))

/-- The homeomorphism `SO(3) ×_K (K ⧸ C₃) ≃ SO(3)/C₃`, `[g, kC₃] ↦ g k C₃`. -/
def AmarkToAq : C(Amark, Aq) where
  toFun := Quotient.lift (fun p : BunTot (K ⧸ C3) ↦ toAqPre p) (by
    rintro ⟨g, x⟩ ⟨g', x'⟩ ⟨k, hk⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hk
    change g' * ((k : SO3))⁻¹ = g at h1
    change k • x' = x at h2
    subst h1 h2
    induction x' using QuotientGroup.induction_on with
    | H l =>
      change (QuotientGroup.mk (g' * (k : SO3)⁻¹ * ((k * l : K) : SO3)) : Aq) =
        QuotientGroup.mk (g' * (l : SO3))
      simp [mul_assoc])
  continuous_toFun := continuous_quot_lift _ continuous_toAqPre

theorem AmarkToAq_mk (g : SO3) (k : K) :
    AmarkToAq (Bun.mk g (QuotientGroup.mk k)) = QuotientGroup.mk (g * (k : SO3)) := rfl

/-- The inverse map `g C₃ ↦ [g, C₃]`. -/
def AqToAmark : C(Aq, Amark) where
  toFun := Quotient.lift (fun g : SO3 ↦ Bun.mk g (QuotientGroup.mk 1 : K ⧸ C3)) (by
    intro g g' h
    have h' : g⁻¹ * g' ∈ C3G := QuotientGroup.leftRel_apply.1 h
    obtain ⟨c, hc, hc'⟩ := Subgroup.mem_map.1 h'
    have : g' = g * (c : SO3) := by
      change (c : SO3) = g⁻¹ * g' at hc'
      rw [hc']; group
    rw [this, Bun.mk_smul]
    congr 1
    exact (QuotientGroup.eq.2 (by simpa using hc)).symm)
  continuous_toFun := continuous_quot_lift _ (Bun.continuous_mk.comp
    (continuous_id.prodMk continuous_const))

theorem AqToAmark_mk (g : SO3) :
    AqToAmark (QuotientGroup.mk g) = Bun.mk g (QuotientGroup.mk 1 : K ⧸ C3) := rfl

theorem AqToAmark_AmarkToAq (x : Amark) : AqToAmark (AmarkToAq x) = x := by
  induction x using Bun.ind with
  | h g t =>
    induction t using QuotientGroup.induction_on with
    | H k =>
      rw [AmarkToAq_mk, AqToAmark_mk, Bun.mk_smul]
      congr 1
      exact congrArg QuotientGroup.mk (mul_one k)

theorem AmarkToAq_AqToAmark (y : Aq) : AmarkToAq (AqToAmark y) = y := by
  induction y using QuotientGroup.induction_on with
  | H g =>
    rw [AqToAmark_mk, AmarkToAq_mk]
    exact congrArg QuotientGroup.mk (mul_one g)

/-- **`A = SO(3) ×_{SO(2)} SO(2)/C₃` is `SO(3)/C₃`.** -/
def amarkHomeomorph : Amark ≃ₜ Aq where
  toFun := AmarkToAq
  invFun := AqToAmark
  left_inv := AqToAmark_AmarkToAq
  right_inv := AmarkToAq_AqToAmark
  continuous_toFun := AmarkToAq.continuous
  continuous_invFun := AqToAmark.continuous

theorem finite_HOne_A : Finite (HS (TopCat.of Amark) 1) := by
  have := finite_HOne_Aq
  exact Finite.of_equiv _ (hsIso amarkHomeomorph 1).symm.toLinearEquiv.toEquiv

/-! ### The homology of `A` from the Wang sequence -/

namespace Bun

theorem isZero_fibre_quotC3 {k : ℕ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    IsZero ((TopPair.toSSetPair.obj (polePair (K ⧸ C3))).left.homology Rz k) :=
  (hasSphereHomology_quotC3.isZero k hk0 hk1).of_iso (poleFibreIso k).symm

end Bun

/-- **`H_k(A) = 0` for `k ≥ 4`.** -/
theorem isZero_A_of_four_le {k : ℕ} (hk : 4 ≤ k) : IsZero (HS (TopCat.of Amark) k) := by
  have : Nonempty (K ⧸ C3) := ⟨QuotientGroup.mk 1⟩
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 2 := ⟨k - 2, by omega⟩
  exact isZero_fst_of (Bun.polePair (K ⧸ C3)) (q + 2) (Bun.isZero_fibre_quotC3 (by omega)
    (by omega)) ((hasSphereHomology_quotC3.isZero q (by omega) (by omega)).of_iso (Bun.wangIso q))

/-- **`H_3(A) ≅ H_1(K ⧸ C₃) ≅ ℤ`** (Wang). -/
def ATopIso : HS (TopCat.of Amark) 3 ≅ HS (TopCat.of (K ⧸ C3)) 1 :=
  have : Nonempty (K ⧸ C3) := ⟨QuotientGroup.mk 1⟩
  @asIso _ _ _ _ ((Bun.polePair (K ⧸ C3)).singularHomologyπ Rz (1 + 2))
    (isIso_π_of (Bun.polePair (K ⧸ C3)) 2 (Bun.isZero_fibre_quotC3 (by omega) (by omega))
      (Bun.isZero_fibre_quotC3 (by omega) (by omega))) ≪≫ Bun.wangIso 1

/-- A linear map between groups isomorphic to `ℤ` with a nonzero element in its kernel is zero. -/
theorem eq_zero_of_ker {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (eX : X ≃+ ℤ)
    (eY : Y ≃+ ℤ) (d : X →+ Y) {x : X} (hx : x ≠ 0) (hdx : d x = 0) (z : X) : d z = 0 := by
  have hgen (w : X) : w = (eX w) • eX.symm 1 := by
    apply eX.injective; simp
  have h1 : (eX x) • d (eX.symm 1) = 0 := by rw [← map_zsmul, ← hgen, hdx]
  have hn : eX x ≠ 0 := by rwa [ne_eq, map_eq_zero_iff _ eX.injective]
  have h2 : d (eX.symm 1) = 0 := by
    have := congrArg eY h1
    rw [map_zsmul, map_zero, smul_eq_mul, mul_eq_zero] at this
    exact (map_eq_zero_iff _ eY.injective).1 (this.resolve_left hn)
  rw [hgen z, map_zsmul, h2, smul_zero]

/-- The pair `(A, F)` of `A` and its fibre over the pole. -/
abbrev PA : TopPair.{0} := Bun.polePair (K ⧸ C3)

/-- **`H_2(A) = 0`.** In the Wang sequence `0 → H_2(A) → H_2(A, F) ≅ ℤ → H_1(F) ≅ ℤ → H_1(A) → 0`
the last group is finite, so the middle map is injective. -/
theorem isZero_A_two : IsZero (HS (TopCat.of Amark) 2) := by
  have : Nonempty (K ⧸ C3) := ⟨QuotientGroup.mk 1⟩
  -- `H_2(A) → H_2(A, F)` is injective.
  have hπ : Function.Injective (PA.singularHomologyπ Rz 2) :=
    (ModuleCat.mono_iff_injective _).1 ((PA.singularHomology_exact_space Rz 2).mono_g
      ((Bun.isZero_fibre_quotC3 (k := 2) (by omega) (by omega)).eq_of_src _ _))
  -- The groups `H_2(A, F) ≅ H_0(T)` and `H_1(F) ≅ H_1(T)` are `ℤ`.
  have hT := hasSphereHomology_quotC3
  have := hT.pathConnected
  obtain ⟨e0⟩ := SphericalRips.RipsCircle.nonempty_Hz_zero_of_pathConnected (K ⧸ C3)
  have eRel : HP PA 2 ≃+ ℤ :=
    (Bun.wangIso (T := K ⧸ C3) 0).toLinearEquiv.toAddEquiv.trans e0.toAddEquiv
  have eF : HS (TopCat.of ((Bun.projHom (T := K ⧸ C3)) ⁻¹' {cellPole})) 1 ≃+ ℤ :=
    (Bun.poleFibreIso (T := K ⧸ C3) 1).toLinearEquiv.symm.toAddEquiv.trans
      (Classical.choice hT.top).toLinearEquiv.toAddEquiv
  -- The connecting map `H_2(A, F) → H_1(F)` is injective.
  have hδ : ∀ y, (PA.singularHomologyδ Rz 2 1) y = 0 → y = 0 := by
    intro y hy
    by_contra hne
    have hzero := eq_zero_of_ker eRel eF (PA.singularHomologyδ Rz 2 1).hom.toAddMonoidHom hne hy
    -- Then `H_1(F) → H_1(A)` is injective, so `H_1(A)` contains `ℤ`.
    have hinj : Function.Injective (SSet.homologyMap (TopCat.toSSet.map PA.map) Rz 1) := by
      rw [← LinearMap.ker_eq_bot]
      refine (LinearMap.ker_eq_bot').2 fun z hz ↦ ?_
      have hex := PA.singularHomology_exact_subspace Rz 2 1
      rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
      obtain ⟨w, rfl⟩ := hex hz
      exact hzero w
    have hfin : Finite (HS PA.fst 1) := finite_HOne_A
    have : Finite ℤ := Finite.of_injective _ (hinj.comp eF.symm.injective)
    exact not_finite ℤ
  -- Hence `H_2(A) = 0`.
  have hz (a : HS PA.fst 2) : a = 0 := by
    have h1 : (PA.singularHomologyπ Rz 2).hom a = 0 := by
      apply hδ
      have := congrArg (fun φ ↦ φ.hom a) (PA.singularHomologyπ_comp_singularHomologyδ Rz 2 1)
      rw [ModuleCat.hom_comp, ModuleCat.hom_zero] at this
      exact this
    exact hπ (h1.trans (LinearMap.map_zero _).symm)
  exact @ModuleCat.isZero_of_subsingleton _ _ (HS PA.fst 2) ⟨fun a b ↦ by rw [hz a, hz b]⟩

end SphericalRips.ModelHom
