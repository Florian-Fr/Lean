module

public import TopComb.GenusIntegrality.FibreSymbols
public import TopComb.GenusIntegrality.TubeValue
public import TopComb.ChernCharacter.Character
public import TopComb.CliffordClasses.PointModules
public import TopComb.RealSphereBundles.PowerSumIntegrality

/-!
# The class of a Clifford bundle on the fibres

Let `H` be a complex Clifford bundle of dimension `2ᵐ` for the real vector bundle `ν` of rank
`2m > 0`. The part of degree `2m` of the Chern character of the class `σ_H` on `S(ν ⊕ ℝ)` has the
values `± 1` on the generators of the fibres.

* `TopComb.CliffordBundle.isPrimitive_symbol_of_rank`: over a point, the class `σ_H` is not a
  proper multiple, for every real vector space of dimension `2m`;
* `TopComb.TubeValue.abs_pairEval_eq_one`: the value of the Chern character of a primitive class of
  rank zero on a sphere of dimension `2m`;
* `TopComb.TubeValue.isUnitOnFibres_chernPart`: **the Chern character of `σ_H` on the fibres**.
-/

@[expose] public section

noncomputable section

open Topology Set CategoryTheory TauCeti Module Metric
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.IndexClasses TopComb.ProjectionBundle
open TopComb.NormalFieldCuts TopComb.InvolutionSignature TopComb.RealSphereBundles TopComb.KTheory

attribute [local instance] InnerProductSpace.complexToReal

namespace TopComb

theorem KTheory.IsPrimitive.of_pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) {b : K Y} (h : IsPrimitive (pull g b)) : IsPrimitive b := fun c y hy ↦
  h c (pull g y) (by rw [hy, map_zsmul])

section Point

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ν : ProjectionBundle PUnit.{1} V}

/-- The sphere bundle `S(ν ⊕ ℝ)` over a point is a sphere. -/
def ProjectionBundle.Cap.pointHomeo (ν : ProjectionBundle PUnit.{1} V) :
    ν.Cap ≃ₜ sphere (0 : (ν.sum (trivial PUnit ℝ)).fiber PUnit.unit) 1 where
  toFun z := ⟨⟨z.vec, z.vec_mem⟩, mem_sphere_zero_iff_norm.2 z.norm_vec⟩
  invFun v := .of PUnit.unit v.1.1 v.1.2 (mem_sphere_zero_iff_norm.1 v.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (Sph.continuous_vec.subtype_mk _).subtype_mk _
  continuous_invFun := Sph.continuous_iff.2
    ⟨continuous_const, continuous_subtype_val.comp continuous_subtype_val⟩

theorem ProjectionBundle.Cap.finrank_point [FiniteDimensional ℝ V] {r : ℕ} (hν : ν.HasRank r) :
    finrank ℝ ((ν.sum (trivial PUnit ℝ)).fiber PUnit.unit) = r + 1 := by
  rw [hν.sum hasRank_trivial PUnit.unit, finrank_self]

/-- **The class of a complex Clifford module of dimension `2ᵐ`** for a real vector space of
dimension `2m` is not a proper multiple. -/
theorem CliffordBundle.isPrimitive_symbol_of_rank [FiniteDimensional ℝ V] {ι : Type} [Fintype ι]
    [DecidableEq ι] {m : ℕ} (hν : ν.HasRank (2 * m)) (H : CliffordBundle ℂ ν ι)
    (ht : (H.pr PUnit.unit).trace = 2 ^ m) : IsPrimitive H.symbol := by
  let W := EuclideanSpace ℂ (Fin m)
  have : FiniteDimensional ℝ W := .complexToReal W
  have hW : finrank ℝ W = 2 * m := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  let T : W ≃ₗᵢ[ℝ] ν.fiber PUnit.unit := 
    (stdOrthonormalBasis ℝ W).equiv (stdOrthonormalBasis ℝ _) (finCongr (hW.trans (hν _).symm))
  let φ : W →L[ℝ] V :=
    (ν.fiber PUnit.unit).subtypeL.comp T.toContinuousLinearEquiv.toContinuousLinearMap
  have hφ (v : W) : ν.pr PUnit.unit (φ v) = φ v := (ν.mem_fiber).1 (T v).2
  let E : ComplexProjectionBundle PUnit W := .trivial PUnit W
  have hE : E.HasRank m := fun x ↦
    (ComplexProjectionBundle.hasRank_trivial x).trans finrank_euclideanSpace_fin
  have h (x : PUnit) (v : W) : ‖ν.pr x (φ v)‖ = ‖E.realify.pr x v‖ := by
    refine (congrArg norm (hφ v)).trans ?_
    exact T.norm_map v
  have h' (x : PUnit) (v : W) (_ : E.realify.pr x v = v) : ν.pr x (φ v) = φ v := hφ v
  have h₁ := (H.comap φ h).isPrimitive_symbol hE ht
  rw [CliffordBundle.symbol_comap h h'] at h₁
  exact h₁.of_pull

end Point

namespace TubeValue

section Values

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ν : ProjectionBundle PUnit.{1} V} {m : ℕ}

theorem subsingleton_point (R : Type) [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (AbsH R PUnit n) :=
  subsingleton_cohomologyGroup_of_contractible R (TopCat.of PUnit) hn

/-- **The value of the Chern character of a primitive class** of rank zero on a sphere of dimension
`2m > 0` is `± 1`. -/
theorem abs_pairEval_eq_one [ConnectedSpace ν.Cap] (hν : ν.HasRank (2 * (m + 1)))
    {a : K ν.Cap} (ha : IsPrimitive a)
    (ha' : pull (Cap.south ν) a = 0)
    {Φ : PairH ℝ ν.Cap (Cap.northCompl ν) (2 * m + 1 + 1)}
    (hΦ : toAbs _ _ Φ = chernPart ν.Cap ℝ (m + 1) a)
    {w : PairHomology ν.Cap (Cap.northCompl ν) (2 * m + 1 + 1)}
    {b : PairH ℤ ν.Cap (Cap.northCompl ν) (2 * m + 1 + 1)} (hb : pairEval w b = 1) :
    |pairEval w Φ| = 1 := by
  obtain ⟨g, hg, -, β, -, hβ, hβ'⟩ :=
    exists_generator_kPowerSum (Cap.pointHomeo ν) (Cap.finrank_point hν) m.succ_pos
  obtain ⟨c, hc⟩ := hβ (Cap.south ν PUnit.unit) a
  rw [← K.rankAt_pull, ha', map_zero, Int.cast_zero, zero_add] at hc
  have hc' := ha c β hc
  -- the class `Φ` as an integral class
  obtain ⟨g', hg'⟩ := Cap.exists_toAbs_eq (ν := ν) (n := 2 * m + 1 + 1) g
    (@Subsingleton.elim _ (subsingleton_point ℤ (by omega)) _ _)
  obtain ⟨γ, hγ, hγ'⟩ := exists_real_class g'
  obtain ⟨b', hb₁, hb₂⟩ := exists_real_class b
  obtain ⟨n, hn⟩ := hg (toAbs _ (2 * m + 1 + 1) b)
  have hi := Cap.injective_toAbs_northCompl (k := ℝ) (ν := ν) (n := 2 * m + 1 + 1) rfl
  have h₁ : b' = n • γ := hi (by
    rw [hb₁, map_zsmul, hγ, hg', hn]
    exact map_zsmul (changeRing (Int.castRingHom ℝ) _) n g)
  have h₂ : Φ = c • γ := hi (by
    rw [hΦ, map_zsmul, hγ, hg', hc, map_zsmul, chernPart_eq_kPowerSum ℝ m.succ_pos, hβ' ℝ,
      ← Int.cast_smul_eq_zsmul ℝ ((m + 1).factorial : ℤ), smul_smul]
    have h₃ : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h₄ : algebraMap ℚ ℝ ((m + 1).factorial : ℚ)⁻¹ * (((m + 1).factorial : ℤ) : ℝ) = 1 := by
      rw [map_inv₀, map_natCast, Int.cast_natCast, inv_mul_cancel₀ h₃]
    rw [h₄, one_smul]
    rfl)
  have h₃ : n * pairEval w g' = 1 := by
    have h₄ : pairEval w b' = 1 := by rw [hb₂, hb, Int.cast_one]
    rw [h₁, map_zsmul, hγ', zsmul_eq_mul] at h₄
    exact_mod_cast h₄
  have h₄ : |pairEval w g'| = 1 := Int.isUnit_iff_abs_eq.1 (.of_mul_eq_one_right _ h₃)
  rw [h₂, map_zsmul, hγ', zsmul_eq_mul, ← Int.cast_mul, ← Int.cast_abs, abs_mul, h₄, mul_one]
  rcases hc' with rfl | rfl <;> simp

end Values

/-! ### The fibres of a bundle -/

section Fibres

variable {B V : Type} [TopologicalSpace B] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The chart of the sphere over a point. -/
def pointChart (ν : ProjectionBundle PUnit.{1} V) :
    C((ν.pr PUnit.unit : V →ₗ[ℝ] V).range, ν.Cap) :=
  (Cap.chart ν).comp (fibreIncl (isIdempotentElem_pr ν) PUnit.unit)

theorem pointChart_fst (ν : ProjectionBundle PUnit.{1} V) (v) :
    (pointChart ν v).fst = (Cap.len ((2 : ℝ) • v.1) (1 - ‖v.1‖ ^ 2))⁻¹ • (2 : ℝ) • v.1 := rfl

theorem pointChart_ht (ν : ProjectionBundle PUnit.{1} V) (v) :
    (pointChart ν v).ht = (Cap.len ((2 : ℝ) • v.1) (1 - ‖v.1‖ ^ 2))⁻¹ * (1 - ‖v.1‖ ^ 2) := rfl

theorem len_chart (v : V) : Cap.len ((2 : ℝ) • v) (1 - ‖v‖ ^ 2) = 1 + ‖v‖ ^ 2 := by
  refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2 ?_
  rw [norm_smul, Real.norm_ofNat]
  ring

theorem injective_pointChart (ν : ProjectionBundle PUnit.{1} V) :
    Function.Injective (pointChart ν) := fun v v' h ↦ by
  have h₁ := congrArg Cap.fst h
  have h₂ := congrArg Cap.ht h
  rw [pointChart_fst, pointChart_fst, len_chart, len_chart] at h₁
  rw [pointChart_ht, pointChart_ht, len_chart, len_chart] at h₂
  have h₃ : 0 < 1 + ‖v.1‖ ^ 2 := by positivity
  have h₄ : 0 < 1 + ‖v'.1‖ ^ 2 := by positivity
  have h₅ : ‖v.1‖ ^ 2 = ‖v'.1‖ ^ 2 := by
    rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff h₃.ne' h₄.ne'] at h₂
    linarith
  rw [h₅] at h₁
  exact Subtype.ext (smul_right_injective V (two_ne_zero (α := ℝ))
    (smul_right_injective V (inv_ne_zero h₄.ne') h₁))

theorem isOpenEmbedding_pointChart [FiniteDimensional ℝ V]
    {ν : ProjectionBundle PUnit.{1} V} {r : ℕ}
    (hν : ν.HasRank r) : IsOpenEmbedding (pointChart ν) := by
  have : Fact (finrank ℝ ((ν.sum (trivial PUnit ℝ)).fiber PUnit.unit) = r + 1) :=
    ⟨Cap.finrank_point hν⟩
  have h : IsOpenEmbedding (Cap.pointHomeo ν ∘ pointChart ν) :=
    Continuous.isOpenEmbedding_of_injective (E := (ν.pr PUnit.unit : V →ₗ[ℝ] V).range)
      (F := EuclideanSpace ℝ (Fin r)) ((Cap.pointHomeo ν).continuous.comp (pointChart ν).continuous)
      ((Cap.pointHomeo ν).injective.comp (injective_pointChart ν))
      ((hν PUnit.unit).trans finrank_euclideanSpace_fin.symm)
  have h₁ := (Cap.pointHomeo ν).symm.isOpenEmbedding.comp h
  convert h₁ using 1
  exact funext fun v ↦ ((Cap.pointHomeo ν).symm_apply_apply _).symm

theorem mapsTo_pointChart (ν : ProjectionBundle PUnit.{1} V) :
    MapsTo (pointChart ν) {0}ᶜ (Cap.northCompl ν) := fun _ hv ↦
  Cap.mapsTo_chart (mapsTo_fibreIncl (isIdempotentElem_pr ν) PUnit.unit hv)

theorem mapsTo_pullMap {B' : Type} [TopologicalSpace B'] (g : C(B', B))
    (ν : ProjectionBundle B V) :
    MapsTo (Cap.pullMap (ν := ν) g) (Cap.northCompl (ν.pullback g)) (Cap.northCompl ν) :=
  fun _ hz ↦ hz

/-- **The Chern character of the class of a Clifford bundle on the fibres**: for a complex Clifford
bundle `H` of dimension `2ᵐ` for a real vector bundle of rank `2m > 0` the part of degree `2m` of
the Chern character of `σ_H` has the values `± 1` on the generators of the fibres. -/
theorem isUnitOnFibres_chernPart [FiniteDimensional ℝ V]
    {ν : ProjectionBundle B V} [ConnectedSpace ν.Cap] {ι : Type}
    [Fintype ι] [DecidableEq ι] {m : ℕ} (hν : ν.HasRank (2 * (m + 1))) (H : CliffordBundle ℂ ν ι)
    (ht : ∀ x, (H.pr x).trace = 2 ^ (m + 1)) :
    IsUnitOnFibres ν (r := 2 * m + 1) (chernPart ν.Cap ℝ (m + 1) H.symbol) := by
  intro Φ hΦ x
  let g : C(PUnit, B) := .const _ x
  let ν' := ν.pullback g
  have hν' : ν'.HasRank (2 * (m + 1)) := hν.pullback g
  have hR : finrank ℝ (ν'.pr PUnit.unit : V →ₗ[ℝ] V).range = 2 * m + 1 + 1 := hν' PUnit.unit
  have hi := isOpenEmbedding_pointChart hν'
  obtain ⟨⟨z, hz⟩⟩ := exists_localOrientation_of_chart
    (E := (ν'.pr PUnit.unit : V →ₗ[ℝ] V).range) (0 : (ν'.pr PUnit.unit : V →ₗ[ℝ] V).range) hR
  refine ⟨z, hz, ?_⟩
  obtain ⟨a, ha⟩ := exists_integral_dual _ hR hz
  let N : Set ν'.Cap := {z | z.ht = 1}
  have hN : IsClosed N := isClosed_eq Cap.continuous_ht continuous_const
  have h₀ (z : ν'.Cap) (hz : z ∈ N) : z = pointChart ν' 0 := by
    have hz' : z.ht = 1 := hz
    refine Cap.ext rfl ?_ ?_
    · rw [pointChart_fst, Cap.fst_eq_zero (by rw [hz', one_pow])]
      simp
    · rw [pointChart_ht, len_chart, hz']
      simp
  obtain ⟨b, hb⟩ := (bijective_pairPull_of_isOpenEmbedding (k := ℤ) hi hN
    (fun z hz ↦ ⟨0, (h₀ z hz).symm⟩) (mapsTo_pointChart ν') (fun v hv h ↦ hv (by
      rw [h, mem_ofPred_eq, pointChart_ht, len_chart]
      simp)) (2 * m + 1 + 1)).2 a
  have : ConnectedSpace ν'.Cap := ProjectionBundle.HasRank.connectedSpace_cap (r := 2 * m + 1) hν'
  have h₁ : fibreClass (isIdempotentElem_pr ν) (tubeClass Φ) x =
      pairPull (pointChart ν') (mapsTo_pointChart ν') _
        (pairPull (Cap.pullMap g) (mapsTo_pullMap g ν) _ Φ) := by
    rw [fibreClass, tubeClass, pairPull_pairPull, pairPull_pairPull]
    rfl
  have h₂ {k : Type} [CommRing k] (y : PairH k ν'.Cap (Cap.northCompl ν') (2 * m + 1 + 1)) :
      pairEval (z : PairHomology (ν'.pr PUnit.unit : V →ₗ[ℝ] V).range {0}ᶜ (2 * m + 1 + 1))
        (pairPull (pointChart ν') (mapsTo_pointChart ν') _ y) =
          pairEval (pairPush (pointChart ν') (mapsTo_pointChart ν') _ z) y :=
    pairEval_pairPull _ _ _ _
  refine (congrArg (fun y ↦ |pairEval z y|) h₁).trans ((congrArg abs (h₂ _)).trans ?_)
  refine abs_pairEval_eq_one (a := (H.pullback g).symbol) hν' ?_ ?_ ?_ (b := b) ?_
  · exact (H.pullback g).isPrimitive_symbol_of_rank hν' (ht x)
  · exact (H.pullback g).pull_south_symbol
  · rw [toAbs_pairPull, hΦ, H.symbol_pullback, chernPart_pull]
    rfl
  · exact (h₂ b).symm.trans ((congrArg (pairEval z) hb).trans ha)

end Fibres

end TubeValue

end TopComb
