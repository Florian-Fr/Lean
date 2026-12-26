module

public import TopComb.GenusIntegrality.FibreValues
public import TopComb.GenusIntegrality.RealFamilies
public import TopComb.GenusIntegrality.NormalSpinors
public import TopComb.GenusIntegrality.SeriesValues
public import TopComb.CliffordClasses.RealClasses
public import TopComb.RealSphereBundles.EvenPowerSums
public import TopComb.Index.SphereDegree

/-!
# The last power sum of an almost framed manifold

Let `C` be a closed connected oriented smooth manifold of dimension `4k`, `k ≥ 1`, and `P` an open
subset with a stable framing, `H¹(C, P; ℤ/2) = 0`, `H²(C, P; ℤ/2) = 0`, such that
`Hⁱ(C; ℝ) → Hⁱ(P; ℝ)` is injective for `0 < i < 4k`. Let `T` be the tangent bundle and `λ_k` the
coefficient of `x^{2k}` in the logarithm of `sinh(x/2) / (x/2)`.

* `TopComb.exists_topEval_chernPart_eq`: the Chern character of an element of `K(S²ᵐ)` has integral
  values;
* `TopComb.exists_topEval_classOf_even`: the values for families of real symmetric projections over
  spheres of dimension `4r`, `r` odd, are even;
* `TopComb.exists_powerSum_eq_two_mul`: **the number `λ_k ⟨s_{2k}(T ⊗ ℂ), [C]⟩` is an even integer
  `2a`**, and `a` is even if `k` is odd.

For the proof one embeds `C` in a Euclidean space of dimension `8q + 4k` such that the normal bundle
has a real Clifford bundle `S` of rank `16^q`. The class of `S ⊗ ℂ` defines a real vector bundle on
the sphere `S^{8q + 4k}`, and the value of its Chern character is `± ⟨A, [C]⟩`, for the class `A`
with `A₀ = 1` whose square is the multiplicative class of the complexified normal bundle for the
power series `(eˣ - 1)/x`.
-/

@[expose] public section

noncomputable section

open Topology Module Set Function TauCeti Manifold TopologicalSpace Metric PowerSeries
open CategoryTheory
open TopComb.FramedManifolds TopComb.ProjectionBundle TopComb.KTheory TopComb.RealSphereBundles
open TopComb.ChernCharacter TopComb.TubeValue

open scoped ContDiff

namespace TopComb

/-- The rank of an idempotent real matrix is the trace. -/
theorem trace_eq_rank_real {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A * A = A) : A.trace = A.rank := by
  rw [← Matrix.trace_toLin'_eq]
  have h : IsIdempotentElem (Matrix.toLin' A) := by
    change Matrix.toLin' A * Matrix.toLin' A = _
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hA]
  rw [(LinearMap.IsIdempotentElem.isProj_range _ h).trace]
  rfl

section Spheres

variable {Y S M : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup M]
  [NormedSpace ℝ M] [FiniteDimensional ℝ M] [ChartedSpace M Y] {m : ℕ}

theorem topEval_chernPart (hm : 0 < m) (o : HomologicalOrientation Y M (2 * m))
    (hM : finrank ℝ M = 2 * m) {x : K Y} {c : ℝ}
    (h : topEval o hM (kPowerSum Y ℝ hm x) = (m.factorial : ℝ) * c) :
    topEval o hM (chernPart Y ℝ m x) = c := by
  have h₃ : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [chernPart_eq_kPowerSum ℝ hm, map_smul, h, smul_eq_mul, map_inv₀, map_natCast,
    inv_mul_cancel_left₀ h₃]

/-- The value of the Chern character of an element of `K(S²ᵐ)` is an integer. -/
theorem exists_topEval_chernPart_eq (e : Y ≃ₜ sphere (0 : S) 1) (hS : finrank ℝ S = 2 * m + 1)
    (hm : 0 < m) (o : HomologicalOrientation Y M (2 * m)) (hM : finrank ℝ M = 2 * m) (x : K Y) :
    ∃ n : ℤ, topEval o hM (chernPart Y ℝ m x) = n := by
  obtain ⟨n, hn⟩ := exists_topEval_kPowerSum_eq e hS hm o hM x
  exact ⟨n, topEval_chernPart hm o hM (hn ℝ)⟩

/-- The value of the Chern character of the complexification of a real vector bundle on a sphere of
dimension `4r`, `r` odd, is an even integer. -/
theorem exists_topEval_classOf_even (e : Y ≃ₜ sphere (0 : S) 1) (hS : finrank ℝ S = 2 * m + 1)
    (hm : 0 < m) {r : ℕ} (hr : m = 2 * r) (hr' : Odd r) (o : HomologicalOrientation Y M (2 * m))
    (hM : finrank ℝ M = 2 * m) {N : ℕ} (g : C(Y, RealIdem N)) :
    ∃ n : ℤ, topEval o hM (chernPart Y ℝ m (RealIdem.classOf g)) = 2 * n := by
  subst hr
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  let Q := realProj ⟨fun x ↦ (g x).1, by fun_prop⟩ (fun x ↦ (g x).2.1) fun x ↦ (g x).2.2
  have h₁ (x : Y) : (g x).1.rank = (g y).1.rank := by
    have h₂ (z : Y) : (Q z).rank = (g z).1.rank := by
      have h₃ : (Q z).trace = ((g z).1.trace : ℂ) := (Complex.ofReal_sum _ _).symm
      rw [trace_eq_rank (Q.mul_self z), trace_eq_rank_real (g z).2.1, Complex.ofReal_natCast] at h₃
      exact_mod_cast h₃
    rw [← h₂, ← h₂]
    exact Q.rank_apply_eq x y
  obtain ⟨n, hn⟩ := exists_topEval_kPowerSum_realProj_eq e (by rw [hS]; ring) hr' hm o hM
    ⟨fun x ↦ (g x).1, by fun_prop⟩ (fun x ↦ (g x).2.1) (fun x ↦ (g x).2.2) h₁
  exact ⟨n, topEval_chernPart hm o hM (hn ℝ)⟩

end Spheres

section Bundles

variable {F C V ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace C] [T2Space C] [CompactSpace C] [ConnectedSpace C] [ChartedSpace F C]
  [IsManifold 𝓘(ℝ, F) ∞ C] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]

omit [T2Space C] [CompactSpace C] [ConnectedSpace C]
  [IsManifold 𝓘(ℝ, F) ∞ C] [ChartedSpace F C] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup F] in
/-- **The Chern character of the class of a Clifford bundle** in the degree of the first part. -/
theorem absPull_chernPart_eq {ν : ProjectionBundle C V}
    [ConnectedSpace ν.Cap] {κ : Type} [Fintype κ] [DecidableEq κ] (H : CliffordBundle ℂ ν κ)
    {m i : ℕ} {A : (EvenCohomology ℝ (TopCat.of C))⟦X⟧} (hA : H.IsClass m A)
    {y : AbsH ℝ C (2 * i)} (hy : evenClass (even_two_mul i) y = coeff i A) {j n : ℕ} (hj : 0 < j)
    (hjm : m + i = j) (hn : 2 * i + 2 * m = 2 * j) :
    chernPart ν.Cap ℝ j (H.symbol + (n : K ν.Cap)) =
      cohomologyCup hn (absPull (Cap.toBase ν) (2 * i) y) (chernPart ν.Cap ℝ m H.symbol) := by
  have h₁ : chernPart ν.Cap ℝ j (n : K ν.Cap) = 0 := by
    rw [chernPart_eq_kPowerSum ℝ hj, kPowerSum_natCast, smul_zero]
  rw [map_add, h₁, add_zero]
  refine evenClass_injective (even_two_mul j) ?_
  rw [← evenClass_mul (even_two_mul i) (even_two_mul m), evenClass_chernPart, evenClass_chernPart,
    ← hjm, hA.isFibreClass.2, CliffordBundle.coeff_classProduct, ← hy, mul_comm,
    CliffordBundle.coeff_classProduct_self _ hA.1]
  congr 1
  exact evenMap_evenClass _ _ _

/-- **The last power sum of an almost framed manifold.** Let `C` be a closed connected oriented
smooth manifold of dimension `4k`, `k ≥ 1`, with the tangent bundle `T`, and `P` an open subset with
a stable framing, `H¹(C, P; ℤ/2) = 0` and `H²(C, P; ℤ/2) = 0`, such that `Hⁱ(C; ℝ) → Hⁱ(P; ℝ)` is
injective for `0 < i < 4k`. Then `λ_k ⟨s_{2k}(T ⊗ ℂ), [C]⟩ = 2a` with an integer `a`, for the
coefficient `λ_k` of `x^{2k}` in `log (sinh(x/2) / (x/2))`, and `a` is even if `k` is odd. -/
theorem exists_powerSum_eq_two_mul {k d : ℕ} (hk : k ≠ 0) (hd : 2 * (2 * k) = d)
    (o : HomologicalOrientation C F d) (hF : finrank ℝ F = d) {T : ProjectionBundle C V}
    (R : haveI : IsManifold 𝓘(ℝ, F) 1 C := .of_le (n := ∞) (by simp); RealTangentModel 𝓘(ℝ, F) T)
    (b : OrthonormalBasis ι ℝ V) {r : ℕ} (hr : (T.complexify b).HasRank r)
    {P : Opens C} {F' W' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    (hP : haveI : IsManifold 𝓘(ℝ, F) 1 P := .of_le (n := ∞) (by simp); HasFraming 𝓘(ℝ, F) P F' W')
    (h₁ : Subsingleton (PairH (ZMod 2) C (P : Set C) 1))
    (h₂ : Subsingleton (PairH (ZMod 2) C (P : Set C) 2))
    (hinj : ∀ i, 0 < i → i < d → Injective
      (absPull (k := ℝ) (⟨Subtype.val, continuous_subtype_val⟩ : C(P, C)) i)) :
    ∃ a : ℤ, logSinhCoeff ℝ k * topEval (k := ℝ) o hF ((hr.evenPowerSum ℝ (2 * k)).val d) = 2 * a ∧
      (Odd k → Even a) := by
  subst hd
  have : IsManifold 𝓘(ℝ, F) 1 C := .of_le (n := ∞) (by simp)
  have := b.toBasis.finiteDimensional_of_finite
  obtain ⟨p⟩ : Nonempty C := inferInstance
  obtain rfl : r = finrank ℝ F := (hr p).symm.trans (R.hasRank.complexify b p)
  obtain ⟨q, V₁, _, _, _, θ, T₁, R₁, M, S, hq, hV, hθ, hR, hS⟩ :=
    exists_normal_spinorBundle hP h₁ h₂
  obtain ⟨m, hm⟩ : ∃ m, 4 * q = m + 1 := ⟨4 * q - 1, by omega⟩
  let ν := T₁.compl
  have hν : ν.HasRank (2 * (m + 1)) := by
    have h := R₁.hasRank.compl
    rwa [hV, Nat.add_sub_cancel, show 8 * q = 2 * (m + 1) by omega] at h
  replace hS : S.HasRank (2 ^ (m + 1)) := by
    rwa [show 16 = 2 ^ 4 by norm_num, ← pow_mul, hm] at hS
  have : ConnectedSpace ν.Cap := ProjectionBundle.HasRank.connectedSpace_cap (r := 2 * m + 1) hν
  -- the power sums
  have h₀ (i : ℕ) (hi : 0 < i) (hik : i < 2 * k) : hr.evenPowerSum ℝ i = 0 := by
    rw [← hr.evenClass_powerSum ℝ, R.powerSum_eq_zero_of_framing ℝ hP b hr hi
      (hinj (2 * i) (by omega) (by omega)), map_zero]
  let b₁ := stdOrthonormalBasis ℝ V₁
  have hT₁ := R₁.hasRank.complexify b₁
  have hν₁ := hν.complexify b₁
  have hs (i : ℕ) (hi : 0 < i) : hν₁.evenPowerSum ℝ i = -hr.evenPowerSum ℝ i := by
    rw [((R.comparison R₁).complexify b b₁).evenPowerSum_eq_of_id ℝ hr hT₁ i]
    refine eq_neg_of_add_eq_zero_right (hT₁.evenPowerSum_add_eq_zero ℝ hν₁ (fun x w hw ↦ ?_) ?_ hi)
    · obtain ⟨h₃, h₄⟩ := (T₁.compl.mem_fiber_complexify b₁).1 hw
      exact Complexify.ext_parts b₁
        ((T₁.re_complexify_pr b₁ x w).trans ((T₁.mem_fiber_compl.1 h₃).trans (map_zero _).symm))
        ((T₁.im_complexify_pr b₁ x w).trans ((T₁.mem_fiber_compl.1 h₄).trans (map_zero _).symm))
    · rw [finrank_euclideanSpace (𝕜 := ℂ), Fintype.card_fin]
      omega
  obtain ⟨A, hA, hA'⟩ := S.exists_isClass_complexify ℝ b₁ hν m.succ_pos hS
  have h₃ := hν₁.two_mul_coeff_eq hk (fun i hi hik ↦ by rw [hs i hi, h₀ i hi hik, neg_zero])
    hA.1 hA'
  let y : AbsH ℝ C (2 * (2 * k)) := (-(logSinhCoeff ℝ k / 2)) • hr.powerSum ℝ (2 * k)
  have hy : evenClass (even_two_mul (2 * k)) y = coeff (2 * k) A := by
    rw [map_smul, hr.evenClass_powerSum ℝ]
    rw [hs _ (by omega), smul_neg] at h₃
    have h₄ := congrArg ((2 : ℝ)⁻¹ • ·) h₃
    simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero (α := ℝ)), one_smul, smul_neg] at h₄
    rw [h₄, neg_smul, div_eq_inv_mul]
  -- the sphere
  let n := 2 * (2 * k + m) + 1
  let E₁ := EuclideanSpace ℝ (Fin (n + 1 + 1))
  have hE₁ : finrank ℝ E₁ = n + 1 + 1 := finrank_euclideanSpace_fin
  have : Fact (finrank ℝ E₁ = n + 1 + 1) := ⟨hE₁⟩
  let Y := sphere (0 : E₁) 1
  have hV₁ : finrank ℝ V₁ = n + 1 := by omega
  obtain ⟨φ⟩ := nonempty_onePoint_homeomorph_sphere (V := V₁) (E := E₁) (by rw [hV₁, hE₁])
  let i : C(V₁, Y) := ⟨fun v ↦ φ v, φ.continuous.comp OnePoint.continuous_coe⟩
  have hi : IsOpenEmbedding i := φ.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  obtain ⟨o'⟩ := SphereDegree.nonempty_orientation_sphere (V := E₁) (n := n + 1) (by omega)
  have : ConnectedSpace Y := connectedSpace_of_homeomorph_sphere (m := 2 * k + m + 1)
    (.refl Y) hE₁ (by omega)
  -- the family of real projections
  let f := S.tubeFamily
  let f' : C(ν.Cap, range f) := ⟨rangeFactorization f, f.continuous.subtype_mk _⟩
  have : ConnectedSpace (range f) :=
    isConnected_iff_connectedSpace.1 (isConnected_range f.continuous)
  let j : C(range f, RealIdem _) := .subtypeVal _
  let τ : K (range f) := pull j (RealIdem.taut _)
  have hτ : pull f' τ = S.complexify.symbol + (Fintype.card (Fin M) : K ν.Cap) := by
    rw [← S.pull_tubeFamily, ← RingHom.comp_apply, ← pull_comp]
    rfl
  let u := chernPart ν.Cap ℝ (m + 1) S.complexify.symbol
  have hu : absPull (Cap.south ν) (2 * m + 1 + 1) u = 0 :=
    (chernPart_pull ℝ (m + 1) (Cap.south ν) _).symm.trans (by
      rw [CliffordBundle.pull_south_symbol, map_zero])
  have hu' : IsUnitOnFibres ν (r := 2 * m + 1) u :=
    isUnitOnFibres_chernPart hν S.complexify fun x ↦ by
      rw [S.trace_complexify_pr hS, Nat.cast_pow, Nat.cast_ofNat]
  have hmem (x) (v : TangentSpace 𝓘(ℝ, F) x) : mvfderiv 𝓘(ℝ, F) θ x v ∈ T₁.fiber x :=
    (R₁.mem_fiber x _).2 ⟨v, hR x v⟩
  obtain ⟨G, ε, hε, hG⟩ := exists_topEval_eq (T := range f) hθ (ν := ν)
    (fun x v ↦ by rw [T₁.compl_pr, T₁.mem_fiber.1 (hmem x v), sub_self]) (fun x a ha ↦ by
      obtain ⟨u, hu⟩ := (R₁.mem_fiber x _).1 (T₁.pr_mem x a)
      have h₁ : inner ℝ (T₁.pr x a) (T₁.pr x a) = 0 := by
        rw [T₁.symm, T₁.idem, ← hu, hR]
        exact ha u
      rw [T₁.compl_pr, inner_self_eq_zero.1 h₁, sub_zero]) (r := 2 * m + 1) hν
    (even_two_mul (m + 1)) o hF (by omega) (even_two_mul _) hV₁ (by omega) hi o'
    finrank_euclideanSpace_fin f' (e := ⟨CliffordBundle.southValue (Fin M), Cap.south ν p,
      S.tubeFamily_south p⟩) (fun x ↦ Subtype.ext (S.tubeFamily_south x)) hu hu'
  have h₄ := hG (chernPart _ ℝ (2 * k + m + 1) τ) y (by
    refine (chernPart_pull ℝ (2 * k + m + 1) f' τ).symm.trans ?_
    rw [hτ]
    exact absPull_chernPart_eq S.complexify hA hy (by omega) (by omega) _)
  have h₅ : absPull G (n + 1) (chernPart _ ℝ (2 * k + m + 1) τ) =
      chernPart Y ℝ (2 * k + m + 1) (RealIdem.classOf (j.comp G)) := by
    refine (chernPart_pull ℝ (2 * k + m + 1) G τ).symm.trans ?_
    rw [← RealIdem.pull_taut, pull_comp]
    rfl
  have h₆ : topEval (k := ℝ) o hF y = -(logSinhCoeff ℝ k / 2) *
      topEval (k := ℝ) o hF ((hr.evenPowerSum ℝ (2 * k)).val (2 * (2 * k))) := map_smul _ _ _
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℤ, topEval (k := ℝ) o' finrank_euclideanSpace_fin
      (chernPart Y ℝ (2 * k + m + 1) (RealIdem.classOf (j.comp G))) = c ∧ (Odd k → Even c) := by
    by_cases hk' : Odd k
    · obtain ⟨c, hc⟩ := exists_topEval_classOf_even (m := 2 * k + m + 1) (.refl Y) hE₁ (by omega)
        (r := k + 2 * q) (by omega) (hk'.add_even (even_two_mul q)) o' finrank_euclideanSpace_fin
          (j.comp G)
      exact ⟨2 * c, hc.trans (by push_cast; rfl), fun _ ↦ even_two_mul c⟩
    · obtain ⟨c, hc⟩ := exists_topEval_chernPart_eq (m := 2 * k + m + 1) (.refl Y) hE₁ (by omega)
        o' finrank_euclideanSpace_fin (RealIdem.classOf (j.comp G))
      exact ⟨c, hc, fun h ↦ (hk' h).elim⟩
  have h₇ : (c : ℝ) = ε * (-(logSinhCoeff ℝ k / 2) *
      topEval (k := ℝ) o hF ((hr.evenPowerSum ℝ (2 * k)).val (2 * (2 * k)))) := by
    rw [← h₆, ← hc]
    exact (congrArg _ h₅).symm.trans h₄
  rcases hε with rfl | rfl
  · exact ⟨-c, by push_cast; linear_combination 2 * h₇, fun h ↦ (hc' h).neg⟩
  · exact ⟨c, by linear_combination -2 * h₇, hc'⟩

end Bundles

end TopComb
