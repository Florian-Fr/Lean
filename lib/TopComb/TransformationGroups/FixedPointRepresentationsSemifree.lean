module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
public import TauCeti.Geometry.Manifold.MFDeriv.Pi
public import TopComb.TransformationGroups.FixedPointRepresentationsCircle
public import TopComb.TransformationGroups.FixedPointRepresentationsProducts

@[expose] public section

/-!
# Semifree actions of the circle group on products of spheres

An action of a group `G` on `M` is semifree if every point which is fixed by an element `g ≠ 1` is
fixed by `G`.

* `TopComb.smul_eq_of_semifree`: the action of a compact Lie group `G` on the
  tangent space at a fixed point of a smooth semifree action is semifree;
* `TopComb.finrank_fixedTangentSubspace_eq_of_semifree`: let the circle group act smoothly and
  semifreely on the connected manifold `M` with finite `π_2(M)`, and let the pull-back of the
  tangent bundle along every map `S S(2) → M` be stably trivial. Then the dimension of the fixed
  point set is the same at all fixed points;
* `TopComb.isStablyTrivial_tangentBundleOf_sphere_pi`: the tangent bundle of a finite product of
  spheres is stably trivial;
* `TopComb.finrank_fixedTangentSubspace_eq_sphere_pi`: for a smooth semifree action of the circle
  group on a product of spheres of dimensions `n_i ≠ 0, 2` the components of the fixed point set
  have equal dimensions.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VI.11 and Exercise
VI.13 (p. 367).
-/

noncomputable section

open Bundle Set Topology CategoryTheory Function MulAction Module
open Metric (sphere)
open scoped Manifold ContDiff LaurentPolynomial

namespace TopComb

open LinearBundle KTheory EquivariantVectorBundle

/-! ### Laurent polynomials -/

section Laurent

/-- The sum `∑ c_k φ(k)` for a Laurent polynomial `∑ c_k Tᵏ` and a function `φ` on `ℤ`. -/
def laurentWeight (φ : ℤ → ℤ) : ℤ[T;T⁻¹] →+ ℤ :=
  (Finsupp.liftAddHom fun k => AddMonoidHom.mulRight (φ k)).comp
    (AddMonoidAlgebra.coeffAddEquiv (R := ℤ) (M := ℤ)).toAddMonoidHom

theorem laurentWeight_eq_sum (φ : ℤ → ℤ) (f : ℤ[T;T⁻¹]) :
    laurentWeight φ f = f.coeff.sum fun k a => a * φ k := rfl

@[simp]
theorem laurentWeight_T (φ : ℤ → ℤ) (m : ℤ) : laurentWeight φ (LaurentPolynomial.T m) = φ m := by
  refine (Finsupp.liftAddHom_apply_single _ _ _).trans ?_
  exact one_mul _

/-- The sum `∑ c_k k^j` is zero for `j ≤ 2` if the Laurent polynomial `∑ c_k Tᵏ` is divisible by
`(1 - T)³`. -/
theorem laurentWeight_pow_eq_zero {j : ℕ} (hj : j ≤ 2) {f : ℤ[T;T⁻¹]}
    (h : (1 - LaurentPolynomial.T 1) ^ 3 ∣ f) : laurentWeight (· ^ j) f = 0 := by
  obtain ⟨q, rfl⟩ := h
  have h1 : (laurentWeight (· ^ j)).comp (AddMonoidHom.mulLeft
      ((1 - LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) ^ 3)) = 0 := laurent_addHom_ext fun m => by
    have h2 : (1 - LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) ^ 3 * LaurentPolynomial.T m =
        LaurentPolynomial.T m - 3 • LaurentPolynomial.T (m + 1) + 3 • LaurentPolynomial.T (m + 2) -
          LaurentPolynomial.T (m + 3) := by
      have h3 : (LaurentPolynomial.T 2 : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 ^ 2 := by
        rw [LaurentPolynomial.T_pow]; rfl
      have h4 : (LaurentPolynomial.T 3 : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 ^ 3 := by
        rw [LaurentPolynomial.T_pow]; rfl
      rw [LaurentPolynomial.T_add, LaurentPolynomial.T_add, LaurentPolynomial.T_add, h3, h4]
      simp only [nsmul_eq_mul]
      push_cast
      ring
    rw [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, h2]
    simp only [map_sub, map_add, map_nsmul, laurentWeight_T, AddMonoidHom.zero_apply]
    interval_cases j <;> simp <;> ring
  exact DFunLike.congr_fun h1 q

/-- **An arithmetic lemma**: let `t_n`, `n ≥ 0`, be integers, `t_n = 0` for `n ≥ B`, such that the
sum of the `t_n` with `m ∣ n` has the same value `d` for all `m ≥ 2`. If `∑ t_n = 0` and
`∑ n² t_n = 0`, then `d = 0`. -/
theorem eq_zero_of_sum_dvd_eq {t : ℕ → ℤ} {B : ℕ} (hB : ∀ n, B ≤ n → t n = 0) {d : ℤ}
    (h : ∀ m, 2 ≤ m → ∑ n ∈ Finset.range B, (if m ∣ n then t n else 0) = d)
    (h0 : ∑ n ∈ Finset.range B, t n = 0) (h2 : ∑ n ∈ Finset.range B, (n : ℤ) ^ 2 * t n = 0) :
    d = 0 := by
  have h3 : t 0 = d := by
    rw [← h (B + 2) (by omega)]
    rcases B.eq_zero_or_pos with rfl | hB0
    · rw [hB 0 le_rfl, Finset.sum_range_zero]
    · rw [Finset.sum_eq_single 0]
      · rw [ite_eq_left (dvd_zero _)]
      · intro n hn h0
        rw [ite_eq_right fun h => ?_]
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h
        have := Finset.mem_range.1 hn
        omega
      · exact fun h => absurd (Finset.mem_range.2 hB0) h
  have h4 : ∀ k m, 2 ≤ m → B ≤ m + k → t m = 0 := fun k => by
    induction k with
    | zero => exact fun m _ hm => hB m hm
    | succ k ih =>
      intro m hm hk
      by_cases hmB : B ≤ m
      · exact hB m hmB
      have h5 := h m hm
      rw [Finset.sum_eq_add_of_mem 0 m (Finset.mem_range.2 (by omega))
        (Finset.mem_range.2 (by omega)) (by omega), ite_eq_left (dvd_zero _),
        ite_eq_left dvd_rfl, h3] at h5
      · linarith
      · rintro n - ⟨hn0, hnm⟩
        split_ifs with hd
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd
          exact ih n (by omega) (by omega)
        · rfl
  have h5 : ∀ m, 2 ≤ m → t m = 0 := fun m hm => h4 B m hm (by omega)
  have h6 : ∀ φ : ℕ → ℤ, ∑ n ∈ Finset.range B, φ n * t n = φ 0 * t 0 + φ 1 * t 1 := fun φ => by
    have h7 : ∑ n ∈ Finset.range B, φ n * t n = ∑ n ∈ Finset.range (B + 2), φ n * t n :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => by
        rw [hB n (not_lt.1 fun h => hn (Finset.mem_range.2 h)), mul_zero]
    rw [h7, ← Finset.sum_subset (Finset.range_mono (show 2 ≤ B + 2 by omega)) fun n _ hn => by
      rw [h5 n (not_lt.1 fun h => hn (Finset.mem_range.2 h)), mul_zero]]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h7 := h6 fun _ => 1
  have h8 := h6 fun n => (n : ℤ) ^ 2
  simp only [one_mul] at h7
  rw [h0] at h7
  rw [h2] at h8
  norm_num at h8
  rw [← h8, add_zero, h3] at h7
  exact h7.symm

/-- Let `f = ∑ c_k Tᵏ` be divisible by `(1 - T)³` such that the sum of the `c_k` with `m ∣ k` has
the same value `d` for all `m ≥ 2`. Then `d = 0`. -/
theorem eq_zero_of_laurentWeight_dvd {f : ℤ[T;T⁻¹]} (h : (1 - LaurentPolynomial.T 1) ^ 3 ∣ f)
    {d : ℤ} (hd : ∀ m : ℕ, 2 ≤ m → laurentWeight (fun k => if (m : ℤ) ∣ k then 1 else 0) f = d) :
    d = 0 := by
  let t : ℕ →₀ ℤ := f.coeff.mapDomain Int.natAbs
  have ht : ∀ φ : ℕ → ℤ, laurentWeight (fun k => φ k.natAbs) f = t.sum fun n a => a * φ n :=
    fun φ => (Finsupp.sum_mapDomain_index (h := fun n a => a * φ n) (fun _ => zero_mul _)
      fun _ _ _ => add_mul _ _ _).symm
  let B := t.support.sup id + 1
  have hs : ∀ n ∈ t.support, n < B := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  have ht' : ∀ φ : ℕ → ℤ, laurentWeight (fun k => φ k.natAbs) f =
      ∑ n ∈ Finset.range B, t n * φ n := fun φ => (ht φ).trans
    (Finsupp.sum_of_support_subset _ (fun n hn => Finset.mem_range.2 (hs n hn)) _
      fun _ _ => zero_mul _)
  refine eq_zero_of_sum_dvd_eq (t := t) (B := B) (fun n hn => ?_) (fun m hm => ?_) ?_ ?_
  · by_contra h0
    exact absurd (hs n (Finsupp.mem_support_iff.2 h0)) (not_lt.2 hn)
  · rw [← hd m hm]
    have h1 := ht' fun n => if m ∣ n then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, ← Int.natCast_dvd] at h1
    exact h1.symm
  · have h1 := ht' fun _ => 1
    simp only [mul_one] at h1
    rw [← h1]
    exact (congrArg (laurentWeight · f) (funext fun k => (pow_zero k).symm)).trans
      (laurentWeight_pow_eq_zero (Nat.zero_le _) h)
  · have h1 := ht' fun n => (n : ℤ) ^ 2
    simp only [Int.natCast_natAbs, sq_abs] at h1
    rw [Finset.sum_congr rfl fun n _ => mul_comm _ _, ← h1]
    exact laurentWeight_pow_eq_zero le_rfl h

end Laurent

/-! ### Characters and finite cyclic subgroups -/

section Characters

variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →ₜ* Circle}

/-- The sum of the values of the character `∑ c_k χᵏ` on the subgroup generated by an element `g` of
order `m` is `m` times the sum of the `c_k` with `m ∣ k`. -/
theorem sum_zpowers_traceHom_laurentRep (hχ : Injective χ) {g : G} [Fintype (Subgroup.zpowers g)]
    (f : ℤ[T;T⁻¹]) :
    ∑ h : Subgroup.zpowers g, traceHom (h : G) (laurentRep χ f) =
      (orderOf g : ℂ) * laurentWeight (fun k => if (orderOf g : ℤ) ∣ k then 1 else 0) f := by
  classical
  have h1 : (∑ h : Subgroup.zpowers g, (traceHom (h : G)).comp (laurentRep χ)) =
      ((AddMonoidHom.mulLeft (orderOf g : ℂ)).comp (Int.castAddHom ℂ)).comp
        (laurentWeight fun k => if (orderOf g : ℤ) ∣ k then 1 else 0) :=
    laurent_addHom_ext fun k => by
    let φ : Subgroup.zpowers g →* ℂ :=
      (Circle.coeHom.comp (zpowGroupHom k)).comp ((χ : G →* Circle).comp (Subgroup.subtype _))
    have h2 : φ = 1 ↔ (orderOf g : ℤ) ∣ k := by
      rw [orderOf_dvd_iff_zpow_eq_one]
      constructor
      · intro h
        have h3 : ((χ g ^ k : Circle) : ℂ) = 1 :=
          (congrArg (fun ψ : Subgroup.zpowers g →* ℂ => ψ ⟨g, Subgroup.mem_zpowers g⟩) h :)
        exact hχ (by
          rw [map_zpow, map_one]
          exact Circle.coe_injective (h3.trans Circle.coe_one.symm))
      · rintro h
        refine MonoidHom.ext ?_
        rintro ⟨_, j, rfl⟩
        change ((χ (g ^ j) ^ k : Circle) : ℂ) = 1
        rw [← map_zpow, ← zpow_mul, mul_comm, zpow_mul, h, one_zpow, map_one, Circle.coe_one]
    have h3 : ∑ h : Subgroup.zpowers g, traceHom (h : G) (laurentRep χ (LaurentPolynomial.T k)) =
        ∑ h, φ h := Finset.sum_congr rfl fun h _ => by
      rw [traceHom_laurentRep, LaurentPolynomial.eval₂_T]
      exact (Units.val_zpow_eq_zpow_val _ _).trans (Circle.coe_zpow _ _).symm
    rw [AddMonoidHom.finsetSum_apply]
    refine h3.trans ((sum_hom_units φ).trans ?_)
    change _ = (orderOf g : ℂ) * ((laurentWeight _ (LaurentPolynomial.T k) : ℤ) : ℂ)
    rw [laurentWeight_T]
    by_cases h : φ = 1
    · rw [ite_eq_left h, ite_eq_left (h2.1 h), Int.cast_one, mul_one, ← Nat.card_eq_fintype_card,
        Nat.card_zpowers]
    · rw [ite_eq_right h, ite_eq_right (mt h2.2 h), Int.cast_zero, mul_zero, Nat.cast_zero]
  have h2 := DFunLike.congr_fun h1 f
  rw [AddMonoidHom.finsetSum_apply] at h2
  exact h2

/-- If `χ : G → S¹` is an isomorphism, then `G` has elements of every order `m ≠ 0`. -/
theorem exists_orderOf_eq_of_bijective (hχ : Bijective χ) (m : ℕ) [NeZero m] :
    ∃ g : G, orderOf g = m := by
  obtain ⟨g, hg⟩ := hχ.2 (ZMod.toCircle (1 : ZMod m))
  refine ⟨g, ?_⟩
  rw [← orderOf_injective (χ : G →* Circle) hχ.1 g]
  change orderOf (χ g) = m
  rw [hg]
  refine (orderOf_injective (ZMod.toCircle (N := m)).toMonoidHom ZMod.injective_toCircle
    (Multiplicative.ofAdd 1)).trans ?_
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

end Characters

/-! ### Semifree actions -/

section Tangent

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  [MulAction G M] [ContMDiffSMul J IM ∞ G M] {x y : M}
  (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)
  [FiniteDimensional ℝ EG] [J.Boundaryless] [CompactSpace G] [IsTopologicalGroup G]
  {χ : G →ₜ* Circle}

omit [FiniteDimensional ℝ EG] in
/-- **The tangent representations of a semifree action**: let the compact Lie group `G` act smoothly
on `M` such that every fixed point of `g ∈ G` is a fixed point of `G`. If `x` is a fixed point of
`G` and `g` fixes the vector `v` in the representation `Θ_x` of `G` on the tangent space at `x`,
then `v` is fixed by `G`. -/
theorem smul_eq_of_semifree {g : G} (hg : ∀ z : M, g • z = z → ∀ h : G, h • z = z)
    {v : (tangentRep J IM hx).PointFiber} (hv : g • v = v) (h : G) : h • v = v := by
  obtain ⟨σ, e, -, hxe, he0, -, -, he, hσ, -⟩ :=
    TauCeti.exists_equivariant_contMDiff_chart_of_compactSpace (I := IM) (IG := J) (n := ⊤)
      le_top hx
  let w : EM := tangentRepEquiv J IM hx v
  have hw : ∀ h : G, h • v = v ↔ σ h w = w := fun h => by
    rw [hσ, ← (tangentRepEquiv J IM hx).injective.eq_iff, tangentRepEquiv_smul]
    rfl
  -- a multiple `r w`, `r ≠ 0`, of the vector is in the domain of the inverse chart
  have h1 : ∀ᶠ r : ℝ in 𝓝 0, r • w ∈ e.target :=
    (continuous_id.smul continuous_const).continuousAt.eventually_mem (by
      change e.target ∈ 𝓝 ((0 : ℝ) • w)
      rw [zero_smul, ← he0]
      exact e.open_target.mem_nhds (e.map_source hxe))
  obtain ⟨r, hr, hr0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
  have h2 := e.map_target hr
  have h3 := e.right_inv hr
  have h4 : g • e.symm (r • w) = e.symm (r • w) := by
    refine e.injOn (he g _ h2).1 h2 ?_
    rw [(he g _ h2).2, h3, map_smul, (hw g).1 hv]
  refine (hw h).2 (smul_right_injective EM hr0 ?_)
  change r • σ h w = r • w
  rw [← map_smul, ← h3, ← (he h _ h2).2, hg _ h4 h]

omit [FiniteDimensional ℝ EG] in
/-- The sum of the character of `Θ_x` over the subgroup generated by an element `g ≠ 1` of finite
order, for a semifree action. -/
theorem sum_zpowers_traceHom_tangentRep {g : G} [Fintype (Subgroup.zpowers g)]
    (hg : ∀ z : M, g • z = z → ∀ h : G, h • z = z) :
    ∑ h : Subgroup.zpowers g,
      traceHom (h : G) (Algebra.GrothendieckAddGroup.of (complexRep (tangentRep J IM hx)).cls) =
        (orderOf g : ℂ) * finrank ℝ (TauCeti.fixedTangentSubspace IM G x) := by
  let ρ := (tangentRep J IM hx).pointFiberRep
  let ρ' : Representation ℝ (Subgroup.zpowers g) _ := ρ.comp (Subgroup.zpowers g).subtype
  have h1 := sum_trace_eq_card_mul_finrank ρ'
  have h2 : ρ'.invariants = ρ.invariants := by
    refine le_antisymm (fun v hv h => ?_) fun v hv h => hv h
    exact smul_eq_of_semifree IM J hx hg (hv ⟨g, Subgroup.mem_zpowers g⟩) h
  rw [h2, finrank_invariants_tangentRep J IM hx, Nat.card_zpowers] at h1
  simp only [traceHom_complexRep]
  rw [← Complex.ofReal_sum]
  exact_mod_cast congrArg Complex.ofReal h1

include J hx hy in
/-- **Semifree actions of the circle group**: let `G` be isomorphic to the circle group and act
smoothly and semifreely on the connected manifold `M` with finite `π_2(M)`, and let the pull-back of
the tangent bundle along every map `S S(2) → M` be stably trivial. Then the dimensions of the fixed
point set at any two fixed points `x` and `y` agree. The dimension of the fixed point set at `x` is
the dimension of the space of the fixed tangent vectors at `x`. -/
theorem finrank_fixedTangentSubspace_eq_of_semifree [PathConnectedSpace M] (hχ : Bijective χ)
    (hG : ∀ (g : G) (z : M), g ≠ 1 → g • z = z → ∀ h : G, h • z = z)
    (hM : Finite (HomotopyGroup (Fin 2) M x))
    (hT : ∀ ψ : C(Suspension (CSphere 2), M),
      ((tangentBundleOf IM M).pullback ψ).IsStablyTrivial) :
    finrank ℝ (TauCeti.fixedTangentSubspace IM G x) =
      finrank ℝ (TauCeti.fixedTangentSubspace IM G y) := by
  have h1 := one_sub_pow_dvd_of_pullback_isStablyTrivial IM J hx hy hχ two_ne_zero
    (fun j h1 h2 => by obtain rfl : j = 1 := by omega
                       exact hM) hT
  have h2 := eq_zero_of_laurentWeight_dvd ((pow_dvd_pow _ (by norm_num)).trans h1)
    (d := (finrank ℝ (TauCeti.fixedTangentSubspace IM G x) : ℤ) -
      finrank ℝ (TauCeti.fixedTangentSubspace IM G y)) fun m hm => by
    have : NeZero m := ⟨by omega⟩
    obtain ⟨g, hg⟩ := exists_orderOf_eq_of_bijective hχ m
    have hg1 : g ≠ 1 := fun h => by
      rw [h, orderOf_one] at hg
      omega
    have : Finite (Subgroup.zpowers g) := Nat.finite_of_card_ne_zero (by
      rw [Nat.card_zpowers, hg]
      exact NeZero.ne m)
    have := Fintype.ofFinite (Subgroup.zpowers g)
    have h3 := sum_zpowers_traceHom_laurentRep hχ.1 (g := g)
      ((circleRepEquiv χ hχ).symm (tangentDifference J IM hx hy))
    rw [← circleRepEquiv_apply χ hχ, AddEquiv.apply_symm_apply] at h3
    simp only [show ∀ h : Subgroup.zpowers g, traceHom (h : G) (tangentDifference J IM hx hy) =
      traceHom (h : G) (.of (complexRep (tangentRep J IM hx)).cls) -
        traceHom (h : G) (.of (complexRep (tangentRep J IM hy)).cls) from
      fun h => map_sub _ _ _] at h3
    rw [Finset.sum_sub_distrib, sum_zpowers_traceHom_tangentRep IM J hx (hG g · hg1),
      sum_zpowers_traceHom_tangentRep IM J hy (hG g · hg1), ← mul_sub, hg] at h3
    have h4 := mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne m)) h3
    exact_mod_cast h4.symm
  omega

end Tangent

/-! ### Products of spheres -/

section Spheres

/-- A finite product of models without boundary is a model without boundary. -/
theorem boundaryless_modelWithCorners_pi {ι : Type*} [Fintype ι] {E H : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, TopologicalSpace (H i)]
    (I : ∀ i, ModelWithCorners ℝ (E i) (H i)) [∀ i, (I i).Boundaryless] :
    (ModelWithCorners.pi I).Boundaryless := ⟨by
  refine eq_univ_of_forall fun v => ?_
  choose w hw using fun i => (I i).range_eq_univ.symm ▸ mem_univ (v i)
  exact ⟨w, funext hw⟩⟩

variable {ι : Type} [Fintype ι] (n : ι → ℕ)

/-- The product of the unit spheres `S^{n_i}`. -/
def SphereFamily : Type := ∀ i, sphere (0 : EuclideanSpace ℝ (Fin (n i + 1))) 1

instance : TopologicalSpace (SphereFamily n) :=
  inferInstanceAs (TopologicalSpace (∀ i, sphere (0 : EuclideanSpace ℝ (Fin (n i + 1))) 1))

instance : ChartedSpace (ModelPi fun i => EuclideanSpace ℝ (Fin (n i))) (SphereFamily n) :=
  inferInstanceAs (ChartedSpace (ModelPi fun i => EuclideanSpace ℝ (Fin (n i)))
    (∀ i, sphere (0 : EuclideanSpace ℝ (Fin (n i + 1))) 1))

instance : IsManifold (ModelWithCorners.pi fun i => 𝓡 (n i)) ∞ (SphereFamily n) :=
  inferInstanceAs (IsManifold _ ∞ (∀ i, sphere (0 : EuclideanSpace ℝ (Fin (n i + 1))) 1))

/-- **The tangent bundle of a finite product of spheres is stably trivial.** -/
theorem isStablyTrivial_tangentBundleOf_sphere_pi :
    (tangentBundleOf (ModelWithCorners.pi fun i => 𝓡 (n i)) (SphereFamily n)).IsStablyTrivial := by
  have hF : ∀ i, Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n i + 1))) = n i + 1) := fun i =>
    ⟨finrank_euclideanSpace_fin⟩
  let W := ∀ i, EuclideanSpace ℝ (Fin (n i + 1))
  let c : ∀ i, sphere (0 : EuclideanSpace ℝ (Fin (n i + 1))) 1 → EuclideanSpace ℝ (Fin (n i + 1)) :=
    fun i => (↑)
  let f : SphereFamily n → W := fun x i => c i (x i)
  let e := Fintype.equivFin ι
  have hs : ∀ i, ContMDiff (𝓡 (n i)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n i + 1))) ∞ (c i) :=
    fun i => contMDiff_coe_sphere
  have hp : ∀ i, ContMDiff (ModelWithCorners.pi fun i => 𝓡 (n i)) (𝓡 (n i)) ∞
      fun x : SphereFamily n => x i := contMDiff_pi_iff.1 contMDiff_id
  have hf : ContMDiff (ModelWithCorners.pi fun i => 𝓡 (n i)) 𝓘(ℝ, W) ∞ f :=
    contMDiff_pi_module_iff.2 fun i => (hs i).comp (hp i)
  let ν : SphereFamily n → (Fin (Fintype.card ι) → ℝ) →ₗ[ℝ] W := fun x =>
    LinearMap.pi fun i => (LinearMap.proj (e i)).smulRight (c i (x i))
  refine isStablyTrivial_tangentBundleOf _ hf ν ?_ fun x => ?_
  · change Continuous fun (q : SphereFamily n × (Fin (Fintype.card ι) → ℝ)) i =>
      q.2 (e i) • c i (q.1 i)
    fun_prop
  · have hd : ∀ (v : TangentSpace (ModelWithCorners.pi fun i => 𝓡 (n i)) x) i,
        (show W from mfderiv (ModelWithCorners.pi fun i => 𝓡 (n i)) 𝓘(ℝ, W) f x v) i =
          mfderiv (𝓡 (n i)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n i + 1)))
            (c i) (x i) (v i) := fun v i => by
      have h1 := ((hs i).mdifferentiable (by simp) (x i)).hasMFDerivAt.comp x
        (TauCeti.hasMFDerivAt_apply (I := fun i => 𝓡 (n i)) i x)
      have h2 : HasMFDerivAt (ModelWithCorners.pi fun i => 𝓡 (n i))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n i + 1)))
          ((c i) ∘
            fun x : SphereFamily n => x i) x _ :=
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun i => EuclideanSpace ℝ (Fin (n i + 1))) i).hasMFDerivAt.comp x
          (hf.mdifferentiable (by simp) x).hasMFDerivAt
      exact DFunLike.congr_fun (hasMFDerivAt_unique h2 h1) v
    have hb := fun i => bijective_mfderiv_sphere_add (n := n i) (x i)
    constructor
    · intro w w' hw
      have h1 : ∀ i, (w.1 i, w.2 (e i)) = (w'.1 i, w'.2 (e i)) := fun i => (hb i).1 (by
        have h2 := congrFun hw i
        have h3 := congrArg (· + w.2 (e i) • c i (x i)) (hd w.1 i)
        have h4 := congrArg (· + w'.2 (e i) • c i (x i))
          (hd w'.1 i)
        exact h3.symm.trans (h2.trans h4))
      refine Prod.ext (funext fun i => congrArg (fun a : TangentSpace (𝓡 (n i)) (x i) × ℝ => a.1)
        (h1 i)) (funext fun j => ?_)
      have h2 := congrArg (fun a : TangentSpace (𝓡 (n (e.symm j))) (x (e.symm j)) × ℝ => a.2)
        (h1 (e.symm j))
      simpa only [e.apply_symm_apply] using h2
    · intro u
      choose a ha using fun i => (hb i).2 (u i)
      refine ⟨(fun i => (a i).1, fun j => (a (e.symm j)).2), funext fun i => ?_⟩
      refine Eq.trans ?_ (ha i)
      refine congrArg₂ (· + ·) (hd (fun i => (a i).1) i) ?_
      change (a (e.symm (e i))).2 • c i (x i) = (a i).2 • c i (x i)
      rw [e.symm_apply_apply]

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG) [J.Boundaryless]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup J ∞ G]
  [CompactSpace G] [IsTopologicalGroup G] {χ : G →ₜ* Circle}
  [MulAction G (SphereFamily n)]
  [ContMDiffSMul J (ModelWithCorners.pi fun i => 𝓡 (n i)) ∞ G (SphereFamily n)]
  {x y : SphereFamily n}

include J in
/-- **Semifree actions of the circle group on products of spheres**: let the circle group act
smoothly and semifreely on the product `S^{n_1} × ⋯ × S^{n_k}` of spheres of dimensions
`n_i ≠ 0, 2`. Then the components of the fixed point set have equal dimensions: the dimensions of
the spaces of the fixed tangent vectors at any two fixed points agree (G. E. Bredon, *Introduction
to Compact Transformation Groups*, Exercise VI.13 (p. 367)). -/
theorem finrank_fixedTangentSubspace_eq_sphere_pi (hn : ∀ i, n i ≠ 0) (hn2 : ∀ i, n i ≠ 2)
    (hχ : Bijective χ) (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y)
    (hG : ∀ (g : G) (z : SphereFamily n), g ≠ 1 → g • z = z → ∀ h : G, h • z = z) :
    finrank ℝ (TauCeti.fixedTangentSubspace (ModelWithCorners.pi fun i => 𝓡 (n i)) G x) =
      finrank ℝ (TauCeti.fixedTangentSubspace (ModelWithCorners.pi fun i => 𝓡 (n i)) G y) := by
  have := boundaryless_modelWithCorners_pi fun i => 𝓡 (n i)
  have : ∀ i, PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n i + 1))) 1) := fun i =>
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.succ_lt_succ (Nat.pos_of_ne_zero (hn i))) 0 zero_le_one)
  have : ∀ i, Subsingleton
      (HomotopyGroup (Fin 2) (sphere (0 : EuclideanSpace ℝ (Fin (n i + 1))) 1) (x i)) := fun i => by
    generalize x i = z
    have h1 := hn i
    have h2 := hn2 i
    generalize n i = m at *
    rcases eq_or_ne m 1 with rfl | h3
    · exact TauCeti.EuclideanSpace.subsingleton_homotopyGroup_sphere z
    · exact TauCeti.subsingleton_homotopyGroup_sphere_of_lt (n := m) finrank_euclideanSpace_fin
        (by rw [Nat.card_fin]; omega) z
  have : PathConnectedSpace (SphereFamily n) :=
    inferInstanceAs (PathConnectedSpace (∀ i, sphere (0 : EuclideanSpace ℝ (Fin (n i + 1))) 1))
  have : Subsingleton (HomotopyGroup (Fin 2) (SphereFamily n) x) :=
    HomotopyGroup.subsingleton_pi (N := Fin 2)
      (Z := fun i => sphere (0 : EuclideanSpace ℝ (Fin (n i + 1))) 1) (z := x)
  exact finrank_fixedTangentSubspace_eq_of_semifree _ J hx hy hχ hG inferInstance
    fun ψ => (isStablyTrivial_tangentBundleOf_sphere_pi n).pullback ψ

end Spheres

end TopComb
