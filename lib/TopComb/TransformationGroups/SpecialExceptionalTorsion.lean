module

public import TopComb.Cech.LoopHomology
public import TopComb.TransformationGroups.OrientableOrbitsPrincipal
public import TopComb.TransformationGroups.OrientableOrbitsSingular
public import TopComb.TransformationGroups.SurfaceOrbitSpaceSides

@[expose] public section

/-!
# Special exceptional orbits and 2-torsion

Theorem IV.8.7 (i) (p. 212) of G. E. Bredon, *Introduction to Compact Transformation Groups*, and
the remark in its statement, for actions of a connected compact Lie group `G` on a manifold `M` with
orbits of any codimension.

* `TopComb.exists_isTorsorData_dual`: the double cover of `M` dual to the strata of codimension one.
* `TopComb.IsSpecialExceptionalOrbit.exists_two_sides`,
  `TopComb.monodromy_ne_zero_of_two_sides`: its monodromy along the loop `s ↦ g(s) x` in a special
  exceptional orbit `G(x)` is not trivial, where `g(0) = 1` and `g(1) ∈ G_x` acts as a reflection on
  a slice.
* `TopComb.loopHomology_smulPoint_eq`,
  `TopComb.exists_path_stabilizer_eq_of_isPrincipalOrbit`: loops of `G/L` give homologous loops in
  the orbits of points that are joined by a path of points fixed by `L`, and principal orbits are
  joined by such paths.
* `TopComb.not_isSpecialExceptionalOrbit_of_homology`: Theorem IV.8.7 (i). Twice the loop above is
  homotopic to a loop in a principal orbit, so its class is an element of order two in `H₁(M; ℤ)`.
* `TopComb.singularHomologyMap_orbit_eq_zero`: `H₁(P; ℤ) → H₁(M; ℤ)` is trivial for the principal
  orbits `P` if `H₁(Q; ℤ) = 0` for some orbit `Q`.
-/

noncomputable section

open Set Filter Topology MulAction Function Module
open scoped ContDiff

namespace TopComb

/-! ### The double cover dual to the strata of codimension one -/

section DoubleCover

variable {G M : Type*} [Group G] [TopologicalSpace M] [MulAction G M] {n : ℕ}

/-- **Colourings exist near all points**: the points of codimension at least three do not matter,
since their complement in small neighbourhoods has only trivial double covers. -/
theorem exists_coloursNear_of_strataChart (hch : ∀ z : M, ∃ e F, IsStrataChart G n z e F) (z : M) :
    ∃ g, ColoursNear (stratumCodim G n) g z := by
  have hC : IsClosed {y : M | stratumCodim G n y ≤ 2}ᶜ :=
    (isOpen_stratumCodim_le hch 2).isClosed_compl
  have hcon : Cech.ConicalCharts (EuclideanSpace ℝ (Fin n)) (stratumCodim G n)
      {y : M | stratumCodim G n y ≤ 2}ᶜ 3 := by
    refine conicalCharts_of_forall_isStrataChart hch fun z hz => ?_
    rw [mem_compl_iff, mem_ofPred_eq, not_le] at hz
    refine ⟨hz, fun e F he a ha => ?_⟩
    rw [mem_compl_iff, mem_ofPred_eq, he.stratumCodim_eq_of_mem ha]
    omega
  obtain ⟨V, hV, hzV, -, -, hT⟩ := hcon.exists_trivialDoubleCoversOn hC z univ_mem
  rw [compl_compl] at hT
  obtain ⟨g, hg⟩ := exists_forall_coloursAt hch (hV.inter (isOpen_stratumCodim_le hch 2)) hT
    fun y hy => exists_coloursNear hch y hy.2
  refine ⟨g, ?_⟩
  filter_upwards [hV.mem_nhds hzV] with y hy
  by_cases hy2 : stratumCodim G n y ≤ 2
  · exact hg y ⟨hy, hy2⟩
  · exact ⟨fun h => by omega, fun h => by omega⟩

/-- **The double cover dual to the strata of codimension one**: there is a double cover of `M` with
a section `m` over `{κ = 0}` which has, relative to a section near a point `z` with `κ(z) = 1`, both
values near `z`. -/
theorem exists_isTorsorData_dual (hch : ∀ z : M, ∃ e F, IsStrataChart G n z e F) :
    ∃ (t : M → M → ZMod 2) (m : M → ZMod 2), Cech.IsTorsorData univ t ∧
      Cech.IsTorsorSection {z | stratumCodim G n z = 0} t m ∧
      ∀ z, stratumCodim G n z = 1 →
        ¬∃ c, ∀ᶠ y in 𝓝 z, stratumCodim G n y = 0 → t z y + m y = c := by
  choose h hh using exists_coloursNear_of_strataChart hch
  have hcst : ∀ x y, ∃ c, ColoursNear (stratumCodim G n) (h x) y →
      ∀ᶠ w in 𝓝 y, stratumCodim G n w = 0 → h x w - h y w = c := fun x y => by
    by_cases hy : ColoursNear (stratumCodim G n) (h x) y
    · obtain ⟨c, hc⟩ := hy.exists_sub_eq hch (hh y)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h1 => (hy h1).elim⟩
  choose t ht using hcst
  have htxx : ∀ x, t x x = 0 := fun x => by
    obtain ⟨v, h4, hv⟩ := exists_stratumCodim_eq_zero hch x (ht x x (hh x))
    rw [← h4 hv, sub_self]
  have hz : ∀ x, ∀ᶠ y in 𝓝 x, stratumCodim G n y = 0 → t x y = h x y - h y y := fun x => by
    filter_upwards [eventually_eventually_nhds.2 (hh x)] with y hxy hy0
    exact ((ht x y hxy).self_of_nhds hy0).symm
  refine ⟨t, fun y => h y y, fun x _ => ?_, fun x hx => ?_, fun z hz1 => ?_⟩
  · filter_upwards [eventually_eventually_nhds.2 (hh x)] with y hxy
    filter_upwards [eventually_eventually_nhds.2 hxy, eventually_eventually_nhds.2 (hh y),
      eventually_eventually_nhds.2 (ht x y hxy)] with w hxw hyw hc
    obtain ⟨v, ⟨h1, h2, h3⟩, hv⟩ := exists_stratumCodim_eq_zero hch w
      (inter_mem (ht x w hxw) (inter_mem (ht y w hyw) hc))
    rw [htxx, ← h1 hv, ← h2 hv, ← h3 hv]
    ring
  · filter_upwards [hz x, eventually_stratumCodim_eq_zero hch x,
      (hh x).self_of_nhds.1 hx] with y h1 h2 h3
    rw [htxx, zero_add, h1 (h2 hx), sub_add_cancel, h3]
  · rintro ⟨c, hc⟩
    refine (hh z).self_of_nhds.2 hz1 ⟨c, ?_⟩
    filter_upwards [hc, hz z] with y h1 h2 h0
    rw [← h1 h0, h2 h0, sub_add_cancel]

end DoubleCover

/-! ### The loop of a special exceptional orbit -/

section Reflection

variable {K : Type*} [Group K] {m : ℕ} (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- **The reflection of a special exceptional slice**: if the fixed space of an orthogonal action
is a hyperplane, then some `k` acts as the reflection in this hyperplane. -/
theorem exists_reflection_of_finrank_orthogonalFixed (hF : finrank ℝ (orthogonalFixed ρ) + 1 = m) :
    ∃ (v : EuclideanSpace ℝ (Fin m)) (k : K), orthogonalOp ρ k v = -v ∧
      ∀ u, u ∈ orthogonalFixed ρ ↔ inner ℝ v u = 0 := by
  set F := orthogonalFixed ρ
  have h1 : finrank ℝ Fᗮ = 1 := by
    have := F.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨⟨v, hvF⟩, hv0, hv⟩ := finrank_eq_one_iff'.1 h1
  have hv0' : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hmem : ∀ u, u ∈ F ↔ inner ℝ v u = 0 := fun u => by
    refine ⟨fun hu => F.inner_left_of_mem_orthogonal hu hvF, fun hu => ?_⟩
    rw [← F.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
    rw [← show c • v = w from congrArg Subtype.val hc, inner_smul_left, hu, mul_zero]
  have hvF' : v ∉ F := fun h => hv0' (inner_self_eq_zero.1 ((hmem v).1 h))
  obtain ⟨k, hk⟩ : ∃ k, orthogonalOp ρ k v ≠ v := by
    by_contra! h
    exact hvF' (mem_orthogonalFixed.2 h)
  refine ⟨v, k, ?_, hmem⟩
  have hkF : orthogonalOp ρ k v ∈ Fᗮ := (Submodule.mem_orthogonal _ _).2 fun u hu => by
    rw [← mem_orthogonalFixed.1 hu k, ContinuousLinearMap.inner_map_map_of_mem_unitary
      (orthogonalOp_mem_unitary ρ k)]
    exact F.inner_right_of_mem_orthogonal hu hvF
  obtain ⟨c, hc⟩ := hv ⟨_, hkF⟩
  have hc' : c • v = orthogonalOp ρ k v := congrArg Subtype.val hc
  have hn := congrArg norm hc'
  rw [norm_orthogonalOp_apply, norm_smul, Real.norm_eq_abs] at hn
  have h2 : |c| = 1 := by
    have := norm_ne_zero_iff.2 hv0'
    field_simp at hn
    exact hn
  rcases eq_or_eq_neg_of_abs_eq h2 with rfl | rfl
  · exact absurd (by rw [← hc', one_smul]) hk
  · rw [← hc', neg_one_smul]

end Reflection

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

section Loop

variable {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {M : Type u} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]
  [PreconnectedSpace (orbitRel.Quotient G M)]

include I

/-- **The two sides of a special exceptional orbit.** At a point `x` of a special exceptional orbit
there are a path `ζ` through `x`, whose other points near `x` lie in principal orbits, and an
element `k` of `G_x` that reverses it, such that the dual double cover takes different values on the
two sides. -/
theorem IsSpecialExceptionalOrbit.exists_two_sides (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) {x : M} (hx : IsSpecialExceptionalOrbit G x)
    {t : M → M → ZMod 2} {m : M → ZMod 2} (ht : Cech.IsTorsorData univ t)
    (hm : Cech.IsTorsorSection {z | stratumCodim G n z = 0} t m)
    (hd : ∀ z, stratumCodim G n z = 1 →
      ¬∃ c, ∀ᶠ y in 𝓝 z, stratumCodim G n y = 0 → t z y + m y = c) :
    ∃ (ζ : C(ℝ, M)) (k : G), ζ 0 = x ∧ (∀ a, k • ζ a = ζ (-a)) ∧
      ∀ᶠ a in 𝓝[>] 0, stratumCodim G n (ζ a) = 0 ∧
        t x (ζ (-a)) + m (ζ (-a)) ≠ t x (ζ a) + m (ζ a) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  obtain ⟨hxe, S, l, ρ, ψ, hS, hρ, hψ, hF⟩ := hx
  have hκx : stratumCodim G n x = 1 := by
    have := finrank_orthogonalFixed_add_stratumCodim I hM hMn hS hψ
    omega
  obtain ⟨v, k, hkv, hvF⟩ := exists_reflection_of_finrank_orthogonalFixed ρ hF
  set v₀ := ψ ⟨x, hS.mem⟩
  have hx₀ : (ψ.symm v₀ : M) = x := by simp [v₀]
  have hv₀ : v₀ ∈ orthogonalFixed ρ :=
    (mem_pointsOfType_iff_mem_orthogonalFixed hS hψ ⟨x, hS.mem⟩).1 rfl
  -- the points of the slice near `x` off the hyperplane lie in principal orbits
  have hκ : ∀ᶠ y in 𝓝 x, stratumCodim G n y ≠ 0 → orbitTypeOf G y = orbitTypeOf G x := by
    obtain ⟨e, F', he⟩ := exists_strataChart I hM hMn x
    filter_upwards [he.isOpenEmbedding.isOpen_range.mem_nhds ⟨0, he.apply_zero⟩]
    rintro _ ⟨p, rfl⟩ hp
    have hpF : p ∈ F' := by
      by_contra h
      have := he.codim_lt p h
      omega
    have := he.orbitType_eq 0 1 one_ne_zero p hpF
    rwa [smul_zero, zero_add, he.apply_zero] at this
  have htype : ∀ (g : G) (u : EuclideanSpace ℝ (Fin l)),
      orbitTypeOf G (g • (ψ.symm u : M)) = orbitTypeOf G x ↔ inner ℝ v u = 0 := fun g u => by
    rw [orbitTypeOf_smul, ← hvF]
    have := mem_pointsOfType_iff_mem_orthogonalFixed hS hψ (ψ.symm u)
    rwa [ψ.apply_symm_apply] at this
  -- a chart around the orbit
  obtain ⟨c, -, hc⟩ := exists_coveringDim_quotient_eq hG
    (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))
  obtain ⟨σ, hσ0, hσ⟩ := hS.exists_tubeChart I hc
  let j : EuclideanSpace ℝ (Fin c) × EuclideanSpace ℝ (Fin l) → M :=
    fun p => ((σ 0)⁻¹ * σ p.1) • (ψ.symm p.2 : M)
  have hj : IsOpenEmbedding j := by
    have := (Homeomorph.smul (α := M) (σ 0)⁻¹).isOpenEmbedding.comp
      (hσ.comp ((Homeomorph.refl _).isOpenEmbedding.prodMap ψ.symm.isOpenEmbedding))
    convert this using 1
    ext p
    exact mul_smul _ _ _
  have hj0 : ∀ u, j (0, u) = ψ.symm u := fun u => by simp [j]
  have hjκ : ∀ p, orbitTypeOf G (j p) = orbitTypeOf G x ↔ inner ℝ v p.2 = 0 :=
    fun p => htype _ _
  let φ : M → ZMod 2 := fun y => t x y + m y
  have hφ : ∀ᶠ y in 𝓝 x, stratumCodim G n y = 0 → ∀ᶠ y' in 𝓝 y, φ y' = φ y := by
    filter_upwards [ht x (mem_univ _)] with y h1 h0
    filter_upwards [h1, hm y h0] with y' h2 h3
    linear_combination h2 + h3
  have hjx : j (0, v₀) = x := by rw [hj0, hx₀]
  have hjt : Tendsto j (𝓝 (0, v₀)) (𝓝 x) := hjx ▸ hj.continuous.tendsto _
  have hnear := hjt.eventually (hκ.and hφ)
  obtain ⟨r, hr, hrh⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  -- the function `φ` is constant on both sides
  have hside : ∀ s : ℝ, ∃ a, ∀ p ∈ Metric.ball (0, v₀) r, 0 < s * inner ℝ v p.2 → φ (j p) = a := by
    intro s
    have hconv : Convex ℝ (Metric.ball ((0 : EuclideanSpace ℝ (Fin c)), v₀) r ∩
        {p | 0 < s * inner ℝ v p.2}) := by
      refine (convex_ball _ _).inter ?_
      have := convex_halfSpace_gt ((s • innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin c)) (EuclideanSpace ℝ (Fin l)))).isLinear 0
      exact this
    by_cases hne : (Metric.ball ((0 : EuclideanSpace ℝ (Fin c)), v₀) r ∩
        {p | 0 < s * inner ℝ v p.2}).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      refine ⟨φ (j p₀), fun p hp hps => Cech.eq_of_eventually_eq (f := φ ∘ j) hconv.isPreconnected
        (fun q hq => mem_nhdsWithin_of_mem_nhds ?_) hp₀ ⟨hp, hps⟩⟩
      refine hj.continuous.continuousAt.eventually ((hrh q hq.1).2 ?_)
      by_contra h
      have h1 := (hjκ q).1 ((hrh q hq.1).1 h)
      exact (show 0 < s * inner ℝ v q.2 from hq.2).ne' (by rw [h1, mul_zero])
    · exact ⟨0, fun p hp hps => (hne ⟨p, hp, hps⟩).elim⟩
  obtain ⟨a₁, ha₁⟩ := hside 1
  obtain ⟨a₂, ha₂⟩ := hside (-1)
  have hball : j '' Metric.ball (0, v₀) r ∈ 𝓝 x :=
    hjx ▸ hj.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds _ hr)
  have ha : a₂ ≠ a₁ := by
    rintro rfl
    refine hd x hκx ⟨a₂, ?_⟩
    filter_upwards [hball]
    rintro _ ⟨p, hp, rfl⟩ hp0
    have h1 : inner ℝ v p.2 ≠ 0 := fun h => by
      have h2 := (isPrincipalOrbit_iff_stratumCodim_eq_zero I hM hMn _).2 hp0
      obtain ⟨K, hK, -⟩ := hxe.2
      exact hxe.1 ((isPrincipalOrbit_iff_mem_pointsOfType h2).2 ((hjκ p).2 h).symm)
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · exact ha₂ p hp (by linarith)
    · exact ha₁ p hp (by linarith)
  -- the path
  let ζ : C(ℝ, M) := ⟨fun a => ψ.symm (v₀ + a • v), by fun_prop⟩
  have hζj : ∀ a, ζ a = j (0, v₀ + a • v) := fun a => (hj0 _).symm
  have hvv : 0 < inner ℝ v v := by
    refine lt_of_le_of_ne real_inner_self_nonneg fun h => ?_
    have h1 : orthogonalFixed ρ = ⊤ := Submodule.eq_top_iff'.2 fun u => (hvF u).2 (by
      rw [inner_self_eq_zero.1 h.symm, inner_zero_left])
    rw [h1, finrank_top, finrank_euclideanSpace_fin] at hF
    omega
  have hin : ∀ a : ℝ, inner ℝ v (v₀ + a • v) = a * inner ℝ v v := fun a => by
    rw [inner_add_right, (hvF v₀).1 hv₀, inner_smul_right, zero_add]
  have hbr : ∀ᶠ a : ℝ in 𝓝 0, ((0 : EuclideanSpace ℝ (Fin c)), v₀ + a • v) ∈
      Metric.ball (0, v₀) r := by
    have h1 : Continuous fun a : ℝ => ((0 : EuclideanSpace ℝ (Fin c)), v₀ + a • v) := by fun_prop
    refine h1.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds ?_)
    simpa using hr
  have hbr' : ∀ᶠ a : ℝ in 𝓝 0, ((0 : EuclideanSpace ℝ (Fin c)), v₀ + (-a) • v) ∈
      Metric.ball (0, v₀) r := by
    have := (continuous_neg (G := ℝ)).tendsto 0
    rw [neg_zero] at this
    exact this.eventually hbr
  refine ⟨ζ, k, by simp [ζ, hx₀], fun a => ?_, ?_⟩
  · change (k : G) • (ψ.symm (v₀ + a • v) : M) = ψ.symm (v₀ + (-a) • v)
    rw [← hψ, map_add, map_smul, hkv, mem_orthogonalFixed.1 hv₀, smul_neg, neg_smul]
  · filter_upwards [self_mem_nhdsWithin, hbr.filter_mono nhdsWithin_le_nhds,
      hbr'.filter_mono nhdsWithin_le_nhds] with a ha0 h1 h2
    have h3 : 0 < a * inner ℝ v v := mul_pos ha0 hvv
    constructor
    · by_contra h
      rw [hζj] at h
      have := (hjκ _).1 ((hrh _ h1).1 h)
      rw [hin] at this
      exact h3.ne' this
    · rw [hζj, hζj]
      have h4 := ha₁ _ h1 (by rw [hin]; linarith)
      have h5 := ha₂ _ h2 (by rw [hin]; linarith)
      change φ _ ≠ φ _
      rw [h4, h5]
      exact ha

omit [SecondCountableTopology M] [CompactSpace G] [T2Space M] [LieGroup I ∞ G] I
  [ChartedSpace H G] [PreconnectedSpace (orbitRel.Quotient G M)] in
/-- **The monodromy along a special exceptional orbit** of the dual double cover is not trivial. -/
theorem monodromy_ne_zero_of_two_sides {n : ℕ} {x : M}
    {t : M → M → ZMod 2} {m : M → ZMod 2} (ht : Cech.IsTorsorData univ t)
    (hm : Cech.IsTorsorSection {z | stratumCodim G n z = 0} t m) {ζ : C(ℝ, M)} {k : G}
    (h0 : ζ 0 = x) (hk : ∀ a, k • ζ a = ζ (-a))
    (hζ : ∀ᶠ a in 𝓝[>] 0, stratumCodim G n (ζ a) = 0 ∧
        t x (ζ (-a)) + m (ζ (-a)) ≠ t x (ζ a) + m (ζ a))
    (g : Path (1 : G) k) (γ : Path x x) (hγ : ∀ s, γ s = g s • x) :
    Cech.monodromy t γ ≠ 0 := by
  obtain ⟨b, hb, hbζ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hζ
  let F : unitInterval × unitInterval → M := fun p => g p.1 • ζ (p.2 * b)
  have hF : Continuous F := (g.continuous.comp continuous_fst).smul
    (ζ.continuous.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_const))
  have hba : ∀ r : unitInterval, r ≠ 0 → (r * b : ℝ) ∈ Ioc 0 b := fun r hr =>
    ⟨mul_pos (lt_of_le_of_ne r.2.1 fun h => hr (Subtype.ext h.symm)) hb,
      mul_le_of_le_one_left (le_of_lt hb) r.2.2⟩
  have hFκ : ∀ p : unitInterval × unitInterval, p.2 ≠ 0 → stratumCodim G n (F p) = 0 :=
    fun p hp => (congrArg (n - ·) (stratumDim_smul _ _)).trans (hbζ (hba _ hp)).1
  obtain ⟨N, hN⟩ := ht.exists_isSectionAlong hF
  -- off the orbit the section differs from `m` by a constant
  let Y : Set (unitInterval × unitInterval) := {p | p.2 ≠ 0}
  have : PreconnectedSpace Y := by
    have h1 : IsPreconnected {r : unitInterval | r ≠ 0} := by
      convert isPreconnected_Ioi (a := (0 : unitInterval)) using 1
      ext r
      exact unitInterval.pos_iff_ne_zero.symm
    refine isPreconnected_iff_preconnectedSpace.1 ?_
    convert (isPreconnected_univ (α := unitInterval)).prod h1 using 1
    ext p
    simp [Y]
  have h1 : Cech.IsSectionAlong t (F ∘ (Subtype.val : Y → _)) (N ∘ Subtype.val) :=
    hN.comp continuous_subtype_val
  have h2 : Cech.IsSectionAlong t (F ∘ (Subtype.val : Y → _))
      (m ∘ F ∘ (Subtype.val : Y → _)) := fun p _ =>
    (hF.comp continuous_subtype_val).continuousAt.eventually (hm _ (hFκ p.1 p.2))
  -- the value over a point of `{0, 1} × 0`
  have h3 : ∀ s : unitInterval, F (s, 0) = x → ∀ᶠ r in 𝓝[≠] (0 : unitInterval),
      t x (F (s, r)) + N (s, r) = t x x + N (s, 0) := fun s hs => by
    have h4 : Tendsto (fun r : unitInterval => (s, r)) (𝓝[≠] 0) (𝓝 (s, 0)) :=
      ((Continuous.prodMk_right s).tendsto 0).mono_left nhdsWithin_le_nhds
    have h5 := h4.eventually (hN (s, 0) (mem_univ _))
    simpa only [hs] using h5
  have hF0 : ∀ r, F (0, r) = ζ (r * b) := fun r => by simp [F]
  have hF1 : ∀ r, F (1, r) = ζ (-(r * b)) := fun r => by simp [F, hk]
  have h4 := h3 0 (by rw [hF0]; simp [h0])
  have h5 := h3 1 (by rw [hF1]; simp [h0])
  have hne : (𝓝[≠] (0 : unitInterval)).NeBot := inferInstance
  obtain ⟨r, ⟨h6, h7⟩, hr⟩ := ((h4.and h5).and self_mem_nhdsWithin).exists
  have h8 := h1.sub_eq h2 ⟨(0, r), hr⟩ ⟨(1, r), hr⟩
  have h9 := (hbζ (hba r hr)).2
  have h10 : Cech.IsSectionAlong t γ fun s => N (s, 0) := by
    have h11 : (F ∘ fun s => (s, 0)) = γ := funext fun s => by simp [F, hγ, h0]
    rw [← h11]
    exact hN.comp (by fun_prop)
  rw [Cech.monodromy_eq h10]
  intro h11
  refine h9 ?_
  simp only [comp_apply] at h8
  rw [hF0] at h6
  rw [hF1] at h7
  rw [hF0, hF1] at h8
  linear_combination h7 - h6 + h8 + h11

end Loop

/-! ### Two-torsion in the first homology group -/

section Torsion

open CategoryTheory

variable {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [ConnectedSpace G] {M : Type} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]
  [ConnectedSpace (orbitRel.Quotient G M)]

include I

omit [ChartedSpace H G] [LieGroup I ∞ G] [CompactSpace G] [ConnectedSpace G] [T2Space M]
  [SecondCountableTopology M] [ConnectedSpace (orbitRel.Quotient G M)] I in
/-- The map `G/L → M`, `g L ↦ g z`, for `L ⊆ G_z`. -/
def smulPoint {L : Subgroup G} (z : M) (hz : L ≤ stabilizer G z) : C(G ⧸ L, M) :=
  ⟨Quot.lift (· • z) fun a b hab => by
      have h1 := hz (QuotientGroup.leftRel_apply.1 hab)
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at h1
      exact h1.symm,
    continuous_quot_lift _ (by fun_prop : Continuous fun g : G => g • z)⟩

omit [ChartedSpace H G] [LieGroup I ∞ G] [CompactSpace G] [ConnectedSpace G] [T2Space M]
  [SecondCountableTopology M] [ConnectedSpace (orbitRel.Quotient G M)] I in
theorem smulPoint_mem_orbit {L : Subgroup G} {z p : M} (hz : L ≤ stabilizer G z)
    (hp : z ∈ orbit G p) (q : G ⧸ L) : smulPoint z hz q ∈ orbit G p := by
  induction q using QuotientGroup.induction_on with | H g => exact mem_orbit_of_mem_orbit g hp

omit [ChartedSpace H G] [LieGroup I ∞ G] [CompactSpace G] [ConnectedSpace G] [T2Space M]
  [SecondCountableTopology M] [ConnectedSpace (orbitRel.Quotient G M)] I in
/-- **Moving loops between orbits**: along a path `σ` of points fixed by `L`, the image of a loop
of `G/L` in the orbits of the points `σ(r)` does not change its class in `H₁(M; ℤ)`. -/
theorem loopHomology_smulPoint_eq [IsTopologicalGroup G] {L : Subgroup G} (σ : C(unitInterval, M))
    (hσ : ∀ r, L ≤ stabilizer G (σ r)) {z w : M} (hz : σ 0 = z) (hw : σ 1 = w) {q : G ⧸ L}
    (c : Path q q) :
    Cech.loopHomology (c.map (smulPoint z (hz ▸ hσ 0)).continuous) =
      Cech.loopHomology (c.map (smulPoint w (hw ▸ hσ 1)).continuous) := by
  subst hz hw
  have h1 : Continuous fun p : (G ⧸ L) × unitInterval => smulPoint (σ p.2) (hσ p.2) p.1 := by
    refine (QuotientGroup.isOpenQuotientMap_mk.prodMap
      IsOpenQuotientMap.id).isQuotientMap.continuous_iff.2 ?_
    exact continuous_fst.smul (σ.continuous.comp continuous_snd)
  exact Cech.loopHomology_eq_of_freeHomotopy ⟨fun p => smulPoint (σ p.2) (hσ p.2) (c p.1),
    h1.comp ((c.continuous.comp continuous_fst).prodMk continuous_snd)⟩ (fun r => by simp) _ _
      (fun _ => rfl) fun _ => rfl

omit [ChartedSpace H G] [LieGroup I ∞ G] [CompactSpace G] [ConnectedSpace G] [T2Space M]
  [SecondCountableTopology M] [ConnectedSpace (orbitRel.Quotient G M)] I in
/-- A loop in an orbit `P` has the class zero if `H₁(P; ℤ) → H₁(M; ℤ)` is trivial. -/
theorem loopHomology_smulPoint_eq_zero {p : M}
    (hP : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ⟨((↑) : orbit G p → M), continuous_subtype_val⟩) = 0)
    {L : Subgroup G} {z : M} (hz : L ≤ stabilizer G z) (hzp : z ∈ orbit G p) {q : G ⧸ L}
    (c : Path q q) : Cech.loopHomology (c.map (smulPoint z hz).continuous) = 0 := by
  let γ := c.map (f := fun q => (⟨smulPoint z hz q, smulPoint_mem_orbit hz hzp q⟩ : orbit G p))
    ((smulPoint z hz).continuous.subtype_mk _)
  refine (Cech.map_loopHomology ⟨((↑) : orbit G p → M), continuous_subtype_val⟩ γ).symm.trans ?_
  rw [hP]
  rfl

/-- **Principal orbits are connected by points with the same isotropy group**: if `G` is connected
and `G(y)` and `G(p)` are principal, then a path of points with the isotropy group `G_y` joins `y`
to a point of `G(p)`. -/
theorem exists_path_stabilizer_eq_of_isPrincipalOrbit (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) {y p : M} (hy : IsPrincipalOrbit G y)
    (hp : IsPrincipalOrbit G p) : ∃ σ : C(unitInterval, M),
      (∀ r, stabilizer G (σ r) = stabilizer G y) ∧ σ 0 = y ∧ σ 1 ∈ orbit G p := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hM.metrizableSpace hG
  have := hMn.locallyPathConnectedSpace
  have hopen : IsOpen {z : M | stratumCodim G n z = 0} := by
    simpa using isOpen_stratumCodim_le (exists_strataChart I hM hMn) 0
  have hiff := isPrincipalOrbit_iff_stratumCodim_eq_zero I hM hMn
  have hpc : IsPathConnected {z : M | stratumCodim G n z = 0} :=
    hopen.isConnected_iff_isPathConnected.1 ⟨⟨p, (hiff p).1 hp⟩,
      isPreconnected_setOf_stratumCodim_eq_zero I hM hMn fun x =>
        (isPreconnected_range (by fun_prop : Continuous fun g : G => g • x))⟩
  obtain ⟨δ, hδ⟩ := hpc.joinedIn y ((hiff y).1 hy) p ((hiff p).1 hp)
  obtain ⟨σ, hσ, hσG, hσ0⟩ := exists_lift_path_stabilizer_eq hG (c := y)
    ⟨fun s => Quotient.mk (orbitRel G M) (δ s), continuous_quotient_mk'.comp δ.continuous⟩
    (by simp) fun s => ((hiff _).2 (hδ s)).mk_eq hy
  refine ⟨σ, hσG, hσ0, ?_⟩
  have h := hσ 1
  simp only [ContinuousMap.coe_mk, δ.target] at h
  exact Quotient.exact h

/-- **Orbits without first homology** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem IV.8.7 (p. 212), the remark in the statement). Let `G` be connected. If `H₁(Q; ℤ) = 0` for
some orbit `Q`, then the inclusion of every principal orbit `P` in `M` induces the trivial
homomorphism `H₁(P; ℤ) → H₁(M; ℤ)`: up to homotopy it factors through `Q`. -/
theorem singularHomologyMap_orbit_eq_zero (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) {x : M} (hx : Limits.IsZero (Cech.HOneInt (orbit G x)))
    {p : M} (hp : IsPrincipalOrbit G p) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ⟨((↑) : orbit G p → M), continuous_subtype_val⟩) =
        0 := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have : LocallyPathConnectedSpace G := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hG
  have : PathConnectedSpace G := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace (orbit G p) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_range (by fun_prop : Continuous fun g : G => g • p))
  -- a principal orbit in a slice at `x`
  obtain ⟨S, hS, m, ρ, ψ, hρ, hψ⟩ := hM x
  let _ := orthogonalMulAction ρ
  have := compactSpace_stabilizer (G := G) x
  set v₀ := ψ ⟨x, hS.mem⟩
  have hv₀ : ∀ k, orthogonalOp ρ k v₀ = v₀ := mem_orthogonalFixed.1
    ((mem_pointsOfType_iff_mem_orthogonalFixed hS hψ ⟨x, hS.mem⟩).1 rfl)
  obtain ⟨_, ⟨⟨u, rfl⟩, h1⟩, -⟩ := exists_isPrincipalIsotropy_orthogonal ρ
    (isFiniteDimRealLieGroup_stabilizer hG x) hρ
  have hu : IsPrincipalOrbit G (ψ.symm u : M) :=
    (isPrincipalOrbit_coe_symm_iff ρ ψ hG hM hS hρ hψ u).1 ⟨⟨u, rfl⟩, h1⟩
  let ζ : C(unitInterval, M) := ⟨fun r => ψ.symm ((1 - (r : ℝ)) • u + (r : ℝ) • v₀), by fun_prop⟩
  have hζ : ∀ r, stabilizer G (ψ.symm u : M) ≤ stabilizer G (ζ r) := fun r g hg => by
    rw [stabilizer_coe_symm ψ hS hψ u] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    change (k : G) • (ψ.symm _ : M) = ψ.symm _
    rw [← hψ, map_add, map_smul, map_smul, hv₀, show orthogonalOp ρ k u = u from hk]
  obtain ⟨σ, hσ, hσ0, a, ha⟩ := exists_path_stabilizer_eq_of_isPrincipalOrbit I hM hMn hp hu
  have hζ' : ∀ r, stabilizer G p ≤ stabilizer G (a • ζ r) := fun r => by
    rw [← hσ 1, ← ha, stabilizer_smul_eq_stabilizer_map_conj,
      stabilizer_smul_eq_stabilizer_map_conj]
    exact Subgroup.map_mono (hζ r)
  -- the classes of the loops in `G(p)`
  ext c
  obtain ⟨γ, rfl⟩ := Cech.exists_loopHomology_eq (⟨p, mem_orbit_self p⟩ : orbit G p) c
  let e := orbitEquivQuotientStabilizer G p
  have hes : ∀ q, (e.symm q : M) = smulPoint p le_rfl q := fun q => by
    induction q using QuotientGroup.induction_on with | H g => rfl
  have hesc : Continuous e.symm := continuous_induced_rng.2 <| by
    rw [show ((↑) : orbit G p → M) ∘ e.symm = smulPoint p le_rfl from funext hes]
    exact (smulPoint p le_rfl).continuous
  let c := γ.map hesc.homeoOfEquivCompactToT2.symm.continuous
  have h2 : Cech.loopHomology (γ.map continuous_subtype_val) =
      Cech.loopHomology (c.map (smulPoint p le_rfl).continuous) :=
    Cech.loopHomology_eq_of_freeHomotopy ⟨fun q => (γ q.1 : M), by fun_prop⟩ (fun r => by simp) _ _
      (fun _ => rfl) fun s => by
        change smulPoint p le_rfl (e (γ s)) = _
        rw [← hes, e.symm_apply_apply]
        rfl
  refine (Cech.map_loopHomology ⟨((↑) : orbit G p → M), continuous_subtype_val⟩ γ).trans
    (h2.trans ?_)
  rw [loopHomology_smulPoint_eq σ (fun r => (hσ r).ge) hσ0 ha.symm c]
  exact (loopHomology_smulPoint_eq ⟨fun r => a • ζ r, by fun_prop⟩ hζ' (by simp [ζ]) rfl c).trans
    (loopHomology_smulPoint_eq_zero (hx.eq_of_src _ _) _ ⟨a, by simp [ζ, v₀]⟩ c)

/-- **Special exceptional orbits and 2-torsion** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem IV.8.7 (i) (p. 212), for all codimensions of the principal orbits). Let `G` be
connected, and let the inclusion of a principal orbit `P` in `M` induce the trivial homomorphism
`H₁(P; ℤ) → H₁(M; ℤ)`. If `H₁(M; ℤ)` has no 2-torsion, then there are no special exceptional
orbits. -/
theorem not_isSpecialExceptionalOrbit_of_homology (hM : IsLocallySmooth G M) {n : ℕ}
    (hMn : Cech.IsLocallyEuclidean n M) {p : M} (hp : IsPrincipalOrbit G p)
    (hP : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ⟨((↑) : orbit G p → M), continuous_subtype_val⟩) = 0)
    (h2 : ∀ c : Cech.HOneInt M, (2 : ℕ) • c = 0 → c = 0) (x : M) :
    ¬IsSpecialExceptionalOrbit G x := by
  intro hx
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have : LocallyPathConnectedSpace G := locallyPathConnectedSpace_of_isFiniteDimRealLieGroup hG
  have : PathConnectedSpace G := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨t, m, ht, hm, hd⟩ := exists_isTorsorData_dual (exists_strataChart I hM hMn)
  obtain ⟨ζ, k, h0, hk, hζ⟩ := hx.exists_two_sides I hM hMn ht hm hd
  have hkx : k • x = x := by
    have := hk 0
    rwa [neg_zero, h0] at this
  obtain ⟨g⟩ := PathConnectedSpace.joined (1 : G) k
  let γ : Path x x := ⟨⟨fun s => g s • x, g.continuous.smul continuous_const⟩, by simp, by
    simp [hkx]⟩
  refine monodromy_ne_zero_of_two_sides ht hm h0 hk hζ g γ (fun _ => rfl) ?_
  obtain ⟨φ, hφ⟩ := ht.exists_homology_addMonoidHom
  rw [← hφ, h2 (Cech.loopHomology γ) ?_, map_zero]
  -- twice the loop is homotopic to a loop in a principal orbit
  obtain ⟨b, hb⟩ := (hζ.and self_mem_nhdsWithin).exists
  let g' : Path (1 * k) (k * k) := g.map (f := (· * k)) (by fun_prop)
  let G₂ : Path (1 : G) (k * k) := g.trans (g'.cast (one_mul k).symm rfl)
  have hkk : ∀ a, (k * k) • ζ a = ζ a := fun a => by rw [mul_smul, hk, hk, neg_neg]
  rw [two_nsmul, ← Cech.loopHomology_trans]
  let c : Path ((1 : G) : G ⧸ stabilizer G (ζ b)) ((1 : G) : G ⧸ stabilizer G (ζ b)) :=
    (G₂.map continuous_quot_mk).cast rfl (QuotientGroup.eq.2 (by simpa using hkk b))
  rw [Cech.loopHomology_eq_of_freeHomotopy ⟨fun q => G₂ q.1 • ζ (q.2 * b),
    (G₂.continuous.comp continuous_fst).smul (ζ.continuous.comp (by fun_prop))⟩
      (fun r => by simp [hkk]) (γ.trans γ) (c.map (smulPoint (ζ b) le_rfl).continuous)
        (fun s => ?_) fun s => ?_]
  · have hy := (isPrincipalOrbit_iff_stratumCodim_eq_zero I hM hMn _).2 hb.1.1
    obtain ⟨σ, hσ, hσ0, hσ1⟩ := exists_path_stabilizer_eq_of_isPrincipalOrbit I hM hMn hy hp
    exact (loopHomology_smulPoint_eq σ (fun r => (hσ r).ge) hσ0 rfl c).trans
      (loopHomology_smulPoint_eq_zero hP _ hσ1 c)
  · simp only [ContinuousMap.coe_mk, Icc.coe_zero, zero_mul, h0, G₂, Path.trans_apply]
    split_ifs
    · rfl
    · simp [γ, g', mul_smul, hkx]
  · simp only [ContinuousMap.coe_mk, Icc.coe_one, one_mul]
    rfl

end Torsion

end TopComb
