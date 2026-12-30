module

public import TopComb.Rips.Plateau.Basic

/-!
# The odd map from the join to the thickening at the critical scale

Lemma 2.2 of arXiv:2612.10355 (S. Lim, F. Mémoli, Q. Wang): for `m ≥ 0` there is an odd map
`Φ_m : S^m ∗ F_m → VR^m(S^m; ζ_m)` which sends the point `x` of the sphere to the point mass `δ_x`
and a regular simplex `P` to the uniform measure on its vertices
(`joinToThickening`, `joinToThickening_smul`, `joinToThickening_sphere`,
`joinToThickening_simplex`).

As in the source, `Φ_m` runs along two segments, from `δ_x` to a measure `η(x, P)` supported on
vertices of `P` in distance at most `ζ_m` from `x`, and from there to the uniform measure on `P`.
Here `η(x, P)` (`simplexSide`) is obtained from the measure `diskChart x P` on the vertices of `P`,
whose barycenter is a positive multiple of `x`, by the reweighting `hemisphereReweight`; so its
support consists of the vertices `v` with `⟨x, v⟩ > 0`.
-/

@[expose] public section

noncomputable section

open TopComb.Discontinuity TopComb.AlexandrovSpaces TopComb.CriticalSphere Real Set
open unitInterval
open scoped RealInnerProductSpace

namespace TopComb.FiniteProbability

variable {G X : Type*} [Group G] [MulAction G X]

omit [Group G] [MulAction G X] in
/-- Convex combinations of continuous families of laws are continuous. -/
theorem continuous_mix_of_continuous {Z : Type*} [TopologicalSpace Z] [MetricSpace X] {t : Z → I}
    {f g : Z → FiniteProbability X} (ht : Continuous t) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => mix (t z) (f z) (g z) := by
  have h : Continuous fun z => (t z, f z, g z) := ht.prodMk (hf.prodMk hg)
  have h' := (continuous_mix (X := X)).comp h
  simpa only [Function.comp_def] using h'

/-- Convex combinations commute with the push-forward action. -/
theorem smul_mix (g : G) (s : I) (μ ν : FiniteProbability X) :
    g • mix s μ ν = mix s (g • μ) (g • ν) := by
  apply ext
  rw [weights_smul, weights_mix, weights_mix, weights_smul, weights_smul, Finsupp.mapDomain_add,
    Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]

/-- Reweighting commutes with the push-forward action. -/
theorem smul_reweight (g : G) (μ : FiniteProbability X) {w w' : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x, 0 ≤ w' x) (hZ : 0 < μ.linearExt w) (hZ' : 0 < (g • μ).linearExt w')
    (h : ∀ x, w' (g • x) = w x) : g • μ.reweight w hw hZ = (g • μ).reweight w' hw' hZ' := by
  apply ext
  ext y
  obtain ⟨x, rfl⟩ := MulAction.surjective g y
  rw [weights_smul_apply, weights_reweight, weights_reweight, weights_smul_apply, h,
    linearExt_smul]
  simp only [h]

end TopComb.FiniteProbability

namespace TopComb.CriticalSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_units_smul (g : ℤˣ) (v w : E) : ⟪g • v, g • w⟫ = ⟪v, w⟫ := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp

/-- Reweighting on the hemisphere of the barycenter commutes with the antipodal action. -/
theorem smul_hemisphereReweight (g : ℤˣ) (μ : FiniteProbability (AngSphere E))
    (hm : sphereMean μ ≠ 0) (hm' : sphereMean (g • μ) ≠ 0) :
    g • hemisphereReweight μ hm = hemisphereReweight (g • μ) hm' :=
  FiniteProbability.smul_reweight g μ _ _ _ _ fun x => by
    rw [hemisphereWeight, hemisphereWeight, sphereMean_smul, coe_units_smul, inner_units_smul]

/-- The disk chart at the boundary point `x` of the ball is odd. -/
theorem smul_diskChart_sphere (g : ℤˣ) (x : AngSphere E) (P : zeroMeanLaws E) :
    g • (diskChart E (sphereToBall x) P).1 = (diskChart E (sphereToBall (g • x)) (g • P)).1 := by
  apply FiniteProbability.ext
  ext y
  obtain ⟨y, rfl⟩ := MulAction.surjective g y
  rw [FiniteProbability.weights_smul_apply, diskChart_weights, diskChart_weights,
    coe_smul_zeroMeanLaws, ComplexThickening.coe_smul, FiniteProbability.weights_smul_apply]
  congr 1
  change 1 + ⟪(x : E), (y : E)⟫ / 2 =
    1 + ⟪((g • x : AngSphere E) : E), ((g • y : AngSphere E) : E)⟫ / 2
  rw [coe_units_smul, coe_units_smul, inner_units_smul]

variable [FiniteDimensional ℝ E]

theorem sphereMean_diskChart_sphere (hE : 0 < Module.finrank ℝ E) (x : AngSphere E)
    (P : zeroMeanLaws E) :
    sphereMean (diskChart E (sphereToBall x) P).1 = criticalDiskRadius E • (x : E) :=
  sphereMean_diskChart hE _ P

theorem sphereMean_diskChart_sphere_ne_zero (hE : 0 < Module.finrank ℝ E) (x : AngSphere E)
    (P : zeroMeanLaws E) : sphereMean (diskChart E (sphereToBall x) P).1 ≠ 0 := by
  rw [sphereMean_diskChart_sphere hE]
  exact smul_ne_zero (criticalDiskRadius_pos hE).ne' x.coe_ne_zero

/-- The measure `η(x, P)` on the vertices `v` of the simplex `P` with `⟨x, v⟩ > 0`. -/
def simplexSide (hE : 0 < Module.finrank ℝ E) (x : AngSphere E) (P : zeroMeanLaws E) :
    FiniteProbability (AngSphere E) :=
  hemisphereReweight _ (sphereMean_diskChart_sphere_ne_zero hE x P)

theorem smul_simplexSide (hE : 0 < Module.finrank ℝ E) (g : ℤˣ) (x : AngSphere E)
    (P : zeroMeanLaws E) : g • simplexSide hE x P = simplexSide hE (g • x) (g • P) := by
  have h := smul_diskChart_sphere g x P
  rw [simplexSide, smul_hemisphereReweight g _ _
    (by rw [h]; exact sphereMean_diskChart_sphere_ne_zero hE _ _), simplexSide]
  congr 1

theorem continuous_simplexSide (hE : 0 < Module.finrank ℝ E) :
    Continuous fun p : AngSphere E × zeroMeanLaws E => simplexSide hE p.1 p.2 := by
  have h : Continuous fun p : AngSphere E × zeroMeanLaws E =>
      (diskChart E (sphereToBall p.1) p.2).1 :=
    continuous_subtype_val.comp (continuous_diskChart.comp
      ((continuous_sphereToBall.comp continuous_fst).prodMk continuous_snd))
  exact continuous_hemisphereReweight.comp
    (h.subtype_mk fun p => sphereMean_diskChart_sphere_ne_zero hE p.1 p.2)

theorem support_simplexSide_subset (hE : 0 < Module.finrank ℝ E) (x : AngSphere E)
    (P : zeroMeanLaws E) :
    (simplexSide hE x P).weights.support ⊆ P.1.1.weights.support :=
  (hemisphereReweight_support_subset _ _).trans (diskChart_support _ P).subset

/-- The point `x` and the vertices in the support of `η(x, P)` have distance at most `ζ`. -/
theorem dist_le_of_mem_simplexSide (hE : 0 < Module.finrank ℝ E) (x : AngSphere E)
    (P : zeroMeanLaws E) {y : AngSphere E} (hy : y ∈ (simplexSide hE x P).weights.support) :
    dist y x ≤ regularSimplexAngle E := by
  have hn : AngSphere.normalize _ (sphereMean_diskChart_sphere_ne_zero hE x P) = x := by
    apply AngSphere.ext
    rw [AngSphere.coe_normalize, sphereMean_diskChart_sphere hE, norm_smul, x.coe_norm, mul_one,
      Real.norm_of_nonneg (criticalDiskRadius_pos hE).le, smul_smul,
      inv_mul_cancel₀ (criticalDiskRadius_pos hE).ne', one_smul]
  have h := dist_normalize_le_of_mem_hemisphereReweight (arccos_nonneg _) (arccos_le_pi _)
    (diskChart E (sphereToBall x) P).2.2 hy
  rwa [hn] at h

/-! ### The two segments -/

/-- The measure `(1 - b) ((1 - a) P + a η(x, P)) + b δ_x` with `a = min (2t) 1` and
`b = max (2t - 1) 0`: at most one of the two segments is active. -/
def joinLaw (hE : 0 < Module.finrank ℝ E) (p : AngSphere E × zeroMeanLaws E × I) :
    FiniteProbability (AngSphere E) :=
  .mix (projIcc 0 1 zero_le_one (2 * (p.2.2 : ℝ) - 1))
    (.mix (projIcc 0 1 zero_le_one (2 * (p.2.2 : ℝ))) p.2.1.1.1 (simplexSide hE p.1 p.2.1))
    (.dirac p.1)

theorem joinLaw_of_le (hE : 0 < Module.finrank ℝ E) {p : AngSphere E × zeroMeanLaws E × I}
    (h : (p.2.2 : ℝ) ≤ 1 / 2) : joinLaw hE p =
      .mix (projIcc 0 1 zero_le_one (2 * (p.2.2 : ℝ))) p.2.1.1.1 (simplexSide hE p.1 p.2.1) := by
  rw [joinLaw, projIcc_of_le_left _ (by linarith)]
  exact FiniteProbability.mix_zero _ _

theorem joinLaw_of_ge (hE : 0 < Module.finrank ℝ E) {p : AngSphere E × zeroMeanLaws E × I}
    (h : 1 / 2 ≤ (p.2.2 : ℝ)) : joinLaw hE p =
      .mix (projIcc 0 1 zero_le_one (2 * (p.2.2 : ℝ) - 1)) (simplexSide hE p.1 p.2.1)
        (.dirac p.1) := by
  rw [joinLaw, projIcc_of_right_le (h := zero_le_one) (x := 2 * (p.2.2 : ℝ)) (by linarith)]
  congr 1
  exact FiniteProbability.mix_one _ _

theorem joinLaw_zero (hE : 0 < Module.finrank ℝ E) (x : AngSphere E) (P : zeroMeanLaws E) :
    joinLaw hE (x, P, 0) = P.1.1 := by
  rw [joinLaw_of_le hE (by simp), projIcc_of_le_left _ (by simp)]
  exact FiniteProbability.mix_zero _ _

theorem joinLaw_one (hE : 0 < Module.finrank ℝ E) (x : AngSphere E) (P : zeroMeanLaws E) :
    joinLaw hE (x, P, 1) = .dirac x := by
  rw [joinLaw_of_ge hE (by norm_num), projIcc_of_right_le _ (by norm_num)]
  exact FiniteProbability.mix_one _ _

theorem continuous_joinLaw (hE : 0 < Module.finrank ℝ E) : Continuous (joinLaw (E := E) hE) := by
  have hs : Continuous fun p : AngSphere E × zeroMeanLaws E × I => simplexSide hE p.1 p.2.1 :=
    (continuous_simplexSide hE).comp (continuous_fst.prodMk continuous_snd.fst)
  have hd : Continuous fun p : AngSphere E × zeroMeanLaws E × I =>
      FiniteProbability.dirac p.1 :=
    (Isometry.of_dist_eq FiniteProbability.dist_dirac).continuous.comp continuous_fst
  have hP : Continuous fun p : AngSphere E × zeroMeanLaws E × I => p.2.1.1.1 := by fun_prop
  have ha : Continuous fun p : AngSphere E × zeroMeanLaws E × I =>
      projIcc (0 : ℝ) 1 zero_le_one (2 * (p.2.2 : ℝ)) := continuous_projIcc.comp (by fun_prop)
  have hb : Continuous fun p : AngSphere E × zeroMeanLaws E × I =>
      projIcc (0 : ℝ) 1 zero_le_one (2 * (p.2.2 : ℝ) - 1) := continuous_projIcc.comp (by fun_prop)
  unfold joinLaw
  exact FiniteProbability.continuous_mix_of_continuous hb
    (FiniteProbability.continuous_mix_of_continuous ha hP hs) hd

theorem smul_joinLaw (hE : 0 < Module.finrank ℝ E) (g : ℤˣ) (p : AngSphere E × zeroMeanLaws E × I) :
    g • joinLaw hE p = joinLaw hE (g • p.1, g • p.2.1, p.2.2) := by
  rw [joinLaw, FiniteProbability.smul_mix, FiniteProbability.smul_mix, smul_simplexSide,
    FiniteProbability.smul_dirac]
  rfl

theorem dist_le_of_mem_joinLaw (hE : 0 < Module.finrank ℝ E)
    (p : AngSphere E × zeroMeanLaws E × I) :
    ∀ x ∈ (joinLaw hE p).weights.support, ∀ y ∈ (joinLaw hE p).weights.support,
      dist x y ≤ regularSimplexAngle E := by
  classical
  have hP := p.2.1.1.2.2
  have hsub := support_simplexSide_subset hE p.1 p.2.1
  rcases le_total (p.2.2 : ℝ) (1 / 2) with h | h
  · rw [joinLaw_of_le hE h]
    have hs : ∀ x ∈ (FiniteProbability.mix (projIcc 0 1 zero_le_one (2 * (p.2.2 : ℝ)))
        p.2.1.1.1 (simplexSide hE p.1 p.2.1)).weights.support, x ∈ p.2.1.1.1.weights.support := by
      intro x hx
      exact (FiniteProbability.support_mix_subset _ _ _ hx).elim id fun h => hsub h
    exact fun x hx y hy => hP x (hs x hx) y (hs y hy)
  · rw [joinLaw_of_ge hE h]
    have hs : ∀ x ∈ (FiniteProbability.mix (projIcc 0 1 zero_le_one (2 * (p.2.2 : ℝ) - 1))
        (simplexSide hE p.1 p.2.1) (.dirac p.1)).weights.support,
        x ∈ (simplexSide hE p.1 p.2.1).weights.support ∪ {p.1} := by
      intro x hx
      refine Finset.mem_union.mpr
        ((FiniteProbability.support_mix_subset _ _ _ hx).imp id fun h => ?_)
      rwa [FiniteProbability.support_dirac] at h
    exact fun x hx y hy => dist_le_of_mem_union_singleton (arccos_nonneg _)
      (fun x hx y hy => hP x (hsub hx) y (hsub hy))
      (fun x hx => dist_le_of_mem_simplexSide hE _ _ hx) x (hs x hx) y (hs y hy)

end TopComb.CriticalSphere

namespace TopComb.Rips.Plateau

theorem finrank_sphereAmbient_pos (m : ℕ) : 0 < Module.finrank ℝ (SphereAmbient m) := by simp

/-- The measure `joinLaw` as a point of the thickening. -/
def joinPoint (m : ℕ) : C(AngSphere (SphereAmbient m) × SimplexSpace m × I,
    SphereThickening m (simplexAngle m)) where
  toFun p := ⟨joinLaw (finrank_sphereAmbient_pos m) p, fun x hx y hy =>
    (dist_le_of_mem_joinLaw (finrank_sphereAmbient_pos m) p x hx y hy).trans_eq
      (regularSimplexAngle_eq m)⟩
  continuous_toFun := MetricThickening.isometry_toFiniteProbability.isEmbedding.continuous_iff.mpr
    (continuous_joinLaw _)

theorem joinPoint_eq_of_mk_eq {m : ℕ} (p p' : AngSphere (SphereAmbient m) × SimplexSpace m × I)
    (h : QuotientJoin.mk p = QuotientJoin.mk p') : joinPoint m p = joinPoint m p' := by
  obtain ⟨x, P, t⟩ := p
  obtain ⟨x', P', t'⟩ := p'
  apply MetricThickening.toFiniteProbability_injective
  change joinLaw (finrank_sphereAmbient_pos m) (x, P, t) =
    joinLaw (finrank_sphereAmbient_pos m) (x', P', t')
  rcases QuotientJoin.mk_eq_mk_iff.mp h with h | ⟨h, h', hP⟩ | ⟨h, h', hx⟩
  · rw [h]
  · obtain rfl : t = 0 := h
    obtain rfl : t' = 0 := h'
    obtain rfl : P = P' := hP
    rw [joinLaw_zero, joinLaw_zero]
  · obtain rfl : t = 1 := h
    obtain rfl : t' = 1 := h'
    obtain rfl : x = x' := hx
    rw [joinLaw_one, joinLaw_one]

/-- **The odd map `Φ_m : J_m → VR^m(S^m; ζ_m)`** (Lemma 2.2 of arXiv:2612.10355). -/
def joinToThickening (m : ℕ) : C(SimplexJoin m, SphereThickening m (simplexAngle m)) :=
  QuotientJoin.lift (joinPoint m) joinPoint_eq_of_mk_eq

theorem toFiniteProbability_joinToThickening_mk {m : ℕ}
    (p : AngSphere (SphereAmbient m) × SimplexSpace m × I) :
    (joinToThickening m (QuotientJoin.mk p)).toFiniteProbability =
      joinLaw (finrank_sphereAmbient_pos m) p := rfl

/-- The map `Φ_m` is odd. -/
theorem joinToThickening_smul {m : ℕ} (g : ℤˣ) (z : SimplexJoin m) :
    joinToThickening m (g • z) = g • joinToThickening m z := by
  obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
  exact MetricThickening.toFiniteProbability_injective (smul_joinLaw _ g p).symm

/-- On the sphere, `Φ_m(x) = δ_x`. -/
theorem joinToThickening_sphere {m : ℕ} (x : AngSphere (SphereAmbient m)) (P : SimplexSpace m) :
    joinToThickening m (QuotientJoin.mk (x, P, 1)) = .dirac (arccos_nonneg _) x :=
  MetricThickening.toFiniteProbability_injective (joinLaw_one _ x P)

/-- On the space of simplices, `Φ_m(P)` is the uniform measure on the vertices of `P`. -/
theorem joinToThickening_simplex {m : ℕ} (x : AngSphere (SphereAmbient m)) (P : SimplexSpace m) :
    joinToThickening m (QuotientJoin.mk (x, P, 0)) = criticalThickeningIsometry m P.1 :=
  MetricThickening.toFiniteProbability_injective (joinLaw_zero _ x P)

end TopComb.Rips.Plateau
