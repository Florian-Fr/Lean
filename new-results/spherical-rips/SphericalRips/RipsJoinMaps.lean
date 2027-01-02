import SphericalRips.RipsJoinRecovery
import SphericalRips.RipsJoinSandwich
import TopComb.Rips.Plateau.JoinToThickening
import TopComb.MetricThickening.Complex

/-!
# The maps between the join and the thickening just above the simplex scale

Let `m ≥ 1`, `S = S^m`, `ζ = ζ_m`, `F = F_m` the space of inscribed regular simplices and
`J = S ∗ F`. For `r > 0` let `X_r = VR^m_<(S; r)` be the strict Vietoris–Rips metric thickening
(`AThick m hr`): the finitely supported laws whose support has diameter less than `r`.

* `Φ : J → X_b` (`phiMap`) is the map of Lim, Mémoli and Wang (`joinLaw`): on `[x, P, t]` it runs
  from the uniform law of `P` to a law `η(x, P)` on the vertices of `P` in the open hemisphere of
  `x`, and from there to `δ_x`; its laws have diameter at most `ζ < b`.
* `Γ : X_b → J` (`gammaMap`) sends `μ` to `radial(mean(μ)/δ, R μ)`, where `R` is the recovery of
  `RipsJoinRecovery`: the direction of the mean with join parameter `min(‖mean‖/δ, 1)` and the
  recovered simplex.

We show `Γ ∘ Φ ≃ id_J` (`gamma_comp_phi_homotopic`) and, in the larger thickening `X_c`,
`i ∘ Φ ∘ Γ ≃ i` for the inclusion `i : X_b → X_c` (`incl_comp_homotopic`). All homotopies are
explicit: straight lines of laws in `X_c` whose supports have diameter less than `c`, and in `J` a
path of simplices `θ((1-u) μ + u·unif P)` followed by a radial straight line.
-/

noncomputable section

open Set Topology Filter Metric Real unitInterval TopComb TopComb.CriticalSphere
open TopComb.AlexandrovSpaces TopComb.Rips.Plateau ContinuousMap TopComb.Discontinuity TopComb.Rips
open scoped RealInnerProductSpace

namespace SphericalRips.JoinPlateau

/-! ### Generalities -/

theorem sphereMean_mix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : I)
    (μ ν : FiniteProbability (AngSphere E)) :
    sphereMean (FiniteProbability.mix s μ ν) =
      (1 - (s : ℝ)) • sphereMean μ + (s : ℝ) • sphereMean ν := by
  refine ext_inner_left ℝ fun v => ?_
  rw [inner_sphereMean, FiniteProbability.linearExt_mix, inner_add_right, inner_smul_right,
    inner_smul_right, inner_sphereMean, inner_sphereMean]

theorem mem_support_mix {X : Type*} {s : I} {μ ν : FiniteProbability X} {x : X}
    (hx : x ∈ (FiniteProbability.mix s μ ν).weights.support) :
    x ∈ μ.weights.support ∨ x ∈ ν.weights.support :=
  FiniteProbability.support_mix_subset s μ ν hx

/-- A homotopy between two maps out of a join, given on representatives. -/
theorem homotopic_of_join {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] (F G : C(QuotientJoin X Y, W)) (H : (X × Y × I) × I → W)
    (hc : Continuous H)
    (hw : ∀ p p' u, QuotientJoin.mk p = QuotientJoin.mk p' → H (p, u) = H (p', u))
    (h0 : ∀ p, H (p, 0) = F (QuotientJoin.mk p)) (h1 : ∀ p, H (p, 1) = G (QuotientJoin.mk p)) :
    F.Homotopic G := by
  let g : QuotientJoin X Y × I → W :=
    fun q => H (Classical.choose (QuotientJoin.exists_mk q.1), q.2)
  have hg : ∀ p u, g (QuotientJoin.mk p, u) = H (p, u) := fun p u =>
    hw _ _ u (Classical.choose_spec (QuotientJoin.exists_mk (QuotientJoin.mk p)))
  have hgc : Continuous g := by
    refine QuotientJoin.continuous_of_continuous_mk_prod ?_
    have : (fun q : (X × Y × I) × I => g (QuotientJoin.mk q.1, q.2)) = H :=
      funext fun q => hg q.1 q.2
    rw [this]; exact hc
  refine ⟨{ toFun := fun q => g (q.2, q.1)
            continuous_toFun := hgc.comp (continuous_snd.prodMk continuous_fst)
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_ }⟩
  · obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
    exact (hg p 0).trans (h0 p)
  · obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
    exact (hg p 1).trans (h1 p)

variable {m : ℕ}

/-- The sphere `S^m`, the unit sphere of `ℝ^{m+1}` with the geodesic metric. -/
abbrev Sph (m : ℕ) := AngSphere (SphereAmbient m)

/-- The strict Vietoris–Rips metric thickening `VR^m_<(S^m; r)`. -/
abbrev AThick (m : ℕ) {r : ℝ} (hr : 0 < r) :=
  ComplexThickening (vietorisRipsLtComplex (Sph m) hr)

theorem mem_vrLt {r : ℝ} {hr : 0 < r} {τ : Finset (Sph m)} :
    τ ∈ vietorisRipsLtComplex (Sph m) hr ↔ τ.Nonempty ∧ ∀ x ∈ τ, ∀ y ∈ τ, dist x y < r :=
  Iff.rfl

/-- The inclusion `VR^m_<(S^m; r) ⊆ VR^m_<(S^m; s)` for `r ≤ s`. -/
def athickIncl {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s) :
    C(AThick m hr, AThick m hs) :=
  ⟨fun μ => ⟨μ.1, mem_vrLt.2 ⟨(mem_vrLt.1 μ.2).1, fun x hx y hy =>
    ((mem_vrLt.1 μ.2).2 x hx y hy).trans_le hrs⟩⟩, continuous_subtype_val.subtype_mk _⟩

@[simp] theorem athickIncl_val {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ s)
    (μ : AThick m hr) : (athickIncl hr hs hrs μ).1 = μ.1 := rfl

/-- Two maps into `VR^m_<(S^m; c)` whose values at each point have supports with union of
diameter less than `c` are homotopic, by straight lines. -/
theorem homotopic_of_dist_lt {Z : Type*} [TopologicalSpace Z] {c : ℝ} {hc : 0 < c}
    (f g : C(Z, AThick m hc))
    (h : ∀ z, ∀ x, (x ∈ (f z).1.weights.support ∨ x ∈ (g z).1.weights.support) →
      ∀ y, (y ∈ (f z).1.weights.support ∨ y ∈ (g z).1.weights.support) → dist x y < c) :
    f.Homotopic g := by
  have hK : ∀ q : I × Z, (FiniteProbability.mix q.1 (f q.2).1 (g q.2).1).weights.support ∈
      vietorisRipsLtComplex (Sph m) hc := fun q =>
    mem_vrLt.2 ⟨FiniteProbability.support_nonempty _, fun x hx y hy =>
      h q.2 x (mem_support_mix hx) y (mem_support_mix hy)⟩
  exact ⟨{ toFun := fun q => ⟨_, hK q⟩
           continuous_toFun := ComplexThickening.continuous_mix_of_continuous continuous_fst
             (f.continuous.comp continuous_snd) (g.continuous.comp continuous_snd) hK
           map_zero_left := fun z => Subtype.ext (FiniteProbability.mix_zero _ _)
           map_one_left := fun z => Subtype.ext (FiniteProbability.mix_one _ _) }⟩

theorem finrank_pos' (m : ℕ) : 0 < Module.finrank ℝ (SphereAmbient m) :=
  finrank_sphereAmbient_pos m

/-- The base direction used at the origin by `radial`. -/
def basePt (m : ℕ) : Sph m := referenceSimplexVertex m 0

theorem pi_div_two_lt_simplexAngle (m : ℕ) : π / 2 < simplexAngle m := by
  rw [simplexAngle, ← arccos_zero]
  exact arccos_lt_arccos (by
    have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [le_div_iff₀ this]; linarith) (div_neg_of_neg_of_pos (by norm_num) (by positivity))
    (by norm_num)

theorem simplexAngle_nonneg (m : ℕ) : 0 ≤ simplexAngle m := arccos_nonneg _

/-- Points with positive inner product are at distance less than `π/2`. -/
theorem dist_lt_of_inner_pos {x y : Sph m}
    (h : 0 < ⟪(x : SphereAmbient m), (y : SphereAmbient m)⟫) :
    dist x y < π / 2 := by
  rw [AngSphere.dist_eq_arccos]
  exact arccos_lt_pi_div_two.2 h

/-- The points of an inscribed regular simplex have distance at most `ζ`. -/
theorem dist_le_of_simplex (P : SimplexSpace m) {x y : Sph m} (hx : x ∈ P.1.1.weights.support)
    (hy : y ∈ P.1.1.weights.support) : dist x y ≤ simplexAngle m :=
  (P.1.2.2 x hx y hy).trans_eq (regularSimplexAngle_eq m)

/-! ### The laws of `Φ` -/

/-- The mean of `η(x, P)` has inner product at least `criticalDiskRadius` with `x`. -/
theorem inner_sphereMean_simplexSide (x : Sph m) (P : SimplexSpace m) :
    criticalDiskRadius (SphereAmbient m) ≤
      ⟪(x : SphereAmbient m), sphereMean (simplexSide (finrank_pos' m) x P)⟫ := by
  have hE := finrank_pos' m
  have hρ := criticalDiskRadius_pos hE
  have h := norm_sq_le_inner_sphereMean_hemisphereReweight
    (diskChart (SphereAmbient m) (sphereToBall x) P).1 (sphereMean_diskChart_sphere_ne_zero hE x P)
  rw [sphereMean_diskChart_sphere hE, norm_smul, Real.norm_of_nonneg hρ.le, AngSphere.coe_norm,
    mul_one, inner_smul_left] at h
  change criticalDiskRadius (SphereAmbient m) ^ 2 ≤ criticalDiskRadius (SphereAmbient m) *
    ⟪(x : SphereAmbient m), sphereMean (simplexSide hE x P)⟫ at h
  nlinarith

theorem criticalDiskRadius_le_one (m : ℕ) : criticalDiskRadius (SphereAmbient m) ≤ 1 := by
  have h := criticalDiskRadius_lt_inradius (finrank_pos' m)
  have h1 : (1 : ℝ) ≤ Module.finrank ℝ (SphereAmbient m) := by
    exact_mod_cast finrank_pos' m
  have : 1 / (Module.finrank ℝ (SphereAmbient m) : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact h1
  linarith

/-- The law of `Φ` at `(x, P, t)`. -/
abbrev jl (p : Sph m × SimplexSpace m × I) : FiniteProbability (Sph m) :=
  joinLaw (finrank_pos' m) p

theorem sphereMean_jl_of_le {p : Sph m × SimplexSpace m × I} (h : (p.2.2 : ℝ) ≤ 1 / 2) :
    sphereMean (jl p) = (projIcc 0 1 zero_le_one (2 * (p.2.2 : ℝ)) : ℝ) •
      sphereMean (simplexSide (finrank_pos' m) p.1 p.2.1) := by
  rw [jl, joinLaw_of_le _ h, sphereMean_mix]
  have h0 : sphereMean p.2.1.1.1 = 0 := p.2.1.2
  rw [h0, smul_zero, zero_add]

theorem sphereMean_jl_of_ge {p : Sph m × SimplexSpace m × I} (h : 1 / 2 ≤ (p.2.2 : ℝ)) :
    sphereMean (jl p) = (1 - (projIcc 0 1 zero_le_one (2 * (p.2.2 : ℝ) - 1) : ℝ)) •
      sphereMean (simplexSide (finrank_pos' m) p.1 p.2.1) +
      (projIcc 0 1 zero_le_one (2 * (p.2.2 : ℝ) - 1) : ℝ) • (p.1 : SphereAmbient m) := by
  rw [jl, joinLaw_of_ge _ h, sphereMean_mix, sphereMean_dirac]

/-- On the second segment the mean has inner product at least `criticalDiskRadius` with `x`. -/
theorem inner_sphereMean_jl_of_ge {p : Sph m × SimplexSpace m × I} (h : 1 / 2 ≤ (p.2.2 : ℝ)) :
    criticalDiskRadius (SphereAmbient m) ≤ ⟪(p.1 : SphereAmbient m), sphereMean (jl p)⟫ := by
  rw [sphereMean_jl_of_ge h, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, AngSphere.coe_norm, one_pow, mul_one]
  have h1 := inner_sphereMean_simplexSide p.1 p.2.1
  have h2 := criticalDiskRadius_le_one m
  set a : ℝ := (projIcc 0 1 zero_le_one (2 * (p.2.2 : ℝ) - 1) : ℝ)
  have ha0 : 0 ≤ a := (projIcc 0 1 zero_le_one _).2.1
  have ha1 : a ≤ 1 := (projIcc 0 1 zero_le_one _).2.2
  nlinarith

theorem support_jl_of_le {p : Sph m × SimplexSpace m × I} (h : (p.2.2 : ℝ) ≤ 1 / 2) :
    ∀ x ∈ (jl p).weights.support, x ∈ p.2.1.1.1.weights.support := by
  intro x hx
  rw [jl, joinLaw_of_le _ h] at hx
  exact (mem_support_mix hx).elim id fun h => support_simplexSide_subset _ _ _ h

theorem support_jl_of_ge {p : Sph m × SimplexSpace m × I} (h : 1 / 2 ≤ (p.2.2 : ℝ)) :
    ∀ x ∈ (jl p).weights.support,
      x ∈ (simplexSide (finrank_pos' m) p.1 p.2.1).weights.support ∨ x = p.1 := by
  intro x hx
  rw [jl, joinLaw_of_ge _ h] at hx
  refine (mem_support_mix hx).imp id fun h => ?_
  rwa [FiniteProbability.support_dirac, Finset.mem_singleton] at h

theorem jl_eq_of_mk_eq {p p' : Sph m × SimplexSpace m × I}
    (h : QuotientJoin.mk p = QuotientJoin.mk p') : jl p = jl p' :=
  congrArg MetricThickening.toFiniteProbability (joinPoint_eq_of_mk_eq p p' h)

/-! ### The map `Φ` -/

/-- **The map `Φ : J → VR^m_<(S^m; b)`** for `b > ζ`, the map of Lim, Mémoli and Wang. -/
def phiMap {b : ℝ} (hb : 0 < b) (hζb : simplexAngle m < b) : C(SimplexJoin m, AThick m hb) :=
  QuotientJoin.lift ⟨fun p => ⟨jl p, mem_vrLt.2 ⟨FiniteProbability.support_nonempty _,
      fun x hx y hy => ((dist_le_of_mem_joinLaw _ p x hx y hy).trans_eq
        (regularSimplexAngle_eq m)).trans_lt hζb⟩⟩,
    (continuous_joinLaw _).subtype_mk _⟩ fun _ _ h => Subtype.ext (jl_eq_of_mk_eq h)

@[simp] theorem phiMap_mk {b : ℝ} (hb : 0 < b) (hζb : simplexAngle m < b)
    (p : Sph m × SimplexSpace m × I) : (phiMap hb hζb (QuotientJoin.mk p)).1 = jl p := rfl

/-! ### The map `Γ` -/

/-- The properties of a recovery map used below (`exists_recovery`). -/
structure GoodRecovery (m : ℕ) (R : FiniteProbability (Sph m) → SimplexSpace m) (ε η : ℝ) :
    Prop where
  fix : ∀ P : SimplexSpace m, R P.1.1 = P
  near : ∀ μ, DiamLE μ (simplexAngle m + ε) → ‖sphereMean μ‖ ≤ ε →
    ∀ a ∈ (R μ).1.1.weights.support, ∃ x ∈ μ.weights.support, dist x a < η
  cont : ∀ μ, DiamLE μ (simplexAngle m + ε) → ‖sphereMean μ‖ ≤ ε → ContinuousAt R μ

/-- `Γ` on laws. -/
def gammaFun (R : FiniteProbability (Sph m) → SimplexSpace m) (δ : ℝ)
    (μ : FiniteProbability (Sph m)) : SimplexJoin m :=
  QuotientJoin.radial (basePt m) (δ⁻¹ • sphereMean μ, R μ)

theorem gammaFun_eq_of_lt {R : FiniteProbability (Sph m) → SimplexSpace m} {δ : ℝ} (hδ : 0 < δ)
    {μ : FiniteProbability (Sph m)} (hμ : δ < ‖sphereMean μ‖) (P : SimplexSpace m) :
    gammaFun R δ μ = QuotientJoin.radial (basePt m) (δ⁻¹ • sphereMean μ, P) := by
  have hv : δ⁻¹ • sphereMean μ ≠ 0 := by
    refine smul_ne_zero (inv_ne_zero hδ.ne') fun h => ?_
    rw [h, norm_zero] at hμ; linarith
  have h1 : 1 ≤ ‖δ⁻¹ • sphereMean μ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le), ← div_eq_inv_mul,
      le_div_iff₀ hδ, one_mul]
    exact hμ.le
  rw [gammaFun, QuotientJoin.radial_of_one_le _ hv h1 _ P,
    QuotientJoin.radial_of_one_le _ hv h1 _ P]

/-- **The map `Γ : VR^m_<(S^m; b) → J`** for `b ≤ ζ + ε` and `2δ ≤ ε`. -/
def gammaMap {R : FiniteProbability (Sph m) → SimplexSpace m} {ε η δ b : ℝ}
    (hR : GoodRecovery m R ε η) (hδ : 0 < δ) (hδε : 2 * δ ≤ ε) (hb : 0 < b)
    (hbε : b ≤ simplexAngle m + ε) : C(AThick m hb, SimplexJoin m) where
  toFun μ := gammaFun R δ μ.1
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun μ => ?_
    have hval : Continuous fun μ : AThick m hb => μ.1 := continuous_subtype_val
    have hmean : Continuous fun μ : AThick m hb => sphereMean μ.1 :=
      continuous_sphereMean.comp hval
    rcases le_or_gt ‖sphereMean μ.1‖ ε with h | h
    · have hd : DiamLE μ.1 (simplexAngle m + ε) := fun x hx y hy =>
        ((mem_vrLt.1 μ.2).2 x hx y hy).le.trans hbε
      have hRc : ContinuousAt (fun ν : AThick m hb => R ν.1) μ :=
        (hR.cont _ hd h).comp hval.continuousAt
      exact (QuotientJoin.continuous_radial (basePt m)).continuousAt.comp
        (((hmean.const_smul δ⁻¹).continuousAt).prodMk hRc)
    · have hev : ∀ᶠ ν in 𝓝 μ, δ < ‖sphereMean ν.1‖ :=
        (hmean.norm.continuousAt).eventually (lt_mem_nhds (by linarith))
      have hc : Continuous fun ν : AThick m hb =>
          QuotientJoin.radial (basePt m) (δ⁻¹ • sphereMean ν.1, R μ.1) :=
        (QuotientJoin.continuous_radial (basePt m)).comp
          ((hmean.const_smul δ⁻¹).prodMk continuous_const)
      refine hc.continuousAt.congr ?_
      filter_upwards [hev] with ν hν
      exact (gammaFun_eq_of_lt hδ hν _).symm

@[simp] theorem gammaMap_apply {R : FiniteProbability (Sph m) → SimplexSpace m} {ε η δ b : ℝ}
    (hR : GoodRecovery m R ε η) (hδ : 0 < δ) (hδε : 2 * δ ≤ ε) (hb : 0 < b)
    (hbε : b ≤ simplexAngle m + ε) (μ : AThick m hb) :
    gammaMap hR hδ hδε hb hbε μ = gammaFun R δ μ.1 := rfl

end SphericalRips.JoinPlateau
