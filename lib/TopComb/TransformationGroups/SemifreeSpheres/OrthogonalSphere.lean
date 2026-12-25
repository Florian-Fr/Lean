module

public import TopComb.TransformationGroups.SemifreeSpheres.PunctureExpansion
public import TopComb.TransformationGroups.SemifreeSpheres.TwoDisks
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Semifree circle actions on spheres are topologically orthogonal

The stereographic projection identifies the unit sphere of `ℂʳ × ℝᵏ⁺¹`, without the pole on the last
axis, with `ℂʳ × ℝᵏ`, compatibly with the circle actions (`StandardRep.stereoInv`,
`StandardRep.stereo`). For a smooth semifree circle action on a sphere with a twisted `k`-sphere as
fixed point set, the complement of a fixed point is equivariantly diffeomorphic to `ℂʳ × ℝᵏ`
(`ComplementaryCharts.exists_puncture_diffeomorph`). Hence the action is topologically equivalent to
an orthogonal action, by a homeomorphism that is a diffeomorphism outside a point
(`IsTwistedSphere.exists_homeomorph_sphere`). This is Bredon, *Introduction to Compact
Transformation Groups*, Corollary VI.9.3 (p. 350).
-/

@[expose] public section

noncomputable section

open Set Filter Function Manifold Topology Module Metric OpenPartialHomeomorph
open scoped ContDiff Manifold

namespace TopComb.SemifreeSpheres

open SemifreeDisks

/-! ### The stereographic projection -/

namespace StandardRep

variable {r k : ℕ}

/-- The last coordinate of the trivial summand split off. -/
def split : StandardRep r (k + 1) ≃ₗ[ℝ] StandardRep r k × ℝ where
  toFun w := (coords.symm ((coords w).1, WithLp.toLp 2 fun i ↦ (coords w).2 i.castSucc),
    (coords w).2 (Fin.last k))
  invFun p := coords.symm ((coords p.1).1, WithLp.toLp 2 (Fin.snoc (coords p.1).2 p.2))
  map_add' v w := Prod.ext (coords.injective (by simp; rfl)) (by simp)
  map_smul' c w := Prod.ext (coords.injective (by simp; rfl)) (by simp)
  left_inv w := coords.injective (Prod.ext (by simp) (by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp))
  right_inv p := Prod.ext (coords.injective (Prod.ext (by simp) (by ext i; simp))) (by simp)

theorem norm_sq_split (w : StandardRep r (k + 1)) :
    ‖w‖ ^ 2 = ‖(split w).1‖ ^ 2 + (split w).2 ^ 2 := by
  rw [norm_sq, norm_sq, EuclideanSpace.real_norm_sq_eq (coords w).2, Fin.sum_univ_castSucc,
    ← add_assoc, EuclideanSpace.real_norm_sq_eq (coords (split w).1).2]
  simp [split]

theorem split_smul (g : Circle) (w : StandardRep r (k + 1)) :
    split (g • w) = (g • (split w).1, (split w).2) :=
  Prod.ext (coords.injective (by simp [split, coords_smul])) (by simp [split, coords_smul])

theorem contDiff_split : ContDiff ℝ ∞ (split (r := r) (k := k)) :=
  split.toLinearMap.toContinuousLinearMap.contDiff

theorem contDiff_split_symm : ContDiff ℝ ∞ (split (r := r) (k := k)).symm :=
  split.symm.toLinearMap.toContinuousLinearMap.contDiff

/-- The vector of the sphere with the stereographic projection `v`. -/
def stereoFun (v : StandardRep r k) : StandardRep r (k + 1) :=
  split.symm ((‖v‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • v, ‖v‖ ^ 2 - 1))

/-- The pole. -/
def pole (r k : ℕ) : sphere (0 : StandardRep r (k + 1)) 1 :=
  ⟨split.symm (0, 1), mem_sphere_zero_iff_norm.2 (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_split]
    simp)⟩

theorem norm_stereoFun (v : StandardRep r k) : ‖stereoFun v‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_split, stereoFun, split.apply_symm_apply]
  have h : ‖v‖ ^ 2 + 1 ≠ 0 := by positivity
  simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    smul_eq_mul]
  field_simp
  ring

/-- **The inverse of the stereographic projection.** -/
def stereoInv (v : StandardRep r k) : sphere (0 : StandardRep r (k + 1)) 1 :=
  ⟨stereoFun v, mem_sphere_zero_iff_norm.2 (norm_stereoFun v)⟩

/-- **The stereographic projection** from the pole. -/
def stereo (w : sphere (0 : StandardRep r (k + 1)) 1) : StandardRep r k :=
  (1 - (split (w : StandardRep r (k + 1))).2)⁻¹ • (split (w : StandardRep r (k + 1))).1

theorem stereo_stereoInv (v : StandardRep r k) : stereo (stereoInv v) = v := by
  have h : ‖v‖ ^ 2 + 1 ≠ 0 := by positivity
  have h1 : (1 - (‖v‖ ^ 2 + 1)⁻¹ * (‖v‖ ^ 2 - 1))⁻¹ * ((‖v‖ ^ 2 + 1)⁻¹ * 2) = 1 := by
    have h2 : 1 - (‖v‖ ^ 2 + 1)⁻¹ * (‖v‖ ^ 2 - 1) = (‖v‖ ^ 2 + 1)⁻¹ * 2 := by field_simp; ring
    rw [h2]
    exact inv_mul_cancel₀ (by positivity)
  simp only [stereo, stereoInv, stereoFun, split.apply_symm_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  rw [smul_smul, smul_smul, mul_assoc] at *
  rw [h1, one_smul]

theorem split_ne_one {w : sphere (0 : StandardRep r (k + 1)) 1} (hw : w ≠ pole r k) :
    (split (w : StandardRep r (k + 1))).2 ≠ 1 := by
  intro h
  have h1 := norm_sq_split (w : StandardRep r (k + 1))
  rw [mem_sphere_zero_iff_norm.1 w.2, h] at h1
  have h2 : (split (w : StandardRep r (k + 1))).1 = 0 := norm_eq_zero.1 (by nlinarith)
  exact hw (Subtype.ext (split.symm_apply_eq.2 (Prod.ext h2 h).symm).symm)

theorem stereoInv_ne (v : StandardRep r k) : stereoInv v ≠ pole r k := by
  intro h
  have h1 : split (stereoFun v) = (0, 1) :=
    (congrArg split (congrArg Subtype.val h)).trans (split.apply_symm_apply _)
  have h2 : (‖v‖ ^ 2 + 1)⁻¹ * (‖v‖ ^ 2 - 1) = 1 := by
    simpa [stereoFun] using congrArg Prod.snd h1
  have h3 : ‖v‖ ^ 2 + 1 ≠ 0 := by positivity
  field_simp at h2
  linarith

theorem stereoInv_stereo {w : sphere (0 : StandardRep r (k + 1)) 1} (hw : w ≠ pole r k) :
    stereoInv (stereo w) = w := by
  have h1 := norm_sq_split (w : StandardRep r (k + 1))
  rw [mem_sphere_zero_iff_norm.1 w.2] at h1
  have h2 : 1 - (split (w : StandardRep r (k + 1))).2 ≠ 0 := sub_ne_zero.2 (split_ne_one hw).symm
  refine Subtype.ext (split.symm_apply_eq.2 ?_)
  unfold stereo
  generalize split (w : StandardRep r (k + 1)) = p at *
  have h3 : ‖(1 - p.2)⁻¹ • p.1‖ ^ 2 = (1 + p.2) / (1 - p.2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    linarith
  rw [h3]
  have h4 : (1 + p.2) / (1 - p.2) + 1 = 2 / (1 - p.2) := by field_simp; ring
  rw [h4]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, smul_smul]
    rw [show (2 / (1 - p.2))⁻¹ * (2 * (1 - p.2)⁻¹) = 1 by field_simp, one_smul]
  · simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
    ring

theorem stereoInv_smul (g : Circle) (v : StandardRep r k) :
    (stereoInv (g • v) : StandardRep r (k + 1)) = g • (stereoInv v : StandardRep r (k + 1)) := by
  refine split.injective ?_
  rw [split_smul]
  simp only [stereoInv, stereoFun, split.apply_symm_apply, norm_smul_eq, Prod.smul_fst,
    Prod.smul_snd, smul_comm g]
  rfl

theorem smul_pole (g : Circle) :
    g • (pole r k : StandardRep r (k + 1)) = pole r k :=
  split.injective (by rw [split_smul]; simp [pole])

variable {m : ℕ} [Fact (finrank ℝ (StandardRep r (k + 1)) = m + 1)]

theorem contMDiff_stereoInv :
    ContMDiff 𝓘(ℝ, StandardRep r k) (𝓡 m) ∞ (stereoInv (r := r) (k := k)) := by
  refine ContMDiff.codRestrict_sphere (contDiff_split_symm.comp ?_).contMDiff _
  have h : ContDiff ℝ ∞ fun v : StandardRep r k ↦ ‖v‖ ^ 2 := contDiff_norm_sq ℝ
  exact ((h.add contDiff_const).inv fun v ↦ by positivity).smul
    ((contDiff_id.const_smul _).prodMk (h.sub contDiff_const))

theorem contMDiffOn_stereo :
    ContMDiffOn (𝓡 m) 𝓘(ℝ, StandardRep r k) ∞ (stereo (r := r) (k := k)) {pole r k}ᶜ := by
  intro w hw
  have h : ContDiffAt ℝ ∞ (fun x : StandardRep r (k + 1) ↦ (1 - (split x).2)⁻¹ • (split x).1) w :=
    ((contDiffAt_const.sub contDiff_split.contDiffAt.snd).inv
      (sub_ne_zero.2 (split_ne_one hw).symm)).smul contDiff_split.contDiffAt.fst
  exact (h.contMDiffAt.comp w (contMDiff_coe_sphere w)).contMDiffWithinAt

end StandardRep

/-! ### One-point compactifications -/

/-- Homeomorphic complements of points in compact Hausdorff spaces give a homeomorphism. -/
theorem exists_homeomorph_of_compl {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] {p : X} {q : Y} {f : X → Y}
    {g : Y → X} (hf : ContinuousOn f {p}ᶜ) (hg : ContinuousOn g {q}ᶜ) (hfm : MapsTo f {p}ᶜ {q}ᶜ)
    (hgm : MapsTo g {q}ᶜ {p}ᶜ) (hgf : ∀ x ≠ p, g (f x) = x) (hfg : ∀ y ≠ q, f (g y) = y) :
    ∃ F : X ≃ₜ Y, F p = q ∧ (∀ x ≠ p, F x = f x) ∧ ∀ y ≠ q, F.symm y = g y := by
  let e : ({p}ᶜ : Set X) ≃ₜ ({q}ᶜ : Set Y) :=
    { toFun := hfm.restrict
      invFun := hgm.restrict
      left_inv := fun x ↦ Subtype.ext (hgf x x.2)
      right_inv := fun y ↦ Subtype.ext (hfg y y.2)
      continuous_toFun := hf.mapsToRestrict hfm
      continuous_invFun := hg.mapsToRestrict hgm }
  let a := OnePoint.equivOfIsEmbeddingOfRangeEq p _
    (IsEmbedding.subtypeVal (p := (· ∈ ({p}ᶜ : Set X)))) Subtype.range_coe
  let b := OnePoint.equivOfIsEmbeddingOfRangeEq q _ (IsEmbedding.subtypeVal.comp e.isEmbedding)
    (by rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe])
  have h1 (x : X) (hx : x ≠ p) : a.symm.trans b x = f x := by
    have h2 : a.symm x = ((⟨x, hx⟩ : ({p}ᶜ : Set X)) : OnePoint ({p}ᶜ : Set X)) :=
      a.symm_apply_eq.2 rfl
    exact congrArg b h2
  refine ⟨a.symm.trans b, congrArg b (a.symm_apply_eq.2 rfl : a.symm p = OnePoint.infty), h1,
    fun y hy ↦ (Homeomorph.symm_apply_eq _).2 ?_⟩
  rw [h1 _ (hgm hy), hfg y hy]

/-! ### The complement of a fixed point -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [MulAction Circle N]

section Puncture

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction Circle V] [SMulCommClass Circle ℝ V] {χ₀ χ₁ : OpenPartialHomeomorph N V}
  {p₀ p₁ : N}

/-- **The complement of a fixed point is a representation space.** For complementary orthogonal
charts `χ₀` at `p₀` and `χ₁`, the maps `f` and `g` are equivariant diffeomorphisms, inverse to each
other, between the complement of `p₀` and the representation. -/
theorem ComplementaryCharts.exists_puncture_diffeomorph (h : ComplementaryCharts χ₀ χ₁)
    (h₀ : IsOrthogonalChart J χ₀ p₀) (h₁ : IsOrthogonalChart J χ₁ p₁)
    (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) (ht : ball 0 4 ⊆ χ₀.target) :
    ∃ (f : N → V) (f' : V → N), ContMDiffOn J 𝓘(ℝ, V) ∞ f {p₀}ᶜ ∧ ContMDiff 𝓘(ℝ, V) J ∞ f' ∧
      (∀ v, f' v ≠ p₀) ∧ (∀ x ≠ p₀, f' (f x) = x) ∧ (∀ v, f (f' v) = v) ∧
      ∀ (g : Circle), ∀ x ≠ p₀, f (g • x) = g • f x := by
  obtain ⟨D, D', hD, hD', hDm, hDm', hDD, hDD', hDg⟩ := exists_puncture_expansion h₀ hiso ht
    (O := {x | x ∈ χ₁.source ∧ ‖χ₁ x‖ < 1}) (by
      ext x
      refine (not_iff_not.1 ((h.symm.mem_iff x).symm.trans ?_))
      simp only [mem_ofPred_eq, not_forall, not_lt, exists_prop])
  have hb {x : N} (hx : x ≠ p₀) : χ₁ (D x) ∈ ball (0 : V) 1 := mem_ball_zero_iff.2 (hDm hx).2
  have hu (v : V) : univUnitBall v ∈ ball (0 : V) 1 := univUnitBall.map_source (mem_univ v)
  have hv (v : V) : univUnitBall v ∈ χ₁.target := h.snd_target (ball_subset_closedBall (hu v))
  have hO (v : V) : χ₁.symm (univUnitBall v) ∈ {x | x ∈ χ₁.source ∧ ‖χ₁ x‖ < 1} :=
    ⟨χ₁.map_target (hv v), by rw [χ₁.right_inv (hv v)]; exact mem_ball_zero_iff.1 (hu v)⟩
  refine ⟨fun x ↦ univUnitBall.symm (χ₁ (D x)), fun v ↦ D' (χ₁.symm (univUnitBall v)),
    contDiffOn_univUnitBall_symm.contMDiffOn.comp
      (h₁.smooth.comp hD fun x hx ↦ (hDm hx).1) fun x hx ↦ hb hx,
    hD'.comp_contMDiff (h₁.smooth_symm.comp_contMDiff contDiff_univUnitBall.contMDiff hv) hO,
    fun v ↦ hDm' (hO v), fun x hx ↦ ?_, fun v ↦ ?_, fun g x hx ↦ ?_⟩
  · dsimp only
    rw [univUnitBall.right_inv (hb hx), χ₁.left_inv (hDm hx).1, hDD x hx]
  · dsimp only
    rw [hDD' _ (hO v), χ₁.right_inv (hv v), univUnitBall.left_inv (mem_univ v)]
  · dsimp only
    rw [hDg g x hx, h₁.map_smul g _ (hDm hx).1, univUnitBall_symm_apply, univUnitBall_symm_apply,
      hiso, smul_comm g]

end Puncture

variable [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ N]
  [CompactSpace N] [ContMDiffSMul (𝓡 1) J ∞ Circle N]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {Ω₀ Ω₁ : Set U} {d₀ d₁ : U → N}

/-- **Semifree circle actions on spheres are topologically orthogonal** (Bredon, *Introduction to
Compact Transformation Groups*, Corollary VI.9.3, p. 350). Let the circle act smoothly, semifreely
and not trivially on a manifold `N` that is homeomorphic to `Sⁿ`, `n ≥ 7`, with a twisted sphere of
dimension `k` as fixed point set. An equivariant homeomorphism `F` carries `N` onto the unit sphere
of the orthogonal representation `ℂʳ × ℝᵏ⁺¹`, `n = 2r + k`; it restricts to a diffeomorphism between
the complements of the point `d₀ 0` and of its image. -/
theorem IsTwistedSphere.exists_homeomorph_sphere (h : IsTwistedSphere J Ω₀ Ω₁ d₀ d₁)
    (h7 : 7 ≤ finrank ℝ E)
    (hsemi : ∀ x : N, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    (hne : ∃ (g : Circle) (x : N), g • x ≠ x) {n : ℕ}
    (eS : N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hn : 1 ≤ n) :
    ∃ r, finrank ℝ E = 2 * r + finrank ℝ U ∧
      ∃ F : N ≃ₜ sphere (0 : StandardRep r (finrank ℝ U + 1)) 1,
        (∀ (g : Circle) x, (F (g • x) : StandardRep r (finrank ℝ U + 1)) =
          g • (F x : StandardRep r (finrank ℝ U + 1))) ∧
        ∀ (m : ℕ) [Fact (finrank ℝ (StandardRep r (finrank ℝ U + 1)) = m + 1)],
          ContMDiffOn J (𝓡 m) ∞ F {d₀ 0}ᶜ ∧ ContMDiffOn (𝓡 m) J ∞ F.symm {F (d₀ 0)}ᶜ := by
  obtain ⟨r, hr, χ₀, χ₁, p₁, h₀, h₁, ht, hc⟩ := h.exists_standard_charts h7 hsemi hne eS hn
  obtain ⟨f, f', hf, hf', hfm', hff, hff', hfg⟩ :=
    hc.exists_puncture_diffeomorph h₀ h₁ StandardRep.norm_smul_eq ht
  have : Fact (finrank ℝ (StandardRep r (finrank ℝ U + 1)) = 2 * r + finrank ℝ U + 1) :=
    ⟨StandardRep.finrank_eq⟩
  have h2 {m : ℕ} [Fact (finrank ℝ (StandardRep r (finrank ℝ U + 1)) = m + 1)] :
      ContMDiffOn J (𝓡 m) ∞ (fun x ↦ StandardRep.stereoInv (f x)) {d₀ 0}ᶜ :=
    StandardRep.contMDiff_stereoInv.comp_contMDiffOn hf
  have h3 {m : ℕ} [Fact (finrank ℝ (StandardRep r (finrank ℝ U + 1)) = m + 1)] :
      ContMDiffOn (𝓡 m) J ∞ (fun w ↦ f' (StandardRep.stereo w)) {StandardRep.pole r _}ᶜ :=
    hf'.comp_contMDiffOn StandardRep.contMDiffOn_stereo
  obtain ⟨F, hFp, hF, hF'⟩ := exists_homeomorph_of_compl
    (h2 (m := 2 * r + finrank ℝ U)).continuousOn (h3 (m := 2 * r + finrank ℝ U)).continuousOn
    (fun x _ ↦ StandardRep.stereoInv_ne _) (fun w _ ↦ hfm' _)
    (fun x hx ↦ by rw [StandardRep.stereo_stereoInv, hff x hx])
    (fun w hw ↦ by rw [hff', StandardRep.stereoInv_stereo hw])
  refine ⟨r, hr, F, fun g x ↦ ?_, fun m _ ↦ ⟨h2.congr hF, hFp ▸ h3.congr hF'⟩⟩
  have hp : g • d₀ 0 = d₀ 0 := h.fst.fixed 0 (mem_closedBall_self zero_le_one) g
  by_cases hx : x = d₀ 0
  · rw [hx, hp, hFp, StandardRep.smul_pole]
  · rw [hF x hx, hF _ fun h4 ↦ hx ((MulAction.injective g) (h4.trans hp.symm)), hfg g x hx,
      StandardRep.stereoInv_smul]

end TopComb.SemifreeSpheres
