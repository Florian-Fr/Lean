module

public import TopComb.Index.OrbitDegree.FixedDimension
public import TopComb.Index.OrientationCalculus
public import TopComb.Index.DegreeExcision
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Determinant

/-!
# Changing the degrees of an equivariant map by one orbit

Let a finite group `G` act on a closed manifold `M`, let `ψ` be an equivariant map from `M` to the
unit sphere of an orthogonal representation `V`, and let `a` be a point of `M` with the isotropy
group `K` such that `dim M^K = dim S(V^K) ≥ 1`. The map `ψ` can be changed in a small tube around
the orbit of `a` such that the degrees on all fixed sets `M^H` change by the coefficient of the
orbit of `a`, with either sign.

The homotopy from `ψ` to the changed map has values in `V` and exactly one orbit of zeros. In the
coordinates of the tube it is `v₀ + c(t) + s A B(u, -2)` near this orbit, where `u` is the component
of `t` along the fixed set of `K`, the pair `(A, c)` is a normal model, `v₀ = A B(0, 1)` is the
value of `ψ` at `a`, and `B` is a linear isomorphism. The construction is used for the realization
of degrees in Theorem 5.5(c) of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for
Equivariant Maps*, Lecture Notes in Math. 1632, Springer, 1996, p. 107.

* `TopComb.OrbitDegree.exists_unit_change`: the change near one orbit.
* `TopComb.OrbitDegree.exists_change_type`: the change by a multiple of one orbit type.
* `TopComb.OrbitDegree.exists_change_sum`: the realization of all integral combinations of the
  coefficients of the orbit types outside a closed invariant set.
-/

@[expose] public section

noncomputable section

open Set Topology Module Metric MulAction unitInterval TauCeti TauCeti.HomologicalOrientation

namespace TopComb.OrbitDegree

open EquivHopf

section Linear

/-- A linear automorphism of negative determinant of a space of positive dimension. -/
theorem exists_continuousLinearEquiv_det_neg (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (h : 0 < finrank ℝ E) :
    ∃ L : E ≃L[ℝ] E, LinearMap.det (L.toLinearEquiv : E →ₗ[ℝ] E) < 0 := by
  have : Nontrivial E := finrank_pos_iff.mp h
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  refine ⟨((ℝ ∙ u)ᗮ.reflection).toContinuousLinearEquiv, ?_⟩
  have h₁ := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ u)ᗮ
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hu, pow_one] at h₁
  exact h₁.trans_lt (by norm_num)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p : ℕ} (s : HomologicalOrientation (E × ℝ) (E × ℝ) p) (hp : finrank ℝ (E × ℝ) = p)

/-- For a nonzero vector `w` of `E × ℝ`, `dim E ≥ 1`, there are linear automorphisms with both
orientation behaviours which map `(0, 1)` to `w`. -/
theorem exists_linear_localDegree (h : 0 < finrank ℝ E) {w : E × ℝ} (hw : w ≠ 0) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ B : (E × ℝ) ≃L[ℝ] (E × ℝ), B (0, 1) = w ∧
      s.localDegree s hp (B.toHomeomorph : C(E × ℝ, E × ℝ)) 0 = ε := by
  have key (B : (E × ℝ) ≃L[ℝ] (E × ℝ)) :
      s.localDegree s hp (B.toHomeomorph : C(E × ℝ, E × ℝ)) 0 =
        SignType.sign (B : (E × ℝ) →L[ℝ] (E × ℝ)).det := by
    have h₁ : (B.toHomeomorph : C(E × ℝ, E × ℝ)) ⁻¹' {0} = {0} := by
      ext x
      exact map_eq_zero_iff B B.injective
    rw [s.localDegree_eq_localIndex s hp hp _ h₁]
    exact OrientationCalculus.localIndex_continuousLinearEquiv s hp B 0
  obtain ⟨C, hC⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (x := ((0, 1) : E × ℝ)) (y := w) (by simp) hw
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_det_neg E h
  let L' : (E × ℝ) ≃L[ℝ] (E × ℝ) := L.prodCongr (.refl ℝ ℝ)
  have hL' : (L' : (E × ℝ) →L[ℝ] (E × ℝ)).det < 0 := by
    have h₁ := LinearMap.det_prodMap (L.toLinearEquiv : E →ₗ[ℝ] E) (LinearMap.id (R := ℝ) (M := ℝ))
    rw [LinearMap.det_id, mul_one] at h₁
    exact h₁.trans_lt hL
  let C' : (E × ℝ) ≃L[ℝ] (E × ℝ) := L'.trans C
  have hC' : C' (0, 1) = w := by
    change C (L 0, 1) = w
    rw [map_zero, hC]
  have hdet : (C' : (E × ℝ) →L[ℝ] (E × ℝ)).det =
      (C : (E × ℝ) →L[ℝ] (E × ℝ)).det * (L' : (E × ℝ) →L[ℝ] (E × ℝ)).det :=
    LinearMap.det_comp _ _
  have h0 : (C : (E × ℝ) →L[ℝ] (E × ℝ)).det ≠ 0 := by
    change LinearMap.det (C.toLinearEquiv : (E × ℝ) →ₗ[ℝ] (E × ℝ)) ≠ 0
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have h1 : (s.localDegree s hp (C'.toHomeomorph : C(E × ℝ, E × ℝ)) 0 : ℤ) =
      -s.localDegree s hp (C.toHomeomorph : C(E × ℝ, E × ℝ)) 0 := by
    rw [key, key, hdet, sign_mul, sign_neg hL']
    simp
  have h2 := OrientationCalculus.localDegree_homeomorph_eq_one_or s s hp hp C.toHomeomorph 0
  rw [show C.toHomeomorph 0 = 0 from map_zero C] at h2
  rcases hε with rfl | rfl <;> rcases h2 with h2 | h2
  · exact ⟨C, hC, h2⟩
  · exact ⟨C', hC', by rw [h1, h2]; rfl⟩
  · exact ⟨C', hC', by rw [h1, h2]⟩
  · exact ⟨C, hC, h2⟩

/-- The map `(u, s) ↦ (p(s) u, 1 - 2 p(s))` for the parametrization `p` of the open interval. -/
def crossing (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : C(E × ℝ, E × ℝ) where
  toFun x := ((ioo.param x.2 : ℝ) • x.1, 1 - 2 * (ioo.param x.2 : ℝ))
  continuous_toFun := by fun_prop

omit [FiniteDimensional ℝ E] in
theorem crossing_eq_zero_iff (u : E) (t : ℝ) :
    crossing E (u, t) = 0 ↔ u = 0 ∧ (ioo.param t : ℝ) = 1 / 2 := by
  have h0 : (0 : ℝ) < ioo.param t := (ioo.param t).2.1
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
    change (ioo.param t : ℝ) • u = 0 at h₁
    change 1 - 2 * (ioo.param t : ℝ) = 0 at h₂
    exact ⟨(smul_eq_zero.mp h₁).resolve_left h0.ne', by linarith⟩
  · rintro ⟨rfl, h⟩
    exact Prod.ext (smul_zero _) (by change 1 - 2 * (ioo.param t : ℝ) = 0; linarith)

theorem localDegree_crossing : s.localDegree s hp (crossing E) 0 = 1 ∨
    s.localDegree s hp (crossing E) 0 = -1 := by
  have hinj : Function.Injective (crossing E) := by
    rintro ⟨u, t⟩ ⟨u', t'⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
    change 1 - 2 * (ioo.param t : ℝ) = 1 - 2 * (ioo.param t' : ℝ) at h₂
    change (ioo.param t : ℝ) • u = (ioo.param t' : ℝ) • u' at h₁
    have h₃ : ioo.param t = ioo.param t' := Subtype.ext (by linarith)
    have h₄ := ioo.param.injective h₃
    subst h₄
    rw [smul_right_injective E (ioo.param t).2.1.ne' h₁]
  have hk : IsOpenEmbedding (crossing E) :=
    (crossing E).continuous.isOpenEmbedding_of_injective (E := E × ℝ) (F := E × ℝ) hinj rfl
  let x : E × ℝ := (0, ioo.param.symm ⟨1 / 2, by norm_num, by norm_num⟩)
  have hx : crossing E x = 0 := (crossing_eq_zero_iff _ _).mpr ⟨rfl, by
    rw [Homeomorph.apply_symm_apply]⟩
  have h₁ := SphereDegree.localDegree_openEmbedding hk s hp x
  rw [hx] at h₁
  rcases eq_or_eq_neg hp s (s.comap hk) with h | h
  · rw [h] at h₁
    exact Or.inl h₁
  · rw [h, localDegree_neg_left _ _ hp hp] at h₁
    exact Or.inr (by omega)

/-- For a nonzero vector `w` there is a linear automorphism `B` with `B (0, 1) = w` such that the
map `(u, s) ↦ B (p(s) u, 1 - 2 p(s))` has a given local degree `±1` at the origin. -/
theorem exists_crossing_localDegree (h : 0 < finrank ℝ E) {w : E × ℝ} (hw : w ≠ 0) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) : ∃ B : (E × ℝ) ≃L[ℝ] (E × ℝ), B (0, 1) = w ∧
      s.localDegree s hp ((B.toHomeomorph : C(E × ℝ, E × ℝ)).comp (crossing E)) 0 = ε := by
  have h₁ := localDegree_crossing s hp
  obtain ⟨B, hB, hB'⟩ := exists_linear_localDegree s hp h hw
    (ε := ε * s.localDegree s hp (crossing E) 0) (by
      rcases hε with rfl | rfl <;> rcases h₁ with h₁ | h₁ <;> rw [h₁] <;> norm_num)
  refine ⟨B, hB, ?_⟩
  have h₂ := OrientationCalculus.localDegree_comp_homeomorph s s s hp hp hp (crossing E)
    B.toHomeomorph 0
  rw [show B.toHomeomorph 0 = 0 from map_zero B, hB'] at h₂
  rw [h₂]
  rcases h₁ with h₁ | h₁ <;> rw [h₁] <;> ring

end Linear

section Change

variable {G : Type*} [Group G] [Finite G] {M T V : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Subgroup G} {a : M} {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {τ : LinearTube M T K a}

omit [Finite G] [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] [FiniteDimensional ℝ V] in
/-- The normalization of an equivariant family of nonzero vectors. -/
theorem exists_normalized {Φ : C(M, V)} (hΦ : ∀ (g : G) x, Φ (g • x) = ρ g (Φ x))
    (h0 : ∀ x, Φ x ≠ 0) : ∃ ψ : C(M, sphere (0 : V) 1), IsEquiv ρ ψ ∧
      (∀ x, (ψ x : V) = ‖Φ x‖⁻¹ • Φ x) := by
  refine ⟨⟨fun x => ⟨‖Φ x‖⁻¹ • Φ x, ?_⟩, ?_⟩, fun g x => ?_, fun x => rfl⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h0 x))]
  · exact Continuous.subtype_mk ((Φ.continuous.norm.inv₀ fun x =>
      norm_ne_zero_iff.mpr (h0 x)).smul Φ.continuous) _
  · change ‖Φ (g • x)‖⁻¹ • Φ (g • x) = ρ g (‖Φ x‖⁻¹ • Φ x)
    rw [hΦ, LinearIsometryEquiv.norm_map, map_smul]

/-- **The change of an equivariant map by one orbit.** Let `D` be a normal model for a linear tube
at a point `a` outside the closed invariant set `N`, and let the dimension of the fixed set of the
group `K` of the tube be positive near `a`. For each equivariant map `ψ` from `M` to the unit sphere
of `V` and each sign `ε` there is an equivariant map `ψ'` which agrees with `ψ` on `N` such that,
for all subgroups `H`, the degree of `ψ'` on the `H`-fixed points is that of `ψ` plus `ε` times the
coefficient of the orbit of `a`. -/
theorem exists_unit_change (hτ : τ.IsTube) (D : NormalModel τ ρ) (hdim : 0 < finrank ℝ τ.fix)
    {ψ : C(M, sphere (0 : V) 1)} (hψ : IsEquiv ρ ψ) {N : Set M} (hN : IsClosed N)
    (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N) (ha : a ∉ N) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (ψ' : C(M, sphere (0 : V) 1)) (hψ' : IsEquiv ρ ψ'), EqOn ψ' ψ N ∧
      ∀ (H : Subgroup G) (r : FixedRow ρ M H),
        r.deg ψ' hψ' - r.deg ψ hψ = ε * r.orbitCoeff D := by
  classical
  let W := fixedVec ρ K
  -- the value at the centre
  let v₀ : W := ⟨ψ a, fun k hk => by rw [← hψ, τ.center_mem k hk]⟩
  have hv₀ : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp (ψ a).2
  have hv₀0 : v₀ ≠ 0 := fun h => by rw [h, norm_zero] at hv₀; exact zero_ne_one hv₀
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := τ.fix × ℝ)
    (E := τ.fix × ℝ) (d := finrank ℝ (τ.fix × ℝ)) rfl
  obtain ⟨B, hB, hdeg⟩ := exists_crossing_localDegree o rfl hdim (w := D.A.symm v₀)
    (fun h => hv₀0 ((map_eq_zero_iff _ D.A.symm.injective).mp h)) hε
  let L : (τ.fix × ℝ) →L[ℝ] W := (D.A : (τ.fix × ℝ) →L[ℝ] W).comp (B : _ →L[ℝ] _)
  have hL : L (0, 1) = v₀ := by
    change D.A (B (0, 1)) = v₀
    rw [hB, ContinuousLinearEquiv.apply_symm_apply]
  have hL0 (x) (h : L x = 0) : x = 0 :=
    (map_eq_zero_iff B B.injective).mp ((map_eq_zero_iff D.A D.A.injective).mp h)
  have hLs (u : τ.fix) (c : ℝ) : L (u, c) = L (u, 0) + c • v₀ := by
    rw [← hL, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hLc (u : τ.fix) (c : ℝ) : L (c • u, 1 - 2 * c) = v₀ + c • L (u, -2) := by
    rw [← hL, ← map_smul, ← map_add]
    congr 1
    ext
    · simp
    · simp
      ring
  -- a small ball
  have hψ1 (t : T) : ‖(ψ (τ.e t) : V)‖ = 1 := mem_sphere_zero_iff_norm.mp (ψ _).2
  obtain ⟨R, hR, hRN, hRψ, hRL⟩ : ∃ R : ℝ, 0 < R ∧ (∀ t : T, ‖t‖ ≤ 2 * R → τ.e t ∉ N) ∧
      (∀ t : T, ‖t‖ ≤ 2 * R → 3 / 4 < inner ℝ (ψ (τ.e t) : V) v₀) ∧
      ∀ t : T, ‖t‖ ≤ 2 * R → -(1 / 2) < inner ℝ (L (τ.proj t, 0) : V) v₀ := by
    have h₁ : ∀ᶠ t in 𝓝 (0 : T), τ.e t ∉ N ∧ 3 / 4 < inner ℝ (ψ (τ.e t) : V) v₀ ∧
        -(1 / 2) < inner ℝ (L (τ.proj t, 0) : V) v₀ := by
      refine (τ.e.continuous.continuousAt.eventually_mem (hN.isOpen_compl.mem_nhds ?_)).and
        (((by fun_prop : Continuous fun t : T =>
          inner ℝ (ψ (τ.e t) : V) (v₀ : V)).continuousAt.eventually (lt_mem_nhds ?_)).and
        ((by fun_prop : Continuous fun t : T =>
          inner ℝ (L (τ.proj t, 0) : V) (v₀ : V)).continuousAt.eventually (lt_mem_nhds ?_)))
      · rwa [τ.apply_zero]
      · beta_reduce
        rw [τ.apply_zero, show (ψ a : V) = v₀ from rfl, real_inner_self_eq_norm_sq]
        change _ < ‖v₀‖ ^ 2
        rw [hv₀]
        norm_num
      · beta_reduce
        rw [map_zero, show ((0 : τ.fix), (0 : ℝ)) = 0 from rfl, map_zero, ZeroMemClass.coe_zero,
          inner_zero_left]
        norm_num
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp h₁
    have h₂ (t : T) (ht : ‖t‖ ≤ 2 * (r / 4)) := h (y := t) (by
      rw [dist_zero_right]
      linarith)
    exact ⟨r / 4, by positivity, fun t ht => (h₂ t ht).1, fun t ht => (h₂ t ht).2.1,
      fun t ht => (h₂ t ht).2.2⟩
  -- the cut-off functions
  let l (t : T) : ℝ := max 0 (min 1 (2 - ‖t‖ / R))
  let χ (t : T) : ℝ := max 0 (min 1 (2 - 2 * (‖t‖ / R)))
  let θ (s : I) : ℝ := min 1 (4 * (s : ℝ))
  have hlc : Continuous l := by fun_prop
  have hχc : Continuous χ := by fun_prop
  have hθc : Continuous θ := by fun_prop
  have hl0 (t) : 0 ≤ l t := le_max_left _ _
  have hl1 (t) : l t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hχ0 (t) : 0 ≤ χ t := le_max_left _ _
  have hχ1 (t) : χ t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hθ0 (s : I) : 0 ≤ θ s := le_min zero_le_one (by have := s.2.1; positivity)
  have hθ1 (s : I) : θ s ≤ 1 := min_le_left _ _
  have hl (t) (h : ‖t‖ ≤ R) : l t = 1 := by
    have : ‖t‖ / R ≤ 1 := (div_le_one hR).mpr h
    simp only [l]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hl' (t) (h : 2 * R < ‖t‖) : l t = 0 := by
    have : 2 < ‖t‖ / R := (lt_div_iff₀ hR).mpr h
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hχ (t) (h : ‖t‖ ≤ R / 2) : χ t = 1 := by
    have : ‖t‖ / R ≤ 1 / 2 := (div_le_iff₀ hR).mpr (by linarith)
    simp only [χ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ' (t) (h : R < ‖t‖) : χ t = 0 := by
    have : 1 < ‖t‖ / R := (one_lt_div hR).mpr h
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hlk (k : K) (t) : l (τ.rep k t) = l t := by simp only [l, LinearIsometryEquiv.norm_map]
  have hχk (k : K) (t) : χ (τ.rep k t) = χ t := by simp only [χ, LinearIsometryEquiv.norm_map]
  -- the difference to the constant homotopy
  let δ : C(T × I, V) := ⟨fun x => (l x.1 * θ x.2) • ((v₀ : V) + D.c x.1 - ψ (τ.e x.1)) +
    ((x.2 : ℝ) * χ x.1) • (L (τ.proj x.1, -2) : V), by fun_prop⟩
  have hδ (t : T) (s : I) : δ (t, s) = (l t * θ s) • ((v₀ : V) + D.c t - ψ (τ.e t)) +
    ((s : ℝ) * χ t) • (L (τ.proj t, -2) : V) := rfl
  obtain ⟨Δ, hΔ, hΔe, hΔ0⟩ := hτ.exists_extension (ρ := ρ) δ (fun k t s => by
      rw [hδ, hδ, hlk, hχk, τ.proj_rep, D.c_smul, τ.apply_smul, hψ, map_add, map_smul, map_smul,
        map_sub, map_add, v₀.2 k k.2, (L _).2 k k.2])
    (isCompact_closedBall (0 : T) (2 * R)) fun t ht s => by
      rw [mem_closedBall_zero_iff, not_le] at ht
      rw [hδ, hl' t ht, hχ' t (by linarith), zero_mul, mul_zero, zero_smul, zero_smul, add_zero]
  let Φ : C(M × I, V) := ⟨fun x => (ψ x.1 : V) + Δ x, by fun_prop⟩
  have hΦ (g : G) (x) (s) : Φ (g • x, s) = ρ g (Φ (x, s)) := by
    change (ψ (g • x) : V) + Δ (g • x, s) = ρ g ((ψ x : V) + Δ (x, s))
    rw [hψ, hΔ, map_add]
  have hΦe (t : T) (s : I) : Φ (τ.e t, s) = (1 - l t * θ s) • (ψ (τ.e t) : V) +
      (l t * θ s) • ((v₀ : V) + D.c t) + ((s : ℝ) * χ t) • (L (τ.proj t, -2) : V) := by
    change (ψ (τ.e t) : V) + Δ (τ.e t, s) = _
    rw [hΔe, hδ, smul_sub, sub_smul, one_smul]
    abel
  have hΦo (x : M) (s : I) (h : ∀ g : G, ∀ t ∈ closedBall (0 : T) (2 * R), x ≠ g • τ.e t) :
      Φ (x, s) = ψ x := by
    change (ψ x : V) + Δ (x, s) = _
    rw [hΔ0 x s h, add_zero]
  have hΦN (x : M) (hx : x ∈ N) (s : I) : Φ (x, s) = ψ x := by
    refine hΦo x s fun g t ht h => hRN t (mem_closedBall_zero_iff.mp ht) ?_
    rw [show τ.e t = g⁻¹ • x by rw [h, inv_smul_smul]]
    exact hNi _ _ hx
  have hΦ0 (x : M) : Φ (x, 0) = ψ x := by
    by_cases h : ∃ g : G, ∃ t ∈ closedBall (0 : T) (2 * R), x = g • τ.e t
    · obtain ⟨g, t, -, rfl⟩ := h
      have hθ : θ 0 = 0 := by simp [θ]
      rw [hΦ, hΦe, hθ, hψ]
      simp
    · push Not at h
      exact hΦo x 0 h
  -- the zeros in the ball
  have hcv (t : T) : inner ℝ (D.c t) (v₀ : V) = 0 :=
    (Submodule.mem_orthogonal' _ _).mp (D.c_mem t) v₀ v₀.2
  have hvv : inner ℝ (v₀ : V) (v₀ : V) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖v₀‖ ^ 2 = 1
    rw [hv₀, one_pow]
  have hz₁ (t : T) (s : I) (h : ‖t‖ ≤ 2 * R) (hz : Φ (τ.e t, s) = 0) :
      t = 0 ∧ (s : ℝ) = 1 / 2 := by
    have h₁ : (1 - l t * θ s) * inner ℝ (ψ (τ.e t) : V) (v₀ : V) + l t * θ s +
        s * χ t * (inner ℝ (L (τ.proj t, 0) : V) v₀ - 2) = 0 := by
      have h₂ := congrArg (fun v => inner ℝ v (v₀ : V)) hz
      simp only [hΦe, hLs _ (-2)] at h₂
      rw [Submodule.coe_add, Submodule.coe_smul] at h₂
      simp only [inner_add_left, inner_smul_left, hcv, hvv, inner_zero_left, RCLike.conj_to_real]
        at h₂
      linarith
    have hq0 : 0 ≤ l t * θ s := mul_nonneg (hl0 t) (hθ0 s)
    have hq1 : l t * θ s ≤ 1 := (mul_le_of_le_one_right (hl0 t) (hθ1 s)).trans (hl1 t)
    have h₂ : 3 / 4 ≤ (1 - l t * θ s) * inner ℝ (ψ (τ.e t) : V) (v₀ : V) + l t * θ s := by
      nlinarith [hRψ t h]
    have h₃ : 0 ≤ (s : ℝ) * χ t := mul_nonneg s.2.1 (hχ0 t)
    have h₄ : 1 / 4 < (s : ℝ) * χ t := by
      by_contra h'
      nlinarith [hRL t h, not_lt.mp h']
    have h₅ : χ t ≠ 0 := fun h' => by rw [h', mul_zero] at h₄; norm_num at h₄
    have h₆ : ‖t‖ ≤ R := not_lt.mp fun h' => h₅ (hχ' t h')
    have h₇ : θ s = 1 := min_eq_left (by nlinarith [hχ1 t, s.2.1])
    rw [hΦe, hl t h₆, h₇, mul_one, sub_self, zero_smul, zero_add, one_smul] at hz
    have h₈ : ((v₀ + ((s : ℝ) * χ t) • L (τ.proj t, -2) : W) : V) + D.c t = 0 := by
      rw [← hz, Submodule.coe_add, Submodule.coe_smul]
      abel
    have h₉ : ((v₀ + ((s : ℝ) * χ t) • L (τ.proj t, -2) : W) : V) = 0 := by
      refine Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint W) _ (Subtype.prop _) ?_
      rw [eq_neg_of_add_eq_zero_left h₈]
      exact neg_mem (D.c_mem _)
    rw [h₉, zero_add, D.c_eq_zero_iff] at h₈
    have h₁₀ : L (((s : ℝ) * χ t) • τ.proj t, 1 - 2 * ((s : ℝ) * χ t)) = 0 := by
      rw [ZeroMemClass.coe_eq_zero] at h₉
      rw [hLc, h₉]
    obtain ⟨h₁₁, h₁₂⟩ := Prod.ext_iff.mp (hL0 _ h₁₀)
    change ((s : ℝ) * χ t) • τ.proj t = 0 at h₁₁
    change 1 - 2 * ((s : ℝ) * χ t) = 0 at h₁₂
    have h₁₃ : t = 0 := by
      have h' := (smul_eq_zero.mp h₁₁).resolve_left (by linarith)
      rw [show τ.proj t = ⟨t, h₈⟩ from τ.proj_coe ⟨t, h₈⟩] at h'
      exact congrArg Subtype.val h'
    subst h₁₃
    rw [hχ 0 (by rw [norm_zero]; positivity), mul_one] at h₁₂
    exact ⟨rfl, by linarith⟩
  have hz₂ (x : M) (s : I) (hz : Φ (x, s) = 0) : (∃ g : G, x = g • τ.e 0) ∧ (s : ℝ) = 1 / 2 := by
    by_cases h : ∃ g : G, ∃ t ∈ closedBall (0 : T) (2 * R), x = g • τ.e t
    · obtain ⟨g, t, ht, rfl⟩ := h
      rw [hΦ, map_eq_zero_iff _ (ρ g).injective] at hz
      obtain ⟨rfl, h₁⟩ := hz₁ t s (mem_closedBall_zero_iff.mp ht) hz
      exact ⟨⟨g, rfl⟩, h₁⟩
    · push Not at h
      rw [hΦo x s h] at hz
      exact (ne_zero_of_mem_unit_sphere (ψ x) hz).elim
  have hΦ1 (x : M) : Φ (x, 1) ≠ 0 := fun h => by
    have := (hz₂ x 1 h).2
    norm_num at this
  -- the changed map
  obtain ⟨ψ', hψ', hψ'e⟩ := exists_normalized (Φ := Φ.comp ⟨fun x => (x, 1), by fun_prop⟩)
    (fun g x => hΦ g x 1) hΦ1
  have hψ'e (x) : (ψ' x : V) = ‖Φ (x, 1)‖⁻¹ • Φ (x, 1) := hψ'e x
  refine ⟨ψ', hψ', fun x hx => Subtype.ext ?_, fun H r => ?_⟩
  · rw [hψ'e, hΦN x hx, mem_sphere_zero_iff_norm.mp (ψ x).2, inv_one, one_smul]
  -- the degrees
  let m (x : M × I) : ℝ := (1 - (x.2 : ℝ)) + (x.2 : ℝ) * ‖Φ (x.1, 1)‖⁻¹
  have hmc : Continuous m := by
    have h₁ : Continuous fun x : M × I => ‖Φ (x.1, 1)‖⁻¹ :=
      (by fun_prop : Continuous fun x : M × I => ‖Φ (x.1, 1)‖).inv₀ fun x =>
        norm_ne_zero_iff.mpr (hΦ1 x.1)
    fun_prop
  have hm (x) : 0 < m x := by
    have h₁ : 0 < ‖Φ (x.1, 1)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hΦ1 x.1))
    have h₂ := x.2.2.1
    have h₃ := x.2.2.2
    rcases h₂.eq_or_lt with h | h
    · simp only [m, ← h]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h₃) (mul_pos h h₁)
  have hmg (g : G) (x) (s) : m (g • x, s) = m (x, s) := by
    simp only [m, hΦ, LinearIsometryEquiv.norm_map]
  let Θ : C(M × I, V) := ⟨fun x => m x • Φ x, by fun_prop⟩
  have hΘ (g : G) (x) (s) : Θ (g • x, s) = ρ g (Θ (x, s)) := by
    change m _ • Φ _ = ρ g (m _ • Φ _)
    rw [hmg, hΦ, map_smul]
  have hΘz (x) (h : Θ x = 0) : Φ x = 0 := (smul_eq_zero.mp h).resolve_left (hm x).ne'
  have hΘ0 (x) : Θ (x, 0) = ψ x := by
    change m (x, 0) • Φ (x, 0) = _
    rw [hΦ0]
    simp [m]
  have hΘ1 (x) : Θ (x, 1) = ψ' x := by
    change m (x, 1) • Φ (x, 1) = _
    rw [hψ'e]
    simp [m]
  have h₁ := r.sign_mul_localDegree hψ hψ' (fixedHomotopy H Θ hΘ)
    (fun x => Subtype.ext (hΘ0 x)) fun x => Subtype.ext (hΘ1 x)
  let f : C(τ.fix × ℝ, τ.fix × ℝ) := (B.toHomeomorph : C(_, _)).comp (crossing τ.fix)
  have hf0 (u) (s : ℝ) (h : f (u, s) = 0) : u = 0 ∧ (ioo.param s : ℝ) = 1 / 2 :=
    (crossing_eq_zero_iff u s).mp ((map_eq_zero_iff B B.injective).mp h)
  let O : Set (T × ℝ) := {x | ‖x.1‖ < R / 2 ∧ 1 / 4 < (ioo.param x.2 : ℝ)}
  have hO : IsOpen O :=
    (isOpen_lt (f := fun x : T × ℝ => ‖x.1‖) (by fun_prop) continuous_const).inter
      (isOpen_lt (g := fun x : T × ℝ => (ioo.param x.2 : ℝ)) continuous_const (by fun_prop))
  have h0O (s : ℝ) (h : (ioo.param s : ℝ) = 1 / 2) : ((0 : T), s) ∈ O :=
    ⟨by simpa using hR, by rw [h]; norm_num⟩
  have h₂ := r.localDegree_eq_orbitCoeff_mul hτ D o rfl f (by
      refine (isCompact_singleton (x := ((0 : τ.fix),
        ioo.param.symm ⟨1 / 2, by norm_num, by norm_num⟩))).of_isClosed_subset
          (isClosed_singleton.preimage f.continuous) ?_
      rintro ⟨u, s⟩ h
      obtain ⟨rfl, h'⟩ := hf0 u s h
      refine Prod.ext rfl ?_
      rw [Homeomorph.eq_symm_apply]
      exact Subtype.ext h') Θ hΘ
    (fun x h => hΦ1 x (hΘz _ (by
      rw [hΘ0] at h
      exact (ne_zero_of_mem_unit_sphere _ h).elim)))
    (fun x h => hΦ1 x (hΘz _ h))
    (fun x s h => by
      obtain ⟨⟨g, hg⟩, -⟩ := hz₂ x s (hΘz _ h)
      exact ⟨g, 0, hg⟩) hO
    (fun t s h => by
      obtain ⟨⟨g, hg⟩, h'⟩ := hz₂ _ _ (hΘz _ h)
      have h₃ : t = 0 := by
        have hk := hτ g 0 t hg.symm
        have h₄ := τ.apply_smul ⟨g, hk⟩ 0
        rw [map_zero] at h₄
        exact τ.isOpenEmbedding.injective (hg.trans h₄.symm)
      subst h₃
      exact h0O s h')
    (fun u s h => by
      obtain ⟨rfl, h'⟩ := hf0 u s h
      exact h0O s h')
    (fun t s h => by
      obtain ⟨h₃, h₄⟩ := h
      refine ⟨m (τ.e t, ⟨ioo.param s, Ioo_subset_Icc_self (ioo.param s).2⟩), hm _, ?_⟩
      change m _ • Φ _ = m _ • _
      have h₅ : θ ⟨ioo.param s, Ioo_subset_Icc_self (ioo.param s).2⟩ = 1 :=
        min_eq_left (by change 1 ≤ 4 * (ioo.param s : ℝ); linarith)
      have h₆ : f (τ.proj t, s) = B ((ioo.param s : ℝ) • τ.proj t, 1 - 2 * (ioo.param s : ℝ)) := rfl
      have h₇ : D.A (B ((ioo.param s : ℝ) • τ.proj t, 1 - 2 * (ioo.param s : ℝ))) =
          v₀ + (ioo.param s : ℝ) • L (τ.proj t, -2) := hLc _ _
      rw [hΦe, hl t (by linarith), hχ t h₃.le, h₅, h₆, h₇, mul_one, sub_self, zero_smul, zero_add,
        one_smul, mul_one, Submodule.coe_add, Submodule.coe_smul]
      congr 1
      abel)
    (fixedHomotopy H Θ hΘ) fun x s => rfl
  rw [h₁, hdeg] at h₂
  rw [h₂, mul_comm]

/-- **The change of an equivariant map by one orbit type.** Let `D` be a normal model for a group
`K` with connected fixed set, `dim V^K ≥ 2`, and let there be a point outside the closed invariant
set `N` with the orbit type of `K`. For each equivariant map `ψ` from `M` to the unit sphere of `V`
and each integer `n` there is an equivariant map `ψ'` which agrees with `ψ` on `N` such that, for
all subgroups `H`, the degree of `ψ'` on the `H`-fixed points is that of `ψ` plus `n` times the
coefficient of the orbit type. -/
theorem exists_change_type (hM : IsLocallyLinear G M) (D : NormalModel τ ρ)
    (hK : IsPreconnected (fixedSubMulAction K M : Set M))
    (h2 : 2 ≤ finrank ℝ (fixedVec ρ K)) {N : Set M} (hN : IsClosed N)
    (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N) (hx : ∃ x ∉ N, orbitTypeOf G x = OrbitType.mk K)
    {ψ : C(M, sphere (0 : V) 1)} (hψ : IsEquiv ρ ψ) (n : ℤ) :
    ∃ (ψ' : C(M, sphere (0 : V) 1)) (hψ' : IsEquiv ρ ψ'), EqOn ψ' ψ N ∧
      ∀ (H : Subgroup G) (r : FixedRow ρ M H),
        r.deg ψ' hψ' - r.deg ψ hψ = n * r.orbitCoeff D := by
  obtain ⟨x, hxN, hx⟩ := hx
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp hx
  have hy : stabilizer G (g • x) = K := (stabilizer_smul_eq_stabilizer_map_conj g x).trans hg
  have hyN : g • x ∉ N := fun h => hxN (by simpa using hNi g⁻¹ _ h)
  generalize g • x = y at hy hyN
  subst hy
  obtain ⟨ε, hε, S, i₁, i₂, i₃, _, χ, hχ, h⟩ := D.hasOrbitCoeff hM hK rfl
  -- the change by one copy, with both signs
  have step (η : ℤ) (hη : η = 1 ∨ η = -1) {ψ : C(M, sphere (0 : V) 1)} (hψ : IsEquiv ρ ψ) :
      ∃ (ψ' : C(M, sphere (0 : V) 1)) (hψ' : IsEquiv ρ ψ'), EqOn ψ' ψ N ∧
        ∀ (H : Subgroup G) (r : FixedRow ρ M H),
          r.deg ψ' hψ' - r.deg ψ hψ = η * r.orbitCoeff D := by
    rcases h with ⟨-, h⟩ | ⟨D', h⟩
    · refine ⟨ψ, hψ, fun _ _ => rfl, fun H r => ?_⟩
      have h₁ := congrFun (congrFun h H) r
      rcases hε with rfl | rfl
      · rw [one_mul] at h₁
        rw [h₁, sub_self, mul_zero]
      · rw [show r.orbitCoeff D = 0 by linarith, sub_self, mul_zero]
    · have h₁ := D'.A.toLinearEquiv.finrank_eq
      rw [Module.finrank_prod, finrank_self] at h₁
      obtain ⟨ψ', hψ', h₂, h₃⟩ := exists_unit_change hχ D' (by omega) hψ hN hNi hyN
        (ε := η * ε) (by rcases hη with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num)
      refine ⟨ψ', hψ', h₂, fun H r => ?_⟩
      rw [h₃ H r, ← congrFun (congrFun h H) r]
      rcases hε with rfl | rfl <;> ring
  induction n generalizing ψ with
  | zero => exact ⟨ψ, hψ, fun _ _ => rfl, fun H r => by rw [sub_self, zero_mul]⟩
  | succ i ih =>
    obtain ⟨ψ₁, hψ₁, h₁, h₂⟩ := ih hψ
    obtain ⟨ψ₂, hψ₂, h₃, h₄⟩ := step 1 (Or.inl rfl) hψ₁
    refine ⟨ψ₂, hψ₂, h₃.trans h₁, fun H r => ?_⟩
    linear_combination h₂ H r + h₄ H r
  | pred i ih =>
    obtain ⟨ψ₁, hψ₁, h₁, h₂⟩ := ih hψ
    obtain ⟨ψ₂, hψ₂, h₃, h₄⟩ := step (-1) (Or.inr rfl) hψ₁
    refine ⟨ψ₂, hψ₂, h₃.trans h₁, fun H r => ?_⟩
    linear_combination h₂ H r + h₄ H r

/-- **Realization of degrees**, Theorem 5.5(c) of Kushkuley and Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps* (p. 107), for finite groups. Let the action of `G` on `M` be
locally linear, let `N` be a closed invariant set, and let normal models `D i` be given for finitely
many groups `K i` with connected fixed sets and `dim V^(K i) ≥ 2` which are, up to conjugation,
isotropy groups of points outside `N`. For each equivariant map `ψ` from `M` to the unit sphere of
`V` and all integers `b i` there is an equivariant map `ψ'` which agrees with `ψ` on `N` such that,
for all subgroups `H` at once, the difference of the degrees of `ψ'` and `ψ` on the `H`-fixed points
is the sum of the products of `b i` and of the coefficient of the `i`-th orbit type. -/
theorem exists_change_sum (hM : IsLocallyLinear G M) {N : Set M} (hN : IsClosed N)
    (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N) {ι : Type*} [Fintype ι] {K : ι → Subgroup G} {a : ι → M}
    {T : ι → Type} [∀ i, NormedAddCommGroup (T i)] [∀ i, InnerProductSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)] {τ : ∀ i, LinearTube M (T i) (K i) (a i)}
    (D : ∀ i, NormalModel (τ i) ρ) (hK : ∀ i, IsPreconnected (fixedSubMulAction (K i) M : Set M))
    (h2 : ∀ i, 2 ≤ finrank ℝ (fixedVec ρ (K i)))
    (hx : ∀ i, ∃ x ∉ N, orbitTypeOf G x = OrbitType.mk (K i))
    {ψ : C(M, sphere (0 : V) 1)} (hψ : IsEquiv ρ ψ) (b : ι → ℤ) :
    ∃ (ψ' : C(M, sphere (0 : V) 1)) (hψ' : IsEquiv ρ ψ'), EqOn ψ' ψ N ∧
      ∀ (H : Subgroup G) (r : FixedRow ρ M H),
        r.deg ψ' hψ' - r.deg ψ hψ = ∑ i, b i * r.orbitCoeff (D i) := by
  classical
  suffices h : ∀ s : Finset ι, ∃ (ψ' : C(M, sphere (0 : V) 1)) (hψ' : IsEquiv ρ ψ'),
      EqOn ψ' ψ N ∧ ∀ (H : Subgroup G) (r : FixedRow ρ M H),
        r.deg ψ' hψ' - r.deg ψ hψ = ∑ i ∈ s, b i * r.orbitCoeff (D i) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨ψ, hψ, fun _ _ => rfl, fun H r => by rw [sub_self, Finset.sum_empty]⟩
  | insert i s hi ih =>
    obtain ⟨ψ₁, hψ₁, h₁, h₂⟩ := ih
    obtain ⟨ψ₂, hψ₂, h₃, h₄⟩ := exists_change_type hM (D i) (hK i) (h2 i) hN hNi (hx i) hψ₁ (b i)
    refine ⟨ψ₂, hψ₂, h₃.trans h₁, fun H r => ?_⟩
    rw [Finset.sum_insert hi, ← h₂ H r, ← h₄ H r]
    ring

end Change

end TopComb.OrbitDegree
