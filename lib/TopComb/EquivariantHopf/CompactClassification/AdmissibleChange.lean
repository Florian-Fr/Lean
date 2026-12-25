module

public import TopComb.EquivariantHopf.ManifoldClassification.LocalStep
public import TopComb.Index.OrbitDegreeMaximalRank.RestrictedDegree

/-!
# Changing the degrees of an admissible map by one orbit

Let a compact Lie group `G` act on `M` and by linear isometries on `V`, and let `T` be a closed
subgroup with finite Weyl group, for example a maximal torus. The restrictions of the equivariant
maps from `M` to the unit sphere of `V` to the fixed set `M^T` are admissible maps in the sense of
`TopComb.Index.OrbitDegreeMaximalRank.AdmissibleMaps`: they are equivariant for `W(T)`, and the
value at `x` is fixed by the isotropy group `G_x`. An admissible map can be changed near the orbit
of a point `a` of `M^T` such that the degrees on the fixed sets `M^H` for all groups `H ≥ T` change
by the sum of the coefficients over the points of `G / G_a` which are fixed by `H`, with either
sign.

* `TopComb.OrbitDegreeMaximalRank.exists_standardHomotopy_crossing`: a homotopy in standard form
  with one orbit of zeros;
* `TopComb.OrbitDegreeMaximalRank.rowDeg_sub_eq_localDegree_mul`: the change of the degrees under a
  homotopy in standard form in terms of the local degree of its map `b`;
* `TopComb.OrbitDegreeMaximalRank.exists_admissible_unit_change`: the change near one orbit.

The construction of the homotopy is that of `TopComb.OrbitDegree.exists_unit_change` for finite
groups. It is used for Theorem 5.5(c) of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree
Theory for Equivariant Maps*, Lecture Notes in Math. 1632, Springer, 1996, p. 108.
-/

@[expose] public section

noncomputable section

open Set Topology Module Metric MulAction TauCeti TauCeti.HomologicalOrientation

namespace TopComb.OrbitDegreeMaximalRank

open OrbitDegree OrbitDegreeCompact EquivHopf

local notation "I" => unitInterval

section Construction

variable {Γ : Type*} [Group Γ] [Finite Γ] {X S W : Type} [TopologicalSpace X] [T2Space X]
  [MulAction Γ X] [ContinuousConstSMul Γ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {K : Subgroup Γ} {a : X} {σ : Γ →* (W ≃ₗᵢ[ℝ] W)} {C : X → Submodule ℝ W}
  {τ : LinearTube X S K a} {P : Submodule ℝ S}

/-- **A homotopy in standard form with one orbit of zeros.** Let `D` be a normal model for the
admissible maps in a linear tube at a point `a` outside the closed invariant set `N`, let `ψ` be an
admissible map, and let `B` be a linear automorphism of `P × ℝ` such that `D.A (B (0, 1))` is the
value of `ψ` at `a`. There is a homotopy in standard form, with the map
`(u, s) ↦ B (p(s) u, 1 - 2 p(s))`, from `ψ` to a map which agrees with `ψ` on `N`. -/
theorem exists_standardHomotopy_crossing (hτ : τ.IsTube) (hP : Directions σ C τ P)
    (D : AdmissibleModel σ C τ P) {ψ : C(X, sphere (0 : W) 1)} (hψ : IsAdmissibleSphereMap σ C ψ)
    {N : Set X} (hN : IsClosed N) (hNi : ∀ g : Γ, ∀ x ∈ N, g • x ∈ N) (ha : a ∉ N)
    (B : (P × ℝ) ≃L[ℝ] (P × ℝ)) (hB : (D.A (B (0, 1)) : W) = ψ a) :
    ∃ (ψ' : C(X, sphere (0 : W) 1)), IsAdmissibleSphereMap σ C ψ' ∧ EqOn ψ' ψ N ∧
      StandardHomotopy D ((B.toHomeomorph : C(P × ℝ, P × ℝ)).comp (crossing P)) ψ ψ' := by
  classical
  -- the value at the centre
  let v₀ : C a := ⟨ψ a, hψ.mem a⟩
  have hv₀ : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp (ψ a).2
  let L : (P × ℝ) →L[ℝ] C a := (D.A : (P × ℝ) →L[ℝ] C a).comp (B : _ →L[ℝ] _)
  have hL : L (0, 1) = v₀ := Subtype.ext hB
  have hL0 (x) (h : L x = 0) : x = 0 :=
    (map_eq_zero_iff B B.injective).mp ((map_eq_zero_iff D.A D.A.injective).mp h)
  have hLs (u : P) (c : ℝ) : L (u, c) = L (u, 0) + c • v₀ := by
    rw [← hL, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hLc (u : P) (c : ℝ) : L (c • u, 1 - 2 * c) = v₀ + c • L (u, -2) := by
    rw [← hL, ← map_smul, ← map_add]
    congr 1
    ext
    · simp
    · simp
      ring
  -- a small ball
  have hψ1 (t : S) : ‖(ψ (τ.e t) : W)‖ = 1 := mem_sphere_zero_iff_norm.mp (ψ _).2
  obtain ⟨R, hR, hRN, hRψ, hRL⟩ : ∃ R : ℝ, 0 < R ∧ (∀ t : S, ‖t‖ ≤ 2 * R → τ.e t ∉ N) ∧
      (∀ t : S, ‖t‖ ≤ 2 * R → 3 / 4 < inner ℝ (ψ (τ.e t) : W) v₀) ∧
      ∀ t : S, ‖t‖ ≤ 2 * R → -(1 / 2) < inner ℝ (L (proj P t, 0) : W) v₀ := by
    have h₁ : ∀ᶠ t in 𝓝 (0 : S), τ.e t ∉ N ∧ 3 / 4 < inner ℝ (ψ (τ.e t) : W) v₀ ∧
        -(1 / 2) < inner ℝ (L (proj P t, 0) : W) v₀ := by
      refine (τ.e.continuous.continuousAt.eventually_mem (hN.isOpen_compl.mem_nhds ?_)).and
        (((by fun_prop : Continuous fun t : S =>
          inner ℝ (ψ (τ.e t) : W) (v₀ : W)).continuousAt.eventually (lt_mem_nhds ?_)).and
        ((by fun_prop : Continuous fun t : S =>
          inner ℝ (L (proj P t, 0) : W) (v₀ : W)).continuousAt.eventually (lt_mem_nhds ?_)))
      · rwa [τ.apply_zero]
      · beta_reduce
        rw [τ.apply_zero, show (ψ a : W) = v₀ from rfl, real_inner_self_eq_norm_sq]
        change _ < ‖v₀‖ ^ 2
        rw [hv₀]
        norm_num
      · beta_reduce
        rw [map_zero, show ((0 : P), (0 : ℝ)) = 0 from rfl, map_zero, ZeroMemClass.coe_zero,
          inner_zero_left]
        norm_num
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp h₁
    have h₂ (t : S) (ht : ‖t‖ ≤ 2 * (r / 4)) := h (y := t) (by
      rw [dist_zero_right]
      linarith)
    exact ⟨r / 4, by positivity, fun t ht => (h₂ t ht).1, fun t ht => (h₂ t ht).2.1,
      fun t ht => (h₂ t ht).2.2⟩
  -- the cut-off functions
  let l (t : S) : ℝ := max 0 (min 1 (2 - ‖t‖ / R))
  let χ (t : S) : ℝ := max 0 (min 1 (2 - 2 * (‖t‖ / R)))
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
  let δ : C(S × I, W) := ⟨fun x => (l x.1 * θ x.2) • ((v₀ : W) + D.c x.1 - ψ (τ.e x.1)) +
    ((x.2 : ℝ) * χ x.1) • (L (proj P x.1, -2) : W), by fun_prop⟩
  have hδ (t : S) (s : I) : δ (t, s) = (l t * θ s) • ((v₀ : W) + D.c t - ψ (τ.e t)) +
    ((s : ℝ) * χ t) • (L (proj P t, -2) : W) := rfl
  obtain ⟨Δ, hΔ', hΔe, hΔ0⟩ := exists_admissible_extension hτ hP.smul_mem δ (fun k t s => by
      rw [hδ, hδ, hlk, hχk, hP.proj_rep, D.c_smul, τ.apply_smul, hψ.smul, map_add, map_smul,
        map_smul, map_sub, map_add, hP.apply_eq k _ v₀.2, hP.apply_eq k _ (L _).2])
    (fun t s => add_mem ((C _).smul_mem _ (sub_mem (add_mem (hP.le t v₀.2) (D.c_mem t))
      (hψ.mem _))) ((C _).smul_mem _ (hP.le t (L _).2)))
    (isCompact_closedBall (0 : S) (2 * R)) fun t ht s => by
      rw [mem_closedBall_zero_iff, not_le] at ht
      rw [hδ, hl' t ht, hχ' t (by linarith), zero_mul, mul_zero, zero_smul, zero_smul, add_zero]
  have hΔ := hΔ'.smul
  let Φ : C(X × I, W) := ⟨fun x => (ψ x.1 : W) + Δ x, by fun_prop⟩
  have hΦ (g : Γ) (x) (s) : Φ (g • x, s) = σ g (Φ (x, s)) := by
    change (ψ (g • x) : W) + Δ (g • x, s) = σ g ((ψ x : W) + Δ (x, s))
    rw [hψ.smul, hΔ, map_add]
  have hΦe (t : S) (s : I) : Φ (τ.e t, s) = (1 - l t * θ s) • (ψ (τ.e t) : W) +
      (l t * θ s) • ((v₀ : W) + D.c t) + ((s : ℝ) * χ t) • (L (proj P t, -2) : W) := by
    change (ψ (τ.e t) : W) + Δ (τ.e t, s) = _
    rw [hΔe, hδ, smul_sub, sub_smul, one_smul]
    abel
  have hΦo (x : X) (s : I) (h : ∀ g : Γ, ∀ t ∈ closedBall (0 : S) (2 * R), x ≠ g • τ.e t) :
      Φ (x, s) = ψ x := by
    change (ψ x : W) + Δ (x, s) = _
    rw [hΔ0 x s h, add_zero]
  have hΦN (x : X) (hx : x ∈ N) (s : I) : Φ (x, s) = ψ x := by
    refine hΦo x s fun g t ht h => hRN t (mem_closedBall_zero_iff.mp ht) ?_
    rw [show τ.e t = g⁻¹ • x by rw [h, inv_smul_smul]]
    exact hNi _ _ hx
  have hΦ0 (x : X) : Φ (x, 0) = ψ x := by
    by_cases h : ∃ g : Γ, ∃ t ∈ closedBall (0 : S) (2 * R), x = g • τ.e t
    · obtain ⟨g, t, -, rfl⟩ := h
      have hθ : θ 0 = 0 := by simp [θ]
      rw [hΦ, hΦe, hθ, hψ.smul]
      simp
    · push Not at h
      exact hΦo x 0 h
  -- the zeros in the ball
  have hcv (t : S) : inner ℝ (D.c t) (v₀ : W) = 0 :=
    (Submodule.mem_orthogonal' _ _).mp (D.c_mem_orthogonal t) v₀ v₀.2
  have hvv : inner ℝ (v₀ : W) (v₀ : W) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖v₀‖ ^ 2 = 1
    rw [hv₀, one_pow]
  have hz₁ (t : S) (s : I) (h : ‖t‖ ≤ 2 * R) (hz : Φ (τ.e t, s) = 0) :
      t = 0 ∧ (s : ℝ) = 1 / 2 := by
    have h₁ : (1 - l t * θ s) * inner ℝ (ψ (τ.e t) : W) (v₀ : W) + l t * θ s +
        s * χ t * (inner ℝ (L (proj P t, 0) : W) v₀ - 2) = 0 := by
      have h₂ := congrArg (fun v => inner ℝ v (v₀ : W)) hz
      simp only [hΦe, hLs _ (-2)] at h₂
      rw [Submodule.coe_add, Submodule.coe_smul] at h₂
      simp only [inner_add_left, inner_smul_left, hcv, hvv, inner_zero_left, RCLike.conj_to_real]
        at h₂
      linarith
    have hq0 : 0 ≤ l t * θ s := mul_nonneg (hl0 t) (hθ0 s)
    have hq1 : l t * θ s ≤ 1 := (mul_le_of_le_one_right (hl0 t) (hθ1 s)).trans (hl1 t)
    have h₂ : 3 / 4 ≤ (1 - l t * θ s) * inner ℝ (ψ (τ.e t) : W) (v₀ : W) + l t * θ s := by
      nlinarith [hRψ t h]
    have h₃ : 0 ≤ (s : ℝ) * χ t := mul_nonneg s.2.1 (hχ0 t)
    have h₄ : 1 / 4 < (s : ℝ) * χ t := by
      by_contra h'
      nlinarith [hRL t h, not_lt.mp h']
    have h₅ : χ t ≠ 0 := fun h' => by rw [h', mul_zero] at h₄; norm_num at h₄
    have h₆ : ‖t‖ ≤ R := not_lt.mp fun h' => h₅ (hχ' t h')
    have h₇ : θ s = 1 := min_eq_left (by nlinarith [hχ1 t, s.2.1])
    rw [hΦe, hl t h₆, h₇, mul_one, sub_self, zero_smul, zero_add, one_smul] at hz
    have h₈ : ((v₀ + ((s : ℝ) * χ t) • L (proj P t, -2) : C a) : W) + D.c t = 0 := by
      rw [← hz, Submodule.coe_add, Submodule.coe_smul]
      abel
    have h₉ : ((v₀ + ((s : ℝ) * χ t) • L (proj P t, -2) : C a) : W) = 0 := by
      refine Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint (C a)) _ (Subtype.prop _) ?_
      rw [eq_neg_of_add_eq_zero_left h₈]
      exact neg_mem (D.c_mem_orthogonal _)
    rw [h₉, zero_add] at h₈
    replace h₈ := D.mem_of_c_eq_zero t h₈
    have h₁₀ : L (((s : ℝ) * χ t) • proj P t, 1 - 2 * ((s : ℝ) * χ t)) = 0 := by
      rw [ZeroMemClass.coe_eq_zero] at h₉
      rw [hLc, h₉]
    obtain ⟨h₁₁, h₁₂⟩ := Prod.ext_iff.mp (hL0 _ h₁₀)
    change ((s : ℝ) * χ t) • proj P t = 0 at h₁₁
    change 1 - 2 * ((s : ℝ) * χ t) = 0 at h₁₂
    have h₁₃ : t = 0 := by
      have h' := (smul_eq_zero.mp h₁₁).resolve_left (by linarith)
      rw [show proj P t = ⟨t, h₈⟩ from proj_coe P ⟨t, h₈⟩] at h'
      exact congrArg Subtype.val h'
    subst h₁₃
    rw [hχ 0 (by rw [norm_zero]; positivity), mul_one] at h₁₂
    exact ⟨rfl, by linarith⟩
  have hz₂ (x : X) (s : I) (hz : Φ (x, s) = 0) : (∃ g : Γ, x = g • τ.e 0) ∧ (s : ℝ) = 1 / 2 := by
    by_cases h : ∃ g : Γ, ∃ t ∈ closedBall (0 : S) (2 * R), x = g • τ.e t
    · obtain ⟨g, t, ht, rfl⟩ := h
      rw [hΦ, map_eq_zero_iff _ (σ g).injective] at hz
      obtain ⟨rfl, h₁⟩ := hz₁ t s (mem_closedBall_zero_iff.mp ht) hz
      exact ⟨⟨g, rfl⟩, h₁⟩
    · push Not at h
      rw [hΦo x s h] at hz
      exact (ne_zero_of_mem_unit_sphere (ψ x) hz).elim
  have hΦ1 (x : X) : Φ (x, 1) ≠ 0 := fun h => by
    have := (hz₂ x 1 h).2
    norm_num at this
  have hΦC (x : X) (s : I) : Φ (x, s) ∈ C x := add_mem (hψ.mem x) (hΔ'.mem x s)
  -- the changed map
  let n (x : X) : ℝ := ‖Φ (x, 1)‖⁻¹
  have hnc : Continuous n := (by fun_prop : Continuous fun x : X => ‖Φ (x, 1)‖).inv₀ fun x =>
    norm_ne_zero_iff.mpr (hΦ1 x)
  have hn (x) : 0 < n x := inv_pos.mpr (norm_pos_iff.mpr (hΦ1 x))
  have hng (g : Γ) (x) : n (g • x) = n x := by simp only [n, hΦ, LinearIsometryEquiv.norm_map]
  let ψ' : C(X, sphere (0 : W) 1) := ⟨fun x => ⟨n x • Φ (x, 1), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hΦ1 x))]⟩, by fun_prop⟩
  have hψ'e (x) : (ψ' x : W) = n x • Φ (x, 1) := rfl
  refine ⟨ψ', ⟨fun g x => ?_, fun x => (C x).smul_mem _ (hΦC x 1)⟩, fun x hx => Subtype.ext ?_, ?_⟩
  · rw [hψ'e, hψ'e, hng, hΦ, map_smul]
  · rw [hψ'e]
    simp only [n]
    rw [hΦN x hx, mem_sphere_zero_iff_norm.mp (ψ x).2, inv_one, one_smul]
  -- the homotopy with values of norm one at the ends
  let m (x : X × I) : ℝ := (1 - (x.2 : ℝ)) + (x.2 : ℝ) * n x.1
  have hmc : Continuous m := by fun_prop
  have hm (x) : 0 < m x := by
    have h₂ := x.2.2.1
    have h₃ := x.2.2.2
    rcases h₂.eq_or_lt with h | h
    · simp only [m, ← h]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h₃) (mul_pos h (hn _))
  let Θ : C(X × I, W) := ⟨fun x => m x • Φ x, by fun_prop⟩
  have hΘe (x) : Θ x = m x • Φ x := rfl
  have hΘz (x) (h : Θ x = 0) : Φ x = 0 := (smul_eq_zero.mp h).resolve_left (hm x).ne'
  refine ⟨Θ, ⟨fun g x s => ?_, fun x s => (C x).smul_mem _ (hΦC x s)⟩, fun x => ?_, fun x => ?_,
    fun x s h => ?_, {x | ‖x.1‖ < R / 2 ∧ 1 / 4 < (ioo.param x.2 : ℝ)}, ?_, fun t s h => ?_,
    fun u s h => ?_, fun t s h => ?_⟩
  · rw [hΘe, hΘe, hΦ, map_smul]
    simp only [m, hng]
  · rw [hΘe, hΦ0]
    simp [m]
  · rw [hΘe, hψ'e]
    simp [m]
  · obtain ⟨⟨g, hg⟩, -⟩ := hz₂ x s (hΘz _ h)
    exact ⟨g, 0, hg⟩
  · exact (isOpen_lt (f := fun x : S × ℝ => ‖x.1‖) (by fun_prop) continuous_const).inter
      (isOpen_lt (g := fun x : S × ℝ => (ioo.param x.2 : ℝ)) continuous_const (by fun_prop))
  · obtain ⟨⟨g, hg⟩, h'⟩ := hz₂ _ _ (hΘz _ h)
    have h₃ : t = 0 := by
      have hk := hτ g 0 t hg.symm
      have h₄ := τ.apply_smul ⟨g, hk⟩ 0
      rw [map_zero] at h₄
      exact τ.isOpenEmbedding.injective (hg.trans h₄.symm)
    refine ⟨by rw [h₃, norm_zero]; positivity, ?_⟩
    change (ioo.param s : ℝ) = 1 / 2 at h'
    change 1 / 4 < (ioo.param s : ℝ)
    rw [h']
    norm_num
  · have h₁ : crossing P (u, s) = 0 := (map_eq_zero_iff B B.injective).mp h
    obtain ⟨rfl, h'⟩ := (crossing_eq_zero_iff u s).mp h₁
    refine ⟨by simpa using hR, ?_⟩
    change 1 / 4 < (ioo.param s : ℝ)
    rw [h']
    norm_num
  · obtain ⟨h₃, h₄⟩ := h
    change ‖t‖ < R / 2 at h₃
    change 1 / 4 < (ioo.param s : ℝ) at h₄
    refine ⟨m (τ.e t, paramI s), hm _, ?_⟩
    have h₅ : θ (paramI s) = 1 := min_eq_left (by change 1 ≤ 4 * (ioo.param s : ℝ); linarith)
    have h₇ : D.A ((B.toHomeomorph : C(P × ℝ, P × ℝ)).comp (crossing P) (proj P t, s)) =
        v₀ + (ioo.param s : ℝ) • L (proj P t, -2) := hLc _ _
    rw [hΘe, hΦe, hl t (by linarith), hχ t h₃.le, h₅, h₇, mul_one, sub_self, zero_smul, zero_add,
      one_smul, mul_one, Submodule.coe_add, Submodule.coe_smul]
    congr 1
    change (v₀ : W) + D.c t + (ioo.param s : ℝ) • (L (proj P t, -2) : W) = _
    abel

end Construction

section Degree

variable {G : Type*} [Group G] {M V S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MulAction G M] [ContinuousConstSMul G M] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {T : Subgroup G} {a : fixedSubMulAction T M}
  {τ : LinearTube M S (stabilizer G (a : M)) (a : M)}

/-- A self-map of the product of the directions of the chart of `M^T` and the real line as a
self-map for the chart of `M`. -/
def conjFix (τ : LinearTube M S (stabilizer G (a : M)) (a : M))
    (b : C(fixDirections τ × ℝ, fixDirections τ × ℝ)) : C(τ.fix × ℝ, τ.fix × ℝ) :=
  ⟨fun x => (fixEquiv τ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    (b (((fixEquiv τ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).symm x)), by fun_prop⟩

/-- **The change of the degrees under a homotopy in standard form**, with the integer of
`TopComb.OrbitDegreeMaximalRank.exists_rowDeg_sub_eq_mul`: a homotopy in standard form with the map
`b` changes the degree on the `H`-fixed points, for `H ≥ T`, by the product of the local degree of
`b` at the origin and of the sum of the coefficients over the `H`-fixed points of `G / G_a`. -/
theorem rowDeg_sub_eq_localDegree_mul (hτ : IsFixedTube τ) (D : NormalModel τ ρ)
    (hfin : {q : G ⧸ stabilizer G (a : M) | ∀ h ∈ T, h • q = q}.Finite)
    (hn : ∀ g : G, (∀ x ∈ T, g⁻¹ * x * g ∈ stabilizer G (a : M)) →
      ∃ n ∈ Subgroup.normalizer (T : Set G), (n : G ⧸ stabilizer G (a : M)) = g)
    (b : C(fixDirections τ × ℝ, fixDirections τ × ℝ)) (hb : IsCompact (b ⁻¹' {0}))
    (s : HomologicalOrientation (τ.fix × ℝ) (τ.fix × ℝ) (finrank ℝ (τ.fix × ℝ)))
    {ψ ψ' : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1)}
    (hψ : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ)
    (hψ' : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ')
    (h : StandardHomotopy (fixedModel hτ D) b ψ ψ') {H : Subgroup G} (hTH : T ≤ H)
    (r : FixedRow ρ M H) :
    rowDeg r hTH ψ' hψ' - rowDeg r hTH ψ hψ =
      s.localDegree s rfl (conjFix τ b) 0 * fixedCosetCoeff r D := by
  classical
  let K := stabilizer G (a : M)
  -- the map `b` on the directions of the chart of `M`
  let j : (fixDirections τ × ℝ) ≃L[ℝ] (τ.fix × ℝ) :=
    (fixEquiv τ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let f : C(τ.fix × ℝ, τ.fix × ℝ) := conjFix τ b
  have hf0 (x) : f x = 0 ↔ b (j.symm x) = 0 := map_eq_zero_iff _ j.injective
  have hf : IsCompact (f ⁻¹' {0}) := by
    have h : f ⁻¹' {0} = j '' (b ⁻¹' {0}) := by
      ext x
      obtain ⟨y, rfl⟩ := j.surjective x
      rw [j.injective.mem_set_image, mem_preimage, mem_singleton_iff, hf0, j.symm_apply_apply]
      rfl
    rw [h]
    exact hb.image j.continuous
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hz, O, hO, hΦO, hbO, hstd⟩ := h
  -- the points of `G / K` which are fixed by `H`
  let Q := {q : G ⧸ K // ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K}
  have hQT (q : Q) : ∀ h ∈ T, h • q.1 = q.1 := fun h hh =>
    (out_conj_mem_iff q.1).mp q.2 h (hTH hh)
  have : Finite Q := (hfin.subset (t := {q : G ⧸ K | ∀ h ∈ H, q.out⁻¹ * h * q.out ∈ K})
    fun q hq => hQT ⟨q, hq⟩).to_subtype
  let _ := Fintype.ofFinite Q
  -- representatives in the normalizer of `T`
  have hrep (q : Q) : ∃ n ∈ Subgroup.normalizer (T : Set G), (n : G ⧸ K) = q.1 := by
    obtain ⟨n, hn₁, hn₂⟩ := hn q.1.out fun x hx => q.2 x (hTH hx)
    exact ⟨n, hn₁, hn₂.trans (Quotient.out_eq' q.1)⟩
  choose n hnT hnq using hrep
  have hnk (q : Q) : q.1.out⁻¹ * n q ∈ K :=
    QuotientGroup.eq.mp ((Quotient.out_eq' q.1).trans (hnq q).symm)
  have hnH (q : Q) : ∀ h ∈ H, (n q)⁻¹ * h * n q ∈ K := fun h hh => by
    have h₁ := mul_mem (mul_mem (inv_mem (hnk q)) (q.2 h hh)) (hnk q)
    simpa [mul_assoc] using h₁
  let _ (q : Q) := r.chart τ (hnH q)
  let F := rowHomotopy hTH Φ hΦ
  let F' := F.comp ⟨cylι _, continuous_cylι _⟩
  have hF (x : fixedSubMulAction H M) (t : I) :
      ((F (x, t) : fixedVec ρ H) : V) = Φ (fixedInclusion hTH x, t) := rfl
  have hF0 (x : fixedSubMulAction H M) (t : I) (h : F (x, t) = 0) :
      Φ (fixedInclusion hTH x, t) = 0 :=
    Subtype.ext (congrArg (fun v : fixedVec ρ H => (v : V)) h)
  have hK : IsCompact (F' ⁻¹' {0}) := by
    have h₁ : IsCompact (F ⁻¹' {0}) := (isClosed_singleton.preimage F.continuous).isCompact
    refine ((isOpenEmbedding_cylι _).isInducing.isCompact_preimage_iff ?_).mpr h₁
    rintro ⟨x, t⟩ hx
    have hx' := hF0 x t hx
    refine (mem_range_cylι _).mpr ⟨fun h' => ?_, fun h' => ?_⟩
    · rw [show t = 0 from Subtype.ext h', hΦ0] at hx'
      exact ne_zero_of_mem_unit_sphere _ hx'
    · rw [show t = 1 from Subtype.ext h', hΦ1] at hx'
      exact ne_zero_of_mem_unit_sphere _ hx'
  -- the elements of the normalizer map `M^T` to itself
  have hnM {m : G} (hm : m ∈ Subgroup.normalizer (T : Set G)) {y : M}
      (hy : m • y ∈ fixedSubMulAction T M) : y ∈ fixedSubMulAction T M := fun h hh => by
    have h₁ := hy (m * h * m⁻¹) ((Subgroup.mem_normalizer_iff.mp hm h).mp hh)
    rw [mul_smul, mul_smul, inv_smul_smul] at h₁
    exact smul_left_cancel m h₁
  have hu (x) (hx : x ∈ F' ⁻¹' {0}) : ∃! q : Q, x ∈ range (τ.cyl (hnH q)) := by
    obtain ⟨y, t⟩ := x
    obtain ⟨γ, u, hy⟩ := hz _ _ (hF0 y _ hx)
    induction γ using QuotientGroup.induction_on with | H m =>
    have hy₁ : (y : M) = (m : G) • τ.e (u : τ.fixAt T 1) := congrArg Subtype.val hy
    have hus : stabilizer G (τ.e (u : τ.fixAt T 1)) = K := stabilizer_e_of_mem_fix hτ u.2
    have hmH : ∀ h ∈ H, (m : G)⁻¹ * h * m ∈ K := fun h hh => by
      rw [← hus, mem_stabilizer_iff, mul_smul, mul_smul, ← hy₁, y.2 h hh, hy₁, inv_smul_smul]
    have hqm : ∀ h ∈ H, ((m : G) : G ⧸ K).out⁻¹ * h * ((m : G) : G ⧸ K).out ∈ K := by
      rw [out_conj_mem_iff]
      intro h hh
      change ((h * m : G) : G ⧸ K) = (m : G)
      rw [eq_comm, QuotientGroup.eq, ← mul_assoc]
      exact hmH h hh
    let q : Q := ⟨((m : G) : G ⧸ K), hqm⟩
    have hy₂ : (y : M) = n q • τ.e (u : τ.fixAt T 1) := by
      have h₁ : (n q)⁻¹ * m ∈ stabilizer G (τ.e (u : τ.fixAt T 1)) := by
        rw [hus]
        exact QuotientGroup.eq.mp (hnq q)
      have h₂ : ((n q)⁻¹ * (m : G)) • τ.e (u : τ.fixAt T 1) = τ.e (u : τ.fixAt T 1) := h₁
      rw [hy₁]
      nth_rw 2 [← h₂]
      rw [smul_smul, mul_inv_cancel_left]
    refine ⟨q, ⟨(⟨u, (τ.smul_e_mem_iff (hnH q) _).mp (hy₂ ▸ y.2)⟩, ioo.param.symm t),
      Prod.ext (Subtype.ext hy₂.symm) (ioo.param.apply_symm_apply t)⟩, ?_⟩
    rintro q' ⟨⟨t', s'⟩, h'⟩
    have h₂ : n q' • τ.e t' = n q • τ.e (u : τ.fixAt T 1) :=
      (congrArg (fun p => (p.1 : M)) h').trans hy₂
    have h₃ : τ.e t' ∈ fixedSubMulAction T M :=
      hnM (hnT q') (h₂.trans hy₂.symm ▸ (fixedInclusion hTH y).2)
    refine Subtype.ext ((hnq q').symm.trans (Eq.trans ?_ (hnq q)))
    refine (QuotientGroup.eq.mpr (hτ.mem _ (mul_mem (inv_mem (hnT q')) (hnT q)) u t'
      ((mem_fixAt_one τ).mp u.1.2) h₃ ?_))
    rw [mul_smul, ← h₂, inv_smul_smul]
  have key : r.sign * r.oP.localDegree r.oV r.finrank_prod F' 0 =
      fixedCosetCoeff r D * s.localDegree s rfl f 0 := by
    rw [localDegree_eq_sum_open r.oP r.finrank_prod (fun q : Q => τ.isOpenEmbedding_cyl (hnH q))
      r.oV r.fact.out F' hK hu, Finset.mul_sum, fixedCosetCoeff, finsum_eq_sum_of_fintype,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    -- the point `n q • e t` belongs to `M^T`
    have hmem (p : τ.fixAt H (n q)) : (p : S) ∈ τ.fixAt T 1 := by
      rw [mem_fixAt_one]
      exact hnM (hnT q) fun h hh => (τ.smul_e_mem_iff (hnH q) p).mpr p.2 h (hTH hh)
    have hval (p : τ.fixAt H (n q) × ℝ) : ((F'.comp (τ.cyl (hnH q)) p : fixedVec ρ H) : V) =
        ρ (n q) (Φ ((fixedTube τ).e ⟨p.1, hmem p.1⟩, paramI p.2)) := by
      have h₁ := hΦ.smul (((⟨n q, hnT q⟩ : Subgroup.normalizer (T : Set G)) :
        NormalizerQuotient T)) ((fixedTube τ).e ⟨p.1, hmem p.1⟩) (paramI p.2)
      exact congrArg (fun v : fixedVec ρ T => (v : V)) h₁
    have hA (p : τ.fixAt H (n q) × ℝ) :
        (((fixedModel hτ D).A (b (proj (fixDirections τ) ⟨p.1, hmem p.1⟩, p.2)) : fixedVec ρ T) :
          V) + (fixedModel hτ D).c ⟨p.1, hmem p.1⟩ = D.A (f (τ.proj p.1, p.2)) + D.c p.1 := by
      have h₁ : f (τ.proj p.1, p.2) =
          j (b (proj (fixDirections τ) ⟨p.1, hmem p.1⟩, p.2)) := by
        have h₂ : (τ.proj p.1, p.2) = j (proj (fixDirections τ) ⟨p.1, hmem p.1⟩, p.2) :=
          Prod.ext (fixEquiv_proj (τ := τ) ⟨p.1, hmem p.1⟩).symm rfl
        rw [h₂]
        change j (b (j.symm (j _))) = _
        rw [j.symm_apply_apply]
      rw [h₁]
      rfl
    let O' : Set (τ.fixAt H (n q) × ℝ) := (fun p => ((⟨p.1, hmem p.1⟩ : τ.fixAt T 1), p.2)) ⁻¹' O
    have hk : (n q)⁻¹ * q.1.out ∈ K := by
      have h := inv_mem (hnk q)
      rwa [mul_inv_rev, inv_inv] at h
    rw [r.coeff_mul_right D (hnH q) q.2 hk]
    refine r.localDegree_comap_eq_coeff_mul D (hnH q) s rfl f hf (F'.comp (τ.cyl (hnH q)))
      (O := O') (hO.preimage (by fun_prop)) (fun p hp => hΦO _ _ (Subtype.ext ?_))
      (fun p hp => ?_) fun p hp => ?_
    · have h₁ := (hval p).symm.trans (congrArg Subtype.val hp)
      exact (map_eq_zero_iff _ (ρ (n q)).injective).mp h₁
    · obtain ⟨t, t'⟩ := p
      obtain ⟨h₁, h₂⟩ := D.apply_eq_zero (congrArg Subtype.val hp)
      have h₃ : b (j.symm (τ.proj t, t')) = 0 := (hf0 _).mp h₁
      have h₄ : (j.symm (τ.proj t, t')) = (⟨⟨t, hmem t⟩, h₂⟩, t') := by
        rw [j.symm_apply_eq]
        exact Prod.ext (τ.proj_coe ⟨t, h₂⟩) rfl
      rw [h₄] at h₃
      exact hbO _ _ h₃
    · obtain ⟨l, hl, he⟩ := hstd _ _ hp
      refine ⟨l, hl, Subtype.ext ?_⟩
      rw [hval, he, Submodule.coe_smul, map_smul, Submodule.coe_add, hA]
      rfl
  have h₁ := sign_mul_localDegree_rowHomotopy r hTH hψ hψ' Φ hΦ hΦ0 hΦ1
  rw [show (rowHomotopy hTH Φ hΦ).comp ⟨cylι _, continuous_cylι _⟩ = F' from rfl, key] at h₁
  rw [← h₁]
  exact mul_comm _ _

/-- **The change of an admissible map by one orbit.** Let the assumptions of
`TopComb.OrbitDegreeMaximalRank.rowDeg_sub_eq_localDegree_mul` hold at a point `a` outside the
closed invariant subset `N` of `M^T`, and let the fixed directions of the isotropy group of `a` have
positive dimension. For each admissible map `ψ` and each sign `ε` there is an admissible map `ψ'`
which agrees with `ψ` on `N` such that, for all groups `H ≥ T`, the degree of `ψ'` on the `H`-fixed
points is that of `ψ` plus the product of `ε` and of the sum of the coefficients over the `H`-fixed
points of `G / G_a`. -/
theorem exists_admissible_unit_change [Finite (NormalizerQuotient T)] (hτ : IsFixedTube τ)
    (D : NormalModel τ ρ)
    (hfin : {q : G ⧸ stabilizer G (a : M) | ∀ h ∈ T, h • q = q}.Finite)
    (hn : ∀ g : G, (∀ x ∈ T, g⁻¹ * x * g ∈ stabilizer G (a : M)) →
      ∃ n ∈ Subgroup.normalizer (T : Set G), (n : G ⧸ stabilizer G (a : M)) = g)
    (hdim : 0 < finrank ℝ τ.fix) {ψ : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1)}
    (hψ : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ)
    {N : Set (fixedSubMulAction T M)} (hN : IsClosed N)
    (hNi : ∀ g : NormalizerQuotient T, ∀ x ∈ N, g • x ∈ N) (ha : a ∉ N) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ (ψ' : C(fixedSubMulAction T M, sphere (0 : fixedVec ρ T) 1))
      (hψ' : IsAdmissibleSphereMap (weylIsometry T ρ) (isotropyVec ρ T) ψ'), EqOn ψ' ψ N ∧
      ∀ (H : Subgroup G) (hTH : T ≤ H) (r : FixedRow ρ M H),
        rowDeg r hTH ψ' hψ' - rowDeg r hTH ψ hψ = ε * fixedCosetCoeff r D := by
  have : ContinuousConstSMul (NormalizerQuotient T) (fixedSubMulAction T M) := ⟨fun γ => by
    induction γ using QuotientGroup.induction_on with | H n =>
    exact ((continuous_const_smul (n : G)).comp continuous_subtype_val).subtype_mk _⟩
  let D' := fixedModel hτ D
  let v₀ : isotropyVec ρ T a := ⟨ψ a, hψ.mem a⟩
  have hv₀0 : v₀ ≠ 0 := fun h => ne_zero_of_mem_unit_sphere (ψ a) (congrArg Subtype.val h)
  obtain ⟨s⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := τ.fix × ℝ)
    (E := τ.fix × ℝ) (d := finrank ℝ (τ.fix × ℝ)) rfl
  let j : (fixDirections τ × ℝ) ≃L[ℝ] (τ.fix × ℝ) :=
    (fixEquiv τ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  obtain ⟨B', hB', hdeg⟩ := exists_crossing_localDegree s rfl hdim (w := j (D'.A.symm v₀))
    (fun h => hv₀0 ((map_eq_zero_iff _ D'.A.symm.injective).mp
      ((map_eq_zero_iff j j.injective).mp h))) hε
  let B : (fixDirections τ × ℝ) ≃L[ℝ] (fixDirections τ × ℝ) := (j.trans B').trans j.symm
  have hj1 : j (0, 1) = (0, 1) := Prod.ext (map_zero (fixEquiv τ)) rfl
  have hB : ((D'.A (B (0, 1)) : isotropyVec ρ T a) : fixedVec ρ T) = ψ a := by
    change ((D'.A (j.symm (B' (j (0, 1)))) : isotropyVec ρ T a) : fixedVec ρ T) = ψ a
    rw [hj1, hB', j.symm_apply_apply, D'.A.apply_symm_apply]
  obtain ⟨ψ', hψ', h₁, h₂⟩ := exists_standardHomotopy_crossing hτ.isTube hτ.directions D' hψ hN hNi
    ha B hB
  refine ⟨ψ', hψ', h₁, fun H hTH r => ?_⟩
  have hcon : conjFix τ ((B.toHomeomorph : C(_, _)).comp (crossing (fixDirections τ))) =
      (B'.toHomeomorph : C(_, _)).comp (crossing τ.fix) := by
    ext1 x
    obtain ⟨⟨u, t⟩, rfl⟩ := j.surjective x
    change j (j.symm (B' (j (crossing _ (j.symm (j (u, t))))))) = B' (crossing _ (j (u, t)))
    rw [j.symm_apply_apply, j.apply_symm_apply]
    exact congrArg B' (Prod.ext (map_smul (fixEquiv τ) _ _) rfl)
  rw [rowDeg_sub_eq_localDegree_mul hτ D hfin hn _ ?_ s hψ hψ' h₂ hTH r, hcon, hdeg]
  refine (isCompact_singleton (x := ((0 : fixDirections τ),
    ioo.param.symm ⟨1 / 2, by norm_num, by norm_num⟩))).of_isClosed_subset
      (isClosed_singleton.preimage (ContinuousMap.continuous _)) ?_
  rintro ⟨u, t⟩ h
  obtain ⟨rfl, h'⟩ := (crossing_eq_zero_iff u t).mp ((map_eq_zero_iff B B.injective).mp h)
  refine Prod.ext rfl ?_
  rw [Homeomorph.eq_symm_apply]
  exact Subtype.ext h'

end Degree

end TopComb.OrbitDegreeMaximalRank
