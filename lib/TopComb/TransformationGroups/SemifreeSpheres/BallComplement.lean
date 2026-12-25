module

public import TopComb.TransformationGroups.SemifreeSpheres.DiskExpansion
public import TopComb.TransformationGroups.SemifreeDisks.BallLinearization

/-!
# The complement of a linear ball in a sphere

Let the circle act smoothly on a manifold `N` that is homeomorphic to the sphere `Sⁿ`, `n ≥ 3`, and
let the fixed point set be the union of two smooth disks that meet in their boundary spheres
(`IsTwistedSphere`). In a linear chart of the first disk the unit ball is the set `ψ ≤ 1` of an
invariant function (`exists_linearBall`). Its complement `1 ≤ ψ` is contractible
(`contractibleSpace_complement`) with simply connected boundary, and its fixed point set is the
second disk (`IsTwistedSphere.fixedDisk`). For a semifree action that is not trivial and `n ≥ 7` an
orthogonal chart carries the complement onto the unit ball
(`IsTwistedSphere.exists_two_charts`).
-/

@[expose] public section

noncomputable section

open Set Filter Function Manifold Topology Module Metric
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.Morse

namespace TopComb.SemifreeSpheres

open SemifreeDisks

/-! ### A linear ball as a sublevel set -/

/-- A smooth function on the real line that is the identity up to `2`, equal to `4` from `4` on, and
greater than `1` on `(1, ∞)`. -/
def levelFun (s : ℝ) : ℝ :=
  4 + Real.smoothTransition (2 - s / 2) * (s - 4)

theorem contDiff_levelFun : ContDiff ℝ ∞ levelFun :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.div_const 2))).mul (contDiff_id.sub contDiff_const))

theorem levelFun_of_le {s : ℝ} (hs : s ≤ 2) : levelFun s = s := by
  rw [levelFun, Real.smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]

theorem levelFun_of_ge {s : ℝ} (hs : 4 ≤ s) : levelFun s = 4 := by
  rw [levelFun, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

theorem levelFun_le (s : ℝ) : levelFun s ≤ 4 := by
  rcases le_total 4 s with hs | hs
  · exact (levelFun_of_ge hs).le
  · have := mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg (2 - s / 2))
      (sub_nonpos.2 hs)
    rw [levelFun]
    linarith

theorem le_one_of_levelFun {s : ℝ} (h : levelFun s ≤ 1) : s ≤ 1 := by
  rcases le_total s 2 with hs | hs
  · rwa [levelFun_of_le hs] at h
  · rcases le_total 4 s with hs' | hs'
    · rw [levelFun_of_ge hs'] at h
      linarith
    · have := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one (2 - s / 2))
        (sub_nonneg.2 hs')
      rw [levelFun] at h
      linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
  [MulAction Circle N]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DistribMulAction Circle V]
  {χ : OpenPartialHomeomorph N V}

omit [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ N] in
/-- The unit ball of an orthogonal chart is a sublevel set of a smooth invariant function that
equals the square of the norm near this ball. -/
theorem exists_linearBall [FiniteDimensional ℝ V] {p : N} (hχ : IsOrthogonalChart J χ p)
    (hiso : ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) {R : ℝ} (hR : 2 < R)
    (ht : ball 0 R ⊆ χ.target) :
    ∃ ψ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ (g : Circle) x, ψ (g • x) = ψ x) ∧
      LinearBall χ ψ (5 / 4) ∧ ∀ x, ψ x ≤ 4 := by
  classical
  let ψ : N → ℝ := fun x ↦ if x ∈ χ.source then levelFun (‖χ x‖ ^ 2) else 4
  have hsrc {x : N} (hx : x ∈ χ.source) : ψ x = levelFun (‖χ x‖ ^ 2) := ite_eq_left hx
  have hnsrc {x : N} (hx : x ∉ χ.source) : ψ x = 4 := ite_eq_right hx
  have hB : closedBall (0 : V) 2 ⊆ χ.target := (closedBall_subset_ball hR).trans ht
  have hC : IsCompact (χ.symm '' closedBall 0 2) :=
    (isCompact_closedBall (0 : V) 2).image_of_continuousOn (χ.continuousOn_symm.mono hB)
  have hψC {x : N} (hx : x ∉ χ.symm '' closedBall 0 2) : ψ x = 4 := by
    by_cases h1 : x ∈ χ.source
    · rw [hsrc h1]
      refine levelFun_of_ge ?_
      by_contra! h2
      refine hx ⟨χ x, mem_closedBall_zero_iff.2 ?_, χ.left_inv h1⟩
      nlinarith [norm_nonneg (χ x)]
    · exact hnsrc h1
  refine ⟨ψ, fun x ↦ ?_, fun g x ↦ ?_, ⟨by norm_num, hχ.smul_mem, hχ.map_smul,
    (ball_subset_ball (by linarith)).trans ht, fun x hx h1 ↦ ?_, fun x hx ↦ ?_⟩, fun x ↦ ?_⟩
  · by_cases hx : x ∈ χ.source
    · have h1 : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun x ↦ levelFun (‖χ x‖ ^ 2)) χ.source :=
        (contDiff_levelFun.comp (contDiff_norm_sq ℝ)).contMDiff.comp_contMDiffOn hχ.smooth
      exact (h1.contMDiffAt (χ.open_source.mem_nhds hx)).congr_of_eventuallyEq
        (eventually_of_mem (χ.open_source.mem_nhds hx) fun y hy ↦ hsrc hy)
    · refine (contMDiffAt_const (c := (4 : ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds ?_) fun y hy ↦ hψC hy)
      rintro ⟨v, hv, rfl⟩
      exact hx (χ.map_target (hB hv))
  · by_cases hx : x ∈ χ.source
    · rw [hsrc hx, hsrc (hχ.smul_mem g x hx), hχ.map_smul g x hx, hiso]
    · rw [hnsrc hx, hnsrc fun h1 ↦ hx ?_]
      simpa using hχ.smul_mem g⁻¹ _ h1
  · rw [hsrc hx, levelFun_of_le (by nlinarith [norm_nonneg (χ x)])]
  · by_cases h1 : x ∈ χ.source
    · rw [hsrc h1] at hx
      exact ⟨h1, (sq_le_one_iff₀ (norm_nonneg _)).1 (le_one_of_levelFun hx)⟩
    · rw [hnsrc h1] at hx
      norm_num at hx
  · by_cases h1 : x ∈ χ.source
    · exact hsrc h1 ▸ levelFun_le _
    · exact (hnsrc h1).le

/-! ### The topology of the complement -/

/-- A sphere without one point is contractible. -/
theorem contractibleSpace_sphere_ne {X : Type} [TopologicalSpace X] {n : ℕ}
    (e : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (p : X) :
    ContractibleSpace {x : X // x ≠ p} := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let s := stereographic' n (e p)
  have h1 : ContractibleSpace s.target := by
    rw [stereographic'_target]
    exact (Homeomorph.Set.univ _).contractibleSpace
  have h2 : ContractibleSpace s.source := s.toHomeomorphSourceTarget.contractibleSpace
  exact (e.subtype (q := fun y ↦ y ∈ s.source) fun x ↦ by
    simp [s, stereographic'_source]).contractibleSpace

omit [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N] in
/-- **The complement of an open linear ball in a sphere is contractible**: it is a retract of the
complement of the centre. -/
theorem contractibleSpace_complement {ψ : N → ℝ} {r : ℝ} (h : LinearBall χ ψ r)
    (hψ : Continuous ψ) (hψ4 : ∀ x, ψ x ≤ 4) {n : ℕ}
    (e : N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ContractibleSpace {x : N // 1 ≤ ψ x} := by
  obtain ⟨i, ρ, hρ, -, -⟩ := exists_strip_retraction h hψ (b := 4) (by norm_num)
    (fun x ↦ 1 ≤ ψ x) fun x ↦ ⟨fun h1 ↦ ⟨h1, hψ4 x⟩, fun h1 ↦ h1.1⟩
  have h1 := contractibleSpace_sphere_ne e (χ.symm 0)
  let a : {x : {x : N // ψ x ≤ 4} // x.1 ≠ χ.symm 0} ≃ₜ {x : N // x ≠ χ.symm 0} :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hψ4 _⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h2 := a.contractibleSpace
  refine (contractible_iff_id_nullhomotopic _).2 ?_
  obtain ⟨y, hy⟩ := id_nullhomotopic {x : {x : N // ψ x ≤ 4} // x.1 ≠ χ.symm 0}
  refine ⟨ρ y, ?_⟩
  have h3 := ((ContinuousMap.Homotopic.refl ρ).comp hy).comp (ContinuousMap.Homotopic.refl i)
  rwa [show (ρ.comp (ContinuousMap.id _)).comp i = ContinuousMap.id _ from
    ContinuousMap.ext hρ] at h3

omit [DistribMulAction Circle V] in
/-- The unit sphere of a Euclidean space of dimension at least `3` is simply connected. -/
theorem simplyConnectedSpace_unitSphere [FiniteDimensional ℝ V] (h3 : 3 ≤ finrank ℝ V) :
    SimplyConnectedSpace (sphere (0 : V) 1) := by
  have := simplyConnectedSpace_sphere_of_three_le h3
  let L := (stdOrthonormalBasis ℝ V).repr
  exact (L.toHomeomorph.subtype (p := fun v ↦ v ∈ sphere (0 : V) 1)
    (q := fun v ↦ v ∈ sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ V))) 1) fun v ↦ by
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
      exact (L.norm_map v).symm ▸ Iff.rfl).toHomotopyEquiv.simplyConnectedSpace

omit [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N] in
/-- The boundary of a linear ball of dimension at least `3` is simply connected. -/
theorem simplyConnectedSpace_level [FiniteDimensional ℝ V] (h3 : 3 ≤ finrank ℝ V) {ψ : N → ℝ}
    {r : ℝ} (h : LinearBall χ ψ r) : SimplyConnectedSpace {x : N // ψ x = 1} := by
  have h1 {v : V} (hv : v ∈ sphere (0 : V) 1) : ‖v‖ < r := by
    rw [mem_sphere_zero_iff_norm.1 hv]
    exact h.one_lt
  obtain ⟨e, -⟩ := h.exists_homeomorph (id : N → N) .id (sphere 0 1) (fun v hv ↦ h1 hv)
    {x | ψ x = 1} (fun x hx ↦ ⟨(h.norm_eq_one hx).1, mem_sphere_zero_iff_norm.2
      (h.norm_eq_one hx).2⟩) fun v hv ↦ ⟨χ.symm v, by
        rw [mem_ofPred, h.value_symm (h1 hv), mem_sphere_zero_iff_norm.1 hv, one_pow], rfl⟩
  have := simplyConnectedSpace_unitSphere h3
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-! ### Twisted spheres -/

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- **A twisted sphere as fixed point set.** The fixed point set is the union of two smoothly
embedded disks `d₀` and `d₁` that meet exactly in their boundary spheres. -/
structure IsTwistedSphere (J : ModelWithCorners ℝ E H) (Ω₀ Ω₁ : Set U) (d₀ d₁ : U → N) : Prop where
  fst : FixedCell J Ω₀ d₀
  snd : FixedCell J Ω₁ d₁
  cover : ∀ x : N, (∀ g : Circle, g • x = x) → x ∈ d₀ '' closedBall 0 1 ∪ d₁ '' closedBall 0 1
  fst_mem_iff : ∀ y ∈ closedBall (0 : U) 1, d₀ y ∈ d₁ '' closedBall 0 1 ↔ ‖y‖ = 1
  snd_mem_iff : ∀ y ∈ closedBall (0 : U) 1, d₁ y ∈ d₀ '' closedBall 0 1 ↔ ‖y‖ = 1

namespace IsTwistedSphere

variable {Ω₀ Ω₁ : Set U} {d₀ d₁ : U → N} (h : IsTwistedSphere J Ω₀ Ω₁ d₀ d₁)

include h

omit [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N] in
theorem symm : IsTwistedSphere J Ω₁ Ω₀ d₁ d₀ :=
  ⟨h.snd, h.fst, fun x hx ↦ (h.cover x hx).symm, h.snd_mem_iff, h.fst_mem_iff⟩

variable [FiniteDimensional ℝ U]

omit [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ N] in
/-- The first disk contains all fixed points near its centre. -/
theorem eventually_mem : ∀ᶠ x in 𝓝 (d₀ 0), (∀ g : Circle, g • x = x) →
    x ∈ d₀ '' closedBall 0 1 := by
  have hc : IsCompact (d₁ '' closedBall 0 1) :=
    (isCompact_closedBall (0 : U) 1).image_of_continuousOn
      (h.snd.smooth_map.continuousOn.mono h.snd.subset)
  have h0 : d₀ 0 ∉ d₁ '' closedBall 0 1 := by
    rw [h.fst_mem_iff 0 (mem_closedBall_self zero_le_one), norm_zero]
    exact zero_ne_one
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds h0] with x hx hxg
  exact (h.cover x hxg).resolve_right hx

omit [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ N] [T2Space N]
  [FiniteDimensional ℝ U] in
/-- **The fixed point set in the complement of a linear ball** about the first disk is the second
disk. -/
theorem fixedDisk [SMulCommClass Circle ℝ V] {p : N} (hχ : IsOrthogonalChart J χ p) {ψ : N → ℝ}
    {r : ℝ} (hψ : ContMDiff J 𝓘(ℝ, ℝ) ∞ ψ) (hψG : ∀ (g : Circle) x, ψ (g • x) = ψ x)
    (hψχ : LinearBall χ ψ r) {L : U →ₗᵢ[ℝ] V} (hL : range L = fixedSubspace V)
    (hd : ∀ y ∈ closedBall (0 : U) 1, d₀ y ∈ χ.source ∧ χ (d₀ y) = L y) :
    FixedDisk J (fun x ↦ 2 - ψ x) Ω₁ d₁ := by
  have hψd {y : U} (hy : y ∈ closedBall (0 : U) 1) : ψ (d₀ y) = ‖y‖ ^ 2 := by
    obtain ⟨h1, h2⟩ := hd y hy
    rw [hψχ.value _ h1, h2, L.norm_map]
    rw [h2, L.norm_map]
    exact (mem_closedBall_zero_iff.1 hy).trans_lt hψχ.one_lt
  refine ⟨contMDiff_const.sub hψ, fun g x ↦ by rw [hψG], fun x hx hc ↦ ?_, h.snd.isOpen,
    h.snd.subset, h.snd.smooth_map, h.snd.injOn, h.snd.immersive, fun x ↦ ⟨fun ⟨hx, h1⟩ ↦ ?_, ?_⟩⟩
  · refine hψχ.not_isCriticalPointAt hχ.smooth_symm hψ (x := x) (by linarith)
      (hc.of_eventuallyEq_affine (a := 2) (b := -1)
        ((contMDiff_const.sub hψ).mdifferentiable (by simp) x) (.of_forall fun y ↦ ?_))
    ring
  · rcases h.cover x hx with ⟨y, hy, rfl⟩ | h2
    · rw [h.fst_mem_iff y hy]
      rw [hψd hy] at h1
      refine le_antisymm (mem_closedBall_zero_iff.1 hy) ?_
      nlinarith [norm_nonneg y]
    · exact h2
  · rintro ⟨y, hy, rfl⟩
    refine ⟨h.snd.fixed y hy, ?_⟩
    by_contra! h1
    obtain ⟨h2, h3⟩ := hψχ.lt_iff.1 (show ψ (d₁ y) < 1 by linarith)
    have h4 : χ (d₁ y) ∈ fixedSubspace V := (hχ.fixed_iff h2).2 (h.snd.fixed y hy)
    obtain ⟨z, hz⟩ : χ (d₁ y) ∈ range L := hL ▸ h4
    have hz1 : ‖z‖ < 1 := by rwa [← L.norm_map, hz]
    have hzB : z ∈ closedBall (0 : U) 1 := mem_closedBall_zero_iff.2 hz1.le
    have h5 : d₀ z = d₁ y := χ.injOn (hd z hzB).1 h2 ((hd z hzB).2.trans hz)
    exact hz1.ne ((h.fst_mem_iff z hzB).1 ⟨y, hy, h5.symm⟩)

variable [CompactSpace N] [ContMDiffSMul (𝓡 1) J ∞ Circle N]

/-- **Two linear balls.** Let the circle act smoothly, semifreely and not trivially on a manifold
that is homeomorphic to `Sⁿ`, `n ≥ 7`, with a twisted sphere as fixed point set. There are two
orthogonal charts `χ₀` and `χ₁` such that the closed unit ball in `χ₁` is the complement of the open
unit ball in `χ₀`; the image of `χ₀` contains the ball of the prescribed radius `R`. The dimension
of the fixed subspaces is that of the disks. -/
theorem exists_two_charts (h7 : 7 ≤ finrank ℝ E)
    (hsemi : ∀ x : N, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    (hne : ∃ (g : Circle) (x : N), g • x ≠ x) {n : ℕ}
    (eS : N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hn : 1 ≤ n) {R : ℝ} (hR : 2 < R) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (_ : DistribMulAction Circle V) (_ : SMulCommClass Circle ℝ V)
      (_ : ContinuousSMul Circle V) (W : Type) (_ : NormedAddCommGroup W)
      (_ : InnerProductSpace ℝ W) (_ : FiniteDimensional ℝ W) (_ : DistribMulAction Circle W)
      (_ : SMulCommClass Circle ℝ W) (_ : ContinuousSMul Circle W),
      (finrank ℝ V = finrank ℝ E ∧ finrank ℝ (fixedSubspace V) = finrank ℝ U ∧
        ∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) ∧
      (finrank ℝ W = finrank ℝ E ∧ finrank ℝ (fixedSubspace W) = finrank ℝ U ∧
        ∀ (g : Circle) (v : W), ‖g • v‖ = ‖v‖) ∧
      ∃ (χ₀ : OpenPartialHomeomorph N V) (χ₁ : OpenPartialHomeomorph N W) (p₁ : N),
        IsOrthogonalChart J χ₀ (d₀ 0) ∧ IsOrthogonalChart J χ₁ p₁ ∧ ball 0 R ⊆ χ₀.target ∧
        closedBall 0 1 ⊆ χ₁.target ∧
        ∀ x, (x ∈ χ₁.source ∧ ‖χ₁ x‖ ≤ 1) ↔ ¬ (x ∈ χ₀.source ∧ ‖χ₀ x‖ < 1) := by
  obtain ⟨V, _, _, _, _, _, _, hdim, hiso, L, χ, hL, hχ, hχt, hχd⟩ :=
    h.fst.exists_linear_chart h.eventually_mem R
  obtain ⟨ψ, hψ, hψG, hψχ, hψ4⟩ := exists_linearBall hχ hiso hR hχt
  have hdisk := h.fixedDisk hχ hψ hψG hψχ hL hχd
  have hK (x : N) : 2 - ψ x ≤ 1 ↔ 1 ≤ ψ x := by constructor <;> intro <;> linarith
  have hK1 (x : N) : 2 - ψ x = 1 ↔ ψ x = 1 := by constructor <;> intro <;> linarith
  have : PreconnectedSpace N := by
    have : Fact (1 < finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := ⟨by simp; omega⟩
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere (by
        rw [← finrank_eq_rank]; exact_mod_cast this.out) 0 zero_le_one)
    exact eS.symm.surjective.denseRange.preconnectedSpace eS.symm.continuous
  have hC : ContractibleSpace {x // 2 - ψ x ≤ 1} := by
    have := contractibleSpace_complement hψχ hψ.continuous hψ4 eS
    exact ((Homeomorph.refl N).subtype (q := fun x ↦ 1 ≤ ψ x) hK).contractibleSpace
  have hS1 : SimplyConnectedSpace {x // 2 - ψ x = 1} := by
    have := simplyConnectedSpace_level (by omega) hψχ
    exact ((Homeomorph.refl N).subtype
      (q := fun x ↦ ψ x = 1) hK1).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨W, _, _, _, _, _, _, hdimW, hisoW, e, he, hes, hKe, het, hen, heG⟩ :=
    hdisk.exists_linearization h7 hsemi hne
      (isClosed_le (continuous_const.sub hψ.continuous) continuous_const).isCompact hC hS1
  have hmem (x : N) : (x ∈ e.source ∧ ‖e x‖ ≤ 1) ↔ ¬ (x ∈ χ.source ∧ ‖χ x‖ < 1) := by
    rw [← hψχ.lt_iff, not_lt, ← hK]
    exact ⟨fun h1 ↦ (hen x h1.1).1 h1.2, fun h1 ↦ ⟨hKe h1, (hen x (hKe h1)).2 h1⟩⟩
  have h0t : (0 : W) ∈ e.target := het (mem_closedBall_self zero_le_one)
  have hχ₁ : IsOrthogonalChart J e (e.symm 0) :=
    ⟨e.map_target h0t, e.right_inv h0t, he, hes, fun g x hx ↦ (heG g x hx).1,
      fun g x hx ↦ (heG g x hx).2⟩
  -- The dimension of the fixed subspace is found at the centre of the second disk.
  have hc0 : d₁ 0 ∈ e.source := hKe ((hdisk.mem_iff _).2
    ⟨0, mem_closedBall_self zero_le_one, rfl⟩).2
  have hcf := (hχ₁.fixed_iff hc0).2 (h.snd.fixed 0 (mem_closedBall_self zero_le_one))
  let c : W := e (d₁ 0)
  let e' : OpenPartialHomeomorph N W := e.transHomeomorph (Homeomorph.subRight c)
  have he' : IsOrthogonalChart J e' (d₁ 0) :=
    { mem_source := hc0
      map_eq := sub_self _
      smooth := (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn he
      smooth_symm := hes.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
        fun v hv ↦ hv
      smul_mem := fun g x hx ↦ (heG g x hx).1
      map_smul := fun g x hx ↦ by
        change e (g • x) - c = g • (e x - c)
        rw [(heG g x hx).2, smul_sub, hcf g] }
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨hdim, ?_, hiso⟩, ⟨hdimW, ?_, hisoW⟩, χ, e, e.symm 0, hχ, hχ₁, hχt, het, hmem⟩
  · exact (h.fst.exists_fixed_inverse h.eventually_mem hχ (fun _ ↦ rfl) rfl).2.2.1.symm
  · exact (h.snd.exists_fixed_inverse h.symm.eventually_mem he' (fun _ ↦ rfl) rfl).2.2.1.symm

end IsTwistedSphere

end TopComb.SemifreeSpheres
