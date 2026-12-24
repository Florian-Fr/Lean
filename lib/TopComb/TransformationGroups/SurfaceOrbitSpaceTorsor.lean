module

public import TopComb.TransformationGroups.FixedPrincipalOrbits
public import TopComb.TransformationGroups.SurfaceOrbitSpaceRotation

@[expose] public section

/-!
# Principal bundles with prescribed monodromy at an exceptional orbit

Let the isotropy group of a point `x` act on the slice as the rotations of order `k`
(`TopComb.IsRotationChart`), and let the point `G(x)` of `M/G` be a singularity of index one of a
function to the circle (`TopComb.Surface.IsWindingAt`).

* `TopComb.IsRotationChart.isPrincipalOrbit`: for trivial rotations the orbit is principal.
* `TopComb.IsRotationChart.exists_tube_at`: product neighbourhoods of the points of the orbit.
* `TopComb.IsRotationChart.exists_isTorsorData`: for every element `a₀` of an abelian group `A` with
  `k a₀ = 0` there is a principal `A`-bundle over `M` which is trivial along the other orbits and
  has the monodromy `± a₀` along the rotation of the slice by `2 π / k`. It is the bundle of
  logarithms of the function on `M/G`.
-/

noncomputable section

open Set Filter Topology MulAction Function Module

namespace TopComb

open Cech
open Complex (I)

section General

/-- A punctured disk is connected. -/
theorem isConnected_ball_diff_singleton {ε : ℝ} (hε : 0 < ε) :
    IsConnected (Metric.ball (0 : ℂ) ε \ {0}) := by
  have h1 : IsConnected ({0}ᶜ : Set ℂ) := isConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) 0
  let e := OpenPartialHomeomorph.univBall (0 : ℂ) ε
  have h2 : e '' {0}ᶜ = Metric.ball (0 : ℂ) ε \ {0} := by
    have h3 : e 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
    have h4 : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
    have h5 : e.target = Metric.ball 0 ε := OpenPartialHomeomorph.univBall_target _ hε
    rw [← h5]
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨e.map_source (h4 ▸ mem_univ w), fun h => hw (e.injOn (h4 ▸ mem_univ w)
        (h4 ▸ mem_univ 0) (h.trans h3.symm))⟩
    · rintro ⟨hv, hv0⟩
      refine ⟨e.symm v, fun h => hv0 ?_, e.right_inv hv⟩
      rw [mem_singleton_iff, ← e.right_inv hv, mem_singleton_iff.1 h, h3]
  rw [← h2]
  exact h1.image e (OpenPartialHomeomorph.continuous_univBall 0 ε).continuousOn

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Type*} [TopologicalSpace M]
  [MulAction G M] [ContinuousSMul G M] {x : M} {k : ℕ} {r : stabilizer G x →* Circle} {η : ℂ → M}

omit [TopologicalSpace G] [ContinuousSMul G M] in
/-- Only the centre of a rotation chart lies on the orbit `G(x)`. -/
theorem IsRotationChart.mk_eq_iff (h : IsRotationChart G x k r η) (v : ℂ) :
    Quotient.mk (orbitRel G M) (η v) = Quotient.mk _ x ↔ v = 0 := by
  constructor
  · intro hv
    rw [← h.apply_zero] at hv
    obtain ⟨g, hg⟩ := h.exists_of_mk_eq v 0 hv
    rw [hg, mul_zero]
  · rintro rfl
    rw [h.apply_zero]

omit [TopologicalSpace G] [ContinuousSMul G M] in
/-- If the isotropy group of `x` acts trivially on the slice, then `G(x)` is a principal orbit. -/
theorem IsRotationChart.isPrincipalOrbit [ContinuousConstSMul G M]
    (h : IsRotationChart G x k r η) (hr : ∀ g, r g = 1)
    (hd : Dense {y : M | IsPrincipalOrbit G y}) :
    IsPrincipalOrbit G x := by
  have hq := (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := M))
  obtain ⟨y, ⟨v, hv⟩, hy⟩ := hd.inter_open_nonempty _
    (h.isOpenMap.isOpen_range.preimage hq.continuous) ⟨x, 0, by simp only [h.apply_zero]⟩
  obtain ⟨g, hg⟩ : ∃ g : G, g • y = η v := Quotient.exact hv
  have h1 : IsPrincipalOrbit G (η v) := hg ▸ (isPrincipalOrbit_smul_iff g).2 hy
  have h2 : stabilizer G (η v) = stabilizer G x := le_antisymm (h.mem_stabilizer v) fun g hg => by
    have h3 := h.smul ⟨g, hg⟩ v
    rw [hr, Circle.coe_one, one_mul] at h3
    exact h3.symm
  rwa [IsPrincipalOrbit, h2] at h1

/-- **Tubes with a rotation chart as fibre**, at every point of the orbit. -/
theorem IsRotationChart.exists_tube_at (h : IsRotationChart G x k r η) {y : M}
    (hy : Quotient.mk (orbitRel G M) y = Quotient.mk _ x) :
    ∃ (c : ℕ) (T : EuclideanSpace ℝ (Fin c) × ℂ → M), IsOpenEmbedding T ∧ T (0, 0) = y ∧
      ∀ u v, Quotient.mk (orbitRel G M) (T (u, v)) = Quotient.mk _ (η v) := by
  obtain ⟨g, rfl⟩ : ∃ g : G, g • x = y := Quotient.exact hy
  obtain ⟨c, τ, hτ0, hτ⟩ := h.exists_tube
  refine ⟨c, fun p => (g * (τ 0)⁻¹) • τ p.1 • η p.2,
    (Homeomorph.smul (g * (τ 0)⁻¹)).isOpenEmbedding.comp hτ, ?_, fun u v => ?_⟩
  · change (g * (τ 0)⁻¹) • τ 0 • η 0 = g • x
    rw [h.apply_zero, mul_smul, inv_smul_smul]
  · exact Quotient.sound ⟨(g * (τ 0)⁻¹) * τ u, mul_smul _ _ _⟩

/-- An orbit with a rotation chart does not locally separate `M`. -/
theorem IsRotationChart.exists_isConnected_diff [LocallyConnectedSpace M]
    [T1Space (orbitRel.Quotient G M)] (h : IsRotationChart G x k r η) (y : M) {N : Set M}
    (hN : N ∈ 𝓝 y) : ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ N ∧
      IsConnected (V ∩ {z | Quotient.mk (orbitRel G M) z ≠ Quotient.mk _ x}) := by
  by_cases hy : Quotient.mk (orbitRel G M) y = Quotient.mk _ x
  · obtain ⟨c, T, hT, hT0, hTη⟩ := h.exists_tube_at hy
    have h1 : T ⁻¹' N ∈ 𝓝 (0, 0) := hT.continuous.continuousAt.preimage_mem_nhds (hT0 ▸ hN)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
    rw [← ball_prod_same] at h2
    refine ⟨T '' (Metric.ball 0 ε ×ˢ Metric.ball 0 ε), hT.isOpenMap _
      (Metric.isOpen_ball.prod Metric.isOpen_ball), ⟨(0, 0), ⟨Metric.mem_ball_self hε,
        Metric.mem_ball_self hε⟩, hT0⟩, image_subset_iff.2 h2, ?_⟩
    have h3 : T '' (Metric.ball 0 ε ×ˢ Metric.ball 0 ε) ∩
        {z | Quotient.mk (orbitRel G M) z ≠ Quotient.mk _ x} =
          T '' (Metric.ball 0 ε ×ˢ (Metric.ball 0 ε \ {0})) := by
      ext z
      constructor
      · rintro ⟨⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hz⟩
        exact ⟨(u, v), ⟨hu, hv, fun h0 => hz ((hTη u v).trans ((h.mk_eq_iff v).2 h0))⟩, rfl⟩
      · rintro ⟨⟨u, v⟩, ⟨hu, hv, h0⟩, rfl⟩
        exact ⟨⟨(u, v), ⟨hu, hv⟩, rfl⟩, fun hz => h0 ((h.mk_eq_iff v).1 ((hTη u v).symm.trans hz))⟩
    rw [h3]
    exact ((Metric.isConnected_ball hε).prod (isConnected_ball_diff_singleton hε)).image T
      hT.continuous.continuousOn
  · have h1 : IsOpen {z | Quotient.mk (orbitRel G M) z ≠ Quotient.mk _ x} :=
      isOpen_ne.preimage continuous_quotient_mk'
    obtain ⟨V, hVN, hV, hyV, hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
      ‹_› y _ (inter_mem hN (h1.mem_nhds hy))
    exact ⟨V, hV, hyV, hVN.trans inter_subset_left,
      by rwa [inter_eq_left.2 (hVN.trans inter_subset_right)]⟩

/-- **Principal bundles with prescribed monodromy at an exceptional orbit.** Let the
isotropy group of a point `x` act on the slice as the rotations of order `k`, and let the point
`G(x)` of `M/G` be a singularity of index one of a function to the circle. For an element `a₀` of
the abelian group `A` with `k a₀ = 0` there is a principal `A`-bundle over `M` which is trivial
along the orbits other than `G(x)`, and whose monodromy along the rotation by `2 π / k` of the slice
is `± a₀`. -/
theorem IsRotationChart.exists_isTorsorData [LocallyConnectedSpace M]
    [T2Space (orbitRel.Quotient G M)] (h : IsRotationChart G x k r η)
    {w : orbitRel.Quotient G M → Circle} (hw : Surface.IsWindingAt w (Quotient.mk _ x))
    {A : Type*} [AddCommGroup A] {a₀ : A} (ha₀ : k • a₀ = 0) :
    ∃ t : M → M → A, IsTorsorData univ t ∧
      (∃ δ : ℤ, δ.natAbs = 1 ∧ ∀ g : ℝ → G, Continuous g → ∀ n : ℝ → A,
        IsTorsorSection univ (fun s s' => t (g s • η (Complex.exp (s * (2 * Real.pi * I / k))))
          (g s' • η (Complex.exp (s' * (2 * Real.pi * I / k))))) n → n 1 = n 0 - δ • a₀) ∧
      ∀ γ : ℝ → M, Continuous γ → (∀ s, Quotient.mk (orbitRel G M) (γ s) = Quotient.mk _ (γ 0)) →
        Quotient.mk (orbitRel G M) (γ 0) ≠ Quotient.mk _ x → ∀ n : ℝ → A,
          IsTorsorSection univ (fun s s' => t (γ s) (γ s')) n → n 1 = n 0 := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let π : M → orbitRel.Quotient G M := Quotient.mk _
  have hπ : Continuous π := continuous_quotient_mk'
  choose l₀ hl₀ using fun q => Circle.exp_surjective (w q)
  let W : M → Circle := w ∘ π
  let l : M → ℝ := l₀ ∘ π
  have hl : ∀ y, Circle.exp (l y) = W y := fun y => hl₀ _
  let U : Set M := {z | π z ≠ π x}
  have hU : IsOpen U := isOpen_ne.preimage hπ
  have hW : ContinuousOn W U := hw.continuousOn.comp hπ.continuousOn fun z hz => hz
  obtain ⟨h₀, hh₀⟩ := h.exists_eq
  have hη : Continuous fun v => π (η v) := hπ.comp h.continuous
  obtain ⟨F, δ, hFc, hFψ, hF⟩ := exists_log_of_rotation (ψ := fun v => w (π (η v))) (k := k)
    (hw.continuousOn.comp hη.continuousOn fun v hv hv' => hv ((h.mk_eq_iff v).1 hv'))
    fun v => by
      rw [← hh₀, h.smul]
      exact congrArg w (Quotient.sound ⟨(h₀ : G), rfl⟩)
  have hδ := natAbs_eq_one_of_isWindingAt hw hη h.isOpenMap (by rw [h.apply_zero]) h.ne_zero
    (fun v v' hv => by
      obtain ⟨g, hg⟩ := h.exists_of_mk_eq v v' hv
      obtain ⟨j, hj⟩ := h.exists_zpow g
      exact ⟨j, by rw [hg, hj]⟩) hFc hFψ hF
  obtain ⟨t, ht, htl⟩ := exists_isTorsorData_isLogSection (a₀ := a₀) hl hU
    (fun y N hN => h.exists_isConnected_diff y hN) hW fun y hy => by
      obtain ⟨c, T, hT, hT0, hTη⟩ := h.exists_tube_at (not_not.1 hy)
      have hTψ : ∀ u v, W (T (u, v)) = w (π (η v)) := fun u v => congrArg w (hTη u v)
      obtain ⟨m, hm⟩ := exists_isLogSection_of_branched hl hT hTψ h.ne_zero ha₀ hFc hFψ hF
      refine ⟨m, range T, hT.isOpen_range, ⟨_, hT0⟩, ?_⟩
      rintro _ ⟨⟨⟨u, v⟩, rfl⟩, hz⟩
      exact hm u v fun h0 => hz ((hTη u v).trans ((h.mk_eq_iff v).2 h0))
  -- sections along paths with a logarithm
  have hsec : ∀ {γ : ℝ → M} (_ : Continuous γ) (_ : ∀ s, γ s ∈ U) {L : ℝ → ℝ} (_ : Continuous L)
      (_ : ∀ s, Circle.exp (L s) = W (γ s)) {n : ℝ → A}
      (_ : IsTorsorSection univ (fun s s' => t (γ s) (γ s')) n),
      n 1 + turns a₀ (L 1 - l (γ 1)) = n 0 + turns a₀ (L 0 - l (γ 0)) := by
    intro γ hγ hγU L hL hLW n hn
    have h1 : IsLocallyConstant fun s => n s + turns a₀ (L s - l (γ s)) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
        eventually_add_turns_eq hl hγ hL hLW (htl _ (hγU s)) (hn s (mem_univ s))
    exact h1.apply_eq_of_preconnectedSpace 1 0
  refine ⟨t, ht, ⟨δ, hδ, fun g hg n hn => ?_⟩, fun γ hγ hγ0 hne n hn => ?_⟩
  · set c : ℂ := 2 * Real.pi * I / k with hc
    let γ : ℝ → M := fun s => g s • η (Complex.exp (s * c))
    have hγπ : ∀ s, π (γ s) = π (η (Complex.exp (s * c))) := fun s =>
      Quotient.sound ⟨g s, rfl⟩
    have h1 := hsec (γ := γ) (L := fun s => F (s * c))
      (hg.smul (h.continuous.comp (by fun_prop)))
      (fun s h0 => Complex.exp_ne_zero _ ((h.mk_eq_iff _).1 ((hγπ s).symm.trans h0)))
      (by fun_prop) (fun s => by
        rw [hFψ]
        exact congrArg w (hγπ s).symm) hn
    have h2 : π (γ 1) = π (γ 0) := by
      rw [hγπ, hγπ, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        ← hh₀, ← mul_one (r h₀ : ℂ), h.smul]
      exact Quotient.sound ⟨(h₀ : G), rfl⟩
    have h3 : F ((1 : ℝ) * c) = F ((0 : ℝ) * c) + δ * (2 * Real.pi) := by
      have h4 := hF 1 ((0 : ℝ) * c)
      simpa using h4
    have h5 : l (γ 1) = l (γ 0) := congrArg l₀ h2
    have h6 : F ((1 : ℝ) * c) - l (γ 1) = (F ((0 : ℝ) * c) - l (γ 0)) + δ * (2 * Real.pi) := by
      rw [h3, h5]
      ring
    rw [h6, turns_add, turns_int_mul] at h1
    · rw [eq_sub_iff_add_eq, ← add_right_cancel_iff (a := turns a₀ (F ((0 : ℝ) * c) - l (γ 0))),
        ← h1]
      abel
    · rw [Circle.exp_sub, hl, hFψ]
      exact div_eq_one.2 (congrArg w (hγπ 0).symm)
    · exact Circle.exp_eq_one.2 ⟨_, rfl⟩
  · have h1 := hsec (γ := γ) (L := fun _ => l (γ 0)) hγ (fun s => (hγ0 s).trans_ne hne)
      continuous_const (fun s => by rw [hl]; exact congrArg w (hγ0 s).symm) hn
    have h2 : l (γ 1) = l (γ 0) := congrArg l₀ (hγ0 1)
    simpa [h2] using h1

end General

end TopComb
