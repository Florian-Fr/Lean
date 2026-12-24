module

public import TopComb.TransformationGroups.EquivariantTubularNeighborhood.TubularNeighborhood
public import TopComb.TransformationGroups.SmoothApproximation.EquivariantAverage
public import TopComb.TransformationGroups.SmoothApproximation.EquivariantEmbedding

/-!
# Equivariant smooth approximation near a compact set

Let the compact Lie group `G` act smoothly on the manifolds `M` and `N` and let `φ : M → N` be an
equivariant map. The degree of approximation is prescribed by an open set `Ω ⊆ M × N` that contains
the graph of `φ`; for a metric on `N` and a function `ε > 0` on `M` it is the set of the pairs
`(x, y)` with `dist(y, φ(x)) < ε(x)`.

* `IsHomotopyWithin`: equivariant homotopies `H : [0, 1] × M → N` from `φ` to `ψ`, constant on `A`,
  all of whose stages have their graph in `Ω`;
* `exists_invariant_retraction`: the equivariant smooth retraction onto a `G`-manifold that is
  embedded in an orthogonal representation;
* `exists_homotopyWithin_near_compact`: a homotopy from `φ` to a map that is smooth on a
  neighbourhood of a compact invariant set `K`. It is constant on a closed invariant set `A` on
  which `φ` is smooth, and outside a closed subset of a given neighbourhood of `K` (G. E. Bredon,
  *Introduction to Compact Transformation Groups*, Academic Press, 1972, pp. 317–318).

For the last result, `φ` maps a compact neighbourhood `C` of `K` into an open invariant set `U ⊆ N`
with an equivariant embedding `θ` in a representation `ℝᵐ`, with a retraction `r : W → U`. There is
a number `δ > 0` such that the points `y ∈ ℝᵐ` with `|y - θ(φ(x))| < δ`, `x ∈ C`, lie in `W` and
satisfy `(x, r(y)) ∈ Ω`. The composite `θ ∘ φ` has a smooth equivariant approximation `μ` with
distance less than `δ`, and the homotopy is `r(θ(φ(x)) + t χ(x) (μ(x) - θ(φ(x))))` for a smooth
invariant function `χ` that is `1` near `K` and has its support in the interior of `C`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Filter TauCeti TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb

section Homotopy

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **Small equivariant homotopies.** The map `H : [0, 1] × M → N` is an equivariant homotopy from
`φ` to `ψ`, it is constant on the subset `A`, and every stage `H_t` has its graph in the set
`Ω ⊆ M × N`. -/
structure IsHomotopyWithin (G : Type*) [SMul G M] [SMul G N] (Ω : Set (M × N)) (A : Set M)
    (φ ψ : M → N) (H : unitInterval × M → N) : Prop where
  /-- The homotopy is continuous. -/
  continuous : Continuous H
  /-- The homotopy starts at `φ`. -/
  apply_zero : ∀ x, H (0, x) = φ x
  /-- The homotopy ends at `ψ`. -/
  apply_one : ∀ x, H (1, x) = ψ x
  /-- The stages of the homotopy are equivariant. -/
  equivariant : ∀ (g : G) t x, H (t, g • x) = g • H (t, x)
  /-- The stages have their graph in `Ω`. -/
  mem : ∀ t x, (x, H (t, x)) ∈ Ω
  /-- The homotopy is constant on `A`. -/
  eq_of_mem : ∀ t, ∀ x ∈ A, H (t, x) = φ x

namespace IsHomotopyWithin

variable {G : Type*} [SMul G M] [SMul G N] {Ω : Set (M × N)} {A B : Set M} {φ ψ ψ' : M → N}
  {H H' : unitInterval × M → N}

/-- The end of a small homotopy is a continuous map. -/
theorem continuous_right (h : IsHomotopyWithin G Ω A φ ψ H) : Continuous ψ :=
  (h.continuous.comp (continuous_const.prodMk continuous_id)).congr h.apply_one

/-- The end of a small equivariant homotopy is equivariant. -/
theorem smul_right (h : IsHomotopyWithin G Ω A φ ψ H) (g : G) (x : M) : ψ (g • x) = g • ψ x := by
  rw [← h.apply_one, h.equivariant, h.apply_one]

/-- The graph of the end lies in `Ω`. -/
theorem mem_right (h : IsHomotopyWithin G Ω A φ ψ H) (x : M) : (x, ψ x) ∈ Ω :=
  h.apply_one x ▸ h.mem 1 x

/-- The end agrees with the start on `A`. -/
theorem eqOn_right (h : IsHomotopyWithin G Ω A φ ψ H) : EqOn ψ φ A := fun x hx ↦ by
  rw [← h.apply_one, h.eq_of_mem 1 x hx]

/-- **Composite of small homotopies.** -/
theorem exists_trans (h : IsHomotopyWithin G Ω A φ ψ H) (h' : IsHomotopyWithin G Ω B ψ ψ' H')
    (hAB : A ⊆ B) (hφ : Continuous φ) : ∃ K, IsHomotopyWithin G Ω A φ ψ' K := by
  let F : (⟨φ, hφ⟩ : C(M, N)).Homotopy ⟨ψ, h.continuous_right⟩ :=
    ⟨⟨H, h.continuous⟩, h.apply_zero, h.apply_one⟩
  let F' : (⟨ψ, h.continuous_right⟩ : C(M, N)).Homotopy ⟨ψ', h'.continuous_right⟩ :=
    ⟨⟨H', h'.continuous⟩, h'.apply_zero, h'.apply_one⟩
  have key (t : unitInterval) : (∃ s : unitInterval, ∀ x, F.trans F' (t, x) = H (s, x)) ∨
      ∃ s : unitInterval, ∀ x, F.trans F' (t, x) = H' (s, x) := by
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · refine .inl ⟨⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩, fun x ↦ ?_⟩
      rw [ContinuousMap.Homotopy.trans_apply, dite_eq_left ht]
      rfl
    · refine .inr ⟨⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩,
        fun x ↦ ?_⟩
      rw [ContinuousMap.Homotopy.trans_apply, dite_eq_right ht]
      rfl
  refine ⟨F.trans F', (F.trans F').continuous, (F.trans F').apply_zero, (F.trans F').apply_one,
    fun g t x ↦ ?_, fun t x ↦ ?_, fun t x hx ↦ ?_⟩
  · obtain ⟨s, hs⟩ | ⟨s, hs⟩ := key t
    · rw [hs, hs, h.equivariant]
    · rw [hs, hs, h'.equivariant]
  · obtain ⟨s, hs⟩ | ⟨s, hs⟩ := key t
    · rw [hs]
      exact h.mem s x
    · rw [hs]
      exact h'.mem s x
  · obtain ⟨s, hs⟩ | ⟨s, hs⟩ := key t
    · rw [hs, h.eq_of_mem s x hx]
    · rw [hs, h'.eq_of_mem s x (hAB hx), h.eqOn_right hx]

end IsHomotopyWithin

end Homotopy

section Retraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  [CompactSpace G]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [MulAction G N] [ContMDiffSMul IG IN ∞ G N]

omit [FiniteDimensional ℝ E] in
include IG in
/-- **Equivariant smooth retractions.** Let the equivariant map `θ : N → ℝᵐ` to an orthogonal
representation of the compact Lie group `G` restrict to a smooth embedding of the open invariant set
`U ⊆ N`. Then `θ(U)` has an open invariant neighbourhood `W` with an equivariant smooth map
`r : W → U`, `r(θ(x)) = x` for `x ∈ U`. Outside `W` the values of `r` are arbitrary. -/
theorem exists_invariant_retraction [Nonempty N] {m : ℕ}
    {ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ} {θ : N → EuclideanSpace ℝ (Fin m)}
    (hθe : ∀ (g : G) x, θ (g • x) = orthogonalOp ρ g (θ x)) (U : Opens N)
    (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U)
    (hθ : IsSmoothEmbedding IN 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ fun x : U ↦ θ x) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin m))) (r : EuclideanSpace ℝ (Fin m) → N), IsOpen W ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) IN ∞ r W ∧
      (∀ x ∈ U, θ x ∈ W ∧ r (θ x) = x) ∧
      ∀ (g : G), ∀ y ∈ W, orthogonalOp ρ g y ∈ W ∧ r (orthogonalOp ρ g y) = g • r y := by
  classical
  let _ := orthogonalDistribMulAction ρ
  have := smulCommClass_orthogonalDistribMulAction ρ
  let _ : MulAction G U :=
    { smul := fun g x ↦ ⟨g • x, hU g x x.2⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G (x : N))
      mul_smul := fun g h x ↦ Subtype.ext (mul_smul g h (x : N)) }
  have : ContMDiffSMul IG IN ∞ G U := ⟨(ContMDiff.subtypeVal_comp_iff U _).1
    ((contMDiff_smul (I := IG) (I' := IN) (n := ∞) (G := G) (M := N)).comp
      (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)))⟩
  let f : U →[G] EuclideanSpace ℝ (Fin m) := ⟨fun x ↦ θ x, fun g x ↦ hθe g x⟩
  obtain ⟨W, hf, -, hW, r, hr, hrf, hrg⟩ := exists_equivariant_retraction IG (f := f)
    (fun g v ↦ ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary ρ g) v)
    hθ isOpen_univ (subset_univ _)
  let r' : EuclideanSpace ℝ (Fin m) → N := fun y ↦
    if h : y ∈ W then (r ⟨y, h⟩ : N) else Classical.arbitrary N
  have hr' (y : W) : r' y = r y := dite_eq_left y.2
  refine ⟨W, r', W.2, fun y hy ↦ ?_, fun x hx ↦ ⟨hf ⟨x, hx⟩, ?_⟩, fun g y hy ↦ ⟨hW g y hy, ?_⟩⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) IN ∞ (fun y : W ↦ r' y) ⟨y, hy⟩ :=
      ((contMDiff_subtype_val.comp hr).congr hr') _
    exact (contMDiffAt_subtype_iff.1 h1).contMDiffWithinAt
  · exact (hr' ⟨θ x, hf ⟨x, hx⟩⟩).trans (congrArg Subtype.val (hrf ⟨x, hx⟩))
  · exact (hr' ⟨_, hW g y hy⟩).trans ((congrArg Subtype.val (hrg g ⟨y, hy⟩)).trans
      (congrArg (g • ·) (hr' ⟨y, hy⟩).symm))

end Retraction

section Smallness

/-- **Uniform radii.** Let `P ⊆ X × V` be open and let it contain the graph of the map `f : X → V`
to a normed space. For a compact set `C` there is a `δ > 0` such that `(x, y) ∈ P` for all `x ∈ C`
and all `y` with `|y - f(x)| < δ`. -/
theorem exists_uniform_radius {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    {P : Set (X × V)} (hP : IsOpen P) {f : X → V} (hf : Continuous f) {C : Set X}
    (hC : IsCompact C) (h : ∀ x ∈ C, (x, f x) ∈ P) :
    ∃ δ > 0, ∀ x ∈ C, ∀ y, dist y (f x) < δ → (x, y) ∈ P := by
  have h1 : IsOpen ((fun p : X × V ↦ (p.1, f p.1 + p.2)) ⁻¹' P) := hP.preimage (by fun_prop)
  obtain ⟨u, v, -, hv, hCu, h0v, huv⟩ := generalized_tube_lemma hC
    (isCompact_singleton (x := (0 : V))) h1 (by
      rintro ⟨x, z⟩ ⟨hx, hz⟩
      have hz0 : z = 0 := hz
      subst hz0
      change (x, f x + 0) ∈ P
      rw [add_zero]
      exact h x hx)
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨δ, hδ, fun x hx y hy ↦ ?_⟩
  have h2 : (x, f x + (y - f x)) ∈ P := huv (mk_mem_prod (hCu hx) (hδv (by
    rwa [mem_ball_zero_iff, ← dist_eq_norm])))
  rwa [add_sub_cancel] at h2

end Smallness

section LocalStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ E HG) [IG.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  [CompactSpace G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MulAction G M] [ContMDiffSMul IG IM ∞ G M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN) [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]
  [SecondCountableTopology N] [MulAction G N] [ContMDiffSMul IG IN ∞ G N]

include IG IM IN in
/-- **Equivariant smooth approximation near a compact set** (Bredon, *Introduction to Compact
Transformation Groups*, pp. 317–318). Let `φ : M → N` be an equivariant map that is smooth on the
closed invariant set `A`, let `Ω ⊆ M × N` be an open set that contains the graph of `φ`, and let the
open invariant set `O` contain the compact invariant set `K`. There are a closed set `F ⊆ O` and an
equivariant homotopy with graph in `Ω` from `φ` to a map that is smooth on a neighbourhood of `K`;
the homotopy is constant on `A` and outside `F`. -/
theorem exists_homotopyWithin_near_compact {φ : M → N} (hφ : Continuous φ)
    (hφe : ∀ (g : G) x, φ (g • x) = g • φ x) {A : Set M} (hA : IsClosed A)
    (hAi : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) (hφA : IsSmoothOnSet IM IN A φ) {Ω : Set (M × N)}
    (hΩ : IsOpen Ω) (hφΩ : ∀ x, (x, φ x) ∈ Ω) {K O : Set M} (hK : IsCompact K)
    (hKi : ∀ (g : G), ∀ x ∈ K, g • x ∈ K) (hO : IsOpen O) (hOi : ∀ (g : G), ∀ x ∈ O, g • x ∈ O)
    (hKO : K ⊆ O) :
    ∃ (F : Set M) (ψ : M → N) (H : unitInterval × M → N), IsClosed F ∧ F ⊆ O ∧
      IsHomotopyWithin G Ω (A ∪ Fᶜ) φ ψ H ∧ ∃ V ∈ 𝓝ˢ K, ContMDiffOn IM IN ∞ ψ V := by
  classical
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨∅, φ, fun p ↦ φ p.2, isClosed_empty, empty_subset _,
      ⟨hφ.comp continuous_snd, isEmptyElim, isEmptyElim, fun _ _ ↦ isEmptyElim,
        fun _ ↦ isEmptyElim, fun _ x ↦ isEmptyElim x⟩, univ, univ_mem, fun x ↦ isEmptyElim x⟩
  have : Nonempty N := ⟨φ x₀⟩
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := IG) (I' := IM) ∞
  have : LocallyCompactSpace HM := IM.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace HM M
  obtain ⟨C, hC, hCi, hKC, hCO⟩ := exists_isCompact_invariant_nhds (G := G) hK hO hOi hKO
  -- The embedding of a neighbourhood of `φ(C)` and the retraction.
  obtain ⟨m, ρ, θ, hρ, hθ, hθe, -, U, hCU, hUi, hθU⟩ :=
    exists_equivariant_embedding_near_compact (G := G) IG IN (hC.image hφ)
      (by
        rintro g _ ⟨x, hx, rfl⟩
        exact ⟨g • x, hCi g x hx, hφe g x⟩) isOpen_univ (fun _ _ _ ↦ mem_univ _) (subset_univ _)
  obtain ⟨W, r, hW, hr, hrθ, hre⟩ := exists_invariant_retraction IG hθe U hUi hθU
  have hfc : Continuous (θ ∘ φ) := hθ.continuous.comp hφ
  have hfe (g : G) (x : M) : (θ ∘ φ) (g • x) = orthogonalOp ρ g ((θ ∘ φ) x) := by
    change θ (φ (g • x)) = _
    rw [hφe, hθe]
    rfl
  have hUC (x) (hx : x ∈ C) : φ x ∈ U := hCU (mem_image_of_mem φ hx)
  -- The number `δ`.
  let P : Set (M × EuclideanSpace ℝ (Fin m)) := {p | p.2 ∈ W ∧ (p.1, r p.2) ∈ Ω}
  have hP : IsOpen P := by
    have h1 : IsOpen {p : M × EuclideanSpace ℝ (Fin m) | p.2 ∈ W} := hW.preimage continuous_snd
    have h2 : ContinuousOn (fun p : M × EuclideanSpace ℝ (Fin m) ↦ (p.1, r p.2))
        {p | p.2 ∈ W} :=
      continuousOn_fst.prodMk (hr.continuousOn.comp continuousOn_snd fun p hp ↦ hp)
    exact h2.isOpen_inter_preimage h1 hΩ
  obtain ⟨δ, hδ, hδP⟩ := exists_uniform_radius hP hfc hC fun x hx ↦
    ⟨(hrθ _ (hUC x hx)).1, by
      change (x, r (θ (φ x))) ∈ Ω
      rw [(hrθ _ (hUC x hx)).2]
      exact hφΩ x⟩
  -- The approximation `μ` of `θ ∘ φ` and the cut-off function.
  obtain ⟨μ, hμ, hμe, hμf, hμA⟩ := exists_equivariant_contMDiff_approx IG hρ hfc hfe hA hAi
    (hφA.comp hθ) hδ
  obtain ⟨χ, hχ, hχe, hχ0, hχ1, hχC, V, hV, -, hKV, hχV⟩ :=
    exists_invariant_contMDiff_cutoff IG (IM := IM) hK.isClosed hKi isOpen_interior
      (fun g x hx ↦ smul_mem_interior hCi g hx) hKC
  let b : unitInterval × M → EuclideanSpace ℝ (Fin m) := fun p ↦
    θ (φ p.2) + ((p.1 : ℝ) * χ p.2) • (μ p.2 - θ (φ p.2))
  have hb : Continuous b := by
    have h1 := hχ.continuous
    have h2 := hμ.continuous
    have h3 := hθ.continuous
    fun_prop
  have hbP (t : unitInterval) (x : M) (hx : x ∈ C) : b (t, x) ∈ W ∧ (x, r (b (t, x))) ∈ Ω := by
    refine hδP x hx _ ?_
    have h1 : 0 ≤ (t : ℝ) * χ x := mul_nonneg t.2.1 (hχ0 x)
    have h2 : (t : ℝ) * χ x ≤ 1 :=
      (mul_le_of_le_one_left (hχ0 x) t.2.2).trans (hχ1 x)
    change dist (θ (φ x) + ((t : ℝ) * χ x) • (μ x - θ (φ x))) (θ (φ x)) < δ
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h1, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg h2).trans_lt (hμf x)
  have hb0 (t : unitInterval) (x : M) (hx : (t : ℝ) * χ x = 0 ∨ μ x = θ (φ x)) :
      b (t, x) = θ (φ x) := by
    change θ (φ x) + ((t : ℝ) * χ x) • (μ x - θ (φ x)) = _
    rcases hx with hx | hx
    · rw [hx, zero_smul, add_zero]
    · rw [hx, sub_self, smul_zero, add_zero]
  have hbe (g : G) (t : unitInterval) (x : M) : b (t, g • x) = orthogonalOp ρ g (b (t, x)) := by
    change θ (φ (g • x)) + ((t : ℝ) * χ (g • x)) • (μ (g • x) - θ (φ (g • x))) =
      orthogonalOp ρ g (θ (φ x) + ((t : ℝ) * χ x) • (μ x - θ (φ x)))
    rw [hχe, hμe, hφe, hθe, ← map_sub, ← map_smul, ← map_add]
  let H : unitInterval × M → N := fun p ↦ if p.2 ∈ interior C then r (b p) else φ p.2
  have hH1 (t : unitInterval) (x : M) (hx : x ∈ interior C) : H (t, x) = r (b (t, x)) :=
    ite_eq_left hx
  have hH2 (t : unitInterval) (x : M) (hx : (t : ℝ) * χ x = 0 ∨ μ x = θ (φ x)) :
      H (t, x) = φ x := by
    by_cases hxC : x ∈ interior C
    · rw [hH1 t x hxC, hb0 t x hx, (hrθ _ (hUC x (interior_subset hxC))).2]
    · exact ite_eq_right hxC
  have hH3 (t : unitInterval) (x : M) (hx : x ∉ tsupport χ) : H (t, x) = φ x :=
    hH2 t x (.inl (by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]))
  have hHc : Continuous H := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    by_cases hp : p.2 ∈ tsupport χ
    · have h1 : p.2 ∈ interior C := hχC hp
      have h2 : ContinuousAt (fun p ↦ r (b p)) p :=
        ((hr.contMDiffAt (hW.mem_nhds
          (hbP p.1 p.2 (interior_subset h1)).1)).continuousAt).comp hb.continuousAt
      refine h2.congr ?_
      filter_upwards [(isOpen_interior.preimage continuous_snd).mem_nhds h1] with q hq
      exact (hH1 q.1 q.2 hq).symm
    · refine (hφ.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage continuous_snd).mem_nhds hp]
        with q hq
      exact (hH3 q.1 q.2 hq).symm
  refine ⟨tsupport χ, fun x ↦ H (1, x), H, isClosed_tsupport χ,
    hχC.trans (interior_subset.trans hCO), ⟨hHc, fun x ↦ hH2 0 x (.inl ?_), fun _ ↦ rfl,
      fun g t x ↦ ?_, fun t x ↦ ?_, fun t x hx ↦ ?_⟩, V, hV.mem_nhdsSet.2 hKV, ?_⟩
  · rw [Set.Icc.coe_zero, zero_mul]
  · by_cases hx : x ∈ interior C
    · rw [hH1 t x hx, hH1 t _ (smul_mem_interior hCi g hx), hbe]
      exact (hre g _ (hbP t x (interior_subset hx)).1).2
    · have hx' : g • x ∉ interior C := fun h ↦ hx (by
        have := smul_mem_interior hCi g⁻¹ h
        rwa [inv_smul_smul] at this)
      change (if g • x ∈ interior C then _ else φ (g • x)) = g • (if x ∈ interior C then _ else φ x)
      rw [ite_eq_right hx, ite_eq_right hx', hφe]
  · by_cases hx : x ∈ interior C
    · rw [hH1 t x hx]
      exact (hbP t x (interior_subset hx)).2
    · change (x, if x ∈ interior C then _ else φ x) ∈ Ω
      rw [ite_eq_right hx]
      exact hφΩ x
  · rcases hx with hx | hx
    · exact hH2 t x (.inr (hμA hx))
    · exact hH3 t x hx
  · have hVC (x) (hx : x ∈ V) : x ∈ interior C := hχC (subset_tsupport χ (by
      rw [mem_support, hχV x hx]
      exact one_ne_zero))
    have h1 (x) (hx : x ∈ V) : b (1, x) = μ x := by
      change θ (φ x) + ((1 : ℝ) * χ x) • (μ x - θ (φ x)) = μ x
      rw [hχV x hx, one_mul, one_smul, add_sub_cancel]
    have h2 (x) (hx : x ∈ V) : H (1, x) = r (μ x) := by rw [hH1 1 x (hVC x hx), h1 x hx]
    refine (hr.comp hμ.contMDiffOn fun x hx ↦ ?_).congr h2
    have := (hbP 1 x (interior_subset (hVC x hx))).1
    rwa [h1 x hx] at this

end LocalStep

end TopComb
