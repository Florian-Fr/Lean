module

public import TopComb.TransformationGroups.SmoothApproximation.LocalApproximation

/-!
# Equivariant smooth approximation

An equivariant map `φ : M → N` between smooth `G`-manifolds, `G` a compact Lie group, can be
approximated by smooth equivariant maps, relative to a closed invariant set on which `φ` is smooth,
and the approximation is homotopic to `φ` through equivariant maps close to `φ` (G. E. Bredon,
*Introduction to Compact Transformation Groups*, Academic Press, 1972, Theorem VI.4.2, p. 317).

* `exists_homotopyWithin_of_locallyFinite`: simultaneous approximation near the members of a
  locally finite family of compact invariant sets with pairwise disjoint neighbourhoods;
* `exists_homotopyWithin_contMDiff`: the theorem, for homotopies with graph in an open set;
* `exists_equivariant_homotopy_contMDiff_dist_lt`: the theorem for a metric on `N` and a positive
  function `ε` on `M`.

For the second result, let `f ≥ 0` be an invariant function on `M` with compact sublevel sets. The
first result is applied to the sets `f⁻¹[2i, 2i + 1]` and then, relative to their union, to the sets
`f⁻¹[2i - 1, 2i]`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold Filter TauCeti TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb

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
/-- **Simultaneous equivariant approximation.** Let `φ : M → N` be an equivariant map that is smooth
on the closed invariant set `A` and has its graph in the open set `Ω`. Let `K_i` be compact
invariant subsets of `M` with open invariant neighbourhoods `O_i` that are pairwise disjoint and
form a locally finite family. There is an equivariant homotopy with graph in `Ω`, constant on `A`,
from `φ` to a map that is smooth on a neighbourhood of the union of the sets `K_i`. -/
theorem exists_homotopyWithin_of_locallyFinite {φ : M → N} (hφ : Continuous φ)
    (hφe : ∀ (g : G) x, φ (g • x) = g • φ x) {A : Set M} (hA : IsClosed A)
    (hAi : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) (hφA : IsSmoothOnSet IM IN A φ) {Ω : Set (M × N)}
    (hΩ : IsOpen Ω) (hφΩ : ∀ x, (x, φ x) ∈ Ω) {ι : Type*} {K O : ι → Set M}
    (hK : ∀ i, IsCompact (K i)) (hKi : ∀ i (g : G), ∀ x ∈ K i, g • x ∈ K i)
    (hO : ∀ i, IsOpen (O i)) (hOi : ∀ i (g : G), ∀ x ∈ O i, g • x ∈ O i)
    (hKO : ∀ i, K i ⊆ O i) (hOd : Pairwise (Disjoint on O)) (hOl : LocallyFinite O) :
    ∃ (ψ : M → N) (H : unitInterval × M → N), IsHomotopyWithin G Ω A φ ψ H ∧
      ∃ V ∈ 𝓝ˢ (⋃ i, K i), ContMDiffOn IM IN ∞ ψ V := by
  classical
  choose F ψ H hF hFO hH V hV hψ using fun i ↦ exists_homotopyWithin_near_compact IG IM IN hφ hφe
    hA hAi hφA hΩ hφΩ (hK i) (hKi i) (hO i) (hOi i) (hKO i)
  let T : unitInterval × M → N := fun p ↦ if h : ∃ i, p.2 ∈ O i then H h.choose p else φ p.2
  have hT1 (i) (t : unitInterval) (x : M) (hx : x ∈ O i) : T (t, x) = H i (t, x) := by
    have h : ∃ i, x ∈ O i := ⟨i, hx⟩
    have h1 : h.choose = i := by
      by_contra hne
      exact disjoint_left.1 (hOd hne) h.choose_spec hx
    exact (dite_eq_left h).trans (by rw [h1])
  have hT2 (t : unitInterval) (x : M) (hx : x ∉ ⋃ i, F i) : T (t, x) = φ x := by
    by_cases h : ∃ i, x ∈ O i
    · obtain ⟨i, hi⟩ := h
      rw [hT1 i t x hi]
      exact (hH i).eq_of_mem t x (.inr fun hx' ↦ hx (mem_iUnion.2 ⟨i, hx'⟩))
    · exact dite_eq_right h
  -- Every stage is given at each point by one of the homotopies or by `φ`.
  have key (x : M) : (∃ i, ∀ (g : G) t, T (t, g • x) = H i (t, g • x)) ∨
      ∀ (g : G) t, T (t, g • x) = φ (g • x) := by
    by_cases h : ∃ i, x ∈ O i
    · obtain ⟨i, hi⟩ := h
      exact .inl ⟨i, fun g t ↦ hT1 i t _ (hOi i g x hi)⟩
    · refine .inr fun g t ↦ dite_eq_right fun ⟨i, hi⟩ ↦ h ⟨i, ?_⟩
      have := hOi i g⁻¹ _ hi
      rwa [inv_smul_smul] at this
  have key1 (x : M) : (∃ i, ∀ t, T (t, x) = H i (t, x)) ∨ ∀ t, T (t, x) = φ x := by
    exact (key x).imp (fun ⟨i, hi⟩ ↦ ⟨i, fun t ↦ by simpa using hi 1 t⟩)
      fun h t ↦ by simpa using h 1 t
  refine ⟨fun x ↦ T (1, x), T, ⟨?_, fun x ↦ ?_, fun _ ↦ rfl, fun g t x ↦ ?_, fun t x ↦ ?_,
    fun t x hx ↦ ?_⟩, ⋃ i, (interior (V i) ∩ O i), ?_, fun x hx ↦ ?_⟩
  · refine continuous_iff_continuousAt.2 fun p ↦ ?_
    by_cases hp : p.2 ∈ ⋃ i, F i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      refine (hH i).continuous.continuousAt.congr ?_
      filter_upwards [((hO i).preimage continuous_snd).mem_nhds (hFO i hi)] with q hq
      exact (hT1 i q.1 q.2 hq).symm
    · refine (hφ.comp continuous_snd).continuousAt.congr ?_
      have h1 : IsClosed (⋃ i, F i) := (hOl.subset hFO).isClosed_iUnion hF
      filter_upwards [(h1.isOpen_compl.preimage continuous_snd).mem_nhds hp] with q hq
      exact (hT2 q.1 q.2 hq).symm
  · obtain ⟨i, hi⟩ | h := key1 x
    · rw [hi, (hH i).apply_zero]
    · exact h 0
  · obtain ⟨i, hi⟩ | h := key x
    · have h1 : T (t, x) = H i (t, x) := by simpa using hi 1 t
      rw [hi g t, h1, (hH i).equivariant]
    · have h1 : T (t, x) = φ x := by simpa using h 1 t
      rw [h g t, h1, hφe]
  · obtain ⟨i, hi⟩ | h := key1 x
    · rw [hi]
      exact (hH i).mem t x
    · rw [h]
      exact hφΩ x
  · obtain ⟨i, hi⟩ | h := key1 x
    · rw [hi, (hH i).eq_of_mem t x (.inl hx)]
    · exact h t
  · exact (isOpen_iUnion fun i ↦ isOpen_interior.inter (hO i)).mem_nhdsSet.2
      (iUnion_mono fun i ↦ subset_inter (subset_interior_iff_mem_nhdsSet.2 (hV i)) (hKO i))
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have h1 : ContMDiffAt IM IN ∞ (ψ i) x :=
      (hψ i).contMDiffAt (mem_interior_iff_mem_nhds.1 hi.1)
    refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(hO i).mem_nhds hi.2] with y hy
    exact (hT1 i 1 y hy).trans ((hH i).apply_one y)

include IG IM IN in
/-- **Equivariant smooth approximation (Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.4.2, p. 317).** Let the compact Lie group `G` act smoothly on `M` and `N`, let
`φ : M → N` be an equivariant map that is smooth on the closed invariant set `A`, and let
`Ω ⊆ M × N` be an open set that contains the graph of `φ`. There is an equivariant homotopy with
graph in `Ω`, constant on `A`, from `φ` to a smooth map. -/
theorem exists_homotopyWithin_contMDiff {φ : M → N} (hφ : Continuous φ)
    (hφe : ∀ (g : G) x, φ (g • x) = g • φ x) {A : Set M} (hA : IsClosed A)
    (hAi : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) (hφA : IsSmoothOnSet IM IN A φ) {Ω : Set (M × N)}
    (hΩ : IsOpen Ω) (hφΩ : ∀ x, (x, φ x) ∈ Ω) :
    ∃ (ψ : M → N) (H : unitInterval × M → N), IsHomotopyWithin G Ω A φ ψ H ∧
      ContMDiff IM IN ∞ ψ := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := IG) (I' := IM) ∞
  have : LocallyCompactSpace HM := IM.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace HM M
  obtain ⟨f, hf, hf0, hfi, hfc⟩ := exists_invariant_exhaustion G M
  -- The two families of sets.
  let S : ℝ → ℕ → Set M := fun c i ↦ f ⁻¹' Icc (2 * i + c) (2 * i + c + 1)
  let O : ℝ → ℕ → Set M := fun c i ↦ f ⁻¹' Ioo (2 * i + c - 1 / 2) (2 * i + c + 3 / 2)
  have hS (c i) : IsCompact (S c i) := (hfc (2 * i + c + 1)).of_isClosed_subset
    (isClosed_Icc.preimage hf) fun x hx ↦ hx.2
  have hSi (c i) (g : G) (x) (hx : x ∈ S c i) : g • x ∈ S c i := by
    change f (g • x) ∈ Icc _ _
    rwa [hfi]
  have hO (c i) : IsOpen (O c i) := isOpen_Ioo.preimage hf
  have hOi (c i) (g : G) (x) (hx : x ∈ O c i) : g • x ∈ O c i := by
    change f (g • x) ∈ Ioo _ _
    rwa [hfi]
  have hSO (c i) : S c i ⊆ O c i := fun x hx ↦ by
    constructor <;> linarith [hx.1, hx.2]
  have hOd (c) : Pairwise (Disjoint on O c) := fun i j hij ↦ disjoint_left.2 fun x hx hy ↦ by
    have h1 : (2 * i : ℝ) < 2 * j + 2 := by linarith [hx.1, hy.2]
    have h2 : (2 * j : ℝ) < 2 * i + 2 := by linarith [hx.2, hy.1]
    norm_cast at h1 h2
    omega
  have hOl (c) : LocallyFinite (O c) := fun x ↦ by
    refine ⟨{y | f y < f x + 1}, (isOpen_lt hf continuous_const).mem_nhds (by simp),
      (finite_Iic ⌈f x + 2 - c⌉₊).subset ?_⟩
    rintro i ⟨y, hy1, hy2⟩
    have hy3 : f y < f x + 1 := hy2
    have h1 : (i : ℝ) ≤ f x + 2 - c := by
      have : (0 : ℝ) ≤ i := i.cast_nonneg
      linarith [hy1.1]
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hSc (c) : IsClosed (⋃ i, S c i) :=
    ((hOl c).subset (hSO c)).isClosed_iUnion fun i ↦ (hS c i).isClosed
  have hcov (x : M) : x ∈ (⋃ i, S 0 i) ∨ x ∈ ⋃ i, S (-1) i := by
    let n := ⌊f x⌋₊
    have h1 : (n : ℝ) ≤ f x := Nat.floor_le (hf0 x)
    have h2 : f x < n + 1 := Nat.lt_floor_add_one _
    obtain ⟨k, hk | hk⟩ := n.even_or_odd'
    · refine .inl (mem_iUnion.2 ⟨k, ?_, ?_⟩) <;> rw [hk] at h1 h2 <;> push_cast at h1 h2 <;>
        linarith
    · refine .inr (mem_iUnion.2 ⟨k + 1, ?_, ?_⟩) <;> rw [hk] at h1 h2 <;>
        push_cast at h1 h2 ⊢ <;> linarith
  -- The first homotopy.
  obtain ⟨ψ₁, H₁, hH₁, V₁, hV₁, hψ₁⟩ := exists_homotopyWithin_of_locallyFinite IG IM IN hφ hφe hA
    hAi hφA hΩ hφΩ (hS 0) (hSi 0) (hO 0) (hOi 0) (hSO 0) (hOd 0) (hOl 0)
  -- The second homotopy, constant on the union of the first family.
  obtain ⟨ψ₂, H₂, hH₂, V₂, hV₂, hψ₂⟩ := exists_homotopyWithin_of_locallyFinite IG IM IN
    hH₁.continuous_right hH₁.smul_right (hA.union (hSc 0))
    (fun g x hx ↦ hx.imp (hAi g x) fun h ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, hSi 0 i g x hi⟩)
    (hφA.union hH₁.eqOn_right (hSc 0) hV₁ hψ₁) hΩ hH₁.mem_right (hS (-1)) (hSi (-1)) (hO (-1))
    (hOi (-1)) (hSO (-1)) (hOd (-1)) (hOl (-1))
  obtain ⟨H, hH⟩ := hH₁.exists_trans hH₂ subset_union_left hφ
  refine ⟨ψ₂, H, hH, fun x ↦ ?_⟩
  by_cases hx : x ∈ ⋃ i, S (-1) i
  · exact hψ₂.contMDiffAt (mem_nhdsSet_iff_forall.1 hV₂ x hx)
  · refine (hψ₁.contMDiffAt
      (mem_nhdsSet_iff_forall.1 hV₁ x ((hcov x).resolve_right hx))).congr_of_eventuallyEq ?_
    filter_upwards [(hSc (-1)).isOpen_compl.mem_nhds hx] with y hy
    exact hH₂.eqOn_right (.inr ((hcov y).resolve_right hy))

section Metric

variable {N : Type*} [MetricSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [SecondCountableTopology N] [MulAction G N] [ContMDiffSMul IG IN ∞ G N]

include IG IM IN in
/-- **Equivariant smooth approximation for a metric (Bredon, *Introduction to Compact Transformation
Groups*, Theorem VI.4.2, p. 317).** Let the compact Lie group `G` act smoothly on `M` and `N`, let
`φ : M → N` be an equivariant map that is smooth on the closed invariant set `A`, and let
`ε : M → ℝ` be a positive continuous function. There are a smooth equivariant map `ψ : M → N` and a
homotopy `H` from `φ` to `ψ` through equivariant maps with `dist(H_t(x), φ(x)) < ε(x)` for all `t`
and `x`, and `H` is constant on `A`. -/
theorem exists_equivariant_homotopy_contMDiff_dist_lt {φ : C(M, N)}
    (hφe : ∀ (g : G) x, φ (g • x) = g • φ x) {A : Set M} (hA : IsClosed A)
    (hAi : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) (hφA : IsSmoothOnSet IM IN A φ) {ε : M → ℝ}
    (hε : Continuous ε) (hε0 : ∀ x, 0 < ε x) :
    ∃ (ψ : C(M, N)) (H : φ.Homotopy ψ), ContMDiff IM IN ∞ ψ ∧
      (∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧
      (∀ t x, dist (H (t, x)) (φ x) < ε x) ∧ ∀ t, ∀ x ∈ A, H (t, x) = φ x := by
  obtain ⟨ψ, H, hH, hψ⟩ := exists_homotopyWithin_contMDiff IG IM IN φ.continuous hφe hA hAi hφA
    (Ω := {p | dist p.2 (φ p.1) < ε p.1})
    (isOpen_lt (by fun_prop) (hε.comp continuous_fst)) fun x ↦ by simpa using hε0 x
  exact ⟨⟨ψ, hψ.continuous⟩, ⟨⟨H, hH.continuous⟩, hH.apply_zero, hH.apply_one⟩, hψ,
    hH.equivariant, hH.mem, hH.eq_of_mem⟩

end Metric

end TopComb
