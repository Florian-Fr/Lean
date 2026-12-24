module

public import TopComb.TransformationGroups.SmoothSpecial.InteriorStep
public import TopComb.TransformationGroups.SmoothSpecial.OrbitMap

/-!
# Smoothing of equivariant maps over the orbit space

Let `φ : M → X` and `ψ : N → X` be orbit maps of smooth `G`-manifolds. This file is about the
equivariant maps `h : M → N` over `X`. If `M` and `N` have slices over the same coordinates of `X`,
and if the local smoothing step `TopComb.IsSmoothableSlice` holds for the slices of `N`, then `h`
can be changed to a map that is smooth over a neighbourhood of a given closed set `T ⊆ X`; it is not
changed off a given neighbourhood of `T`, and it remains smooth over a neighbourhood of every closed
set near which it is smooth. This is the statement that is used for the classification of special
`G`-manifolds in Section VI.6 of G. E. Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972.

* `TopComb.IsMapOver`: equivariant maps over `X`;
* `TopComb.IsSmoothNear`: smoothness over a neighbourhood of a subset of `X`;
* `TopComb.IsLocallySmoothable`: smoothing near a point of `X`;
* `TopComb.IsProductSlice.isLocallySmoothable`: smoothing near a point, from slices;
* `TopComb.IsMapOver.exists_isSmoothNear`: smoothing near a closed set.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter

open scoped ContDiff Manifold

namespace TopComb

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [MulAction G M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [MulAction G N]
  {φ : M → X} {ψ : N → X} {h : M → N}

variable (G φ ψ) in
omit [TopologicalSpace X] [ChartedSpace HM M] [ChartedSpace HN N] in
/-- **Equivariant maps over `X`.** -/
structure IsMapOver (h : M → N) : Prop where
  continuous : Continuous h
  map_smul : ∀ (g : G) (p : M), h (g • p) = g • h p
  comp_eq : ∀ p, ψ (h p) = φ p

variable (IM IN φ) in
/-- **Smoothness near a subset of the orbit space.** The map `h` is smooth over a neighbourhood of
the subset `C` of `X`. -/
def IsSmoothNear (h : M → N) (C : Set X) : Prop :=
  ∃ O : Set X, IsOpen O ∧ C ⊆ O ∧ ContMDiffOn IM IN ∞ h (φ ⁻¹' O)

omit [MulAction G M] [MulAction G N] in
theorem IsSmoothNear.mono {C C' : Set X} (hh : IsSmoothNear IM IN φ h C) (hC : C' ⊆ C) :
    IsSmoothNear IM IN φ h C' :=
  let ⟨O, hO, hCO, hhO⟩ := hh
  ⟨O, hO, hC.trans hCO, hhO⟩

theorem isSmoothNear_empty : IsSmoothNear IM IN φ h ∅ :=
  ⟨∅, isOpen_empty, subset_rfl, by simp [contMDiffOn_empty]⟩

/-- Smoothness near a subset is smoothness near its points. -/
theorem isSmoothNear_iff_forall (hφ : Continuous φ) {C : Set X} :
    IsSmoothNear IM IN φ h C ↔ ∀ x ∈ C, IsSmoothNear IM IN φ h {x} := by
  refine ⟨fun hh x hx ↦ hh.mono (singleton_subset_iff.2 hx), fun hh ↦ ?_⟩
  choose! O hO hxO hhO using hh
  refine ⟨⋃ x ∈ C, O x, isOpen_biUnion hO, fun x hx ↦ mem_biUnion hx (hxO x hx rfl), ?_⟩
  intro p hp
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
  exact ((hhO x hx).contMDiffAt (((hO x hx).preimage hφ).mem_nhds hpx)).contMDiffWithinAt

/-- Smoothness near a point depends on the map near the point only. -/
theorem IsSmoothNear.congr {h' : M → N} {x : X} (hh : IsSmoothNear IM IN φ h {x}) {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U) (hhh' : ∀ p, φ p ∈ U → h' p = h p) :
    IsSmoothNear IM IN φ h' {x} := by
  obtain ⟨O, hO, hxO, hhO⟩ := hh
  refine ⟨O ∩ U, hO.inter hU, singleton_subset_iff.2 ⟨hxO rfl, hx⟩, ?_⟩
  exact (hhO.mono (preimage_mono inter_subset_left)).congr fun p hp ↦ hhh' p hp.2

theorem isSmoothNear_univ_iff : IsSmoothNear IM IN φ h univ ↔ ContMDiff IM IN ∞ h := by
  constructor
  · rintro ⟨O, -, hO, hh⟩
    rw [univ_subset_iff.1 hO, preimage_univ, contMDiffOn_univ] at hh
    exact hh
  · exact fun hh ↦ ⟨univ, isOpen_univ, subset_rfl, hh.contMDiffOn⟩

variable (G IM IN φ ψ) in
/-- **Smoothing near a point of the orbit space.** For every neighbourhood `U` of `x ∈ T` there is a
closed neighbourhood `D` of `x` in `T` such that every equivariant map over `X` can be changed over
`U` to a map that is smooth over a neighbourhood of `D`. It remains smooth near a closed set `C`
near which it is smooth. -/
def IsLocallySmoothable (T : Set X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ∃ D : Set X, IsClosed D ∧ D ∈ 𝓝[T] x ∧
    ∀ h : M → N, IsMapOver G φ ψ h → ∀ C : Set X, IsClosed C → IsSmoothNear IM IN φ h C →
      ∃ h' : M → N, IsMapOver G φ ψ h' ∧ IsSmoothNear IM IN φ h' (C ∪ D) ∧
        ∀ p, φ p ∉ U → h' p = h p

/-! ### Smoothing in a slice -/

section Slice

variable [TopologicalSpace G] [ContinuousSMul G N]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [LieGroup I ∞ G] [ContMDiffSMul I IM ∞ G M] [ContMDiffSMul I IN ∞ G N] [T2Space X]
  {K : Subgroup G} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [DistribMulAction K V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {σ : V × E → M} {σ' : V × E → N}

/-- **Smoothing near a point, from slices.** Let `σ` and `σ'` be slices of `M` and `N` with the same
coordinates in `X`, and let `σ'` be a slice with smooth approximation. Then equivariant maps over
`X` can be smoothed near the image of `σ(0, y₀)`, relative to a set `T` that contains no images of
points `σ(v, y)` with `v ≠ 0`. -/
theorem IsProductSlice.isLocallySmoothable (hσ : IsProductSlice I IM K σ)
    (hφ : IsOrbitMap G φ) (hψ : IsOrbitMap G ψ)
    (hσσ' : ∀ q, ψ (σ' q) = φ (σ q)) (hσ's : IsSmoothableSlice IN K σ') {T : Set X}
    (hT : ∀ v y, φ (σ (v, y)) ∈ T → v = 0) (y₀ : E) :
    IsLocallySmoothable G IM IN φ ψ T (φ (σ (0, y₀))) := by
  intro U hU hy₀U
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : ProperSpace V := FiniteDimensional.proper_real V
  have hσc := hσ.contMDiff.continuous
  let τ : V × E → X := fun q ↦ φ (σ q)
  have hτ : Continuous τ := hφ.continuous.comp hσc
  have hτo : ∀ O : Set (V × E), IsOpen O → IsOpen (τ '' O) := by
    intro O hO
    have h1 := hφ.isOpenQuotientMap.isOpenMap _ (hσ.isOpen_saturation hO)
    convert h1 using 1
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨σ q, ⟨1, q, hq, one_smul G _⟩, rfl⟩
    · rintro ⟨_, ⟨g, q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, (hφ.map_smul g _).symm⟩
  -- The compact set `L`, its neighbourhood `W`, and the radius `b`.
  obtain ⟨W', hW', hyW', hW'U⟩ := exists_compact_between (isCompact_singleton (x := y₀))
    (hU.preimage (hτ.comp (Continuous.prodMk_right (0 : V)))) (singleton_subset_iff.2 hy₀U)
  obtain ⟨b, hb, hbU⟩ : ∃ b : ℝ, 0 < b ∧ ∀ v y, ‖v‖ ≤ b → y ∈ W' → τ (v, y) ∈ U := by
    obtain ⟨O, O', hO, -, h0O, hWO', hOO'⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : V))) hW' (hU.preimage hτ) (by
        rintro ⟨v, y⟩ ⟨hv, hy⟩
        obtain rfl : v = 0 := hv
        exact hW'U hy)
    obtain ⟨c, hc, hcO⟩ := Metric.isOpen_iff.1 hO 0 (h0O rfl)
    refine ⟨c / 2, by positivity, fun v y hv hy ↦ hOO' ⟨hcO (mem_ball_zero_iff.2 ?_), hWO' hy⟩⟩
    linarith
  obtain ⟨L, hL, hyL, hLW⟩ := exists_compact_between (isCompact_singleton (x := y₀))
    isOpen_interior hyW'
  have hyL' : y₀ ∈ interior L := hyL rfl
  let D : Set X := (fun y ↦ τ (0, y)) '' L
  have hD : IsClosed D := (hL.image (hτ.comp (Continuous.prodMk_right (0 : V)))).isClosed
  refine ⟨D, hD, ?_, fun h hh C hC hhC ↦ ?_⟩
  · refine mem_nhdsWithin.2 ⟨τ '' (Prod.snd ⁻¹' interior L),
      hτo _ (isOpen_interior.preimage continuous_snd), ⟨(0, y₀), hyL', rfl⟩, ?_⟩
    rintro _ ⟨⟨⟨v, y⟩, hy, rfl⟩, hxT⟩
    obtain rfl := hT v y hxT
    exact ⟨y, interior_subset hy, rfl⟩
  obtain ⟨O, hO, hCO, hhO⟩ := hhC
  -- The local step.
  have hf : IsSliceMap K σ' (h ∘ σ) := by
    refine ⟨hh.continuous.comp hσc, fun k v y ↦ ?_, fun q ↦ ?_⟩
    · simp only [comp_apply]
      rw [hσ.smul, hh.map_smul]
    · obtain ⟨g, hg⟩ := hψ.exists_smul_eq (x := h (σ q)) (y := σ' q) (by rw [hh.comp_eq, hσσ'])
      exact ⟨g, hg.symm⟩
  obtain ⟨f', hf', ⟨J, hJW, hJ, hf'f⟩, U', hU', hCU', hLU', hf's⟩ := hσ's _ hf (τ ⁻¹' O)
    (hO.preimage hτ) (hhO.comp hσ.contMDiff.contMDiffOn fun q hq ↦ hq) (τ ⁻¹' C)
    (hC.preimage hτ) (fun q hq ↦ hCO hq) L (interior W') hL isOpen_interior hLW b hb
  let ZX : Set X := τ '' (Metric.closedBall 0 b ×ˢ J)
  have hZX : IsClosed ZX := (((isCompact_closedBall _ _).prod hJ).image hτ).isClosed
  obtain ⟨h', hh'c, hh'G, hh'σ, hh'h⟩ := hσ.exists_equivariant_map (f := h) hh.continuous
    hh.map_smul hf'.continuous hf'.smul (Z := φ ⁻¹' ZX) (hZX.preimage hφ.continuous)
    (fun g p hp ↦ by
      rw [mem_preimage, hφ.map_smul]
      exact hp)
    (fun p hp ↦ by
      obtain ⟨q, -, hq⟩ := hp
      obtain ⟨g, hg⟩ := hφ.exists_smul_eq (x := p) (y := σ q) hq.symm
      exact ⟨g, q, hg⟩)
    (fun q hq ↦ by
      refine hf'f q.1 q.2 ?_
      by_contra hcon
      push Not at hcon
      exact hq ⟨q, ⟨mem_closedBall_zero_iff.2 hcon.1.le, hcon.2⟩, rfl⟩)
  have hover : ∀ p, ψ (h' p) = φ p := by
    intro p
    by_cases hp : φ p ∈ ZX
    · obtain ⟨q, -, hq⟩ := hp
      obtain ⟨g, rfl⟩ := hφ.exists_smul_eq (x := p) (y := σ q) hq.symm
      obtain ⟨a, ha⟩ := hf'.exists_eq q
      rw [hh'G, hψ.map_smul, hφ.map_smul, hh'σ, ha, hψ.map_smul, hσσ']
    · rw [hh'h p hp, hh.comp_eq]
  refine ⟨h', ⟨hh'c, hh'G, hover⟩, ⟨(O ∩ ZXᶜ) ∪ τ '' U',
    (hO.inter hZX.isOpen_compl).union (hτo _ hU'), ?_, ?_⟩, fun p hp ↦ hh'h p ?_⟩
  · rintro x (hx | ⟨y, hy, rfl⟩)
    · by_cases hxZ : x ∈ ZX
      · obtain ⟨q, -, rfl⟩ := hxZ
        exact Or.inr ⟨q, hCU' hx, rfl⟩
      · exact Or.inl ⟨hCO hx, hxZ⟩
    · exact Or.inr ⟨_, hLU' y hy, rfl⟩
  · rw [preimage_union]
    refine ContMDiffOn.union_of_isOpen ?_ ?_ ((hO.inter hZX.isOpen_compl).preimage hφ.continuous)
      ((hτo _ hU').preimage hφ.continuous)
    · exact (hhO.mono (preimage_mono inter_subset_left)).congr fun p hp ↦ hh'h p hp.2
    · rintro p ⟨q, hq, hqp⟩
      obtain ⟨g, rfl⟩ := hφ.exists_smul_eq (x := p) (y := σ q) hqp.symm
      refine (hσ.contMDiffAt_of_comp hh'G ?_ g).contMDiffWithinAt
      refine (hf's.contMDiffAt (hU'.mem_nhds hq)).congr_of_eventuallyEq ?_
      exact Eventually.of_forall hh'σ
  · rintro ⟨q, hq, hqp⟩
    refine hp ?_
    rw [← hqp]
    exact hbU q.1 q.2 (mem_closedBall_zero_iff.1 hq.1) (interior_subset (hJW hq.2))

end Slice

/-! ### Globalization -/

/-- **Smoothing near a compact set.** -/
theorem IsMapOver.exists_isSmoothNear_isCompact {T U A : Set X} (hU : IsOpen U) (hA : IsCompact A)
    (hAT : A ⊆ T) (hAU : A ⊆ U) (hT : ∀ x ∈ A, IsLocallySmoothable G IM IN φ ψ T x) :
    ∃ A' : Set X, IsClosed A' ∧ A ⊆ A' ∧
      ∀ h : M → N, IsMapOver G φ ψ h → ∀ C : Set X, IsClosed C → IsSmoothNear IM IN φ h C →
        ∃ h' : M → N, IsMapOver G φ ψ h' ∧ IsSmoothNear IM IN φ h' (C ∪ A') ∧
          ∀ p, φ p ∉ U → h' p = h p := by
  refine hA.induction_on (p := fun A ↦ ∃ A' : Set X, IsClosed A' ∧ A ⊆ A' ∧
      ∀ h : M → N, IsMapOver G φ ψ h → ∀ C : Set X, IsClosed C → IsSmoothNear IM IN φ h C →
        ∃ h' : M → N, IsMapOver G φ ψ h' ∧ IsSmoothNear IM IN φ h' (C ∪ A') ∧
          ∀ p, φ p ∉ U → h' p = h p) ?_ ?_ ?_ ?_
  · exact ⟨∅, isClosed_empty, subset_rfl, fun h hh C _ hhC ↦
      ⟨h, hh, by rwa [union_empty], fun _ _ ↦ rfl⟩⟩
  · rintro s t hst ⟨A', hA', htA', h1⟩
    exact ⟨A', hA', hst.trans htA', h1⟩
  · rintro s t ⟨A₁, hA₁, hsA₁, h1⟩ ⟨A₂, hA₂, htA₂, h2⟩
    refine ⟨A₁ ∪ A₂, hA₁.union hA₂, union_subset_union hsA₁ htA₂, fun h hh C hC hhC ↦ ?_⟩
    obtain ⟨h', hh', hh'C, hh'h⟩ := h1 h hh C hC hhC
    obtain ⟨h'', hh'', hh''C, hh''h⟩ := h2 h' hh' _ (hC.union hA₁) hh'C
    exact ⟨h'', hh'', by rwa [← union_assoc], fun p hp ↦ (hh''h p hp).trans (hh'h p hp)⟩
  · intro x hx
    obtain ⟨D, hD, hDx, h1⟩ := hT x hx U hU (hAU hx)
    exact ⟨D, nhdsWithin_mono x hAT hDx, D, hD, subset_rfl, h1⟩

/-- **Smoothing of equivariant maps over the orbit space.** Let `h : M → N` be an equivariant map
over the locally compact, `σ`-compact Hausdorff space `X`, smooth near the closed set `C ⊆ X`. Let
`W` be an open neighbourhood of the closed set `T`, and let equivariant maps over `X` be locally
smoothable relative to `T`. Then there is an equivariant map `h'` over `X` that agrees with `h` off
`W` and that is smooth near `C ∪ T`. -/
theorem IsMapOver.exists_isSmoothNear [T2Space X] [WeaklyLocallyCompactSpace X]
    [SigmaCompactSpace X] (hφ : IsOrbitMap G φ) {T W C : Set X} (hT : IsClosed T) (hW : IsOpen W)
    (hTW : T ⊆ W) (hC : IsClosed C) (hloc : ∀ x ∈ T, IsLocallySmoothable G IM IN φ ψ T x)
    (hh : IsMapOver G φ ψ h) (hhC : IsSmoothNear IM IN φ h C) :
    ∃ h' : M → N, IsMapOver G φ ψ h' ∧ IsSmoothNear IM IN φ h' (C ∪ T) ∧
      ∀ p, φ p ∉ W → h' p = h p := by
  classical
  let Q : CompactExhaustion X := (CompactExhaustion.choice X).shiftr
  have hQ0 : Q 0 = ∅ := rfl
  -- The compact pieces of `T` and their neighbourhoods.
  let A : ℕ → Set X := fun n ↦ T ∩ (Q (n + 1) \ interior (Q n))
  let U : ℕ → Set X := fun n ↦ W ∩ (interior (Q (n + 2)) \ Q (n - 1))
  have hAc : ∀ n, IsCompact (A n) := fun n ↦
    ((Q.isCompact (n + 1)).diff isOpen_interior).inter_left hT
  have hUo : ∀ n, IsOpen (U n) := fun n ↦
    hW.inter (isOpen_interior.sdiff (Q.isCompact _).isClosed)
  have hAU : ∀ n, A n ⊆ U n := by
    rintro n x ⟨hxT, hx1, hx2⟩
    refine ⟨hTW hxT, Q.subset_interior_succ (n + 1) hx1, fun hx3 ↦ ?_⟩
    rcases n with - | n
    · exact absurd hx3 (by simp [hQ0])
    · exact hx2 (Q.subset_interior_succ n hx3)
  have hTA : ∀ x ∈ T, ∃ n, x ∈ A n := by
    intro x hx
    have h1 : Q.find x ≠ 0 := fun h0 ↦ by
      have h2 := Q.mem_find x
      rw [h0, hQ0] at h2
      exact h2
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h1
    refine ⟨n, hx, (by rw [← Nat.succ_eq_add_one, ← hn]; exact Q.mem_find x), fun h2 ↦ ?_⟩
    have h3 := Q.mem_iff_find_le.1 (interior_subset h2)
    omega
  have hstep : ∀ n, ∃ A' : Set X, IsClosed A' ∧ A n ⊆ A' ∧
      ∀ h : M → N, IsMapOver G φ ψ h → ∀ C : Set X, IsClosed C → IsSmoothNear IM IN φ h C →
        ∃ h' : M → N, IsMapOver G φ ψ h' ∧ IsSmoothNear IM IN φ h' (C ∪ A') ∧
          ∀ p, φ p ∉ U n → h' p = h p := fun n ↦
    IsMapOver.exists_isSmoothNear_isCompact (hUo n) (hAc n) inter_subset_left (hAU n)
      fun x hx ↦ hloc x hx.1
  choose A' hA' hAA' hs using hstep
  -- The sequence of maps.
  let C' : ℕ → Set X := fun n ↦ C ∪ ⋃ i ∈ Finset.range n, A' i
  have hC' : ∀ n, IsClosed (C' n) := fun n ↦
    hC.union ((Finset.range n).finite_toSet.isClosed_biUnion fun i _ ↦ hA' i)
  have hC's : ∀ n, C' (n + 1) = C' n ∪ A' n := fun n ↦ by
    simp only [C']
    rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm (A' n), union_assoc]
  let S : ℕ → Type _ := fun n ↦ {h' : M → N // IsMapOver G φ ψ h' ∧ IsSmoothNear IM IN φ h' (C' n)}
  have hnext : ∀ n (a : S n), ∃ a' : S (n + 1), ∀ p, φ p ∉ U n → a'.1 p = a.1 p := by
    rintro n ⟨a, ha, haC⟩
    obtain ⟨a', ha', ha'C, ha'a⟩ := hs n a ha _ (hC' n) haC
    exact ⟨⟨a', ha', by rwa [hC's]⟩, ha'a⟩
  choose next hnext using hnext
  let H : ∀ n, S n := fun n ↦ Nat.rec (motive := S)
    ⟨h, hh, by simpa only [C', Finset.range_zero, Finset.notMem_empty, iUnion_of_empty,
      iUnion_empty, union_empty] using hhC⟩ next n
  have hHs : ∀ n p, φ p ∉ U n → (H (n + 1)).1 p = (H n).1 p := fun n p hp ↦ hnext n (H n) p hp
  -- Over `Q m` the sequence is constant for large indices.
  have hconst : ∀ m n p, m + 1 ≤ n → φ p ∈ Q m → (H n).1 p = (H (m + 1)).1 p := by
    intro m n p hn hp
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [hHs n p fun h1 ↦ h1.2.2 (Q.subset (by omega : m ≤ n - 1) hp), ih]
  let h' : M → N := fun p ↦ (H (Q.find (φ p) + 1)).1 p
  have hh'H : ∀ m n p, m + 1 ≤ n → φ p ∈ Q m → h' p = (H n).1 p := by
    intro m n p hn hp
    have h1 := Q.mem_iff_find_le.1 hp
    exact (hconst _ n p (by omega) (Q.mem_find _)).symm
  have hint : ∀ x : X, ∃ m, x ∈ interior (Q m) := fun x ↦
    ⟨_, Q.subset_interior_succ _ (Q.mem_find x)⟩
  refine ⟨h', ⟨?_, fun g p ↦ ?_, fun p ↦ (H (Q.find (φ p) + 1)).2.1.comp_eq p⟩,
    ?_, fun p hp ↦ ?_⟩
  · refine continuous_iff_continuousAt.2 fun p ↦ ?_
    obtain ⟨m, hm⟩ := hint (φ p)
    refine ((H (m + 1)).2.1.continuous.continuousAt (x := p)).congr ?_
    filter_upwards [(isOpen_interior.preimage hφ.continuous).mem_nhds hm] with p' hp'
    exact (hh'H m _ p' le_rfl (interior_subset hp')).symm
  · obtain ⟨m, hm⟩ := hint (φ p)
    have h1 : φ (g • p) = φ p := hφ.map_smul g p
    rw [hh'H m (m + 1) p le_rfl (interior_subset hm),
      hh'H m (m + 1) (g • p) le_rfl (h1 ▸ interior_subset hm)]
    exact (H (m + 1)).2.1.map_smul g p
  · refine (isSmoothNear_iff_forall hφ.continuous).2 fun x hx ↦ ?_
    obtain ⟨m, hm⟩ := hint x
    obtain ⟨n, hn, hxn⟩ : ∃ n, m + 1 ≤ n ∧ x ∈ C' n := by
      rcases hx with hx | hx
      · exact ⟨m + 1, le_rfl, Or.inl hx⟩
      · obtain ⟨j, hj⟩ := hTA x hx
        exact ⟨m + 1 + j + 1, by omega, Or.inr (mem_biUnion
          (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) (hAA' j hj))⟩
    exact ((H n).2.2.mono (singleton_subset_iff.2 hxn)).congr isOpen_interior hm
      fun p hp ↦ hh'H m n p hn (interior_subset hp)
  · have h1 : ∀ n, (H n).1 p = h p := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [hHs n p fun h2 ↦ hp h2.1, ih]
    exact h1 (Q.find (φ p) + 1)

/-- The parts of `X` over which the equivariant maps are locally smoothable may be made smaller. -/
theorem IsLocallySmoothable.mono {T T' : Set X} {x : X}
    (h : IsLocallySmoothable G IM IN φ ψ T x) (hT : T' ⊆ T) :
    IsLocallySmoothable G IM IN φ ψ T' x := fun U hU hx ↦
  let ⟨D, hD, hDx, h1⟩ := h U hU hx
  ⟨D, hD, nhdsWithin_mono x hT hDx, h1⟩

/-- **Smoothing of equivariant maps over an orbit space with boundary.** Let `B` be a closed subset
of `X`, and let equivariant maps over `X` be locally smoothable at the points of `X \ B`, and at the
points of `B` relative to `B`. Then the conclusion of `TopComb.IsMapOver.exists_isSmoothNear` holds
for every closed set `T`: the map is changed first near `T ∩ B`, and then near the rest of `T`. -/
theorem IsMapOver.exists_isSmoothNear_of_boundary [T2Space X] [WeaklyLocallyCompactSpace X]
    [SigmaCompactSpace X] (hφ : IsOrbitMap G φ) {B : Set X} (hB : IsClosed B)
    (hloc : ∀ b, IsLocallySmoothable G IM IN φ ψ {x | b ∈ B → x ∈ B} b) {T W C : Set X}
    (hT : IsClosed T) (hW : IsOpen W) (hTW : T ⊆ W) (hC : IsClosed C) (hh : IsMapOver G φ ψ h)
    (hhC : IsSmoothNear IM IN φ h C) :
    ∃ h' : M → N, IsMapOver G φ ψ h' ∧ IsSmoothNear IM IN φ h' (C ∪ T) ∧
      ∀ p, φ p ∉ W → h' p = h p := by
  obtain ⟨h₁, hh₁, ⟨O, hO, hCO, hh₁O⟩, hh₁h⟩ := hh.exists_isSmoothNear hφ (hT.inter hB) hW
    (inter_subset_left.trans hTW) hC
    (fun x hx ↦ (hloc x).mono fun y hy _ ↦ hy.2) hhC
  obtain ⟨C₂, hC₂, hCC₂, hC₂O⟩ := normal_exists_closure_subset (hC.union (hT.inter hB)) hO hCO
  have hT₂ : ∀ x ∈ T \ C₂, x ∉ B := fun x hx hxB ↦ hx.2 (hCC₂ (Or.inr ⟨hx.1, hxB⟩))
  obtain ⟨h₂, hh₂, hh₂C, hh₂h⟩ := hh₁.exists_isSmoothNear hφ (hT.sdiff hC₂) hW
    (sdiff_subset.trans hTW) isClosed_closure
    (fun x hx ↦ (hloc x).mono fun y hy hxB ↦ absurd hxB (hT₂ x hx)) ⟨O, hO, hC₂O, hh₁O⟩
  refine ⟨h₂, hh₂, hh₂C.mono ?_, fun p hp ↦ (hh₂h p hp).trans (hh₁h p hp)⟩
  rintro x (hx | hx)
  · exact Or.inl (subset_closure (hCC₂ (Or.inl hx)))
  · by_cases hx2 : x ∈ C₂
    · exact Or.inl (subset_closure hx2)
    · exact Or.inr ⟨hx, hx2⟩

end TopComb
