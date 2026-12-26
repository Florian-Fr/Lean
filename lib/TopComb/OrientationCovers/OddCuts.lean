module

public import TopComb.OddFunctionTubes.InvolutionCut
public import TopComb.OddFunctionTubes.SubsetParam
public import TopComb.OrientationCovers.OddFunctions
public import TopComb.OrientationCovers.RegularCombinations

@[expose] public section

/-!
# Regular odd functions and cut data on a double cover

Let `Y` be a compact subset of a finite-dimensional space with smooth parametrizations near each of
its points, and `p : Y' → Y` a double cover with the free involution `τ`. There is an odd function
on `Y'` that is a coordinate of a chart near each of its zeros
(`TopComb.OrientationCovers.exists_odd_regular`): a linear combination of finitely many odd
functions without common zeros, with coefficients that are regular in the sense of Sard's theorem.

An odd function `h` of this kind on a compact space gives cut data without an invariant part and
without a neighbourhood of infinity, with `low = {h < δ}` and `core = {h < -δ}`, and for small `δ`
the restriction from `low` to `core` is injective in cohomology with any coefficients and in any
degree (`TopComb.OrientationCovers.exists_cut_of_odd`).
-/

noncomputable section

open Set Topology Filter MeasureTheory Module

open scoped ContDiff InnerProductSpace

open TopComb.OddFunctionTubes TopComb.InvolutionSignature

namespace TopComb.OrientationCovers

section Regular

variable {Y' V T : Type} [TopologicalSpace Y'] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {Y : Set V} {p : C(Y', Y)} {τ : C(Y', Y')}

/-- **Regular odd functions on a double cover** of a compact subset with smooth parametrizations:
there is an odd function that is a coordinate of a chart near each of its zeros. -/
theorem exists_odd_regular (hY : IsCompact Y) (hYs : ∀ y ∈ Y,
    ∃ P : OpenPartialHomeomorph T Y, IsSubsetParam Y y P) (h : IsFreeDoubleCover p τ) :
    ∃ f : C(Y', ℝ), (∀ x, f (τ x) = -f x) ∧ ∀ x, f x = 0 →
      HasFlatChart (fun q : Y' × ℝ => (f q.1 : ℂ) + q.2 * Complex.I) (x, 0) := by
  classical
  have := isCompact_iff_compactSpace.1 hY
  obtain ⟨n, β, γ, hβ, hβ₀, hγ, hγβ⟩ := exists_odd_family hY h
  -- finitely many parametrizations
  have hP (y : Y) : ∃ (P : OpenPartialHomeomorph T Y) (O : Set T), IsOpen O ∧ O ⊆ P.source ∧
      (∀ t ∈ O, ContDiffAt ℝ ∞ (fun t => (P t : V)) t) ∧ y ∈ P '' O := by
    obtain ⟨P, hP⟩ := hYs y y.2
    obtain ⟨O, hO, hOo, h₀⟩ := eventually_nhds_iff.1
      (hP.eventually_contDiffAt.and (P.open_source.mem_nhds hP.zero_mem))
    exact ⟨P, O, hOo, fun t ht => (hO t ht).2, fun t ht => (hO t ht).1, 0, h₀,
      Subtype.ext hP.apply_zero⟩
  choose P O hOo hOP hOs hyO using hP
  obtain ⟨S, hS⟩ := CompactSpace.elim_nhds_subcover (fun y => P y '' O y) fun y =>
    ((P y).isOpen_image_of_subset_source (hOo y) (hOP y)).mem_nhds (hyO y)
  -- the local forms of the odd functions
  let G := EuclideanSpace ℝ (Fin n)
  let g (y : Y) (s : Fin n → ℤˣ) (t : T) : G :=
    WithLp.toLp 2 fun i => ((s i : ℤ) : ℝ) * β i (P y t)
  have hg (y s) (t) (ht : t ∈ O y) : ContDiffAt ℝ ∞ (g y s) t := by
    refine contDiffAt_euclidean.2 fun i => ?_
    exact contDiffAt_const.mul ((hβ i).contDiffAt.comp t (hOs y t ht))
  have hg₀ (y s) (t) (_ : t ∈ O y) : g y s t ≠ 0 := fun h₀ => by
    obtain ⟨i, hi⟩ := hβ₀ (P y t) (P y t).2
    have h₁ : ((s i : ℤ) : ℝ) * β i (P y t) = 0 := congrArg (fun v : G => v i) h₀
    rcases mul_eq_zero.1 h₁ with h₂ | h₂
    · exact (s i).ne_zero (by exact_mod_cast h₂)
    · exact hi h₂
  let μ : Measure G := Measure.addHaar
  let bad (y : Y) (s : Fin n → ℤˣ) : Set G :=
    {v | ∃ t ∈ O y, ⟪v, g y s t⟫_ℝ = 0 ∧ fderiv ℝ (fun t => ⟪v, g y s t⟫_ℝ) t = 0}
  have hbad : μ (⋃ y ∈ S, ⋃ s, bad y s) = 0 := by
    refine (measure_biUnion_null_iff S.countable_toSet).2 fun y _ => measure_iUnion_null fun s => ?_
    exact measure_singular_inner_eq_zero μ (hg y s) (hg₀ y s)
  obtain ⟨v, -, hv⟩ : ∃ v ∈ (univ : Set G), v ∉ ⋃ y ∈ S, ⋃ s, bad y s :=
    Set.not_subset.1 fun h' =>
      isOpen_univ.measure_ne_zero μ univ_nonempty (measure_mono_null h' hbad)
  refine ⟨∑ i, v i • γ i, fun x => ?_, fun x hx => ?_⟩
  · simp [hγ]
  -- near a zero
  choose s hs using fun i => hγβ i x
  have h₁ : p x ∈ ⋃ y ∈ S, P y '' O y := hS ▸ mem_univ _
  obtain ⟨y, hy, t, ht, htx⟩ := mem_iUnion₂.1 h₁
  obtain ⟨e₁, hxe, he₁⟩ := h.isCoveringMap.isLocalHomeomorph x
  let e : OpenPartialHomeomorph Y' T := e₁.trans (P y).symm
  have hxs : x ∈ e.source := by
    refine ⟨hxe, ?_⟩
    change e₁ x ∈ (P y).target
    rw [← he₁, ← htx]
    exact (P y).map_source (hOP y ht)
  have hex : e x = t := by
    change (P y).symm (e₁ x) = t
    rw [← he₁, ← htx]
    exact (P y).left_inv (hOP y ht)
  have hloc : (⇑(∑ i, v i • γ i) ∘ e.symm) =ᶠ[𝓝 (e x)] fun t => ⟪v, g y s t⟫_ℝ := by
    have h₂ : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have h := e.symm.continuousAt (x := e x) (e.map_source hxs)
      rwa [ContinuousAt, e.left_inv hxs] at h
    filter_upwards [h₂.eventually (eventually_all.2 hs),
      e.open_target.mem_nhds (e.map_source hxs)] with t' ht' ht''
    have h₃ : p (e.symm t') = P y t' := by
      change p (e₁.symm (P y t')) = P y t'
      rw [he₁]
      exact e₁.right_inv ht''.2
    have h₄ : (∑ i, v i • γ i) (e.symm t') = ∑ i, v i * γ i (e.symm t') := by simp
    refine h₄.trans ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht' i, h₃]
    exact mul_comm _ _
  have hx' : ⟪v, g y s t⟫_ℝ = 0 := by
    rw [← hex]
    refine hloc.self_of_nhds.symm.trans ?_
    exact (congrArg _ (e.left_inv hxs)).trans hx
  have hd : fderiv ℝ (fun t => ⟪v, g y s t⟫_ℝ) t ≠ 0 := fun h₂ =>
    hv (mem_iUnion₂.2 ⟨y, hy, mem_iUnion.2 ⟨s, t, ht, hx', h₂⟩⟩)
  have hd' : HasStrictFDerivAt (fun t => ⟪v, g y s t⟫_ℝ) (fderiv ℝ (fun t => ⟪v, g y s t⟫_ℝ) t)
      (e x) := by
    rw [hex]
    have h₂ : ContDiffAt ℝ ∞ (fun t => ⟪v, g y s t⟫_ℝ) t := contDiffAt_const.inner ℝ (hg y s t ht)
    exact h₂.hasStrictFDerivAt_fderiv (by simp)
  exact hasFlatChart_real e hxs (hd'.congr_of_eventuallyEq hloc.symm) hd

end Regular

section Cuts

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {τ : C(X, X)} {f : C(X, ℝ)}

omit [CompactSpace X] in
/-- The empty tube. -/
theorem isTubeOf_empty (τ : C(X, X)) (f : C(X, ℝ)) :
    IsTubeOf τ f (P := Empty) (fun p => p.elim) (fun p => p.elim) (fun _ p => p) id
      (fun p => p.elim) 1 where
  pos := one_pos
  continuous_fst := continuous_of_discreteTopology
  continuous_snd := continuous_of_discreteTopology
  fst_nonneg p := p.elim
  snd_nonneg p := p.elim
  continuous_contract := continuous_snd
  contract_zero _ := rfl
  fst_contract _ p := p.elim
  snd_contract _ p := p.elim
  fst_swap p := p.elim
  snd_swap p := p.elim
  isCompact_le _ := (Set.toFinite _).isCompact
  continuousOn p := p.elim
  injOn p := p.elim
  isOpen_image O _ _ := by
    rw [Set.eq_empty_of_isEmpty O, image_empty]
    exact isOpen_empty
  apply_swap p := p.elim
  apply_eq p := p.elim

/-- The empty collar at infinity of a compact space. -/
theorem isCollarOf_empty (hτ : ∀ x, τ (τ x) = x) (hf : ∀ x, f (τ x) = -f x) :
    IsCollarOf τ f (fun _ => 0) 1 (fun x _ => x) where
  continuous_invol := τ.continuous
  invol := hτ
  continuous := f.continuous
  odd := hf
  continuous_level := continuous_const
  level_invol _ := rfl
  isCompact_le q := (isClosed_le continuous_const continuous_const).isCompact
  continuousOn := continuous_fst.continuousOn
  apply_self _ _ := rfl
  level_apply _ _ h _ := absurd h (by norm_num)
  value_apply _ _ _ _ := rfl

/-- **Cut data of a regular odd function on a compact space.** Let `τ` be an involution of a compact
Hausdorff space and `f` an odd function that is a coordinate of a chart near each of its zeros. For
small `δ > 0` the sets `low = {f < δ}` and `core = {f < -δ}` are cut data without an invariant part
and without a neighbourhood of infinity, and `core` detects the classes of `low`. -/
theorem exists_cut_of_odd [T2Space X] (hτ : ∀ x, τ (τ x) = x) (hf : ∀ x, f (τ x) = -f x)
    (hfr : ∀ x, f x = 0 → HasFlatChart (fun q : X × ℝ => (f q.1 : ℂ) + q.2 * Complex.I) (x, 0)) :
    ∃ δ₀, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ c : Cut X, c.T = τ ∧ c.part = ∅ ∧ c.fin = ∅ ∧
      c.low = {x | f x < δ} ∧ c.core = {x | f x < -δ} ∧
        ∀ (K : Type) [CommRing K] (m : ℕ), c.Detects K m := by
  have ht := isTubeOf_empty τ f
  have hc := isCollarOf_empty hτ hf
  obtain ⟨δ₀, h₁, h₂, h₃⟩ := ht.exists_detects hc (fun p => p.elim) fun x hx _ => hfr x hx
  have hl (x : X) : ht.level x = 2 := (ht.level_of_notMem fun ⟨p, _⟩ => p.elim).trans (by norm_num)
  refine ⟨δ₀, h₁, fun δ hδ hδ' => ?_⟩
  have hδS : 8 * δ < 1 := by linarith
  have ht' (x : X) : ht.threshold δ x = δ := ht.threshold_eq (by rw [hl]; linarith)
  refine ⟨ht.cut hc hδ hδS, rfl, eq_empty_of_forall_notMem ?_, eq_empty_of_forall_notMem ?_,
    Set.ext fun x => ?_, Set.ext fun x => ?_, fun K _ m => h₃ δ hδ hδS hδ' K m⟩
  · rintro x (hx | hx)
    · rw [hl] at hx
      linarith
    · linarith
  · intro x (hx : (1 : ℝ) + 4 < 0)
    linarith
  · change f x < ht.threshold δ x ∧ (0 : ℝ) < 1 + 3 ↔ f x < δ
    rw [ht']
    exact ⟨fun h => h.1, fun h => ⟨h, by norm_num⟩⟩
  · change (f x < -ht.threshold δ x ∧ (0 : ℝ) < 1 + 4) ∨ ((1 : ℝ) + 3 < 0 ∧ _) ↔ f x < -δ
    rw [ht']
    exact ⟨fun h => h.elim (fun h => h.1) fun h => absurd h.1 (by norm_num),
      fun h => .inl ⟨h, by norm_num⟩⟩

end Cuts

/-- **Cut data on a double cover** of a compact subset with smooth parametrizations: open sets
`low = {f < δ}` and `core = {f < -δ}` for an odd function `f`, without an invariant part and without
a neighbourhood of infinity, such that `core` detects the classes of `low` in each degree and with
any coefficients. -/
theorem IsFreeDoubleCover.exists_cut {Y' V T : Type} [TopologicalSpace Y'] [CompactSpace Y']
    [T2Space Y'] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {Y : Set V} {p : C(Y', Y)}
    {τ : C(Y', Y')} (h : IsFreeDoubleCover p τ) (hY : IsCompact Y)
    (hYs : ∀ y ∈ Y, ∃ P : OpenPartialHomeomorph T Y, IsSubsetParam Y y P) :
    ∃ c : Cut Y', c.T = τ ∧ c.part = ∅ ∧ c.fin = ∅ ∧
      ∀ (K : Type) [CommRing K] (m : ℕ), c.Detects K m := by
  obtain ⟨f, hf, hfr⟩ := exists_odd_regular hY hYs h
  obtain ⟨δ, hδ, H⟩ := exists_cut_of_odd h.invol hf hfr
  obtain ⟨c, h₁, h₂, h₃, -, -, h₄⟩ := H δ hδ le_rfl
  exact ⟨c, h₁, h₂, h₃, h₄⟩

end TopComb.OrientationCovers
