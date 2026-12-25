module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.NeckMap
public import TopComb.TransformationGroups.HomotopySphereInvolutions.SumTopology
public import TopComb.TransformationGroups.HomotopySphereInvolutions.ZeroCriterion

/-!
# The connected sum of an involution and the opposite one

Let `A` be an involution of a homotopy sphere `Σ` and `φ` a positive chart. The chart `φ r`, where
`r` is the reflection in the first coordinate, is a positive chart of the opposite object `-A`. The
sum `C` of `A` and `-A` along `φ` and `φ r` is the boundary of the contractible manifold
`(Σ ∖ D) × [-1, 1]`, where `D` is a disc about the centre of `φ`, and so `C` is `L`-equivalent to
the linear involution of `Sⁿ`.

* `TopComb.SmoothInvolution.IsPositiveChart.comp_reflectFirst`: positive charts of `-A`;
* `TopComb.SmoothInvolution.IsSumAlong.lEquivalent_linear`: the sum of `A` and `-A`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

open DifferentialGeometry.Topology

namespace TopComb

/-- **Closed images of ends.** Let `e : P × ℝ → Y` be a continuous map, `P` compact, such that each
point of `Y` has a neighbourhood that contains no point `e(p, t)` with `t` large. Then the sets
`e(P × [s, ∞))` are closed. -/
theorem isClosed_image_of_escape {P Y : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Y] [T2Space Y] {e : P × ℝ → Y} (he : Continuous e)
    (h : ∀ w, ∃ T, ∀ᶠ w' in 𝓝 w, ∀ p : P × ℝ, T < p.2 → e p ≠ w') (s : ℝ) :
    IsClosed (e '' {p | s ≤ p.2}) := by
  refine isClosed_iff_clusterPt.2 fun w hw => ?_
  obtain ⟨T, hT⟩ := h w
  have hK : IsClosed (e '' (univ ×ˢ Icc s T)) :=
    ((isCompact_univ.prod isCompact_Icc).image he).isClosed
  by_contra hw'
  have h1 : w ∉ e '' (univ ×ˢ Icc s T) := fun ⟨p, hp, h⟩ => hw' ⟨p, hp.2.1, h⟩
  obtain ⟨w', ⟨h2, h3⟩, p, hp, rfl⟩ := (mem_closure_iff_nhds.1 (mem_closure_iff_clusterPt.2 hw)) _
    (hT.and (hK.isOpen_compl.mem_nhds h1))
  exact h3 ⟨p, ⟨mem_univ _, hp, not_lt.1 fun h4 => h2 p h4 rfl⟩, rfl⟩

namespace SmoothInvolution

/-- **Positive charts of the opposite object**: the composition of a positive chart with the
reflection in the first coordinate. -/
theorem IsPositiveChart.comp_reflectFirst {n k : ℕ} [NeZero n] [NeZero k] {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {A : SmoothInvolution n k M} {φ : Euc n → M} (hk : k ≤ n) (h : A.IsPositiveChart φ) :
    A.neg.IsPositiveChart (φ ∘ reflectFirst n) := by
  have hd : ∀ (v w : Euc n), (mfderiv (𝓡 n) (𝓡 n) (φ ∘ reflectFirst n) v w : Euc n) =
      mfderiv (𝓡 n) (𝓡 n) φ (reflectFirst n v) (reflectFirst n w) := fun v w =>
    (mfderiv_comp_apply v ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      (((reflectDiffeo n).isLocalDiffeomorph v).mdifferentiableAt (by simp)) w).trans
      (congrArg (mfderiv (𝓡 n) (𝓡 n) φ (reflectFirst n v)) (mfderiv_reflectDiffeo v w))
  have hflip : ∀ {m : ℕ} [NeZero m] (_ : m ≤ n) (v : Euc n),
      flipFrame (fun i => (mfderiv (𝓡 n) (𝓡 n) (φ ∘ reflectFirst n) v (stdFrame n m i) : Euc n)) =
        fun i => mfderiv (𝓡 n) (𝓡 n) φ (reflectFirst n v) (stdFrame n m i : Euc n) := by
    intro m _ hm v
    simp only [hd]
    refine (flipFrame_map ((mfderiv (𝓡 n) (𝓡 n) φ (reflectFirst n v)).toLinearMap ∘ₗ
      (reflectFirst n).toLinearMap) _).trans (funext fun i => ?_)
    exact congrArg (mfderiv (𝓡 n) (𝓡 n) φ (reflectFirst n v)) (reflectFirst_flipFrame hm i)
  refine ⟨fun v => ((reflectDiffeo n).isLocalDiffeomorph v).comp (hg := h.isLocalDiffeomorph _),
    h.injective.comp (reflectDiffeo n).injective, fun v => ?_, fun v => ?_, fun v hv => ?_⟩
  · exact (congrArg φ (linInvolution_reflectFirst v).symm).trans (h.apply_eq _)
  · exact (congrArg (A.orientation.Positive (φ (reflectFirst n v))) (hflip le_rfl v)).mpr
      (h.positive _)
  · exact (congrArg (A.fixedOrientation.Positive (φ (reflectFirst n v))) (hflip hk v)).mpr
      (h.fixedPositive _ (by rw [linInvolution_reflectFirst, hv]))

variable {n k : ℕ} [NeZero n] [NeZero k] {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] {P : Type} [TopologicalSpace P] [ChartedSpace (Euc n) P]
  [IsManifold (𝓡 n) ∞ P] {A : SmoothInvolution n k M} {C : SmoothInvolution n k P}
  {φ : Euc n → M} {j₁ j₂ : M → P}

/-- **The connected sum of an involution and the opposite one** (Bredon, *Introduction to Compact
Transformation Groups*, p. 338). Let `A` be an involution of a homotopy sphere of dimension
`n ≥ 5`, with fixed set of dimension `k`, `0 < k < n`, and let `φ` be a positive chart. The sum of
`A` and `-A` along `φ` and `φ r`, `r` the reflection in the first coordinate, is `L`-equivalent to
the linear involution of `Sⁿ`. -/
theorem IsSumAlong.lEquivalent_linear [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [T2Space P] [CompactSpace P] [SimplyConnectedSpace P] (h5 : 5 ≤ n) (hk0 : k ≠ 0) (hk : k < n)
    (hM : Nonempty (ContinuousMap.HomotopyEquiv M (USph n))) (hF : IsPreconnected {x | C x = x})
    (h : A.IsSumAlong A.neg C φ (φ ∘ reflectFirst n) j₁ j₂) :
    C.LEquivalent (SphereInvolution.linear hk0 hk.le).toSmoothInvolution := by
  classical
  have hφ := h.chart₁
  have hr0 : (φ ∘ reflectFirst n) 0 = φ 0 := congrArg φ (map_zero _)
  -- Polar coordinates about the centre of the chart.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let χ : USph m × ℝ → M := φ ∘ expPolar m
  have hχ : Injective χ := hφ.injective.comp injective_expPolar
  have hχd : IsLocalDiffeomorph (modelQ m) (𝓡 (m + 1)) ∞ χ := fun q =>
    (isLocalDiffeomorph_expPolar q).comp (hg := hφ.isLocalDiffeomorph _)
  have hp : φ 0 ∉ range χ := fun ⟨q, hq⟩ => expPolar_ne_zero q (hφ.injective hq)
  have hpolar : ∀ v : Euc (m + 1), v ≠ 0 → ∃ x u, v = expPolar m (x, u) := fun v hv =>
    ⟨_, _, (expPolar_sphNormalize hv).symm⟩
  have hinv : ∀ x u, reflectFirst (m + 1) (SphereInvolution.inversion (m + 1) (expPolar m (x, u))) =
      expPolar m (x, -u) := fun x u => by
    rw [inversion_eq, map_smul, reflectFirst_reflectFirst, norm_expPolar, expPolar, expPolar,
      smul_smul, Real.exp_neg]
    congr 1
    field_simp
  have hjj : ∀ z z' : M, z ≠ φ 0 → z' ≠ φ 0 →
      (j₁ z = j₂ z' ↔ ∃ x u, z = χ (x, u) ∧ z' = χ (x, -u)) := fun z z' hz hz' => by
    constructor
    · intro hzz
      obtain ⟨v, hv, rfl, rfl⟩ := h.eq_imp z z' hz (by rwa [hr0]) hzz
      obtain ⟨x, u, rfl⟩ := hpolar v hv
      exact ⟨x, u, rfl, congrArg φ (hinv x u)⟩
    · rintro ⟨x, u, rfl, rfl⟩
      exact (h.glue _ (expPolar_ne_zero (x, u))).trans (congrArg (fun v => j₂ (φ v)) (hinv x u))
  have hcov : ∀ c, ∃ z, z ≠ φ 0 ∧ (j₁ z = c ∨ j₂ z = c) := fun c => by
    have h1 : c ∈ j₁ '' {φ 0}ᶜ ∪ j₂ '' {(φ ∘ reflectFirst (m + 1)) 0}ᶜ := h.cover ▸ mem_univ c
    rcases h1 with ⟨z, hz, h1⟩ | ⟨z, hz, h1⟩
    · exact ⟨z, hz, .inl h1⟩
    · exact ⟨z, by rwa [mem_compl_singleton_iff, hr0] at hz, .inr h1⟩
  have hi₁ : ∀ z z', z ≠ φ 0 → z' ≠ φ 0 → j₁ z = j₁ z' → z = z' := fun z z' hz hz' =>
    h.emb₁.injOn hz hz'
  have hi₂ : ∀ z z', z ≠ φ 0 → z' ≠ φ 0 → j₂ z = j₂ z' → z = z' := fun z z' hz hz' =>
    h.emb₂.injOn (by rwa [mem_compl_singleton_iff, hr0]) (by rwa [mem_compl_singleton_iff, hr0])
  -- The embedding of the product.
  let N : M → ℝ → M × ℝ := fun z t => neckMap χ (z, Real.exp t)
  let μ : M × ℝ → M × ℝ := fun p => (p.1, -p.2)
  have hNμ : ∀ z z' t t', z ≠ φ 0 → z' ≠ φ 0 → (N z t = μ (N z' t') ↔ t = t' ∧ j₁ z = j₂ z') :=
    fun z z' t t' hz hz' => by
      rw [hjj z z' hz hz']
      exact (neckMap_eq_mirror hχ (Real.exp_pos t) (Real.exp_pos t')).trans
        (and_congr_left' Real.exp_injective.eq_iff)
  let e : P × ℝ → M × ℝ := fun q =>
    if h : ∃ z, z ≠ φ 0 ∧ j₁ z = q.1 then N h.choose q.2 else μ (N (hcov q.1).choose q.2)
  have he₁ : ∀ z t, z ≠ φ 0 → e (j₁ z, t) = N z t := fun z t hz => by
    have h1 : ∃ z', z' ≠ φ 0 ∧ j₁ z' = j₁ z := ⟨z, hz, rfl⟩
    refine (dite_eq_left h1).trans ?_
    exact congrArg (N · t) (hi₁ _ _ h1.choose_spec.1 hz h1.choose_spec.2)
  have he₂ : ∀ z t, z ≠ φ 0 → e (j₂ z, t) = μ (N z t) := fun z t hz => by
    by_cases h1 : ∃ z', z' ≠ φ 0 ∧ j₁ z' = j₂ z
    · obtain ⟨z', h2, h3⟩ := h1
      rw [← h3, he₁ z' t h2]
      exact (hNμ z' z t t h2 hz).2 ⟨rfl, h3⟩
    · refine (dite_eq_right h1).trans ?_
      have h2 := (hcov (j₂ z)).choose_spec
      exact congrArg (fun z => μ (N z t)) (hi₂ _ _ h2.1 hz
        (h2.2.resolve_left fun h3 => h1 ⟨_, h2.1, h3⟩))
  have hN : ∀ z t, z ≠ φ 0 → IsLocalDiffeomorphAt (modelQ (m + 1)) (modelQ (m + 1)) ∞
      (uncurry N) (z, t) := fun z t hz => by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.exp t := by
      simpa only [zero_add] using isLocalDiffeomorph_add_exp 0 t
    refine (((Diffeomorph.refl (𝓡 (m + 1)) M ∞).isLocalDiffeomorph z).prodMap h1).comp
      (hg := isLocalDiffeomorphAt_neckMap hχ hχd (Real.exp_pos t) ?_)
    by_cases h2 : z ∈ range χ
    · exact .inl h2
    · right
      have h3 : IsClosed (φ '' closedBall 0 (Real.exp 1)) :=
        ((isCompact_closedBall _ _).image hφ.contMDiff.continuous).isClosed
      have h3' : χ '' {q | q.2 < 1} ⊆ φ '' closedBall 0 (Real.exp 1) := by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨expPolar m q, ?_, rfl⟩
        rw [mem_closedBall_zero_iff, norm_expPolar]
        exact Real.exp_le_exp.2 (le_of_lt hq)
      intro (h4 : z ∈ closure (χ '' {q | q.2 < 1}))
      obtain ⟨v, -, h5⟩ := closure_minimal h3' h3 h4
      have h6 : v ≠ 0 := fun h0 => hz (by rw [← h5, h0])
      obtain ⟨x, u, rfl⟩ := hpolar v h6
      exact h2 ⟨(x, u), h5⟩
  have hμd : IsLocalDiffeomorph (modelQ (m + 1)) (modelQ (m + 1)) ∞ μ :=
    ((Diffeomorph.refl (𝓡 (m + 1)) M ∞).prodCongr
      (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph).isLocalDiffeomorph
  have hU : ∀ z t, z ≠ φ 0 → ∀ᶠ q : M × ℝ in 𝓝 (z, t), q.1 ≠ φ 0 := fun z t hz =>
    continuous_fst.continuousAt.eventually (isOpen_ne.mem_nhds hz)
  have hed : IsLocalDiffeomorph (modelQ (m + 1)) (modelQ (m + 1)) ∞ e := by
    rintro ⟨c, t⟩
    obtain ⟨z, hz, rfl | rfl⟩ := hcov c
    · exact IsLocalDiffeomorphAt.of_comp_right (e := Prod.map j₁ id) (x := (z, t))
        (isLocalDiffeomorphAt_congr (hN z t hz) ((hU z t hz).mono fun q hq => he₁ q.1 q.2 hq))
        ((h.emb₁.isLocalDiffeomorphAt z hz).prodMap
          ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t))
    · exact IsLocalDiffeomorphAt.of_comp_right (e := Prod.map j₂ id) (x := (z, t))
        (isLocalDiffeomorphAt_congr ((hN z t hz).comp (hg := hμd _))
          ((hU z t hz).mono fun q hq => he₂ q.1 q.2 hq))
        ((h.emb₂.isLocalDiffeomorphAt z (by rwa [mem_compl_singleton_iff, hr0])).prodMap
          ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t))
  have hNi : ∀ z z' t t', N z t = N z' t' → z = z' ∧ t = t' := fun z z' t t' hzz => by
    have h1 := Prod.mk.inj (neckMap_injOn hχ (x₁ := (z, Real.exp t)) (x₂ := (z', Real.exp t'))
      (Real.exp_pos t) (Real.exp_pos t') hzz)
    exact ⟨h1.1, Real.exp_injective h1.2⟩
  have hμi : Involutive μ := fun p => Prod.ext rfl (neg_neg _)
  have hei : Injective e := by
    rintro ⟨c, t⟩ ⟨c', t'⟩ hcc
    obtain ⟨z, hz, rfl | rfl⟩ := hcov c <;> obtain ⟨z', hz', rfl | rfl⟩ := hcov c'
    · rw [he₁ z t hz, he₁ z' t' hz'] at hcc
      obtain ⟨rfl, rfl⟩ := hNi _ _ _ _ hcc
      rfl
    · rw [he₁ z t hz, he₂ z' t' hz'] at hcc
      obtain ⟨rfl, h1⟩ := (hNμ z z' t t' hz hz').1 hcc
      rw [h1]
    · rw [he₂ z t hz, he₁ z' t' hz'] at hcc
      obtain ⟨rfl, h1⟩ := (hNμ z' z t' t hz' hz).1 hcc.symm
      rw [h1]
    · rw [he₂ z t hz, he₂ z' t' hz'] at hcc
      obtain ⟨rfl, rfl⟩ := hNi _ _ _ _ (hμi.injective hcc)
      rfl
  -- The involution.
  have hA0 : A (φ 0) = φ 0 := hφ.apply_zero
  have hAne : ∀ z, z ≠ φ 0 → A z ≠ φ 0 := fun z hz h1 => hz (by
    rw [← A.involutive z, h1, hA0])
  have hNA : ∀ z t, N (A z) t = Prod.map A id (N z t) := fun z t =>
    neckMap_comm hχ A.involutive (R := linS m k) (fun x u =>
      (hφ.apply_eq _).symm.trans (congrArg φ (expPolar_linS x u).symm)) z _
  have hec : ∀ c t, e (C c, t) = Prod.map A id (e (c, t)) := fun c t => by
    obtain ⟨z, hz, rfl | rfl⟩ := hcov c
    · rw [← h.emb₁.apply_eq z hz, he₁ z t hz, he₁ _ t (hAne z hz), hNA]
    · have h1 : j₂ (A z) = C (j₂ z) :=
        h.emb₂.apply_eq z (by rwa [mem_compl_singleton_iff, hr0])
      rw [← h1, he₂ z t hz, he₂ _ t (hAne z hz), hNA]
      rfl
  have hJ : ContMDiff (modelQ (m + 1)) (modelQ (m + 1)) ∞ (Prod.map A id : M × ℝ → M × ℝ) :=
    A.contMDiff.prodMap contMDiff_id
  -- The complement of the axis.
  let O : TopologicalSpace.Opens (M × ℝ) := ⟨{p | p.1 ≠ φ 0}, isOpen_ne.preimage continuous_fst⟩
  have heO : ∀ q : P × ℝ, q.2 ∈ (univ : Set ℝ) → e q ∈ O := fun ⟨c, t⟩ _ => by
    obtain ⟨z, hz, rfl | rfl⟩ := hcov c
    · rw [he₁ z t hz]
      exact fst_neckMap_ne hχ hp hz _
    · rw [he₂ z t hz]
      exact fst_neckMap_ne hχ hp hz _
  let J' : O → O := fun w => ⟨Prod.map A id w.1, hAne _ w.2⟩
  obtain ⟨c₀, -⟩ := C.exists_apply_eq
  have : PreconnectedSpace P := inferInstance
  obtain ⟨o, o', hE⟩ := exists_isEnd_orientation C hF (hJ.mdifferentiable (by simp)) hed hei hec
    (A.orientation.prodLine mdifferentiable_id) (A.fixedOrientation.prodLine A.mdifferentiable)
  obtain ⟨hs, e', he', hE'⟩ := hE.exists_restrict isOpen_univ O heO hJ (J' := J') (fun _ => rfl)
    ⟨e (c₀, 0), heO _ (mem_univ _)⟩
  have hO : ContractibleSpace O := by
    have h1 := contractibleSpace_compl_of_homotopySphere h5 hM (φ 0)
    let g : O ≃ₜ ({φ 0}ᶜ : Set M) × ℝ :=
      { toFun := fun w => (⟨w.1.1, w.2⟩, w.1.2)
        invFun := fun w => ⟨(w.1.1, w.2), w.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact g.contractibleSpace
  have hval : ∀ q, (e' q : M × ℝ) = e q := fun q => he' q (mem_univ _)
  have hed' : IsLocalDiffeomorph (modelQ (m + 1)) (modelQ (m + 1)) ∞ e' := fun q =>
    hE'.diffeo q (mem_univ _)
  refine lEquivalent_linear_of_end h5 hk0 hk (by simp) hs
    (fun w => Subtype.ext (Prod.ext (A.involutive _) rfl)) (hE'.mono (subset_univ (Ioi 0)))
    (fun s _ => isClosed_image_of_escape hed'.contMDiff.continuous (fun w => ?_) s) fun s _ => ?_
  · -- Points of the end with large second coordinate leave a neighbourhood of a given point.
    obtain ⟨r, hr, hwr⟩ := hφ.exists_notMem_closedBall w.2
    obtain ⟨T, hT, hTb⟩ := exists_neckMap_bound hχ (|w.1.2| + 1) (-Real.log r)
    refine ⟨T, ?_⟩
    have h1 : IsClosed (φ '' closedBall 0 r) :=
      ((isCompact_closedBall _ _).image hφ.contMDiff.continuous).isClosed
    have hc : Continuous fun w : O => w.1 := continuous_subtype_val
    filter_upwards [hc.fst.continuousAt.eventually (h1.isOpen_compl.mem_nhds hwr),
      hc.snd.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one |w.1.2|))] with w' h2 h3
    rintro ⟨c, t⟩ ht rfl
    rw [hval] at h2 h3
    have key : ∀ z, |w.1.2| + 1 ≤ |(N z t).2| ∨ (N z t).1 ∈ φ '' closedBall 0 r := fun z =>
      (hTb z _ (lt_of_lt_of_le ht ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp t)))).imp_right fun ⟨q, hq, h4⟩ => ⟨expPolar m q, by
          rw [mem_closedBall_zero_iff, norm_expPolar, ← Real.le_log_iff_exp_le hr]
          exact hq.trans_eq (neg_neg _), h4⟩
    obtain ⟨z, hz, rfl | rfl⟩ := hcov c
    · rw [he₁ z t hz] at h2 h3
      exact (key z).elim (not_le.2 h3) h2
    · rw [he₂ z t hz] at h2 h3
      refine (key z).elim (not_le.2 ?_) h2
      exact (abs_neg _).symm.trans_lt h3
  · -- The complement of the end is compact.
    set d := Real.exp s with hd
    have hd0 : 0 < d := Real.exp_pos s
    have hoe : IsClosed (e' '' {p | s < p.2})ᶜ :=
      (hed'.isOpenMap _ (isOpen_lt continuous_const continuous_snd)).isClosed_compl
    let K : Set (M × ℝ) := (φ '' ball 0 (Real.exp (-d)))ᶜ ×ˢ Icc (-(1 + d)) (1 + d)
    have hK : IsCompact K := 
      (hφ.isOpenEmbedding.isOpenMap _ isOpen_ball).isClosed_compl.isCompact.prod isCompact_Icc
    have hKO : IsCompact ((Subtype.val : O → M × ℝ) ⁻¹' K) := by
      refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 hK
      rw [Subtype.range_coe]
      exact fun w hw h1 => hw.1 ⟨0, mem_ball_self (Real.exp_pos _), h1.symm⟩
    refine hKO.of_isClosed_subset hoe fun w hw => ?_
    by_contra hwK
    have h1 : 1 + d < |w.1.2| ∨ ∃ x u, u < -d ∧ w.1.1 = χ (x, u) := by
      by_contra h2
      rw [not_or, not_lt] at h2
      refine hwK ⟨fun ⟨v, hv, h3⟩ => h2.2 ?_, abs_le.1 h2.1⟩
      obtain ⟨x, u, rfl⟩ := hpolar v fun h0 => w.2 (by rw [← h3, h0])
      rw [mem_ball_zero_iff, norm_expPolar] at hv
      exact ⟨x, u, Real.exp_lt_exp.1 hv, h3.symm⟩
    obtain ⟨z, τ, hτ, h2⟩ := exists_neckMap_eq hχ hd0 h1
    have hτ0 := hd0.trans hτ
    have hz : z ≠ φ 0 := fun h0 => by
      have h3 : (neckMap χ (z, τ)).1 = w.1.1 := h2.elim (congrArg Prod.fst) (congrArg Prod.fst)
      by_cases h4 : z ∈ range χ
      · exact hp (h0 ▸ h4)
      · rw [neckMap_of_notMem hχ fun ⟨q, _, h⟩ => h4 ⟨q, h⟩] at h3
        exact w.2 (h3.symm.trans h0)
    have ht : s < Real.log τ := (Real.lt_log_iff_exp_lt hτ0).2 hτ
    have hNz : N z (Real.log τ) = neckMap χ (z, τ) :=
      congrArg (fun τ => neckMap χ (z, τ)) (Real.exp_log hτ0)
    rcases h2 with h2 | h2
    · refine hw ⟨(j₁ z, Real.log τ), ht, Subtype.ext ?_⟩
      rw [hval, he₁ z _ hz, hNz, h2]
    · refine hw ⟨(j₂ z, Real.log τ), ht, Subtype.ext ?_⟩
      rw [hval, he₂ z _ hz, hNz, h2]
      exact Prod.ext rfl (neg_neg _)

end SmoothInvolution

end TopComb
