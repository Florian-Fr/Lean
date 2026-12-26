module

public import TopComb.FramedManifolds.Parallelizable
public import TopComb.IndexClasses.CarrierFramings

@[expose] public section

/-!
# Almost framed manifolds with a nonzero index

In each dimension `4n`, `n > 0`, there is a closed connected smooth oriented manifold with a stable
framing of the complement of a finite subset, and with a nonzero index
(`TopComb.IndexClasses.exists_almostFramed_index_ne_zero`).
-/

noncomputable section

open Set Function Topology Module Filter Manifold TauCeti TopologicalSpace
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.Geometry

open scoped ContDiff Manifold

namespace TopComb.IndexClasses

open OrBundle

section Carrier

variable {X F H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {N d : ℕ}

omit [FiniteDimensional ℝ F] in
/-- **A smooth map near the map to the base.** -/
theorem exists_smooth_base {η : OrBundle (ComplexLines N)} {c : C(X, ThomSpace η.thick.P)}
    [ChartedSpace H (zeroSet c)] (hj : ContMDiff I 𝓘(ℝ, X) ∞ (Subtype.val : zeroSet c → X)) :
    ∃ f : C(zeroSet c, ComplexLines N),
      ContMDiff I 𝓘(ℝ, Op N) ∞ (fun z ↦ lineProj N (f z)) ∧
        ∀ z, dist (η.P (f z)) (η.P (baseFst η c ⟨z, z.2.1⟩)) < 1 := by
  classical
  obtain ⟨O, r, g, H'⟩ := exists_isSmoothRetraction_lines N
  obtain ⟨δ, hδ, h⟩ := exists_near H' η.P one_pos
  let G (x : X) : Op N := if hx : x ∈ finiteSet c then lineProj N (baseFst η c ⟨x, hx⟩) else 0
  have hG (x) (hx : x ∈ finiteSet c) : G x = lineProj N (baseFst η c ⟨x, hx⟩) := dite_eq_left hx
  have hG' : ContinuousOn G (finiteSet c) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((lineProj N).comp (baseFst η c)).continuous.congr fun x ↦ (hG x x.2).symm
  obtain ⟨g₁, hg₁⟩ := exists_smooth_approx (isOpen_finiteSet c) (τ := fun _ ↦ 0) continuous_const
    hG' (fun _ _ h ↦ absurd h (lt_irrefl _)) hδ
  have h₁ (z : zeroSet c) : dist (g₁ z) (lineProj N (baseFst η c ⟨z, z.2.1⟩)) < δ :=
    hG z z.2.1 ▸ (hg₁ z z.2.1).2.1
  have h₂ (z : zeroSet c) : g₁ z ∈ O := (h _ _ (h₁ z)).choose
  have h₃ : ContMDiff I 𝓘(ℝ, Op N) ∞ fun z : zeroSet c ↦ g₁ z := fun z ↦
    (hg₁ z z.2.1).1.contMDiffAt.comp z (hj z)
  refine ⟨g.comp ⟨fun z ↦ ⟨g₁ z, h₂ z⟩, h₃.continuous.subtype_mk _⟩, fun z ↦ ?_,
    fun z ↦ (h _ _ (h₁ z)).choose_spec⟩
  refine ContMDiffAt.congr_of_eventuallyEq (((H'.contDiffOn.contDiffAt
    (H'.isOpen.mem_nhds (h₂ z))).contMDiffAt).comp z (h₃ z)) (.of_forall fun z ↦ H'.apply_eq _)

/-- **Framings outside a finite set**, for the zero sets of transverse maps to the Thom space of the
thickening of a bundle over `ℂPᴺ` that is trivialized on the complements of the lines of `(1, c)`,
`c ∈ ℂᴺ`. -/
theorem exists_finite_hasFraming {η : OrBundle (ComplexLines (N + 1))} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : ∀ a : Fin N → ℂ, ∃ Ψ : C({L // L ≠ center a}, V →L[ℝ] η.E),
      ∀ L, Injective (Ψ L) ∧ ∀ v, η.P L.1 (Ψ L v) = Ψ L v)
    {c : C(X, ThomSpace η.thick.P)} (hc : IsTransverse c)
    [CompactSpace (zeroSet c)] [ChartedSpace H (zeroSet c)] [IsManifold I ∞ (zeroSet c)]
    (hd : finrank ℝ F = N * 2) (hX : N * 2 + finrank ℝ V = finrank ℝ X)
    (hj : ContMDiff I 𝓘(ℝ, X) ∞ (Subtype.val : zeroSet c → X))
    (hi : ∀ a, Injective (mfderiv I 𝓘(ℝ, X) (Subtype.val : zeroSet c → X) a)) :
    ∃ s : Set (zeroSet c), s.Finite ∧ ∀ {M : Type} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I 1 M] (h : M → zeroSet c), IsLocalDiffeomorph I I ∞ h → (∀ z, h z ∉ s) →
        HasFraming I M V X := by
  have : IsManifold I 1 (zeroSet c) := .of_le (n := ∞) (by simp)
  obtain ⟨f, hf, hf'⟩ := exists_smooth_base hj
  obtain ⟨a, ha⟩ := exists_finite_fibre hd f.continuous (hf.mdifferentiable (by simp))
  refine ⟨_, ha, fun h hh hU ↦ ?_⟩
  obtain ⟨Ψ, hΨ⟩ := hV a
  have hv := hh.contMDiff
  refine hasFraming_of_trivialization (j := fun z ↦ (h z).1) (f := fun z ↦ f (h z))
    (Ψ := fun z ↦ Ψ ⟨f (h z), hU z⟩) hc (hj.comp hv) (fun z ↦ ?_) (fun z ↦ (h z).2)
    (fun z ↦ hf' (h z)) (Ψ.continuous.comp ((f.continuous.comp hv.continuous).subtype_mk _))
    (fun z ↦ (hΨ _).1) (fun z ↦ (hΨ ⟨_, hU z⟩).2) (by rw [hd, hX])
  have h₁ : Injective (mfderiv I I h z) := by
    rw [← hh.mfderivToContinuousLinearEquiv_coe (by simp) z]
    exact ContinuousLinearEquiv.injective _
  change Injective (mfderiv I 𝓘(ℝ, X) ((Subtype.val : zeroSet c → X) ∘ h) z)
  rw [mfderiv_comp z (hj.mdifferentiable (by simp) (h z)) (hv.mdifferentiable (by simp) z)]
  exact (hi (h z)).comp h₁

end Carrier

/-- **A component with a nonzero index** of a closed oriented manifold with a nonzero index. -/
theorem exists_component {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [ChartedSpace E Z]
    {d m : ℕ} (o : HomologicalOrientation Z E d) (hE : finrank ℝ E = d) (hm : m + m = d)
    {μ : AbsH ℝ Z d →ₗ[ℝ] ℝ} (hμ : cupIndex hm μ ≠ 0) :
    ∃ (U : Opens Z) (_ : CompactSpace U) (_ : ConnectedSpace U),
      cupIndex hm (topEval (k := ℝ) (o.comap U.isOpenEmbedding') hE) ≠ 0 := by
  have : LocallyConnectedSpace Z := ChartedSpace.locallyConnectedSpace E Z
  have : Finite (ConnectedComponents Z) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents Z)
  let U : ConnectedComponents Z → Opens Z := componentOpens
  have h₁ (c) : CompactSpace (U c) := isCompact_iff_compactSpace.1
    ((isClosed_discrete _).preimage ConnectedComponents.continuous_coe).isCompact
  have h₂ (c) : ConnectedSpace (U c) := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine isConnected_iff_connectedSpace.1 ?_
    change IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  have h₃ (c) : FiniteDimensional ℝ (AbsH ℝ (U c) m) := finiteDimensional_absH ℝ (U c) E m
  let s (c) : C(U c, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  have hs : Bijective fun z : Σ c, U c ↦ s z.1 z.2 := by
    refine ⟨?_, fun x ↦ ⟨⟨ConnectedComponents.mk x, x, rfl⟩, rfl⟩⟩
    rintro ⟨c, x, hx⟩ ⟨c', x', hx'⟩ hzw
    obtain rfl : x = x' := hzw
    obtain rfl : c = c' := hx.symm.trans hx'
    rfl
  obtain ⟨ν, -, hν⟩ := cupIndex_eq_sum s (fun c ↦ (U c).isOpenEmbedding') hs hm μ
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hν ▸ hμ)
  refine ⟨U c, h₁ c, h₂ c, fun h₀ ↦ hc ?_⟩
  have h₄ : topEval (k := ℝ) (o.comap (U c).isOpenEmbedding') hE ≠ 0 := by
    intro h₄
    obtain ⟨a, ha⟩ := (bijective_topEval (k := ℝ) (o.comap (U c).isOpenEmbedding') hE).2 1
    rw [h₄] at ha
    exact zero_ne_one ha
  obtain ⟨a, ha⟩ := exists_eq_smul (o.comap (U c).isOpenEmbedding') hE h₄ (ν c)
  rw [ha]
  exact cupIndex_smul_eq_zero hm h₀ a

/-- The trivializations of the sum of a bundle over `ℂPᴺ` with a trivial bundle, from a family of
involutions. -/
theorem exists_trivialization {N d : ℕ} (hN : N ≠ 0) {ξ : OrBundle (ComplexLines (N + 1))}
    {V : Submodule ℝ ξ.E} (hV : ∀ c : Fin N → ℂ, ∃ U : C({L // L ≠ center c}, ξ.E →L[ℝ] ξ.E),
      ∀ L, (∀ v ∈ V, ξ.P L.1 (U L v) = U L v) ∧ (∀ z, ξ.P L.1 z = z → U L z ∈ V) ∧
        ∀ v, U L (U L v) = v) :
    finrank ℝ (V × (OrBundle.triv (ComplexLines (N + 1)) d).E) = (ξ.sum (.triv _ d)).rk ∧
      ∀ a : Fin N → ℂ, ∃ Ψ : C({L // L ≠ center a},
        V × (OrBundle.triv (ComplexLines (N + 1)) d).E →L[ℝ] (ξ.sum (.triv _ d)).E),
          ∀ L, Injective (Ψ L) ∧ ∀ v, (ξ.sum (.triv _ d)).P L.1 (Ψ L v) = Ψ L v := by
  let E' := (OrBundle.triv (ComplexLines (N + 1)) d).E
  constructor
  · obtain ⟨U, hU⟩ := hV 0
    obtain ⟨L, hL⟩ : ∃ L, L ≠ center (0 : Fin N → ℂ) := ⟨center fun _ ↦ 1, fun h ↦ by
      have h₁ := (lineProj_center fun _ : Fin N ↦ (1 : ℂ)).2
      rw [h, (lineProj_center 0).2] at h₁
      exact zero_ne_one (congrFun h₁ ⟨0, by omega⟩)⟩
    rw [finrank_prod, finrank_of_involution ξ (hU ⟨L, hL⟩).1 (hU ⟨L, hL⟩).2.1 (hU ⟨L, hL⟩).2.2]
    exact congrArg (ξ.rk + ·) finrank_euclideanSpace_fin
  · intro a
    obtain ⟨U, hU⟩ := hV a
    refine ⟨⟨fun L ↦ ((U L).comp V.subtypeL).prodMap (.id ℝ E'),
      (ContinuousLinearMap.prodMapL ℝ V ξ.E E' E').continuous.comp
        ((U.continuous.clm_comp continuous_const).prodMk continuous_const)⟩, fun L ↦ ⟨?_, ?_⟩⟩
    · refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
      have h₁ : U L v.1 = 0 := congrArg Prod.fst hv
      have h₂ : v.2 = 0 := congrArg Prod.snd hv
      refine Prod.ext (Subtype.ext ?_) h₂
      exact ((hU L).2.2 v.1).symm.trans ((congrArg (U L) h₁).trans (map_zero _))
    · exact fun v ↦ Prod.ext ((hU L).1 v.1 v.1.2) rfl

/-- **A cycle with a nonzero index**, for a bundle with a nonzero class `L`. -/
theorem exists_cycle {K : Type} [TopologicalSpace K] (x : K)
    {η : OrBundle K} {N : ℕ} (hN' : Even N) (hr : N * 2 + 2 ≤ η.rk) (hη : η.L (N * 2) ≠ 0) :
    ∃ (l : ℕ) (c : C(Fin l → ℝ, ThomSpace η.thick.P)) (μ : AbsH ℝ (zeroSet c) (N * 2) →ₗ[ℝ] ℝ)
      (u : PairH ℝ (Fin l → ℝ) {0}ᶜ l), N * 2 + η.rk = l ∧ IsGenerator u ∧ IsCycle c ∧
        cupIndex (Nat.mul_two N).symm μ ≠ 0 := by
  obtain ⟨ℓ, hℓ⟩ := exists_isIndexClass (d := N * 2) η.thick hr
  have hℓ₀ : ℓ ≠ 0 := by
    rintro rfl
    exact hη ((L_eq hr (by simp) hℓ).trans (map_zero _))
  obtain ⟨k, hk, -⟩ := η.unit x
  obtain ⟨l, hl⟩ : ∃ l, N * 2 + η.rk = l + 1 := ⟨N * 2 + η.rk - 1, by omega⟩
  obtain ⟨u, hu⟩ := exists_isUnitClass (V := Fin (l + 1) → ℝ) (n := l + 1) (k := N + k)
    (by omega) (by simp)
  obtain ⟨c, hc, hc'⟩ : ∃ c : C(Fin (l + 1) → ℝ, ThomSpace η.thick.P), IsCubeCycle c ∧
      η.thick.lam hl u c ℓ ≠ 0 := by
    by_contra! H
    exact hℓ₀ (eq_zero_of_lam η hr hl hu.gen H)
  obtain ⟨μ, hμ⟩ := exists_isEval hu.gen hc.isCycle hl
  refine ⟨l + 1, c, μ, u, hl, hu.gen, hc.isCycle, fun h₀ ↦ hc' ?_⟩
  rw [← hℓ _ _ hl u c hu hc.isCycle,
    idx_eq hu.gen hc.isCycle hl (Nat.mul_two N).symm hN' hμ, h₀, Int.cast_zero]

theorem exists_orientation_zeroSet {X K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [TopologicalSpace K] {ξ : OrBundle K} {c : C(X, ThomSpace ξ.P)}
    (hc : IsTransverse c) {d r : ℕ} (h : r = ξ.rk) (hr : 0 < r) (hX : d + r = finrank ℝ X) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) (zeroSet c),
      Nonempty (HomologicalOrientation (zeroSet c) (EuclideanSpace ℝ (Fin d)) d) := by
  have key {r' : ℕ} (hF : finrank ℝ (EuclideanSpace ℝ (Fin r)) = r')
      (hr' : ∀ x, finrank ℝ (ξ.P x : ξ.E →ₗ[ℝ] ξ.E).range = r')
      {Θ : PairH ℝ (Tot ξ.P) {z | z.vec ≠ 0} r'}
      (hΘ : IsFibrewiseNonzero (EuclideanSpace ℝ (Fin r)) Θ) :
      ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) (zeroSet c),
        Nonempty (HomologicalOrientation (zeroSet c) (EuclideanSpace ℝ (Fin d)) d) := by
    subst hF
    exact hc.exists_orientation ξ.idem hr' hΘ (by simpa using hr) (by simpa using hX)
  subst h
  exact key finrank_euclideanSpace_fin ξ.finrank_range ξ.isFibrewiseNonzero

/-- The construction from a bundle over `ℂPᴺ`, for the dimension `D = 2N`. -/
theorem exists_almostFramed_of_bundle {N : ℕ} (hN' : Even N)
    {η : OrBundle (ComplexLines (N + 1))} (hr : N * 2 + 2 ≤ η.rk) (hη : η.L (N * 2) ≠ 0)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : finrank ℝ V = η.rk) (hΨ : ∀ a : Fin N → ℂ, ∃ Ψ : C({L // L ≠ center a}, V →L[ℝ] η.E),
      ∀ L, Injective (Ψ L) ∧ ∀ v, η.P L.1 (Ψ L v) = Ψ L v) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : SecondCountableTopology M) (_ : ConnectedSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (N * 2))) M) (_ : IsManifold (𝓡 (N * 2)) ∞ M)
      (O : HomologicalOrientation M (EuclideanSpace ℝ (Fin (N * 2))) (N * 2)) (U : Opens M)
      (V' : Type) (_ : NormedAddCommGroup V') (_ : NormedSpace ℝ V') (_ : FiniteDimensional ℝ V'),
      ((U : Set M)ᶜ).Finite ∧ HasFraming (𝓡 (N * 2)) U V V' ∧
        cupIndex (Nat.mul_two N).symm (topEval (k := ℝ) O (by simp)) ≠ 0 := by
  obtain ⟨l, c, μ, u, hl, hu, hc, hμ⟩ := exists_cycle (center 0) hN' hr hη
  have hl' : N * 2 + η.thick.rk = finrank ℝ (Fin l → ℝ) := by
    rw [finrank_fin_fun]
    exact hl
  have := hc.compactSpace hu
  obtain ⟨C, ⟨o'⟩⟩ := exists_orientation_zeroSet hc.isTransverse rfl
    (lt_of_lt_of_le (by omega) hr : 0 < η.thick.rk) hl'
  obtain ⟨C', hM, hj, hi⟩ := exists_isManifold_zeroSet η.thick.finrank_range hc.isTransverse hl'
  let o : HomologicalOrientation (zeroSet c) (EuclideanSpace ℝ (Fin (N * 2))) (N * 2) :=
    @HomologicalOrientation.comap _ _ _ _ _ _ _ _ _ _ C' C _ _ o' (IsOpenEmbedding.id)
  obtain ⟨W, _, _, hW⟩ := exists_component o (by simp) (Nat.mul_two N).symm hμ
  obtain ⟨s, hs, hs'⟩ := exists_finite_hasFraming hΨ hc.isTransverse (by simp)
    (by rw [hV]; exact hl') hj hi
  let U : Opens W := ⟨Subtype.val ⁻¹' sᶜ, hs.isClosed.isOpen_compl.preimage continuous_subtype_val⟩
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, _, U, _, inferInstance, inferInstance, inferInstance, ?_,
    hs' (fun z : U ↦ z.1.1) (fun z ↦ (isLocalDiffeomorph_subtype_val z).comp
      (g := (Subtype.val : W → zeroSet c)) (hg := isLocalDiffeomorph_subtype_val _)) fun z ↦ z.2,
    hW⟩
  have : (U : Set W)ᶜ = Subtype.val ⁻¹' s := ext fun _ ↦ not_not
  rw [this]
  exact hs.preimage Subtype.val_injective.injOn

/-- The construction, for the dimension `D = 2N`. -/
theorem exists_almostFramed_aux {N D : ℕ} (hN : N ≠ 0) (hN' : Even N) (hD : N + N = D) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : SecondCountableTopology M) (_ : ConnectedSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin D)) M) (_ : IsManifold (𝓡 D) ∞ M)
      (O : HomologicalOrientation M (EuclideanSpace ℝ (Fin D)) D) (U : Opens M)
      (V V' : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
      (_ : NormedAddCommGroup V') (_ : NormedSpace ℝ V') (_ : FiniteDimensional ℝ V'),
      ((U : Set M)ᶜ).Finite ∧ 1 ≤ finrank ℝ V ∧ HasFraming (𝓡 D) U V V' ∧
        cupIndex hD (topEval (k := ℝ) O (by simp)) ≠ 0 := by
  obtain rfl : D = N * 2 := by omega
  obtain ⟨ξ, hξ, V, -, hU⟩ := exists_koszulBundle hN hN'
  obtain ⟨h₁, h₂⟩ := exists_trivialization (d := N * 2) hN hU
  have hr := le_rk_sum ξ (.triv _ (N * 2)) le_rk_triv
  obtain ⟨M, i₁, i₂, i₃, i₄, i₅, i₆, i₇, O, U, V', j₁, j₂, j₃, h₃, h₄, h₅⟩ :=
    exists_almostFramed_of_bundle hN' hr hξ h₁ h₂
  exact ⟨M, i₁, i₂, i₃, i₄, i₅, i₆, i₇, O, U, _, V', _, _, inferInstance, j₁, j₂, j₃, h₃,
    by omega, h₄, h₅⟩

/-- **Almost framed manifolds with a nonzero index.** For each `n > 0` there is a closed connected
smooth oriented manifold `N` of dimension `4n` with a finite subset such that the tangent bundle of
the complement is stably trivial, and such that the index of `N` is not zero. -/
theorem exists_almostFramed_index_ne_zero {n : ℕ} (hn : 0 < n) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : SecondCountableTopology N) (_ : ConnectedSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (4 * n))) N) (_ : IsManifold (𝓡 (4 * n)) ∞ N)
      (O : HomologicalOrientation N (EuclideanSpace ℝ (Fin (4 * n))) (4 * n)) (U : Opens N)
      (V V' : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
      (_ : NormedAddCommGroup V') (_ : NormedSpace ℝ V') (_ : FiniteDimensional ℝ V'),
      ((U : Set N)ᶜ).Finite ∧ 1 ≤ finrank ℝ V ∧ HasFraming (𝓡 (4 * n)) U V V' ∧
        cupIndex (m := 2 * n) (by omega) (topEval (k := ℝ) O (by simp)) ≠ 0 :=
  exists_almostFramed_aux (by omega) (even_two_mul n) (by omega)

end TopComb.IndexClasses
