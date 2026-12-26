module

public import TopComb.FiniteOrder.SumFraming

@[expose] public section

/-!
# Connected sums of framed fillings with almost framed closed manifolds

* `TopComb.FiniteOrder.exists_sum_filling`: let `P` be a connected framed filling of `S` of
  dimension `d + 1 = 2k`, `k > 1` even, and let `N` be a closed connected oriented manifold of the
  same dimension with a framing of the complement of a finite subset. Then for both signs `σ = ±1`
  there is a framed filling of `S` with the index `τ(P) + σ τ(N)`.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Metric TopologicalSpace TauCeti.ConnectedSum Module
open TopComb.FramedManifolds TopComb.FramedSurgery TopComb.InvolutionInvariant

open scoped ContDiff Manifold

namespace TopComb.FiniteOrder

section Collars

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {d : ℕ} {c : OpenCollar X S}

/-- A space with a collared end over a nonempty space is not compact. -/
theorem noncompactSpace_of_collar [Nonempty S] (c : OpenCollar X S) : NoncompactSpace X := by
  refine not_compactSpace_iff.1 fun hX ↦ ?_
  obtain ⟨y⟩ := ‹Nonempty S›
  have : Nonempty X := ⟨c.param (0, y)⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty c.continuous_dist.continuousOn
  have h0 : 0 < min (c.dist x) c.size := lt_min (c.dist_pos x) c.size_pos
  have h1 : min (c.dist x) c.size / 2 < c.size := (half_lt_self h0).trans_le (min_le_right _ _)
  have h2 := hx (mem_univ (c.param (min (c.dist x) c.size / 2, y)))
  rw [mem_ofPred_eq, c.dist_param _ _ (half_pos h0) h1] at h2
  exact absurd h2 (not_le.2 ((half_lt_self h0).trans_le (min_le_left _ _)))

/-- Detected points outside of a collar are detected by the slices of a shorter collar. -/
theorem IsDetected.shrink {u : AbsHomology S d} {x : X} (hx : c.size ≤ c.dist x) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ c.size) (h : IsDetected c.slice u x) :
    IsDetected (c.shrink hε hε').slice u x := by
  obtain ⟨h1, h2⟩ := h
  have h3 : ∀ t y, 0 < t → t < c.size → c.param (t, y) ∈ ({x}ᶜ : Set X) := fun t y h0 h1 h ↦ by
    have h4 := c.dist_param t y h0 h1
    rw [show c.param (t, y) = x from h] at h4
    exact absurd h1 (not_lt.2 (h4 ▸ hx))
  have h4 : ε / 2 < c.size := (half_lt_self hε).trans_le hε'
  refine ⟨fun y ↦ h3 _ y (half_pos hε) h4, fun h5 ↦ h2 ?_⟩
  have h6 : ∀ s : unitInterval, 0 < (1 - (s : ℝ)) * (ε / 2) + s * (c.size / 2) ∧
      (1 - (s : ℝ)) * (ε / 2) + s * (c.size / 2) < c.size := fun s ↦ by
    have h2 := convex_Ioo 0 c.size ⟨half_pos hε, h4⟩ ⟨half_pos c.size_pos, half_lt_self c.size_pos⟩
      (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)
    simp only [smul_eq_mul] at h2
    exact h2
  have h7 : (⟨fun y ↦ ⟨(c.shrink hε hε').slice y, h3 _ y (half_pos hε) h4⟩,
      (c.shrink hε hε').slice.continuous.subtype_mk _⟩ : C(S, ({x}ᶜ : Set X))).Homotopic
      ⟨fun y ↦ ⟨c.slice y, h1 y⟩, c.slice.continuous.subtype_mk _⟩ :=
    ⟨{ toFun := fun p ↦ ⟨c.param ((1 - (p.1 : ℝ)) * (ε / 2) + p.1 * (c.size / 2), p.2),
          h3 _ _ (h6 p.1).1 (h6 p.1).2⟩
       continuous_toFun := (c.continuousOn_param.comp_continuous (by fun_prop)
          fun p ↦ h6 p.1).subtype_mk _
       map_zero_left := fun y ↦ Subtype.ext (by simp; rfl)
       map_one_left := fun y ↦ Subtype.ext (by simp; rfl) }⟩
  rw [← homMap_eq_of_homotopic h7]
  exact h5

end Collars

variable {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace S] [ChartedSpace H S] {J : ModelWithCorners ℝ F H} {q : ℕ}
  {u : AbsHomology S (q + 1)} {V W K W₁ W₂ : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [FiniteDimensional ℝ W₂]

/-- The points of a framed filling outside of the collar which are detected by the class `u`. -/
def detectedPoints {d : ℕ} {u : AbsHomology S d} (P : FramedFilling J u V W) : Set P.carrier :=
  {x | P.collar.size ≤ P.collar.dist x ∧ IsDetected P.collar.slice u x}

variable [IsManifold J ∞ S] [Nonempty S]
  {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (q + 2))) N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) ∞ N]

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

/-- **Connected sums of framed fillings with almost framed closed manifolds.** -/
theorem exists_sum_filling (P : FramedFilling J u (ℝ × K) W₁) [ConnectedSpace P.carrier]
    (hP : (detectedPoints P).Infinite) {i k : ℕ} (hi : i + 1 = k) (hi₀ : 0 < i)
    (hk : k + k = q + 1 + 1) (he : Even k) (S₁ : Subsingleton (AbsH ℝ S i))
    (S₂ : Subsingleton (AbsH ℝ S k)) (O : HomologicalOrientation N 𝔼 (q + 2))
    (hn : finrank ℝ 𝔼 = q + 2) {U : Opens N} (hU : ((U : Set N)ᶜ).Finite)
    (hN : HasFraming 𝓘(ℝ, 𝔼) U (ℝ × K) W₂) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ Q : FramedFilling J u (ℝ × K) (𝔼 × (ℝ × K)), ConnectedSpace Q.carrier ∧
      (detectedPoints Q).Infinite ∧ Q.index hk = P.index hk + σ * cupIndex hk (topEval O hn) := by
  have hE : 1 < Module.rank ℝ 𝔼 := by
    rw [← finrank_eq_rank, hn]
    exact_mod_cast Nat.lt_add_left q one_lt_two
  -- the ball in the filling
  obtain ⟨x₁, hx₁, hx₁'⟩ := hP.nonempty
  let ε : ℝ := P.collar.size / 2
  have hε : 0 < ε := half_pos P.collar.size_pos
  have hε' : ε ≤ P.collar.size := half_le_self P.collar.size_pos.le
  let U₁ : Opens P.carrier :=
    ⟨{x | ε < P.collar.dist x}, isOpen_lt continuous_const P.collar.continuous_dist⟩
  obtain ⟨e₁', h0, -, -, h₁, d₁⟩ := exists_ball_subset (E := 𝔼) U₁
    ⟨x₁, (half_lt_self P.collar.size_pos).trans_le hx₁⟩
  let e₁ : 𝔼 → P.carrier := ((↑) : U₁ → P.carrier) ∘ e₁'
  have he₁ : e₁ 0 = x₁ := congrArg Subtype.val h0
  have hK : ∀ v, ε ≤ P.collar.dist (e₁ v) := fun v ↦ (e₁' v).2.le
  let c := P.collar.shrink hε hε'
  have hd : Disjoint c.collarSet (range e₁) := disjoint_left.2 fun x hx ⟨v, hv⟩ ↦
    absurd (hK v) (not_le.2 (by rw [hv]; exact hx))
  have hu : homMap c.slice (q + 1) u = 0 := (P.shrink hε hε').homMap_slice
  have := noncompactSpace_of_collar P.collar
  obtain ⟨ν₀, hν₀⟩ := (P.shrink hε hε').exists_functional
  have hg : IsGoodPoint c.collarSet ν₀ (e₁ 0) := by
    rw [he₁]
    refine (hx₁'.shrink hx₁ hε hε').isGoodPoint 𝔼 hn hu (fun x hx h ↦ ?_) hν₀
    rw [show x = x₁ from h] at hx
    exact absurd (hε'.trans hx₁) (not_le.2 hx)
  -- the ball in the closed manifold
  obtain ⟨y₀, hy₀⟩ : ∃ y, y ∈ U := by
    obtain ⟨y⟩ := (inferInstance : Nonempty N)
    obtain ⟨f, -, hf, -⟩ := exists_isOpenEmbedding_isLocalDiffeomorph (F := 𝔼) (n := ⊤) y
    have := Infinite.of_injective f hf.injective
    by_contra! h
    exact infinite_univ (hU.subset fun y _ ↦ h y)
  obtain ⟨e₂, -, h₂, d₂, h₂', d₂'⟩ := exists_ball_subset (E := 𝔼) U ⟨y₀, hy₀⟩
  obtain ⟨r, hr⟩ := exists_ball_index h₁ h₂' hd hg O hn hk (by omega) hσ
  let e : 𝔼 → U := e₂ ∘ r
  have k₂ : IsOpenEmbedding e := h₂.comp r.toHomeomorph.isOpenEmbedding
  have k₂' : IsOpenEmbedding (((↑) : U → N) ∘ e) := h₂'.comp r.toHomeomorph.isOpenEmbedding
  have l₂ : IsLocalDiffeomorph 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ e :=
    d₂.comp_continuousLinearEquiv r.toContinuousLinearEquiv
  have l₂' : IsLocalDiffeomorph 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) ∞ (((↑) : U → N) ∘ e) :=
    d₂'.comp_continuousLinearEquiv r.toContinuousLinearEquiv
  -- the connected sum
  let X := ConnectedSum e₁ (((↑) : U → N) ∘ e)
  let _ : ChartedSpace 𝔼 X := chartedSpace (H := 𝔼) h₁ k₂'
  have : IsManifold 𝓘(ℝ, 𝔼) ∞ X := isManifold (n := ⊤) h₁ k₂' d₁ l₂'
  have : T2Space X := t2Space h₁ k₂'
  have : ConnectedSpace X := connectedSpace hE h₁ k₂'
  have : SecondCountableTopology X := (isOpenQuotientMap_mk h₁ k₂').secondCountableTopology
  obtain ⟨c', hc', sc', D₁, D₂, -, D₄⟩ :=
    exists_collar_connectedSum h₁ k₂' d₁ l₂' P.collar P.isSmooth hε hε' hK
  obtain ⟨θ, hθ⟩ := hasFraming_connectedSum_of_finite_compl hE hU ⟨P.framing, P.isFraming⟩ hN h₁ k₂
    k₂' d₁ l₂ l₂' c' sc'
  let q₁ := collapseLeft h₁ k₂'
  have hs : ∀ y, ∃ hx : c.slice y ∈ puncture e₁, c'.slice y = inl _ _ ⟨c.slice y, hx⟩ := fun y ↦ by
    have h := D₄ (ε / 2) y (half_pos hε) (half_lt_self hε)
    rwa [show c'.param (ε / 2, y) = c'.slice y by rw [← hc']; rfl] at h
  have hq : q₁.comp c'.slice = c.slice := ContinuousMap.ext fun y ↦ by
    obtain ⟨hx, h⟩ := hs y
    exact (congrArg q₁ h).trans (collapseLeft_inl h₁ k₂' _)
  have hb : homMap c'.slice (q + 1) u = 0 :=
    homMap_inl_eq_zero O hn (by omega) h₁ k₂' (fun y ↦ (hs y).choose) (fun y ↦ (hs y).choose_spec)
      u hu
  have hset : c'.collarSet = q₁ ⁻¹' c.collarSet := by
    ext z
    change c'.dist z < c'.size ↔ P.collar.dist (q₁ z) < ε
    rw [hc']
    obtain ⟨x, rfl⟩ | ⟨y, hy⟩ := mem_range_inl_or_inr z
    · rw [D₁, show q₁ (inl _ _ x) = x from collapseLeft_inl h₁ k₂' x, min_lt_iff,
        or_iff_left (lt_irrefl _)]
    · obtain ⟨v, hv⟩ := (collapseLeft_mem_range_iff h₁ k₂').2 ⟨y, hy⟩
      rw [show q₁ z = e₁ v from hv.symm, ← hy, D₂]
      exact iff_of_false (lt_irrefl _) (not_lt.2 (hK v))
  let Q : FramedFilling J u (ℝ × K) (𝔼 × (ℝ × K)) :=
    { carrier := X
      collar := c'
      isSmooth := sc'
      framing := θ
      isFraming := hθ
      homMap_slice := hb }
  refine ⟨Q, ‹ConnectedSpace X›, ?_, ?_⟩
  · -- the detected points outside of the ball
    have h1 := ((hP.sdiff (finite_singleton x₁)).preimage (f := ((↑) : puncture e₁ → P.carrier))
      fun x hx ↦ ⟨⟨x, mem_puncture.2 fun h ↦ hx.2 (h.trans he₁)⟩, rfl⟩).image
      (isOpenEmbedding_inl h₁ k₂').injective.injOn
    refine h1.mono ?_
    rintro _ ⟨x, ⟨⟨hx, hx'⟩, -⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · change c'.size ≤ c'.dist _
      rw [hc', D₁]
      exact le_min (hε'.trans hx) le_rfl
    · have h2 : IsDetected (q₁.comp c'.slice) u x := hq ▸ hx'.shrink hx hε hε'
      refine h2.of_comp q₁ (collapseLeft_inl h₁ k₂' x) fun z hz ↦ ?_
      have h3 : ∀ x' : puncture e₁, q₁ (inl e₁ _ x') = x →
          inl e₁ (((↑) : U → N) ∘ e) x' = inl e₁ (((↑) : U → N) ∘ e) x := fun x' h ↦
        congrArg _ (Subtype.ext ((collapseLeft_inl h₁ k₂' x').symm.trans h))
      obtain ⟨x', rfl⟩ | ⟨y, rfl⟩ := mem_range_inl_or_inr z
      · exact h3 x' hz
      · by_cases hy : (y : N) ∈ range (((↑) : U → N) ∘ e)
        · obtain ⟨x', hx'⟩ := (inr_mem_range_inl_iff h₁ k₂').2 hy
          rw [← hx'] at hz ⊢
          exact h3 x' hz
        · refine absurd ?_ (mem_puncture.1 x.2)
          exact hz.symm.trans ((collapseLeft_inr h₁ k₂' y).trans (flipBall_of_notMem hy))
  · obtain ⟨ν, hν⟩ := Q.exists_functional
    have v₁ : Subsingleton (AbsH ℝ c.collarSet i) := c.subsingleton_collarSet S₁
    have v₂ : Subsingleton (AbsH ℝ c.collarSet k) := c.subsingleton_collarSet S₂
    have f₁ := finiteDimensional_absH_of_collar 𝔼 P.collar k
    have f₂ := finiteDimensional_absH ℝ N 𝔼 k
    have key : ∀ (B : Set X) (hB : B = q₁ ⁻¹' c.collarSet) (ν : PairH ℝ X B (q + 2) →ₗ[ℝ] ℝ),
        HasBoundaryValue ν c'.slice (fun φ ↦ cycleValue φ u) → pairIndex B hk ν =
          pairIndex c.collarSet hk ν₀ + σ * cupIndex hk (topEval O hn) := by
      rintro _ rfl ν hν
      have h1 : HasBoundaryValue (ν ∘ₗ pairPull q₁ (mapsTo_preimage _ _) (q + 2)) c.slice
          fun φ ↦ cycleValue φ u := hq ▸ hν.comp_pairPull q₁ (mapsTo_preimage _ _)
      have := subsingleton_absH_of_noncompact (k := ℝ) (X := P.carrier) 𝔼 hn
      have h2 := h1.eq hν₀
      refine (pairIndex_connectedSum h₁ k₂' c.isOpen_collarSet hd hi hi₀ hk v₁ v₂ ν).trans ?_
      exact congrArg₂ (· + ·) (congrArg (pairIndex c.collarSet hk) h2) (hr k₂' ν h2)
    rw [Q.index_eq_pairIndex hi hk he S₁ S₂ hν, ← (P.shrink hε hε').index_eq_index P
      (P.agree_shrink hε hε') hi hk he S₁ S₂,
      (P.shrink hε hε').index_eq_pairIndex hi hk he S₁ S₂ hν₀]
    exact key _ hset ν hν

end TopComb.FiniteOrder
