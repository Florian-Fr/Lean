module

public import TauCeti.Analysis.Calculus.Sard.OutermostStratum
public import TopComb.EquivariantHomotopy.HomotopyRepLie.RetractComplexes
public import TopComb.TransformationGroups.EquivariantTubularNeighborhood.NormalBundle
public import TopComb.TransformationGroups.SmoothApproximation.InvariantCutoff

/-!
# Homotopy types of equivariant neighbourhood retracts

Let `G` be a compact Lie group.

* `exists_retraction_superlevel`: let `V` be an orthogonal representation, `χ` an invariant
  function of class `C¹` on `V` and `c` a regular value of `χ` with compact set `{χ ≥ c}`. Then
  `{χ ≥ c}` is an equivariant retract of an open neighbourhood.
* `exists_compact_isGENR_between`: between a compact invariant set `K ⊆ V` and an invariant open
  neighbourhood `O` of `K` there is a compact `G`-ENR, whose interior contains `K`.
* `IsGENR.hasComplexType`: every `G`-ENR has the `G`-homotopy type of a `G`-complex
  (T. tom Dieck, *Transformation Groups*, II §10).

For the first statement a point `v` near `{χ = c}` with `χ(v) < c` is moved in the direction of the
gradient of `χ` at `v` until the value `c` is reached. The regular values are dense by the theorem
of Sard. A `G`-ENR is an equivariant retract of an open subset `N` of a representation, and `N` is
the union of compact `G`-ENRs, so that `exists_lift_of_exhaustion` applies.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Module
open scoped Manifold ContDiff Gradient InnerProductSpace unitInterval

namespace TopComb

universe u v

/-! ### Superlevel sets of regular values -/

section Superlevel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The derivative of `t ↦ χ(v + t w)`. -/
theorem hasDerivAt_comp_add_smul {χ : V → ℝ} (hχ : Differentiable ℝ χ) (v w : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ χ (v + s • w)) ⟪∇ χ (v + t • w), w⟫_ℝ t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ v + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add v
  have h2 := (hχ (v + t • w)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t h1
  simpa [Function.comp_def] using h2

/-- **Superlevel sets of regular values are neighbourhood retracts.** Let `χ` be a function of class
`C¹` on `V`, invariant under a group `G` which acts by linear isometries, and let `c` be a number
such that the gradient of `χ` does not vanish on `{χ = c}` and `{χ = c}` is compact. Then there are
an invariant open set `W ⊇ {χ ≥ c}` and an equivariant retraction of `W` onto `{χ ≥ c}`. -/
theorem exists_retraction_superlevel {G : Type*} [Group G] [DistribMulAction G V]
    [SMulCommClass G ℝ V] (hnorm : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) {χ : V → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hinv : ∀ (g : G) v, χ (g • v) = χ v) {c : ℝ}
    (hreg : ∀ v, χ v = c → ∇ χ v ≠ 0) (hcpt : IsCompact {v | χ v = c}) :
    ∃ (W : Set V) (r : V → V), IsOpen W ∧ {v | c ≤ χ v} ⊆ W ∧ (∀ (g : G), ∀ v ∈ W, g • v ∈ W) ∧
      ContinuousOn r W ∧ (∀ v ∈ W, c ≤ χ (r v)) ∧ (∀ v, c ≤ χ v → r v = v) ∧
        ∀ (g : G), ∀ v ∈ W, r (g • v) = g • r v := by
  classical
  have hd : Differentiable ℝ χ := hχ.differentiable one_ne_zero
  have hD : Continuous (∇ χ) := by
    have := (hχ.continuous_fderiv one_ne_zero)
    exact (InnerProductSpace.toDual ℝ V).symm.continuous.comp this
  -- the gradient is equivariant
  have hDG (g : G) (v : V) : ∇ χ (g • v) = g • ∇ χ v := by
    have hin (x y : V) : ⟪g • x, g • y⟫_ℝ = ⟪x, y⟫_ℝ := by
      have h1 := hnorm g (x + y)
      have h2 := norm_add_sq_real (g • x) (g • y)
      have h3 := norm_add_sq_real x y
      rw [← smul_add, h1, hnorm, hnorm] at h2
      linarith
    refine ext_inner_right ℝ fun w ↦ ?_
    have h1 := hasDerivAt_comp_add_smul hd (g • v) w 0
    have h2 := hasDerivAt_comp_add_smul hd v (g⁻¹ • w) 0
    have h3 : (fun s : ℝ ↦ χ (g • v + s • w)) = fun s : ℝ ↦ χ (v + s • g⁻¹ • w) := by
      funext s
      rw [← hinv g (v + s • g⁻¹ • w), smul_add, smul_comm g s, smul_inv_smul]
    rw [h3] at h1
    have h4 := h1.unique h2
    rw [zero_smul, zero_smul, add_zero, add_zero] at h4
    rw [h4, ← hin, smul_inv_smul]
  -- the derivative of `χ` along the line through `v` in the direction of the gradient at `v`
  let Q : V × ℝ → ℝ := fun p ↦ ⟪∇ χ (p.1 + p.2 • ∇ χ p.1), ∇ χ p.1⟫_ℝ
  have hQ : Continuous Q := by fun_prop
  let F : V × ℝ → ℝ := fun p ↦ χ (p.1 + p.2 • ∇ χ p.1)
  have hF : Continuous F := hχ.continuous.comp (by fun_prop)
  have hF0 (v : V) : F (v, 0) = χ v := by simp [F]
  have hFG (g : G) (v : V) (t : ℝ) : F (g • v, t) = F (v, t) := by
    change χ (g • v + t • ∇ χ (g • v)) = _
    rw [hDG, ← smul_comm g t, ← smul_add, hinv]
  have hQG (g : G) (v : V) (t : ℝ) : Q (g • v, t) = Q (v, t) := by
    have h1 := hasDerivAt_comp_add_smul hd (g • v) (∇ χ (g • v)) t
    have h2 := hasDerivAt_comp_add_smul hd v (∇ χ v) t
    have h3 : (fun s : ℝ ↦ χ (g • v + s • ∇ χ (g • v))) = fun s : ℝ ↦ χ (v + s • ∇ χ v) :=
      funext fun s ↦ hFG g v s
    rw [h3] at h1
    exact h1.unique h2
  have hmono {δ : ℝ} (v : V) (h : ∀ t ∈ Icc 0 δ, 0 < Q (v, t)) :
      StrictMonoOn (fun t ↦ F (v, t)) (Icc 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 δ) (hF.comp (by fun_prop)).continuousOn
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have h1 : HasDerivAt (fun s : ℝ ↦ F (v, s)) (Q (v, t)) t :=
      hasDerivAt_comp_add_smul hd v (∇ χ v) t
    rw [h1.deriv]
    exact h t (Ioo_subset_Icc_self ht)
  -- a uniform length `δ`
  obtain ⟨δ, hδ, hδQ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ v, χ v = c → ∀ t ∈ Icc 0 δ, 0 < Q (v, t) := by
    have h1 : {v | χ v = c} ×ˢ {(0 : ℝ)} ⊆ Q ⁻¹' Ioi 0 := by
      rintro ⟨v, t⟩ ⟨hv, ht⟩
      obtain rfl : t = 0 := ht
      change 0 < ⟪∇ χ (v + (0 : ℝ) • ∇ χ v), ∇ χ v⟫_ℝ
      rw [zero_smul, add_zero]
      exact real_inner_self_pos.2 (hreg v hv)
    obtain ⟨A, B, -, hB, hA, h0B, hAB⟩ := generalized_tube_lemma hcpt isCompact_singleton
      (isOpen_Ioi.preimage hQ) h1
    obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB 0 (h0B rfl)
    refine ⟨ε / 2, half_pos hε, fun v hv t ht ↦ hAB ⟨hA hv, hεB ?_⟩⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2]
  -- the neighbourhood of the level set
  let W₁ : Set V := {v | (∀ t ∈ Icc 0 δ, 0 < Q (v, t)) ∧ c < F (v, δ)}
  have hW₁ : IsOpen W₁ := by
    have h1 : IsOpen {v : V | c < F (v, δ)} := isOpen_lt continuous_const
      (hF.comp (by fun_prop : Continuous fun v : V ↦ (v, δ)))
    refine IsOpen.inter (s := {v : V | ∀ t ∈ Icc 0 δ, 0 < Q (v, t)}) ?_ h1
    refine isOpen_iff_mem_nhds.2 fun v hv ↦ ?_
    obtain ⟨A, B, hA, -, hvA, hB, hAB⟩ := generalized_tube_lemma (isCompact_singleton (x := v))
      (isCompact_Icc (a := 0) (b := δ)) (isOpen_Ioi.preimage hQ) (by
        rintro ⟨w, t⟩ ⟨hw, ht⟩
        obtain rfl : w = v := hw
        exact hv t ht)
    exact Filter.mem_of_superset (hA.mem_nhds (hvA rfl)) fun w hw t ht ↦ hAB ⟨hw, hB ht⟩
  have hW₁G (g : G) (v : V) (hv : v ∈ W₁) : g • v ∈ W₁ :=
    ⟨fun t ht ↦ (hQG g v t).symm ▸ hv.1 t ht, (hFG g v δ).symm ▸ hv.2⟩
  have hS (v : V) (hv : χ v = c) : v ∈ W₁ := by
    refine ⟨hδQ v hv, ?_⟩
    have h1 := hmono v (hδQ v hv) (left_mem_Icc.2 hδ.le) (right_mem_Icc.2 hδ.le) hδ
    change F (v, 0) < F (v, δ) at h1
    rwa [hF0, hv] at h1
  -- the length of the segment
  let P : V → ℝ → Prop := fun v t ↦ (t = 0 ∧ c ≤ χ v) ∨ F (v, t) = c
  have huniq (v : V) (hv : v ∈ W₁) {t t' : ℝ} (ht : t ∈ Icc 0 δ) (ht' : t' ∈ Icc 0 δ) (h : P v t)
      (h' : P v t') : t = t' := by
    have hm := hmono v hv.1
    have key {t : ℝ} (ht : t ∈ Icc 0 δ) (hc : c ≤ χ v) (h : F (v, t) = c) : t = 0 := by
      by_contra hne
      have h1 := hm (left_mem_Icc.2 hδ.le) ht (lt_of_le_of_ne ht.1 (Ne.symm hne))
      change F (v, 0) < F (v, t) at h1
      rw [hF0, h] at h1
      exact absurd h1 (not_lt.2 hc)
    rcases h with ⟨rfl, h⟩ | h <;> rcases h' with ⟨rfl, h'⟩ | h'
    · rfl
    · exact (key ht' h h').symm
    · exact key ht h' h
    · exact hm.injOn ht ht' (h.trans h'.symm)
  have hex (v : V) (hv : v ∈ W₁) : ∃ t : Icc (0 : ℝ) δ, P v t := by
    rcases le_total c (χ v) with hc | hc
    · exact ⟨⟨0, left_mem_Icc.2 hδ.le⟩, .inl ⟨rfl, hc⟩⟩
    · obtain ⟨t, ht, h⟩ := intermediate_value_Icc hδ.le
        (f := fun t ↦ F (v, t)) (hF.comp (by fun_prop)).continuousOn
        ⟨(hF0 v).trans_le hc, hv.2.le⟩
      exact ⟨⟨t, ht⟩, .inr h⟩
  let τ : W₁ → Icc (0 : ℝ) δ := fun v ↦ (hex v v.2).choose
  have hτ (v : W₁) : P v (τ v) := (hex v v.2).choose_spec
  have hτc : Continuous τ := by
    refine continuous_of_isClosed_graph ?_
    have : τ.graph = {p : W₁ × Icc (0 : ℝ) δ | ((p.2 : ℝ) = 0 ∧ c ≤ χ p.1) ∨
        F (p.1, p.2) = c} := by
      ext ⟨v, t⟩
      refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext (huniq v v.2 (τ v).2 t.2 (hτ v) h)⟩
      obtain rfl : τ v = t := h
      exact hτ v
    rw [this]
    have h1 : IsClosed {p : W₁ × Icc (0 : ℝ) δ | (p.2 : ℝ) = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    have h2 : IsClosed {p : W₁ × Icc (0 : ℝ) δ | c ≤ χ p.1} :=
      isClosed_le continuous_const (hχ.continuous.comp (by fun_prop))
    have h3 : IsClosed {p : W₁ × Icc (0 : ℝ) δ | F (p.1, p.2) = c} :=
      isClosed_eq (hF.comp (by fun_prop :
        Continuous fun p : W₁ × Icc (0 : ℝ) δ ↦ ((p.1 : V), (p.2 : ℝ)))) continuous_const
    exact (h1.inter h2).union h3
  let T : V → ℝ := fun v ↦ if hv : v ∈ W₁ then τ ⟨v, hv⟩ else 0
  have hT (v : V) (hv : v ∈ W₁) : T v = τ ⟨v, hv⟩ := dite_eq_left hv
  have hT0 (v : V) (hv : c ≤ χ v) : T v = 0 := by
    by_cases h : v ∈ W₁
    · exact (hT v h).trans (huniq v h (τ _).2 (left_mem_Icc.2 hδ.le) (hτ _) (.inl ⟨rfl, hv⟩))
    · exact dite_eq_right h
  have hTG (g : G) (v : V) : T (g • v) = T v := by
    by_cases h : v ∈ W₁
    · rw [hT v h, hT _ (hW₁G g v h)]
      refine huniq v h (τ _).2 (τ _).2 ?_ (hτ _)
      have h1 := hτ ⟨g • v, hW₁G g v h⟩
      rcases h1 with ⟨h1, h2⟩ | h1
      · exact .inl ⟨h1, (hinv g v) ▸ h2⟩
      · exact .inr ((hFG g v _).symm.trans h1)
    · have h' : g • v ∉ W₁ := fun h' ↦ h (by simpa using hW₁G g⁻¹ _ h')
      exact (show T (g • v) = 0 from dite_eq_right h').trans
        (show T v = 0 from dite_eq_right h).symm
  let r : V → V := fun v ↦ v + T v • ∇ χ v
  have hr0 (v : V) (hv : c ≤ χ v) : r v = v := by simp [r, hT0 v hv]
  refine ⟨{v | c < χ v} ∪ W₁, r, (isOpen_lt continuous_const hχ.continuous).union hW₁,
    fun v hv ↦ ?_, ?_, ?_, ?_, hr0, fun g v _ ↦ ?_⟩
  · rcases (show c ≤ χ v from hv).lt_or_eq with h | h
    · exact .inl h
    · exact .inr (hS v h.symm)
  · rintro g v (h | h)
    · exact .inl (show c < χ (g • v) from (hinv g v).symm ▸ h)
    · exact .inr (hW₁G g v h)
  · refine ContinuousOn.union_of_isOpen ?_ ?_ (isOpen_lt continuous_const hχ.continuous) hW₁
    · exact continuousOn_id.congr fun v hv ↦ hr0 v (le_of_lt hv)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr (f := fun v : W₁ ↦ (v : V) + (τ v : ℝ) • ∇ χ v) (by fun_prop)
        fun v ↦ ?_
      change _ = (v : V) + T v • ∇ χ v
      rw [hT v v.2]
  · rintro v (h | h)
    · rw [hr0 v (le_of_lt h)]
      exact le_of_lt h
    · rcases hτ ⟨v, h⟩ with ⟨-, h2⟩ | h1
      · rwa [hr0 v h2]
      · change c ≤ χ (v + T v • ∇ χ v)
        rw [hT v h]
        exact h1.ge
  · change g • v + T (g • v) • ∇ χ (g • v) = g • (v + T v • ∇ χ v)
    rw [hTG, hDG, smul_add, smul_comm g (T v)]

end Superlevel

/-! ### Exhaustion of open subsets of representations -/

section Between

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]

/-- **Compact `G`-ENRs between a compact and an open set.** Let the compact Lie group `G` act on the
finite-dimensional space `V` by linear isometries, let `K` be a compact invariant subset and `O` an
invariant open neighbourhood of `K`. There is a compact invariant subset `C ⊆ O` which contains `K`
in its interior and is a `G`-ENR. -/
theorem exists_compact_isGENR_between (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hnorm : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) {K O : Set V} (hK : IsCompact K)
    (hKG : ∀ (g : G), ∀ v ∈ K, g • v ∈ K) (hO : IsOpen O) (hOG : ∀ (g : G), ∀ v ∈ O, g • v ∈ O)
    (hKO : K ⊆ O) :
    ∃ C : SubMulAction G V, IsCompact (C : Set V) ∧ K ⊆ interior (C : Set V) ∧ (C : Set V) ⊆ O ∧
      IsGENR G C := by
  have := hG.isTopologicalGroup
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  -- a smooth invariant function which is `1` on `K` and `0` outside `O`
  obtain ⟨χ, hχ, hχG, -, -, hsupp, U, hU, -, hKU, hU1⟩ :
      ∃ χ : V → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ (g : G) x, χ (g • x) = χ x) ∧
        (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧ tsupport χ ⊆ O ∩ Metric.ball 0 R ∧
          ∃ U : Set V, IsOpen U ∧ (∀ (g : G), ∀ x ∈ U, g • x ∈ U) ∧ K ⊆ U ∧ ∀ x ∈ U, χ x = 1 := by
    obtain ⟨-, d, cs, hL⟩ := hG
    let _ := cs
    have : LieGroup (𝓡 d) ∞ G := hL
    have : ContMDiffSMul (𝓡 d) 𝓘(ℝ, V) ∞ G V := contMDiffSMul_of_continuousSMul (𝓡 d) G V
    refine exists_invariant_contMDiff_cutoff (𝓡 d) hK.isClosed hKG (hO.inter Metric.isOpen_ball)
      (fun g v hv ↦ ⟨hOG g v hv.1, ?_⟩) fun v hv ↦ ⟨hKO hv, hR hv⟩
    have h1 := hv.2
    rw [mem_ball_zero_iff] at h1 ⊢
    rwa [hnorm]
  have hχ' : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 hχ
  -- a regular value
  obtain ⟨c, hc, hc0, hc1⟩ : ∃ c, c ∈ (χ '' {x | ¬ Function.Surjective (fderiv ℝ χ x)})ᶜ ∧
      0 < c ∧ c < 1 := by
    have hdense := hχ'.dense_compl_image_criticalPoints (WithTop.coe_le_coe.2 le_top)
    obtain ⟨c, h1, h2⟩ := hdense.inter_open_nonempty (Ioo 0 1) isOpen_Ioo
      (nonempty_Ioo.2 one_pos)
    exact ⟨c, h2, h1.1, h1.2⟩
  have hreg (v : V) (hv : χ v = c) : ∇ χ v ≠ 0 := by
    intro h0
    refine hc ⟨v, fun hs ↦ ?_, hv⟩
    have h1 : fderiv ℝ χ v = 0 := by
      have h2 := (hχ'.differentiable (by simp) v).hasGradientAt.hasFDerivAt.fderiv
      rw [h2, h0, map_zero]
    obtain ⟨w, hw⟩ := hs 1
    rw [h1] at hw
    exact zero_ne_one hw
  have hcl : IsClosed {v | c ≤ χ v} := isClosed_le continuous_const hχ'.continuous
  have hsub : {v | c ≤ χ v} ⊆ O ∩ Metric.ball 0 R := fun v hv ↦
    hsupp (subset_tsupport χ (ne_of_gt (hc0.trans_le hv)))
  have hcpt : IsCompact {v | c ≤ χ v} := Metric.isCompact_of_isClosed_isBounded hcl
    (Metric.isBounded_ball.subset fun v hv ↦ (hsub hv).2)
  obtain ⟨W, r, hW, hCW, hWG, hr, hrC, hr1, hrG⟩ := exists_retraction_superlevel (G := G) hnorm
    (hχ'.of_le (by simp)) hχG hreg (hcpt.of_isClosed_subset
      (isClosed_eq hχ'.continuous continuous_const) fun v hv ↦ (show χ v = c from hv).ge)
  let C : SubMulAction G V :=
    { carrier := {v | c ≤ χ v}
      smul_mem' := fun g v hv ↦ (show c ≤ χ v from hv).trans_eq (hχG g v).symm }
  let W' : SubMulAction G V := { carrier := W, smul_mem' := fun g v hv ↦ hWG g v hv }
  refine ⟨C, hcpt, fun v hv ↦ ?_, fun v hv ↦ (hsub hv).1, ?_⟩
  · refine interior_maximal (s := {v | c ≤ χ v}) (t := U) (fun w hw ↦ ?_) hU (hKU hv)
    exact hc1.le.trans_eq (hU1 w hw).symm
  · refine ((isGENR_representation G V).of_isOpen hG W' hW).of_retract
      (i := fun v : C ↦ (⟨v, hCW v.2⟩ : W')) (p := fun v ↦ (⟨r v, hrC v v.2⟩ : C)) (by fun_prop)
      ?_ (fun v ↦ Subtype.ext (hr1 v v.2)) (fun _ _ ↦ rfl) fun g v ↦ Subtype.ext (hrG g v v.2)
    exact (continuousOn_iff_continuous_domRestrict.1 hr).subtype_mk _

/-- **Open subsets of representations are exhausted by compact `G`-ENRs.** -/
theorem exists_exhaustion_isGENR (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hnorm : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) (N : SubMulAction G V) (hN : IsOpen (N : Set V)) :
    ∃ C : ℕ → SubMulAction G N, (∀ n, IsCompact (C n : Set N)) ∧ (∀ n, IsGENR G (C n)) ∧
      (∀ n, (C n : Set N) ⊆ interior (C (n + 1))) ∧ ⋃ n, (C n : Set N) = univ := by
  have := hG.isTopologicalGroup
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  have : ContinuousSMul G N := inferInstance
  obtain ⟨f, hf, -, hfG, hfc⟩ := exists_invariant_exhaustion G N
  -- compact `G`-ENRs between `{f ≤ n}` and `{f < n + 1}`
  have key (n : ℕ) : ∃ C : SubMulAction G N, IsCompact (C : Set N) ∧ IsGENR G C ∧
      {x | f x ≤ n} ⊆ interior (C : Set N) ∧ (C : Set N) ⊆ {x | f x ≤ (n + 1 : ℕ)} := by
    obtain ⟨C, h1, h2, h3, h4⟩ := exists_compact_isGENR_between hG hnorm
      (K := (↑) '' {x : N | f x ≤ n}) (O := (↑) '' {x : N | f x < (n + 1 : ℕ)})
      ((hfc n).image continuous_subtype_val) (by
        rintro g _ ⟨x, hx, rfl⟩
        exact ⟨g • x, (hfG g x).trans_le hx, rfl⟩)
      (hN.isOpenMap_subtype_val _ (isOpen_lt hf continuous_const)) (by
        rintro g _ ⟨x, hx, rfl⟩
        exact ⟨g • x, (hfG g x).trans_lt hx, rfl⟩)
      (image_mono (ofPred_subset_ofPred.2 fun x hx ↦ hx.trans_lt (by push_cast; linarith)))
    have hCN (v : V) (hv : v ∈ C) : v ∈ N := by
      obtain ⟨x, -, rfl⟩ := h3 hv
      exact x.2
    let C' : SubMulAction G N :=
      { carrier := {x | (x : V) ∈ C}
        smul_mem' := fun g x hx ↦ C.smul_mem g hx }
    let e : C ≃ₜ C' :=
      { toFun := fun v ↦ ⟨⟨v, hCN v v.2⟩, v.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine ⟨C', ?_, h4.of_homeomorph e fun _ _ ↦ rfl, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have : CompactSpace C := isCompact_iff_compactSpace.1 h1
      exact isCompact_iff_compactSpace.2 e.compactSpace
    · exact preimage_interior_subset_interior_preimage continuous_subtype_val (h2 ⟨x, hx, rfl⟩)
    · obtain ⟨y, hy, hyx⟩ := h3 hx
      obtain rfl : y = x := Subtype.ext hyx
      exact (show f y < (n + 1 : ℕ) from hy).le
  choose C h1 h2 h3 h4 using key
  refine ⟨C, h1, h2, fun n ↦ (h4 n).trans (h3 (n + 1)), eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (f x)
  exact mem_iUnion.2 ⟨n, interior_subset (h3 n hn)⟩

end Between

/-- **`G`-ENRs have the homotopy type of `G`-complexes** (T. tom Dieck, *Transformation Groups*,
II §10). For a compact Lie group `G` every equivariant Euclidean neighbourhood retract has the
`G`-homotopy type of a `G`-complex. -/
theorem IsGENR.hasComplexType {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type u} [TopologicalSpace X]
    [MulAction G X] (hX : IsGENR G X) : HasComplexType G X := by
  have := hG.isTopologicalGroup
  have := hX.continuousSMul
  have := hX.isENR.metrizableSpace
  obtain ⟨Γ, _, _, hΓ, K, f, hf⟩ := exists_complexApproximation G X
  rcases hX with h | ⟨m, ρ, e, N, r, hρ, he, heG, hN, heN, hNG, hr, hre, hrG⟩
  · have : CompactSpace X := ⟨by rw [univ_eq_empty_iff.2 h]; exact isCompact_empty⟩
    exact IsGENR.hasComplexType_of_compactSpace hG (Or.inl h)
  let _ : DistribMulAction G (EuclideanSpace ℝ (Fin m)) :=
    { orthogonalMulAction ρ with
      smul_zero := fun g ↦ map_zero (orthogonalOp ρ g)
      smul_add := fun g ↦ map_add (orthogonalOp ρ g) }
  have : SMulCommClass G ℝ (EuclideanSpace ℝ (Fin m)) :=
    ⟨fun g c v ↦ map_smul (orthogonalOp ρ g) c v⟩
  have hc : ContinuousSMul G (EuclideanSpace ℝ (Fin m)) := continuousSMul_orthogonalMulAction ρ hρ
  let N' : SubMulAction G (EuclideanSpace ℝ (Fin m)) :=
    { carrier := N, smul_mem' := fun g v hv ↦ hNG g v hv }
  have : ContinuousSMul G N' := inferInstance
  obtain ⟨C, h1, h2, h3, h4⟩ := exists_exhaustion_isGENR hG (norm_orthogonalOp ρ) N' hN
  let b : GMap G N' X := ⟨⟨fun v ↦ r v, continuousOn_iff_continuous_domRestrict.1 hr⟩,
    fun g v ↦ hrG g v v.2⟩
  let i : GMap G X N' := ⟨⟨fun x ↦ ⟨e x, heN (mem_range_self x)⟩, he.continuous.subtype_mk _⟩,
    fun g x ↦ Subtype.ext (heG g x)⟩
  obtain ⟨s, hs⟩ := exists_lift_of_exhaustion hG f hf C h1 h2 h3 h4 b
  refine ⟨Γ, _, _, hΓ, K, gHomotopyEquivalent_of_section K f hf (s.comp i) ?_⟩
  have h5 : b.1.comp i.1 = ContinuousMap.id X := ContinuousMap.ext hre
  have h6 := hs.comp_right i
  rwa [h5] at h6

end TopComb
