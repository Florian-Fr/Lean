module

public import TopComb.EquivariantHomotopy.StablePairs.PairTheory
public import TopComb.TransformationGroups.BasicExamples.OrbitSpaceProperties
public import TopComb.TransformationGroups.OnePointAction
public import TopComb.EquivariantHomotopy.StableTheoryLie.IntegerDegrees

/-!
# Excision for maps into the cone of a pair, for compact groups

Let `G` be a compact topological group, `(X, A)` a pair of `G`-spaces, `S ⊆ X` a `G`-subspace such
that the closure of `X ∖ S` is contained in the interior of `A`, and `V` a real representation of
`G` with a continuous action. For a compact Hausdorff pointed `G`-space `K` the inclusion
`j : (S, S ∩ A) → (X, A)` induces a bijection

`[K, S^V ∧ C((S ∩ A)⁺ → S⁺)]⁰_G → [K, S^V ∧ C(A⁺ → X⁺)]⁰_G`.

* `TopComb.StablePairs.exists_invariant_urysohn_prod`: for disjoint closed sets of `[0, 1] × K`
  which are invariant under the action on `K` there is an invariant function which separates them.
  This is Urysohn's lemma on the normal space `[0, 1] × K/G`.
* `TopComb.StablePairs.orbitNorm`: the function `v ↦ sup_g ‖g v‖` on a representation. It is
  continuous and invariant.
* `TopComb.StablePairs.sphereWhisker`: the homotopy `(t, v) ↦ v / (1 - t min(1, sup_g ‖g v‖))` of
  `S^V`, which moves a neighbourhood of `∞` to `∞`.
* `TopComb.StablePairs.isCompBijective_inclCone_of_compactGroup`: the excision property.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 150.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval Filter OnePoint MulAction

universe u v w

namespace TopComb.StablePairs

/-! ### Invariant functions -/

section Urysohn

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Urysohn's lemma for compact groups**: two disjoint closed invariant subsets of a normal
`G`-space are separated by an invariant function which is constant near the two sets. -/
theorem exists_invariant_urysohn_of_compactGroup {T : Type*} [TopologicalSpace T] [NormalSpace T]
    [MulAction G T] [ContinuousSMul G T] {D₀ D₁ : Set T} (h₀ : IsClosed D₀) (h₁ : IsClosed D₁)
    (hd : Disjoint D₀ D₁) (hG₀ : ∀ g : G, ∀ t ∈ D₀, g • t ∈ D₀)
    (hG₁ : ∀ g : G, ∀ t ∈ D₁, g • t ∈ D₁) :
    ∃ r : C(T, I), (∀ (g : G) t, r (g • t) = r t) ∧ (∀ t ∈ D₀, ∀ᶠ t' in 𝓝 t, r t' = 0) ∧
      ∀ t ∈ D₁, ∀ᶠ t' in 𝓝 t, r t' = 1 := by
  have : NormalSpace (orbitRel.Quotient G T) := normalSpace_orbitRel_quotient
  let q : T → orbitRel.Quotient G T := Quotient.mk (orbitRel G T)
  have hq : Continuous q := continuous_quotient_mk'
  have hq' : ∀ (g : G) t, q (g • t) = q t := fun g t ↦ Quotient.sound ⟨g, rfl⟩
  have hc : ∀ D : Set T, (∀ g : G, ∀ t ∈ D, g • t ∈ D) → q ⁻¹' (q '' D) = D := by
    intro D hD
    refine subset_antisymm ?_ (subset_preimage_image q D)
    rintro t ⟨t', ht', h⟩
    obtain ⟨g, hg⟩ := Quotient.exact h
    have h2 : g⁻¹ • t' = t := by
      rw [← show g • t = t' from hg, inv_smul_smul]
    exact h2 ▸ hD g⁻¹ t' ht'
  have hcl : ∀ D : Set T, IsClosed D → (∀ g : G, ∀ t ∈ D, g • t ∈ D) → IsClosed (q '' D) :=
    fun D h hD ↦ (isQuotientMap_quotient_mk' (s := orbitRel G T)).isClosed_preimage.1
      ((hc D hD).symm ▸ h :)
  have hdis : Disjoint (q '' D₀) (q '' D₁) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ h
    have h2 : t ∈ q ⁻¹' (q '' D₁) := h
    rw [hc D₁ hG₁] at h2
    exact Set.disjoint_left.1 hd ht h2
  obtain ⟨f, hf₀, hf₁, -⟩ := exists_continuous_zero_one_of_isClosed (hcl D₀ h₀ hG₀)
    (hcl D₁ h₁ hG₁) hdis
  have hm : Continuous fun t ↦ f (q t) := f.continuous.comp hq
  refine ⟨⟨fun t ↦ projIcc 0 1 zero_le_one (3 * f (q t) - 1), continuous_projIcc.comp
    ((continuous_const.mul hm).sub continuous_const)⟩, fun g t ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact congrArg (fun x ↦ projIcc (0 : ℝ) 1 zero_le_one (3 * f x - 1)) (hq' g t)
  · filter_upwards [(isOpen_lt hm continuous_const).mem_nhds
      (show f (q t) < 1 / 3 by rw [hf₀ (mem_image_of_mem q ht)]; norm_num)] with t' ht'
    have h2 : f (q t') < 1 / 3 := ht'
    exact projIcc_of_le_left zero_le_one (by linarith)
  · filter_upwards [(isOpen_lt continuous_const hm).mem_nhds
      (show 2 / 3 < f (q t) by rw [hf₁ (mem_image_of_mem q ht)]; norm_num)] with t' ht'
    have h2 : 2 / 3 < f (q t') := ht'
    exact projIcc_of_right_le zero_le_one (by linarith)

/-- The interval with the trivial action. -/
def TrivialInterval : Type := I

instance : TopologicalSpace TrivialInterval := inferInstanceAs (TopologicalSpace I)

instance : CompactSpace TrivialInterval := inferInstanceAs (CompactSpace I)

instance : T2Space TrivialInterval := inferInstanceAs (T2Space I)

instance : MulAction G TrivialInterval where
  smul _ t := t
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : ContinuousSMul G TrivialInterval := ⟨continuous_snd⟩

/-- **Invariant functions on `[0, 1] × K`** for a compact Hausdorff `G`-space `K`: disjoint closed
sets which are invariant under the action on `K` are separated by an invariant function. -/
theorem exists_invariant_urysohn_prod {K : Type*} [TopologicalSpace K] [MulAction G K]
    [ContinuousSMul G K] [CompactSpace K] [T2Space K] {D₀ D₁ : Set (I × K)} (h₀ : IsClosed D₀)
    (h₁ : IsClosed D₁) (hd : Disjoint D₀ D₁) (hG₀ : ∀ g : G, ∀ p ∈ D₀, (p.1, g • p.2) ∈ D₀)
    (hG₁ : ∀ g : G, ∀ p ∈ D₁, (p.1, g • p.2) ∈ D₁) :
    ∃ r : C(I × K, I), (∀ s (g : G) k, r (s, g • k) = r (s, k)) ∧
      (∀ p ∈ D₀, ∀ᶠ p' in 𝓝 p, r p' = 0) ∧ ∀ p ∈ D₁, ∀ᶠ p' in 𝓝 p, r p' = 1 := by
  have : NormalSpace (TrivialInterval × K) := NormalSpace.of_compactSpace_r1Space
  have h₀' : IsClosed (X := TrivialInterval × K) D₀ := h₀
  have h₁' : IsClosed (X := TrivialInterval × K) D₁ := h₁
  obtain ⟨r, h1, h2, h3⟩ := exists_invariant_urysohn_of_compactGroup (G := G)
    (T := TrivialInterval × K) (D₀ := D₀) (D₁ := D₁) h₀' h₁' hd hG₀ hG₁
  exact ⟨r, fun s g k ↦ h1 g (s, k), h2, h3⟩

end Urysohn

/-! ### The contraction near the base point of a representation sphere -/

section Sphere

variable (G : Type*) [Group G] {V : Type*} [NormedAddCommGroup V] [DistribMulAction G V]

/-- The function `v ↦ sup_g ‖g v‖` on a representation of a compact group. -/
def orbitNorm (v : V) : ℝ := ⨆ g : G, ‖g • v‖

theorem orbitNorm_smul (g : G) (v : V) : orbitNorm G (g • v) = orbitNorm G v := by
  unfold orbitNorm
  simp_rw [smul_smul]
  exact (Equiv.mulRight g).iSup_comp (g := fun h : G ↦ ‖h • v‖)

theorem orbitNorm_zero : orbitNorm G (0 : V) = 0 := by
  unfold orbitNorm
  simp

variable (V) in
/-- The denominator `1 - t min(1, sup_g ‖g v‖)`. -/
def shrink (t : I) (v : V) : ℝ := 1 - t * min 1 (orbitNorm G v)

theorem ne_zero_of_shrink_eq_zero {t : I} {v : V} (h : shrink G V t v = 0) : v ≠ 0 := by
  rintro rfl
  rw [shrink, orbitNorm_zero, min_eq_right zero_le_one, mul_zero, sub_zero] at h
  exact one_ne_zero h

section Expand

variable [NormedSpace ℝ V]

open scoped Classical in
variable (V) in
/-- The homotopy `(t, v) ↦ v / (1 - t min(1, sup_g ‖g v‖))` of the sphere `S^V`. -/
def expand (p : I × OnePoint V) : OnePoint V :=
  OnePoint.elim p.2 ∞ fun v ↦
    if shrink G V p.1 v = 0 then ∞ else (((shrink G V p.1 v)⁻¹ • v : V) : OnePoint V)

theorem expand_infty (t : I) : expand G V (t, ∞) = ∞ := rfl

theorem expand_of_eq {t : I} {v : V} (h : shrink G V t v = 0) : expand G V (t, v) = ∞ :=
  ite_eq_left h

theorem expand_of_ne {t : I} {v : V} (h : shrink G V t v ≠ 0) :
    expand G V (t, v) = (((shrink G V t v)⁻¹ • v : V) : OnePoint V) := ite_eq_right h

end Expand

variable [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G V]

theorem continuous_orbitNorm : Continuous (orbitNorm G : V → ℝ) := by
  have h : Continuous fun p : V × G ↦ ‖p.2 • p.1‖ := (continuous_snd.smul continuous_fst).norm
  refine (isCompact_univ.continuous_sSup (f := fun (v : V) (g : G) ↦ ‖g • v‖) h).congr fun v ↦ ?_
  rw [image_univ]
  rfl

theorem norm_le_orbitNorm (v : V) : ‖v‖ ≤ orbitNorm G v := by
  have h1 : Continuous fun g : G ↦ ‖g • v‖ := (continuous_id.smul continuous_const).norm
  have h2 := le_ciSup (f := fun g : G ↦ ‖g • v‖) (isCompact_range h1).bddAbove 1
  rwa [one_smul] at h2

theorem continuous_shrink : Continuous fun p : I × V ↦ shrink G V p.1 p.2 :=
  continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_const.min ((continuous_orbitNorm G).comp continuous_snd)))

theorem shrink_le_one (t : I) (v : V) : shrink G V t v ≤ 1 :=
  sub_le_self _ (mul_nonneg t.2.1 (le_min zero_le_one ((norm_nonneg v).trans
    (norm_le_orbitNorm G v))))

theorem shrink_nonneg (t : I) (v : V) : 0 ≤ shrink G V t v :=
  sub_nonneg.2 ((mul_le_of_le_one_left (le_min zero_le_one ((norm_nonneg v).trans
    (norm_le_orbitNorm G v))) t.2.2).trans (min_le_left _ _))

variable [NormedSpace ℝ V]

theorem lt_norm_of_expand_eq {t : I} {v w : V} {R : ℝ} (h : expand G V (t, v) = w)
    (hR : R * shrink G V t v < ‖v‖) : R < ‖w‖ := by
  by_cases h0 : shrink G V t v = 0
  · rw [expand_of_eq G h0] at h
    exact (OnePoint.infty_ne_coe w h).elim
  · have hpos : 0 < shrink G V t v := (shrink_nonneg G t v).lt_of_ne (Ne.symm h0)
    rw [expand_of_ne G h0] at h
    rw [← OnePoint.coe_injective h, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
      ← div_eq_inv_mul, lt_div_iff₀ hpos]
    exact hR

theorem continuous_expand [FiniteDimensional ℝ V] : Continuous (expand G V) := by
  have key : ∀ p : I × OnePoint V, expand G V p = ∞ →
      (∀ R : ℝ, 0 ≤ R → ∀ᶠ q in 𝓝 p, ∀ v : V, q.2 = (v : OnePoint V) → R * shrink G V q.1 v < ‖v‖) →
        ContinuousAt (expand G V) p := by
    intro p hp h
    rw [ContinuousAt, hp]
    refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK ↦ ?_
    obtain ⟨R, hR⟩ := hK.2.isBounded.exists_norm_le
    filter_upwards [h (max R 0) (le_max_right _ _)] with q hq
    obtain ⟨t, x⟩ := q
    cases x with
    | infty => exact Or.inr rfl
    | coe v =>
      rcases hx : expand G V (t, v) with _ | w
      · exact Or.inr rfl
      · exact Or.inl ⟨w, fun hw ↦ ((le_max_left _ _).trans_lt
          (lt_norm_of_expand_eq G hx (hq v rfl))).not_ge (hR w hw), rfl⟩
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ ↦ ?_
  cases x with
  | infty =>
    refine key _ rfl fun R hR ↦ ?_
    have h1 : ∀ᶠ x : OnePoint V in 𝓝 ∞, ∀ v : V, x = (v : OnePoint V) → R < ‖v‖ := by
      refine (OnePoint.hasBasis_nhds_infty.mem_iff).2 ⟨Metric.closedBall 0 R,
        ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩, ?_⟩
      rintro _ (⟨w, hw, rfl⟩ | rfl) v hv
      · obtain rfl := OnePoint.coe_injective hv
        exact not_le.1 fun h ↦ hw (mem_closedBall_zero_iff.2 h)
      · exact (OnePoint.infty_ne_coe v hv).elim
    filter_upwards [continuous_snd.continuousAt.eventually h1] with q hq v hv
    exact (mul_le_of_le_one_right hR (shrink_le_one G _ v)).trans_lt (hq v hv)
  | coe v =>
    have hι : IsOpenEmbedding (Prod.map id (↑) : I × V → I × OnePoint V) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    by_cases h0 : shrink G V t v = 0
    · refine key _ (expand_of_eq G h0) fun R _ ↦ ?_
      have h1 : ∀ᶠ q : I × V in 𝓝 (t, v), R * shrink G V q.1 q.2 < ‖q.2‖ := by
        refine (continuous_const.mul (continuous_shrink G)).continuousAt.eventually_lt
          continuous_snd.norm.continuousAt ?_
        change R * shrink G V t v < ‖v‖
        rw [h0, mul_zero]
        exact norm_pos_iff.2 (ne_zero_of_shrink_eq_zero G h0)
      have h2 := hι.isOpenMap.image_mem_nhds h1
      refine Filter.mem_of_superset h2 ?_
      rintro _ ⟨q, hq, rfl⟩ w hw
      obtain rfl := OnePoint.coe_injective hw
      exact hq
    · refine (hι.continuousAt_iff (x := (t, v))).1 ?_
      have h1 : ContinuousAt (fun q : I × V ↦
          (((shrink G V q.1 q.2)⁻¹ • q.2 : V) : OnePoint V)) (t, v) :=
        OnePoint.continuous_coe.continuousAt.comp
          (((continuous_shrink G).continuousAt.inv₀ h0).smul continuous_snd.continuousAt)
      refine h1.congr ?_
      filter_upwards [(continuous_shrink G).continuousAt.eventually_ne h0] with q hq
      exact (expand_of_ne G hq).symm

variable [FiniteDimensional ℝ V] [SMulCommClass G ℝ V]

variable [IsTopologicalGroup G]

variable (V) in
/-- **The contraction near the base point of `S^V`** for a representation `V` of a compact group:
the homotopy `(t, v) ↦ v / (1 - t min(1, sup_g ‖g v‖))` moves the points with `sup_g ‖g v‖ ≥ 1` to
the base point. -/
def sphereWhisker : Whisker (G := G) (∞ : OnePoint V) where
  H := ⟨expand G V, continuous_expand G⟩
  far := (↑) '' {v : V | orbitNorm G v ≤ 1}
  isClosed_far := by
    have h : IsCompact {v : V | orbitNorm G v ≤ 1} :=
      (isCompact_closedBall (0 : V) 1).of_isClosed_subset
        (isClosed_le (continuous_orbitNorm G) continuous_const) fun v hv ↦
          mem_closedBall_zero_iff.2 ((norm_le_orbitNorm G v).trans hv)
    exact (h.image OnePoint.continuous_coe).isClosed
  notMem_far := by
    rintro ⟨v, -, hv⟩
    exact OnePoint.coe_ne_infty v hv
  smul_far := by
    have h1 : ∀ (g : G) (x : OnePoint V), x ∈ ((↑) '' {v : V | orbitNorm G v ≤ 1} :
        Set (OnePoint V)) → g • x ∈ ((↑) '' {v : V | orbitNorm G v ≤ 1} : Set (OnePoint V)) := by
      rintro g _ ⟨v, hv, rfl⟩
      exact ⟨g • v, (orbitNorm_smul G g v).trans_le hv, rfl⟩
    exact fun g x ↦ ⟨fun h ↦ by simpa using h1 g⁻¹ _ h, h1 g x⟩
  H_smul g t x := by
    cases x with
    | infty => rfl
    | coe v =>
      have h1 : shrink G V t (g • v) = shrink G V t v := by rw [shrink, orbitNorm_smul]; rfl
      change expand G V (t, ((g • v : V) : OnePoint V)) = g • expand G V (t, v)
      by_cases h0 : shrink G V t v = 0
      · rw [expand_of_eq G h0, expand_of_eq G (h1.trans h0)]
        rfl
      · rw [expand_of_ne G h0, expand_of_ne G fun h ↦ h0 (h1.symm.trans h), h1]
        exact congrArg _ (smul_comm g _ v).symm
  H_zero x := by
    cases x with
    | infty => rfl
    | coe v =>
      have h1 : shrink G V 0 v = 1 := by rw [shrink, Icc.coe_zero, zero_mul, sub_zero]
      refine (expand_of_ne G (h1.trans_ne one_ne_zero)).trans ?_
      rw [h1, inv_one, one_smul]
  H_base _ := rfl
  H_one x hx := by
    cases x with
    | infty => rfl
    | coe v =>
      have h1 : 1 ≤ orbitNorm G v := (not_le.1 fun h ↦ hx ⟨v, h, rfl⟩).le
      exact expand_of_eq G (by rw [shrink, min_eq_left h1, Icc.coe_one, mul_one, sub_self])

end Sphere

/-! ### Excision -/

variable {G : Type u} [Group G] [TopologicalSpace G]

open PointedGSpace GTopPair

section

variable {L : Type v} [TopologicalSpace L] [MulAction G L] {l₀ : L} {hl₀ : ∀ g : G, g • l₀ = l₀}
  {W : Whisker (G := G) l₀} {P : GTopPair G} {S : SubMulAction G P.carrier}
  {K : Type w} [TopologicalSpace K] [MulAction G K] {k₀ : K}
  [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G K] [CompactSpace K] [T2Space K]

/-- An adapted function on `[0, 1] × K`, for a compact group `G`. -/
theorem exists_adapted_of_compactGroup (h : closure (S : Set P.carrier)ᶜ ⊆ interior
    (P.sub : Set P.carrier))
    (F : C(I × K, SmashCone hl₀ P)) (hF : ∀ s (g : G) k, F (s, g • k) = g • F (s, k)) :
    ∃ r : C(I × K, I), (∀ s (g : G) k, r (s, g • k) = r (s, k)) ∧
      Adapted W (S : Set P.carrier) F r := by
  have hd : Disjoint (interior (S : Set P.carrier))ᶜ (interior (P.sub : Set P.carrier))ᶜ := by
    rw [← closure_compl]
    exact Set.disjoint_left.2 fun x hx hx' ↦ hx' (h hx)
  have hi : ∀ (B : SubMulAction G P.carrier) (g : G) x,
      g • x ∈ (interior (B : Set P.carrier))ᶜ ↔ x ∈ (interior (B : Set P.carrier))ᶜ := by
    intro B g x
    have h1 : ∀ (g : G) x, x ∈ interior (B : Set P.carrier) →
        g • x ∈ interior (B : Set P.carrier) :=
      fun g x hx ↦ by
        have h2 := interior_mono (s := (g⁻¹ • ·) ⁻¹' (B : Set P.carrier))
          (t := (B : Set P.carrier)) fun y hy ↦ (B.smul_mem_iff' g⁻¹).1 (show g⁻¹ • y ∈ B from hy)
        refine h2 (preimage_interior_subset_interior_preimage (continuous_const_smul g⁻¹) ?_)
        change g⁻¹ • g • x ∈ interior (B : Set P.carrier)
        rwa [inv_smul_smul]
    exact not_congr ⟨fun hx ↦ by simpa using h1 g⁻¹ _ hx, h1 g x⟩
  have hD : ∀ (B : SubMulAction G P.carrier) (g : G),
      ∀ p ∈ F ⁻¹' farSet hl₀ W (interior (B : Set P.carrier))ᶜ,
        (p.1, g • p.2) ∈ F ⁻¹' farSet hl₀ W (interior (B : Set P.carrier))ᶜ := by
    intro B g p hp
    change F (p.1, g • p.2) ∈ farSet hl₀ W (interior (B : Set P.carrier))ᶜ
    rw [hF]
    exact (smul_mem_farSet hl₀ W (hi B) g _).2 hp
  have hcl : ∀ B : SubMulAction G P.carrier,
      IsClosed (F ⁻¹' farSet hl₀ W (interior (B : Set P.carrier))ᶜ) := fun B ↦
    (isClosed_farSet hl₀ W isOpen_interior.isClosed_compl).preimage F.continuous
  obtain ⟨r, h1, h2, h3⟩ := exists_invariant_urysohn_prod (hcl S) (hcl P.sub)
    ((disjoint_farSet hl₀ W hd).preimage F) (hD S) (hD P.sub)
  exact ⟨r, h1, h2, h3⟩

variable [LocallyCompactSpace L]

/-- **Excision, surjectivity**, for a compact group `G`: each pointed `G`-map `K → L ∧ C(A⁺ → X⁺)`
    is `G`-homotopic to a map
which factors over `L ∧ C((S ∩ A)⁺ → S⁺)`. -/
theorem exists_homotopic_comp_of_compactGroup (W : Whisker (G := G) l₀)
    (h : closure (S : Set P.carrier)ᶜ ⊆ interior (P.sub : Set P.carrier))
    (f : PointedEquivariantMap G K (SmashCone hl₀ P) k₀ Smash.base) :
    ∃ g : PointedEquivariantMap G K (SmashCone hl₀ (within S P.sub)) k₀ Smash.base,
      PointedEquivariantHomotopic ((inclCone hl₀ S).comp g) f := by
  obtain ⟨r, hG, hr⟩ := exists_adapted_of_compactGroup (W := W) h
    (f.1.toContinuousMap.comp ⟨Prod.snd, continuous_snd⟩) fun s g k ↦ f.1.map_smul g k
  let ι : K → I × K := fun k ↦ (0, k)
  have hι : Continuous ι := by fun_prop
  have hr' : Adapted W (S : Set P.carrier) (fun k ↦ f.1 k) (r.comp ⟨ι, hι⟩) :=
    ⟨fun k hk ↦ hι.continuousAt.eventually (hr.zero (0, k) hk),
      fun k hk ↦ hι.continuousAt.eventually (hr.one (0, k) hk)⟩
  let g : PointedEquivariantMap G K (SmashCone hl₀ (within S P.sub)) k₀ Smash.base :=
    ⟨⟨⟨fun k ↦ subPush W S (r (0, k)) (f.1 k),
      continuous_push f.1.continuous (r.continuous.comp hι) hr'⟩, fun g k ↦ by
        change subPush W S (r (0, g • k)) (f.1 (g • k)) = _
        rw [hG, f.1.map_smul]
        exact push_smul hl₀ W _ g _⟩, by
        change subPush W S (r (0, k₀)) (f.1 k₀) = _
        rw [f.2]
        rfl⟩
  refine ⟨g, homotopic_selfPush f _ (r.comp ⟨ι, hι⟩) hr' (fun g k ↦ hG 0 g k) fun k ↦ ?_⟩
  exact inclCone_subPush fun h0 ↦ (hr.zero (0, k) h0).self_of_nhds

/-- **Excision, injectivity**, for a compact group `G`: two pointed `G`-maps `K → L ∧ C((S ∩ A)⁺ →
    S⁺)` which are
`G`-homotopic in `L ∧ C(A⁺ → X⁺)` are `G`-homotopic. -/
theorem homotopic_of_comp_of_compactGroup (W : Whisker (G := G) l₀)
    (h : closure (S : Set P.carrier)ᶜ ⊆ interior (P.sub : Set P.carrier))
    (f₀ f₁ : PointedEquivariantMap G K (SmashCone hl₀ (within S P.sub)) k₀ Smash.base)
    (hf : PointedEquivariantHomotopic ((inclCone hl₀ S).comp f₀) ((inclCone hl₀ S).comp f₁)) :
    PointedEquivariantHomotopic f₀ f₁ := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨r, hG, hr⟩ := exists_adapted_of_compactGroup (W := W) h ⟨fun p ↦ F p, F.continuous⟩
    fun s g k ↦ F.prop' s g k
  let Φ : I × K → SmashCone hl₀ (within S P.sub) := fun p ↦ subPush W S (r p) (F p)
  have hΦ : Continuous Φ := continuous_push F.continuous r.continuous hr
  have hΦG : ∀ s (g : G) k, Φ (s, g • k) = g • Φ (s, k) := fun s g k ↦ by
    change subPush W S (r (s, g • k)) (F (s, g • k)) = _
    rw [hG, show F (s, g • k) = g • F (s, k) from F.prop' s g k]
    exact push_smul hl₀ W _ g _
  have hΦ₀ : ∀ s, Φ (s, k₀) = Smash.base := fun s ↦ by
    change subPush W S (r (s, k₀)) (F (s, k₀)) = _
    rw [hF]
    rfl
  let f' : I → PointedEquivariantMap G K (SmashCone hl₀ (within S P.sub)) k₀ Smash.base :=
    fun s ↦ ⟨⟨⟨fun k ↦ Φ (s, k), by fun_prop⟩, hΦG s⟩, hΦ₀ s⟩
  have h2 : PointedEquivariantHomotopic (f' 0) (f' 1) :=
    ⟨⟨⟨⟨Φ, hΦ⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, hΦG⟩, hΦ₀⟩
  have h3 : ∀ (s : I) (f : PointedEquivariantMap G K (SmashCone hl₀ (within S P.sub)) k₀
      Smash.base), (∀ k, F (s, k) = (inclCone hl₀ S).1 (f.1 k)) →
        PointedEquivariantHomotopic (f' s) f := fun s f hs ↦ by
    let ι : K → I × K := fun k ↦ (s, k)
    have hι : Continuous ι := by fun_prop
    refine homotopic_selfPush (S' := univ) (W := W) f _ (r.comp ⟨ι, hι⟩)
      ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩ (fun g k ↦ hG s g k) fun k ↦ ?_
    · rw [interior_univ, compl_univ] at hk
      exact (Set.disjoint_left.1 (disjoint_farSet hl₀ W (disjoint_empty ∅)) hk hk).elim
    · refine hι.continuousAt.eventually (hr.one (s, k) ?_)
      change F (s, k) ∈ farSet hl₀ W (interior (P.sub : Set P.carrier))ᶜ
      rw [hs]
      exact inclCone_mem_farSet hk
    · change subPush W S (r (s, k)) (F (s, k)) = _
      rw [hs]
      exact subPush_inclCone _ _
  exact ((h3 0 f₀ fun k ↦ F.map_zero_left k).symm.trans h2).trans
    (h3 1 f₁ fun k ↦ F.map_one_left k)

/-- **Excision** for the maps from a compact Hausdorff pointed `G`-space `K` to
`S^V ∧ C(A⁺ → X⁺)`, for a compact group `G` and a real representation `V` with continuous
action. -/
theorem isCompBijective_inclCone_of_compactGroup
    (h : closure (S : Set P.carrier)ᶜ ⊆ interior P.sub) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    [ContinuousSMul G V] (k₀ : K) :
    IsCompBijective K k₀ (inclCone (P := P) (onePoint_smul_infty (G := G) (X := V)) S) :=
  ⟨exists_homotopic_comp_of_compactGroup (sphereWhisker G V) h,
    homotopic_of_comp_of_compactGroup (sphereWhisker G V) h⟩

end

end TopComb.StablePairs
