module

public import TopComb.EquivariantZeros.FiniteZeros
public import TopComb.EquivariantZeros.ProductForm
public import TopComb.Index.OrbitDegree.TypeSum

/-!
# Zeros of an equivariant homotopy over one tube

A finite group `G` acts on `M` and by linear isometries on `V`, and `F : M × [0, 1] → V` is
equivariant. Let `e : T → M` be a linear tube at a point with isotropy group `K`, with
`dim T^K + 1 ≤ dim V^K`. The map `F` can be changed so that over a ball of `T^K` it has only
finitely many zeros outside a given closed invariant set `Q`, all of them isolated and with product
form. The map is not changed near `Q`. If `dim T^K + 1 < dim V^K`, there are no such zeros. This is
the step for one tube in the proof of Lemma 3.8 of Kushkuley and Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps* (pp. 62–63), under the condition `dim M^K ≤ dim S(V)^K`.

* `TopComb.EquivariantZeros.exists_finite_zeros_on_fixed`: finitely many zeros over a ball of `T^K`;
* `TopComb.EquivariantZeros.exists_settled_ball`: product form at these zeros.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module Filter MulAction TopComb.OrbitDegree
open scoped unitInterval

namespace TopComb.EquivariantZeros

variable {G : Type*} [Group G] {M T V : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [Finite G] [T2Space M] [ContinuousConstSMul G M]

/-- **Finitely many zeros over a ball of fixed directions.** Let `Q` be a closed invariant set such
that the zeros of the equivariant map `F` near `Q` lie in `Q`, and let `dim T^K + 1 ≤ dim V^K`. The
map can be changed outside a neighbourhood of `Q` so that it has only finitely many zeros outside
`Q` over the ball of radius `R` in `T^K`, and none if `dim T^K + 1 < dim V^K`. -/
theorem exists_finite_zeros_on_fixed {K : Subgroup G} {a : M} {τ : LinearTube M T K a}
    (hτ : τ.IsTube) (hd : finrank ℝ τ.fix + 1 ≤ finrank ℝ (fixedVec ρ K)) {F : C(M × I, V)}
    (hF : ∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s))) {Q : Set (M × I)} (hQ : IsClosed Q)
    (hQi : ∀ (g : G) x s, (x, s) ∈ Q → (g • x, s) ∈ Q)
    (hz : ∀ p ∈ Q, ∀ᶠ q in 𝓝 p, F q = 0 → q ∈ Q) {R : ℝ} (hR : 0 < R) :
    ∃ F' : C(M × I, V), (∀ (g : G) x s, F' (g • x, s) = ρ g (F' (x, s))) ∧
      (∀ p ∈ Q, F' =ᶠ[𝓝 p] F) ∧
      {p : τ.fix × I | ‖p.1‖ ≤ R ∧ (τ.e p.1, p.2) ∉ Q ∧ F' (τ.e p.1, p.2) = 0}.Finite ∧
      (finrank ℝ τ.fix + 1 < finrank ℝ (fixedVec ρ K) →
        ∀ (u : τ.fix) s, ‖u‖ ≤ R → (τ.e u, s) ∉ Q → F' (τ.e u, s) ≠ 0) := by
  -- the change on the fixed directions
  let i : τ.fix × I → M × I := fun p => (τ.e p.1, p.2)
  have hi : Continuous i := by fun_prop
  let U : Set (M × I) := {q | ∀ᶠ r in 𝓝 q, F r = 0 → r ∈ Q}
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  obtain ⟨d, hdQ, hfin, hne⟩ := exists_finite_zeros_off hd (τ.fixMap F hF) (hQ.preimage hi)
    (hU.preimage hi) (fun p hp => hz _ hp)
    (fun p hp h0 => (show ∀ᶠ r in 𝓝 (i p), F r = 0 → r ∈ Q from hp).self_of_nhds
      (congrArg Subtype.val h0))
    ((isCompact_closedBall (0 : τ.fix) R).prod (isCompact_univ (X := I)))
  -- the cut-off in the normal directions
  let C : Set (T × I) := {p | ‖p.1‖ ≤ 2 * R ∧ (τ.e p.1, p.2) ∈ Q ∧
    ¬ ∀ᶠ q in 𝓝 (τ.proj p.1, p.2), d q = 0}
  have hC : IsCompact C := by
    refine
      ((isCompact_closedBall (0 : T) (2 * R)).prod (isCompact_univ (X := I))).of_isClosed_subset
      ?_ fun p hp => ⟨mem_closedBall_zero_iff.2 hp.1, mem_univ _⟩
    have h1 : IsClosed {p : T × I | ‖p.1‖ ≤ 2 * R} := isClosed_le (by fun_prop) continuous_const
    have h2 : IsClosed {p : T × I | (τ.e p.1, p.2) ∈ Q} := hQ.preimage (by fun_prop)
    have h3 : IsClosed {p : T × I | ¬ ∀ᶠ q in 𝓝 (τ.proj p.1, p.2), d q = 0} :=
      (isOpen_setOfPred_eventually_nhds (p := fun q => d q = 0)).isClosed_compl.preimage
        (by fun_prop : Continuous fun p : T × I => (τ.proj p.1, p.2))
    exact h1.inter (h2.inter h3)
  obtain ⟨ε, hε, hεC⟩ := exists_pos_lt_of_isCompact hC (g := fun p => ‖p.1 - τ.proj p.1‖)
    (by fun_prop) (by
      rintro ⟨t, s⟩ ⟨-, h1, h2⟩
      refine norm_pos_iff.2 fun h => h2 (hdQ _ ?_)
      change (τ.e (τ.proj t), s) ∈ Q
      rwa [← sub_eq_zero.1 h])
  let χ (t : T) : ℝ := max 0 (min 1 (2 - ‖t‖ / R)) * max 0 (1 - ‖t - τ.proj t‖ / ε)
  let δ : C(T × I, V) := ⟨fun p => χ p.1 • (d (τ.proj p.1, p.2) : V), by fun_prop⟩
  have hδ (t : T) (s : I) : δ (t, s) = χ t • (d (τ.proj t, s) : V) := rfl
  have hχ0 (t : T) (ht : 2 * R ≤ ‖t‖) : χ t = 0 := by
    have : 2 ≤ ‖t‖ / R := (le_div_iff₀ hR).2 ht
    simp only [χ]
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), zero_mul]
  have hχε (t : T) (ht : ε ≤ ‖t - τ.proj t‖) : χ t = 0 := by
    have : 1 ≤ ‖t - τ.proj t‖ / ε := (one_le_div hε).2 ht
    simp only [χ]
    rw [max_eq_left (a := (0 : ℝ)) (b := 1 - ‖t - τ.proj t‖ / ε) (by linarith), mul_zero]
  have hχ1 (u : τ.fix) (hu : ‖u‖ ≤ R) : χ u = 1 := by
    have : ‖(u : T)‖ / R ≤ 1 := (div_le_one hR).2 hu
    simp only [χ]
    rw [min_eq_left (by linarith), τ.proj_coe, sub_self, norm_zero, zero_div]
    norm_num
  obtain ⟨Δ, hΔ, hΔe, hΔ0⟩ := hτ.exists_extension (ρ := ρ) δ (fun k t s => by
      rw [hδ, hδ, τ.proj_rep, map_smul, (d (τ.proj t, s)).2 k k.2]
      congr 1
      have h : τ.rep k t - τ.proj t = τ.rep k (t - τ.proj t) := by
        rw [map_sub, LinearTube.mem_fix.1 (τ.proj t).2 k]
      simp only [χ, τ.proj_rep, h, LinearIsometryEquiv.norm_map])
    (isCompact_closedBall (0 : T) (2 * R)) fun t ht s => by
      rw [mem_closedBall_zero_iff, not_le] at ht
      rw [hδ, hχ0 t ht.le, zero_smul]
  -- the correction vanishes near `Q`
  have hδQ (t : T) (s : I) (h : (τ.e t, s) ∈ Q) : ∀ᶠ p in 𝓝 (t, s), δ p = 0 := by
    by_cases h1 : ‖t‖ ≤ 2 * R
    · by_cases h2 : ∀ᶠ q in 𝓝 (τ.proj t, s), d q = 0
      · have hc : Continuous fun p : T × I => (τ.proj p.1, p.2) := by fun_prop
        filter_upwards [(hc.tendsto (t, s)).eventually h2] with p hp
        rw [← Prod.mk.eta (p := p), hδ, hp, ZeroMemClass.coe_zero, smul_zero]
      · have hc : Continuous fun p : T × I => ‖p.1 - τ.proj p.1‖ := by fun_prop
        filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (hεC (t, s) ⟨h1, h, h2⟩))] with p hp
        rw [← Prod.mk.eta (p := p), hδ, hχε _ (le_of_lt hp), zero_smul]
    · have hc : Continuous fun p : T × I => ‖p.1‖ := by fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (a := 2 * R) (b := ‖(t, s).1‖)
        (not_le.1 h1))] with p hp
      rw [← Prod.mk.eta (p := p), hδ, hχ0 _ (le_of_lt hp), zero_smul]
  have hF' (g : G) (x : M) (s : I) : (F + Δ) (g • x, s) = ρ g ((F + Δ) (x, s)) := by
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, hF, hΔ, map_add]
  have hval (u : τ.fix) (s : I) (hu : ‖u‖ ≤ R) :
      (F + Δ) (τ.e u, s) = ((τ.fixMap F hF (u, s) + d (u, s) : fixedVec ρ K) : V) := by
    rw [ContinuousMap.add_apply, hΔe, hδ, hχ1 u hu, one_smul, τ.proj_coe, Submodule.coe_add]
    rfl
  refine ⟨F + Δ, hF', fun p hp => ?_, hfin.subset ?_, fun h u s hu hQu h0 => ?_⟩
  · by_cases h : ∃ (g : G) (t : T), t ∈ closedBall 0 (2 * R) ∧ p.1 = g • τ.e t
    · obtain ⟨g, t, -, hpt⟩ := h
      have hQt : (τ.e t, p.2) ∈ Q := by
        have := hQi g⁻¹ _ _ hp
        rwa [hpt, inv_smul_smul] at this
      have h1 : F + Δ =ᶠ[𝓝 (τ.e t, p.2)] F := by
        have ho : IsOpenEmbedding fun q : T × I => (τ.e q.1, q.2) := τ.isOpenEmbedding.prodMap .id
        have h2 := ho.map_nhds_eq (t, p.2)
        change ∀ᶠ q in 𝓝 (τ.e t, p.2), _
        rw [← h2, eventually_map]
        filter_upwards [hδQ t p.2 hQt] with q hq
        rw [ContinuousMap.add_apply, hΔe, hq, add_zero]
      have h2 := eventuallyEq_smul hF hF' h1 g
      rwa [← hpt] at h2
    · push Not at h
      have hB : IsClosed (⋃ g : G, (fun t => g • τ.e t) '' closedBall 0 (2 * R)) :=
        isClosed_iUnion_of_finite fun g => ((isCompact_closedBall _ _).image (by fun_prop)).isClosed
      have hpB : p.1 ∉ ⋃ g : G, (fun t => g • τ.e t) '' closedBall 0 (2 * R) := fun h' => by
        obtain ⟨g, t, ht, h'⟩ := mem_iUnion.1 h'
        exact h g t ht h'.symm
      filter_upwards [(hB.isOpen_compl.preimage continuous_fst).mem_nhds hpB] with q hq
      rw [ContinuousMap.add_apply, add_eq_left]
      refine hΔ0 q.1 q.2 fun g t ht h' => hq (mem_iUnion.2 ⟨g, t, ht, h'.symm⟩)
  · rintro ⟨u, s⟩ ⟨hu, hQu, h0⟩
    rw [hval u s hu] at h0
    exact ⟨⟨mem_closedBall_zero_iff.2 hu, mem_univ _⟩, hQu, Subtype.ext h0⟩
  · rw [hval u s hu] at h0
    exact hne h _ ⟨mem_closedBall_zero_iff.2 hu, mem_univ _⟩ hQu (Subtype.ext h0)

omit [FiniteDimensional ℝ V] [Finite G] [T2Space M] [ContinuousConstSMul G M] in
/-- A linear chart for the isotropy group with equal dimensions. -/
theorem dimEq_of_linearTube {K : Subgroup G} {x : M} (hK : stabilizer G x = K)
    (τ : LinearTube M T K x) (h : finrank ℝ τ.fix + 1 = finrank ℝ (fixedVec ρ K)) : DimEq ρ x := by
  subst hK
  exact ⟨T, _, _, inferInstance, τ, h⟩

omit [FiniteDimensional ℝ T] [Finite G] [T2Space M] [ContinuousConstSMul G M] in
/-- The isotropy group of the points of a tube over the fixed directions. -/
theorem stabilizer_e_fix {a : M} {τ : LinearTube M T (stabilizer G a) a} (hτ : τ.IsTube)
    (u : τ.fix) : stabilizer G (τ.e u) = stabilizer G a := by
  refine le_antisymm (fun g hg => hτ g _ _ hg) fun g hg => ?_
  change g • τ.e u = τ.e u
  rw [← τ.apply_smul ⟨g, hg⟩, LinearTube.mem_fix.1 u.2]

omit [FiniteDimensional ℝ T] [T2Space M] [ContinuousConstSMul G M] in
/-- A point of a tube whose isotropy group has at least as many elements as that of the centre lies
over the fixed directions. -/
theorem mem_fix_of_card_le {a : M} {τ : LinearTube M T (stabilizer G a) a} (hτ : τ.IsTube) {t : T}
    (h : Nat.card (stabilizer G a) ≤ Nat.card (stabilizer G (τ.e t))) : t ∈ τ.fix := by
  have he : stabilizer G (τ.e t) = stabilizer G a :=
    Subgroup.eq_of_le_of_card_ge (fun g hg => hτ g _ _ hg) h
  refine LinearTube.mem_fix.2 fun k => τ.isOpenEmbedding.injective ?_
  rw [τ.apply_smul]
  exact (he.ge k.2 : (k : G) ∈ stabilizer G (τ.e t))

variable {P : ∀ a : M, NormalDatum ρ a → Prop}

/-- **Product form at the zeros over a ball.** Let `Q` be a closed invariant set at whose points the
equivariant map `F` is settled, let `A` be a set with `A × [0, 1] ⊆ Q`, and let there be a normal
model with the condition `P` on the orbit of each point outside `A` at which the dimensions are
equal. If `dim T^K + 1 ≤ dim V^K` for the tube at `a`, there is an equivariant map which agrees with
`F` near `Q` and is settled at the points of the orbits over the ball of radius `R` in `T^K`. -/
theorem exists_settled_ball {A : Set M}
    (hP : ∀ x ∉ A, DimEq ρ x → ∃ (y : M) (N : NormalDatum ρ y), y ∈ orbit G x ∧ P y N) {a : M}
    {τ : LinearTube M T (stabilizer G a) a} (hτ : τ.IsTube)
    (hd : finrank ℝ τ.fix + 1 ≤ finrank ℝ (fixedVec ρ (stabilizer G a))) {F : C(M × I, V)}
    (hF : ∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s))) {Q : Set (M × I)} (hQ : IsClosed Q)
    (hQi : ∀ (g : G) x s, (x, s) ∈ Q → (g • x, s) ∈ Q) (hAQ : ∀ x ∈ A, ∀ s, (x, s) ∈ Q)
    (hS : ∀ p ∈ Q, Settled P F p) {R : ℝ} (hR : 0 < R) :
    ∃ F' : C(M × I, V), (∀ (g : G) x s, F' (g • x, s) = ρ g (F' (x, s))) ∧
      (∀ p ∈ Q, F' =ᶠ[𝓝 p] F) ∧
      ∀ (g : G) (u : τ.fix) s, ‖u‖ ≤ R → Settled P F' (g • τ.e u, s) := by
  classical
  obtain ⟨F₁, hF₁, hQ₁, hfin, hne⟩ := exists_finite_zeros_on_fixed hτ hd hF hQ hQi (fun p hp => by
    by_cases h0 : F p = 0
    · filter_upwards [(hS p hp h0).1] with q hq h
      exact hq h ▸ hp
    · filter_upwards [F.continuous.continuousAt.eventually_ne h0] with q hq h
      exact (hq h).elim) (R := 2 * R) (by positivity)
  set Z : Set (τ.fix × I) :=
    {p | ‖p.1‖ ≤ 2 * R ∧ (τ.e p.1, p.2) ∉ Q ∧ F₁ (τ.e p.1, p.2) = 0} with hZ
  -- the zeros one after the other
  have key (Z' : Finset (τ.fix × I)) (hZ' : (Z' : Set (τ.fix × I)) ⊆ Z) :
      ∃ F' : C(M × I, V), (∀ (g : G) x s, F' (g • x, s) = ρ g (F' (x, s))) ∧
        (∀ p ∈ Q, F' =ᶠ[𝓝 p] F₁) ∧ (∀ (u : τ.fix) s, F' (τ.e u, s) = F₁ (τ.e u, s)) ∧
        ∀ p ∈ Z', ‖p.1‖ < 2 * R → Settled P F' (τ.e p.1, p.2) := by
    induction Z' using Finset.induction_on with
    | empty => exact ⟨F₁, hF₁, fun _ _ => .rfl, fun _ _ => rfl, by simp⟩
    | insert z Z' hz ih =>
      obtain ⟨F₂, hF₂, hQ₂, hfix₂, hS₂⟩ := ih fun p hp => hZ' (Finset.mem_insert_of_mem hp)
      obtain ⟨u₀, s₀⟩ := z
      obtain ⟨-, hzQ, hz0⟩ := hZ' (Finset.mem_insert_self _ _)
      by_cases hu₀ : ‖u₀‖ < 2 * R
      swap
      · refine ⟨F₂, hF₂, hQ₂, hfix₂, fun p hp h => ?_⟩
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact (hu₀ h).elim
        · exact hS₂ p hp h
      let Q' : Set (M × I) := Q ∪
        ⋃ g : G, (fun p : τ.fix × I => (g • τ.e p.1, p.2)) '' {p | p ∈ Z' ∧ ‖p.1‖ < 2 * R}
      have hfinZ : {p : τ.fix × I | p ∈ Z' ∧ ‖p.1‖ < 2 * R}.Finite :=
        Z'.finite_toSet.subset fun p hp => hp.1
      have hQ' : IsClosed Q' :=
        hQ.union (isClosed_iUnion_of_finite fun g => (hfinZ.image _).isClosed)
      have hQ'i (g : G) (x : M) (s : I) (h : (x, s) ∈ Q') : (g • x, s) ∈ Q' := by
        refine h.imp (hQi g x s) fun h => ?_
        obtain ⟨g', p, hp, h⟩ := mem_iUnion.1 h
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        exact mem_iUnion.2 ⟨g * g', p, hp, Prod.ext (mul_smul _ _ _) rfl⟩
      have hS₂' (g : G) (p : τ.fix × I) (hp : p ∈ Z' ∧ ‖p.1‖ < 2 * R) :
          Settled P F₂ (g • τ.e p.1, p.2) := (hS₂ p hp.1 hp.2).smul hF₂ g
      by_cases hz' : (τ.e u₀, s₀) ∈ Q'
      · refine ⟨F₂, hF₂, hQ₂, hfix₂, fun p hp h => ?_⟩
        rcases Finset.mem_insert.1 hp with rfl | hp
        · obtain ⟨g, p, hp, h⟩ := mem_iUnion.1 (hz'.resolve_left hzQ)
          exact h ▸ hS₂' g p hp
        · exact hS₂ p hp h
      -- the normal model at a point of the orbit
      have hst := stabilizer_e_fix hτ u₀
      have heq : finrank ℝ τ.fix + 1 = finrank ℝ (fixedVec ρ (stabilizer G a)) :=
        hd.eq_of_not_lt fun h => hne h u₀ s₀ hu₀.le hzQ hz0
      obtain ⟨_, N, ⟨g₀, rfl⟩, hPN⟩ := hP (τ.e u₀) (fun h => hzQ (hAQ _ h s₀))
        (dimEq_of_linearTube hst (τ.shift u₀) heq)
      change NormalDatum ρ (g₀ • τ.e u₀) at N
      have hiso : ∀ᶠ p : N.tube.fix × I in 𝓝 (0, s₀),
          F₂ (N.tube.e p.1, p.2) = 0 → p = (0, s₀) := by
        have h1 : ∀ᶠ q : T × I in 𝓝 ((u₀ : T), s₀), ‖q.1‖ < 2 * R ∧ (τ.e q.1, q.2) ∉ Q ∧
            ∀ z ∈ Z, z ≠ (u₀, s₀) → q ≠ ((z.1 : T), z.2) := by
          have hc : Continuous fun q : T × I => ‖q.1‖ := by fun_prop
          have hc' : Continuous fun q : T × I => (τ.e q.1, q.2) := by fun_prop
          refine (hc.continuousAt.eventually_lt (continuousAt_const (y := 2 * R)) hu₀).and
            (((hc'.tendsto ((u₀ : T), s₀)).eventually (hQ.isOpen_compl.eventually_mem hzQ)).and
              ((eventually_all_finite hfin).2 fun z _ => ?_))
          by_cases h : z = (u₀, s₀)
          · exact Eventually.of_forall fun _ h' => (h' h).elim
          · filter_upwards [isOpen_ne.mem_nhds (show ((u₀ : T), s₀) ≠ ((z.1 : T), z.2) from
              fun h' => h (Prod.ext (Subtype.ext (congrArg Prod.fst h')).symm
                (congrArg (fun q => q.2) h').symm))] with q hq _
            exact hq
        have ho : IsOpenEmbedding fun q : T × I => (τ.e q.1, q.2) := τ.isOpenEmbedding.prodMap .id
        have h2 : ∀ᶠ q : M × I in 𝓝 (τ.e u₀, s₀), ∃ t : T, q.1 = τ.e t ∧ ‖t‖ < 2 * R ∧
            (τ.e t, q.2) ∉ Q ∧ ∀ z ∈ Z, z ≠ (u₀, s₀) → (t, q.2) ≠ ((z.1 : T), z.2) := by
          have := ho.map_nhds_eq ((u₀ : T), s₀)
          rw [← this, eventually_map]
          exact h1.mono fun q hq => ⟨q.1, rfl, hq⟩
        have hc : Continuous fun p : N.tube.fix × I => (g₀⁻¹ • N.tube.e p.1, p.2) := by fun_prop
        have h3 := hc.tendsto (0, s₀)
        rw [ZeroMemClass.coe_zero, N.tube.apply_zero, inv_smul_smul] at h3
        filter_upwards [h3.eventually h2] with ⟨w, s⟩ ⟨t, ht, ht2, htQ, htZ⟩ h0
        change g₀⁻¹ • N.tube.e w = τ.e t at ht
        have htfix : t ∈ τ.fix := by
          refine mem_fix_of_card_le hτ ?_
          rw [← ht, card_stabilizer_smul, stabilizer_e_fix N.isTube, card_stabilizer_smul, hst]
        have h4 : F₁ (τ.e t, s) = 0 := by
          rw [← hfix₂ ⟨t, htfix⟩ s]
          change F₂ (τ.e t, s) = 0
          rw [← ht, hF₂, h0, map_zero]
        have h5 : ((⟨t, htfix⟩, s) : τ.fix × I) = (u₀, s₀) := by
          by_contra h
          exact htZ (⟨t, htfix⟩, s) ⟨ht2.le, htQ, h4⟩ h rfl
        have h6 : t = u₀ := congrArg (fun z => (z.1 : T)) h5
        refine Prod.ext (Subtype.ext (N.tube.isOpenEmbedding.injective ?_))
          (congrArg (fun z => z.2) h5)
        rw [ZeroMemClass.coe_zero, N.tube.apply_zero]
        exact inv_smul_eq_iff.1 (ht.trans (congrArg τ.e h6))
      obtain ⟨F₃, hF₃, hQ₃, hne₃, hS₃⟩ := exists_productForm hF₂ hQ' hQ'i N hPN
        (fun h => hz' (by simpa using hQ'i g₀⁻¹ _ _ h)) hiso univ_mem
      refine ⟨F₃, hF₃, fun p hp => (hQ₃ p (Or.inl hp)).trans (hQ₂ p hp), fun u s => ?_,
        fun p hp h => ?_⟩
      · rw [← hfix₂]
        by_contra h
        obtain ⟨g, t, -, hu, hne⟩ := hne₃ _ _ h
        have ht : t ∈ N.tube.fix := by
          refine mem_fix_of_card_le N.isTube ?_
          rw [← card_stabilizer_smul g (N.tube.e t), ← hu, stabilizer_e_fix hτ,
            card_stabilizer_smul, hst]
        refine hne ?_
        rw [N.model.c_eq_zero_iff.2 ht, add_zero,
          show N.tube.proj t = ⟨t, ht⟩ from N.tube.proj_coe ⟨t, ht⟩]
      · rcases Finset.mem_insert.1 hp with rfl | hp
        · have := hS₃.smul hF₃ g₀⁻¹
          rwa [inv_smul_smul] at this
        · refine (hS₂ p hp h).congr hF₂ hF₃ (hQ₃ _ (Or.inr (mem_iUnion.2 ⟨1, p, ⟨hp, h⟩, ?_⟩)))
          exact Prod.ext (one_smul _ _) rfl
  obtain ⟨F', hF', hQ', hfix, hS'⟩ := key hfin.toFinset (by simp)
  refine ⟨F', hF', fun p hp => (hQ' p hp).trans (hQ₁ p hp), fun g u s hu => ?_⟩
  refine Settled.smul (p := (τ.e u, s)) hF' ?_ g
  by_cases h0 : F' (τ.e u, s) = 0
  · by_cases hQu : (τ.e u, s) ∈ Q
    · exact (hS _ hQu).congr hF hF' ((hQ' _ hQu).trans (hQ₁ _ hQu))
    · exact hS' (u, s) (hfin.mem_toFinset.2 ⟨by change ‖u‖ ≤ _; linarith, hQu, by rw [← hfix, h0]⟩)
        (by change ‖u‖ < _; linarith)
  · exact settled_of_ne_zero h0

end TopComb.EquivariantZeros
