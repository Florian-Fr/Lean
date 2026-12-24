module

public import TopComb.TransformationGroups.UnitaryKnotSpaces.SphereDisk
public import TopComb.TransformationGroups.KnotSpaceConverse

/-!
# The angle at a fixed point with a linear slice

Let `K` be `ℂ` or `ℍ`, `E = ℝ ⊕ K` of dimension `d + 1`, and let `S` be a Gram family for `A ⊆ B`
with the angle `ω : B - A → S(E)`, where `A` is locally flat of codimension `d + 1` in the boundary
`B` of `X`. If the `U_n(K)`-space `W(S)` has a linear slice at one of its fixed points, then there
is a map `φ : S(E) → B - A` with `ω ∘ φ` homotopic to the identity
(`TopComb.UnitaryKnot.exists_rightInverse_angle`). This is used for Exercise V.6 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 294.

The proof: let `V` be the linear slice, `G = U_n(K)` and `L = U_{n-1}(K)`. The points of `V^L - V^G`
lie over `B - A`, and the group `S(K)` of the unit scalars acts there. As `B - A` has the dimension
`dim V^G + d + 1`, we get `dim V^L > dim V^G + d`, and the orbit map `S(K) → V^L - V^G` of a point
extends over the disk by general position. The extension gives the map `φ`.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Topology TopologicalSpace Matrix Module

namespace TopComb

/-! ### Linear slices at fixed points -/

/-- **The linear chart at a fixed point with a linear slice.** -/
theorem exists_linearChart {G W : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace W]
    [MulAction G W] {p : W} (hp : ∀ g : G, g • p = p) {F : Set W}
    (hF : IsLinearSlice G p F) :
    ∃ (m : ℕ) (ρ : G →* (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
      (ζ : C(EuclideanSpace ℝ (Fin m), W)), IsOpenEmbedding ζ ∧
        (∀ g v, ζ (ρ g v) = g • ζ v) ∧ ζ 0 = p := by
  obtain ⟨m, ρ, e, hρ, he, hx0⟩ := hF.exists_zero
  let ι : G →* stabilizer G p :=
    { toFun g := ⟨g, hp g⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hopen : IsOpen F := hF.1.isOpen_of_fixed hp
  let π : G →* (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    { toFun g := orthogonalOp ρ (ι g)
      map_one' := by rw [map_one, orthogonalOp_one]
      map_mul' g g' := by rw [map_mul, orthogonalOp_mul] }
  have hζ : IsOpenEmbedding fun v => (e.symm v : W) :=
    hopen.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  refine ⟨m, π, ⟨_, hζ.continuous⟩, hζ, fun g v => he (ι g) v, ?_⟩
  change ((e.symm 0 : F) : W) = p
  rw [← hx0, e.symm_apply_apply]

/-- The vectors fixed by a subgroup. -/
def fixedSubmodule {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : G →* (V →L[ℝ] V)) (L : Subgroup G) : Submodule ℝ V where
  carrier := {v | ∀ g ∈ L, ρ g v = v}
  add_mem' hv hw g hg := by rw [map_add, hv g hg, hw g hg]
  zero_mem' g _ := map_zero _
  smul_mem' t v hv g hg := by rw [map_smul, hv g hg]

theorem mem_fixedSubmodule {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ρ : G →* (V →L[ℝ] V)} {L : Subgroup G} {v : V} :
    v ∈ fixedSubmodule ρ L ↔ ∀ g ∈ L, ρ g v = v :=
  Iff.rfl

namespace UnitaryKnot

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [UnitaryScalars K] {r : ℕ} {E₁ B X : Type} [TopologicalSpace B] [TopologicalSpace X] [T2Space X]
  {c : BoundaryCollar B X} {A : Set B} {S : C(X, gramCone K)}

/-! ### Fixed points of `W(S)` -/

omit [T2Space X] in
theorem GramSpace.fst_eq_iff {p p' : GramSpace r S} :
    Pullback.fst _ p = Pullback.fst _ p' ↔ ∃ g : Un K r, g • p = p' := by
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ => hg ▸ rfl⟩
  obtain ⟨g, hg⟩ := exists_smul_eq_of_pairGram_eq (M := Pullback.snd _ p)
    (M' := Pullback.snd _ p') (by rw [pairGram_snd, pairGram_snd, h])
  exact ⟨g, Pullback.ext h hg⟩

omit [T2Space X] in
theorem GramSpace.smul_eq_iff {p : GramSpace r S} {g : Un K r} :
    g • p = p ↔ g • Pullback.snd _ p = Pullback.snd _ p :=
  ⟨fun h => congrArg (Pullback.snd _) h, fun h => Pullback.ext rfl h⟩

omit [UnitaryScalars K] in
theorem pairGram_zero : pairGram (0 : Pair K r) = 0 := by
  have h : normSq (0 : Vec K r) = 0 := normSq_eq_zero.2 rfl
  change (normSq (0 : Vec K r) + normSq (0 : Vec K r), WithLp.toLp 2 (normSq (0 : Vec K r) -
    normSq (0 : Vec K r), (2 : ℝ) • (star (0 : Vec K r) ⬝ᵥ (0 : Vec K r)))) = 0
  rw [h, dotProduct_zero, smul_zero, sub_zero, add_zero]
  rfl

theorem eq_zero_of_top {M : Pair K r} (h : ∀ g : Un K r, g • M = M) : M = 0 := by
  have h1 : ∀ v : Vec K r, (∀ g : Un K r, g.1 *ᵥ v = v) → v = 0 := fun v hv => by
    obtain ⟨A, hA, -⟩ := exists_unitary_mulVec_eq (u := v) (w := -v)
      (by simp only [normSq, Pi.neg_apply, norm_neg])
    funext i
    have h4 : v i = -v i := congrFun ((hv A).symm.trans hA) i
    have h5 : (2 : ℝ) • v i = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 h4
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  exact Prod.ext (h1 _ fun g => congrArg Prod.fst (h g)) (h1 _ fun g => congrArg Prod.snd (h g))

omit [T2Space X] in
omit [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K] in
/-- The points over `A` are the points with `S = 0`. -/
theorem IsGramFamily.mem_iff (h : IsGramFamily c.bottom A S) {x : X} :
    x ∈ c.bottom '' A ↔ (S x).1.1 = 0 := by
  refine ⟨fun ⟨b, hb, hx⟩ => hx ▸ h.zero b hb, fun hx => ?_⟩
  by_cases hx' : x ∈ range c.bottom
  · obtain ⟨b, rfl⟩ := hx'
    exact ⟨b, by_contra fun hb => (h.pos b hb).ne' hx, rfl⟩
  · exact absurd ((norm_nonneg _).trans_lt (h.interior x hx')) (hx ▸ lt_irrefl _)

omit [T2Space X] in
theorem IsGramFamily.fst_mem_iff (h : IsGramFamily c.bottom A S) {p : GramSpace r S} :
    Pullback.fst _ p ∈ c.bottom '' A ↔ ∀ g : Un K r, g • p = p := by
  rw [h.mem_iff, ← GramSpace.pairGram_snd]
  constructor
  · intro h0 g
    rw [GramSpace.smul_eq_iff, pairGram_fst_eq_zero h0]
    exact Prod.ext (mulVec_zero g.1) (mulVec_zero g.1)
  · intro hg
    rw [eq_zero_of_top fun g => GramSpace.smul_eq_iff.1 (hg g), pairGram_zero]
    rfl

/-! ### The angle -/

/-- The coordinates `(a, b)` of a pair of vectors `(e₀ a, e₀ b)`. -/
def pairCoord (M : Pair K r) : K × K := (M.1 (Sum.inl 0), M.2 (Sum.inl 0))

omit [NormedAlgebra ℝ K] [StarRing K] [UnitaryScalars K] in
theorem continuous_pairCoord : Continuous (pairCoord : Pair K r → K × K) :=
  ((continuous_apply _).comp continuous_fst).prodMk ((continuous_apply _).comp continuous_snd)

/-- Pairs of vectors fixed by `U_{n-1}` have the form `(e₀ a, e₀ b)`. -/
theorem pairGram_of_fixed {M : Pair K r} (h : ∀ g ∈ stabOne K r, g • M = M) :
    pairGram M = (‖(pairCoord M).1‖ ^ 2 + ‖(pairCoord M).2‖ ^ 2,
      WithLp.toLp 2 (‖(pairCoord M).1‖ ^ 2 - ‖(pairCoord M).2‖ ^ 2,
        (2 : ℝ) • (star (pairCoord M).1 * (pairCoord M).2))) := by
  have h1 := stabOne_le_iff (v := M.1).1 fun g hg => congrArg Prod.fst (h g hg)
  have h2 := stabOne_le_iff (v := M.2).1 fun g hg => congrArg Prod.snd (h g hg)
  have e1 : M.1 = twoVec ((pairCoord M).1, 0) := by
    funext i
    rcases i with i | i
    · fin_cases i
      · rfl
      · exact h1 _ (by simp)
    · exact h1 _ (by simp)
  have e2 : M.2 = twoVec ((pairCoord M).2, 0) := by
    funext i
    rcases i with i | i
    · fin_cases i
      · rfl
      · exact h2 _ (by simp)
    · exact h2 _ (by simp)
  rw [pairGram]
  conv_lhs => rw [e1, e2]
  rw [normSq_twoVec, normSq_twoVec, dotProduct_twoVec]
  simp [twoVec]

theorem diagU_smul_mem_fixed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ρ : Un K r →* (V →L[ℝ] V)} {v : V} (hv : v ∈ fixedSubmodule ρ (stabOne K r))
    (z : sphere (0 : K) 1) :
    ρ (diagU (Sum.inl 0) z) v ∈ fixedSubmodule ρ (stabOne K r) := by
  intro g hg
  set D := diagU (r := r) (Sum.inl 0) z with hD
  have h1 : D⁻¹ * g * D ∈ stabOne K r := by
    rw [stabOne, ← mem_vecStab_mulVec]
    have h2 : D.1 *ᵥ baseVec K r 0 = fun i => baseVec K r 0 i * z := by
      funext i
      rw [hD, diagU_mulVec, baseVec]
      by_cases hi : i = Sum.inl 0
      · subst hi
        simp
      · simp [hi]
    rw [h2]
    exact vecStab_le_mul_right _ _ hg
  have h2 : ρ (D * (D⁻¹ * g * D)) v = ρ D v := by
    rw [map_mul]
    exact congrArg (ρ D) (hv _ h1)
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, map_mul] at h2
  exact h2

section Main

variable [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]

omit [T2Space X] in
/-- **The strata of a linear chart, I**: the fixed set of a linear chart of `W(S)` has at most the
dimension of `A`. -/
theorem finrank_fixed_le (h : IsGramFamily c.bottom A S) {e : C(E₁ × ESpace K, B)}
    (he : IsOpenEmbedding e) (heA : ∀ p, e p ∈ A ↔ p.2 = 0) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ρ : Un K r →* (V →L[ℝ] V)}
    {ζ : C(V, GramSpace r S)} (hζ : IsOpenEmbedding ζ) (hζρ : ∀ g v, ζ (ρ g v) = g • ζ v)
    {q : E₁ × ESpace K} (hq : Pullback.fst _ (ζ 0) = c.bottom (e q)) :
    finrank ℝ (fixedSubmodule ρ ⊤) ≤ finrank ℝ E₁ := by
  let V₀ := fixedSubmodule ρ (⊤ : Subgroup (Un K r))
  have hfix : ∀ v : V₀, Pullback.fst _ (ζ v) ∈ c.bottom '' A := fun v =>
    h.fst_mem_iff.2 fun g => by rw [← hζρ, v.2 g trivial]
  let u := c.isClosedEmbedding_bottom.isEmbedding.toHomeomorph
  let f : V₀ → B := fun v => u.symm ⟨Pullback.fst _ (ζ v), image_subset_range _ _ (hfix v)⟩
  have hf : Continuous f := u.symm.continuous.comp (((Pullback.fst _).continuous.comp
    (ζ.continuous.comp continuous_subtype_val)).subtype_mk _)
  have hfb : ∀ v, c.bottom (f v) = Pullback.fst _ (ζ v) := fun v =>
    congrArg Subtype.val (u.apply_symm_apply _)
  have hfA : ∀ v, f v ∈ A := fun v => by
    obtain ⟨b, hb, hbv⟩ := hfix v
    rw [← hfb] at hbv
    exact c.isClosedEmbedding_bottom.injective hbv ▸ hb
  have hfi : Injective f := fun v v' hv => by
    have h1 : Pullback.fst _ (ζ v) = Pullback.fst _ (ζ v') := by rw [← hfb, ← hfb, hv]
    obtain ⟨g, hg⟩ := GramSpace.fst_eq_iff.1 h1
    rw [← hζρ, v.2 g trivial] at hg
    exact Subtype.ext (hζ.injective hg)
  have hf0 : f 0 = e q := c.isClosedEmbedding_bottom.injective ((hfb 0).trans hq)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (he.isOpen_range.preimage hf) 0
    (by rw [mem_preimage, hf0]; exact mem_range_self _)
  let b : V₀ → V₀ := fun v => (δ / 2) • (Homeomorph.unitBall v : V₀)
  have hb : ∀ v, f (b v) ∈ range e := fun v => hball (mem_ball_zero_iff.2 (by
    have h1 := mem_ball_zero_iff.1 (Homeomorph.unitBall v).2
    rw [norm_smul, Real.norm_of_nonneg (half_pos hδ).le]
    nlinarith))
  let w := he.isEmbedding.toHomeomorph
  let F : V₀ → E₁ × ESpace K := fun v => w.symm ⟨f (b v), hb v⟩
  have hF : Continuous F := w.symm.continuous.comp ((hf.comp (by fun_prop)).subtype_mk _)
  have hFe : ∀ v, e (F v) = f (b v) := fun v => congrArg Subtype.val (w.apply_symm_apply _)
  have hF2 : ∀ v, (F v).2 = 0 := fun v => (heA _).1 (by rw [hFe]; exact hfA _)
  refine finrank_le_of_injective_continuous (f := fun v => (F v).1) (continuous_fst.comp hF)
    fun v v' hv => ?_
  have h1 : F v = F v' := Prod.ext hv ((hF2 v).trans (hF2 v').symm)
  have h2 : b v = b v' := hfi (by rw [← hFe, ← hFe, h1])
  exact Homeomorph.unitBall.injective (Subtype.ext (smul_right_injective _ (half_pos hδ).ne' h2))

omit [T2Space X] in
/-- **The strata of a linear chart, II**: the fixed set of `U_{n-1}` in a linear chart of `W(S)` at
a fixed point has at least the dimension of `B`. -/
theorem finrank_le_fixed_stabOne (h : IsGramFamily c.bottom A S) {e : C(E₁ × ESpace K, B)}
    (he : IsOpenEmbedding e) (heA : ∀ p, e p ∈ A ↔ p.2 = 0) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ρ : Un K r →* (V →L[ℝ] V)}
    {ζ : C(V, GramSpace r S)} (hζ : IsOpenEmbedding ζ) (hζρ : ∀ g v, ζ (ρ g v) = g • ζ v)
    {q : E₁ × ESpace K} (hq2 : q.2 = 0) (hq : Pullback.fst _ (ζ 0) = c.bottom (e q)) :
    (∃ v ∈ fixedSubmodule ρ (stabOne K r), v ∉ fixedSubmodule ρ (⊤ : Subgroup (Un K r))) ∧
      finrank ℝ E₁ + finrank ℝ (ESpace K) ≤ finrank ℝ (fixedSubmodule ρ (stabOne K r)) := by
  have hO : IsOpen (Pullback.fst (gramOrbitMap r S) '' range ζ) :=
    Pullback.isOpenMap_fst _ hζ.isOpen_range
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (hO.preimage (c.bottom.continuous.comp e.continuous)) q ⟨ζ 0, mem_range_self _, hq⟩
  obtain ⟨u, hu⟩ := (isPathConnected_sphere (one_lt_rank_eSpace K) 0 zero_le_one).nonempty
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
  -- a small chart of `B - A`
  let ψ : E₁ × ESpace K → E₁ × ESpace K := fun w =>
    (δ / 2) • (Homeomorph.unitBall w : E₁ × ESpace K) + (q + (0, (δ / 2) • u))
  have hψc : Continuous ψ := by fun_prop
  have hψi : Injective ψ := fun w w' hw => Homeomorph.unitBall.injective (Subtype.ext
    (smul_right_injective _ (half_pos hδ).ne' (add_right_cancel hw)))
  have hψn : ∀ w : E₁ × ESpace K, ‖(δ / 2) • (Homeomorph.unitBall w : E₁ × ESpace K)‖ < δ / 2 :=
      fun w => by
    have h1 := mem_ball_zero_iff.1 (Homeomorph.unitBall w).2
    rw [norm_smul, Real.norm_of_nonneg (half_pos hδ).le]
    nlinarith
  have hψb : ∀ w, ψ w ∈ ball q δ := fun w => by
    rw [mem_ball_iff_norm]
    have h1 : ψ w - q = (δ / 2) • (Homeomorph.unitBall w : E₁ × ESpace K) + (0, (δ / 2) • u) := by
      change _ + (q + _) - q = _
      abel
    have h2 : ‖((0 : E₁), (δ / 2) • u)‖ = δ / 2 := by
      rw [Prod.norm_def, norm_zero, norm_smul, hu1, mul_one, Real.norm_of_nonneg (half_pos hδ).le]
      exact max_eq_right (half_pos hδ).le
    rw [h1]
    refine (norm_add_le _ _).trans_lt ?_
    rw [h2]
    linarith [hψn w]
  have hψ0 : ∀ w, (ψ w).2 ≠ 0 := fun w h0 => by
    have h1 : ((δ / 2) • (Homeomorph.unitBall w : E₁ × ESpace K)).2 + (q.2 + (δ / 2) • u) = 0 := h0
    rw [hq2, zero_add] at h1
    have h2 := (norm_snd_le _).trans_lt (hψn w)
    rw [eq_neg_of_add_eq_zero_left h1, norm_neg, norm_smul, hu1, mul_one,
      Real.norm_of_nonneg (half_pos hδ).le] at h2
    exact lt_irrefl _ h2
  let j : C(E₁ × ESpace K, X) := ⟨fun w => c.bottom (e (ψ w)), by fun_prop⟩
  have hj : Injective j :=
    c.isClosedEmbedding_bottom.injective.comp (he.injective.comp hψi)
  -- a section with the isotropy group `U_{n-1}`
  let s := gramSpaceOver (r := r) (τ := fun _ => OrbitType.mk (stabOne K r)) (S.comp j)
    fun w => (coneStructure_boundary (h.pos _ fun hA => hψ0 w ((heA _).1 hA)) (h.boundary _)).symm
  have hc : ContractibleSpace (E₁ × ESpace K) := RealTopologicalVectorSpace.contractibleSpace
  obtain ⟨σ, hσ⟩ := s.exists_section_of_contractibleSpace (isFiniteDimRealLieGroup_unitary K _)
    .of_metrizableSpace fun _ => rfl
  let τ : E₁ × ESpace K → GramSpace r S := fun w => GramSpace.baseMap r S j (σ w)
  have hτ1 : ∀ w, Pullback.fst _ (τ w) = j w := fun w => congrArg j (hσ w).1
  have hτc : Continuous τ := (GramSpace.continuous_mk
    (j.continuous.comp (Pullback.fst _).continuous) (Pullback.snd _).continuous _).comp σ.continuous
  have hτs : ∀ w, ∀ g ∈ stabOne K r, g • τ w = τ w := fun w g hg => by
    rw [GramSpace.smul_eq_iff]
    have h1 : g • σ w = σ w := by
      rw [← mem_stabilizer_iff, (hσ w).2]
      exact hg
    have h2 := GramSpace.smul_eq_iff.1 h1
    exact h2
  have hτr : ∀ w, τ w ∈ range ζ := fun w => by
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hball (hψb w)
    obtain ⟨g, hg⟩ := GramSpace.fst_eq_iff.1 (hv.trans (hτ1 w).symm)
    exact ⟨ρ g v, (hζρ g v).trans hg⟩
  let t := hζ.isEmbedding.toHomeomorph
  let T : E₁ × ESpace K → V := fun w => t.symm ⟨τ w, hτr w⟩
  have hTζ : ∀ w, ζ (T w) = τ w := fun w => congrArg Subtype.val (t.apply_symm_apply _)
  have hTm : ∀ w, T w ∈ fixedSubmodule ρ (stabOne K r) := fun w g hg => hζ.injective (by
    rw [hζρ, hTζ, hτs w g hg])
  constructor
  · refine ⟨T 0, hTm 0, fun h0 => ?_⟩
    have h1 := h.fst_mem_iff.2 fun g : Un K r => by
      rw [← hζρ, h0 g trivial]
    rw [hTζ, hτ1] at h1
    obtain ⟨b, hb, hb'⟩ := h1
    exact hψ0 0 ((heA _).1 (c.isClosedEmbedding_bottom.injective hb' ▸ hb))
  · rw [← finrank_prod]
    refine finrank_le_of_injective_continuous (f := fun w => (⟨T w, hTm w⟩ :
      fixedSubmodule ρ (stabOne K r))) (Continuous.subtype_mk (t.symm.continuous.comp
        (hτc.subtype_mk _)) _) fun w w' hw => hj ?_
    have h1 : T w = T w' := congrArg Subtype.val hw
    rw [← hτ1, ← hτ1, ← hTζ, ← hTζ, h1]

omit [T2Space X] in
/-- **The angle at a fixed point with a linear slice**: let `A` be locally flat in `B` at `a` and
let `W(S)` have a linear slice at the point over `a`. Then the angle `ω : B - A → S(E)` has a right
inverse up to homotopy. -/
theorem exists_rightInverse_angle (h : IsGramFamily c.bottom A S) {e : C(E₁ × ESpace K, B)}
    (he : IsOpenEmbedding e) (heA : ∀ p, e p ∈ A ↔ p.2 = 0) {p : GramSpace r S}
    {q : E₁ × ESpace K} (hq2 : q.2 = 0) (hq : Pullback.fst _ p = c.bottom (e q))
    {F : Set (GramSpace r S)} (hF : IsLinearSlice (Un K r) p F) :
    ∃ φ : C(ESphere K, ↥Aᶜ), ((gramAngle h).comp φ).Homotopic (.id _) := by
  have hp : ∀ g : Un K r, g • p = p :=
    h.fst_mem_iff.1 ⟨e q, (heA q).2 hq2, hq.symm⟩
  obtain ⟨m, ρ, ζ, hζ, hζρ, hζ0⟩ := exists_linearChart hp hF
  rw [← hζ0] at hq
  have hd0 := finrank_fixed_le h he heA hζ hζρ hq
  obtain ⟨⟨y₀, hy₀, hy₀'⟩, hd1⟩ := finrank_le_fixed_stabOne h he heA hζ hζρ hq2 hq
  let V₁ := fixedSubmodule ρ (stabOne K r)
  let V₀ : Submodule ℝ V₁ := (fixedSubmodule ρ (⊤ : Subgroup (Un K r))).comap V₁.subtype
  have hmem : ∀ v : V₁, v ∈ V₀ ↔ ∀ g : Un K r, g • ζ v = ζ v := fun v => by
    refine Submodule.mem_comap.trans (mem_fixedSubmodule.trans ⟨fun hv g => ?_, fun hv g _ => ?_⟩)
    · rw [← hζρ]
      exact congrArg ζ (hv g trivial)
    · exact hζ.injective ((hζρ g v).trans (hv g))
  -- the orbit map of `S(K)` and its extension over the disk
  have hρc : ∀ v, Continuous fun g => ρ g v := fun v => by
    refine hζ.isEmbedding.isInducing.continuous_iff.2 ?_
    have : (ζ ∘ fun g => ρ g v) = fun g => g • ζ v := funext fun g => hζρ g v
    rw [this]
    fun_prop
  let o : C(sphere (0 : K) 1, {v : V₁ // v ∉ V₀}) := ⟨fun z =>
    ⟨⟨ρ (diagU (Sum.inl 0) z) y₀, diagU_smul_mem_fixed hy₀ z⟩, fun h0 => hy₀' (by
      have h1 : ρ (diagU (Sum.inl 0) z) y₀ ∈ fixedSubmodule ρ (⊤ : Subgroup (Un K r)) := h0
      have h2 : ρ ((diagU (Sum.inl 0) z)⁻¹ * diagU (Sum.inl 0) z) y₀ =
          ρ (diagU (Sum.inl 0) z) y₀ := by
        rw [map_mul]
        exact h1 _ trivial
      rw [inv_mul_cancel, map_one] at h2
      change y₀ = _ at h2
      rw [h2]
      exact h1)⟩,
    (((hρc y₀).comp (continuous_diagU _)).subtype_mk _).subtype_mk _⟩
  have hV₀ : finrank ℝ V₀ ≤ finrank ℝ E₁ :=
    (LinearMap.finrank_le_finrank_of_injective (f := (V₁.subtype.comp V₀.subtype).codRestrict
      (fixedSubmodule ρ (⊤ : Subgroup (Un K r))) fun v => v.2) fun v v' hv =>
        Subtype.ext (Subtype.ext (congrArg
          (fun x : fixedSubmodule ρ (⊤ : Subgroup (Un K r)) =>
            (x : EuclideanSpace ℝ (Fin m))) hv))).trans hd0
  obtain ⟨g, hg⟩ := exists_extension_compl_submodule (E := K) (F := V₁) V₀ (by
    rw [finrank_eSpace] at hd1
    change _ < finrank ℝ (fixedSubmodule ρ (stabOne K r))
    omega) o
  -- the maps to `B - A` and to `K² - 0`
  let P : {v : V₁ // v ∉ V₀} → Pair K r := fun v => Pullback.snd _ (ζ v.1)
  have hPc : Continuous P := (Pullback.snd _).continuous.comp (by fun_prop)
  have hPL : ∀ v, ∀ g ∈ stabOne K r, g • P v = P v := fun v g hg =>
    GramSpace.smul_eq_iff.1 (by rw [← hζρ, v.1.2 g hg])
  have hPS : ∀ v, pairGram (P v) = S (Pullback.fst _ (ζ v.1)) := fun v => GramSpace.pairGram_snd _
  have hA : ∀ v : {v : V₁ // v ∉ V₀}, Pullback.fst _ (ζ v.1) ∉ c.bottom '' A := fun v hv =>
    v.2 ((hmem _).2 (h.fst_mem_iff.1 hv))
  have hP0 : ∀ v, pairCoord (P v) ≠ 0 := fun v h0 => hA v (h.mem_iff.2 (by
    have h1 : (pairCoord (P v)).1 = 0 := congrArg Prod.fst h0
    have h2 : (pairCoord (P v)).2 = 0 := congrArg Prod.snd h0
    rw [← hPS, pairGram_of_fixed (hPL v), h1, h2]
    simp))
  let μ : C({v : V₁ // v ∉ V₀}, PuncturedPlane K) :=
    ⟨fun v => ⟨pairCoord (P v), hP0 v⟩, (continuous_pairCoord.comp hPc).subtype_mk _⟩
  have hBd : ∀ v : {v : V₁ // v ∉ V₀}, Pullback.fst _ (ζ v.1) ∈ range c.bottom := fun v => by
    by_contra hv
    have h1 := h.interior _ hv
    rw [← hPS, pairGram_of_fixed (hPL v)] at h1
    have h2 := sq_add_sq_pos (μ v)
    have h3 := coe_lam (μ v)
    have h4 : ‖(lam (μ v) : ESpace K)‖ = 1 := mem_sphere_zero_iff_norm.1 (lam (μ v)).2
    rw [h3, norm_smul, norm_inv, Real.norm_of_nonneg h2.le, inv_mul_eq_one₀ h2.ne'] at h4
    exact h1.ne h4.symm
  let u := c.isClosedEmbedding_bottom.isEmbedding.toHomeomorph
  let β : C({v : V₁ // v ∉ V₀}, B) := ⟨fun v => u.symm ⟨_, hBd v⟩, u.symm.continuous.comp
    (((Pullback.fst _).continuous.comp (by fun_prop)).subtype_mk _)⟩
  have hβ : ∀ v, c.bottom (β v) = Pullback.fst _ (ζ v.1) := fun v =>
    congrArg Subtype.val (u.apply_symm_apply _)
  let β' : C({v : V₁ // v ∉ V₀}, ↥Aᶜ) :=
    ⟨fun v => ⟨β v, fun hb => hA v (hβ v ▸ mem_image_of_mem _ hb)⟩, by fun_prop⟩
  have hω : ∀ v, gramAngle h (β' v) = lam (μ v) := fun v => Subtype.ext (by
    rw [coe_lam, coe_gramAngle]
    change (S (c.bottom (β v))).1.1⁻¹ • (S (c.bottom (β v))).1.2 = _
    rw [hβ, ← hPS, pairGram_of_fixed (hPL v)]
    rfl)
  have hgo : ∀ z : Disk K, ∀ hz : ‖(z : K)‖ = 1,
      g z = o ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ := fun z hz => hg ⟨z, _⟩
  have hD : ∀ (z : sphere (0 : K) 1) (v : Vec K r), ((diagU (r := r) (Sum.inl 0) z).1 *ᵥ v)
      (Sum.inl 0) = z * v (Sum.inl 0) := fun z v => by rw [diagU_mulVec, ite_eq_left rfl]
  let y : PuncturedPlane K := μ ⟨⟨y₀, hy₀⟩, hy₀'⟩
  refine exists_rightInverse_of_disk (gramAngle h) (β'.comp g) (fun z z' hz hz' => ?_) (μ.comp g) y
    (fun z hz => ?_) fun z => hω _
  · have key : ∀ (z : Disk K), ‖(z : K)‖ = 1 → β' (g z) = β' ⟨⟨y₀, hy₀⟩, hy₀'⟩ := fun z hz => by
      refine Subtype.ext (c.isClosedEmbedding_bottom.injective ?_)
      change c.bottom (β _) = c.bottom (β _)
      rw [hβ, hβ, hgo z hz]
      exact GramSpace.fst_eq_iff.2 ⟨(diagU (Sum.inl 0) ⟨z, mem_sphere_zero_iff_norm.2 hz⟩)⁻¹, by
        change _ • ζ (ρ _ y₀) = ζ y₀
        rw [hζρ, inv_smul_smul]⟩
    exact (key z hz).trans (key z' hz').symm
  · change pairCoord (P (g z)) = _
    rw [hgo z hz]
    change pairCoord (Pullback.snd _ (ζ (ρ _ y₀))) = _
    rw [hζρ]
    exact Prod.ext (hD _ _) (hD _ _)

end Main

end UnitaryKnot

end TopComb
