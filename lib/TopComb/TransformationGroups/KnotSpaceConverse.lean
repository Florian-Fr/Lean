module

public import TopComb.TransformationGroups.KnotSpaceChart

/-!
# Locally smooth `O(n)`-spaces over a contractible manifold

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.10.2 (p. 285). Let `X` be a compact contractible `(k + 3)`-manifold with boundary `B`,
`k ≥ 1`, and let `A ⊆ B` be a closed oriented `k`-manifold. Let `W` be an `O(n)`-space over `X`,
`n ≥ 2`, with orbit types `O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on `B - A` and `O(n)/O(n - 2)` on
`X - B`.

* `TopComb.GramChart.exists_coneChart`: a linear slice at a point over `a ∈ A` gives an open
  embedding `ℝᵏ × C → X`, `C = {|w| ≤ r}`, carrying `|w| = r` to `B` and `0` to `A`.
* `TopComb.BoundaryCollar.isLocallyFlatAt_of_gramSpace`: so `A` is locally flat at `a`, and the
  invariant `γ_a` is `±1`.
* `TopComb.BoundaryCollar.isLocallySmooth_iff`: `W` is locally smooth exactly when `A` is locally
  flat in `B` and `W` is amenable.
* `TopComb.BoundaryCollar.exists_isLinearSlice_iff`: an amenable `W` has linear slices exactly at
  the points not over a wild point of `A`.
* `TopComb.BoundaryCollar.exists_locallySmooth_classes`: if `A` is locally flat and has `r ≥ 1`
  components, there are exactly `2^{r-1}` classes over `X` of locally smooth `O(n)`-spaces.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Module TauCeti

namespace TopComb

open AlexanderDuality

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### The chart of the base -/

theorem pairGram_zero {n : ℕ} : pairGram (0 : FramePair n) = 0 :=
  Prod.ext (by simp [pairGram]) (Complex.ext (by simp [pairGram]) (by simp [pairGram]))

/-- The Gram matrix as an open quotient map onto the cone. -/
theorem isOpenQuotientMap_pairGram {n : ℕ} (hn : 2 ≤ n) : IsOpenQuotientMap
    fun M : FramePair n => (⟨pairGram M, pairGram_mem M⟩ : gramCone) :=
  (gramHomeomorph hn).isOpenQuotientMap.comp isOpenQuotientMap_quotientMk

/-- The homeomorphism of a linear isomorphism `E' × F ≅ V` composed with `E ≅ E'`. -/
theorem exists_homeomorph_prod {E E' F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F]
    (L : E ≃L[ℝ] E') (Φ : (E' × F) ≃ₗ[ℝ] V) :
    ∃ Ψ : E × F ≃ₜ V, ∀ u M, Ψ (u, M) = Φ (L u, M) := by
  have hc := LinearMap.continuous_of_finiteDimensional Φ.toLinearMap
  have : FiniteDimensional ℝ V := Φ.finiteDimensional
  have hc' := LinearMap.continuous_of_finiteDimensional Φ.symm.toLinearMap
  let e : E' × F ≃ₜ V := ⟨Φ.toEquiv, hc, hc'⟩
  exact ⟨(L.toHomeomorph.prodCongr (Homeomorph.refl F)).trans e, fun u M => rfl⟩

namespace GramChart

variable {n : ℕ} (hn : 2 ≤ n) {X : Type} [TopologicalSpace X] {S : C(X, gramCone)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ : orthogonalGroup (Fin n) ℝ →* (V →L[ℝ] V)} (κ : GramChart S ρ) {B A : Set X}
  (h : IsGramFamily B A S) [FiniteDimensional ℝ V]

include hn h κ in
/-- **The structure of a linear chart** at a point of `A`: `V ≅ ℝᵏ × (ℝⁿ × ℝⁿ)`. -/
theorem exists_homeomorph [T2Space X] {k : ℕ} (hAB : A ⊆ B) {a : X} (ha : a ∈ A)
    (hA : IsLocallyEuclideanAt (⟨a, ha⟩ : A) k) (hB : ∀ b : B, IsLocallyEuclideanAt b (k + 2))
    (h₀ : κ.base 0 = a) (hi : ∀ g v w, inner ℝ (ρ g v) (ρ g w) = inner ℝ v w) :
    ∃ Ψ : EuclideanSpace ℝ (Fin k) × FramePair n ≃ₜ V, Ψ (0, 0) = 0 ∧
      ∀ (g : orthogonalGroup (Fin n) ℝ) u M, Ψ (u, g • M) = ρ g (Ψ (u, M)) := by
  have hρ (v : V) : Continuous fun g => ρ g v :=
    κ.continuous_rep.comp (continuous_id.prodMk continuous_const)
  obtain ⟨Φ, hΦ₀, hΦ⟩ := κ.isPairRep.exists_equiv hn hρ hi
    (κ.finrank_oddVectors hn h hAB ha hA hB h₀)
  let L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] fixedVectors ρ := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_euclideanSpace_fin, κ.finrank_fixedVectors h ha hA h₀])
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_prod L Φ
  refine ⟨Ψ, ?_, fun g u M => by rw [hΨ, hΨ, hΦ]⟩
  rw [hΨ, map_zero, hΦ₀, ZeroMemClass.coe_zero]

omit [FiniteDimensional ℝ V] in
include hn h in
/-- **The chart of the base of a linear chart** `V ≅ ℝᵏ × (ℝⁿ × ℝⁿ)`: an open embedding
`j : ℝᵏ × C → X` carrying `0 ∈ C` to `A` and `|w| = r` to `B`, with an equivariant map
`μ : ℝᵏ × (ℝⁿ × ℝⁿ) → ℝⁿ × ℝⁿ` such that `μ(u, M)` has the Gram matrix `S(j(u, γ(M)))`. -/
theorem exists_coneChart {k : ℕ} (Ψ : EuclideanSpace ℝ (Fin k) × FramePair n ≃ₜ V)
    (hΨ₀ : Ψ (0, 0) = 0)
    (hΨg : ∀ (g : orthogonalGroup (Fin n) ℝ) u M, Ψ (u, g • M) = ρ g (Ψ (u, M))) :
    ∃ (j : C(EuclideanSpace ℝ (Fin k) × gramCone, X))
      (μ : C(EuclideanSpace ℝ (Fin k) × FramePair n, FramePair n)), IsOpenEmbedding j ∧
      (∀ t, j t ∈ A ↔ t.2.1 = 0) ∧ (∀ t, j t ∈ B ↔ ‖t.2.1.2‖ = t.2.1.1) ∧
      j (0, ⟨0, by simp [gramCone]⟩) = κ.base 0 ∧ (∀ (g : orthogonalGroup (Fin n) ℝ) u M,
        μ (u, g • M) = g • μ (u, M)) ∧
        ∀ u M, pairGram (μ (u, M)) = S (j (u, ⟨pairGram M, pairGram_mem M⟩)) := by
  let J : EuclideanSpace ℝ (Fin k) × FramePair n → X := fun p => κ.base (Ψ p)
  have hJ : Continuous J := κ.base.continuous.comp Ψ.continuous
  have hJo : IsOpenMap J := κ.isOpenMap_base.comp Ψ.isOpenMap
  have hJg (g : orthogonalGroup (Fin n) ℝ) (u M) : J (u, g • M) = J (u, M) := by
    change κ.base _ = _
    rw [hΨg, κ.base_rep]
  let π : EuclideanSpace ℝ (Fin k) × FramePair n → EuclideanSpace ℝ (Fin k) × gramCone :=
    Prod.map id fun M => ⟨pairGram M, pairGram_mem M⟩
  have hπg (g : orthogonalGroup (Fin n) ℝ) (u M) : π (u, g • M) = π (u, M) :=
    congrArg (fun q : gramCone => (u, q)) (Subtype.ext (pairGram_smul g M))
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_pairGram hn)
  let j : EuclideanSpace ℝ (Fin k) × gramCone → X := fun t => J (t.1, gramSection hn t.2)
  have hJM (u) {M M' : FramePair n} (hM : pairGram M = pairGram M') : J (u, M) = J (u, M') := by
    obtain ⟨g, rfl⟩ := exists_smul_eq_of_pairGram_eq hM
    exact (hJg g u M).symm
  have hj (p) : j (π p) = J p :=
    hJM p.1 (pairGram_gramSection hn (pairGram_mem p.2))
  have hjc : Continuous j := hπ.isQuotientMap.continuous_iff.2 (by
    rw [show j ∘ π = J from funext hj]
    exact hJ)
  have hjo : IsOpenMap j := fun U hU => by
    rw [← image_preimage_eq U hπ.surjective, image_image]
    simp only [hj]
    exact hJo _ (hU.preimage hπ.continuous)
  have hji : Injective j := fun t t' ht => by
    obtain ⟨⟨u, M⟩, rfl⟩ := hπ.surjective t
    obtain ⟨⟨u', M'⟩, rfl⟩ := hπ.surjective t'
    obtain ⟨g, hg⟩ := (κ.base_eq_iff _ _).1 (((hj (u, M)).symm.trans ht).trans (hj (u', M')))
    have hg' : (u, g • M) = (u', M') := Ψ.injective ((hΨg g u M).trans hg)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg'
    exact (hπg g u M).symm
  have hfix (g : orthogonalGroup (Fin n) ℝ) (u M) : ρ g (Ψ (u, M)) = Ψ (u, M) ↔ g • M = M := by
    rw [← hΨg, Ψ.injective.eq_iff, Prod.mk.injEq, and_iff_right rfl]
  refine ⟨⟨j, hjc⟩, ⟨fun p => κ.pair (Ψ p), by fun_prop⟩,
    .of_continuous_injective_isOpenMap hjc hji hjo, fun t => ?_, fun t => ?_, ?_,
    fun g u M => ?_, fun u M => ?_⟩
  · obtain ⟨⟨u, M⟩, rfl⟩ := hπ.surjective t
    change j (π (u, M)) ∈ A ↔ pairGram M = 0
    rw [hj]
    have h₁ : J (u, M) ∈ A ↔ (pairGram M).1 = 0 := by
      rw [pairGram_fst_eq_zero_iff]
      exact (κ.base_mem_iff h).trans (forall_congr' fun g => hfix g u M)
    rw [h₁]
    exact ⟨fun h₂ => Prod.ext h₂ (norm_le_zero_iff.1 ((pairGram_mem M).trans h₂.le)),
      fun h₂ => congrArg Prod.fst h₂⟩
  · obtain ⟨⟨u, M⟩, rfl⟩ := hπ.surjective t
    change j (π (u, M)) ∈ B ↔ ‖(pairGram M).2‖ = (pairGram M).1
    rw [hj, norm_pairGram_eq_iff hn]
    refine (κ.base_mem_boundary_iff hn h).trans (exists_congr fun g => forall₂_congr fun A _ => ?_)
    rw [← hΨg, hfix]
  · have h₁ : π (0, 0) = (0, ⟨0, by simp [gramCone]⟩) :=
      Prod.ext rfl (Subtype.ext pairGram_zero)
    change j _ = _
    rw [← h₁, hj]
    exact congrArg κ.base hΨ₀
  · change κ.pair (Ψ (u, g • M)) = _
    rw [hΨg, κ.pair_smul]
    rfl
  · change pairGram (κ.pair (Ψ (u, M))) = S (j (π (u, M)))
    rw [hj, κ.pairGram_pair]

end GramChart

/-! ### The angle on the chart -/

section Angle

variable {n : ℕ} (hn : 2 ≤ n) {X : Type} [TopologicalSpace X] {S : C(X, gramCone)} {B A : Set X}
  {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

theorem contractibleSpace_cone_ne_zero :
    ContractibleSpace ↥({t : E₁ × gramCone | t.2.1 = 0}ᶜ) := by
  let D : Set (E₁ × ℝ × ℂ) := {p | ‖p.2.2‖ ≤ p.2.1 ∧ 0 < p.2.1}
  have hD : Convex ℝ D := by
    have h₁ : Convex ℝ {p : E₁ × ℝ × ℂ | 0 < p.2.1} := convex_halfSpace_gt
      (f := fun p : E₁ × ℝ × ℂ => p.2.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    have h₂ : Convex ℝ {p : E₁ × ℝ × ℂ | ‖p.2.2‖ ≤ p.2.1} := by
      intro p hp q hq a b ha hb _
      change ‖a • p.2.2 + b • q.2.2‖ ≤ a • p.2.1 + b • q.2.1
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    exact h₂.inter h₁
  have : ContractibleSpace D := hD.contractibleSpace ⟨(0, 1, 0), by simp [D]⟩
  let φ : ↥({t : E₁ × gramCone | t.2.1 = 0}ᶜ) ≃ₜ D := {
    toFun := fun t => ⟨(t.1.1, t.1.2.1), t.1.2.2, lt_of_le_of_ne
      ((norm_nonneg _).trans t.1.2.2) fun h => t.2 (Prod.ext h.symm
        (norm_le_zero_iff.1 (t.1.2.2.trans h.ge)))⟩
    invFun := fun p => ⟨(p.1.1, ⟨p.1.2, p.2.1⟩), fun h => p.2.2.ne' (congrArg Prod.fst h)⟩
    left_inv := fun t => rfl
    right_inv := fun p => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact φ.toHomotopyEquiv.contractibleSpace

theorem isPreconnected_cone_interior :
    IsPreconnected ({t : E₁ × gramCone | ‖t.2.1.2‖ = t.2.1.1}ᶜ) := by
  let ι : E₁ × gramCone → E₁ × ℝ × ℂ := Prod.map id Subtype.val
  have hι : IsInducing ι := (IsEmbedding.id.prodMap .subtypeVal).isInducing
  rw [← hι.isPreconnected_image]
  have h₁ : ι '' ({t : E₁ × gramCone | ‖t.2.1.2‖ = t.2.1.1}ᶜ) = {p | ‖p.2.2‖ < p.2.1} := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact lt_of_le_of_ne t.2.2 ht
    · intro hp
      have hp' : ‖p.2.2‖ < p.2.1 := hp
      exact ⟨(p.1, ⟨p.2, hp'.le⟩), hp'.ne, rfl⟩
  rw [h₁]
  refine Convex.isPreconnected fun p hp q hq a b ha hb hab => ?_
  have hp' : ‖p.2.2‖ < p.2.1 := hp
  have hq' : ‖q.2.2‖ < q.2.1 := hq
  change ‖a • p.2.2 + b • q.2.2‖ < a • p.2.1 + b • q.2.1
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, smul_eq_mul,
    smul_eq_mul]
  rcases ha.eq_or_lt with h | h
  · rw [← h] at hab ⊢
    rw [zero_add] at hab
    rw [hab]
    linarith
  · nlinarith [mul_pos h (sub_pos.2 hp'), mul_nonneg hb (sub_pos.2 hq').le]

include hn in
/-- **The angle of a family of Gram matrices on a linear chart** is homotopic to the direction of
`w` or to its conjugate. -/
theorem homotopic_of_coneChart {j : C(E₁ × gramCone, X)}
    (hj : IsGramFamily {t : E₁ × gramCone | ‖t.2.1.2‖ = t.2.1.1} {t | t.2.1 = 0} (S.comp j))
    (h₀ : IsGramFamily {t : E₁ × gramCone | ‖t.2.1.2‖ = t.2.1.1} {t | t.2.1 = 0}
      (ContinuousMap.snd.comp (ContinuousMap.id _)))
    {μ : C(E₁ × FramePair n, FramePair n)}
    (hμ : ∀ (g : orthogonalGroup (Fin n) ℝ) u M, μ (u, g • M) = g • μ (u, M))
    (hμS : ∀ u M, pairGram (μ (u, M)) = S (j (u, ⟨pairGram M, pairGram_mem M⟩))) :
    (gramAngle hj).Homotopic (gramAngle h₀) ∨ (gramAngle hj).Homotopic (gramAngle h₀)⁻¹ := by
  have := contractibleSpace_cone_ne_zero (E₁ := E₁)
  refine homotopic_of_gramSpaceOver_equivalent hn (fun t ht => ?_) isPreconnected_cone_interior h₀
    hj (equivalent_gramSpaceOver hn _ _ _
      (μ := fun p => μ ((Pullback.fst _ p).1, Pullback.snd _ p)) ?_ (fun g p => hμ g _ _)
        fun p => ?_)
  · change ‖t.2.1.2‖ = t.2.1.1
    rw [show t.2.1 = 0 from ht]
    exact norm_zero
  · exact μ.continuous.comp ((continuous_fst.comp (Pullback.fst _).continuous).prodMk
      (Pullback.snd _).continuous)
  · rw [hμS, gramSpaceOver_proj]
    have h₁ : ((Pullback.fst _ p).1, (⟨pairGram (Pullback.snd _ p), pairGram_mem _⟩ : gramCone)) =
        Pullback.fst _ p := Prod.ext rfl (Subtype.ext (GramSpace.pairGram_snd p))
    rw [h₁]
    rfl

end Angle

/-! ### Linear slices at fixed points -/

open TwistedProduct in
/-- A slice at a fixed point is open. -/
theorem IsSlice.isOpen_of_fixed {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] {x : X} {F : Set X} (hF : IsSlice G x F) (hx : ∀ g : G, g • x = x) :
    IsOpen F := by
  obtain ⟨-, hS', ht⟩ := id hF
  have hR := ht.isOpenEmbedding.isOpen_range
  rw [range_twistedSMul] at hR
  convert hR using 1
  refine Subset.antisymm (subset_saturation F) fun y hy => ?_
  obtain ⟨g, hg⟩ := mem_univ_smul_iff.mp hy
  have := hF.smul_mem (show g ∈ stabilizer _ x from hx g) hg
  rwa [smul_inv_smul] at this

/-- **The linear chart of a linear slice at a fixed point** of `W(S)`. -/
theorem exists_gramChart {n : ℕ} (hn : 2 ≤ n) {X : Type} [TopologicalSpace X] [T2Space X]
    {S : C(X, gramCone)} {p : GramSpace hn S} (hp : ∀ g : orthogonalGroup (Fin n) ℝ, g • p = p)
    {F : Set (GramSpace hn S)} (hF : IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F) :
    ∃ (m : ℕ) (ρ : orthogonalGroup (Fin n) ℝ →*
        (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) (κ : GramChart S ρ),
      κ.base 0 = Pullback.fst _ p ∧ ∀ g v w, inner ℝ (ρ g v) (ρ g w) = inner ℝ v w := by
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  obtain ⟨m, ρ, e, hρ, he, hx0⟩ := hF.exists_zero
  let ι : orthogonalGroup (Fin n) ℝ →* stabilizer (orthogonalGroup (Fin n) ℝ) p :=
    { toFun g := ⟨g, hp g⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hι : Continuous ι := continuous_id.subtype_mk _
  have hopen : IsOpen F := hF.1.isOpen_of_fixed hp
  let π : orthogonalGroup (Fin n) ℝ →*
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    { toFun g := orthogonalOp ρ (ι g)
      map_one' := by rw [map_one, orthogonalOp_one]
      map_mul' g g' := by rw [map_mul, orthogonalOp_mul] }
  let ζ : EuclideanSpace ℝ (Fin m) → GramSpace hn S := fun v => (e.symm v : GramSpace hn S)
  have hζ : IsOpenEmbedding ζ := hopen.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  have hζg (g : orthogonalGroup (Fin n) ℝ) (v) : ζ (π g v) = g • ζ v := he (ι g) v
  have hfst (p q : GramSpace hn S) : Pullback.fst _ p = Pullback.fst _ q ↔
      ∃ g : orthogonalGroup (Fin n) ℝ, g • p = q := by
    refine ⟨fun h => ?_, fun ⟨g, hg⟩ => hg ▸ rfl⟩
    obtain ⟨g, hg⟩ := exists_smul_eq_of_pairGram_eq (M := Pullback.snd _ p)
      (M' := Pullback.snd _ q) (by rw [GramSpace.pairGram_snd, GramSpace.pairGram_snd, h])
    exact ⟨g, Pullback.ext h hg⟩
  refine ⟨m, π, ⟨⟨fun v => Pullback.fst _ (ζ v), (Pullback.fst _).continuous.comp hζ.continuous⟩,
    ⟨fun v => Pullback.snd _ (ζ v), (Pullback.snd _).continuous.comp hζ.continuous⟩,
    Pullback.isOpenMap_fst.comp hζ.isOpenMap, fun v v' => ?_, fun g v => ?_, fun g v => ?_,
    fun v => GramSpace.pairGram_snd _, ?_⟩, ?_, fun g v w => ?_⟩
  · change Pullback.fst _ (ζ v) = Pullback.fst _ (ζ v') ↔ _
    rw [hfst]
    exact exists_congr fun g => by rw [← hζg, hζ.injective.eq_iff]
  · change Pullback.snd _ (ζ _) = _
    rw [hζg]
    rfl
  · rw [← hζ.injective.eq_iff, hζg]
    exact ⟨fun h => congrArg (Pullback.snd _) h, fun h => Pullback.ext rfl h⟩
  · exact ((continuous_orthogonalOp ρ hρ).comp (hι.comp continuous_fst)).clm_apply continuous_snd
  · change Pullback.fst _ (ζ 0) = _
    have : ζ 0 = p := by
      change ((e.symm 0 : F) : GramSpace hn S) = p
      rw [← hx0, e.symm_apply_apply]
    rw [this]
  · exact ContinuousLinearMap.inner_map_map_of_mem_unitary (orthogonalOp_mem_unitary ρ (ι g)) v w

/-! ### Theorem V.10.2 -/

namespace BoundaryCollar

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  [T2Space X] {A : Set B} {k : ℕ} [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2)) (hA : IsClosed A)
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) {n : ℕ} (hn : 2 ≤ n)

/-- **A linear slice of `W(S)` over a point `a ∈ A`** makes `A` locally flat at `a`, and the
invariant of `S` at `a` is `±1`. -/
theorem isLocallyFlatAt_of_gramSpace {S : C(X, gramCone)}
    (h : IsGramFamily (range c.bottom) (c.bottom '' A) S) {a : A} {p : GramSpace hn S}
    (hp : Pullback.fst _ p = c.bottom a) {F : Set (GramSpace hn S)}
    (hF : IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F) :
    IsLocallyFlatAt k A (a : B) ∧ IsUnit (c.knotDegree hA oB oA h a) := by
  have hbot := c.isClosedEmbedding_bottom.isEmbedding
  -- the point is fixed
  have hp₀ : (pairGram (Pullback.snd _ p)).1 = 0 := by
    rw [GramSpace.pairGram_snd, hp]
    exact h.zero _ ⟨a, a.2, rfl⟩
  have hfix (g : orthogonalGroup (Fin n) ℝ) : g • p = p :=
    Pullback.ext rfl ((pairGram_fst_eq_zero_iff _).1 hp₀ g)
  obtain ⟨m, ρ, κ, h₀, hi⟩ := exists_gramChart hn hfix hF
  -- the submanifolds of `X`
  let eB : B ≃ₜ ↥(range c.bottom) := hbot.toHomeomorph
  let eA : A ≃ₜ ↥(c.bottom '' A) := hbot.homeomorphImage A
  have hdB (b : ↥(range c.bottom)) : IsLocallyEuclideanAt b (k + 2) := by
    have h₁ := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin (k + 2)))
      (eB.symm b)
    rw [finrank_euclideanSpace_fin] at h₁
    simpa using h₁.map eB.isOpenEmbedding
  have ha : c.bottom a ∈ c.bottom '' A := ⟨a, a.2, rfl⟩
  have hdA : IsLocallyEuclideanAt (⟨c.bottom a, ha⟩ : ↥(c.bottom '' A)) k := by
    have h₁ := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin k)) a
    rw [finrank_euclideanSpace_fin] at h₁
    exact h₁.map eA.isOpenEmbedding
  obtain ⟨Ψ, hΨ₀, hΨg⟩ := κ.exists_homeomorph hn h (image_subset_range _ _) ha hdA hdB
    (h₀.trans hp) hi
  obtain ⟨j, μ, hj, hjA, hjB, hj₀, hμ, hμS⟩ := κ.exists_coneChart hn h Ψ hΨ₀ hΨg
  rw [h₀, hp] at hj₀
  -- the chart of `B`
  let ι : EuclideanSpace ℝ (Fin k) × ℂ → EuclideanSpace ℝ (Fin k) × gramCone :=
    fun q => (q.1, ⟨(‖q.2‖, q.2), le_refl ‖q.2‖⟩)
  have hι : IsEmbedding ι := .of_comp (g := fun t : EuclideanSpace ℝ (Fin k) × gramCone =>
    (t.1, t.2.1.2)) (by fun_prop) (by fun_prop) IsEmbedding.id
  have hιB (q) : j (ι q) ∈ range c.bottom := (hjB _).2 rfl
  let e : C(EuclideanSpace ℝ (Fin k) × ℂ, B) :=
    ⟨fun q => eB.symm ⟨j (ι q), hιB q⟩, eB.symm.continuous.comp
      ((j.continuous.comp hι.continuous).subtype_mk _)⟩
  have he (q) : c.bottom (e q) = j (ι q) :=
    congrArg Subtype.val (eB.apply_symm_apply ⟨j (ι q), hιB q⟩)
  have heo : IsOpenEmbedding e := by
    refine ⟨.of_comp e.continuous hbot.continuous ?_, ?_⟩
    · rw [show c.bottom ∘ e = j ∘ ι from funext he]
      exact hj.isEmbedding.comp hι
    · have : range e = c.bottom ⁻¹' range j := by
        ext b
        constructor
        · rintro ⟨q, rfl⟩
          exact ⟨ι q, (he q).symm⟩
        · rintro ⟨t, ht⟩
          have h₁ : ‖t.2.1.2‖ = t.2.1.1 := (hjB t).1 (ht ▸ mem_range_self _)
          refine ⟨(t.1, t.2.1.2), hbot.injective ?_⟩
          rw [he, ← ht]
          exact congrArg j (Prod.ext rfl (Subtype.ext (Prod.ext h₁ rfl)))
      rw [this]
      exact hj.isOpen_range.preimage hbot.continuous
  have heA (q) : e q ∈ A ↔ q.2 = 0 := by
    rw [← hbot.injective.mem_set_image, he, hjA]
    exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext (norm_eq_zero.2 h) h⟩
  have hea : e (0, 0) = a := by
    refine hbot.injective ?_
    rw [he, ← hj₀]
    exact congrArg j (Prod.ext rfl (Subtype.ext (Prod.ext norm_zero rfl)))
  refine ⟨⟨e, heo, heA, hea⟩, (c.isUnit_knotDegree_iff oB hA oA h heo heA hea.symm).2 ?_⟩
  -- the degree of the angle
  have hgj := h.comap (A' := {t | t.2.1 = 0}) (B' := {t | ‖t.2.1.2‖ = t.2.1.1}) j
    (fun t => (hjA t).symm) fun t => (hjB t).symm
  have hg₀ : IsGramFamily {t : EuclideanSpace ℝ (Fin k) × gramCone | ‖t.2.1.2‖ = t.2.1.1}
      {t | t.2.1 = 0} (ContinuousMap.snd.comp (ContinuousMap.id _)) :=
    isGramFamily_model (fun t => Iff.rfl) fun t => Iff.rfl
  let ω : C(Circle, ↥({t : EuclideanSpace ℝ (Fin k) × gramCone | ‖t.2.1.2‖ = t.2.1.1} \
      {t | t.2.1 = 0})) :=
    ⟨fun z => ⟨ι (0, z), rfl, fun h => z.coe_ne_zero (congrArg Prod.snd h)⟩,
      (hι.continuous.comp (by fun_prop)).subtype_mk _⟩
  have h₁ : (gramAngle hg₀).comp ω = ContinuousMap.id Circle := by
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    change (z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ) = z
    rw [Circle.norm_coe, Complex.ofReal_one, div_one]
  have h₂ : (gramAngle hgj).comp ω =
      (c.knotAngle hA h).comp (linkingCircle hA e heA 0) := by
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    change (S (j (ι (0, z)))).1.2 / ((S (j (ι (0, z)))).1.1 : ℂ) =
      (S (c.bottom (e (0, z)))).1.2 / ((S (c.bottom (e (0, z)))).1.1 : ℂ)
    rw [he]
  rw [← h₂, Int.isUnit_iff]
  rcases homotopic_of_coneChart hn hgj hg₀ hμ hμS with H | H
  · refine .inl ?_
    have h₃ : ((gramAngle hgj).comp ω).Homotopic (ContinuousMap.id Circle) :=
      h₁ ▸ H.comp (.refl ω)
    rw [ContinuousMap.homotopic_iff_circleDegree_eq.1 h₃, ContinuousMap.circleDegree_id]
  · refine .inr ?_
    have h₃ : ((gramAngle hgj).comp ω).Homotopic ⟨fun z => (ContinuousMap.id Circle z)⁻¹,
        (ContinuousMap.id Circle).continuous.inv⟩ := by
      rw [← h₁]
      exact H.comp (.refl ω)
    rw [ContinuousMap.homotopic_iff_circleDegree_eq.1 h₃, ContinuousMap.circleDegree_inv,
      ContinuousMap.circleDegree_id]

variable [CompactSpace X] [SecondCountableTopology X] [ContractibleSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ]
  {W : Type} [TopologicalSpace W] [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
  (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) W)

/-- **Amenable spaces are locally smooth off the wild points of `A`** (Bredon, *Introduction to
Compact Transformation Groups*, Theorem V.10.2 (p. 285)): they have linear slices at all points
except those over the points of `A` at which `A` is not locally flat in `B`. -/
theorem exists_isLinearSlice_of_isAmenable (hs : c.IsAmenable hA oB oA hn s) {w : W}
    (hw : ∀ a : A, s.proj w = c.bottom a → IsLocallyFlatAt k A (a : B)) :
    ∃ F : Set W, IsLinearSlice (orthogonalGroup (Fin n) ℝ) w F := by
  by_cases h : s.proj w ∈ c.bottom '' A
  · obtain ⟨a, ha, hwa⟩ := h
    exact c.exists_isLinearSlice_of_isLocallyFlatAt hn oB hA oA s hs (a := ⟨a, ha⟩)
      (hw ⟨a, ha⟩ hwa.symm) hwa.symm
  · exact c.exists_isLinearSlice_of_notMem hn oB hA oA s h

/-- **The points of an amenable space with linear slices** are those not over a wild point of `A`
(Bredon, *Introduction to Compact Transformation Groups*, Theorem V.10.2 (p. 285)). -/
theorem exists_isLinearSlice_iff (hs : c.IsAmenable hA oB oA hn s) (w : W) :
    (∃ F : Set W, IsLinearSlice (orthogonalGroup (Fin n) ℝ) w F) ↔
      ∀ a : A, s.proj w = c.bottom a → IsLocallyFlatAt k A (a : B) := by
  refine ⟨fun ⟨F, hF⟩ a ha => ?_, c.exists_isLinearSlice_of_isAmenable oB hA oA hn s hs⟩
  obtain ⟨S, h, ⟨θ, hθ⟩, -⟩ := hs
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  have h₁ := hF.map θ.toHomeomorph.isOpenEmbedding fun g y => θ.map_smul g y
  exact (c.isLocallyFlatAt_of_gramSpace oB hA oA hn h ((hθ w).trans ha) h₁).1

/-- **Local smoothness over a contractible manifold** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.10.2 (p. 285)): an `O(n)`-space over `X` with orbit types
`O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on `B - A` and `O(n)/O(n - 2)` on `X - B` is locally smooth if
and only if `A` is locally flat in `B` and the action is amenable. -/
theorem isLocallySmooth_iff :
    IsLocallySmooth (orthogonalGroup (Fin n) ℝ) W ↔
      (∀ a : A, IsLocallyFlatAt k A (a : B)) ∧ c.IsAmenable hA oB oA hn s := by
  constructor
  · intro hW
    have := c.pathConnectedSpace_compl hA oB oA
    have : ConnectedSpace ↥Aᶜ := inferInstanceAs (ConnectedSpace (complOpens hA))
    have : MetrizableSpace X := metrizableSpace_of_t3_secondCountable X
    obtain ⟨S, h, hs⟩ := exists_gramSpaceOver_equivalent hn c hA s
    have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
    have key (a : A) : IsLocallyFlatAt k A (a : B) ∧ IsUnit (c.knotDegree hA oB oA h a) := by
      let p : GramSpace hn S := GramSpace.mk (c.bottom a) (gramSection hn (S (c.bottom a)))
        (pairGram_gramSection hn (S _).2)
      obtain ⟨F, hF⟩ := hs.symm.exists_isLinearSlice (x := c.bottom a) (w := p)
        (fun w _ => hW w) rfl
      exact c.isLocallyFlatAt_of_gramSpace oB hA oA hn h (p := p) rfl hF
    exact ⟨fun a => (key a).1, S, h, hs, fun a => (key a).2⟩
  · rintro ⟨hf, hs⟩ w
    exact c.exists_isLinearSlice_of_isAmenable oB hA oA hn s hs fun a _ => hf a

include oB hA oA in
/-- **The classes of locally smooth actions** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem V.10.2 (p. 285), the count): if `A ≠ ∅` is locally flat in `B` and has `r`
components, then there are exactly `2^{r-1}` equivalence classes over `X` of locally smooth
`O(n)`-spaces with the given orbit types. -/
theorem exists_locallySmooth_classes (hk : k ≠ 0) [Nonempty A]
    (hf : ∀ a : A, IsLocallyFlatAt k A (a : B)) :
    Finite (ConnectedComponents A) ∧
    ∃ (S : Fin (2 ^ (Nat.card (ConnectedComponents A) - 1)) → C(X, gramCone))
      (h : ∀ i, IsGramFamily (range c.bottom) (c.bottom '' A) (S i)),
      (∀ i, IsLocallySmooth (orthogonalGroup (Fin n) ℝ) (GramSpace hn (S i))) ∧
      ∀ (W : Type) [TopologicalSpace W] [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
        [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
        (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) W),
        IsLocallySmooth (orthogonalGroup (Fin n) ℝ) W →
          ∃! i, s.Equivalent (gramSpaceOver hn (S i) ((h i).knotStructure_eq (n := n))) := by
  obtain ⟨hfin, S, h, hS, hu⟩ := c.exists_amenable_classes hA oB oA hn hk
  refine ⟨hfin, S, h, fun i => ?_, fun W _ _ _ _ s hW =>
    hu W s ((c.isLocallySmooth_iff oB hA oA hn s).1 hW).2⟩
  have : T2Space (GramSpace hn (S i)) := inferInstanceAs (T2Space (Subtype _))
  exact (c.isLocallySmooth_iff oB hA oA hn _).2 ⟨hf, hS i⟩

end BoundaryCollar

end TopComb
