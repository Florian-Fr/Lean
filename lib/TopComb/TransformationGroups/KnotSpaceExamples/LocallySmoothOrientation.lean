module

public import TopComb.TransformationGroups.KnotSpaceConverse
public import TopComb.TransformationGroups.KnotSpaceExamples.NormalOrientation
public import TopComb.Index.EquivHopf.IndexModel

/-!
# Locally smooth `O(n)`-spaces and orientations of the fixed point set

Let `X` be a compact contractible `(k + 3)`-manifold with boundary `B` and `A ⊆ B` a closed
`k`-manifold. Let `W` be an `O(n)`-space over `X`, `n ≥ 2`, with orbit types `O(n)/O(n)` on `A`,
`O(n)/O(n - 1)` on `B - A` and `O(n)/O(n - 2)` on `X - B`. If `W` is locally smooth, then `A` is
orientable (`TopComb.BoundaryCollar.nonempty_orientation_of_isLinearSlice`; Bredon,
*Introduction to Compact Transformation Groups*, Exercise V.3 (p. 294)).

The complement `B - A` is connected, since `A` has covering dimension at most `k`. So `W` is the
space of a family `S = (r, w)` of Gram matrices, and `w : B → ℂ` has the zero set `A`. A linear
slice at a point over `a ∈ A` gives a normal chart of `w` at `a`.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Module TauCeti unitInterval

namespace TopComb

open AlexanderDuality Cech

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### Normal charts from the direction of a map -/

section Direction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The direction `q/|q|` of a map `q` without zeros. -/
def directionMap {T : Type*} [TopologicalSpace T] (q : C(T, ℂ)) (h : ∀ t, q t ≠ 0) :
    C(T, Circle) where
  toFun t := ⟨q t / (‖q t‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (h t))])⟩
  continuous_toFun := Continuous.subtype_mk (q.continuous.div
    (Complex.continuous_ofReal.comp q.continuous.norm) fun t =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h t))) _

omit [NormedSpace ℝ E] in
/-- A map `q : E × ℂ → ℂ` vanishing exactly on `E × 0` whose direction is homotopic to the
direction of the projection is homotopic to the projection through maps vanishing exactly on
`E × 0`. -/
theorem exists_homotopy_of_directionMap (q : C(E × ℂ, ℂ)) (hq : ∀ p, q p = 0 ↔ p.2 = 0)
    (H : (directionMap (q.comp (⟨Subtype.val, continuous_subtype_val⟩ :
        C({p : E × ℂ // p.2 ≠ 0}, E × ℂ)))
    fun p => (hq p).not.2 p.2).Homotopic
      (directionMap ⟨fun p : {p : E × ℂ // p.2 ≠ 0} => p.1.2, by fun_prop⟩ fun p => p.2)) :
    ∃ G : C(I × (E × ℂ), ℂ), (∀ p, G (0, p) = q p) ∧ (∀ p, G (1, p) = p.2) ∧
      ∀ t p, G (t, p) = 0 → p.2 = 0 := by
  classical
  obtain ⟨K⟩ := H
  let ρ : I × (E × ℂ) → ℝ := fun x => (1 - (x.1 : ℝ)) * ‖q x.2‖ + x.1 * ‖x.2.2‖
  have hρ : Continuous ρ := by fun_prop
  let G : I × (E × ℂ) → ℂ := fun x =>
    if h : x.2.2 = 0 then 0 else (ρ x : ℂ) * (K (x.1, ⟨x.2, h⟩) : ℂ)
  have hG₀ {x : I × (E × ℂ)} (h : x.2.2 = 0) : G x = 0 := dite_eq_left h
  have hG₁ {x : I × (E × ℂ)} (h : x.2.2 ≠ 0) : G x = (ρ x : ℂ) * (K (x.1, ⟨x.2, h⟩) : ℂ) :=
    dite_eq_right h
  have hρ₀ {x : I × (E × ℂ)} : 0 ≤ ρ x :=
    add_nonneg (mul_nonneg (sub_nonneg.2 x.1.2.2) (norm_nonneg _))
      (mul_nonneg x.1.2.1 (norm_nonneg _))
  have hρ₁ {x : I × (E × ℂ)} (h : x.2.2 ≠ 0) : ρ x ≠ 0 := fun h₀ => by
    have h₁ : 0 < ‖q x.2‖ := norm_pos_iff.2 ((hq _).not.2 h)
    have h₂ : 0 < ‖x.2.2‖ := norm_pos_iff.2 h
    have h₃ := x.1.2.1
    have h₄ := x.1.2.2
    have h₅ : (1 - (x.1 : ℝ)) * ‖q x.2‖ + x.1 * ‖x.2.2‖ = 0 := h₀
    rcases h₃.eq_or_lt with h₆ | h₆
    · rw [← h₆] at h₅
      simp only [sub_zero, one_mul, zero_mul, add_zero] at h₅
      exact h₁.ne' h₅
    · nlinarith [mul_pos h₆ h₂, mul_nonneg (sub_nonneg.2 h₄) h₁.le]
  have hGn (x : I × (E × ℂ)) : ‖G x‖ ≤ ρ x := by
    by_cases h : x.2.2 = 0
    · rw [hG₀ h, norm_zero]
      exact hρ₀
    · rw [hG₁ h, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ₀]
  have hG : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x.2.2 = 0
    · have h₁ : ρ x = 0 := by
        change (1 - (x.1 : ℝ)) * ‖q x.2‖ + x.1 * ‖x.2.2‖ = 0
        rw [(hq _).2 h, h, norm_zero, mul_zero, mul_zero, add_zero]
      have h₂ : G x = 0 := norm_le_zero_iff.1 ((hGn x).trans h₁.le)
      rw [ContinuousAt, h₂]
      exact squeeze_zero_norm hGn (h₁ ▸ hρ.tendsto x)
    · have hU : IsOpen {x : I × (E × ℂ) | x.2.2 ≠ 0} :=
        isOpen_ne_fun (by fun_prop) continuous_const
      refine ContinuousOn.continuousAt (s := {x : I × (E × ℂ) | x.2.2 ≠ 0}) ?_ (hU.mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      have h₁ : Continuous fun x : {x : I × (E × ℂ) | x.2.2 ≠ 0} =>
          (ρ x : ℂ) * (K (x.1.1, ⟨x.1.2, x.2⟩) : ℂ) := by fun_prop
      refine h₁.congr fun x => ?_
      exact (hG₁ x.2).symm
  refine ⟨⟨G, hG⟩, fun p => ?_, fun p => ?_, fun t p h => ?_⟩
  · by_cases h : p.2 = 0
    · rw [(hq p).2 h]
      exact hG₀ (x := (0, p)) h
    · refine (hG₁ (x := (0, p)) h).trans ?_
      have h₁ : (‖q p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ((hq p).not.2 h))
      rw [K.apply_zero]
      change (((1 - (0 : ℝ)) * ‖q p‖ + 0 * ‖p.2‖ : ℝ) : ℂ) * (q p / (‖q p‖ : ℂ)) = q p
      rw [sub_zero, one_mul, zero_mul, add_zero, mul_div_cancel₀ _ h₁]
  · by_cases h : p.2 = 0
    · rw [h]
      exact hG₀ (x := (1, p)) h
    · refine (hG₁ (x := (1, p)) h).trans ?_
      have h₁ : (‖p.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
      rw [K.apply_one]
      change (((1 - (1 : ℝ)) * ‖q p‖ + 1 * ‖p.2‖ : ℝ) : ℂ) * (p.2 / (‖p.2‖ : ℂ)) = p.2
      rw [sub_self, zero_mul, one_mul, zero_add, mul_div_cancel₀ _ h₁]
  · by_contra h₀
    have h₁ : (ρ (t, p) : ℂ) * (K (t, ⟨p, h₀⟩) : ℂ) = 0 :=
      (hG₁ (x := (t, p)) h₀).symm.trans h
    rcases mul_eq_zero.1 h₁ with h₂ | h₂
    · exact hρ₁ (x := (t, p)) h₀ (Complex.ofReal_eq_zero.1 h₂)
    · exact (K (t, ⟨p, h₀⟩)).coe_ne_zero h₂

end Direction

namespace BoundaryCollar

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  [T2Space X] {A : Set B} {k : ℕ} [T2Space B] {n : ℕ}

/-- The off-diagonal entry `w : B → ℂ` of a family of Gram matrices on the boundary. -/
def boundaryEntry (S : C(X, gramCone)) : C(B, ℂ) :=
  ⟨fun b => (S (c.bottom b)).1.2, by fun_prop⟩

omit [T2Space X] [T2Space B] in
theorem boundaryEntry_eq_zero_iff {S : C(X, gramCone)}
    (h : IsGramFamily (range c.bottom) (c.bottom '' A) S) (b : B) :
    c.boundaryEntry S b = 0 ↔ b ∈ A := by
  have h₁ : ‖c.boundaryEntry S b‖ = (S (c.bottom b)).1.1 := h.boundary _ (mem_range_self b)
  rw [← norm_eq_zero, h₁, ← c.isClosedEmbedding_bottom.injective.mem_set_image]
  exact ⟨fun h₂ => by_contra fun h₃ => (h.pos _ h₃).ne' h₂, h.zero _⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]

omit [T2Space B] in
/-- **A linear slice of `W(S)` over a point `a ∈ A`** gives a normal chart at `a` of the entry `w`
of `S`. -/
theorem exists_isNormalChart_of_isLinearSlice (hn : 2 ≤ n) {S : C(X, gramCone)}
    (h : IsGramFamily (range c.bottom) (c.bottom '' A) S) {a : A} {p : GramSpace hn S}
    (hp : Pullback.fst _ p = c.bottom a) {F : Set (GramSpace hn S)}
    (hF : IsLinearSlice (orthogonalGroup (Fin n) ℝ) p F) :
    ∃ e : C(EuclideanSpace ℝ (Fin k) × ℂ, B),
      IsNormalChart (c.boundaryEntry S) A e ∧ e (0, 0) = a := by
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
  -- the angle in the chart
  have hgj := h.comap (A' := {t | t.2.1 = 0}) (B' := {t | ‖t.2.1.2‖ = t.2.1.1}) j
    (fun t => (hjA t).symm) fun t => (hjB t).symm
  have hg₀ : IsGramFamily {t : EuclideanSpace ℝ (Fin k) × gramCone | ‖t.2.1.2‖ = t.2.1.1}
      {t | t.2.1 = 0} (ContinuousMap.snd.comp (ContinuousMap.id _)) :=
    isGramFamily_model (fun t => Iff.rfl) fun t => Iff.rfl
  let Y := {p : EuclideanSpace ℝ (Fin k) × ℂ // p.2 ≠ 0}
  let ω : C(Y, ↥({t : EuclideanSpace ℝ (Fin k) × gramCone | ‖t.2.1.2‖ = t.2.1.1} \
      {t | t.2.1 = 0})) :=
    ⟨fun p => ⟨ι p.1, rfl, fun h => p.2 (congrArg Prod.snd h)⟩,
      (hι.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let q : C(EuclideanSpace ℝ (Fin k) × ℂ, ℂ) := (c.boundaryEntry S).comp e
  have hq (p) : q p = 0 ↔ p.2 = 0 := (c.boundaryEntry_eq_zero_iff h (e p)).trans (heA p)
  let θ : C(Y, Circle) := directionMap (q.comp
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, EuclideanSpace ℝ (Fin k) × ℂ)))
    fun p => (hq p).not.2 p.2
  let θ₀ : C(Y, Circle) := directionMap ⟨fun p => p.1.2, by fun_prop⟩ fun p => p.2
  have h₁ : (gramAngle hg₀).comp ω = θ₀ := rfl
  have h₂ : (gramAngle hgj).comp ω = θ := by
    refine ContinuousMap.ext fun p => Subtype.ext ?_
    have h₃ := h.boundary _ (mem_range_self (e p))
    change (S (j (ι p.1))).1.2 / ((S (j (ι p.1))).1.1 : ℂ) =
      (S (c.bottom (e p))).1.2 / ((‖(S (c.bottom (e p))).1.2‖ : ℝ) : ℂ)
    rw [h₃, he]
  rcases homotopic_of_coneChart hn hgj hg₀ hμ hμS with H | H
  · refine ⟨e, ⟨heo, heA, exists_homotopy_of_directionMap q hq ?_⟩, hea⟩
    have h₃ := H.comp (.refl ω)
    rwa [h₁, h₂] at h₃
  · -- compose the chart with the conjugation of `ℂ`
    let C : EuclideanSpace ℝ (Fin k) × ℂ ≃ₜ EuclideanSpace ℝ (Fin k) × ℂ :=
      (Homeomorph.refl _).prodCongr Complex.conjCLE.toHomeomorph
    have hC (p) : (C p).2 = 0 ↔ p.2 = 0 := map_eq_zero (starRingEnd ℂ)
    let C' : C(Y, Y) := ⟨fun p => ⟨C p.1, (hC _).not.2 p.2⟩,
      (C.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine ⟨e.comp ⟨C, C.continuous⟩, ⟨heo.comp C.isOpenEmbedding, fun p => (heA _).trans (hC p),
      exists_homotopy_of_directionMap (q.comp ⟨C, C.continuous⟩)
        (fun p => (hq _).trans (hC p)) ?_⟩, ?_⟩
    · have h₃ := (H.comp (.refl ω)).comp (.refl C')
      rw [h₂] at h₃
      have h₄ : (((gramAngle hg₀)⁻¹).comp ω).comp C' = θ₀ := by
        refine ContinuousMap.ext fun p => ?_
        change (θ₀ (C' p))⁻¹ = θ₀ p
        refine Subtype.ext ?_
        rw [Circle.coe_inv_eq_conj]
        change (starRingEnd ℂ) ((starRingEnd ℂ) p.1.2 / ((‖(starRingEnd ℂ) p.1.2‖ : ℝ) : ℂ)) =
          p.1.2 / ((‖p.1.2‖ : ℝ) : ℂ)
        rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal, Complex.norm_conj]
      rw [h₄] at h₃
      exact h₃
    · exact (congrArg e (Prod.ext rfl (map_zero (starRingEnd ℂ)) :
        C (0, 0) = (0, 0))).trans hea

/-! ### The complement of `A` and the orientation of `A` -/

variable [SecondCountableTopology B] [CompactSpace B] [CompactSpace X]
  [SecondCountableTopology X] [ContractibleSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 3))) ↥(range c.bottom)ᶜ]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2)) (hA : IsClosed A)

include c oB in
/-- **The complement of a closed `k`-manifold in the boundary of a contractible `(k + 3)`-manifold
is path connected**, whether the submanifold is orientable or not. -/
theorem pathConnectedSpace_compl_of_chartedSpace : PathConnectedSpace (complOpens hA) := by
  have := c.contractibleSpace_interior
  have := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨f, hf⟩ := c.exists_top_iso (k := k)
  have hB : finrank ℝ (EuclideanSpace ℝ (Fin (k + 2))) = k + 2 := finrank_euclideanSpace_fin
  have hk : finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  let g := complDuality oB hB intModule hA (k + 2) 0 rfl
  have hg : Bijective g := bijective_complDuality oB hB intModule hA (k + 2) 0 rfl
  have hdim : CoveringDimLE A k := coveringDimLE_iff_hasCoveringDimLE.2
    (coveringDim_le_iff.1 (isLocallyEuclidean_of_finrank_eq (Y := A) hk).coveringDim_le)
  have h (p : ℕ) (hp : k < p) : Subsingleton (cohomology PUnit.{1} A ∅ intModule p) :=
    subsingleton_cohomology_of_coveringDimLE hdim ∅ intModule hp
  have h₁ := h (k + 1) (by lia)
  have h₂ := h (k + 2) (by lia)
  let r := cohomologyMapOfSubset PUnit.{1} .rel (empty_subset A) intModule (k + 2)
  have hr : Bijective r := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨z, hz⟩ := (exact_closedPair₃ A intModule (k + 1) hA x).1 hx
      rw [← hz, Subsingleton.elim z 0, map_zero]
    · exact (exact_closedPair₁ A intModule (k + 2) hA y).1 (Subsingleton.elim _ _)
  let e : singularHomology intModule 0 (TopCat.of (complOpens hA)) ≃+
      cohomology PUnit.{1} B A intModule (k + 2) :=
    (AddEquiv.ofBijective g.hom.toAddMonoidHom hg).symm
  exact pathConnectedSpace_of_zeroth ((f.comp r.hom.toAddMonoidHom).comp e.toAddMonoidHom)
    ((hf.comp hr).comp e.bijective)

include oB hA in
/-- **The fixed point set of a locally smooth `O(n)`-space is orientable** (Bredon, *Introduction to
Compact Transformation Groups*, Exercise V.3 (p. 294)): let `X` be a compact contractible
`(k + 3)`-manifold with boundary `B`, `A ⊆ B` a closed `k`-manifold and `W` an `O(n)`-space over
`X`, `n ≥ 2`, with orbit types `O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on `B - A` and `O(n)/O(n - 2)` on
`X - B`. If `W` has linear slices at the points over `A`, then `A` is orientable. -/
theorem nonempty_orientation_of_isLinearSlice (hn : 2 ≤ n) {W : Type} [TopologicalSpace W]
    [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) W)
    (hW : ∀ w : W, s.proj w ∈ c.bottom '' A →
      ∃ F : Set W, IsLinearSlice (orthogonalGroup (Fin n) ℝ) w F) :
    Nonempty (HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k) := by
  have := c.pathConnectedSpace_compl_of_chartedSpace oB hA
  have : ConnectedSpace ↥Aᶜ := inferInstanceAs (ConnectedSpace (complOpens hA))
  have : MetrizableSpace X := metrizableSpace_of_t3_secondCountable X
  obtain ⟨S, h, hs⟩ := exists_gramSpaceOver_equivalent hn c hA s
  have : T2Space (GramSpace hn S) := inferInstanceAs (T2Space (Subtype _))
  have key (a : A) : ∃ e : C(EuclideanSpace ℝ (Fin k) × ℂ, B),
      IsNormalChart (c.boundaryEntry S) A e ∧ e (0, 0) = a := by
    let p : GramSpace hn S := GramSpace.mk (c.bottom a) (gramSection hn (S (c.bottom a)))
      (pairGram_gramSection hn (S _).2)
    obtain ⟨F, hF⟩ := hs.symm.exists_isLinearSlice (x := c.bottom a) (w := p)
      (fun w hw => hW w (hw ▸ ⟨a, a.2, rfl⟩)) rfl
    exact c.exists_isNormalChart_of_isLinearSlice hn h (p := p) rfl hF
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin (k + 2))) =
      finrank ℝ (EuclideanSpace ℝ (Fin k) × ℂ) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Complex.finrank_real_complex]
  let L := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) hd
  let : ChartedSpace (EuclideanSpace ℝ (Fin k) × ℂ) (EuclideanSpace ℝ (Fin (k + 2))) :=
    L.symm.toHomeomorph.chartedSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin k) × ℂ) B :=
    ChartedSpace.comp _ (EuclideanSpace ℝ (Fin (k + 2))) B
  have h₁ := nonempty_orientation_of_isNormalChart (n := k + 2)
    (by rw [Complex.finrank_real_complex]; exact two_pos)
    (by rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex])
    (EquivHopf.changeOrientationModel (EuclideanSpace ℝ (Fin k) × ℂ) oB hd) key
  rwa [finrank_euclideanSpace_fin] at h₁

include oB hA in
/-- **There is no locally smooth `O(n)`-space over a nonorientable `A`** (Bredon, *Introduction to
Compact Transformation Groups*, Exercise V.3 (p. 294)): if the closed `k`-manifold `A` in the
boundary `B` of the compact contractible `(k + 3)`-manifold `X` is not orientable, then no
`O(n)`-space over `X`, `n ≥ 2`, with orbit types `O(n)/O(n)` on `A`, `O(n)/O(n - 1)` on `B - A` and
`O(n)/O(n - 2)` on `X - B` is locally smooth. -/
theorem not_isLocallySmooth_of_isEmpty_orientation (hn : 2 ≤ n)
    (hA' : IsEmpty (HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)) {W : Type}
    [TopologicalSpace W] [T2Space W] [MulAction (orthogonalGroup (Fin n) ℝ) W]
    [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (s : SpaceOver (knotStructure n (range c.bottom) (c.bottom '' A)) W) :
    ¬ IsLocallySmooth (orthogonalGroup (Fin n) ℝ) W := fun hW =>
  not_isEmpty_iff.2 (c.nonempty_orientation_of_isLinearSlice oB hA hn s fun w _ => hW w) hA'

end BoundaryCollar

end TopComb
