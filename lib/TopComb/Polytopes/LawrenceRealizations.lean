module

public import TopComb.Polytopes.LawrencePolytopes
import Mathlib.Topology.Instances.Matrix

/-!
# Realizations of Lawrence polytopes

A Gale diagram that consists of the vectors `g i` and `-g i` is the diagram of a polytope if and
only if no `g i` is needed to span the space. By rigidity the labelled configurations that are
combinatorially equivalent to such a polytope are exactly those with a Gale diagram of the same form
`g' i`, `-g' i`, where `g'` has the same oriented matroid as `g`. So the realizations of the
polytope, up to affine maps, are the realizations of the oriented matroid of `g`, up to linear maps
and positive factors. A continuous family of realizations of the polytope gives a continuous family
of realizations of the oriented matroid, in which the vectors of a basis can be fixed.

## Main results

* `exists_isGaleDiagram_elim_neg_iff`: the doubled configuration is the Gale diagram of a polytope
  if and only if the vectors `g j`, `j ≠ i`, span the space for every `i`.
* `labelledEquivalent_iff_of_isGaleDiagram_elim_neg`: the combinatorial type in terms of any Gale
  diagram of the second configuration, and `labelledEquivalent_iff_exists_isGaleDiagram`.
* `exists_continuous_isGaleDiagram`: **continuous families of realizations**.
* `exists_equiv_pointMatroid_lawrencePoints_smul`: changes of signs in the vector configuration do
  not change the Lawrence polytope up to the labels.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 6.6.
-/

public section

noncomputable section

open Set Convex Matrix TopComb.SignVector TopComb.VectorConfiguration TopComb.OrientedMatroid
  Module Sum

namespace TopComb.Polytopes

variable {ι κ W W' E E' : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W] [AddCommGroup W']
  [Module ℝ W'] {g : ι → W}

/-! ### Doubled configurations as Gale diagrams -/

private theorem sign_aux : ∀ a : SignType, a ≠ 0 → a = 1 ∨ -a = 1 := by decide

private theorem ofVectors_elim_neg (g : ι → W) :
    ofVectors ℝ (Sum.elim g (-g)) = (ofVectors ℝ g).addOpposites id :=
  ofVectors_addOpposites g id

/-- **Doubled configurations as Gale diagrams of polytopes**: the vectors `g i` and `-g i` are a
Gale diagram of the vertices of a polytope if and only if the other vectors `g j` span the space of
`g` for every `i`. In terms of the dual configuration `v` this means `v i ≠ 0`. -/
theorem exists_isGaleDiagram_elim_neg_iff (hg : Submodule.span ℝ (range g) = ⊤) {d : ℕ}
    (hd : finrank ℝ W + d + 1 = 2 * Fintype.card ι) :
    (∃ x : ι ⊕ ι → EuclideanSpace ℝ (Fin d), ConvexIndependent ℝ x ∧
      affineSpan ℝ (range x) = ⊤ ∧ IsGaleDiagram x (Sum.elim g (-g))) ↔
        ∀ i, Submodule.span ℝ (g '' {i}ᶜ) = ⊤ := by
  classical
  have h0 : Submodule.span ℝ (range (Sum.elim g (-g))) = ⊤ := (span_range_elim_neg g id).trans hg
  rw [exists_isGaleDiagram_iff (by rw [h0, finrank_top, Fintype.card_sum]; omega)]
  -- a functional that is zero on all vectors but one
  have key : ∀ C ∈ (ofVectors ℝ (Sum.elim g (-g))).covectors, ∀ i, C (inr i) = -C (inl i) := by
    rw [ofVectors_elim_neg]
    rintro _ ⟨X, -, rfl⟩ i
    rfl
  constructor
  · intro h i
    by_contra hi
    obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hi)
    have h1 : ∀ j, j ≠ i → φ (g j) = 0 := fun j hj => hφ' (Submodule.subset_span ⟨j, hj, rfl⟩)
    let X : ι ⊕ ι → SignType := fun a => SignType.sign (φ (Sum.elim g (-g) a))
    have hX : X ∈ (ofVectors ℝ (Sum.elim g (-g))).covectors := ⟨φ, fun _ => rfl⟩
    have hX0 : X ≠ 0 := by
      intro h2
      apply hφ
      rw [← LinearMap.ker_eq_top, eq_top_iff, ← h0, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact sign_eq_zero_iff.1 (congrFun h2 a)
    obtain ⟨a, ha⟩ : ∃ a, X a ≠ 0 := by
      by_contra! h2
      exact hX0 (funext h2)
    obtain ⟨C, hC, hCX, -⟩ := exists_cocircuit_conforms hX ha
    have h2 := h C hC
    have h3 : ∀ j, j ≠ i → C (inl j) = 0 := by
      intro j hj
      by_contra h4
      refine h4 ((hCX _ h4).trans ?_)
      change SignType.sign (φ (g j)) = 0
      rw [h1 j hj, sign_zero]
    obtain ⟨s, hs⟩ : ∃ s : ι ⊕ ι, {a | C a = 1} ⊆ {s} := by
      have h4 : ∀ a, C a = 1 → a = inl i ∨ a = inr i := by
        rintro (j | j) hj <;> by_contra h5
        · rw [h3 j fun h6 => h5 (Or.inl (h6 ▸ rfl))] at hj
          exact absurd hj (by decide)
        · rw [key C hC.1, h3 j fun h6 => h5 (Or.inr (h6 ▸ rfl))] at hj
          exact absurd hj (by decide)
      by_cases h5 : C (inl i) = 1
      · refine ⟨inl i, fun a ha => (h4 a ha).resolve_right ?_⟩
        rintro rfl
        have h6 : C (inr i) = 1 := ha
        rw [key C hC.1, h5] at h6
        exact absurd h6 (by decide)
      · refine ⟨inr i, fun a ha => (h4 a ha).resolve_left ?_⟩
        rintro rfl
        exact h5 ha
    have h4 := (ncard_le_ncard hs).trans_eq (ncard_singleton s)
    omega
  · intro h C hC
    obtain ⟨φ, hφ⟩ := hC.1
    have h1 : ∀ i, SignType.sign (φ (g i)) = C (inl i) := fun i => hφ (inl i)
    -- there are two indices with values different from zero
    have h2 : ∀ i, ∃ j ≠ i, C (inl j) ≠ 0 := by
      intro i
      by_contra! h3
      have h4 : φ = 0 := by
        rw [← LinearMap.ker_eq_top, eq_top_iff, ← h i, Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        exact sign_eq_zero_iff.1 ((h1 j).trans (h3 j hj))
      apply hC.2.1
      funext a
      rw [← hφ, h4]
      exact sign_zero
    have : Nonempty ι := by
      by_contra h3
      rw [not_nonempty_iff] at h3
      exact hC.2.1 (funext fun a => isEmptyElim (Sum.elim id id a : ι))
    obtain ⟨i, -, hi⟩ := h2 (Classical.arbitrary ι)
    obtain ⟨j, hj, hj'⟩ := h2 i
    let s : ι → ι ⊕ ι := fun k => if C (inl k) = 1 then inl k else inr k
    have hs : ∀ k, C (inl k) ≠ 0 → C (s k) = 1 := by
      intro k hk
      by_cases h3 : C (inl k) = 1
      · simp only [s, h3, ite_true]
      · simp only [s, h3, ite_false]
        rw [key C hC.1]
        exact (sign_aux _ hk).resolve_left h3
    have hs' : ∀ k, Sum.elim id id (s k) = k := by
      intro k
      by_cases h3 : C (inl k) = 1 <;> simp [s, h3]
    rw [← ncard_pair fun h3 : s j = s i => hj (by rw [← hs' j, h3, hs'])]
    refine ncard_le_ncard ?_
    rintro _ (rfl | rfl)
    exacts [hs j hj', hs i hi]

/-! ### The combinatorial type in terms of Gale diagrams -/

/-- Two vectors on which all functionals have opposite signs are negative multiples of each other.
-/
theorem exists_eq_neg_smul_of_sign {a b : W}
    (h : ∀ φ : W →ₗ[ℝ] ℝ, SignType.sign (φ b) = -SignType.sign (φ a)) :
    ∃ c : ℝ, 0 < c ∧ b = -(c • a) := by
  by_cases hb : b ∈ Submodule.span ℝ {a}
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    by_cases ha : a = 0
    · exact ⟨1, one_pos, by simp [ha]⟩
    · obtain ⟨φ, hφ⟩ : ∃ φ : Dual ℝ W, φ a ≠ 0 := by
        by_contra! h'
        exact ha ((forall_dual_apply_eq_zero_iff ℝ _).1 h')
      have h1 := h φ
      rw [map_smul, smul_eq_mul, sign_mul] at h1
      have h2 : ∀ s t : SignType, t ≠ 0 → s * t = -t → s = -1 := by decide
      have h3 := h2 _ _ (sign_ne_zero.2 hφ) h1
      exact ⟨-c, neg_pos.2 (sign_eq_neg_one_iff.1 h3), by rw [neg_smul, neg_neg]⟩
  · obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_le_ker_of_notMem hb
    have h1 := h φ
    rw [show φ a = 0 from hφ' (Submodule.mem_span_singleton_self a), sign_zero, neg_zero,
      sign_eq_zero_iff] at h1
    exact absurd h1 hφ

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {x : ι ⊕ ι → E} {y : ι ⊕ ι → E'}

/-- **Rigidity in terms of Gale diagrams**: let the vectors `g i` and `-g i` be a Gale diagram of
the points `x`, and let `h` be any Gale diagram of the points `y`. Then `x` and `y` are
combinatorially equivalent if and only if the first half of `h` has the same oriented matroid as `g`
and the vectors of the second half are negative multiples of those of the first half. -/
theorem labelledEquivalent_iff_of_isGaleDiagram_elim_neg
    (hx : IsGaleDiagram x (Sum.elim g (-g))) {h : ι ⊕ ι → W'} (hy : IsGaleDiagram y h) :
    LabelledEquivalent x y ↔ ofVectors ℝ (h ∘ inl) = ofVectors ℝ g ∧
      ∀ i, ∃ c : ℝ, 0 < c ∧ h (inr i) = -(c • h (inl i)) := by
  constructor
  · intro hxy
    have h1 : pointMatroid x = (ofVectors ℝ g).dual.lawrence id := by
      rw [hx.pointMatroid_eq, ofVectors_elim_neg, lawrence, dual_dual]
    have h2 := (isRigid_of_pointMatroid_eq_lawrence h1).pointMatroid_eq hxy
    have h3 : ofVectors ℝ h = (ofVectors ℝ g).addOpposites id := by
      rw [hy.ofVectors_eq, h2, ← hx.ofVectors_eq, ofVectors_elim_neg]
    refine ⟨?_, fun i => exists_eq_neg_smul_of_sign fun φ => ?_⟩
    · rw [← restrict_ofVectors, h3, restrict_inl_addOpposites]
    · have h4 : (fun a => SignType.sign (φ (h a))) ∈ (ofVectors ℝ h).covectors :=
        ⟨φ, fun _ => rfl⟩
      rw [h3] at h4
      obtain ⟨X, -, hX⟩ := h4
      exact (congrFun hX (inr i)).symm.trans (congrArg Neg.neg (congrFun hX (inl i)))
  · rintro ⟨h1, h2⟩
    refine hx.labelledEquivalent hy ?_
    choose c hc h2 using h2
    have h3 : h = fun a => Sum.elim (fun _ => (1 : ℝ)) c a •
        (Sum.elim (h ∘ inl) (-(h ∘ inl)) : ι ⊕ ι → W') a := by
      funext a
      rcases a with i | i
      · exact (one_smul ℝ _).symm
      · exact (h2 i).trans (smul_neg _ _).symm
    rw [h3, ofVectors_smul, ofVectors_elim_neg, ofVectors_elim_neg, h1]
    rintro (i | i)
    exacts [one_pos, hc i]

omit [FiniteDimensional ℝ E'] in
/-- A Gale diagram whose second half consists of negative multiples of the first half can be
replaced by one with opposite vectors. -/
theorem IsGaleDiagram.elim_neg {h : ι ⊕ ι → W'} (hy : IsGaleDiagram y h)
    (hc : ∀ i, ∃ c : ℝ, 0 < c ∧ h (inr i) = -(c • h (inl i))) :
    IsGaleDiagram y (Sum.elim (h ∘ inl) (-(h ∘ inl))) := by
  choose c hc h2 using hc
  have h3 : (fun a => Sum.elim (fun _ => (1 : ℝ)) c a •
      (Sum.elim (h ∘ inl) (-(h ∘ inl)) : ι ⊕ ι → W') a) = h := by
    funext a
    rcases a with i | i
    · exact one_smul ℝ _
    · exact (smul_neg _ _).trans (h2 i).symm
  rw [← isGaleDiagram_smul_iff (a := Sum.elim (fun _ => (1 : ℝ)) c), h3]
  · exact hy
  · rintro (i | i)
    exacts [one_pos, hc i]

/-! ### Continuous families of realizations -/

private theorem finrank_dependences_of_labelledEquivalent (hx : IsGaleDiagram x (Sum.elim g (-g)))
    (hg : Submodule.span ℝ (range g) = ⊤) (hxy : LabelledEquivalent x y) :
    finrank ℝ (dependences ℝ fun a => ((1 : ℝ), y a)) = finrank ℝ W := by
  have hy := isGaleDiagram_galeTransform y
  have h1 := (isRigid_of_pointMatroid_eq_lawrence (M := (ofVectors ℝ g).dual)
    (by rw [hx.pointMatroid_eq, ofVectors_elim_neg, lawrence, dual_dual])).pointMatroid_eq hxy
  have h2 : ofVectors ℝ (galeTransform y) = ofVectors ℝ (Sum.elim g (-g)) := by
    rw [hy.ofVectors_eq, h1, hx.ofVectors_eq]
  have h3 := congrArg OrientedMatroid.rank h2
  have h4 : Submodule.span ℝ (range (Sum.elim g (-g))) = ⊤ := (span_range_elim_neg g id).trans hg
  rwa [rank_ofVectors, rank_ofVectors, span_galeTransform, h4, finrank_top, finrank_top,
    Subspace.dual_finrank_eq] at h3

/-- **Continuous families of realizations.** Let the vectors `g i` and `-g i` be a Gale diagram of
the points `x`, where the `g i` span the space `W`, and let `g (p k)` be a basis of `W`. Let `y t`
be a family of labelled configurations that depends continuously on `t`, each combinatorially
equivalent to `x` and in a space of the dimension of `x`. Then there is a continuous family `g' t`
of realizations of the oriented matroid of `g` with the same basis vectors such that the vectors
`g' t i` and `-g' t i` are a Gale diagram of `y t`. -/
theorem exists_continuous_isGaleDiagram [Fintype κ] {T : Type*} [TopologicalSpace T]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    (hx : IsGaleDiagram x (Sum.elim g (-g))) (b : Basis κ ℝ W) {p : κ → ι}
    (hb : ∀ k, b k = g (p k)) (hd : finrank ℝ W + finrank ℝ E' + 1 = 2 * Fintype.card ι)
    {y : T → ι ⊕ ι → E'} (hy : ∀ a, Continuous fun t => y t a)
    (hxy : ∀ t, LabelledEquivalent x (y t)) :
    ∃ g' : T → ι → W, (∀ i, Continuous fun t => g' t i) ∧ (∀ t k, g' t (p k) = g (p k)) ∧
      ∀ t, ofVectors ℝ (g' t) = ofVectors ℝ g ∧ IsGaleDiagram (y t) (Sum.elim (g' t) (-g' t)) := by
  classical
  have hg : Submodule.span ℝ (range g) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨p k, (hb k).symm⟩
  have hp : Function.Injective p := fun k l h => b.injective (by rw [hb, hb, h])
  -- the system of linear equations
  let A : T → (ι ⊕ ι → ℝ) →ₗ[ℝ] (κ → ℝ) × (ℝ × E') := fun t =>
    (LinearMap.funLeft ℝ ℝ (inl ∘ p)).prod
      (Fintype.linearCombination ℝ fun a => ((1 : ℝ), y t a))
  have hA2 : ∀ t c, (A t c).2 = 0 ↔ c ∈ dependences ℝ fun a => ((1 : ℝ), y t a) :=
    fun _ _ => Iff.rfl
  have hfin : finrank ℝ (ι ⊕ ι → ℝ) = finrank ℝ ((κ → ℝ) × (ℝ × E')) := by
    rw [finrank_fintype_fun_eq_card, finrank_prod, finrank_prod, finrank_fintype_fun_eq_card,
      finrank_self, Fintype.card_sum, ← finrank_eq_card_basis b]
    omega
  have hinj : ∀ t, Function.Injective (A t) := by
    intro t
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h1 : c ∈ dependences ℝ fun a => ((1 : ℝ), y t a) := (hA2 t c).1 (by rw [hc]; rfl)
    have h2 : ∀ k, c (inl (p k)) = 0 := fun k => congrFun (congrArg Prod.fst hc) k
    -- the coordinate functionals of the basis elements span the dual space
    have h3 := ((labelledEquivalent_iff_of_isGaleDiagram_elim_neg hx
      (isGaleDiagram_galeTransform (y t))).1 (hxy t)).1
    have h4 : LinearIndependent ℝ fun k => galeTransform (y t) (inl (p k)) := by
      refine (linearIndepOn_range_iff hp (galeTransform (y t) ∘ inl)).1 ?_
      rw [← indep_toMatroid_ofVectors, h3, indep_toMatroid_ofVectors, linearIndepOn_range_iff hp]
      exact (funext hb : ⇑b = g ∘ p) ▸ b.linearIndependent
    have h5 : Submodule.span ℝ (range fun k => galeTransform (y t) (inl (p k))) = ⊤ :=
      h4.span_eq_top_of_card_eq_finrank' (by
        rw [Subspace.dual_finrank_eq, finrank_dependences_of_labelledEquivalent hx hg (hxy t),
          finrank_eq_card_basis b])
    have h6 : (⊤ : Submodule ℝ (Dual ℝ (dependences ℝ fun a => ((1 : ℝ), y t a)))) ≤
        LinearMap.ker (Dual.eval ℝ _ ⟨c, h1⟩) := by
      rw [← h5, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact h2 k
    exact congrArg Subtype.val ((forall_dual_apply_eq_zero_iff ℝ
      (⟨c, h1⟩ : dependences ℝ fun a => ((1 : ℝ), y t a))).1 fun φ => h6 Submodule.mem_top)
  -- the matrices of the systems
  let L : ((κ → ℝ) × (ℝ × E')) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) := LinearEquiv.ofFinrankEq _ _ hfin.symm
  let M : T → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fun t => LinearMap.toMatrix' (L.toLinearMap ∘ₗ A t)
  have hM : ∀ t c, M t *ᵥ c = L (A t c) := fun t c => LinearMap.toMatrix'_mulVec _ _
  have hdet : ∀ t, IsUnit (M t).det := by
    intro t
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro c c' h
    exact hinj t (L.injective (by rw [← hM, ← hM]; exact h))
  have hMc : Continuous M := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have h1 : ∀ t, M t i j = L (A t (Pi.single j 1)) i := fun t => LinearMap.toMatrix'_apply _ _ _
    simp only [h1]
    refine (continuous_apply i).comp ((LinearMap.continuous_of_finiteDimensional
      L.toLinearMap).comp (continuous_const.prodMk ?_))
    have h2 : ∀ t, Fintype.linearCombination ℝ (fun a => ((1 : ℝ), y t a)) (Pi.single j 1) =
        ((1 : ℝ), y t j) := fun t => by
      rw [Fintype.linearCombination_apply_single, one_smul]
    simp only [h2]
    exact continuous_const.prodMk (hy j)
  -- the solutions
  let c : T → κ → ι ⊕ ι → ℝ := fun t k => (M t)⁻¹ *ᵥ L (Pi.single k 1, 0)
  have hcc : ∀ k a, Continuous fun t => c t k a := by
    intro k a
    have h1 : Continuous fun t => (M t)⁻¹ := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (hMc.matrix_det.inv₀ fun t => (hdet t).ne_zero).smul hMc.matrix_adjugate
    exact (continuous_apply a).comp (h1.matrix_mulVec continuous_const)
  have hA : ∀ t k, A t (c t k) = (Pi.single k 1, 0) := by
    intro t k
    apply L.injective
    rw [← hM, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet t), Matrix.one_mulVec]
  have hsum : ∀ t (w : κ → ℝ), A t (∑ k, w k • c t k) = (w, 0) := by
    intro t w
    rw [map_sum]
    simp only [map_smul, hA]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      funext l
      simp [Pi.single_apply]
    · rw [Prod.snd_sum]
      simp
  let H : T → ι ⊕ ι → W := fun t a => ∑ k, c t k a • b k
  have hH : ∀ t, values ℝ (H t) = dependences ℝ fun a => ((1 : ℝ), y t a) := by
    intro t
    have h1 : ∀ (ψ : W →ₗ[ℝ] ℝ) a, ψ (H t a) = (∑ k, ψ (b k) • c t k) a := by
      intro ψ a
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    ext d
    rw [mem_values, ← hA2]
    constructor
    · rintro ⟨ψ, hψ⟩
      have h2 : d = ∑ k, ψ (b k) • c t k := funext fun a => (hψ a).symm.trans (h1 ψ a)
      rw [h2, hsum t fun k => ψ (b k)]
    · intro hd'
      refine ⟨b.constr ℝ fun k => d (inl (p k)), fun a => ?_⟩
      rw [h1]
      refine congrFun (hinj t ?_) a
      simp only [Basis.constr_basis]
      rw [hsum t fun k => d (inl (p k))]
      exact Prod.ext rfl hd'.symm
  have hGale : ∀ t, IsGaleDiagram (y t) (H t) := fun t => isGaleDiagram_of_values_eq (hH t)
  have hiff := fun t => (labelledEquivalent_iff_of_isGaleDiagram_elim_neg hx (hGale t)).1 (hxy t)
  refine ⟨fun t => H t ∘ inl, fun i => ?_, fun t k => ?_, fun t =>
    ⟨(hiff t).1, (hGale t).elim_neg (hiff t).2⟩⟩
  · exact continuous_finsetSum _ fun k _ => (hcc k (inl i)).smul continuous_const
  · have h1 : ∀ l, c t l (inl (p k)) = if l = k then 1 else 0 := by
      intro l
      have := congrFun (congrArg Prod.fst (hA t l)) k
      exact this.trans ((Pi.single_apply _ _ _).trans (if_congr eq_comm rfl rfl))
    change ∑ l, c t l (inl (p k)) • b l = _
    simp only [h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hb]

/-- **The realizations of a Lawrence polytope**: let the vectors `g i` and `-g i` be a Gale diagram
of the points `x`, where the `g i` span the space `W`. The configurations `y` that are
combinatorially equivalent to `x` are those with a Gale diagram `g' i`, `-g' i` such that `g'` is a
realization of the oriented matroid of `g` in `W`. -/
theorem labelledEquivalent_iff_exists_isGaleDiagram (hx : IsGaleDiagram x (Sum.elim g (-g)))
    (hg : Submodule.span ℝ (range g) = ⊤) :
    LabelledEquivalent x y ↔
      ∃ g' : ι → W, ofVectors ℝ g' = ofVectors ℝ g ∧ IsGaleDiagram y (Sum.elim g' (-g')) := by
  constructor
  · intro hxy
    have hy := isGaleDiagram_galeTransform y
    have : FiniteDimensional ℝ W := ⟨hg ▸ Submodule.fg_span (finite_range g)⟩
    obtain ⟨h1, h2⟩ := (labelledEquivalent_iff_of_isGaleDiagram_elim_neg hx hy).1 hxy
    let L : Dual ℝ (dependences ℝ fun a => ((1 : ℝ), y a)) ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _
      (by rw [Subspace.dual_finrank_eq, finrank_dependences_of_labelledEquivalent hx hg hxy])
    refine ⟨L ∘ galeTransform y ∘ inl, ?_, ?_⟩
    · rw [← h1]
      exact ofVectors_congr (values_comp _ (L := L.toLinearMap) L.injective)
    · have h3 := (isGaleDiagram_comp_iff (L := L.toLinearMap) L.injective).2 (hy.elim_neg h2)
      convert h3 using 1
      funext a
      rcases a with i | i
      · rfl
      · exact (map_neg L _).symm
  · rintro ⟨g', h1, h2⟩
    exact (labelledEquivalent_iff_of_isGaleDiagram_elim_neg hx h2).2
      ⟨h1, fun i => ⟨1, one_pos, by simp⟩⟩

/-! ### Changes of signs -/

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- A permutation of the labels. -/
theorem IsGaleDiagram.comp_equiv {A : Type*} [Fintype κ] [AddCommGroup A] [Module ℝ A] {z : ι → A}
    (h : IsGaleDiagram z g) (π : κ ≃ ι) : IsGaleDiagram (z ∘ π) (g ∘ π) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c ∘ π, fun k => hc _, ?_⟩
  ext d
  have h1 : d ∈ dependences ℝ (fun k => ((1 : ℝ), (z ∘ π) k)) ↔
      d ∘ π.symm ∈ dependences ℝ fun i => ((1 : ℝ), z i) := by
    rw [mem_dependences, mem_dependences, ← π.sum_comp]
    simp
  rw [h1, ← h, mem_values, mem_values]
  refine exists_congr fun φ => ⟨fun h2 i => ?_, fun h2 k => ?_⟩
  · simpa using h2 (π.symm i)
  · simpa using h2 (π k)

/-- **Changes of signs**: if the vectors `v i` are multiplied by factors `c i ≠ 0`, then the
oriented matroid of the Lawrence polytope stays the same up to an exchange of the two points of the
elements with negative factor. -/
theorem exists_equiv_pointMatroid_lawrencePoints_smul (v : ι → W) {c : ι → ℝ}
    (hc : ∀ i, c i ≠ 0) :
    ∃ π : ι ⊕ ι ≃ ι ⊕ ι, (∀ i, (0 < c i → π (inl i) = inl i ∧ π (inr i) = inr i) ∧
      (c i < 0 → π (inl i) = inr i ∧ π (inr i) = inl i)) ∧
        pointMatroid (lawrencePoints fun i => c i • v i) = pointMatroid (lawrencePoints v ∘ π) := by
  classical
  let f : ι ⊕ ι → ι ⊕ ι := fun a => if 0 < c (Sum.elim id id a) then a else a.swap
  have hf : ∀ a, Sum.elim id id (f a) = Sum.elim id id a := by
    intro a
    by_cases h : 0 < c (Sum.elim id id a)
    · simp only [f, h, ite_true]
    · simp only [f, h, ite_false]
      rcases a with i | i <;> rfl
  have hff : Function.Involutive f := by
    intro a
    by_cases h : 0 < c (Sum.elim id id a)
    · simp only [f, h, ite_true]
    · have h1 : f a = a.swap := by simp only [f, h, ite_false]
      have h2 : ¬0 < c (Sum.elim id id (f a)) := by rwa [hf]
      rw [h1] at h2 ⊢
      simp only [f, h2, ite_false, Sum.swap_swap]
  refine ⟨hff.toPerm, fun i => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · simp [f, h]
  · simp [f, h.not_gt]
  · -- the values of the dual configurations
    let w := dualConfiguration ℝ v
    have hw : values ℝ w = dependences ℝ v := values_dualConfiguration v
    have h1 : values ℝ (fun i => (1 : ℝ) • (c i)⁻¹ • w i) = dependences ℝ fun i => c i • v i := by
      ext d
      have h3 : d ∈ dependences ℝ (fun i => c i • v i) ↔ (fun i => c i * d i) ∈ values ℝ w := by
        rw [hw, mem_dependences, mem_dependences]
        refine iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun i _ => ?_))
        rw [smul_smul, mul_comm]
      rw [h3, mem_values, mem_values]
      refine exists_congr fun φ => forall_congr' fun i => ?_
      rw [one_smul, map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (hc i)]
    have h2 := isGaleDiagram_lawrencePoints (fun _ => one_pos) h1
    have h3 := isGaleDiagram_lawrencePoints (v := v) (g := w) (fun _ => one_pos)
      (by simpa only [one_smul] using hw)
    refine (h2.pointMatroid_eq_iff (h3.comp_equiv hff.toPerm)).2 ?_
    have h4 : ofVectors ℝ (Sum.elim (fun i => (c i)⁻¹ • w i) (-fun i => (c i)⁻¹ • w i)) =
        ofVectors ℝ (Sum.elim w (-w) ∘ f) := by
      rw [← ofVectors_smul (Sum.elim w (-w) ∘ f)
        (c := fun a => |c (Sum.elim id id a)|⁻¹) fun a => inv_pos.2 (abs_pos.2 (hc _))]
      congr 1
      funext a
      by_cases h : 0 < c (Sum.elim id id a)
      · have h5 : f a = a := by simp only [f, h, ite_true]
        rw [Function.comp_apply, h5, abs_of_pos h]
        rcases a with i | i
        · rfl
        · exact (smul_neg _ _).symm
      · have h5 : f a = a.swap := by simp only [f, h, ite_false]
        rw [Function.comp_apply, h5, abs_of_neg (lt_of_le_of_ne (not_lt.1 h) (hc _))]
        rcases a with i | i
        · simp [inv_neg]
        · simp [inv_neg]
    exact h4

end TopComb.Polytopes
