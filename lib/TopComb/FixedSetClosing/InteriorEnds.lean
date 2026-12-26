module

public import TopComb.FixedSetClosing.CylinderEnds
public import TopComb.BrieskornFibres.RelativeClasses
public import TopComb.FiniteOrder.InteriorFilling
public import TopComb.FiniteOrder.PairAdditivity
public import TopComb.InvolutionSignature.PieceForm

@[expose] public section

/-!
# The interior of a compact manifold with boundary as a manifold with a cylindrical end

* `TopComb.FixedSetClosing.exists_isCylinderEnd_of_openCollar`: a smooth open collar is a
  cylindrical end, after a change of the first coordinate;
* `TopComb.FixedSetClosing.IsCylinderEnd.comp_diffeomorph`: transport of an end along a
  diffeomorphism of the cross sections;
* `TopComb.FixedSetClosing.exists_interiorEnd`: the interior of a compact connected parallelizable
  manifold `W` with a fundamental class `w` is a framed manifold with a cylindrical end, and its
  functional on the cohomology with support in the complement of a collar is the evaluation on `w`.
-/

noncomputable section

open Set Function Topology Manifold TauCeti Module

open TopComb.FramedManifolds TopComb.InvolutionSignature TopComb.NormalFieldCuts
  TopComb.BrieskornFibres

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

section Collars

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X S S' : Type}
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace (Euc d) S]
  [TopologicalSpace S'] [ChartedSpace (Euc d) S']

/-- **Smooth open collars are cylindrical ends**, where the distance `ε / (1 + eᵗ)` from the end
corresponds to `t ∈ ℝ`. -/
theorem exists_isCylinderEnd_of_openCollar {c : OpenCollar X S}
    (hc : c.IsSmooth (E := E) (𝓡 d)) :
    ∃ (c' : ℝ × S → X) (H : X → ℝ), IsCylinderEnd d E c' H := by
  have hε := c.size_pos
  let γ : ℝ → ℝ := fun t ↦ c.size / (1 + Real.exp t)
  have h0 : ∀ t, 0 < 1 + Real.exp t := fun t ↦ by positivity
  have hγ0 : ∀ t, 0 < γ t := fun t ↦ div_pos hε (h0 t)
  have hγ1 : ∀ t, γ t < c.size := fun t ↦
    div_lt_self hε (lt_add_of_pos_right _ (Real.exp_pos t))
  have hγ : ContDiff ℝ ∞ γ :=
    contDiff_const.div (contDiff_const.add Real.contDiff_exp) fun t ↦ (h0 t).ne'
  have hlog : ∀ t, c.size / γ t - 1 = Real.exp t := fun t ↦ by
    simp only [γ]
    rw [div_div_cancel₀ hε.ne', add_sub_cancel_left]
  have hpos : ∀ x, c.dist x < c.size → 0 < c.size / c.dist x - 1 := fun x hx ↦
    sub_pos.2 ((one_lt_div (c.dist_pos x)).2 hx)
  have hinv : ∀ x, c.dist x < c.size → γ (Real.log (c.size / c.dist x - 1)) = c.dist x :=
    fun x hx ↦ by
      simp only [γ]
      rw [Real.exp_log (hpos x hx), add_sub_cancel, div_div_cancel₀ hε.ne']
  let c' : ℝ × S → X := fun q ↦ c.param (γ q.1, q.2)
  have hd : ∀ q, c.dist (c' q) = γ q.1 := fun q ↦ c.dist_param _ _ (hγ0 _) (hγ1 _)
  have hp : ∀ q, c.proj (c' q) = q.2 := fun q ↦ c.proj_param _ _ (hγ0 _) (hγ1 _)
  let Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, E) (ℝ × S) X ∞ :=
    { toFun := c'
      invFun := fun x ↦ (Real.log (c.size / c.dist x - 1), c.proj x)
      source := univ
      target := c.collarSet
      map_source' := fun q _ ↦ (hd q).trans_lt (hγ1 _)
      map_target' := fun _ _ ↦ mem_univ _
      left_inv' := fun q _ ↦ by rw [hd, hp, hlog, Real.log_exp]
      right_inv' := fun x hx ↦ by
        change c.param (γ _, _) = x
        rw [hinv x hx]
        exact c.param_dist x hx
      open_source := isOpen_univ
      open_target := c.isOpen_collarSet
      contMDiffOn_toFun := hc.param.comp
        ((hγ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
          fun q _ ↦ ⟨hγ0 _, hγ1 _⟩
      contMDiffOn_invFun := by
        refine ContMDiffOn.prodMk ?_ hc.proj
        have h1 : ContDiffOn ℝ ∞ (fun t : ℝ ↦ Real.log (c.size / t - 1)) (Ioo 0 c.size) := by
          refine ContDiffOn.log ((contDiffOn_const.div contDiffOn_id
            fun t (ht : t ∈ Ioo 0 c.size) ↦ ht.1.ne').sub
            contDiffOn_const) fun t ht ↦ ?_
          exact (sub_pos.2 ((one_lt_div ht.1).2 ht.2)).ne'
        exact h1.contMDiffOn.comp hc.dist fun x hx ↦ ⟨c.dist_pos x, hx⟩ }
  refine ⟨c', fun x ↦ Real.log (max (c.size / c.dist x - 1) (Real.exp (-3))), fun q ↦
    Φ.isLocalDiffeomorphAt _ _ ∞ (mem_univ q), fun p q h ↦ ?_, ?_, fun q ↦ ?_, fun x hx ↦ ?_,
    fun r ↦ ?_⟩
  · exact Φ.injOn (mem_univ p) (mem_univ q) h
  · refine Continuous.log ?_ fun x ↦ (lt_max_of_lt_right (Real.exp_pos _)).ne'
    exact ((continuous_const.div c.continuous_dist fun x ↦ (c.dist_pos x).ne').sub
      continuous_const).max continuous_const
  · rw [hd, hlog, ← Real.exp_monotone.map_max, Real.log_exp]
  · have h1 : Real.exp (-3) < c.size / c.dist x - 1 := by
      by_contra h2
      rw [max_eq_right (not_lt.1 h2), Real.log_exp] at hx
      exact lt_irrefl _ hx
    have h2 : c.dist x < c.size :=
      (one_lt_div (c.dist_pos x)).1 (by linarith [Real.exp_pos (-3)])
    exact ⟨_, Φ.right_inv' h2⟩
  · have h1 : 0 < c.size / (1 + Real.exp r) := hγ0 r
    refine (c.isCompact _ h1).of_isClosed_subset (isClosed_le ?_ continuous_const) fun x hx ↦ ?_
    · refine Continuous.log ?_ fun x ↦ (lt_max_of_lt_right (Real.exp_pos _)).ne'
      exact ((continuous_const.div c.continuous_dist fun x ↦ (c.dist_pos x).ne').sub
        continuous_const).max continuous_const
    · have h2 := (Real.log_le_iff_le_exp (lt_max_of_lt_right (Real.exp_pos (-3)))).1 hx
      have h3 := (le_max_left _ _).trans h2
      rw [mem_ofPred_eq, div_le_iff₀ (h0 r), ← div_le_iff₀' (c.dist_pos x)]
      linarith

/-- **Transport of an end** along a diffeomorphism of the cross sections. -/
theorem IsCylinderEnd.comp_diffeomorph {c : ℝ × S → X} {H : X → ℝ} (hc : IsCylinderEnd d E c H)
    (D : S' ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S) : IsCylinderEnd d E (fun q : ℝ × S' ↦ c (q.1, D q.2)) H where
  isLocalDiffeomorph q :=
    (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap D.isLocalDiffeomorph) q).comp
      (hg := hc.isLocalDiffeomorph _)
  injective p q h := by
    have h1 := Prod.ext_iff.1 (hc.injective h)
    exact Prod.ext h1.1 (D.injective h1.2)
  continuous := hc.continuous
  height_apply q := hc.height_apply _
  exists_of_lt x hx := by
    obtain ⟨q, hq⟩ := hc.exists_of_lt x hx
    exact ⟨(q.1, D.symm q.2), by rw [D.apply_symm_apply]; exact hq⟩
  isCompact := hc.isCompact

end Collars

variable {m : ℕ} {S W : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
  [ChartedSpace (Euc m) S] [IsManifold (𝓡 m) ∞ S] [TopologicalSpace W] [T2Space W]
  [CompactSpace W] [ConnectedSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W]

/-- **The interior of a compact manifold with boundary.** Let `W` be a compact connected
parallelizable manifold with boundary `i(S)` and `w` a fundamental class of `(W, ∂W)`. There are a
connected framed oriented manifold `X` with a cylindrical end over `S`, an open set `A ⊆ X` with
compact complement whose cohomology vanishes in the degrees in which that of `S` vanishes, and a map
`g : (W, ∂W) → (X, A)` that induces isomorphisms `H^q(X) ≅ H^q(W)`, such that the evaluation on `w`
corresponds to the functional of `(X, A)`. -/
theorem exists_interiorEnd {i : S → W} (hi : IsSmoothEmbedding (𝓡 m) (𝓡∂ (m + 1)) ∞ i)
    (hr : range i = (𝓡∂ (m + 1)).boundary W)
    {w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)} (hw : IsRelFundamentalClass w)
    (hP : haveI : IsManifold (𝓡∂ (m + 1)) 1 W := .of_le (n := ∞) (by simp)
      IsParallelizable (𝓡∂ (m + 1)) W) (K : Type) [NormedAddCommGroup K] [NormedSpace ℝ K] :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (Euc (m + 1)) X) (_ : T2Space X)
      (_ : IsManifold (𝓡 (m + 1)) ∞ X) (_ : ConnectedSpace X) (c : ℝ × S → X) (H : X → ℝ)
      (o : HomologicalOrientation X (Euc (m + 1)) (m + 1)) (A : Set X) (hA : IsCompact Aᶜ)
      (g : C(W, X)) (hg : MapsTo g ((𝓡∂ (m + 1)).boundary W) A),
      IsCylinderEnd m (Euc (m + 1)) c H ∧
      (haveI : IsManifold (𝓡 (m + 1)) 1 X := .of_le (n := ∞) (by simp)
       HasFraming (𝓡 (m + 1)) X K (Euc (m + 1) × K)) ∧ IsOpen A ∧
      (∀ (k : Type) [Field k] (q : ℕ), Subsingleton (AbsH k S q) → Subsingleton (AbsH k A q)) ∧
      (∀ (k : Type) [Field k] (q : ℕ), Bijective (absPull (k := k) g q)) ∧
      ∀ a : PairH ℝ X A (m + 1),
        endFunctional o (by simp) hA a = pairEval w (pairPull g hg (m + 1) a) := by
  have : IsManifold (𝓡∂ (m + 1)) 1 W := .of_le (n := ∞) (by simp)
  let a₁ : MulAction Circle S :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let a₂ : MulAction Circle W :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have : ContMDiffSMul (𝓡 1) (𝓡 m) ∞ Circle S := ⟨contMDiff_snd⟩
  have : ContMDiffSMul (𝓡 1) (𝓡∂ (m + 1)) ∞ Circle W := ⟨contMDiff_snd⟩
  obtain ⟨X, _, _, _, _, e, c, he, hr', hM, -, hd, -, -, hb, hs⟩ :=
    exists_interiorManifold (G := Circle) (𝓡 1) (.of_isSmoothEmbedding hi) hr fun _ _ ↦ rfl
  have : T2Space X := he.isEmbedding.t2Space
  have hX : ConnectedSpace X := FiniteOrder.connectedSpace_interior c he hr'
  obtain ⟨o, ho⟩ := exists_isRestrictedOrientation (E := Euc (m + 1)) he c hr' hb (w := w)
    fun x hx ↦ hw x (by
      rw [← ModelWithCorners.compl_boundary]
      exact hx)
  obtain ⟨c', H, hc'⟩ := exists_isCylinderEnd_of_openCollar (hs c.size c.size_pos le_rfl).1
  let g := c.squeeze he hr'
  have hg : MapsTo g ((𝓡∂ (m + 1)).boundary W) (c.interior he hr').collarSet :=
    hb ▸ c.mapsTo_squeeze he hr'
  have hA : IsCompact (c.interior he hr').collarSetᶜ := by
    have h1 : (c.interior he hr').collarSetᶜ = {x | c.size ≤ (c.interior he hr').dist x} := by
      ext x
      exact not_lt (a := (c.interior he hr').dist x) (b := c.size)
    rw [h1]
    exact (c.interior he hr').isCompact _ c.size_pos
  refine ⟨X, inferInstance, inferInstance, inferInstance, hM, hX, c', H, o,
    (c.interior he hr').collarSet, hA, g, hg, hc', (hP.hasFraming K).of_isLocalDiffeomorph hd,
    (c.interior he hr').isOpen_collarSet, fun k _ q hq ↦
      (c.interior he hr').subsingleton_collarSet hq, fun k _ q ↦ ?_, fun a ↦ ?_⟩
  · let ε : ContinuousMap.HomotopyEquiv X W :=
      (he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr')).toHomotopyEquiv.trans
        (interiorEquiv c).symm
    have h1 : g = ε.symm.toFun := ContinuousMap.ext fun x ↦ he.injective <| by
      refine (c.apply_squeeze he hr' x).trans ?_
      exact (congrArg Subtype.val ((he.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr hr')).apply_symm_apply ((interiorEquiv c).toFun x))).symm
    rw [h1]
    exact bijective_absPull_of_homotopyEquiv (k := k) ε.symm q
  · exact ho.endFunctional_eq he c hr' (by simp) hb hA (fun x hx ↦ not_lt.1 hx) hg a

end TopComb.FixedSetClosing
