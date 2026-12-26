module

public import TopComb.InvolutionInvariant.AbsoluteEvaluation
public import TopComb.InvolutionSignature.EndForm
public import TopComb.NormalFieldCuts.InteriorOrientation

@[expose] public section

/-!
# The functional of the end is the evaluation on the boundary

Let `W` be a compact manifold with boundary `M`, with a class `w ∈ H_{l+2}(W, M; ℤ)`, and let `u` be
the class of `M` with `∂w = u`. The interior of `W` has the end `M × (R₀, ∞)`, with the coordinate
`1 / dist`. The functional `TopComb.InvolutionSignature.endEval` of this end on `Hˡ⁺¹(M)` is the
evaluation `z ↦ ⟨z, u⟩`. So it depends only on `u`.

* `TopComb.InvolutionInvariant.endEval_eq_of_hasBoundaryValue`: the statement for a functional with
  a boundary value;
* `TopComb.InvolutionInvariant.endEval_eq_absEval`: the statement for `(W, M)`.
-/

noncomputable section

open CategoryTheory Limits TauCeti Set Topology Module
open TopComb.SimplexCochains TopComb.FramedManifolds TopComb.InvolutionSignature
open TopComb.NormalFieldCuts

namespace TopComb.InvolutionInvariant

/-- A simplex in the union of two disjoint open sets lies in one of them. -/
theorem inside_or_inside {Z : Type} [TopologicalSpace Z] {n : ℕ} {U V : Set Z} (hU : IsOpen U)
    (hV : IsOpen V) (hd : Disjoint U V) {σ : Sing (TopCat.of Z) n} (h : Inside (U ∪ V) σ) :
    Inside U σ ∨ Inside V σ :=
  (isPreconnected_univ.subset_or_subset (hU.preimage (simplexMap σ).continuous)
    (hV.preimage (simplexMap σ).continuous) (hd.preimage _) fun t _ ↦ h t).imp
      (fun h' t ↦ h' (mem_univ t)) fun h' t ↦ h' (mem_univ t)

/-- A simplex does not lie in two disjoint sets. -/
theorem not_inside_of_disjoint {Z : Type} [TopologicalSpace Z] {n : ℕ} {U V : Set Z}
    (hd : Disjoint U V) {σ : Sing (TopCat.of Z) n} (h : Inside U σ) : ¬ Inside V σ := fun h' ↦
  have t : Convexity.StdSimplex ℝ (Fin (n + 1)) := Classical.arbitrary _
  disjoint_left.1 hd (h t) (h' t)

variable {M X E : Type} [TopologicalSpace M] [TopologicalSpace X] {l : ℕ} {R₀ R₁ R : ℝ}
  {k : Type} [CommRing k]

/-- The projection of an open collar as a map of the open set `{dist < size}`. -/
def collarProj (d : OpenCollar X M) : C(d.collarSet, M) :=
  ⟨fun x ↦ d.proj x, d.continuousOn_proj.domRestrict⟩

/-- The pull-back of a cochain `ξ` of `M` on a collar, extended by zero. -/
def collarCochain (d : OpenCollar X M) (ξ : Sing (TopCat.of M) l → k) :
    Sing (TopCat.of X) l → k :=
  extendZero (inclusionOf (X := TopCat.of X) d.collarSet)
    fun τ ↦ ξ (push (TopCat.ofHom (collarProj d)) τ)

variable {d : OpenCollar X M} {V : Set X} {ξ : Sing (TopCat.of M) l → k}

theorem collarCochain_push (d : OpenCollar X M) (ξ : Sing (TopCat.of M) l → k)
    (τ : Sing (TopCat.of d.collarSet) l) :
    collarCochain d ξ (push (inclusionOf (X := TopCat.of X) d.collarSet) τ) =
      ξ (push (TopCat.ofHom (collarProj d)) τ) :=
  extendZero_inclusionOf (fun τ ↦ ξ (push (TopCat.ofHom (collarProj d)) τ)) τ

theorem collarCochain_eq_zero {σ : Sing (TopCat.of X) l} (hσ : ¬ Inside d.collarSet σ) :
    collarCochain d ξ σ = 0 :=
  extendZero_of_ne _ _ _ fun τ hτ ↦ hσ (hτ ▸ inside_push τ)

theorem collarCochain_slice (d : OpenCollar X M) (ξ : Sing (TopCat.of M) l → k) :
    (fun σ ↦ collarCochain d ξ (push (TopCat.ofHom d.slice) σ)) = ξ := by
  funext σ
  let s : C(M, d.collarSet) := ⟨fun y ↦ ⟨d.slice y, d.param_mem y (half_pos d.size_pos)
    (half_lt_self d.size_pos)⟩, by fun_prop⟩
  refine (collarCochain_push d ξ (push (TopCat.ofHom s) σ)).trans (congrArg ξ ?_)
  have h₂ : (collarProj d).comp s = .id M := ContinuousMap.ext fun y ↦
    d.proj_param _ y (half_pos d.size_pos) (half_lt_self d.size_pos)
  change push (TopCat.ofHom ((collarProj d).comp s)) σ = σ
  rw [h₂]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (TopCat.toSSet.map_id _) _) σ

/-- The coboundary of the extension of a cocycle vanishes on the collar and away from it. -/
theorem vanishesOn_collarCochain (hξ : IsCocycle ξ) (hV : IsOpen V)
    (hNV : Disjoint d.collarSet V) : VanishesOn (X := TopCat.of X) (d.collarSet ∪ V)
      (coboundary (collarCochain d ξ)) := by
  refine (vanishesOn_iff (A := d.collarSet ∪ V) _).2 fun σ hσ ↦ ?_
  obtain h | h := inside_or_inside d.isOpen_collarSet hV hNV hσ
  · obtain ⟨τ, rfl⟩ := h.exists_push
    refine (coboundary_push _ (collarCochain d ξ) τ).symm.trans ?_
    rw [funext (collarCochain_push d ξ)]
    exact (coboundary_push (TopCat.ofHom (collarProj d)) ξ τ).trans (hξ _)
  · exact coboundary_eq_zero (fun τ hτ ↦ collarCochain_eq_zero
      (not_inside_of_disjoint hNV.symm hτ)) h

/-- **The lift of a class of `M`** to the end is minus the restriction of the class of the
coboundary of its extension by zero. -/
theorem eq_neg_pairPull (h₁ : R₁ < R) {κ : C(M × Ioi R₀, X)} (hNV : Disjoint d.collarSet V)
    (hab : ∀ z, κ z ∈ d.collarSet ↔ R < z.2) (hbe : ∀ z, κ z ∈ V ↔ (z.2 : ℝ) < R₁)
    (hκp : ∀ z, R < z.2 → d.proj (κ z) = z.1) (hξ : IsCocycle ξ)
    (hm : MapsTo κ (endLow R₀ univ R₁ R) (d.collarSet ∪ V))
    {a : PairH k X (d.collarSet ∪ V) (l + 1)}
    {v : PairH k (M × Ioi R₀) (endLow R₀ univ R₁ R) (l + 1)}
    (ha : RelRepresents (k := k) (M := ModuleCat.of k k) (coboundary (collarCochain d ξ)) a)
    (hv : RelRepresents (k := k) (M := ModuleCat.of k k) (coboundary (cutOff R₀ R₁ ξ)) v) :
    v = -pairPull κ hm (l + 1) a := by
  refine eq_neg_of_add_eq_zero_left ?_
  refine (hv.add (ha.push (X := TopCat.of (M × Ioi R₀)) (TopCat.ofHom κ) hm)).eq_zero_iff.2
    ⟨cutOff R₀ R₁ ξ + (fun σ ↦ collarCochain d ξ (push (TopCat.ofHom κ) σ)) -
      fun σ ↦ ξ (push (TopCat.ofHom (endProj M R₀)) σ), ?_, ?_⟩
  · refine vanishesOn_endLow h₁ (fun σ hb _ ↦ ?_) fun σ hσ ↦ ?_
    · have h₂ : collarCochain d ξ (push (TopCat.ofHom κ) σ) = 0 :=
        collarCochain_eq_zero (not_inside_of_disjoint hNV.symm fun t ↦ (hbe _).2 (hb t))
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [cutOff_below ξ hb, h₂, add_zero, sub_self]
    · let s : C(above M R₀ R, d.collarSet) := ⟨fun y ↦ ⟨κ y, (hab y).2 y.2⟩, by fun_prop⟩
      obtain ⟨τ, rfl⟩ := hσ.exists_push
      have h₂ := collarCochain_push d ξ (push (TopCat.ofHom s) τ)
      have h₃ : (collarProj d).comp s = (endProj M R₀).comp ⟨Subtype.val, continuous_subtype_val⟩ :=
        ContinuousMap.ext fun y ↦ hκp y y.2
      have h₄ : push (TopCat.ofHom (collarProj d)) (push (TopCat.ofHom s) τ) =
          push (TopCat.ofHom (endProj M R₀)) (push (inclusionOf (X := TopCat.of _) _) τ) :=
        congrArg (fun f ↦ push (TopCat.ofHom f) τ) h₃
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [cutOff_above h₁ ξ hσ, zero_add, sub_eq_zero]
      exact h₂.trans (congrArg ξ h₄)
  · rw [coboundary_sub, coboundary_add,
      funext (coboundary_push (TopCat.ofHom κ) (collarCochain d ξ)),
      funext (coboundary_push (TopCat.ofHom (endProj M R₀)) ξ)]
    funext σ
    simp only [Pi.sub_apply]
    rw [hξ, sub_zero]

variable [CompactSpace M] [T2Space M] [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E X] [ChartedSpace E (M × Ioi R₀)]

omit [CompactSpace M] in
/-- **Locality** of the functional of an oriented manifold, for the restriction to a smaller set. -/
theorem endFunctional_pairPull_comap {n : ℕ} (hn : finrank ℝ E = n + 1)
    (o : HomologicalOrientation X E (n + 1)) {κ : C(M × Ioi R₀, X)} (hκ : IsOpenEmbedding κ)
    {F : Set X} {F₁ : Set (M × Ioi R₀)} (hF : IsCompact Fᶜ) (hF₁ : IsCompact F₁ᶜ) (hFo : IsOpen F)
    (hm : MapsTo κ F₁ F) (hr : Fᶜ ⊆ range κ) (a : PairH k X F (n + 1)) :
    endFunctional (o.comap hκ) hn hF₁ (pairPull κ hm (n + 1) a) = endFunctional o hn hF a := by
  have hK : IsCompact (κ ⁻¹' F)ᶜ := hF₁.of_isClosed_subset
    (hFo.preimage κ.continuous).isClosed_compl (compl_subset_compl.2 hm)
  have h : pairPull κ hm (n + 1) a =
      res hm (n + 1) (pairPull κ (mapsTo_preimage' κ F) (n + 1) a) :=
    (pairPull_pairPull (ContinuousMap.id _) (mapsTo_id_of_subset hm) κ (mapsTo_preimage' κ F)
      (n + 1) a).symm
  rw [h]
  exact (endFunctional_res_of_subset (o.comap hκ) hn hF₁ hK hm _).trans
    (endFunctional_comap o hn hκ hF hr hK a)

/-- **The functional of an end** `M × (R₀, ∞)` of an oriented manifold `X`: if the evaluation of the
classes with compact support on the fundamental class of `X` has the boundary value `u`, then the
functional of the end is the evaluation on `u`. -/
theorem endEval_eq_of_hasBoundaryValue (hn : finrank ℝ E = l + 1 + 1)
    (o : HomologicalOrientation X E (l + 1 + 1)) (d : OpenCollar X M) (hd : d.size = R⁻¹)
    (hF : IsCompact d.collarSetᶜ) {u : AbsHomology M (l + 1)}
    (hν : HasBoundaryValue (k := k) (endFunctional o hn hF) d.slice fun φ ↦ cycleValue φ u)
    (h₀₀ : 0 < R₀) (h₀ : R₀ < R₁) (h₁ : R₁ < R) {κ : C(M × Ioi R₀, X)} (hκ : IsOpenEmbedding κ)
    (hκd : ∀ z, d.dist (κ z) = (z.2 : ℝ)⁻¹) (hκp : ∀ z, R < z.2 → d.proj (κ z) = z.1)
    (hκr : ∀ x, d.dist x < R₀⁻¹ → x ∈ range κ) :
    endEval (o.comap hκ) hn h₀ h₁ = absEval (k := k) u := by
  have hR₁ : 0 < R₁ := h₀₀.trans h₀
  have hR : 0 < R := hR₁.trans h₁
  have hN : IsOpen d.collarSet := d.isOpen_collarSet
  obtain ⟨V, hVd⟩ : ∃ V : Set X, V = {x | R₁⁻¹ < d.dist x} := ⟨_, rfl⟩
  have hV : IsOpen V := hVd ▸ isOpen_lt continuous_const d.continuous_dist
  have hNV : Disjoint d.collarSet V := disjoint_left.2 fun x (hx : _ < _) hx' ↦
    lt_asymm (hx.trans_eq hd) ((inv_strictAnti₀ hR₁ h₁).trans (hVd.subset hx'))
  have hab (z : M × Ioi R₀) : κ z ∈ d.collarSet ↔ R < z.2 := by
    rw [OpenCollar.collarSet, mem_ofPred_eq, hκd, hd]
    exact inv_lt_inv₀ (h₀₀.trans z.2.2) hR
  have hbe (z : M × Ioi R₀) : κ z ∈ V ↔ (z.2 : ℝ) < R₁ := by
    rw [hVd, mem_ofPred_eq, hκd]
    exact inv_lt_inv₀ hR₁ (h₀₀.trans z.2.2)
  ext z
  obtain ⟨ξ, hξ⟩ := exists_represents (k := k) (M := ModuleCat.of k k) (X := TopCat.of M) z
  obtain ⟨a, ha⟩ := (show IsCocycle (coboundary (collarCochain d ξ)) from fun σ ↦
    congrFun (coboundary_coboundary _) σ).exists_relRepresents (k := k) (M := ModuleCat.of k k)
      (vanishesOn_collarCochain hξ.isCocycle hV hNV)
  -- its value on the fundamental class
  have hF' : IsCompact (d.collarSet ∪ V)ᶜ := hF.of_isClosed_subset (hN.union hV).isClosed_compl
    (compl_subset_compl.2 subset_union_left)
  have hv₁ : endFunctional o hn hF' a = absEval u z := by
    rw [← endFunctional_res_of_subset o hn hF hF' subset_union_left]
    refine (hν _ _ (ha.push (𝟙 (TopCat.of X)) (mapsTo_id_of_subset subset_union_left))).trans
      (Eq.trans ?_ (absEval_eq hξ u).symm)
    exact congrArg (fun φ ↦ cycleValue φ u) (collarCochain_slice d ξ)
  -- the lift of `z` on the end
  have hξ' : Represents (k := k) (M := ModuleCat.of k k) (X := TopCat.of (univ : Set M))
    (fun σ ↦ ξ (push (inclusionOf (X := TopCat.of M) univ) σ)) (toUniv k M (l + 1) z) := hξ.push _
  obtain ⟨v, hv⟩ := (show IsCocycle (coboundary (cutOff R₀ R₁ ξ)) from fun σ ↦
    congrFun (coboundary_coboundary _) σ).exists_relRepresents (k := k) (M := ModuleCat.of k k)
      (vanishesOn_coboundary_cutOff (L := univ) (R := R) h₁ (cocycle_of_represents hξ'))
  have hm : MapsTo κ (endLow R₀ univ R₁ R) (d.collarSet ∪ V) := fun z hz ↦
    hz.symm.imp (hab z).2 fun h ↦ (hbe z).2 h.2
  have hva := eq_neg_pairPull h₁ hNV hab hbe hκp hξ.isCocycle hm ha hv
  have hlift : endLift univ h₀ h₁ l (toUniv k M (l + 1) z) = v :=
    (IsEndLift.eq_endLift h₀ h₁ ⟨ξ, hξ', hv⟩).symm
  have hr : (d.collarSet ∪ V)ᶜ ⊆ range κ := fun x hx ↦ hκr x (lt_of_le_of_lt (not_lt.1
    fun h ↦ hx (.inr (hVd.superset h))) (inv_strictAnti₀ h₀₀ h₀))
  have h₃ := (endFunctional_pairPull_comap hn o hκ hF' (isCompact_compl_endLow (R := R) h₀)
    (hN.union hV) hm hr a).trans hv₁
  change -endFunctional (o.comap hκ) hn _ (endLift univ h₀ h₁ l (toUniv k M (l + 1) z)) = _
  rw [hlift, hva, map_neg, neg_neg, h₃]

variable {W : Type} [TopologicalSpace W] [T1Space W] [CompactSpace W] {A : Set W}

/-- **The functional of the end is the evaluation on the boundary**: let `X = W ∖ A` be the interior
of `W`, with the orientation given by the class `w ∈ H_{l+2}(W, A; ℤ)`, and let `∂w` be the image of
the class `u` under a homeomorphism `i : M → A`. The functional of the end `M × (R₀, ∞)` of `X`,
with the coordinate `1 / dist` of a collar, is the evaluation on `u`. -/
theorem endEval_eq_absEval (hn : finrank ℝ E = l + 1 + 1) {e : X → W} (he : IsOpenEmbedding e)
    (c : ClosedCollar W M) (hr : range e = {x | 0 < c.dist x}) (hb : c.boundary = A)
    {hA : ∀ x, e x ∉ A} {w : PairHomology W A (l + 1 + 1)}
    {o : HomologicalOrientation X E (l + 1 + 1)} (ho : IsRestrictedOrientation he hA w o)
    {i : C(M, A)} (hi : ∀ y, c.incl y = (i y : W)) {u : AbsHomology M (l + 1)}
    (hw : (TopPair.ofSubset (X := TopCat.of W) A).singularHomologyδ intObj (l + 1 + 1) (l + 1) rfl
      w = SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom i)) intObj (l + 1) u)
    (h₀₀ : 0 < R₀) (hc : R₀⁻¹ ≤ c.size) (h₀ : R₀ < R₁) (h₁ : R₁ < R) {κ : C(M × Ioi R₀, X)}
    (hκ : IsOpenEmbedding κ) (hκe : ∀ z, e (κ z) = c.param ((z.2 : ℝ)⁻¹, z.1)) :
    endEval (o.comap hκ) hn h₀ h₁ = absEval (k := k) u := by
  have hR : 0 < R := h₀₀.trans (h₀.trans h₁)
  rcases isEmpty_or_nonempty X with hX | hX
  · have hM : IsEmpty M := ⟨fun y ↦ hX.elim (κ (y, ⟨R, h₀.trans h₁⟩))⟩
    have : Subsingleton (AbsH k M (l + 1)) :=
      ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty _ _ _ _ _)
    ext z
    rw [Subsingleton.elim z 0, map_zero, map_zero]
  let c' := c.shrink (inv_pos.2 hR) ((inv_strictAnti₀ h₀₀ (h₀.trans h₁)).le.trans hc)
  have hr' : range e = {x | 0 < c'.dist x} := hr
  have hF : IsCompact (c'.interior he hr').collarSetᶜ :=
    ((c'.interior he hr').isCompact R⁻¹ (inv_pos.2 hR)).of_isClosed_subset
      (c'.interior he hr').isOpen_collarSet.isClosed_compl
        fun x (hx : ¬ _ < _) ↦ not_lt.1 hx
  have hlt (z : M × Ioi R₀) : (z.2 : ℝ)⁻¹ < c.size :=
    (inv_strictAnti₀ h₀₀ z.2.2).trans_le hc
  have hpos (z : M × Ioi R₀) : 0 < (z.2 : ℝ)⁻¹ := inv_pos.2 (h₀₀.trans z.2.2)
  refine endEval_eq_of_hasBoundaryValue hn o (c'.interior he hr') rfl hF ?_ h₀₀ h₀ h₁ hκ
    (fun z ↦ ?_) (fun z _ ↦ ?_) fun x hx ↦ ?_
  · subst hb
    have h1 := (hasBoundaryValue_pairEval (k := k) i hw).comp_pairPull (c'.squeeze he hr')
      (c'.mapsTo_squeeze he hr')
    have h2 : (c'.squeeze he hr').comp ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(c.boundary, W)).comp i) = (c'.interior he hr').slice := ContinuousMap.ext fun y ↦
      (congrArg _ (hi y).symm).trans (c'.squeeze_incl he hr' y)
    rw [h2] at h1
    intro ψ a ha
    refine Eq.trans ?_ (h1 ψ a ha)
    exact ho.endFunctional_eq he c' hr' hn rfl hF (fun x hx ↦ not_lt.1 hx) _ a
  · exact (congrArg c.dist (hκe z)).trans (c.dist_param _ _ (hpos z).le (hlt z))
  · exact (congrArg c.proj (hκe z)).trans (c.proj_param _ _ (hpos z).le (hlt z))
  · have h₂ : 0 < c.dist (e x) := (hr ▸ mem_range_self x : e x ∈ {x | 0 < c.dist x})
    refine ⟨(c.proj (e x), ⟨(c.dist (e x))⁻¹, ?_⟩), he.injective ((hκe _).trans ?_)⟩
    · exact (lt_inv_comm₀ h₂ h₀₀).1 hx
    · exact (congrArg (fun t ↦ c.param (t, _)) (inv_inv _)).trans (c.param_dist _ (hx.trans_le hc))

end TopComb.InvolutionInvariant
