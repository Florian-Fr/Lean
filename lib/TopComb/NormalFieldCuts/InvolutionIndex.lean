module

public import TopComb.CircleBoundaryIndex.Fillings
public import TopComb.NormalFieldCuts.FiniteDimension

/-!
# The index of an involution of a compact manifold with boundary

Let `W` be a compact oriented manifold with boundary of dimension `2j`, and `T` an involution of
`W`.

* `TopComb.NormalFieldCuts.involutionIndex`: the index `Sgn(T, W)` of the form
  `(a, b) ↦ ⟨a ⌣ T^*b, [W, ∂W]⟩` on `Hʲ(W, ∂W; ℝ)`;
* `TopComb.NormalFieldCuts.IsInterior.exists_orientation`: the orientation of the interior of `W`;
* `TopComb.NormalFieldCuts.AdaptedTube.quadIndex_partForm`: the index of an involution that
  preserves the orientation is the index of the form of the invariant part, for the cut data of an
  adapted function.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Metric Topology TauCeti Module Manifold
open TopComb.SimplexCochains TopComb.FramedManifolds TopComb.InvolutionSignature
open TopComb.OddFunctionTubes

open scoped ContDiff

namespace TopComb.NormalFieldCuts

variable {m : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]

/-- **The index of an involution** `T` of a compact manifold `W` with boundary: the index of the
bilinear form `(a, b) ↦ ⟨a ⌣ T^*b, w⟩` on `Hʲ(W, ∂W; ℝ)`, where `w ∈ H₂ⱼ(W, ∂W; ℤ)` is the
fundamental class. For even `j` the form is symmetric. -/
def involutionIndex {j : ℕ} (h : j + j = m + 1) (T : C(W, W))
    (hT : MapsTo T ((𝓡∂ (m + 1)).boundary W) ((𝓡∂ (m + 1)).boundary W))
    (w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)) : ℤ :=
  quadIndex (LinearMap.BilinMap.toQuadraticMap (twistForm T hT h (pairEval (k := ℝ) w)))

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] {T : C(W, W)}
  {S : X → X} {e : X → W} {τ : M → M} {i : M → W} {c : ClosedCollar W M}

theorem IsInterior.notMem_boundary (hX : IsInterior m T S e) (x : X) :
    e x ∉ (𝓡∂ (m + 1)).boundary W := fun h =>
  Set.disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ (m + 1)) (M := W))
    (hX.range_eq ▸ mem_range_self x) h

theorem IsSmoothCollar.boundary_eq (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c)
    (hib : range i = (𝓡∂ (m + 1)).boundary W) : c.boundary = (𝓡∂ (m + 1)).boundary W := by
  rw [← hib]
  ext x
  refine ⟨fun h => ⟨c.proj x, hc.apply_proj h⟩, ?_⟩
  rintro ⟨y, rfl⟩
  exact hc.dist_apply y

variable [CompactSpace W] [T2Space W] [T2Space X] [Nonempty X]
  {w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)}

/-- **The orientation of the interior** given by a fundamental class `w` of `(W, ∂W)`. An involution
`T` with `T_*w = w` preserves it. -/
theorem IsInterior.exists_orientation (hX : IsInterior m T S e)
    (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c)
    (hib : range i = (𝓡∂ (m + 1)).boundary W) (hT : Function.Involutive T)
    (hw : IsRelFundamentalClass w)
    (hTb : MapsTo T ((𝓡∂ (m + 1)).boundary W) ((𝓡∂ (m + 1)).boundary W))
    (hTw : pairPush T hTb (m + 1) w = w) :
    ∃ o : HomologicalOrientation X (EuclideanSpace ℝ (Fin (m + 1))) (m + 1),
      IsRestrictedOrientation hX.isOpenEmbedding hX.notMem_boundary w o ∧
        ∀ hS : IsOpenEmbedding S, o.comap hS = o := by
  obtain ⟨o, ho⟩ := exists_isRestrictedOrientation (E := EuclideanSpace ℝ (Fin (m + 1)))
    hX.isOpenEmbedding c (hX.range_eq_dist hc hib) (hc.boundary_eq hib) (w := w) fun x hx =>
      hw x (by
        rw [← ModelWithCorners.compl_boundary]
        exact hx)
  have hT' : IsOpenEmbedding T :=
    (Homeomorph.mk ⟨T, T, hT, hT⟩ T.continuous T.continuous).isOpenEmbedding
  exact ⟨o, ho, fun hS => ho.comap_eq hT' hTb hTw
    (T' := ⟨S, hX.contMDiff_invol.continuous⟩) hS hX.apply_invol⟩

variable [IsManifold (𝓡∂ (m + 1)) ∞ W] {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x} {g : M → ℝ}
  [T2Space M] [CompactSpace M] [Nonempty M] [IsManifold (𝓡 m) ∞ M]

/-- **The index of an involution as the index of a neighbourhood of the zero set and of the end.**
For the cut data of an adapted function the index of `T` is the index of the form of the invariant
part, which is the union of a tube of the zero set `Y` of the normal field `ξ₁` and of the end of
the interior of `W`. -/
theorem AdaptedTube.quadIndex_partForm {j : ℕ} (h : (j + 1) + (j + 1) = m + 1) (hj : Even (j + 1))
    (D : AdaptedTube T S e c ξ₁ g) (hX : IsInterior m T S e)
    (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c)
    (hi : IsSmoothEmbedding (𝓡 m) (𝓡∂ (m + 1)) ∞ i)
    (hib : range i = (𝓡∂ (m + 1)).boundary W) (hr : range e = {x | 0 < c.dist x})
    (hTb : MapsTo T ((𝓡∂ (m + 1)).boundary W) ((𝓡∂ (m + 1)).boundary W))
    {o : HomologicalOrientation X (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)}
    (ho : IsRestrictedOrientation hX.isOpenEmbedding hX.notMem_boundary w o)
    (hS : IsOpenEmbedding S) (hoS : o.comap hS = o) {s a ε : ℝ}
    (htube : IsTubeOf S (D.f ∘ e) fstSq sndSq shrinkTotal swapTotal D.tube s)
    (hcol : IsCollarOf S (D.f ∘ e) (fun x => (c.dist (e x))⁻¹) a
      (fun x q => (c.interior hX.isOpenEmbedding hr).param (q⁻¹, c.proj (e x))))
    (ha : D.δ⁻¹ < a) (hε : 0 < ε) (hεs : 8 * ε < s)
    (hdet : (htube.cut hcol hε hεs).Detects ℝ (j + 1))
    [FiniteDimensional ℝ (PairH ℝ (htube.cut hcol hε hεs).part
      (trace (htube.cut hcol hε hεs).part (htube.cut hcol hε hεs).lowFin) (j + 1))] :
    quadIndex (LinearMap.BilinMap.toQuadraticMap ((htube.cut hcol hε hεs).partForm h
      (endFunctional o (by simp) (htube.isCompact_compl_fin hcol hε hεs)))) =
        involutionIndex h T hTb w := by
  have ha' : 0 < a + 4 := by linarith [(inv_pos.2 D.pos).trans ha]
  have hfin : ∀ x, x ∈ (htube.cut hcol hε hεs).fin ↔ c.dist (e x) < (a + 4)⁻¹ := fun x =>
    lt_inv_comm₀ ha' (hr ▸ mem_range_self x : e x ∈ {x | 0 < c.dist x})
  have hac : (a + 4)⁻¹ ≤ c.size := ((inv_le_of_inv_le₀ D.pos (by linarith)).trans_lt D.lt_size).le
  have h1 := finiteDimensional_pairH_boundary (k := ℝ) hi hib j
  have h2 : FiniteDimensional ℝ (PairH ℝ X (htube.cut hcol hε hεs).fin (j + 1)) :=
    finiteDimensional_pairH_interior hr hX.isOpenEmbedding (hc.boundary_eq hib) (inv_pos.2 ha') hac
      hfin (j + 1)
  refine ((htube.cut hcol hε hεs).quadIndex_eq o (by simp) h hj
    (htube.isCompact_compl_fin hcol hε hεs) hS hoS hdet).symm.trans ?_
  exact ho.quadIndex_totalForm hr (hc.boundary_eq hib) (by simp) h hTb hc.dist_invol hc.proj_invol
    _ _ hX.apply_invol (inv_pos.2 ha') hac hfin

end TopComb.NormalFieldCuts
