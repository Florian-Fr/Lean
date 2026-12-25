module

public import TopComb.Index.EquivHopf.OrientationGlue
public import TopComb.Index.FixedSetOrientation.EquivariantEmbedding
public import TopComb.Index.FixedSetOrientation.LocalOrientationMap
public import TopComb.Index.FixedSetOrientation.RepresentationCharts
public import TopComb.Index.PrimeDegree.FixedSetCriterion

/-!
# Orientability of the fixed sets of `p`-groups for odd `p`

Let `p` be an odd prime, let a group act locally linearly on an oriented manifold `M`, and let `H`
be a finite `p`-subgroup whose fixed set `M^H` is connected and has positive dimension. Then `M^H`
is orientable. For smooth actions see G. E. Bredon, *Introduction to Compact Transformation Groups*,
and A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (p. 46).

For the proof fix an orientation of a representation `T` of `H` and of `T^H`, such that `M^H` is
covered by charts with this representation. A chart which respects the orientations of `T` and `M`
carries the orientation of `T^H` to `M^H`, and a chart which reverses them carries the opposite
orientation. By `TopComb.OrbitDegree.localIndex_restrictFixed` the results for two charts agree.

* `TopComb.OrbitDegree.IsRepChart.sign_map_eq`: independence of the chart;
* `TopComb.OrbitDegree.nonempty_orientedFixedSet`: the orientation of `M^H`;
* `TopComb.OrbitDegree.FixedRow.nonempty_orientedFixedSet`: the case of a closed manifold with the
  data for the degrees of maps to a unit sphere.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction TopComb.EmbeddingIndex

namespace TopComb.OrbitDegree

variable {G : Type} [Group G] {M T : Type} [TopologicalSpace M] [T2Space M] [MulAction G M]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {H : Subgroup G} {θ : H →* (T ≃ₗᵢ[ℝ] T)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n m : ℕ} {p : ℕ} [Fact p.Prime]

/-- **Independence of the chart.** Two charts with the same representation, which respect or
reverse the orientations of `T` and `M`, define the same local orientation of the fixed set at a
common point. -/
theorem IsRepChart.sign_map_eq [Finite H] (hp : p ≠ 2) (hH : IsPGroup p H)
    (oM : HomologicalOrientation M E n) (hE : finrank ℝ E = n) (hn : finrank ℝ T = n)
    (hm : finrank ℝ (fixedVec θ ⊤) = m + 1) (o : HomologicalOrientation T T n)
    (o' : HomologicalOrientation (fixedVec θ ⊤) (fixedVec θ ⊤) (m + 1)) {e e' : C(T, M)}
    (h : IsRepChart θ e) (h' : IsRepChart θ e') {u u' : fixedVec θ ⊤}
    (hu : h.fixedChart u = h'.fixedChart u') :
    OrientedPoint.sign (o.localIndex oM e u)
        (OrientedPoint.map h.isOpenEmbedding_fixedChart ⟨u, o' u⟩) =
      OrientedPoint.sign (o.localIndex oM e' u')
        (OrientedPoint.map h'.isOpenEmbedding_fixedChart ⟨u', o' u'⟩) := by
  obtain ⟨i, k, hi, hk, hie, hke, hi₀, hk₀, hik⟩ :=
    h.exists_transition h' (congrArg Subtype.val hu)
  -- the local indices of the changes of the charts and of their restrictions
  have key {j : C(T, T)} (hj : IsOpenEmbedding j) (hje : ∀ g t, j (θ g t) = θ g (j t))
      {f : C(T, M)} (hf : IsRepChart θ f) {v : fixedVec θ ⊤} (hv : j 0 = v) :
      o.localIndex oM (f.comp j) 0 = o.localIndex o j 0 * o.localIndex oM f v ∧
      OrientedPoint.map
        (hf.isOpenEmbedding_fixedChart.comp (isOpenEmbedding_restrictFixed hj hje ⊤))
          ⟨0, o' 0⟩ = OrientedPoint.sign (o.localIndex o j 0)
            (OrientedPoint.map hf.isOpenEmbedding_fixedChart ⟨v, o' v⟩) := by
    have h₁ := localIndex_comp o o oM hn hn hE f (preimage_singleton hj 0)
      (preimage_singleton hf.isOpenEmbedding _)
    have h₂ := localIndex_restrictFixed hj hje hp hH hn hm o o' 0
    have h₃ : restrictFixed ⊤ j hje 0 = v := Subtype.ext hv
    refine ⟨by rwa [hv] at h₁, ?_⟩
    rw [← OrientedPoint.map_map (isOpenEmbedding_restrictFixed hj hje ⊤),
      OrientedPoint.map_orientation o' hm, OrientedPoint.map_sign, h₃, ← h₂]
    rfl
  obtain ⟨a₁, a₂⟩ := key hi hie h hi₀
  obtain ⟨b₁, b₂⟩ := key hk hke h' hk₀
  rw [OrientedPoint.map_congr _
    (h'.isOpenEmbedding_fixedChart.comp (isOpenEmbedding_restrictFixed hk hke ⊤))
    (funext fun t => Subtype.ext (DFunLike.congr_fun hik (t : T))), b₂] at a₂
  rw [hik, b₁] at a₁
  have s₁ := localIndex_eq_one_or o o hn hi 0
  have s₂ := localIndex_eq_one_or o o hn hk 0
  have s₃ := localIndex_eq_one_or o oM hE h.isOpenEmbedding (u : T)
  have s₄ := localIndex_eq_one_or o oM hE h'.isOpenEmbedding (u' : T)
  have h₁ := congrArg (OrientedPoint.sign (o.localIndex o i 0 * o.localIndex oM e u)) a₂
  have s₅ : o.localIndex o i 0 * o.localIndex oM e u = 1 ∨
      o.localIndex o i 0 * o.localIndex oM e u = -1 := by
    rcases s₁ with s | s <;> rcases s₃ with t | t <;> rw [s, t] <;> norm_num
  rw [OrientedPoint.sign_sign s₅ s₁, OrientedPoint.sign_sign s₅ s₂] at h₁
  have h₂ : o.localIndex o i 0 * o.localIndex oM e u * o.localIndex o i 0 =
      o.localIndex oM e u := by
    rcases s₁ with s | s <;> rw [s] <;> ring
  have h₃ : o.localIndex o i 0 * o.localIndex oM e u * o.localIndex o k 0 =
      o.localIndex oM e' u' := by
    rw [← a₁]
    rcases s₂ with s | s <;> rw [s] <;> ring
  rw [h₂, h₃] at h₁
  exact h₁.symm

/-- **The fixed sets of `p`-groups are orientable for odd `p`.** Let `G` act locally linearly on the
oriented manifold `M`, and let `H` be a finite `p`-subgroup, `p` odd, whose fixed set is connected
and has at one point the positive dimension `m + 1`. The fixed set is an orientable manifold. -/
theorem nonempty_orientedFixedSet [Finite H] (hp : p ≠ 2) (hH : IsPGroup p H)
    (hM : IsLocallyLinear G M) (oM : HomologicalOrientation M E n) (hE : finrank ℝ E = n)
    (hc : IsPreconnected (fixedSubMulAction H M : Set M)) {a : M} (τ : LinearTube M T H a)
    (hm : finrank ℝ τ.fix = m + 1) : Nonempty (OrientedFixedSet M H m) := by
  have hn : finrank ℝ T = n := (finrank_eq_of_isOpenEmbedding (E := E) τ.isOpenEmbedding).trans hE
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := T) hn
  obtain ⟨o'⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := τ.fix) hm
  choose e he u hu using (IsRepChart.of_tube τ).exists_of_isPreconnected hM hc
  let F := fixedSubMulAction H M
  let _ : ChartedSpace τ.fix F :=
    { atlas := range fun x : F => ((he x).isOpenEmbedding_fixedChart.toOpenPartialHomeomorph _).symm
      chartAt := fun x => ((he x).isOpenEmbedding_fixedChart.toOpenPartialHomeomorph _).symm
      mem_chart_source := fun x => by
        rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact ⟨u x, hu x⟩
      chart_mem_atlas := fun x => mem_range_self x }
  -- the local orientation at a point, and its value in the charts
  let A (x : F) : OrientedPoint F (m + 1) := OrientedPoint.sign (o.localIndex oM (e x) (u x))
    (OrientedPoint.map (he x).isOpenEmbedding_fixedChart ⟨u x, o' (u x)⟩)
  have hA (x : F) : (A x).1 = x := by
    refine Eq.trans ?_ (hu x)
    change (OrientedPoint.sign _ _).1 = _
    unfold OrientedPoint.sign
    split_ifs <;> rfl
  let z (x : F) : LocalOrientation F x (m + 1) :=
    cast (congrArg (LocalOrientation F · (m + 1)) (hA x)) (A x).2
  have hz (x : F) : (⟨x, z x⟩ : OrientedPoint F (m + 1)) = A x :=
    Sigma.ext (hA x).symm (cast_heq _ _)
  obtain ⟨w, -⟩ := EquivHopf.exists_orientation_of_local (E := τ.fix) z fun x => by
    have hs := localIndex_eq_one_or o oM hE (he x).isOpenEmbedding (0 : T)
    refine ⟨(he x).fixedChart, (he x).isOpenEmbedding_fixedChart,
      if o.localIndex oM (e x) 0 = 1 then o' else -o', ⟨u x, hu x⟩, fun y => ?_⟩
    have h₁ : A ((he x).fixedChart y) = OrientedPoint.sign (o.localIndex oM (e x) y)
        (OrientedPoint.map (he x).isOpenEmbedding_fixedChart ⟨y, o' y⟩) :=
      IsRepChart.sign_map_eq hp hH oM hE hn hm o o' (he _) (he x) (hu _)
    rw [← hz, localIndex_eq o oM hn hE (he x).isOpenEmbedding _ 0] at h₁
    unfold OrientedPoint.sign at h₁
    split_ifs at h₁ ⊢
    · exact (eq_of_heq (Sigma.mk.inj h₁).2).symm
    · refine Eq.trans ?_ (eq_of_heq (Sigma.mk.inj h₁).2).symm
      exact IsOpenEmbedding.localOrientationEquiv_neg _ _ _
  exact ⟨{ E := τ.fix, finrank_eq := hm, o := w }⟩

/-- **The fixed sets of `p`-groups in a closed oriented manifold are orientable for odd `p`.** The
orientation of the closed connected manifold `M` is given by the data for the degrees of the maps to
the unit sphere of a representation, and the dimension of `M^H` is the covering dimension. -/
theorem FixedRow.nonempty_orientedFixedSet [CompactSpace M] {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)} (r : FixedRow ρ M ⊥)
    [Finite H] (hp : p ≠ 2) (hH : IsPGroup p H) (hM : IsLocallyLinear G M)
    (hc : IsPreconnected (fixedSubMulAction H M : Set M))
    (h : coveringDim (fixedSubMulAction H M) = (m + 1 : ℕ)) :
    Nonempty (OrientedFixedSet M H m) := by
  have := hM.metrizableSpace
  obtain ⟨a⟩ : Nonempty (fixedSubMulAction H M) := by
    by_contra h₁
    have := not_nonempty_iff.mp h₁
    rw [coveringDim_of_isEmpty] at h
    exact WithBot.bot_ne_natCast _ h
  obtain ⟨T, _, _, _, ⟨τ⟩⟩ := hM.exists_linearTube H a a.2
  rw [coveringDim_fixed_eq hM hc τ, Nat.cast_inj] at h
  let e : M ≃ₜ fixedSubMulAction (⊥ : Subgroup G) M :=
    { toFun := fun x => ⟨x, fun g hg => by rw [Subgroup.mem_bot.mp hg, one_smul]⟩
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let _ : ChartedSpace r.E M := e.symm.chartedSpace
  exact OrbitDegree.nonempty_orientedFixedSet hp hH hM (r.o.comap e.isOpenEmbedding) r.finrank_eq
    hc τ h

end TopComb.OrbitDegree
