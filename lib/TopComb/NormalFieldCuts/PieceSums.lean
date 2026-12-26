module

public import TopComb.InvolutionInfiniteOrder.EndPieces
public import TopComb.InvolutionSignature.FinitePieces
public import TopComb.InvolutionSignature.FiniteSums
public import TopComb.NormalFieldCuts.TubePieces

/-!
# The index as a sum over the parts of the critical set and the end

Let `T` be an involution of `X`, `f` an odd function with a tube of a compact set `Y` and with a
collar `M × (b, ∞)`, on which `f` is `g ∘ proj`. Let `Y` be the disjoint union of finitely many
subsets `Zᵢ` that are open in `Y`. Then the index of the form of the cut data is the sum of the
indices of the forms of the tubes over the sets `Zᵢ` and of the index of the connecting form of the
sublevel set `{g < δ}` of `M` (`TopComb.NormalFieldCuts.exists_quadIndex_eq_sum`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module Function TauCeti TopologicalSpace
open TopComb.OddFunctionTubes TopComb.InvolutionSignature TopComb.FramedManifolds

open scoped ContDiff InnerProductSpace

namespace TopComb.NormalFieldCuts

section End

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] (d : OpenCollar X M) {b : ℝ}

theorem inv_mem_collar (hb : d.size⁻¹ ≤ b) {q : ℝ} (hq : b < q) : 0 < q⁻¹ ∧ q⁻¹ < d.size := by
  have h1 : d.size⁻¹ < q := hb.trans_lt hq
  have h2 := inv_pos.2 d.size_pos
  exact ⟨inv_pos.2 (h2.trans h1), inv_lt_of_inv_lt₀ d.size_pos h1⟩

/-- **The end** given by a collar: the map `(y, q) ↦ param(1/q, y)` for `q > b`. -/
def endOfCollar (hb : d.size⁻¹ ≤ b) : C(M × Ioi b, X) :=
  ⟨fun z => d.param ((z.2 : ℝ)⁻¹, z.1), d.continuousOn_param.comp_continuous
    (((continuous_subtype_val.comp continuous_snd).inv₀ fun z =>
      (inv_pos.1 (inv_mem_collar d hb z.2.2).1).ne').prodMk continuous_fst)
    fun z => inv_mem_collar d hb z.2.2⟩

theorem inv_dist_endOfCollar (hb : d.size⁻¹ ≤ b) (z : M × Ioi b) :
    (d.dist (endOfCollar d hb z))⁻¹ = z.2 := by
  have h := inv_mem_collar d hb z.2.2
  exact (congrArg _ (d.dist_param _ z.1 h.1 h.2)).trans (inv_inv _)

theorem proj_endOfCollar (hb : d.size⁻¹ ≤ b) (z : M × Ioi b) :
    d.proj (endOfCollar d hb z) = z.1 := by
  have h := inv_mem_collar d hb z.2.2
  exact d.proj_param _ z.1 h.1 h.2

theorem lt_size_of_lt_inv (hb : d.size⁻¹ ≤ b) {x : X} (hx : b < (d.dist x)⁻¹) :
    d.dist x < d.size := (inv_lt_inv₀ d.size_pos (d.dist_pos x)).1 (hb.trans_lt hx)

/-- The end is an open embedding with the image `{x | b < 1 / dist(x)}`. -/
theorem isOpenEmbedding_endOfCollar (hb : d.size⁻¹ ≤ b) :
    IsOpenEmbedding (endOfCollar d hb) ∧ range (endOfCollar d hb) = {x | b < (d.dist x)⁻¹} := by
  have hc : Continuous fun x => (d.dist x)⁻¹ := d.continuous_dist.inv₀ fun x => (d.dist_pos x).ne'
  let e : M × Ioi b ≃ₜ {x | b < (d.dist x)⁻¹} :=
    { toFun := fun z => ⟨endOfCollar d hb z, by
        change b < _
        rw [inv_dist_endOfCollar]
        exact z.2.2⟩
      invFun := fun x => (d.proj x, ⟨(d.dist x)⁻¹, x.2⟩)
      left_inv := fun z => Prod.ext (proj_endOfCollar d hb z)
        (Subtype.ext (inv_dist_endOfCollar d hb z))
      right_inv := fun x => Subtype.ext (by
        change d.param ((d.dist x)⁻¹⁻¹, d.proj x) = x
        rw [inv_inv]
        exact d.param_dist x (lt_size_of_lt_inv d hb x.2))
      continuous_toFun := by fun_prop
      continuous_invFun := (d.continuousOn_proj.comp_continuous continuous_subtype_val
        fun x => lt_size_of_lt_inv d hb x.2).prodMk
          ((hc.comp continuous_subtype_val).subtype_mk _) }
  have ho : IsOpen {x | b < (d.dist x)⁻¹} := isOpen_lt continuous_const hc
  refine ⟨ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_⟩
  have h₁ : range (Subtype.val ∘ e) = {x | b < (d.dist x)⁻¹} := by
    rw [e.surjective.range_comp, Subtype.range_val]
  exact h₁

end End

section Finite

/-- **Finite disjoint unions**: relative cohomology is finite-dimensional if it is so for each of
finitely many disjoint open sets that cover the space. -/
theorem finiteDimensional_pairH_iUnion {k : Type} [Field k] {j : ℕ} (N : ℕ) {X : Type}
    [TopologicalSpace X] {A : Set X} (hA : IsOpen A) {U : Fin N → Type}
    [∀ i, TopologicalSpace (U i)] {ι : ∀ i, C(U i, X)} (hι : ∀ i, IsOpenEmbedding (ι i))
    (hc : ⋃ i, range (ι i) = univ) (hd : Pairwise (Disjoint on fun i => range (ι i)))
    (hf : ∀ i, FiniteDimensional k (PairH k (U i) (ι i ⁻¹' A) (j + 1))) :
    FiniteDimensional k (PairH k X A (j + 1)) := by
  induction N generalizing X with
  | zero =>
    have : IsEmpty X := ⟨fun x => by
      obtain ⟨i, -⟩ := mem_iUnion.1 (hc.superset (mem_univ x))
      exact i.elim0⟩
    have := subsingleton_pairH_of_isEmpty (k := k) A (j + 1)
    infer_instance
  | succ N ih =>
    let W : Opens X := ⟨⋃ i : Fin N, range (ι i.succ),
      isOpen_iUnion fun i => (hι i.succ).isOpen_range⟩
    let κ : C(W, X) := inclMap (W : Set X)
    have hκ : IsOpenEmbedding κ := W.isOpen.isOpenEmbedding_subtypeVal
    have hr : range κ = ⋃ i : Fin N, range (ι i.succ) := Subtype.range_val
    have hd₀ : Disjoint (range (ι 0)) (range κ) := by
      rw [hr, disjoint_iUnion_right]
      exact fun i => hd (Fin.succ_ne_zero i).symm
    have hc₀ : range (ι 0) ∪ range κ = univ := by
      rw [hr, ← hc]
      ext x
      simp only [mem_union, mem_iUnion, Fin.exists_fin_succ]
    let ι' (i : Fin N) : C(U i.succ, W) :=
      ⟨fun x => ⟨ι i.succ x, mem_iUnion.2 ⟨i, mem_range_self x⟩⟩, by fun_prop⟩
    have h1 : FiniteDimensional k (PairH k W (κ ⁻¹' A) (j + 1)) :=
      ih (hA.preimage κ.continuous) (ι := ι') (fun i => .of_comp _ hκ (hι i.succ))
        (eq_univ_of_forall fun x => by
          obtain ⟨i, y, hy⟩ := mem_iUnion.1 x.2
          exact mem_iUnion.2 ⟨i, y, Subtype.ext hy⟩)
        (fun i i' hi => by
          refine disjoint_left.2 ?_
          rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
          exact disjoint_left.1 (hd ((Fin.succ_injective _).ne hi)) (mem_range_self y)
            ⟨z, congrArg Subtype.val hz⟩)
        fun i => hf i.succ
    have h2 := hf 0
    exact (LinearEquiv.ofBijective _
      (Piece.bijective_prod (k := k) (hι 0) hκ hc₀ hd₀ hA j)).symm.finiteDimensional

end Finite

section Sum

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Y : Set V}
  {Q : V → V →L[ℝ] V} (hQ : ContinuousOn Q Y) {X : Type} [TopologicalSpace X] [T2Space X]
  {T : X → X} {f : X → ℝ} {S a δ : ℝ} {e : totalSpace Y Q → X}
  (ht : IsTubeOf T f fstSq sndSq shrinkTotal swapTotal e S)
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {d : OpenCollar X M}
  (hcol : IsCollarOf T f (fun x => (d.dist x)⁻¹) a (fun x q => d.param (q⁻¹, d.proj x)))
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
  {j l : ℕ} (o : HomologicalOrientation X E (l + 1 + 1)) (hn : finrank ℝ E = l + 1 + 1)

/-- **The index as a sum.** Let the compact set `Y` be the disjoint union of finitely many subsets
`Zᵢ` open in `Y`. The index of the form of the cut data is the sum of the indices of the forms of
pieces `Pᵢ` on the tubes over `Zᵢ`, with the exchange of `u` and `w` as the involution and with
lower sets, and of the index of the connecting form of `{g < δ} ⊆ M`. -/
theorem exists_quadIndex_eq_sum
    (hr : ∀ p, fstSq p + sndSq p < 4 * S → (d.dist (e p))⁻¹ < a) (hda : d.size⁻¹ ≤ a)
    (hδ : 0 < δ) (hδS : 8 * δ < S) {τ : C(M, M)}
    (hτ : ∀ x, d.dist x < d.size → d.proj (T x) = τ (d.proj x)) {g : M → ℝ} (hgc : Continuous g)
    (hgτ : ∀ y, g (τ y) = -g y) (hg : ∀ x, a ≤ (d.dist x)⁻¹ → f x = g (d.proj x))
    {I : Type} [Fintype I] {Z : I → Set V} (hZ : ∀ i, Z i ⊆ Y)
    (hZo : ∀ i, ∃ G, IsOpen G ∧ Z i = Y ∩ G) (hZc : ⋃ i, Z i = Y)
    (hZd : Pairwise (Disjoint on Z)) (hT : IsOpenEmbedding T) (ho : o.comap hT = o)
    (h : (j + 1 + 1) + (j + 1 + 1) = l + 1 + 1) (hj : Even j) (h' : (j + 1) + (j + 1) = l)
    (hdet : (ht.cut hcol hδ hδS).Detects ℝ (j + 1 + 1))
    [FiniteDimensional ℝ (PairH ℝ X (ht.cut hcol hδ hδS).fin (j + 1 + 1))]
    [FiniteDimensional ℝ (AbsH ℝ {y | g y < δ} (j + 1))]
    (hf : ∀ i, ∀ U : Set (doubleTube (restrictProj hQ (hZ i)) (√S)),
      InvolutionSignature.IsLowerSet U → FiniteDimensional ℝ (PairH ℝ _ U (j + 1 + 1))) :
    ∃ P : ∀ i, Piece (doubleTube (restrictProj hQ (hZ i)) (√S)),
      (∀ i, (P i).T = tubeSwap _ _ ∧ InvolutionSignature.IsLowerSet (P i).low) ∧
      ∃ (hL : IsOpen {y | g y < δ}) (hLτ : {y | g y < δ} ∪ τ ⁻¹' {y | g y < δ} = univ)
        (hda' : d.size⁻¹ ≤ a + 2) (h₀ : a + 2 < a + 3) (h₁ : a + 3 < a + 4),
      ∀ [∀ i, ChartedSpace E (doubleTube (restrictProj hQ (hZ i)) (√S))]
        [ChartedSpace E (M × Ioi (a + 2))],
        quadIndex (LinearMap.BilinMap.toQuadraticMap ((ht.cut hcol hδ hδS).totalForm h
          (endFunctional o hn (ht.isCompact_compl_fin hcol hδ hδS)))) =
        ∑ i, quadIndex (LinearMap.BilinMap.toQuadraticMap ((P i).form (k := ℝ)
          (o.comap (isOpenEmbedding_partEmbedding hQ (hZ i) ht (hZo i).choose_spec.1
            (hZo i).choose_spec.2)) hn h)) +
        quadIndex (LinearMap.BilinMap.toQuadraticMap (connectingForm τ hL hLτ h'
          (endEval (o.comap (isOpenEmbedding_endOfCollar d hda').1) hn h₀ h₁))) := by
  let c := ht.cut hcol hδ hδS
  have hF : IsCompact c.finᶜ := ht.isCompact_compl_fin hcol hδ hδS
  -- the end
  have hda' : d.size⁻¹ ≤ a + 2 := by linarith
  let κ := endOfCollar d hda'
  obtain ⟨hκ, hκr⟩ := isOpenEmbedding_endOfCollar d hda'
  -- the tube
  let N : Opens X := ⟨{x | ht.level x < S}, isOpen_lt ht.continuous_level continuous_const⟩
  let ι : C(N, X) := inclMap (N : Set X)
  have hι : IsOpenEmbedding ι := N.isOpen.isOpenEmbedding_subtypeVal
  have hιr : range ι = {x | ht.level x < S} := Subtype.range_val
  have hpart : range ι ∪ range κ = c.part := by
    rw [hκr, hιr]
    rfl
  have hdisj : Disjoint (range ι) (range κ) := by
    rw [hκr, hιr]
    exact ht.disjoint_part hr
  let TN : C(N, N) := ⟨fun x => ⟨T x, lt_of_eq_of_lt (ht.level_invol hcol.invol x) x.2⟩,
    (hcol.continuous_invol.comp continuous_subtype_val).subtype_mk _⟩
  have hc₁ : ∀ z, ι (TN z) = c.T (ι z) := fun _ => rfl
  have hrT : ∀ x, d.dist (T x) = d.dist x := fun x => inv_injective (hcol.level_invol x)
  have hc₂ : ∀ z, κ (endMap τ (a + 2) z) = c.T (κ z) := fun z => by
    have h1 : d.dist (κ z) < d.size := lt_size_of_lt_inv d hda' (by
      rw [inv_dist_endOfCollar]
      exact z.2.2)
    have h2 := d.param_dist (T (κ z)) ((hrT _).trans_lt h1)
    rw [hrT, hτ _ h1, proj_endOfCollar, ← inv_inv (d.dist (κ z)), inv_dist_endOfCollar] at h2
    exact h2
  have hK₁ := c.isCompact_preimage hF hι hκ hpart hdisj
  have hK₂ := c.isCompact_preimage hF hκ hι ((union_comm _ _).trans hpart) hdisj.symm
  -- the tubes over the parts
  let ε (i : I) := partEmbedding hQ (hZ i) ht
  have hε (i) : IsOpenEmbedding (ε i) := isOpenEmbedding_partEmbedding hQ (hZ i) ht
    (hZo i).choose_spec.1 (hZo i).choose_spec.2
  have hεc : ⋃ i, range (ε i) = {x | ht.level x < S} := iUnion_range_partEmbedding hQ ht hZ hZc
  have hεN (i z) : ε i z ∈ N := hεc.subset (mem_iUnion.2 ⟨i, mem_range_self z⟩)
  let ε' (i : I) : C(doubleTube (restrictProj hQ (hZ i)) (√S), N) :=
    ⟨fun z => ⟨ε i z, hεN i z⟩, by fun_prop⟩
  have hε' (i) : IsOpenEmbedding (ε' i) := .of_comp _ hι (hε i)
  have hεc' : ⋃ i, range (ε' i) = univ := eq_univ_of_forall fun x => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 (hεc.superset x.2)
    exact mem_iUnion.2 ⟨i, z, Subtype.ext hz⟩
  have hεd' : Pairwise (Disjoint on fun i => range (ε' i)) := fun i i' hi => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    exact Set.disjoint_left.1 (disjoint_range_partEmbedding hQ (hZ i) ht (hZ i') (hZd hi))
      (mem_range_self y) ⟨z, congrArg Subtype.val hz⟩
  let PN := (c.piece hF).comap ι TN hc₁ hK₁
  have hεT (i z) : ε' i (tubeSwap _ _ z) = PN.T (ε' i z) :=
    Subtype.ext (partEmbedding_tubeSwap hQ (hZ i) ht z)
  have hεcl (i) : IsClosed (range (ε' i)) := by
    have h1 : range (ε' i) = (⋃ i' ∈ {i' | i' ≠ i}, range (ε' i'))ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro hx i' hi' hx'
        exact Set.disjoint_left.1 (hεd' hi') hx' hx
      · intro hx
        obtain ⟨i', hi'⟩ := mem_iUnion.1 (hεc'.superset (mem_univ x))
        by_cases h2 : i' = i
        · exact h2 ▸ hi'
        · exact absurd hi' (hx i' h2)
    rw [h1]
    exact (isOpen_biUnion fun i' _ => (hε' i').isOpen_range).isClosed_compl
  have hK (i) := PN.isCompact_preimage (hε' i) (hεcl i)
  let P (i : I) := PN.comap (ε' i) (tubeSwap _ _) (hεT i) (hK i)
  have hlow (i) : (P i).low = ε i ⁻¹' ht.low (fun x => (d.dist x)⁻¹) a δ := by
    refine Set.ext fun z => or_iff_left fun hz => ?_
    have h₁ : a + 4 < (d.dist (ε i z))⁻¹ := hz
    have h₂ : ht.level (ε i z) < S := hεN i z
    have h₃ := ht.level_of_le (r := fun x => (d.dist x)⁻¹) hr (x := ε i z)
      (by linarith : a ≤ (d.dist (ε i z))⁻¹)
    linarith [ht.pos]
  have hPl (i) : InvolutionSignature.IsLowerSet (P i).low := by
    rw [hlow]
    exact isLowerSet_preimage_low hQ (hZ i) ht hr hδ hδS
  -- the sublevel set
  let L : Set M := {y | g y < δ}
  have hL : IsOpen L := isOpen_lt hgc continuous_const
  have hLτ : L ∪ τ ⁻¹' L = univ := eq_univ_of_forall fun y => by
    by_cases hy : g y < δ
    · exact .inl hy
    · refine .inr ?_
      change g (τ y) < δ
      rw [hgτ]
      linarith
  have h₀ : a + 2 < a + 3 := by linarith
  have h₁ : a + 3 < a + 4 := by linarith
  refine ⟨P, fun i => ⟨rfl, hPl i⟩, hL, hLτ, hda', h₀, h₁, ?_⟩
  intro _ _
  let P₂ := (c.piece hF).comap κ (endMap τ (a + 2)) hc₂ hK₂
  have hκl (z : M × Ioi (a + 2)) : κ z ∈ ht.low (fun x => (d.dist x)⁻¹) a δ ↔
      g z.1 < δ ∧ (z.2 : ℝ) < a + 3 := by
    have h₁ : a + 2 < z.2 := z.2.2
    have h₂ : a ≤ (d.dist (κ z))⁻¹ := by
      rw [inv_dist_endOfCollar]
      linarith
    rw [ht.mem_low_iff_of_le hr hδS.le h₂, inv_dist_endOfCollar, hg _ h₂, proj_endOfCollar]
  have hκf (z : M × Ioi (a + 2)) : κ z ∈ c.fin ↔ a + 4 < z.2 := by
    rw [← inv_dist_endOfCollar d hda' z]
    rfl
  have hlow₂ : P₂.low = endLow (a + 2) L (a + 3) (a + 4) :=
    Set.ext fun z => or_congr (hκl z) (hκf z)
  have hup₂ : P₂.up = endLow (a + 2) (τ ⁻¹' L) (a + 3) (a + 4) := by
    refine Set.ext fun z => or_congr ?_ (hκf z)
    have h₁ := hκl (endMap τ (a + 2) z)
    rw [hc₂ z] at h₁
    exact h₁
  -- finite dimensions
  have hf₂ : FiniteDimensional ℝ (PairH ℝ (M × Ioi (a + 2)) (κ ⁻¹' c.lowFin) (j + 1 + 1)) := by
    have h2 : κ ⁻¹' c.lowFin = endLow (a + 2) L (a + 3) (a + 4) := hlow₂
    rw [h2]
    exact finiteDimensional_pairH_endLow h₀ h₁ j
  have hf₁ : FiniteDimensional ℝ (PairH ℝ N PN.low (j + 1 + 1)) := by
    let q := (Fintype.equivFin I).symm
    exact finiteDimensional_pairH_iUnion _ PN.isOpen_low (fun i => hε' (q i))
      ((q.surjective.iUnion_comp fun i => range (ε' i)).trans hεc')
      (fun _ _ hi => hεd' (q.injective.ne hi)) fun i => hf (q i) _ (hPl (q i))
  have hf₁' : FiniteDimensional ℝ (PairH ℝ N (ι ⁻¹' c.lowFin) (j + 1 + 1)) := hf₁
  have := c.finiteDimensional_part (k := ℝ) hι hκ hpart hdisj (j + 1)
  -- the sum
  rw [c.quadIndex_eq_add o hn h (hj.add_one.add_one) hF hT ho hdet hι hκ hpart hdisj hc₁ hc₂
    hK₁ hK₂]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (PN.quadIndex_form_sum hn h (o.comap hι) (fun i z => hεT i z) hK hε' hεc'
      hεd').trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [o.comap_comap_of_comp_eq hι (hε' i) (hε i) rfl]
  · exact P₂.quadIndex_form_eq_connectingForm (o.comap hκ) hn τ hL hLτ h₀ h₁ rfl hlow₂ hup₂ hj
      h' h

end Sum

end TopComb.NormalFieldCuts
