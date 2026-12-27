module

public import TopComb.ConfigurationCategory.MissingMaps
public import TopComb.AKS.Extension

@[expose] public section

/-!
# The category of the orbit space of a simplicial complex is at most the dimension

Let a group `G` act on a finite simplicial complex `K` by permutations of the vertices. If the orbit
space `|K|/G` is path connected and the faces of `K` have at most `D + 1` vertices, then `|K|/G` is
covered by `D + 1` open sets with nullhomotopic inclusions
(`lsCategoryCount_orbitSpace_realization_le`), so its Lusternik–Schnirelmann category is at most
`D`.

For a face `s` let `dominatedBy s` be the set of the points of `|K|` whose coordinates in `s` are
positive and larger than all other coordinates. These sets are open, those of different faces with
the same number of vertices are disjoint, and `x ∈ dominatedBy (supp x)`. The segment from a point
of `dominatedBy s` to the barycentre of `s` lies in the simplex of the point. For the faces with `j`
vertices these segments give a homotopy that commutes with the action and ends in a locally constant
map; its image in `|K|/G` contracts the `j`-th open set.

Let moreover `G` be finite and the action on `|K|` free, and let `W` be a real representation of `G`
of the dimension `D`. If there is no `G`-map `|K| → W ∖ 0`, then the category of `|K|/G` is equal to
`D` (`lsCategoryCount_orbitSpace_realization_eq`, `normalizedLSCategory_orbitSpace_realization_eq`).

For the upper bound the action does not have to be free. `nullhomotopic_subtypeVal_image` is the
general statement on open quotient maps that is used.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 5.
-/

noncomputable section

open Set Topology MulAction TauCeti ContinuousMap Module
open scoped unitInterval

open TopComb.AKS (pAct fAct bary)

namespace TopComb.ConfigurationCategory

/-- Let `π : X → B` be an open quotient map to a path connected space and `U ⊆ X` open. If the map
`π` on `U` is homotopic to a locally constant map by a homotopy that is constant on the fibres of
`π`, then the inclusion of `π(U)` into `B` is nullhomotopic. -/
theorem nullhomotopic_subtypeVal_image {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [PathConnectedSpace B] {π : C(X, B)} (hπ : IsOpenQuotientMap π) {U : Set X} (hU : IsOpen U)
    (H : C(I × U, B)) (h0 : ∀ x : U, H (0, x) = π x)
    (h : ∀ t (x y : U), π x = π y → H (t, x) = H (t, y))
    (hc : IsLocallyConstant fun x => H (1, x)) : (subtypeVal (π '' U)).Nullhomotopic := by
  let q : C(U, π '' U) := ⟨fun x => ⟨π x, mem_image_of_mem π x.2⟩, by fun_prop⟩
  have hq : IsOpenQuotientMap q := by
    refine ⟨?_, q.continuous, ?_⟩
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · exact (hπ.isOpenMap.comp hU.isOpenEmbedding_subtypeVal.isOpenMap).subtype_mk _
  have hqI := (IsOpenQuotientMap.id (X := I)).prodMap hq
  have hf : Function.FactorsThrough H (Prod.map id q) := by
    rintro ⟨t, x⟩ ⟨t', y⟩ hxy
    obtain rfl : t = t' := congrArg Prod.fst hxy
    exact h t x y (congrArg Subtype.val (congrArg Prod.snd hxy))
  let F : C(I × π '' U, B) :=
    IsQuotientMap.lift (f := ⟨Prod.map id q, hqI.continuous⟩) hqI.isQuotientMap H hf
  have hF (t : I) (x : U) : F (t, q x) = H (t, x) :=
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ⟨Prod.map id q, hqI.continuous⟩)
      hqI.isQuotientMap H hf) (t, x)
  refine nullhomotopic_of_homotopic_isLocallyConstant
    (g := F.comp ((ContinuousMap.const _ 1).prodMk (.id _))) ⟨⟨F, fun b => ?_, fun b => rfl⟩⟩ ?_
  · obtain ⟨x, rfl⟩ := hq.surjective b
    exact (hF 0 x).trans (h0 x)
  · intro S
    refine hq.isQuotientMap.isOpen_preimage.1 ?_
    have h1 : q ⁻¹' ((F.comp ((ContinuousMap.const _ 1).prodMk (.id _))) ⁻¹' S) =
        (fun x => H (1, x)) ⁻¹' S := by
      ext x
      exact iff_of_eq (congrArg (· ∈ S) (hF 1 x))
    rw [h1]
    exact hc S

variable {V : Type*}

/-- The points whose coordinates in `s` are positive and larger than all other coordinates. -/
def dominatedBy (s : Finset V) : Set (V → ℝ) := {x | ∀ v ∈ s, 0 < x v ∧ ∀ w, w ∉ s → x w < x v}

theorem isOpen_dominatedBy [Finite V] (s : Finset V) : IsOpen (dominatedBy s) := by
  classical
  have := Fintype.ofFinite V
  have h : dominatedBy s = ⋂ v ∈ s, ({x : V → ℝ | 0 < x v} ∩ ⋂ w ∈ sᶜ, {x | x w < x v}) := by
    ext x
    simp [dominatedBy]
  rw [h]
  refine isOpen_biInter_finset fun v _ => IsOpen.inter ?_ (isOpen_biInter_finset fun w _ => ?_)
  · exact isOpen_lt continuous_const (continuous_apply v)
  · exact isOpen_lt (continuous_apply w) (continuous_apply v)

/-- Different sets of vertices of the same size dominate disjoint sets of points. -/
theorem eq_of_mem_dominatedBy {s t : Finset V} (h : s.card = t.card) {x : V → ℝ}
    (hs : x ∈ dominatedBy s) (ht : x ∈ dominatedBy t) : s = t := by
  by_contra hne
  obtain ⟨v, hv, hv'⟩ := Finset.not_subset.1 fun h1 => hne (Finset.eq_of_subset_of_card_le h1 h.ge)
  obtain ⟨w, hw, hw'⟩ := Finset.not_subset.1 fun h1 =>
    hne (Finset.eq_of_subset_of_card_le h1 h.le).symm
  exact lt_asymm ((hs v hv).2 w hw') ((ht w hw).2 v hv')

variable [Fintype V] {K : Set (Finset V)}

theorem subset_supp_of_mem_dominatedBy {s : Finset V} {x : V → ℝ} (hx : x ∈ dominatedBy s) :
    s ⊆ supp x := fun v hv => mem_supp.2 (hx v hv).1.ne'

theorem mem_dominatedBy_supp {x : V → ℝ} (hx : x ∈ Realization K) : x ∈ dominatedBy (supp x) :=
  fun v hv => by
    have h1 : 0 < x v := lt_of_le_of_ne (hx.1 v) (mem_supp.1 hv).symm
    exact ⟨h1, fun w hw => (notMem_supp.1 hw).symm ▸ h1⟩

/-- The segment from a point of `|K|` that is dominated by `s ≠ ∅` to the barycentre of `s` lies in
`|K|`. -/
theorem segment_bary_mem (hdown : ∀ c ∈ K, ∀ c' ⊆ c, c'.Nonempty → c' ∈ K) {s : Finset V}
    (hs : s.Nonempty) {x : V → ℝ} (hx : x ∈ Realization K) (hxs : x ∈ dominatedBy s) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) • x + t • bary s ∈ Realization K := by
  classical
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hc0 (v : V) : 0 ≤ bary s v := by
    unfold bary
    split_ifs
    exacts [inv_nonneg.2 hc.le, le_rfl]
  have hsum : ∑ v, bary s v = 1 := by
    simp only [bary, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hc.ne'
  have h1 : ∑ v, ((1 - t) • x + t • bary s) v = 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum, hx.2.1]
    ring
  refine ⟨fun v => add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (hx.1 v)) (mul_nonneg ht.1 (hc0 v)),
    h1, hdown _ hx.2.2 _ (fun v hv => ?_) (AKS.supp_nonempty_of_sum h1)⟩
  by_contra hvx
  have h2 : v ∉ s := fun h => hvx (subset_supp_of_mem_dominatedBy hxs h)
  refine mem_supp.1 hv ?_
  simp [bary, h2, notMem_supp.1 hvx]

variable {G : Type*} [Group G] [MulAction G V]

omit [Fintype V] in
theorem pAct_mem_dominatedBy {s : Finset V} {x : V → ℝ} (hx : x ∈ dominatedBy s) (g : G) :
    pAct g x ∈ dominatedBy (fAct g s) := fun _ hv =>
  ⟨(hx _ (AKS.mem_fAct.1 hv)).1,
    fun _ hw => (hx _ (AKS.mem_fAct.1 hv)).2 _ fun h => hw (AKS.mem_fAct.2 h)⟩

/-- **The category of the orbit space of a simplicial complex is at most the dimension.** Let a
group `G` act on a finite simplicial complex `K` whose faces have at most `D + 1` vertices, and let
`|K|/G` be path connected. Then `|K|/G` is covered by `D + 1` open sets whose inclusions into
`|K|/G` are nullhomotopic. The action on `|K|` is the affine extension `pAct` of the action on the
vertices. -/
theorem lsCategoryCount_orbitSpace_realization_le [MulAction G (Realization K)]
    (hact : ∀ (g : G) (x : Realization K), ((g • x : Realization K) : V → ℝ) = pAct g x)
    (hdown : ∀ c ∈ K, ∀ c' ⊆ c, c'.Nonempty → c' ∈ K) {D : ℕ} (hD : ∀ c ∈ K, c.card ≤ D + 1)
    [PathConnectedSpace (orbitRel.Quotient G (Realization K))] :
    lsCategoryCount (orbitRel.Quotient G (Realization K)) univ ≤ (D + 1 : ℕ) := by
  have : ContinuousConstSMul G (Realization K) := ⟨fun g => by
    refine continuous_induced_rng.2 ?_
    have h : (Subtype.val ∘ fun x : Realization K => g • x) = fun x => pAct g x.1 :=
      funext fun x => hact g x
    rw [h]
    exact continuous_pi fun v => (continuous_apply _).comp continuous_subtype_val⟩
  let π := orbitProj G (Realization K)
  have hπ : IsOpenQuotientMap π :=
    ⟨orbitProj_surjective, π.continuous, isOpenMap_quotient_mk'_mul⟩
  let U (j : Fin (D + 1)) : Set (Realization K) :=
    {x | ∃ s : Finset V, s.card = j + 1 ∧ x.1 ∈ dominatedBy s}
  have hUo (j) : IsOpen (U j) := by
    have h : U j = ⋃ (s : Finset V) (_ : s.card = j + 1), Subtype.val ⁻¹' dominatedBy s := by
      ext x
      simp [U]
    rw [h]
    exact isOpen_iUnion fun s => isOpen_iUnion fun _ =>
      (isOpen_dominatedBy s).preimage continuous_subtype_val
  refine LSCategoricalCover.lsCategoryCount_le ⟨fun j => ⟨π '' U j, hπ.isOpenMap _ (hUo j)⟩,
    fun b _ => ?_, fun j => ?_⟩
  · obtain ⟨x, rfl⟩ := orbitProj_surjective b
    have h1 := (AKS.supp_nonempty_of_sum x.2.2.1).card_pos
    have h2 := hD _ x.2.2.2
    exact mem_iUnion.2 ⟨⟨(supp x.1).card - 1, by omega⟩, mem_image_of_mem π
      ⟨supp x.1, by simp only; omega, mem_dominatedBy_supp x.2⟩⟩
  choose s hs hxs using fun x : U j => x.2
  have hloc : IsLocallyConstant s := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    filter_upwards [((isOpen_dominatedBy (s x)).preimage
      (continuous_subtype_val.comp continuous_subtype_val)).mem_nhds (hxs x)] with y hy
    exact eq_of_mem_dominatedBy ((hs y).trans (hs x).symm) (hxs y) hy
  have hcont : Continuous fun x => bary (s x) :=
    (hloc.comp bary).continuous
  let H : C(I × U j, Realization K) :=
    ⟨fun z => ⟨(1 - (z.1 : ℝ)) • z.2.1.1 + (z.1 : ℝ) • bary (s z.2),
      segment_bary_mem hdown (Finset.card_pos.1 (by rw [hs]; omega)) z.2.1.2 (hxs z.2) z.1.2⟩,
      by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous fun z : I × U j => bary (s z.2) := hcont.comp continuous_snd
        have h2 : Continuous fun z : I × U j => (z.2.1.1 : V → ℝ) :=
          continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
        have h3 : Continuous fun z : I × U j => (z.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        exact ((continuous_const.sub h3).smul h2).add (h3.smul h1)⟩
  refine nullhomotopic_subtypeVal_image hπ (hUo j) (π.comp H) (fun x => ?_) (fun t x y hxy => ?_) ?_
  · refine congrArg π (Subtype.ext ?_)
    simp [H]
  · obtain ⟨g, hg⟩ := orbitProj_eq_iff.1 hxy
    have hg' : x.1.1 = pAct g y.1.1 := by rw [← hact, hg]
    have h1 : s x = fAct g (s y) := eq_of_mem_dominatedBy
      ((hs x).trans (by rw [AKS.card_fAct, hs])) (hxs x) (hg' ▸ pAct_mem_dominatedBy (hxs y) g)
    refine orbitProj_eq_iff.2 ⟨g, Subtype.ext ?_⟩
    rw [hact]
    change pAct g ((1 - (t : ℝ)) • y.1.1 + (t : ℝ) • bary (s y)) =
      (1 - (t : ℝ)) • x.1.1 + (t : ℝ) • bary (s x)
    rw [hg', h1, AKS.bary_fAct]
    rfl
  · have h1 : IsLocallyConstant fun x => H (1, x) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
      filter_upwards [hloc.eventually_eq x] with y hy
      refine Subtype.ext ?_
      simp [H, hy]
    exact h1.comp π

/-- **The category of the orbit space of a free simplicial complex**, counting open sets. Let a
finite group `G` act on a finite simplicial complex `K` such that the action on `|K|` is free and
`|K|/G` is path connected, and let `W` be a real representation of `G` such that the faces of `K`
have at most `dim W + 1` vertices. If there is no `G`-map `|K| → W ∖ 0`, then the least number of
open sets with nullhomotopic inclusions that cover `|K|/G` is `dim W + 1`. -/
theorem lsCategoryCount_orbitSpace_realization_eq [Finite G] [MulAction G (Realization K)]
    (hact : ∀ (g : G) (x : Realization K), ((g • x : Realization K) : V → ℝ) = pAct g x)
    (hdown : ∀ c ∈ K, ∀ c' ⊆ c, c'.Nonempty → c' ∈ K) (hfree : IsFreeAction G (Realization K))
    [PathConnectedSpace (orbitRel.Quotient G (Realization K))]
    {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] (ρ : Representation ℝ G W) (hD : ∀ c ∈ K, c.card ≤ finrank ℝ W + 1)
    (h : ¬∃ f : C(Realization K, W), (∀ (g : G) x, f (g • x) = ρ g (f x)) ∧ ∀ x, f x ≠ 0) :
    lsCategoryCount (orbitRel.Quotient G (Realization K)) univ = (finrank ℝ W + 1 : ℕ) := by
  have : ContinuousConstSMul G (Realization K) := ⟨fun g => by
    refine continuous_induced_rng.2 ?_
    have h : (Subtype.val ∘ fun x : Realization K => g • x) = fun x => pAct g x.1 :=
      funext fun x => hact g x
    rw [h]
    exact continuous_pi fun v => (continuous_apply _).comp continuous_subtype_val⟩
  exact le_antisymm (lsCategoryCount_orbitSpace_realization_le hact hdown hD)
    (finrank_lt_lsCategoryCount hfree (EquivariantMap.id G _) ρ h)

/-- **The Lusternik–Schnirelmann category of the orbit space of a free simplicial complex** of
dimension at most `dim W` without a `G`-map `|K| → W ∖ 0` is `dim W`. This is part (1) of the
theorem on the category in Section 5 of P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant
topology of configuration spaces*, J. Topology 8 (2015), arXiv:1207.2852, for finite simplicial
complexes. -/
theorem normalizedLSCategory_orbitSpace_realization_eq [Finite G] [MulAction G (Realization K)]
    (hact : ∀ (g : G) (x : Realization K), ((g • x : Realization K) : V → ℝ) = pAct g x)
    (hdown : ∀ c ∈ K, ∀ c' ⊆ c, c'.Nonempty → c' ∈ K) (hfree : IsFreeAction G (Realization K))
    [PathConnectedSpace (orbitRel.Quotient G (Realization K))]
    {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] (ρ : Representation ℝ G W) (hD : ∀ c ∈ K, c.card ≤ finrank ℝ W + 1)
    (h : ¬∃ f : C(Realization K, W), (∀ (g : G) x, f (g • x) = ρ g (f x)) ∧ ∀ x, f x ≠ 0) :
    normalizedLSCategory (orbitRel.Quotient G (Realization K)) = finrank ℝ W := by
  rw [normalizedLSCategory_def,
    lsCategoryCount_orbitSpace_realization_eq hact hdown hfree ρ hD h]
  norm_cast

end TopComb.ConfigurationCategory
