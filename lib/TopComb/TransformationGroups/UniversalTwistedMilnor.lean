module

public import TopComb.TransformationGroups.TwistedJoinBundle

/-!
# Equivariant maps to Milnor's classifying bundle

We use the usual Milnor model for the ordinary universal bundle. A numeration by
principal charts yields a map to this model, and the projection `EG × X → X`
is a `G`-homotopy equivalence for any such total space (tom Dieck I(8.18)(iii)).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb.MilnorJoin

variable {G X B : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace B] [MulAction G X]

/-- The ordinary classifying space `BG`. -/
abbrev Base (G : Type*) [Group G] := orbitRel.Quotient G (MilnorJoin G)

/-- The universal principal bundle `EG → BG`. -/
def proj (G : Type*) [Group G] [TopologicalSpace G] : C(MilnorJoin G, Base G) :=
  ⟨Quotient.mk (orbitRel G _), continuous_quotient_mk'⟩

/-- Equivariant coordinates on positive sets give an equivariant map to `EG`. -/
theorem exists_map_of_numeration {p : X → B} (hc : Continuous p)
    (hi : ∀ (g : G) x, p (g • x) = p x) (π : PartitionOfUnity ℕ B)
    (hσ : ∀ n, ∃ σ : C({x : X // 0 < π n (p x)}, G),
      ∀ (g : G) x (hx : 0 < π n (p (g • x.val))), σ ⟨g • x.val, hx⟩ = g * σ x) :
    ∃ f : C(X, MilnorJoin G), ∀ (g : G) x, f (g • x) = g • f x := by
  choose σ he using hσ
  let f : X → MilnorJoin G := fun x => {
    weight := fun n => π n (p x)
    nonneg := fun n => π.nonneg n _
    finite := π.locallyFinite.point_finite _
    sum := by
      rw [← π.sum_finsupport (mem_univ (p x))]
      exact hasSum_sum_of_ne_finset_zero (fun n hn => not_not.mp
        (fun h => hn ((π.mem_finsupport _).mpr h)))
    label := fun n hx => σ n ⟨x, hx⟩ }
  have hf : Continuous f := continuous
    (fun n => (π n).continuous.comp hc) (fun n => (σ n).continuous)
  refine ⟨⟨f, hf⟩, fun g x => ext (fun n => congrArg (π n) (hi g x)) (fun n hx _ => ?_)⟩
  exact he n g ⟨x, by change 0 < π n (p (g • x)) at hx; rwa [hi] at hx⟩ hx

/-- The rank refinement of any partition subordinate to a cover by principal charts
gives a classifying map. No countability hypothesis on the atlas is needed. -/
theorem exists_map_of_charts {p : X → B} (h : HasEquivariantCharts G p) {ι : Type*}
    (c : ι → BundleChart G p) (he : ∀ i, (c i).IsEquivariant)
    (π : PartitionOfUnity ι B) (hc : ∀ i b, 0 < π i b → b ∈ (c i).base) :
    ∃ f : C(X, MilnorJoin G), ∀ (g : G) x, f (g • x) = g • f x := by
  apply exists_map_of_numeration h.continuous_proj h.proj_smul (rankPartition π)
  intro n
  let D := {x : X // 0 < rankPartition π n (p x)}
  have hex (x : D) := exists_rankFun_ne_zero_of_rankPartition_ne_zero π x.property.ne'
  choose S hS hp using hex
  have hne (x : D) : (S x).Nonempty :=
    ((rankFun_pos_iff π).mp ((rankFun_nonneg π _ _).lt_of_ne (hp x).symm)).1
  let i (x : D) := (hne x).choose
  have hi (x : D) : p x.val ∈ (c (i x)).base :=
    hc _ _ (pos_of_rankFun_ne_zero π (hp x) (hne x).choose_spec)
  have hi' (x y : D) (hy : rankFun π (S x) (p y.val) ≠ 0) : i x = i y := by
    have hh : S x = S y := eq_of_card_eq_of_rankSet π ((hS x).trans (hS y).symm)
      ⟨p y.val, support_rankFun_subset π _ hy, support_rankFun_subset π _ (hp y)⟩
    unfold i
    congr 1
    rw [hh]
  let K : D → G := fun x => (c (i x)).groupCoord x.val
  refine ⟨⟨K, continuous_of_forall_isOpen fun x => ?_⟩, fun g x hx => ?_⟩
  · let W := {y : D | rankFun π (S x) (p y.val) ≠ 0}
    have hv : Continuous fun y : D => rankFun π (S x) (p y.val) :=
      (rankFun π (S x)).continuous.comp (h.continuous_proj.comp continuous_subtype_val)
    refine ⟨W, isOpen_ne_fun hv continuous_const, hp x, ?_⟩
    have hw (y : W) : p y.val.val ∈ (c (i x)).base := by
      rw [hi' x y.val y.2]
      exact hi _
    exact ((c (i x)).continuousOn_groupCoord.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) hw).congr fun y => by
        change (c (i x)).groupCoord y.val.val = (c (i y.val)).groupCoord y.val.val
        rw [hi' x y.val y.2]
  · let y : D := ⟨g • x.val, hx⟩
    have hy : rankFun π (S x) (p y.val) ≠ 0 := by
      change rankFun π (S x) (p (g • x.val)) ≠ 0
      rw [h.proj_smul]
      exact hp x
    change (c (i y)).groupCoord (g • x.val) = g * (c (i x)).groupCoord x.val
    rw [← hi' x y hy]
    generalize hd : i x = j
    have hj := hi x
    rw [hd] at hj
    generalize x.val = z at hj ⊢
    obtain ⟨⟨k, u⟩, rfl⟩ := (c j).exists_apply_eq z hj
    rw [← he j]
    simp [BundleChart.groupCoord, (c j).inv_apply, (c j).proj_apply]

/-- In particular, a bundle over a paracompact Hausdorff base admits a map to `EG`. -/
theorem exists_map [T2Space B] [ParacompactSpace B] {p : X → B}
    (h : HasEquivariantCharts G p) :
    ∃ f : C(X, MilnorJoin G), ∀ (g : G) x, f (g • x) = g • f x := by
  choose c he hc using h.exists_chart
  obtain ⟨π, hπ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun b => (c b).base) (fun b => (c b).isOpen_base)
    (fun b _ => mem_iUnion.mpr ⟨b, hc b⟩)
  exact exists_map_of_charts h c he π (fun i b hb => hπ i (subset_closure hb.ne'))

/-- Tom Dieck I(8.18)(iii). A map to `EG` gives an equivariant section of the projection.
The section is an equivariant homotopy inverse, using uniqueness of maps to the join. -/
theorem projection_equiv (f : C(X, MilnorJoin G)) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ s : C(X, MilnorJoin G × X), (∀ (g : G) x, s (g • x) = g • s x) ∧
      ContinuousMap.snd.comp s = ContinuousMap.id X ∧
      (s.comp ContinuousMap.snd).HomotopicWith (ContinuousMap.id (MilnorJoin G × X))
        (fun p => ∀ (g : G) x, p (g • x) = g • p x) := by
  let s : C(X, MilnorJoin G × X) := ⟨fun x => (f x, x), f.continuous.prodMk continuous_id⟩
  refine ⟨s, fun g x => Prod.ext (hf g x) rfl, rfl, ?_⟩
  obtain ⟨H⟩ := equivariant_homotopy (f := f.comp ContinuousMap.snd)
    (g := (ContinuousMap.fst : C(MilnorJoin G × X, _))) (fun g x => hf g x.2) (fun _ _ => rfl)
  exact ⟨⟨⟨⟨fun z => (H z, z.2.2), H.continuous.prodMk (continuous_snd.comp continuous_snd)⟩,
    fun x => Prod.ext (H.toHomotopy.map_zero_left x) rfl,
    fun x => Prod.ext (H.toHomotopy.map_one_left x) rfl⟩,
    fun t g x => Prod.ext (H.prop' t g x) rfl⟩⟩

end TopComb.MilnorJoin
