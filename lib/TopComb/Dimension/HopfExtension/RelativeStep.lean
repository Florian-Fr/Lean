module

public import TopComb.Dimension.HopfExtension.RelativeCochains
public import TopComb.Nerve.PartitionNerve

@[expose] public section

/-!
# The obstruction step relative to a subcomplex

Maps on skeleta of a simplicial complex are described as in `TopComb.Cech.NerveMaps.SkeletonMaps`,
by functions on the finitely supported probability weights on the vertices.

* `HopfExtension.exists_relative_step`: the obstruction step without a change on a subcomplex on
  which the map is already defined, if the cochain vanishes there;
* `HopfExtension.exists_finer_relative_step`: for the nerve of a covering of a space `F` and the
  faces that meet `A`, a map on the `(m + 2)`-skeleton extends, on a finer covering, to the
  `(m + 3)`-skeleton after a change on the `(m + 2)`-simplices that do not meet `A`, if
  `Ȟᵐ⁺³(F, A)` vanishes with coefficients in the group of the obstruction;
* `HopfExtension.continuous_comp_partitionWeights`: a map on a skeleton of a complex that contains
  the supports of a partition of unity gives a map on the space.
-/

noncomputable section

open Convexity Finset Topology
open TopComb.TopObstruction TopComb.NerveMaps TopComb.AlexanderSpanier

namespace TopComb.HopfExtension

section Weights

variable {V : Type*} [LinearOrder V]

/-- Weights supported in `s` are determined by coordinates on the simplex of `s`. -/
theorem exists_map_orderEmb_eq (w : StdSimplex ℝ V) {s : Finset V} (h : w.weights.support ⊆ s) :
    ∃ p : ObSimplex s.card, p.map (s.orderEmbOfFin rfl) = w := by
  refine (StdSimplex.mem_range_map_iff _ _).2 fun x hx => ?_
  rw [show Set.range (s.orderEmbOfFin rfl) = s from range_orderEmbOfFin _ rfl] at hx
  by_contra h0
  exact hx (h (Finsupp.mem_support_iff.2 h0))

theorem image_orderEmb (s : Finset V) : Finset.univ.image (s.orderEmbOfFin rfl) = s := by
  simp

theorem isTuple_orderEmb {K : AbstractSimplicialComplex V} {s : Finset V} (hs : s ∈ K) :
    IsTuple K (s.orderEmbOfFin rfl) :=
  ⟨(s.orderEmbOfFin rfl).strictMono, by rwa [image_orderEmb]⟩

theorem support_map_subset {k : ℕ} (a : Fin k → V) (p : ObSimplex k) :
    (p.map a).weights.support ⊆ Finset.univ.image a := by
  rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i => p.nonneg i)]
  exact image_subset_image (subset_univ _)

theorem card_support_map_le {k : ℕ} (a : Fin k → V) (p : ObSimplex k) :
    (p.map a).weights.support.card ≤ p.weights.support.card := by
  rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i => p.nonneg i)]
  exact card_image_le

omit [LinearOrder V] in
theorem mem_of_support_subset {L : PreAbstractSimplicialComplex V} {s : Finset V} (hs : s ∈ L)
    {w : StdSimplex ℝ V} (h : w.weights.support ⊆ s) : w.weights.support ∈ L :=
  (L.isRelLowerSet_faces hs).2 h w.support_weights_nonempty

end Weights

section Step

variable {V : Type*} [LinearOrder V] {Y : Type} [TopologicalSpace Y] {n : ℕ} {B : Type}
  [AddCommGroup B] {K : AbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex V}
  {f : StdSimplex ℝ V → Y}

/-- **The relative obstruction step.** Let `f` be a map on the `(n + 2)`-skeleton of `K` that is
also defined on the `(n + 3)`-simplices of the subcomplex `L`, and let `z` be a cochain on the
`(n + 2)`-simplices with `δz = -o(f)` for the obstruction cocycle `o(f)` that vanishes on `L`. Then
there is a map on the `(n + 3)`-skeleton of `K` that agrees with `f` on `L`. -/
theorem exists_relative_step [PathConnectedSpace Y] (c : BoundaryClass Y n B)
    (hf : IsLayerMap K (n + 3) f)
    (hfL : ∀ a : Fin (n + 4) → V, StrictMono a → Finset.univ.image a ∈ L →
      Continuous fun p : ObSimplex (n + 4) => f (p.map a))
    (z : (Fin (n + 3) → V) → B) (hzL : ∀ a, Finset.univ.image a ∈ L → z a = 0)
    (hz : ∀ a : Fin (n + 4) → V, ∀ ha : IsTuple K a, c.toFun (hf.restrict ha) +
      ∑ j : Fin (n + 4), (-1 : ℤ) ^ j.val • z (a ∘ j.succAbove) = 0) :
    ∃ f' : StdSimplex ℝ V → Y, IsLayerMap K (n + 4) f' ∧
      ∀ w : StdSimplex ℝ V, w.weights.support ∈ L → w.weights.support.card ≤ n + 4 →
        w.weights.support ∈ K → f' w = f w := by
  classical
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  -- change the map on the `(n + 2)`-simplices outside `L`
  have h1 (a : Fin (n + 3) → V) (ha : IsTuple K a) : ∃ v : C(ObSimplex (n + 3), Y),
      Layer.Change c.toFun (hf.face ha) v (z a) ∧
        (∀ p : ObSimplex (n + 3), p.weights.support.card ≤ n + 2 → v p = hf.face ha p) ∧
        (Finset.univ.image a ∈ L → v = hf.face ha) := by
    by_cases hL : Finset.univ.image a ∈ L
    · refine ⟨hf.face ha, ⟨(hf.face ha).comp (Layer.fold (n + 2)), ?_, fun p => ?_,
        fun _ _ => rfl⟩, fun _ _ => rfl, fun _ => rfl⟩
      · rw [hzL a hL, c.fold_eq_zero]
      · exact congrArg (hf.face ha) (Layer.fold_facet p)
    · obtain ⟨v, hv, hv'⟩ :=
        Layer.exists_change c.toFun c.surjective c.eq_of_homotopic (hf.face ha) (z a)
      exact ⟨v, hv, hv', fun h => (hL h).elim⟩
  let v (a : Fin (n + 3) → V) : C(ObSimplex (n + 3), Y) :=
    if ha : IsTuple K a then (h1 a ha).choose else .const _ y
  have hv (a) (ha : IsTuple K a) : v a = (h1 a ha).choose := dite_eq_left ha
  obtain ⟨g, hg, hgl, hgt⟩ := exists_extension (hf.mono_left (Nat.le_succ (n + 2))) v
    fun a ha p hp => by rw [hv a ha]; exact (h1 a ha).choose_spec.2.1 p hp
  have hch (a) (ha : IsTuple K a) : Layer.Change c.toFun (hf.face ha) (hg.face ha) (z a) := by
    have : hg.face ha = v a := ContinuousMap.ext fun p => hgt a ha p
    rw [this, hv a ha]
    exact (h1 a ha).choose_spec.1
  -- the map is not changed on `L`
  have hgL (w : StdSimplex ℝ V) (hw : w.weights.support ∈ L) (hwK : w.weights.support ∈ K)
      (hc : w.weights.support.card ≤ n + 3) : g w = f w := by
    rcases Nat.lt_or_ge w.weights.support.card (n + 3) with h | h
    · exact hgl w (Nat.le_of_lt_succ h)
    · have hcard : w.weights.support.card = n + 3 := le_antisymm hc h
      obtain ⟨a, ha, hai, p, hp⟩ : ∃ a : Fin (n + 3) → V, IsTuple K a ∧
          Finset.univ.image a ∈ L ∧ ∃ p : ObSimplex (n + 3), p.map a = w := by
        rw [← hcard]
        exact ⟨_, isTuple_orderEmb hwK, by rwa [image_orderEmb],
          exists_map_orderEmb_eq w subset_rfl⟩
      rw [← hp, hgt a ha p, hv a ha, (h1 a ha).choose_spec.2.2 hai]
      rfl
  -- the boundary maps are null-homotopic
  have hnull (a : Fin (n + 4) → V) (ha : IsTuple K a) : (hg.restrict ha).Nullhomotopic := by
    refine (c.eq_zero_iff _).1 ?_
    have hd := Layer.difference (c := c.toFun) c.sum_eq_zero c.fold_eq_zero (hf.restrict ha)
      (hg.restrict ha) (fun p hp => hgl _ ((card_support_map_le _ _).trans (Nat.le_of_lt_succ hp)))
      (fun j => z (a ∘ j.succAbove)) fun j => by
        rw [hf.restrict_comp_facet ha j (ha.succAbove j),
          hg.restrict_comp_facet ha j (ha.succAbove j)]
        exact hch _ _
    rw [← hz a ha, ← hd]
    abel
  have h2 (a : Fin (n + 4) → V) (ha : IsTuple K a) : ∃ v : C(ObSimplex (n + 4), Y),
      (∀ p : ObSimplex (n + 4), p.weights.support.card ≤ n + 3 → v p = g (p.map a)) ∧
        (Finset.univ.image a ∈ L → ∀ p, v p = f (p.map a)) := by
    by_cases hL : Finset.univ.image a ∈ L
    · refine ⟨⟨_, hfL a ha.1 hL⟩, fun p hp => (hgL _ ?_ ?_ ?_).symm, fun _ _ => rfl⟩
      · exact mem_of_support_subset hL (support_map_subset a p)
      · exact mem_of_support_subset ha.2 (support_map_subset a p)
      · exact (card_support_map_le _ _).trans hp
    · obtain ⟨v, hv⟩ := extend_rim (hnull a ha)
      exact ⟨v, fun p hp => hv ⟨p, hp⟩, fun h => (hL h).elim⟩
  let w (a : Fin (n + 4) → V) : C(ObSimplex (n + 4), Y) :=
    if ha : IsTuple K a then (h2 a ha).choose else .const _ y
  have hw (a) (ha : IsTuple K a) : w a = (h2 a ha).choose := dite_eq_left ha
  obtain ⟨g', hg', hgl', hgt'⟩ := exists_extension hg w fun a ha p hp => by
    rw [hw a ha]
    exact (h2 a ha).choose_spec.1 p hp
  refine ⟨g', hg', fun x hx hc hxK => ?_⟩
  rcases Nat.lt_or_ge x.weights.support.card (n + 4) with h | h
  · exact (hgl' x (Nat.le_of_lt_succ h)).trans (hgL x hx hxK (Nat.le_of_lt_succ h))
  · have hcard : x.weights.support.card = n + 4 := le_antisymm hc h
    obtain ⟨a, ha, hai, p, hp⟩ : ∃ a : Fin (n + 4) → V, IsTuple K a ∧
        Finset.univ.image a ∈ L ∧ ∃ p : ObSimplex (n + 4), p.map a = x := by
      rw [← hcard]
      exact ⟨_, isTuple_orderEmb hxK, by rwa [image_orderEmb],
        exists_map_orderEmb_eq x subset_rfl⟩
    rw [← hp, hgt' a ha p, hw a ha, (h2 a ha).choose_spec.2 hai]

end Step

section Finer

universe u

variable {F : Type u} [TopologicalSpace F] [LinearOrder F] {A : Set F} {Y : Type}
  [TopologicalSpace Y] {m : ℕ} {B : Type} [AddCommGroup B]

/-- **The relative obstruction step on a finer covering.** Let `f` be a map on the
`(m + 2)`-skeleton of the nerve of `u` that is also defined on the simplices whose intersection
meets `A`. If `Ȟᵐ⁺³(F, A)` vanishes with coefficients in the group `B` of the obstruction, then
there are a finer covering and a map on the `(m + 3)`-skeleton of its nerve that agrees with `f` on
the simplices whose intersection meets `A`. -/
theorem exists_finer_relative_step [PathConnectedSpace Y] (c : BoundaryClass Y m B)
    (hB : RelVanishes A B (m + 3)) (u : PointCovering F) {f : StdSimplex ℝ F → Y}
    (hf : IsLayerMap u.nerve (m + 3) f)
    (hfA : ∀ a : Fin (m + 4) → F, StrictMono a → Finset.univ.image a ∈ subnerve u A →
      Continuous fun p : ObSimplex (m + 4) => f (p.map a)) :
    ∃ u', u ≤ u' ∧ ∃ f' : StdSimplex ℝ F → Y, IsLayerMap u'.nerve (m + 4) f' ∧
      ∀ w : StdSimplex ℝ F, w.weights.support ∈ subnerve u' A →
        w.weights.support.card ≤ m + 4 → f' w = f w := by
  classical
  let o (a : Fin (m + 4) → F) : B := if ha : IsTuple u.nerve a then c.toFun (hf.restrict ha) else 0
  have ho (a) (ha : IsTuple u.nerve a) : o a = c.toFun (hf.restrict ha) := dite_eq_left ha
  obtain ⟨u', hu, b, hb, hbA⟩ := hB u o (fun a ha => by
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (hf.sum_obstruction_eq_zero c ha)
    rw [ho _ (ha.succAbove j)]) fun a ha => by
      by_cases hK : IsTuple u.nerve a
      · rw [ho a hK]
        refine (c.eq_zero_iff _).2 ?_
        let g : C(ObSimplex (m + 4), Y) := ⟨_, hfA a hK.1 ha⟩
        exact ((id_nullhomotopic _).comp_right g).comp_left
          (⟨Subtype.val, continuous_subtype_val⟩ : C(Rim (m + 3), ObSimplex (m + 4)))
      · exact dite_eq_right hK
  obtain ⟨f', hf', h⟩ := exists_relative_step (L := subnerve u' A) c
    (hf.mono (PointCovering.nerve_anti hu))
    (fun a ha hL => hfA a ha (subnerve_anti hu A hL)) (fun a => -b a)
    (fun a ha => by rw [hbA a ha, neg_zero]) fun a ha => by
      have h := (hb a ha).trans (ho a (ha.anti hu))
      rw [coboundary] at h
      simp only [smul_neg, sum_neg_distrib]
      exact add_neg_eq_zero.2 h.symm
  exact ⟨u', hu, f', hf', fun w hw hc => h w hw hc (subnerve_le u' A hw)⟩

end Finer

section Partition

variable {X V : Type*} [TopologicalSpace X]

/-- The weights on the indices given by a partition of unity. -/
def partitionWeights (ρ : PartitionOfUnity V X) (x : X) : StdSimplex ℝ V where
  weights := (Nerve.partitionNerveMap ρ x).1
  nonneg i := AbstractSimplicialComplex.Realization.nonneg _ (Nerve.partitionNerveMap ρ x) i
  total := AbstractSimplicialComplex.Realization.sum_eq_one _ (Nerve.partitionNerveMap ρ x)

@[simp]
theorem partitionWeights_apply (ρ : PartitionOfUnity V X) (x : X) (i : V) :
    (partitionWeights ρ x).weights i = ρ i x := rfl

theorem support_partitionWeights (ρ : PartitionOfUnity V X) (x : X) :
    (partitionWeights ρ x).weights.support = ρ.finsupport x :=
  Nerve.support_partitionNerveMap ρ x

/-- The points at which only the members with index in `s` are nonzero form a closed set. -/
theorem isClosed_finsupport_subset (ρ : PartitionOfUnity V X) (s : Finset V) :
    IsClosed {x | ρ.finsupport x ⊆ s} := by
  have : {x | ρ.finsupport x ⊆ s} = ⋂ i ∈ (sᶜ : Set V), {x | ρ i x = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, mem_coe]
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · by_contra h0
      exact hi (h ((ρ.mem_finsupport x).2 h0))
    · by_contra h0
      exact ((ρ.mem_finsupport x).1 hi) (h i h0)
  rw [this]
  exact isClosed_biInter fun i _ => isClosed_eq (ρ i).continuous continuous_const

variable [LinearOrder V] {Y : Type*} [TopologicalSpace Y] {K : AbstractSimplicialComplex V} {k : ℕ}
  {f : StdSimplex ℝ V → Y}

/-- **Coordinates on a simplex.** On the closed set of the points at which only the members with
index in `s` are nonzero, the barycentric map of `ρ` is a continuous map to the simplex of `s`. -/
theorem exists_partitionCoordinates (ρ : PartitionOfUnity V X) (s : Finset V) (hs : s.card = k) :
    ∃ q : C({x | ρ.finsupport x ⊆ s}, ObSimplex k),
      ∀ x, (q x).map (s.orderEmbOfFin hs) = partitionWeights ρ x.1 := by
  subst hs
  have h (x : {x | ρ.finsupport x ⊆ s}) := exists_map_orderEmb_eq (partitionWeights ρ x.1) (s := s)
    (by rw [support_partitionWeights]; exact x.2)
  choose q hq using h
  refine ⟨⟨q, ?_⟩, hq⟩
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin s.card)).continuous_iff]
  refine continuous_pi fun j => ?_
  refine ((ρ (s.orderEmbOfFin rfl j)).continuous.comp continuous_subtype_val).congr fun x => ?_
  change ρ (s.orderEmbOfFin rfl j) x.1 = (q x).weights j
  rw [← partitionWeights_apply, ← hq x, StdSimplex.weights_map]
  exact Finsupp.mapDomain_apply_of_injective (s.orderEmbOfFin rfl).injective _ _

/-- **Maps on skeleta and partitions of unity.** If the supports of a partition of unity `ρ` are
faces of `K` with at most `k` vertices, then a map on the faces of `K` with at most `k` vertices
composed with the barycentric map of `ρ` is continuous. -/
theorem continuous_comp_partitionWeights (hf : IsLayerMap K k f) (ρ : PartitionOfUnity V X)
    (hK : ∀ x, ρ.finsupport x ∈ K) (hk : ∀ x, (ρ.finsupport x).card ≤ k) :
    Continuous fun x => f (partitionWeights ρ x) := by
  classical
  let C (s : Finset V) : Set X := {x | ρ.finsupport x ⊆ s}
  have hC (s : Finset V) : IsClosed (C s) := isClosed_finsupport_subset ρ s
  -- continuity on the closed sets
  have hon (s : Finset V) (hs : s ∈ K) (hsk : s.card ≤ k) :
      ContinuousOn (fun x => f (partitionWeights ρ x)) (C s) := by
    rw [continuousOn_iff_continuous_domRestrict]
    obtain ⟨q, hq⟩ := exists_partitionCoordinates ρ s rfl
    exact ((hf _ hsk _ (isTuple_orderEmb hs)).comp q.continuous).congr
      fun x => congrArg f (hq x)
  refine continuous_iff_continuousAt.2 fun x => ?_
  let T := ρ.fintsupport x
  let S := {s : Finset V // s ⊆ T ∧ s ∈ K ∧ s.card ≤ k}
  have : Finite S := Set.Finite.to_subtype (s := {s | s ⊆ T ∧ s ∈ K ∧ s.card ≤ k})
    (T.powerset.finite_toSet.subset fun s hs => mem_coe.2 (mem_powerset.2 hs.1))
  have hun : ContinuousOn (fun x => f (partitionWeights ρ x)) (⋃ s : S, C s.1) :=
    (locallyFinite_of_finite fun s : S => C s.1).continuousOn_iUnion (fun s => hC s.1)
      fun s => hon s.1 s.2.2.1 s.2.2.2
  refine hun.continuousAt (Filter.mem_of_superset (ρ.eventually_finsupport_subset x) fun y hy => ?_)
  exact Set.mem_iUnion.2 ⟨⟨_, hy, hK y, hk y⟩, Finset.Subset.refl _⟩

end Partition

end TopComb.HopfExtension
