module

public import TopComb.MetricGluing.Family
public import TopComb.MetricGluing.MetricQuotient

/-!
# Disjoint unions with infinite distances

The disjoint union `DisjointUnion X` of a family of extended metric spaces `X i` carries the
extended metric that is the given one on each `X i`, and `∞` for points of different spaces. Its
topology is the topology of the disjoint union (`DisjointUnion.homeomorph`). It is a length space if
and only if all `X i` are (`DisjointUnion.isLengthSpace_iff`).

Mathlib's distance `Metric.Sigma.dist` on a disjoint union of metric spaces has finite distances
between different spaces and is not intrinsic; therefore `DisjointUnion` is a type of its own.

To glue spaces `X i` along a relation `r` means to form `MetricQuotient r` for a relation on their
disjoint union. If the relation identifies the points with the same image under a family of maps
`f i : X i → Y`, then its gluing distance is the family distance of the maps
(`gluingEDist_eq_familyEDist`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Definition 3.1.15.
-/

@[expose] public section

open Set TauCeti Metric TopComb.LengthStructures
open scoped ENNReal Topology

namespace TopComb.MetricGluing

/-- The **disjoint union** of a family of extended metric spaces, with distance `∞` between points
of different spaces. -/
def DisjointUnion {ι : Type*} (X : ι → Type*) : Type _ := Σ i, X i

namespace DisjointUnion

variable {ι : Type*} {X : ι → Type*}

/-- The inclusion of `X i` in the disjoint union. -/
def mk (i : ι) (x : X i) : DisjointUnion X := ⟨i, x⟩

/-- The index of the space that contains the point. -/
def index (p : DisjointUnion X) : ι := p.1

@[simp]
theorem index_mk (i : ι) (x : X i) : index (mk i x) = i := rfl

@[elab_as_elim, induction_eliminator]
theorem ind {P : DisjointUnion X → Prop} (h : ∀ i x, P (mk i x)) (p : DisjointUnion X) : P p :=
  h p.1 p.2

theorem mk_injective (i : ι) : Function.Injective (mk (X := X) i) := sigma_mk_injective

section Pseudo

variable [∀ i, PseudoEMetricSpace (X i)]

open scoped Classical in
noncomputable instance instPseudoEMetricSpace : PseudoEMetricSpace (DisjointUnion X) where
  edist p q := if h : p.1 = q.1 then edist (h ▸ p.2) q.2 else ∞
  edist_self p := by simp
  edist_comm p q := by
    obtain ⟨i, x⟩ := p
    obtain ⟨j, y⟩ := q
    by_cases h : i = j
    · subst h
      simp [edist_comm]
    · simp [h, Ne.symm h]
  edist_triangle p q s := by
    obtain ⟨i, x⟩ := p
    obtain ⟨j, y⟩ := q
    obtain ⟨k, z⟩ := s
    by_cases h : i = j
    · subst h
      by_cases h' : i = k
      · subst h'
        simpa using edist_triangle x y z
      · simp [h']
    · simp [h]

@[simp]
theorem edist_mk (i : ι) (x y : X i) : edist (mk i x) (mk i y) = edist x y :=
  dite_eq_left rfl

theorem edist_mk_of_ne {i j : ι} (h : i ≠ j) (x : X i) (y : X j) : edist (mk i x) (mk j y) = ∞ :=
  dite_eq_right h

theorem isometry_mk (i : ι) : Isometry (mk (X := X) i) := edist_mk i

theorem index_eq_of_edist_ne_top {p q : DisjointUnion X} (h : edist p q ≠ ∞) :
    index p = index q := by
  by_contra hne
  exact h (dite_eq_right hne)

/-- The spaces `X i` are open in the disjoint union. -/
theorem isOpen_range_mk (i : ι) : IsOpen (range (mk (X := X) i)) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, rfl⟩
  refine Filter.mem_of_superset (eball_mem_nhds _ ENNReal.zero_lt_top) fun q hq => ?_
  induction q with | _ j y => ?_
  obtain rfl : j = i := index_eq_of_edist_ne_top (mem_eball.1 hq).ne
  exact ⟨y, rfl⟩

theorem isOpenEmbedding_mk (i : ι) : Topology.IsOpenEmbedding (mk (X := X) i) where
  toIsInducing := (isometry_mk i).isUniformInducing.isInducing
  injective := mk_injective i
  isOpen_range := isOpen_range_mk i

/-- **The topology of the disjoint union** is the usual one. -/
def homeomorph : DisjointUnion X ≃ₜ Σ i, X i where
  toEquiv := Equiv.refl _
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    induction p with | _ i x => ?_
    let e : DisjointUnion X → Σ i, X i := id
    have h : ContinuousAt (e ∘ mk i) x := (continuous_sigmaMk (σ := X) (i := i)).continuousAt
    exact (isOpenEmbedding_mk i).continuousAt_iff.1 h
  continuous_invFun := continuous_sigma fun i => (isometry_mk i).continuous

/-- A map from the disjoint union is `1`-Lipschitz if and only if its restrictions to the spaces
`X i` are. -/
theorem lipschitzWith_one_iff {Y : Type*} [PseudoEMetricSpace Y] {f : DisjointUnion X → Y} :
    LipschitzWith 1 f ↔ ∀ i, LipschitzWith 1 (f ∘ mk i) := by
  constructor
  · intro h i
    simpa using h.comp (isometry_mk i).lipschitzWith
  · intro h p q
    induction p with | _ i x => ?_
    induction q with | _ j y => ?_
    by_cases hij : i = j
    · subst hij
      simpa using h i x y
    · simp [edist_mk_of_ne hij]

/-- A curve in the disjoint union stays in one of the spaces. -/
theorem exists_isCurveJoining_mk {γ : ℝ → DisjointUnion X} {i j : ι} {x : X i} {y : X j}
    (hγ : IsCurveJoining γ (mk i x) (mk j y)) :
    ∃ (h : i = j) (δ : ℝ → X j), IsCurveJoining δ (h ▸ x) y ∧ EqOn (mk j ∘ δ) γ (Icc 0 1) := by
  have hij : i = j := index_eq_of_edist_ne_top (p := mk i x) (q := mk j y) <| by
    have h := edist_ne_top_of_isPreconnected (isPreconnected_Icc.image γ hγ.continuousOn)
      (mem_image_of_mem γ (left_mem_Icc.2 zero_le_one))
      (mem_image_of_mem γ (right_mem_Icc.2 zero_le_one))
    rwa [hγ.source, hγ.target] at h
  subst hij
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ range (mk (X := X) i) := by
    have h := mapsTo_finiteComponent isPreconnected_Icc hγ.continuousOn
      (left_mem_Icc.2 zero_le_one) ht
    rw [hγ.source, mem_finiteComponent] at h
    generalize γ t = q at h ⊢
    induction q with | _ j y => ?_
    obtain rfl : i = j := index_eq_of_edist_ne_top h
    exact ⟨y, rfl⟩
  classical
  refine ⟨rfl, fun t => if ht : t ∈ Icc (0 : ℝ) 1 then (hmem t ht).choose else x, ?_⟩
  have he : EqOn (mk i ∘ fun t => if ht : t ∈ Icc (0 : ℝ) 1 then (hmem t ht).choose else x) γ
      (Icc 0 1) := fun t ht => by
    simp only [Function.comp_apply, dite_eq_left ht]
    exact (hmem t ht).choose_spec
  refine ⟨⟨?_, ?_, ?_⟩, he⟩
  · exact (isometry_mk i).isUniformInducing.isInducing.continuousOn_iff.2 (hγ.continuousOn.congr he)
  · exact mk_injective i ((he (left_mem_Icc.2 zero_le_one)).trans hγ.source)
  · exact mk_injective i ((he (right_mem_Icc.2 zero_le_one)).trans hγ.target)

/-- **Disjoint unions of length spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Definition 3.1.15): the disjoint union is a length space if and only if all spaces
are length spaces. -/
theorem isLengthSpace_iff : IsLengthSpace (DisjointUnion X) ↔ ∀ i, IsLengthSpace (X i) := by
  constructor
  · intro _ i
    refine IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc => ?_
    obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt ((edist_mk i x y).trans_lt hc)
    obtain ⟨h, δ, hδ, he⟩ := exists_isCurveJoining_mk hγ
    refine ⟨δ, hδ, ?_⟩
    rw [← eVariationOn_comp_isometry (isometry_mk i)]
    exact (eVariationOn.eq_of_eqOn he).trans_lt hlen
  · intro _
    refine IsLengthSpace.of_exists_eVariationOn_lt fun p q c hc => ?_
    induction p with | _ i x => ?_
    induction q with | _ j y => ?_
    obtain rfl : i = j := index_eq_of_edist_ne_top (hc.trans_le le_top).ne
    rw [edist_mk] at hc
    obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt hc
    exact ⟨mk i ∘ γ, isCurveJoining_comp (isometry_mk i).continuous hγ,
      (eVariationOn_comp_isometry (isometry_mk i) γ _).trans_lt hlen⟩

instance instIsLengthSpace [∀ i, IsLengthSpace (X i)] : IsLengthSpace (DisjointUnion X) :=
  isLengthSpace_iff.2 inferInstance

instance instIsStrictlyIntrinsic [∀ i, IsStrictlyIntrinsic (X i)] :
    IsStrictlyIntrinsic (DisjointUnion X) := by
  refine ⟨fun p q h => ?_⟩
  induction p with | _ i x => ?_
  induction q with | _ j y => ?_
  obtain rfl : i = j := index_eq_of_edist_ne_top h
  rw [edist_mk] at h
  obtain ⟨γ, hγ, hlen⟩ := IsStrictlyIntrinsic.exists_eVariationOn_eq x y h
  exact ⟨mk i ∘ γ, isCurveJoining_comp (isometry_mk i).continuous hγ, by
    rw [eVariationOn_comp_isometry (isometry_mk i), hlen, edist_mk]⟩

/-- The disjoint union of complete spaces is complete. -/
instance instCompleteSpace [∀ i, CompleteSpace (X i)] : CompleteSpace (DisjointUnion X) := by
  refine completeSpace_iff_finiteComponent.2 fun p => ?_
  induction p with | _ i x => ?_
  have h : finiteComponent (mk i x) = mk (X := X) i '' finiteComponent x := by
    ext q
    induction q with | _ j y => ?_
    rw [mem_finiteComponent]
    constructor
    · intro h
      obtain rfl : i = j := index_eq_of_edist_ne_top h
      exact mem_image_of_mem _ (mem_finiteComponent.2 (by rwa [edist_mk] at h))
    · rintro ⟨y', hy', h⟩
      rw [← h, edist_mk]
      exact mem_finiteComponent.1 hy'
  rw [h, completeSpace_coe_iff_isComplete]
  exact ((isometry_mk i).isUniformInducing.isComplete_iff).2
    (completeSpace_coe_iff_isComplete.1 inferInstance)

instance [Finite ι] [∀ i, CompactSpace (X i)] : CompactSpace (DisjointUnion X) :=
  homeomorph.symm.compactSpace

end Pseudo

noncomputable instance instEMetricSpace [∀ i, EMetricSpace (X i)] :
    EMetricSpace (DisjointUnion X) where
  eq_of_edist_eq_zero {p q} h := by
    induction p with | _ i x => ?_
    induction q with | _ j y => ?_
    obtain rfl : i = j := index_eq_of_edist_ne_top (p := mk i x) (q := mk j y) (by simp [h])
    rw [edist_mk, edist_eq_zero] at h
    rw [h]

end DisjointUnion

/-! ### Gluing a disjoint union, and the family distance -/

/-- **The two descriptions of gluing agree.** Let `f i : X i → Y` be maps from pseudo extended
metric spaces to a set `Y`, and glue in the disjoint union of the `X i` the points with the same
image in `Y`. The gluing distance is the largest semi-metric on `Y` such that the maps `f i` do not
increase distances. -/
theorem gluingEDist_eq_familyEDist {ι Y : Type*} {X : ι → Type*} [∀ i, PseudoEMetricSpace (X i)]
    (f : ∀ i, X i → Y) (p q : DisjointUnion X) :
    gluingEDist (fun p q : DisjointUnion X => f p.1 p.2 = f q.1 q.2) p q =
      familyEDist f (f p.1 p.2) (f q.1 q.2) := by
  classical
  refine le_antisymm ?_ ?_
  · -- The gluing distance is a semi-metric on `Y`, with value `∞` outside the images.
    let r : DisjointUnion X → DisjointUnion X → Prop := fun p q => f p.1 p.2 = f q.1 q.2
    let F : DisjointUnion X → Y := fun p => f p.1 p.2
    let d : Y → Y → ℝ≥0∞ := fun y y' => if y = y' then 0 else
      ⨅ (p : DisjointUnion X) (q : DisjointUnion X) (_ : F p = y) (_ : F q = y'), gluingEDist r p q
    have hcongr (p p' q q' : DisjointUnion X) (h : F p = F p') (h' : F q = F q') :
        gluingEDist r p q = gluingEDist r p' q' := by
      rw [gluingEDist_congr_left (gluingEDist_eq_zero_of_rel (r := r) h),
        gluingEDist_congr_right (gluingEDist_eq_zero_of_rel (r := r) h')]
    have hd (p q : DisjointUnion X) : d (F p) (F q) = gluingEDist r p q := by
      by_cases h : F p = F q
      · simp only [d, ite_eq_left h]
        exact (gluingEDist_eq_zero_of_rel (r := r) h).symm
      · simp only [d, ite_eq_right h]
        refine le_antisymm (iInf₂_le_of_le p q <| iInf₂_le_of_le rfl rfl le_rfl) ?_
        exact le_iInf₂ fun p' q' => le_iInf₂ fun h1 h2 => (hcongr _ _ _ _ h1 h2).ge
    have htop (y y' : Y) (hne : y ≠ y') (h : d y y' ≠ ∞) : y ∈ range F ∧ y' ∈ range F := by
      by_contra hcon
      refine h ?_
      simp only [d, ite_eq_right hne, iInf_eq_top]
      exact fun p q h1 h2 => absurd ⟨⟨p, h1⟩, ⟨q, h2⟩⟩ hcon
    rw [← hd p q]
    refine le_familyEDist (d := d) (fun _ => ite_eq_left rfl) (fun y y' => ?_)
      (fun y y' y'' => ?_) (fun i p q => ?_) _ _
    · by_cases h : y = y'
      · rw [h]
      · by_cases h1 : d y y' = ∞ ∧ d y' y = ∞
        · rw [h1.1, h1.2]
        · obtain ⟨⟨p, rfl⟩, q, rfl⟩ : y ∈ range F ∧ y' ∈ range F := by
            rcases not_and_or.1 h1 with h1 | h1
            exacts [htop _ _ h h1, (htop _ _ (Ne.symm h) h1).symm]
          rw [hd, hd, gluingEDist_comm]
    · rcases eq_or_ne y y' with rfl | h
      · exact le_add_self
      rcases eq_or_ne y' y'' with rfl | h'
      · exact le_self_add
      by_cases h1 : d y y' = ∞
      · simp [h1]
      by_cases h2 : d y' y'' = ∞
      · simp [h2]
      obtain ⟨⟨p, rfl⟩, q, rfl⟩ := htop _ _ h h1
      obtain ⟨-, s, rfl⟩ := htop _ _ h' h2
      rw [hd, hd, hd]
      exact gluingEDist_triangle r p q s
    · refine (hd (.mk i p) (.mk i q)).trans_le ?_
      exact (gluingEDist_le_edist r _ _).trans_eq (DisjointUnion.edist_mk i p q)
  · refine edist_le_gluingEDist (Y := ChainSpace (familyCost f))
      (f := fun p : DisjointUnion X => toChainSpace (familyCost f) (f p.1 p.2)) ?_ ?_ p q
    · exact DisjointUnion.lipschitzWith_one_iff.2 (lipschitzWith_toChainSpace_familyCost f)
    · intro p q h
      rw [h, edist_self]

end TopComb.MetricGluing
