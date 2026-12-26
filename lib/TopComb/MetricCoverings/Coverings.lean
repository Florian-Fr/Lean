module

public import TopComb.MetricCoverings.LocalIsometries
public import Mathlib.Topology.Homotopy.Lifting
import TopComb.LengthStructures.Criteria
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Coverings that are local isometries

Let `f : X → Y` be a covering map that preserves the length of curves, for example a covering map
that is a local isometry.

* `IsEvenlyCoveredSet f V`: the preimage of `V` is a disjoint union of open sets that `f` maps
  homeomorphically onto `V`; `isCoveringMap_iff_isEvenlyCoveredSet` compares this with Mathlib's
  `IsCoveringMap`.
* `two_mul_le_edist_of_isEvenlyCoveredSet`: if the ball of radius `r` at `y` is evenly covered, then
  different points over `y` have distance at least `2 r`.
* `HasCurveLifting f`: curves of finite length in `Y` have lifts. Covering maps have this property
  (`IsCoveringMap.hasCurveLifting`), and also local isometries of complete spaces, see
  `TopComb.MetricCoverings.CompleteSpaces`.
* `HasCurveLifting.exists_edist_lt`, `HasCurveLifting.exists_edist_eq`: points near `f x` have
  points near `x` above them.
* `HasCurveLifting.edist_eq_infEDist`: the distance of `f x` and `y` is the distance of `x` from the
  fibre over `y`. So the metric of `Y` is determined by the one of `X`.
* `completeSpace_iff_of_isCoveringMap`: `X` is complete if and only if `Y` is.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.4.2.
-/

@[expose] public section

open Set Filter TauCeti Metric TopComb.LengthStructures
open scoped ENNReal NNReal Topology unitInterval

namespace TopComb.MetricCoverings

/-! ### Evenly covered sets -/

section Topological

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {V : Set Y}

/-- A set `V` is **evenly covered** by `f` if its preimage is a disjoint union of open sets, the
sheets, each of which `f` maps homeomorphically onto `V`. -/
def IsEvenlyCoveredSet (f : X → Y) (V : Set Y) : Prop :=
  ∃ S : Set (Set X), ⋃₀ S = f ⁻¹' V ∧ S.PairwiseDisjoint id ∧
    ∀ U ∈ S, ∃ φ : OpenPartialHomeomorph X Y, ⇑φ = f ∧ φ.source = U ∧ φ.target = V

/-- Covering maps are the maps such that every point of the base has an evenly covered open
neighbourhood. -/
theorem isCoveringMap_iff_isEvenlyCoveredSet :
    IsCoveringMap f ↔ ∀ y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ IsEvenlyCoveredSet f V := by
  constructor
  · intro hf y
    obtain ⟨hdisc, V, hyV, hV, hfV, H, hH⟩ := hf y
    let U : f ⁻¹' {y} → Set X := fun i => (↑) '' (H ⁻¹' (univ ×ˢ {i}))
    have hmem {i : f ⁻¹' {y}} {x : X} : x ∈ U i ↔ ∃ h : f x ∈ V, (H ⟨x, h⟩).2 = i := by
      constructor
      · rintro ⟨⟨x, h⟩, hx, rfl⟩
        exact ⟨h, hx.2⟩
      · exact fun ⟨h, hx⟩ => ⟨⟨x, h⟩, ⟨mem_univ _, hx⟩, rfl⟩
    have hinj (i : f ⁻¹' {y}) : InjOn f (U i) := fun a ha b hb hab => by
      obtain ⟨ha, ha'⟩ := hmem.1 ha
      obtain ⟨hb, hb'⟩ := hmem.1 hb
      have h : H ⟨a, ha⟩ = H ⟨b, hb⟩ :=
        Prod.ext (Subtype.ext (by rw [hH, hH]; exact hab)) (ha'.trans hb'.symm)
      exact congrArg Subtype.val (H.injective h)
    have hopen (i : f ⁻¹' {y}) : IsOpen (U i) :=
      hfV.isOpenMap_subtype_val _
        ((isOpen_univ.prod (isOpen_discrete _)).preimage H.continuous)
    have himage (i : f ⁻¹' {y}) : f '' U i = V := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hmem.1 hx).1
      · intro hz
        have h1 : f (H.symm (⟨z, hz⟩, i)) = z := by rw [← hH, H.apply_symm_apply]
        exact ⟨H.symm (⟨z, hz⟩, i), ⟨H.symm (⟨z, hz⟩, i), by simp, rfl⟩, h1⟩
    refine ⟨V, hV, hyV, range U, ?_, ?_, ?_⟩
    · ext x
      simp only [sUnion_range, mem_iUnion, hmem, mem_preimage]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      refine Set.disjoint_left.2 fun x hx hx' => hij ?_
      obtain ⟨h, h1⟩ := hmem.1 hx
      obtain ⟨_, h2⟩ := hmem.1 hx'
      rw [← h1, ← h2]
    · rintro _ ⟨i, rfl⟩
      rcases isEmpty_or_nonempty X with hX | hX
      · exact (hX.false i.1).elim
      refine ⟨.ofContinuousOpen ((hinj i).bijOn_image).toPartialEquiv hf.continuous.continuousOn
        hf.isOpenMap (hopen i), rfl, rfl, himage i⟩
  · intro h y
    obtain ⟨V, hV, hyV, S, hS, hdis, hφ⟩ := h y
    rcases isEmpty_or_nonempty S with hemp | hne
    · refine (IsEvenlyCovered.of_preimage_eq_empty Empty (hV.mem_nhds hyV)
        ?_).to_isEvenlyCovered_preimage
      rw [← hS, isEmpty_coe_sort.1 hemp, sUnion_empty]
    let : TopologicalSpace S := ⊥
    have : DiscreteTopology S := ⟨rfl⟩
    have : Nonempty X := by
      obtain ⟨U, hU⟩ := hne
      obtain ⟨φ, -, -, rfl⟩ := hφ U hU
      exact ⟨φ.symm y⟩
    refine (IsEvenlyCovered.of_trivialization (t := hV.trivializationDiscrete (f := f)
      (fun U : S => U.1) V (fun U W hWV => ⟨fun hW => ?_, fun hW => ?_⟩) (fun U => ?_) (fun U => ?_)
      (fun U U' hUU' => hdis U.2 U'.2 fun h => hUU' (Subtype.ext h)) ?_) hyV)
      |>.to_isEvenlyCovered_preimage
    · obtain ⟨φ, rfl, h1, h2⟩ := hφ U U.2
      rw [← h1, inter_comm]
      exact φ.isOpen_inter_preimage hW
    · obtain ⟨φ, rfl, h1, h2⟩ := hφ U U.2
      convert φ.isOpen_image_of_subset_source hW (h1 ▸ inter_subset_right)
      refine subset_antisymm (fun z hz => ?_) (by rintro _ ⟨a, ha, rfl⟩; exact ha.1)
      have hz' : z ∈ φ.target := h2 ▸ hWV hz
      refine ⟨φ.symm z, ⟨?_, h1 ▸ φ.map_target hz'⟩, φ.right_inv hz'⟩
      rwa [mem_preimage, φ.right_inv hz']
    · obtain ⟨φ, rfl, h1, -⟩ := hφ U U.2
      exact h1 ▸ φ.injOn
    · obtain ⟨φ, rfl, h1, h2⟩ := hφ U U.2
      rw [← h1, ← h2]
      exact φ.surjOn
    · rw [← hS, sUnion_eq_iUnion]

omit [TopologicalSpace Y] in
/-- A connected set over an evenly covered set lies in one sheet. -/
theorem exists_sheet_of_isPreconnected {S : Set (Set X)} (hS : ⋃₀ S = f ⁻¹' V)
    (hdis : S.PairwiseDisjoint id) (hopen : ∀ U ∈ S, IsOpen U) {A : Set X} (hA : IsPreconnected A)
    (hne : A.Nonempty) (hAV : MapsTo f A V) : ∃ U ∈ S, A ⊆ U := by
  obtain ⟨a, ha⟩ := hne
  have h (x : X) (hx : x ∈ A) : x ∈ ⋃₀ S := hS ▸ hAV hx
  obtain ⟨U, hU, haU⟩ := h a ha
  refine ⟨U, hU, hA.subset_left_of_subset_union (hopen U hU)
    (isOpen_sUnion (s := S \ {U}) fun W hW => hopen W hW.1) ?_ (fun x hx => ?_) ⟨a, ha, haU⟩⟩
  · exact disjoint_sUnion_right.2 fun W hW => hdis hU hW.1 (Ne.symm hW.2)
  · obtain ⟨W, hW, hxW⟩ := h x hx
    by_cases hWU : W = U
    · exact .inl (hWU ▸ hxW)
    · exact .inr ⟨W, ⟨hW, hWU⟩, hxW⟩

/-- **Lifts of curves** through a covering map: a curve from `f x` to `y` is the image of a curve
that starts at `x`. -/
theorem exists_isCurveJoining_lift (hf : IsCoveringMap f) {x : X} {y : Y} {δ : ℝ → Y}
    (hδ : IsCurveJoining δ (f x) y) :
    ∃ (γ : ℝ → X) (x' : X), IsCurveJoining γ x x' ∧ f x' = y ∧ EqOn (f ∘ γ) δ (Icc 0 1) := by
  let δ' : C(I, Y) := ⟨(Icc (0 : ℝ) 1).domRestrict δ, hδ.continuousOn.domRestrict⟩
  obtain ⟨Γ, h1, h2⟩ := hf.exists_path_lifts δ' x hδ.source
  have h3 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f (IccExtend zero_le_one Γ t) = δ t := by
    rw [IccExtend_of_mem _ _ ht]
    exact congrFun h1 ⟨t, ht⟩
  have h4 : IccExtend zero_le_one Γ 1 = Γ 1 := IccExtend_right _ _
  exact ⟨IccExtend zero_le_one Γ, Γ 1, ⟨Γ.continuous.Icc_extend'.continuousOn,
    (IccExtend_left _ _).trans h2, h4⟩, by rw [← h4, h3 1 (right_mem_Icc.2 zero_le_one), hδ.target],
    h3⟩

end Topological

/-! ### Points of one fibre -/

section Fibre

variable {X Y : Type*} [PseudoEMetricSpace X] [EMetricSpace Y] {f : X → Y}

/-- **Distances in a fibre.** Let `f` preserve the length of the curves in the length space `X`, and
let the ball of radius `r` at `y` be evenly covered. Then different points over `y` have distance at
least `2 r` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Exercise 3.4.7). -/
theorem two_mul_le_edist_of_isEvenlyCoveredSet [IsLengthSpace X] (hf : IsArcwiseIsometry f) {y : Y}
    {r : ℝ≥0∞} (h : IsEvenlyCoveredSet f (eball y r)) {x x' : X} (hx : f x = y) (hx' : f x' = y)
    (hne : x ≠ x') : 2 * r ≤ edist x x' := by
  by_contra! hlt
  obtain ⟨S, hS, hdis, hφ⟩ := h
  obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt hlt
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the loop `f ∘ γ` stays in the ball
  have hm : MapsTo f (γ '' Icc 0 1) (eball y r) := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 := edist_add_edist_le_eVariationOn (γ := f ∘ γ) ht
    simp only [Function.comp_apply, hγ.source, hγ.target, hx, hx'] at h1
    rw [hf γ 0 1 hγ.continuousOn, edist_comm y, ← two_mul] at h1
    exact lt_of_mul_lt_mul_left' (h1.trans_lt hlen)
  obtain ⟨U, hU, hUγ⟩ := exists_sheet_of_isPreconnected hS hdis (fun U hU => by
    obtain ⟨φ, -, rfl, -⟩ := hφ U hU
    exact φ.open_source) (isPreconnected_Icc.image γ hγ.continuousOn) ⟨_, mem_image_of_mem γ h01⟩ hm
  obtain ⟨φ, rfl, rfl, -⟩ := hφ U hU
  exact hne (φ.injOn (hγ.source ▸ hUγ (mem_image_of_mem γ h01))
    (hγ.target ▸ hUγ (mem_image_of_mem γ h11)) (hx.trans hx'.symm))

end Fibre

/-! ### Distances and completeness -/

section Distances

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {f : X → Y}

/-- A map `f : X → Y` **lifts curves** if every curve of finite length in `Y` from `f x` to a point
`y` is the image of a curve in `X` that starts at `x`. -/
def HasCurveLifting (f : X → Y) : Prop :=
  ∀ (x : X) (y : Y) (δ : ℝ → Y), IsCurveJoining δ (f x) y → eVariationOn δ (Icc 0 1) ≠ ∞ →
    ∃ (γ : ℝ → X) (x' : X), IsCurveJoining γ x x' ∧ f x' = y ∧ EqOn (f ∘ γ) δ (Icc 0 1)

/-- Covering maps lift curves. -/
theorem _root_.IsCoveringMap.hasCurveLifting (hc : IsCoveringMap f) : HasCurveLifting f :=
  fun _ _ _ hδ _ => exists_isCurveJoining_lift hc hδ

namespace HasCurveLifting

variable (hc : HasCurveLifting f) (hf : IsArcwiseIsometry f)
include hc hf

/-- **Lifts of points.** Let `f` be a map to a length space that lifts curves and preserves the
length of curves. If `edist (f x) y < c`, then there is a point `x'` over `y` with `edist x x' < c`
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 3.4.9). -/
theorem exists_edist_lt [IsLengthSpace Y] {x : X} {y : Y} {c : ℝ≥0∞} (h : edist (f x) y < c) :
    ∃ x', f x' = y ∧ edist x x' < c := by
  obtain ⟨δ, hδ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt h
  obtain ⟨γ, x', hγ, hx', he⟩ := hc x y δ hδ (hlen.trans_le le_top).ne
  refine ⟨x', hx', hγ.edist_le.trans_lt ?_⟩
  rwa [← hf γ 0 1 hγ.continuousOn, eVariationOn.eq_of_eqOn he]

/-- If in addition points of `Y` at finite distance are joined by shortest paths, then `x'` can be
chosen with the same distance. -/
theorem exists_edist_eq [IsLengthSpace X] [IsStrictlyIntrinsic Y] {x : X} {y : Y}
    (h : edist (f x) y ≠ ∞) : ∃ x', f x' = y ∧ edist x x' = edist (f x) y := by
  obtain ⟨δ, hδ, hlen⟩ := IsStrictlyIntrinsic.exists_eVariationOn_eq _ _ h
  obtain ⟨γ, x', hγ, hx', he⟩ := hc x y δ hδ (hlen ▸ h)
  refine ⟨x', hx', le_antisymm ?_ ?_⟩
  · refine hγ.edist_le.trans ?_
    rw [← hf γ 0 1 hγ.continuousOn, eVariationOn.eq_of_eqOn he, hlen]
  · simpa [hx'] using hf.lipschitzWith x x'

/-- **The distance of the base** is the distance from a point to a fibre. -/
theorem edist_eq_infEDist [IsLengthSpace X] [IsLengthSpace Y] (x : X) (y : Y) :
    edist (f x) y = infEDist x (f ⁻¹' {y}) := by
  refine le_antisymm (le_infEDist.2 fun x' hx' => ?_) (le_of_forall_gt fun c hc' => ?_)
  · rw [← show f x' = y from hx']
    simpa using hf.lipschitzWith x x'
  · obtain ⟨x', hx', h⟩ := hc.exists_edist_lt hf hc'
    exact (infEDist_le_edist_of_mem (show x' ∈ f ⁻¹' {y} from hx')).trans_lt h

/-- A map that lifts curves and preserves their length maps balls onto balls. -/
theorem image_eball [IsLengthSpace X] [IsLengthSpace Y] (x : X) (r : ℝ≥0∞) :
    f '' eball x r = eball (f x) r := by
  ext y
  constructor
  · rintro ⟨x', hx', rfl⟩
    exact (show edist (f x') (f x) ≤ edist x' x by simpa using hf.lipschitzWith x' x).trans_lt hx'
  · intro hy
    obtain ⟨x', hx', h⟩ := hc.exists_edist_lt hf (mem_eball'.1 hy)
    exact ⟨x', mem_eball'.2 h, hx'⟩

/-- **Completeness of the base** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 3.4.10). -/
theorem completeSpace [IsLengthSpace X] [IsLengthSpace Y] [CompleteSpace X]
    (hs : Function.Surjective f) : CompleteSpace Y := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => ?_
  obtain ⟨x₀, hx₀⟩ := hs (u 0)
  -- lift the sequence step by step
  have hstep (n : ℕ) (x : {x : X // f x = u n}) :
      ∃ x' : {x : X // f x = u (n + 1)}, edist x.1 x'.1 < (1 / 2) ^ n := by
    obtain ⟨x', h1, h2⟩ := hc.exists_edist_lt hf (x := x.1) (y := u (n + 1))
      (c := (1 / 2) ^ n) (by rw [x.2]; exact hu n n (n + 1) le_rfl n.le_succ)
    exact ⟨⟨x', h1⟩, h2⟩
  choose F hF using hstep
  let v : ∀ n, {x : X // f x = u n} := fun n => Nat.rec ⟨x₀, hx₀⟩ F n
  have hv (n : ℕ) : edist (v n).1 (v (n + 1)).1 ≤ (1 / 2) ^ n := (hF n (v n)).le
  have hcau : CauchySeq fun n => (v n).1 := by
    refine cauchySeq_of_edist_le_of_tsum_ne_top _ hv ?_
    rw [ENNReal.tsum_geometric]
    simp
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
  exact ⟨f x, ((hf.continuous.tendsto x).comp hx).congr fun n => (v n).2⟩

end HasCurveLifting

end Distances

section Complete

variable {X Y : Type*} [PseudoEMetricSpace X] [EMetricSpace Y] {f : X → Y}

/-- **Completeness of the covering space** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 3.4.8). The base need not be a length space. -/
theorem completeSpace_of_isCoveringMap [IsLengthSpace X] [CompleteSpace Y] (hc : IsCoveringMap f)
    (hf : IsArcwiseIsometry f) : CompleteSpace X := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (hf.lipschitzWith.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨V, hV, hyV, S, hS, hdis, hφ⟩ := isCoveringMap_iff_isEvenlyCoveredSet.1 hc y
  obtain ⟨ε, hε, hεV⟩ := EMetric.mem_nhds_iff.1 (hV.mem_nhds hyV)
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨N₁, hN₁⟩ := EMetric.cauchySeq_iff.1 hu (ε / 2) hε2
  obtain ⟨N₂, hN₂⟩ := (EMetric.tendsto_atTop.1 hy) (ε / 2) hε2
  set N := max N₁ N₂
  -- all points from `u N` on lie in one sheet
  have key (n : ℕ) (hn : N ≤ n) : ∃ U ∈ S, u N ∈ U ∧ u n ∈ U := by
    obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt
      (hN₁ N (le_max_left _ _) n ((le_max_left _ _).trans hn))
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    obtain ⟨U, hU, hUγ⟩ := exists_sheet_of_isPreconnected hS hdis (fun U hU => by
      obtain ⟨φ, -, rfl, -⟩ := hφ U hU
      exact φ.open_source) (isPreconnected_Icc.image γ hγ.continuousOn)
      ⟨_, mem_image_of_mem γ h01⟩ (by
        rintro _ ⟨t, ht, rfl⟩
        refine hεV ?_
        have h1 : edist (f (γ t)) (f (u N)) < ε / 2 := by
          refine lt_of_le_of_lt ?_ hlen
          rw [← hf γ 0 1 hγ.continuousOn, ← hγ.source]
          exact eVariationOn.edist_le (f ∘ γ) ht h01
        calc edist (f (γ t)) y ≤ edist (f (γ t)) (f (u N)) + edist (f (u N)) y :=
              edist_triangle _ _ _
          _ < ε / 2 + ε / 2 := ENNReal.add_lt_add h1 (hN₂ N (le_max_right _ _))
          _ = ε := ENNReal.add_halves ε)
    exact ⟨U, hU, hγ.source ▸ hUγ (mem_image_of_mem γ h01),
      hγ.target ▸ hUγ (mem_image_of_mem γ (right_mem_Icc.2 zero_le_one))⟩
  obtain ⟨U, hU, hNU, -⟩ := key N le_rfl
  have hnU (n : ℕ) (hn : N ≤ n) : u n ∈ U := by
    obtain ⟨W, hW, hNW, hnW⟩ := key n hn
    rwa [hdis.elim_set hU hW _ hNU hNW]
  obtain ⟨φ, rfl, rfl, rfl⟩ := hφ U hU
  refine ⟨φ.symm y, (((φ.symm.continuousAt (x := y) hyV).tendsto).comp hy).congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn using φ.left_inv (hnU n hn)

/-- **Completeness of coverings.** For a surjective covering map of length spaces that preserves the
length of curves, the covering space is complete if and only if the base is. -/
theorem completeSpace_iff_of_isCoveringMap [IsLengthSpace X] [IsLengthSpace Y]
    (hc : IsCoveringMap f) (hf : IsArcwiseIsometry f) (hs : Function.Surjective f) :
    CompleteSpace X ↔ CompleteSpace Y :=
  ⟨fun _ => hc.hasCurveLifting.completeSpace hf hs,
    fun _ => completeSpace_of_isCoveringMap hc hf⟩

end Complete

end TopComb.MetricCoverings
