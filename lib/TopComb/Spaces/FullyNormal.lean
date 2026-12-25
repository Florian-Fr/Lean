module

public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.ShrinkingLemma

/-!
# Fully normal spaces and paracompactness

A topological space is *fully normal* (J. W. Tukey) if every open cover `𝒰` has an open
refinement `𝒱` such that the star `⋃ {V ∈ 𝒱 | x ∈ V}` of every point `x` lies in a member of `𝒰`.

* `isFullyNormal_iff_paracompactSpace`: a `T₁` space is fully normal if and only if it is
  paracompact and Hausdorff (A. H. Stone, *Paracompactness and product spaces*, Bull. Amer. Math.
  Soc. 54 (1948), 977-982).
* `IsFullyNormal.paracompactSpace`: the implication from full normality to paracompactness holds
  without separation axioms.
* `isFullyNormal_iff_star`: equivalently, every open cover has an open refinement `𝒱` such that
  the union of the members of `𝒱` that meet a given nonempty member lies in a member of the cover.
* `isFullyNormal_of_pseudoMetricSpace`: metric spaces are fully normal.

If `𝒰` is an open cover of a fully normal space, iterating point-star refinements gives open covers
`𝒰 = 𝒱₀, 𝒱₁, …`; the entourages `⋃_{V ∈ 𝒱ₙ} V × V` are a basis of a uniformity whose topology is
pseudometrizable and coarser than the given one, and in which `𝒰` has a refinement by open
sets. Paracompactness of pseudometric spaces, which is part of Mathlib, gives a locally finite open
refinement in the coarser topology, and this one is open and locally finite in the given topology.
Conversely, let `(Wᵢ)` be a locally finite open cover of a normal space with closed sets
`Fᵢ ⊆ Wᵢ` that cover. The sets `⋂_{x ∈ Fᵢ} Wᵢ \ ⋃_{x ∉ Fᵢ} Fᵢ` form a point-star refinement.
-/

@[expose] public section

open Set Filter Topology Uniformity

namespace TopComb

universe u

variable {X : Type u}

/-- The star of a point `x` with respect to a family `𝒱` of sets: the union of the members that
contain `x`. -/
def pointStar (𝒱 : Set (Set X)) (x : X) : Set X := ⋃₀ {V ∈ 𝒱 | x ∈ V}

theorem subset_pointStar {𝒱 : Set (Set X)} {V : Set X} (hV : V ∈ 𝒱) {x : X} (hx : x ∈ V) :
    V ⊆ pointStar 𝒱 x := subset_sUnion_of_mem ⟨hV, hx⟩

/-- A space is **fully normal** if every open cover has an open cover as point-star refinement:
the star of every point lies in a member of the given cover. -/
def IsFullyNormal (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ 𝒱 : Set (Set X), (∀ V ∈ 𝒱, IsOpen V) ∧ ⋃₀ 𝒱 = univ ∧ ∀ x, ∃ U ∈ 𝒰, pointStar 𝒱 x ⊆ U

/-- **Star refinements.** A space is fully normal if and only if every open cover `𝒰` has an open
refinement `𝒱` for which the union of the members that meet a given nonempty member of `𝒱` lies in
a member of `𝒰`. -/
theorem isFullyNormal_iff_star [TopologicalSpace X] :
    IsFullyNormal X ↔ ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
      ∃ 𝒱 : Set (Set X), (∀ V ∈ 𝒱, IsOpen V) ∧ ⋃₀ 𝒱 = univ ∧
        ∀ V ∈ 𝒱, V.Nonempty → ∃ U ∈ 𝒰, ⋃₀ {V' ∈ 𝒱 | (V' ∩ V).Nonempty} ⊆ U := by
  constructor
  · intro h 𝒰 ho hc
    obtain ⟨𝒲, hWo, hWc, hW⟩ := h 𝒰 ho hc
    obtain ⟨𝒱, hVo, hVc, hV⟩ := h 𝒲 hWo hWc
    refine ⟨𝒱, hVo, hVc, fun V hVm ⟨x, hx⟩ => ?_⟩
    obtain ⟨U, hU, hsub⟩ := hW x
    refine ⟨U, hU, sUnion_subset fun V' ⟨hV', y, hyV', hyV⟩ => ?_⟩
    obtain ⟨W, hWm, hWy⟩ := hV y
    exact ((subset_pointStar hV' hyV').trans hWy).trans
      ((subset_pointStar hWm (hWy (subset_pointStar hVm hyV hx))).trans hsub)
  · intro h 𝒰 ho hc
    obtain ⟨𝒱, hVo, hVc, hV⟩ := h 𝒰 ho hc
    refine ⟨𝒱, hVo, hVc, fun x => ?_⟩
    obtain ⟨V, hVm, hx⟩ := mem_sUnion.mp (hVc ▸ mem_univ x)
    obtain ⟨U, hU, hsub⟩ := hV V hVm ⟨x, hx⟩
    refine ⟨U, hU, sUnion_subset fun V' hV' => Subset.trans ?_ hsub⟩
    exact subset_sUnion_of_mem (show V' ∈ {V' ∈ 𝒱 | (V' ∩ V).Nonempty} from
      ⟨hV'.1, x, hV'.2, hx⟩)

/-- **Paracompact Hausdorff spaces are fully normal** (J. Dieudonné, A. H. Stone). -/
theorem isFullyNormal_of_paracompactSpace [TopologicalSpace X] [T2Space X] [ParacompactSpace X] :
    IsFullyNormal X := by
  classical
  intro 𝒰 ho hc
  obtain ⟨β, W, hWo, hWc, hWlf, hWr⟩ := ParacompactSpace.locallyFinite_refinement 𝒰
    (fun U => U.1) (fun U => ho U.1 U.2) (by rw [← sUnion_eq_iUnion, hc])
  obtain ⟨F, hFc, hFcl, hFW⟩ :=
    exists_iUnion_eq_closed_subset hWo (fun x => hWlf.point_finite x) hWc
  have hFlf : LocallyFinite F := hWlf.subset hFW
  let V : X → Set X := fun x => (⋂ i ∈ {i | x ∈ F i}, W i) \ ⋃ i ∈ {i | x ∉ F i}, F i
  have hVx : ∀ x, x ∈ V x := fun x => by
    refine ⟨mem_iInter₂.mpr fun i hi => hFW i hi, fun h => ?_⟩
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp h
    exact hi hx
  refine ⟨range V, ?_, ?_, fun y => ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine IsOpen.sdiff ((hFlf.point_finite x).isOpen_biInter fun i _ => hWo i) ?_
    rw [biUnion_eq_iUnion]
    exact (hFlf.comp_injective Subtype.val_injective).isClosed_iUnion fun i => hFcl i
  · exact eq_univ_of_forall fun x => mem_sUnion.mpr ⟨V x, mem_range_self x, hVx x⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hFc ▸ mem_univ y)
    obtain ⟨U, hU⟩ := hWr i
    refine ⟨U.1, U.2, sUnion_subset ?_⟩
    rintro _ ⟨⟨x, rfl⟩, hy⟩
    have hx : x ∈ F i := by
      by_contra hx
      exact hy.2 (mem_iUnion₂.mpr ⟨i, hx, hi⟩)
    exact fun z hz => hU (mem_iInter₂.mp hz.1 i hx)

/-- If a cover of a uniform space with countably generated uniformity contains the balls of an
entourage, then it has a locally finite open refinement. -/
theorem exists_locallyFinite_refinement_of_entourage [UniformSpace X]
    [IsCountablyGenerated (𝓤 X)] {α : Type u} (s : α → Set X) {E : SetRel X X} (hE : E ∈ 𝓤 X)
    (hs : ∀ x, ∃ a, E.ball x ⊆ s a) :
    ∃ (β : Type u) (r : β → Set X), (∀ b, IsOpen (r b)) ∧ ⋃ b, r b = univ ∧
      LocallyFinite r ∧ ∀ b, ∃ a, r b ⊆ s a := by
  let _ : PseudoMetricSpace X := UniformSpace.pseudoMetricSpace X
  have hcov : ⋃ a, interior (s a) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨a, ha⟩ := hs x
    exact mem_iUnion.mpr ⟨a, mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (SetRel.ball_mem_nhds x hE) ha)⟩
  obtain ⟨β, r, hro, hrc, hrlf, hrs⟩ := ParacompactSpace.locallyFinite_refinement α
    (fun a => interior (s a)) (fun a => isOpen_interior) hcov
  exact ⟨β, r, hro, hrc, hrlf, fun b => (hrs b).imp fun a ha => ha.trans interior_subset⟩

/-- **Fully normal spaces are paracompact** (A. H. Stone). No separation axiom is needed. -/
theorem IsFullyNormal.paracompactSpace [t : TopologicalSpace X] (h : IsFullyNormal X) :
    ParacompactSpace X := by
  classical
  refine ⟨fun α s hso hsc => ?_⟩
  let Cov := {𝒱 : Set (Set X) // (∀ V ∈ 𝒱, IsOpen V) ∧ ⋃₀ 𝒱 = univ}
  choose next hnext using fun 𝒱 : Cov => h 𝒱.1 𝒱.2.1 𝒱.2.2
  let 𝒱 : ℕ → Cov := fun n => Nat.rec
    ⟨range s, by rintro _ ⟨a, rfl⟩; exact hso a, by rw [sUnion_range, hsc]⟩
    (fun _ 𝒱 => ⟨next 𝒱, (hnext 𝒱).1, (hnext 𝒱).2.1⟩) n
  have hstar : ∀ n x, ∃ U ∈ (𝒱 n).1, pointStar (𝒱 (n + 1)).1 x ⊆ U := fun n x => (hnext (𝒱 n)).2.2 x
  let E : ℕ → Set (X × X) := fun n => {p | ∃ V ∈ (𝒱 n).1, p.1 ∈ V ∧ p.2 ∈ V}
  have hrefl : ∀ n x, (x, x) ∈ E n := fun n x => by
    obtain ⟨V, hV, hx⟩ := mem_sUnion.mp ((𝒱 n).2.2 ▸ mem_univ x)
    exact ⟨V, hV, hx, hx⟩
  have hcomp : ∀ n x y z, (x, y) ∈ E (n + 1) → (y, z) ∈ E (n + 1) → (x, z) ∈ E n := by
    rintro n x y z ⟨V, hV, hx, hy⟩ ⟨V', hV', hy', hz⟩
    obtain ⟨U, hU, hsub⟩ := hstar n y
    exact ⟨U, hU, hsub (subset_pointStar hV hy hx), hsub (subset_pointStar hV' hy' hz)⟩
  have hanti : Antitone E := antitone_nat_of_succ_le fun n p hp =>
    hcomp n p.1 p.1 p.2 (hrefl (n + 1) p.1) hp
  let B : FilterBasis (X × X) :=
    { sets := range E
      nonempty := ⟨E 0, mem_range_self 0⟩
      inter_sets := by
        rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
        exact ⟨E (max m n), mem_range_self _, subset_inter (hanti (le_max_left m n))
          (hanti (le_max_right m n))⟩ }
  let 𝔲 : UniformSpace X := UniformSpace.ofCore (UniformSpace.Core.mkOfBasis B
    (by rintro _ ⟨n, rfl⟩ x; exact hrefl n x)
    (by
      rintro _ ⟨n, rfl⟩
      exact ⟨E n, mem_range_self n, fun p ⟨V, hV, h1, h2⟩ => ⟨V, hV, h2, h1⟩⟩)
    (by
      rintro _ ⟨n, rfl⟩
      refine ⟨E (n + 1), mem_range_self (n + 1), ?_⟩
      rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
      exact hcomp n x y z hxy hyz))
  have hbasis : (@uniformity X 𝔲).HasBasis (fun _ : ℕ => True) E := by
    refine ⟨fun S => ?_⟩
    change S ∈ B.filter ↔ _
    rw [FilterBasis.mem_filter_iff]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, hn⟩
      exact ⟨n, trivial, hn⟩
    · rintro ⟨n, -, hn⟩
      exact ⟨E n, mem_range_self n, hn⟩
  have hcg : IsCountablyGenerated (@uniformity X 𝔲) := hbasis.isCountablyGenerated
  have hle : t ≤ 𝔲.toTopologicalSpace := by
    intro S hS
    rw [@isOpen_iff_mem_nhds X t]
    intro x hx
    have hS' := (@isOpen_iff_mem_nhds X 𝔲.toTopologicalSpace S).mp hS x hx
    obtain ⟨n, -, hn⟩ := (@nhds_basis_uniformity' X ℕ 𝔲 _ _ hbasis x).mem_iff.mp hS'
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp ((𝒱 n).2.2 ▸ mem_univ x)
    exact mem_of_superset (((𝒱 n).2.1 V hV).mem_nhds hxV) fun y hy =>
      hn (show (x, y) ∈ E n from ⟨V, hV, hxV, hy⟩)
  obtain ⟨β, r, h1, h2, h3, h4⟩ := @exists_locallyFinite_refinement_of_entourage X 𝔲 hcg α s
    (E 1) (hbasis.mem_of_mem (i := 1) trivial) (fun x => by
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hstar 0 x
      exact ⟨a, fun y ⟨V, hV, hy, hx⟩ => ha (subset_pointStar hV hx hy)⟩)
  refine ⟨β, r, fun b => hle _ (h1 b), h2, fun x => ?_, h4⟩
  obtain ⟨N, hN, hfin⟩ := h3 x
  exact ⟨N, nhds_mono hle hN, hfin⟩

/-- A fully normal `T₁` space is Hausdorff. -/
theorem IsFullyNormal.t2Space [TopologicalSpace X] [T1Space X] (h : IsFullyNormal X) :
    T2Space X := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨𝒱, hVo, hVc, hV⟩ := h {{x}ᶜ, {y}ᶜ}
    (by rintro _ (rfl | rfl) <;> exact isClosed_singleton.isOpen_compl)
    (by
      refine eq_univ_of_forall fun z => ?_
      by_cases hz : z = x
      · exact ⟨{y}ᶜ, by simp, by simp [hz, hxy]⟩
      · exact ⟨{x}ᶜ, by simp, hz⟩)
  obtain ⟨V, hVm, hx⟩ := mem_sUnion.mp (hVc ▸ mem_univ x)
  obtain ⟨V', hVm', hy⟩ := mem_sUnion.mp (hVc ▸ mem_univ y)
  refine ⟨V, V', hVo V hVm, hVo V' hVm', hx, hy, Set.disjoint_left.mpr fun z hz hz' => ?_⟩
  obtain ⟨U, hU, hsub⟩ := hV z
  rcases hU with rfl | rfl
  · exact hsub (subset_pointStar hVm hz hx) rfl
  · exact hsub (subset_pointStar hVm' hz' hy) rfl

/-- **Stone's theorem.** A `T₁` space is fully normal if and only if it is paracompact and
Hausdorff (A. H. Stone, *Paracompactness and product spaces*, Bull. Amer. Math. Soc. 54 (1948),
977-982). -/
theorem isFullyNormal_iff_paracompactSpace [TopologicalSpace X] [T1Space X] :
    IsFullyNormal X ↔ ParacompactSpace X ∧ T2Space X :=
  ⟨fun h => ⟨h.paracompactSpace, h.t2Space⟩, fun ⟨_, _⟩ => isFullyNormal_of_paracompactSpace⟩

/-- Pseudometric spaces are fully normal (J. W. Tukey). -/
theorem isFullyNormal_of_pseudoMetricSpace [PseudoMetricSpace X] : IsFullyNormal X := by
  intro 𝒰 ho hc
  have hr : ∀ x : X, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ U ∈ 𝒰, Metric.ball x (5 * r) ⊆ U := by
    intro x
    obtain ⟨U, hU, hx⟩ := mem_sUnion.mp (hc ▸ mem_univ x)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (ho U hU) x hx
    refine ⟨min 1 (ε / 5), lt_min one_pos (by linarith), min_le_left _ _, U, hU,
      (Metric.ball_subset_ball ?_).trans hb⟩
    linarith [min_le_right 1 (ε / 5)]
  choose r hr0 hr1 hrU using hr
  refine ⟨range fun x => Metric.ball x (r x), by rintro _ ⟨x, rfl⟩; exact Metric.isOpen_ball,
    eq_univ_of_forall fun x => ⟨_, mem_range_self x, Metric.mem_ball_self (hr0 x)⟩, fun y => ?_⟩
  -- a ball containing `y` with radius more than half of the supremum of the possible radii
  let R : Set ℝ := {ρ | ∃ x, dist y x < r x ∧ ρ = r x}
  have hRne : R.Nonempty := ⟨r y, y, by rw [dist_self]; exact hr0 y, rfl⟩
  have hRb : BddAbove R := ⟨1, by rintro _ ⟨x, -, rfl⟩; exact hr1 x⟩
  have hpos : 0 < sSup R := (hr0 y).trans_le
    (le_csSup hRb ⟨y, by rw [dist_self]; exact hr0 y, rfl⟩)
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hRne (half_lt_self hpos)
  obtain ⟨U, hU, hsub⟩ := hrU x
  refine ⟨U, hU, sUnion_subset ?_⟩
  rintro _ ⟨⟨z, rfl⟩, hyz⟩ w hw
  refine hsub ?_
  have h1 : r z ≤ sSup R := le_csSup hRb ⟨z, hyz, rfl⟩
  rw [Metric.mem_ball] at hw hyz ⊢
  have h2 := dist_triangle w z x
  have h3 := dist_triangle z y x
  rw [dist_comm z y] at h3
  linarith

end TopComb
