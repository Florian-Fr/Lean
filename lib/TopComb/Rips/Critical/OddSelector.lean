module

public import TopComb.Rips.Critical.Modulus
public import TopComb.Rips.Critical.Helmet
public import TopComb.Index.FlagComplex

@[expose] public section

/-! # Selecting a vertex near each point of a flag complex realization

A maximum-weight vertex of a point of a geometric realization lies in the support of every
nearby point (`max_vertex_in_support_near`). For a flag complex with a fixed-point-free vertex
involution this gives an equivariant choice of such vertices (`exists_odd_vertex_selector`) and
hence, from an equivariant map into the realization, an equivariant function whose modulus of
discontinuity is bounded by the edge lengths (`exists_odd_modDisc_le_of_flagMap`, Lemma 7.7 of
arXiv:2301.00246). -/

noncomputable section
namespace TopComb.Rips

open TopComb TauCeti.SetLike AbstractSimplicialComplex PreAbstractSimplicialComplex
open Set Filter Topology Metric
open scoped ENNReal

variable {V : Type*} {K : AbstractSimplicialComplex V}

private theorem support_nonempty (p : K.Realization) : p.val.support.Nonempty := by
  classical
  by_contra! hz
  have H := Realization.sum_eq_one K p
  change ∑ i ∈ p.val.support, p.val i = 1 at H
  simp [hz] at H

private theorem has_max_coordinate (p : K.Realization) :
    ∃ i, 0 < p.val i ∧ ∀ j, p.val j ≤ p.val i := by
  classical
  obtain ⟨i, hi, hmax⟩ := p.val.support.exists_max_image p.val (support_nonempty p)
  have pos := Realization.pos_of_mem_support K p hi
  refine ⟨i,pos,fun j => ?_⟩
  by_cases hj : j ∈ p.val.support
  · exact hmax j hj
  · simpa only [Finsupp.notMem_support_iff.mp hj] using pos.le

private theorem sum_coordinates_le_one (p : K.Realization) (s : Finset V) :
    ∑ i ∈ s, p.val i ≤ 1 := by
  classical
  calc
    _ = ∑ i ∈ s ∩ p.val.support, p.val i := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro i hi hni
      exact Finsupp.notMem_support_iff.mp (fun h => hni (Finset.mem_inter.mpr ⟨hi,h⟩))
    _ ≤ ∑ i ∈ p.val.support, p.val i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun i _ _ => Realization.nonneg K p i)
    _ = 1 := Realization.sum_eq_one K p

/-- Near `p`, every vertex of maximum weight belongs to the support of `p`. The neighborhood
uses only the finitely many coordinates in that support. -/
theorem max_vertex_in_support_near (p : K.Realization) :
    ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ i, (∀ j, q.val j ≤ q.val i) → i ∈ p.val.support := by
  classical
  obtain ⟨a,ha,_⟩ := has_max_coordinate p
  let s := p.val.support
  let U : Set K.Realization :=
    {q | 1 - p.val a / 2 < ∑ j ∈ s, q.val j} ∩ {q | p.val a/2 < q.val a}
  have cc (i : V) : Continuous (fun q : K.Realization => q.val i) :=
    (continuous_apply i).comp (continuous_realization_coe K)
  have mass : ∑ j ∈ s, p.val j = 1 := Realization.sum_eq_one K p
  have hU : IsOpen U := (isOpen_lt continuous_const (continuous_finsetSum _ fun j _ => cc j)).inter
    (isOpen_lt continuous_const (cc a))
  refine ⟨U,hU.mem_nhds ⟨by dsimp; rw [mass]; linarith, by dsimp; linarith⟩,?_⟩
  intro q hq i hi
  by_contra hout
  have H := sum_coordinates_le_one q (insert i s)
  rw [Finset.sum_insert hout] at H
  have h1 : 1 - p.val a/2 < ∑ j ∈ s, q.val j := hq.1
  have h2 : p.val a/2 < q.val a := hq.2
  linarith [hi a]

variable (G : FlagComplex.Data V) (h : FlagComplex.Refl G)

private theorem action_coord (p : (FlagComplex.complex G h).Realization) (i : V) :
    (FlagComplex.action h p).val (G.s i) = p.val i := by
  classical
  change (((FlagComplex.deck h).realizationMap p).val) (G.s i) = _
  rw [SimplicialMap.realizationMap_val]
  exact Finsupp.mapDomain_apply_of_injective G.s.injective _ _

/-- A fixed-point-free flag complex admits an equivariant choice of a maximum-weight vertex.
The value chosen at a nearby point is a vertex of the current support. -/
theorem exists_odd_vertex_selector : ∃ σ : (FlagComplex.complex G h).Realization → V,
    (∀ p, σ (FlagComplex.action h p) = G.s (σ p)) ∧
    ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, σ q ∈ p.val.support := by
  classical
  let L := FlagComplex.complex G h
  let T := FlagComplex.action h
  have coord (p : L.Realization) (i : V) : (T p).val (G.s i) = p.val i := action_coord G h p i
  have coord' (p : L.Realization) (i : V) : (T p).val i = p.val (G.s i) := by
    have he := coord p (G.s i)
    rw [G.ss i] at he
    exact he
  have tinv : Function.Involutive T := by
    intro p
    apply Subtype.ext
    ext i
    exact (coord' (T p) i).trans (coord p i)
  have tfree (p : L.Realization) : T p ≠ p := by
    intro eq
    obtain ⟨i,hi⟩ := support_nonempty p
    have he := coord p i
    rw [eq] at he
    have his : G.s i ∈ p.val.support :=
      Finsupp.mem_support_iff.mpr (he ▸ Finsupp.mem_support_iff.mp hi)
    have hs := support_mem L p
    exact G.noPair i (hs.2 i hi _ his)
  choose select _ max using (fun p : L.Realization => has_max_coordinate p)
  let σ := oddify T G.s select
  refine ⟨σ, oddify_equivariant tinv G.ss tfree select, fun p => ?_⟩
  obtain ⟨U,hU,near⟩ := max_vertex_in_support_near p
  refine ⟨U,hU,fun q hq => near q hq (σ q) (fun i => ?_)⟩
  by_cases inDom : q ∈ fundamentalDomain T
  · simpa only [σ, oddify, helmetOn_of_mem inDom] using max q i
  · rw [show σ q = G.s (select (T q)) from helmetOn_of_notMem inDom, ← coord' q, ← coord q i]
    exact max (T q) (G.s i)

/-- Lemma 7.7 of arXiv:2301.00246, for the realization of a free flag complex: an equivariant
map into the realization gives an equivariant function, through vertex labels `v`, whose modulus
of discontinuity is at most a bound `r` on the distances between labels of adjacent vertices.
No continuity of the selected labels is required. -/
theorem exists_odd_modDisc_le_of_flagMap {X Y : Type*} [TopologicalSpace X] [PseudoEMetricSpace Y]
    {τ : X → X} {ι : Y → Y} (v : V → Y) (equiv : ∀ i, v (G.s i) = ι (v i))
    {r : ℝ≥0∞} (bound : ∀ i j, G.R i j → edist (v i) (v j) ≤ r)
    (u : C(X, (FlagComplex.complex G h).Realization))
    (hu : ∀ x, u (τ x) = FlagComplex.action h (u x)) :
    ∃ f : X → Y, (∀ x, f (τ x) = ι (f x)) ∧ modDisc f ≤ r := by
  obtain ⟨σ, odd, near⟩ := exists_odd_vertex_selector G h
  refine ⟨fun x => v (σ (u x)), fun x => by dsimp only; rw [hu, odd, equiv],
    modDisc_le_of_local _ fun x => ?_⟩
  obtain ⟨U,hU,hs⟩ := near (u x)
  refine ⟨u ⁻¹' U,u.continuous.continuousAt.preimage_mem_nhds hU,?_⟩
  apply ediam_le_iff.mpr
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  exact bound _ _ ((support_mem (FlagComplex.complex G h) (u x)).2 _ (hs _ ha) _ (hs _ hb))

end TopComb.Rips
