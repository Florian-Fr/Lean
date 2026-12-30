module

public import TopComb.Probability.ColoredPercolationMasked

/-!
# Colored site percolation

Each vertex carries a label. The open graph is the subgraph induced by the
open vertices, so a closed root belongs to no open component. A walk joining
two vertices in this graph has finite support, giving an open connectivity
event. On a countable graph the event that a fixed vertex belongs to an
infinite open component is measurable.

The four-color and five-color bounds apply to this event. In the five-color
model the root must have color `a` for simultaneous connection to infinity.
This gives an upper bound of half the ordinary site percolation probability.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped Classical

namespace TopComb.ColoredPercolation.Product

variable {V : Type*} (G : SimpleGraph V)

/-- The graph induced by the open vertices of a site configuration. -/
def sites (ω : V → Bool) : SimpleGraph {v // ω v = true} := G.induce {v | ω v = true}

/-- Site connectivity requires both endpoints to be open, including when they coincide. -/
def siteConnects (x y : V) : Set (V → Bool) :=
  {ω | ∃ (hx : ω x = true) (hy : ω y = true), (sites G ω).Reachable ⟨x, hx⟩ ⟨y, hy⟩}

/-- A site connection is witnessed by a walk whose entire support is open. -/
theorem siteConnects_iff (x y : V) (ω : V → Bool) :
    ω ∈ siteConnects G x y ↔ ∃ p : G.Walk x y, ∀ z ∈ p.support, ω z = true := by
  constructor
  · rintro ⟨hx, hy, ⟨p⟩⟩
    unfold sites at p
    let f := (SimpleGraph.Embedding.induce (G := G) {z | ω z = true}).toHom
    refine ⟨p.map f, ?_⟩
    intro z hz
    change z ∈ (p.map f).support at hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w, _, rfl⟩ := hz
    exact w.property
  · rintro ⟨p, hp⟩
    exact ⟨hp _ p.start_mem_support, hp _ p.end_mem_support,
      ⟨p.induce {z | ω z = true} hp⟩⟩

theorem siteConnects_upper (x y : V) : IsUpperSet (siteConnects G x y) := by
  intro ω η h hω
  obtain ⟨p, hp⟩ := (siteConnects_iff G x y ω).mp hω
  exact (siteConnects_iff G x y η).mpr ⟨p, fun z hz => Bool.le_iff_imp.mp (h z) (hp z hz)⟩

theorem siteConnects_open (x y : V) : IsOpen (siteConnects G x y) := by
  have he : siteConnects G x y =
      ⋃ p : G.Walk x y, ⋂ z ∈ {z | z ∈ p.support}, {ω : V → Bool | ω z = true} := by
    ext ω
    simp only [siteConnects_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [he]
  exact isOpen_iUnion fun p => p.support.finite_toSet.isOpen_biInter fun z _ =>
    (isOpen_discrete ({true} : Set Bool)).preimage
      (show Continuous (fun ω : V → Bool => ω z) from continuous_apply z)

/-- The root is open and its component in the induced graph is infinite. -/
def siteInfiniteCluster (x : V) : Set (V → Bool) :=
  {ω | ∃ hx : ω x = true,
    ((sites G ω).connectedComponentMk ⟨x, hx⟩).supp.Infinite}

/-- Equivalently, infinitely many vertices have open paths to the root. -/
theorem siteInfiniteCluster_iff (x : V) (ω : V → Bool) :
    ω ∈ siteInfiniteCluster G x ↔ Set.Infinite {y | ω ∈ siteConnects G x y} := by
  have he (hx : ω x = true) :
      {y | ω ∈ siteConnects G x y} =
        Subtype.val '' ((sites G ω).connectedComponentMk ⟨x, hx⟩).supp := by
    ext y
    constructor
    · rintro ⟨_, hy, hr⟩
      exact ⟨⟨y, hy⟩, ConnectedComponent.eq.mpr hr.symm, rfl⟩
    · rintro ⟨⟨z, hz⟩, hr, rfl⟩
      exact ⟨hx, hz, (ConnectedComponent.eq.mp hr).symm⟩
  constructor
  · rintro ⟨hx, hi⟩
    rw [he hx]
    exact hi.image Subtype.val_injective.injOn
  · intro hi
    obtain ⟨_, hx, _⟩ := hi.nonempty
    rw [he hx] at hi
    exact ⟨hx, Set.Infinite.of_image _ hi⟩

theorem siteInfiniteCluster_upper (x : V) : IsUpperSet (siteInfiniteCluster G x) := by
  intro ω η h hω
  rw [siteInfiniteCluster_iff] at hω ⊢
  exact hω.mono fun y hy => siteConnects_upper G x y h hy

/-- The root connects outside every finite vertex set. -/
theorem siteInfiniteCluster_eq (x : V) :
    siteInfiniteCluster G x = ⋂ s : Finset V, ⋃ y ∉ s, siteConnects G x y := by
  ext ω
  rw [siteInfiniteCluster_iff, Set.mem_iInter]
  constructor
  · intro h s
    obtain ⟨y, hy, hys⟩ := h.exists_notMem_finset s
    exact Set.mem_iUnion₂.mpr ⟨y, hys, hy⟩
  · intro h hf
    obtain ⟨y, hy, hys⟩ := Set.mem_iUnion₂.mp (h hf.toFinset)
    exact hy (hf.mem_toFinset.mpr hys)

/-- If a property requires a particular site to be open, then simultaneous
occurrence also requires the second independent fair bit at that site. -/
theorem maskedEvent_le_half_of_requires {U : Set (V → Bool)} (h : MeasurableSet U)
    (x : V) (hx : ∀ ω ∈ U, ω x = true) (q : unitInterval) :
    (maskedColors V q).real (maskedEvent U) ≤ (percolation V (halfRate q)).real U / 2 := by
  let A := (fun p : (V → Bool) × (V → Bool) => mask p.1 p.2) ⁻¹' U
  let B := {ω : V → Bool | ω x = true}
  have ha : ((percolation V q).prod (half V)).real A = (percolation V (halfRate q)).real U :=
    (mask_law q).measureReal_preimage h.nullMeasurableSet
  have hb : (half V).real B = 1 / 2 := by
    have hp := measurePreserving_eval_infinitePi (fun _ : V => Ber(true, false, fair)) x
    exact (hp.measureReal_preimage (measurableSet_singleton true).nullMeasurableSet).trans
      (bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp))
  have hs : MeasurableEquiv.prodAssoc ⁻¹' maskedEvent U ⊆ A ×ˢ B := by
    rintro ⟨⟨m, u⟩, v⟩ ⟨⟨hu, hv⟩, _⟩
    have hv' : m x && v x = true := hx _ hv
    exact ⟨hu, (Bool.and_eq_true _ _ |>.mp hv').2⟩
  have hp := measurePreserving_prodAssoc (percolation V q) (half V) (half V)
  rw [maskedColors, colors, ← hp.measureReal_preimage (measurable_maskedEvent h).nullMeasurableSet]
  refine (measureReal_mono hs).trans ?_
  rw [measureReal_prod_prod, ha, hb, ← div_eq_mul_one_div]

variable [Countable V]

theorem measurable_siteInfiniteCluster (x : V) : MeasurableSet (siteInfiniteCluster G x) := by
  rw [siteInfiniteCluster_eq]
  exact MeasurableSet.iInter fun _ =>
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => siteConnects_open G x _).measurableSet

/-- Four-color bounds for simultaneous membership of the root in three infinite
site clusters with color pairs `ab, ac, ad`. -/
theorem siteInfiniteCluster_bounds (x : V) :
    (half V).real (siteInfiniteCluster G x) ^ 3 ≤
      joint true (siteInfiniteCluster G x) (siteInfiniteCluster G x) (siteInfiniteCluster G x) ∧
    joint true (siteInfiniteCluster G x) (siteInfiniteCluster G x) (siteInfiniteCluster G x) ≤
      (half V).real (siteInfiniteCluster G x) ^ 2 :=
  cube_le_joint_le_square (measurable_siteInfiniteCluster G x) (siteInfiniteCluster_upper G x)

/-- The five-color joint site probability lies between the cube and half of
the ordinary probability at parameter `2α = q/2`. -/
theorem siteInfiniteCluster_masked_bounds (x : V) (q : unitInterval) :
    (percolation V (halfRate q)).real (siteInfiniteCluster G x) ^ 3 ≤
      (maskedColors V q).real (maskedEvent (siteInfiniteCluster G x)) ∧
    (maskedColors V q).real (maskedEvent (siteInfiniteCluster G x)) ≤
      (percolation V (halfRate q)).real (siteInfiniteCluster G x) / 2 :=
  ⟨(maskedEvent_bounds (measurable_siteInfiniteCluster G x) (siteInfiniteCluster_upper G x) q).1,
    maskedEvent_le_half_of_requires (measurable_siteInfiniteCluster G x) x
      (fun _ h => h.choose) q⟩

/-- The five-color site threshold is half of the ordinary site threshold
when the latter is at most one half. -/
theorem siteInfiniteCluster_critical (x : V) (hc : critical (siteInfiniteCluster G x) ≤ 1 / 2) :
    coloredCritical (siteInfiniteCluster G x) = critical (siteInfiniteCluster G x) / 2 :=
  coloredCritical_eq (measurable_siteInfiniteCluster G x) (siteInfiniteCluster_upper G x) hc

end TopComb.ColoredPercolation.Product
