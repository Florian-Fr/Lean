module

public import TopComb.WheelPartitions.Partners

/-!
# All quartering pairs form a compact connected family

The projection to the first cut has connected fibers. Within such a fiber,
the projection to the relative angle has interval image by monotonicity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Real
open scoped RealInnerProductSpace Topology

namespace TopComb.WheelPartitions.Cobweb

/-- Possible second cuts that bisect the measure. -/
def available (μ : Measure Plane) (l : Cut) := {z | other l z ∈ bis μ}

/-- A second cut with the required joint mass. -/
def partners (μ : Measure Plane) (l : Cut) :=
  {z | z ∈ available μ l ∧ joint μ l (other l z) = 1/4}

/-- A pair with both bisector conditions and the quarter condition. -/
def pairs (μ : Measure Plane) := {p : Cut × Angle × ℝ | p.1 ∈ bis μ ∧ p.2 ∈ partners μ p.1}

variable {μ : Measure Plane} [IsProbabilityMeasure μ] {l : Cut}

theorem compact_available (hμ : μ ≪ volume) (l : Cut) : IsCompact (available μ l) := by
  obtain ⟨B,hB⟩ := bounded_bis hμ
  exact (isCompact_univ.prod (isCompact_Icc (a := -B) (b := B))).of_isClosed_subset
    ((compact_bis hμ).isClosed.preimage (continuous_other.comp (Continuous.prodMk_right l)))
    fun z hz => ⟨mem_univ _,hB (other l z) hz⟩

theorem continuous_overlap (hμ : μ ≪ volume) :
    Continuous (fun p : Cut × Angle × ℝ => joint μ p.1 (other p.1 p.2)) :=
  (continuous_joint hμ).comp (continuous_fst.prodMk continuous_other)

theorem has_partner (hμ : μ ≪ volume) (hl : l ∈ bis μ) : (partners μ l).Nonempty := by
  have : ConnectedSpace Angle := isConnected_iff_connectedSpace.mp (isConnected_Icc pi_pos.le)
  have hs := connected_graph (compact_available hμ l)
    fun c => offset_connected hμ (turn l.1 c)
  have ha : (start,l.2) ∈ available μ l := by
    change other l _ ∈ bis μ
    rwa [show other l (start,l.2) = l from Prod.ext (Subtype.ext (turn_start _)) rfl]
  have hb : (finish,-l.2) ∈ available μ l := by
    change other l _ ∈ bis μ
    rw [show other l (finish,-l.2) = revCut l from Prod.ext (Subtype.ext (turn_finish _)) rfl]
    exact rev_bis hμ hl
  obtain ⟨z,hz,he⟩ := hs.2.intermediate_value hb ha
    (f := fun z => joint μ l (other l z))
    ((continuous_overlap hμ).comp (Continuous.prodMk_right l)).continuousOn
    (show (1:ℝ)/4 ∈ Icc _ _ by rw [at_start hl, at_finish hμ l]; norm_num)
  exact ⟨z,hz,he⟩

theorem connected_partners (hμ : μ ≪ volume) (hl : l ∈ bis μ) : IsConnected (partners μ l) := by
  have hc : IsCompact (partners μ l) := (compact_available hμ l).inter_right
    (isClosed_eq ((continuous_overlap hμ).comp (Continuous.prodMk_right l)) continuous_const)
  refine connected_fibers hc ⟨(has_partner hμ hl).image _, ?_⟩ ?_
  · have : Fact ((0:ℝ) ≤ π) := ⟨pi_pos.le⟩
    apply isPreconnected_iff_ordConnected.mpr
    constructor
    rintro _ ⟨⟨c,b⟩, ⟨hc, hj⟩,rfl⟩ _ ⟨⟨e,d⟩, ⟨he, hk⟩, rfl⟩ x hx
    obtain ⟨y,hy⟩ := (offset_connected hμ (turn l.1 x)).1
    have hm : other l (x,y) ∈ bis μ := hy
    exact ⟨(x,y),⟨hm,le_antisymm ((joint_decreasing hμ hl hc hm hx.1).trans_eq hj)
      (Eq.trans_le hk.symm (joint_decreasing hμ hl hm he hx.2))⟩,rfl⟩
  · intro c
    apply isPreconnected_iff_ordConnected.mpr
    constructor
    rintro b ⟨hb,hj⟩ d ⟨hd,_⟩ x hx
    have hm : other l (c,x) ∈ bis μ :=
      (isPreconnected_iff_ordConnected.mp (offset_connected hμ (turn l.1 c)).2).out hb hd hx
    exact ⟨hm,(common_normal hμ l hm hb).trans hj⟩

theorem compact_pairs (hμ : μ ≪ volume) : IsCompact (pairs μ) := by
  obtain ⟨B,hB⟩ := bounded_bis hμ
  have hc := (compact_bis hμ).isClosed
  apply ((compact_bis hμ).prod
    (isCompact_univ.prod (isCompact_Icc (a := -B) (b := B)))).of_isClosed_subset
  · exact (hc.preimage continuous_fst).inter
      ((hc.preimage continuous_other).inter (isClosed_eq (continuous_overlap hμ) continuous_const))
  · exact fun p hp => ⟨hp.1,mem_univ _,hB _ hp.2.1⟩

theorem connected_pairs (hμ : μ ≪ volume) : IsConnected (pairs μ) := by
  refine connected_fibers (compact_pairs hμ) ?_ ?_
  · have he : Prod.fst '' pairs μ = bis μ := by
      refine Subset.antisymm (image_subset_iff.mpr fun _ hp => hp.1) ?_
      intro l hl
      obtain ⟨z,hz⟩ := has_partner hμ hl
      exact ⟨(l,z),⟨hl,hz⟩,rfl⟩
    rw [he]
    exact connected_bis hμ
  · intro l
    by_cases hl : l ∈ bis μ
    · simpa [pairs,hl] using (connected_partners hμ hl).2
    · simp [pairs,hl, isPreconnected_empty]

end TopComb.WheelPartitions.Cobweb
