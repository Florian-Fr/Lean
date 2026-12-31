import RandomThresholds.LeadingForest

open Set Finset
noncomputable section

namespace RandomThresholds.LeadingPrefixes

variable {V : Type*} [DecidableEq V] (F : SimpleGraph V)

/-- A common vertex of two paths from one root occurs at the same
    index, by uniqueness of paths in an acyclic graph. -/
theorem shared_index (hF : F.IsAcyclic) {r u v : V}
    (p : F.Walk r u) (q : F.Walk r v) (hp : p.IsPath) (hq : q.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ q.length)
    (he : p.getVert i = q.getVert j) : i=j := by
  have hpi := p.getVert_mem_support i
  have hqj : p.getVert i ∈ q.support := he.symm ▸ q.getVert_mem_support j
  have hprefix := WitnessForest.common_vertex_same_prefix F hF p q hp hq
    (p.getVert i) hpi hqj
  have hlen := congrArg SimpleGraph.Walk.length hprefix
  have h1 : i = (p.takeUntil _ hpi).length := hp.getVert_injOn hi
    (p.length_takeUntil_le_length hpi) (p.getVert_length_takeUntil hpi).symm
  have h2 : j = (q.takeUntil _ hqj).length := hq.getVert_injOn hj
    (q.length_takeUntil_le_length hqj) (he.symm.trans (q.getVert_length_takeUntil hqj).symm)
  omega

/-- Exact same-root path overlap: the equality pattern on state slots
    is a common initial segment, and no additional identifications can
    occur in the two suffixes. -/
theorem shared_prefix_pattern (hF : F.IsAcyclic) {r u v : V}
    (p : F.Walk r u) (q : F.Walk r v) (hp : p.IsPath) (hq : q.IsPath) :
    ∃ t ≤ min p.length q.length,
      ∀ i j, i ≤ p.length → j ≤ q.length →
        (p.getVert i = q.getVert j ↔ i=j ∧ i≤t) := by
  classical
  let I := (range (min p.length q.length+1)).filter (fun i => p.getVert i = q.getVert i)
  have hI : I.Nonempty := ⟨0,by simp [I]⟩
  let t := I.max' hI
  have ht : t ∈ I := I.max'_mem hI
  have htp : t ≤ p.length := by have hh := (mem_filter.mp ht).1; rw [Finset.mem_range] at hh; omega
  have htq : t ≤ q.length := by have hh := (mem_filter.mp ht).1; rw [Finset.mem_range] at hh; omega
  have hte : p.getVert t = q.getVert t := (mem_filter.mp ht).2
  have hpt := p.getVert_mem_support t
  have hqt : p.getVert t ∈ q.support := hte.symm ▸ q.getVert_mem_support t
  have hpre := WitnessForest.common_vertex_same_prefix F hF p q hp hq (p.getVert t) hpt hqt
  have hlen : (p.takeUntil _ hpt).length = t := hp.getVert_injOn
    (p.length_takeUntil_le_length hpt) htp (p.getVert_length_takeUntil hpt)
  have hlenq : (q.takeUntil _ hqt).length = t := by
    rw [← hpre,hlen]
  refine ⟨t,le_min htp htq,?_⟩
  intro i j hi hj
  constructor
  · intro he
    have hij := shared_index F hF p q hp hq hi hj he
    subst j
    have hiI : i ∈ I := by
      apply mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega),he⟩
    exact ⟨rfl,I.le_max' _ hiI⟩
  · rintro ⟨rfl,hit⟩
    have hpi : i ≤ (p.takeUntil _ hpt).length := by rw [hlen]; exact hit
    have hqi : i ≤ (q.takeUntil _ hqt).length := by rw [hlenq]; exact hit
    rw [← p.getVert_takeUntil hpt hpi, ← q.getVert_takeUntil hqt hqi, hpre]

/-- The exact same-root equality pattern for both state vertex slots
    and state edge slots, with no edge reversals after branching. -/
theorem shared_prefix_edges (hF : F.IsAcyclic) {r u v : V}
    (p : F.Walk r u) (q : F.Walk r v) (hp : p.IsPath) (hq : q.IsPath) :
    ∃ t ≤ min p.length q.length,
      (∀ i j, i ≤ p.length → j ≤ q.length →
        (p.getVert i = q.getVert j ↔ i=j ∧ i≤t)) ∧
      ∀ i j, i < p.length → j < q.length →
        (s(p.getVert i,p.getVert (i+1)) = s(q.getVert j,q.getVert (j+1)) ↔ i=j ∧ i<t) := by
  obtain ⟨t,ht,h⟩ := shared_prefix_pattern F hF p q hp hq
  refine ⟨t,ht,h,?_⟩
  intro i j hi hj
  rw [Sym2.eq_iff, h i j hi.le hj.le, h (i+1) (j+1) (by omega) (by omega),
    h i (j+1) hi.le (by omega), h (i+1) j (by omega) hj.le]
  omega

/-- The union of two equal-root path edge sets has exactly the sum of
    their lengths minus their common initial segment length. -/
theorem shared_prefix_edge_count (hF : F.IsAcyclic) {r u v : V}
    (p : F.Walk r u) (q : F.Walk r v) (hp : p.IsPath) (hq : q.IsPath) :
    ∃ t ≤ min p.length q.length,
      (p.edges.toFinset ∪ q.edges.toFinset).card = p.length + q.length - t := by
  classical
  obtain ⟨t,ht,_,he⟩ := shared_prefix_edges F hF p q hp hq
  let e : ℕ → Sym2 V := fun i => s(p.getVert i,p.getVert (i+1))
  have heq : p.edges.toFinset ∩ q.edges.toFinset = (Finset.range t).image e := by
    ext z
    rcases z with ⟨a,b⟩
    simp only [Finset.mem_inter,List.mem_toFinset,Finset.mem_image,Finset.mem_range]
    rw [SimpleGraph.Walk.mk_mem_edges_iff_exists,SimpleGraph.Walk.mk_mem_edges_iff_exists]
    constructor
    · rintro ⟨⟨i,hi,hei⟩,⟨j,hj,hej⟩⟩
      exact ⟨i,((he i j hi hj).mp (hei.trans hej.symm)).2,hei⟩
    · rintro ⟨i,hi,hei⟩
      have hip : i < p.length := by omega
      have hiq : i < q.length := by omega
      exact ⟨⟨i,hip,hei⟩,⟨i,hiq,((he i i hip hiq).mpr ⟨rfl,hi⟩).symm.trans hei⟩⟩
  have hcard : ((Finset.range t).image e).card = t := by
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj hh
    have hil := Finset.mem_range.mp hi
    have hjl := Finset.mem_range.mp hj
    have hip : i<p.length := by omega
    have hjp : j<p.length := by omega
    change s(p.getVert i,p.getVert (i+1)) = s(p.getVert j,p.getVert (j+1)) at hh
    rw [Sym2.eq_iff] at hh
    rcases hh with ⟨h,_⟩|⟨h,h'⟩
    · exact hp.getVert_injOn hip.le hjp.le h
    · have h1 := hp.getVert_injOn hip.le (show j+1 ≤ p.length by omega) h
      have h2 := hp.getVert_injOn (show i+1 ≤ p.length by omega) hjp.le h'
      omega
  have hP : p.edges.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup (SimpleGraph.Walk.edges_nodup_of_support_nodup hp.support_nodup),
      SimpleGraph.Walk.length_edges]
  have hQ : q.edges.toFinset.card = q.length := by
    rw [List.toFinset_card_of_nodup (SimpleGraph.Walk.edges_nodup_of_support_nodup hq.support_nodup),
      SimpleGraph.Walk.length_edges]
  have hh := Finset.card_union_add_card_inter p.edges.toFinset q.edges.toFinset
  rw [heq,hcard,hP,hQ] at hh
  exact ⟨t,ht,by omega⟩

/-- Distinct fixed-root components have disjoint state slots,
    independently of the lengths of their traversed paths. -/
theorem distinct_root_slots {R : Set V} (hR : LeadingForest.RootSeparated R F)
    {a b u v : V} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b)
    (p : F.Walk a u) (q : F.Walk b v) (i j : ℕ) :
    p.getVert i ≠ q.getVert j := by
  intro h
  have hr : F.Reachable a (p.getVert i) :=
    ⟨p.takeUntil _ (p.getVert_mem_support i)⟩
  have hs : F.Reachable b (q.getVert j) :=
    ⟨q.takeUntil _ (q.getVert_mem_support j)⟩
  rw [← h] at hs
  exact hab (hR a ha b hb (hr.trans hs.symm))

end RandomThresholds.LeadingPrefixes
