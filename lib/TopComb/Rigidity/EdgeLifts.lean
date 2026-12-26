module

public import TopComb.Rigidity.EdgeContraction

/-!
# Lifts of minimal cycles along the contraction of an edge

* `TopComb.Rigidity.facetGraph F`: the graph whose edges are the pairs of vertices in a common
  member of the family `F` of finite sets, and `TopComb.Rigidity.vertexSet F`, the union of the
  members.
* `TopComb.Rigidity.IsEdgeLift d x u v c z`: let `x` be a minimal cycle on faces with `d` vertices,
  `uv` an edge of `x`, and `c` a minimal cycle whose faces are faces of the contraction of `x`. The
  *lift* `z` of `c` is a minimal cycle whose contraction is `c`, whose graph is contained in the
  graph of `x`, and whose faces are faces of `x` or contain `u` and `v`.
* `TopComb.Rigidity.exists_isEdgeLift`: such lifts exist.
* `TopComb.Rigidity.mem_span_edgeLifts`: a minimal cycle is the sum of such lifts and of boundaries
  of simplices with `d + 1` pairwise adjacent vertices.

## References

* A. Fogelsanger, *The generic rigidity of minimal cycles*, Ph.D. thesis, Cornell University, 1988.
* J. Cruickshank, B. Jackson and S. Tanigawa, *Global rigidity of triangulated manifolds*,
  arXiv:2204.02503.
-/

@[expose] public section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Rigidity

variable {V : Type*}

/-! ### The graph of a family of sets -/

/-- The graph of a family of finite sets: two vertices are adjacent if they are different elements
of a member of the family. -/
def facetGraph (F : Set (Finset V)) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ s ∈ F, a ∈ s ∧ b ∈ s
  symm := ⟨fun _ _ ⟨h, s, hs, ha, hb⟩ => ⟨h.symm, s, hs, hb, ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem facetGraph_adj {F : Set (Finset V)} {a b : V} :
    (facetGraph F).Adj a b ↔ a ≠ b ∧ ∃ s ∈ F, a ∈ s ∧ b ∈ s := Iff.rfl

/-- The set of vertices of a family of finite sets. -/
def vertexSet (F : Set (Finset V)) : Set V := {a | ∃ s ∈ F, a ∈ s}

theorem mem_vertexSet {F : Set (Finset V)} {a : V} : a ∈ vertexSet F ↔ ∃ s ∈ F, a ∈ s := Iff.rfl

theorem mem_support_filter {c : Finset V →₀ ZMod 2} {P : Finset V → Prop} [DecidablePred P]
    {s : Finset V} (h : s ∈ (c.filter P).support) : s ∈ c.support ∧ P s := by
  rwa [Finsupp.support_filter, Finset.mem_filter] at h

theorem finite_vertexSet (F : Finset (Finset V)) : (vertexSet (F : Set (Finset V))).Finite := by
  classical
  exact (F.biUnion id).finite_toSet.subset fun _ ⟨s, hs, ha⟩ => Finset.mem_biUnion.mpr ⟨s, hs, ha⟩

/-! ### Lifts -/

variable [LinearOrder V] {d : ℕ} {u v : V} {x c z : Finset V →₀ ZMod 2}

/-- The minimal cycle `z` is a *lift* of the cycle `c` along the contraction of the edge `uv` of
`x`: its contraction is `c`, its graph is contained in the graph of `x`, its faces are faces of `x`
or contain `u` and `v`, and there is a face of the second kind. -/
structure IsEdgeLift (d : ℕ) (x : Finset V →₀ ZMod 2) (u v : V) (c z : Finset V →₀ ZMod 2) :
    Prop where
  isMinimalChain : IsMinimalChain d z
  push_eq : pushTwo (contractVertex u v) z = c
  mem_or : ∀ s ∈ z.support, s ∈ x.support ∨ (u ∈ s ∧ v ∈ s)
  image_mem : ∀ s ∈ z.support, ¬ (u ∈ s ∧ v ∈ s) → s.image (contractVertex u v) ∈ c.support
  adj : ∀ s ∈ z.support, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (facetGraph (x.support : Set (Finset V))).Adj a b
  exists_mem : ∃ s ∈ z.support, u ∈ s ∧ v ∈ s

/-- Each minimal cycle in the contraction of an edge has a lift. -/
theorem exists_isEdgeLift (hx : IsMinimalChain d x) (huv : u ≠ v) {s₀ : Finset V}
    (hs₀ : s₀ ∈ x.support) (hu₀ : u ∈ s₀) (hv₀ : v ∈ s₀) (hc : IsMinimalChain d c)
    (hcy : c.support ⊆ (pushTwo (contractVertex u v) x).support) : ∃ z, IsEdgeLift d x u v c z := by
  classical
  set G := facetGraph (x.support : Set (Finset V)) with hG
  have hGuv : G.Adj u v := ⟨huv, s₀, hs₀, hu₀, hv₀⟩
  set f := contractVertex u v with hf
  set y := pushTwo f x with hy
  let E := x.filter fun s => s.image f ∈ c.support ∧ ¬ (u ∈ s ∧ v ∈ s)
  have hEx : E.support ⊆ x.support := fun s hs => (mem_support_filter hs).1
  have hE : ∀ s ∈ E.support, s.image f ∈ c.support ∧ ¬ (u ∈ s ∧ v ∈ s) := fun s hs =>
    (mem_support_filter hs).2
  have huc : ∀ t ∈ c.support, u ∉ t := fun t ht => notMem_of_mem_support_pushTwo huv (hcy ht)
  have hfE : pushTwo f E = c := by
    have h1 : ∀ z : Finset V →₀ ZMod 2,
        pushTwo f (z.filter fun s => s.image f ∈ c.support ∧ ¬ (u ∈ s ∧ v ∈ s)) =
          (pushTwo f z).filter fun t => t ∈ c.support := by
      intro z
      induction z using Finsupp.induction_linear with
      | zero => rw [Finsupp.filter_zero, map_zero, Finsupp.filter_zero]
      | add a b ha hb => rw [Finsupp.filter_add, map_add, ha, hb, map_add, Finsupp.filter_add]
      | single s a =>
        rw [pushTwo_single]
        by_cases hinj : u ∈ s ∧ v ∈ s
        · rw [Finsupp.filter_single_of_neg _ fun h => h.2 hinj, map_zero,
            pushFace_contractVertex_of_mem_of_mem huv hinj.1 hinj.2, smul_zero, Finsupp.filter_zero]
        · rw [pushFace_of_injOn ((injOn_contractVertex_iff huv).mpr hinj), Finsupp.smul_single]
          by_cases ht : s.image f ∈ c.support
          · rw [Finsupp.filter_single_of_pos _ ⟨ht, hinj⟩, Finsupp.filter_single_of_pos _ ht,
              pushTwo_single, pushFace_of_injOn ((injOn_contractVertex_iff huv).mpr hinj),
              Finsupp.smul_single]
          · rw [Finsupp.filter_single_of_neg _ fun h => ht h.1, Finsupp.filter_single_of_neg _ ht,
              map_zero]
    rw [h1 x]
    ext t
    by_cases ht : t ∈ c.support
    · rw [Finsupp.filter_apply_pos _ _ ht, apply_eq_one ht]
      exact apply_eq_one (hcy ht)
    · rw [Finsupp.filter_apply_neg _ _ ht, Finsupp.notMem_support_iff.mp ht]
  let z₀ := E + edgeHomotopy u v (bd (ZMod 2) E)
  have hz₀c : z₀ = c + bd (ZMod 2) (edgeHomotopy u v E) := by
    have h1 := bd_edgeHomotopy_add huv E
    rw [hfE] at h1
    calc z₀ = (E + c) + (c + edgeHomotopy u v (bd (ZMod 2) E)) := by
          rw [add_assoc, ← add_assoc c c, add_self_chain, zero_add]
      _ = c + bd (ZMod 2) (edgeHomotopy u v E) := by
          rw [← h1, add_add_add_comm, add_self_chain, add_zero, add_comm]
  have hbz : bd (ZMod 2) z₀ = 0 := by rw [hz₀c, map_add, bd_bd, hc.bd_eq_zero, add_zero]
  have hfz : pushTwo f z₀ = c := by
    rw [hz₀c, map_add, ← bd_pushTwo, pushTwo_edgeHomotopy huv, map_zero, add_zero]
    exact pushTwo_contractVertex_eq_self huc
  -- the faces of `z₀`
  have hbE : pushTwo f (bd (ZMod 2) E) = 0 := by rw [← bd_pushTwo, hfE, hc.bd_eq_zero]
  have hzs : ∀ s ∈ z₀.support, s ∈ E.support ∨ ∃ r ∈ (bd (ZMod 2) E).support, u ∈ r ∧ v ∉ r ∧
      s = insert v r := fun s hs => by
    rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
    · exact .inl h
    · exact .inr (exists_of_mem_support_edgeHomotopy h)
  have hzx : ∀ s ∈ z₀.support, s ∈ x.support ∨ (u ∈ s ∧ v ∈ s) := fun s hs => by
    rcases hzs s hs with h | ⟨r, -, hr, -, rfl⟩
    · exact .inl (hEx h)
    · exact .inr ⟨Finset.mem_insert_of_mem hr, Finset.mem_insert_self _ _⟩
  have hzcard : ∀ s ∈ z₀.support, s.card = d := fun s hs => by
    rcases hzs s hs with h | ⟨r, hr, -, hvr, rfl⟩
    · exact hx.card_eq s (hEx h)
    · obtain ⟨t, ht, w, hw, rfl⟩ := exists_of_mem_support_bd hr
      rw [Finset.card_insert_of_notMem hvr, Finset.card_erase_add_one hw, hx.card_eq t (hEx ht)]
  have hzG : ∀ s ∈ z₀.support, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b := by
    intro s hs a ha b hb hab
    rcases hzs s hs with h | ⟨r, hr, hur, hvr, rfl⟩
    · exact ⟨hab, s, hEx h, ha, hb⟩
    · obtain ⟨t, ht, w, hw, hwt⟩ := exists_of_mem_support_bd hr
      obtain ⟨t', ht', w', hw', hwt'⟩ := exists_of_mem_support_bd
        (insert_erase_mem_support huv hbE hr hur hvr)
      have hrt : ∀ a ∈ r, a ∈ t := fun a ha => Finset.mem_of_mem_erase (hwt ▸ ha)
      have hrt' : ∀ a ∈ insert v (r.erase u), a ∈ t' := fun a ha =>
        Finset.mem_of_mem_erase (hwt' ▸ ha)
      have hvb : ∀ b ∈ r, b ≠ v → G.Adj v b := fun b hb hbv => by
        by_cases hbu : b = u
        · exact hbu ▸ hGuv.symm
        · exact ⟨hbv.symm, t', hEx ht', hrt' _ (Finset.mem_insert_self _ _),
            hrt' _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbu, hb⟩))⟩
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hvb b ((Finset.mem_insert.mp hb).resolve_left hab.symm) hab.symm
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hvb a ha' hab).symm
        · exact ⟨hab, t, hEx ht, hrt a ha', hrt b hb'⟩
  -- a minimal cycle in `z₀` whose contraction is not zero
  obtain ⟨z, ⟨hzmin, hzz⟩, hz0⟩ : ∃ z ∈ {z | IsMinimalChain d z ∧ z.support ⊆ z₀.support},
      pushTwo f z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hle : Submodule.span (ZMod 2) {z | IsMinimalChain d z ∧ z.support ⊆ z₀.support} ≤
        LinearMap.ker (pushTwo f) := Submodule.span_le.mpr fun z hz => hcon z hz
    exact hc.ne_zero (hfz.symm.trans (hle (mem_span_isMinimalChain z₀ hzcard hbz)))
  have himage : ∀ s ∈ z₀.support, ¬ (u ∈ s ∧ v ∈ s) → s.image f ∈ c.support := fun s hs h => by
    rcases hzs s hs with h' | ⟨r, -, hr, -, rfl⟩
    · exact (hE s h').1
    · exact absurd ⟨Finset.mem_insert_of_mem hr, Finset.mem_insert_self _ _⟩ h
  have hfzc : pushTwo f z = c := by
    refine hc.eq_of_subset _ hz0 (fun t ht => ?_) (by rw [bd_pushTwo, hzmin.bd_eq_zero, map_zero])
    obtain ⟨s, hs, rfl, hcard⟩ := exists_of_mem_support_pushTwo ht
    exact himage s (hzz hs) ((injOn_contractVertex_iff huv).mp
      (Finset.injOn_of_card_image_eq hcard.symm))
  refine ⟨z, hzmin, hfzc, fun s hs => hzx s (hzz hs), fun s hs => himage s (hzz hs),
    fun s hs => hzG s (hzz hs), ?_⟩
  by_contra hcon
  push Not at hcon
  have := hx.eq_of_subset z hzmin.ne_zero (fun s hs =>
    (hzx s (hzz hs)).resolve_right fun h => hcon s hs h.1 h.2) hzmin.bd_eq_zero
  exact hcon s₀ (this ▸ hs₀) hu₀ hv₀

/-- The vertices of a lift are the vertices of the cycle and `u`. -/
theorem IsEdgeLift.vertexSet_eq (h : IsEdgeLift d x u v c z) (huv : u ≠ v) :
    vertexSet (z.support : Set (Finset V)) = insert u (vertexSet (c.support : Set (Finset V))) := by
  ext a
  constructor
  · rintro ⟨s, hs, ha⟩
    by_cases hau : a = u
    · exact .inl hau
    refine .inr ?_
    by_cases hsuv : u ∈ s ∧ v ∈ s
    · -- exchange `u`
      obtain ⟨s', hs', hne, w, hw, hww⟩ := exists_ne_of_bd_eq_zero h.isMinimalChain.bd_eq_zero hs
        hsuv.1
      have ha' : a ∈ s' := Finset.mem_of_mem_erase (hww ▸ Finset.mem_erase.mpr ⟨hau, ha⟩)
      refine ⟨_, h.image_mem s' hs' fun h' => hne ?_, Finset.mem_image.mpr
        ⟨a, ha', contractVertex_of_ne hau⟩⟩
      have h1 : s ⊆ s' := fun b hb => by
        by_cases hbu : b = u
        · exact hbu ▸ h'.1
        · exact Finset.mem_of_mem_erase (hww ▸ Finset.mem_erase.mpr ⟨hbu, hb⟩)
      exact (Finset.eq_of_subset_of_card_le h1 (by
        rw [h.isMinimalChain.card_eq s hs, h.isMinimalChain.card_eq s' hs'])).symm
    · exact ⟨_, h.image_mem s hs hsuv, Finset.mem_image.mpr ⟨a, ha, contractVertex_of_ne hau⟩⟩
  · obtain ⟨s₁, hs₁, hu₁, hv₁⟩ := h.exists_mem
    rintro (rfl | ⟨t, ht, hat⟩)
    · exact ⟨s₁, hs₁, hu₁⟩
    · rw [← h.push_eq] at ht
      obtain ⟨s, hs, rfl, -⟩ := exists_of_mem_support_pushTwo ht
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hat
      by_cases hbu : b = u
      · rw [hbu, contractVertex_self]
        exact ⟨s₁, hs₁, hv₁⟩
      · rw [contractVertex_of_ne hbu]
        exact ⟨s, hs, hb⟩

theorem IsEdgeLift.facetGraph_le (h : IsEdgeLift d x u v c z) {a b : V}
    (hab : (facetGraph (z.support : Set (Finset V))).Adj a b) :
    (facetGraph (x.support : Set (Finset V))).Adj a b := by
  obtain ⟨hab, s, hs, ha, hb⟩ := hab
  exact h.adj s hs a ha b hb hab

theorem IsEdgeLift.vertexSet_subset (h : IsEdgeLift d x u v c z) {s₀ : Finset V}
    (hs₀ : s₀ ∈ x.support) (hu₀ : u ∈ s₀) :
    vertexSet (z.support : Set (Finset V)) ⊆ vertexSet (x.support : Set (Finset V)) := by
  rintro a ⟨s, hs, ha⟩
  rcases h.mem_or s hs with h' | ⟨hu, -⟩
  · exact ⟨s, h', ha⟩
  · by_cases hau : a = u
    · exact hau ▸ ⟨s₀, hs₀, hu₀⟩
    · obtain ⟨-, t, ht, hat, -⟩ := h.adj s hs a ha u hu hau
      exact ⟨t, ht, hat⟩

theorem IsEdgeLift.notMem_vertexSet (h : IsEdgeLift d x u v c z) (huv : u ≠ v) :
    u ∉ vertexSet (c.support : Set (Finset V)) := fun ⟨_, ht, hut⟩ =>
  notMem_of_mem_support_pushTwo huv (h.push_eq ▸ ht) hut

/-- The edges of the contracted cycle come from edges of the lift. -/
theorem IsEdgeLift.adj_or (h : IsEdgeLift d x u v c z) {a b : V}
    (hab : (facetGraph (c.support : Set (Finset V))).Adj a b) :
    (facetGraph (z.support : Set (Finset V))).Adj a b ∨
      (a = v ∧ (facetGraph (z.support : Set (Finset V))).Adj u b) ∨
      (b = v ∧ (facetGraph (z.support : Set (Finset V))).Adj a u) := by
  obtain ⟨hab, t, ht, hat, hbt⟩ := hab
  rw [← h.push_eq] at ht
  obtain ⟨s, hs, rfl, -⟩ := exists_of_mem_support_pushTwo ht
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hat
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hbt
  by_cases hau : a' = u
  · by_cases hbu : b' = u
    · exact absurd (by rw [hau, hbu]) hab
    · subst hau
      rw [contractVertex_self, contractVertex_of_ne hbu] at hab ⊢
      exact .inr (.inl ⟨rfl, Ne.symm hbu, s, hs, ha', hb'⟩)
  · by_cases hbu : b' = u
    · subst hbu
      rw [contractVertex_self, contractVertex_of_ne hau] at hab ⊢
      exact .inr (.inr ⟨rfl, hau, s, hs, ha', hb'⟩)
    · rw [contractVertex_of_ne hau, contractVertex_of_ne hbu] at hab ⊢
      exact .inl ⟨hab, s, hs, ha', hb'⟩

/-- Two vertices `u ≠ v` of a face of a minimal cycle on faces with `d ≥ 3` vertices have at least
`d - 1` common neighbours. -/
theorem IsMinimalChain.exists_commonNeighbors (hz : IsMinimalChain d z) (hd : 3 ≤ d) (huv : u ≠ v)
    {s₁ : Finset V} (hs₁ : s₁ ∈ z.support) (hu₁ : u ∈ s₁) (hv₁ : v ∈ s₁) :
    ∃ C : Finset V, d ≤ C.card + 1 ∧ ∀ c ∈ C, (facetGraph (z.support : Set (Finset V))).Adj c u ∧
      (facetGraph (z.support : Set (Finset V))).Adj c v := by
  obtain ⟨w, hw⟩ : ((s₁.erase u).erase v).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv₁⟩),
      Finset.card_erase_of_mem hu₁, hz.card_eq s₁ hs₁]
    omega
  obtain ⟨hwv, hw⟩ := Finset.mem_erase.mp hw
  obtain ⟨hwu, hw⟩ := Finset.mem_erase.mp hw
  obtain ⟨s₂, hs₂, hne, w', hw', hww⟩ := exists_ne_of_bd_eq_zero hz.bd_eq_zero hs₁ hw
  have hu₂ : u ∈ s₂ := Finset.mem_of_mem_erase (hww ▸ Finset.mem_erase.mpr ⟨hwu.symm, hu₁⟩)
  have hv₂ : v ∈ s₂ := Finset.mem_of_mem_erase (hww ▸ Finset.mem_erase.mpr ⟨hwv.symm, hv₁⟩)
  refine ⟨((s₁ ∪ s₂).erase u).erase v, ?_, fun c hc => ?_⟩
  · have h1 : s₁.card < (s₁ ∪ s₂).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun h => hne ?_⟩)
      have h2 : s₂ ⊆ s₁ := by rw [h]; exact Finset.subset_union_right
      exact Finset.eq_of_subset_of_card_le h2 (by rw [hz.card_eq s₁ hs₁, hz.card_eq s₂ hs₂])
    rw [hz.card_eq s₁ hs₁] at h1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_union_left _ hv₁⟩),
      Finset.card_erase_of_mem (Finset.mem_union_left _ hu₁)]
    omega
  · obtain ⟨hcv, hc⟩ := Finset.mem_erase.mp hc
    obtain ⟨hcu, hc⟩ := Finset.mem_erase.mp hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ⟨⟨hcu, s₁, hs₁, hc, hu₁⟩, hcv, s₁, hs₁, hc, hv₁⟩
    · exact ⟨⟨hcu, s₂, hs₂, hc, hu₂⟩, hcv, s₂, hs₂, hc, hv₂⟩

/-! ### The decomposition of a minimal cycle -/

/-- The faces of the simplices that occur in the decomposition: if the faces `s` and `s - u + v`
belong to `x`, and `uv` is an edge, then the vertices of `s ∪ {v}` are pairwise adjacent. -/
theorem adj_of_mem_insert {s₀ : Finset V} (hs₀ : s₀ ∈ x.support) (hu₀ : u ∈ s₀) (hv₀ : v ∈ s₀)
    {s : Finset V} (hs : s ∈ x.support) (hvs : v ∉ s) (hs' : insert v (s.erase u) ∈ x.support)
    {a b : V} (ha : a ∈ insert v s) (hb : b ∈ insert v s) (hab : a ≠ b) :
    (facetGraph (x.support : Set (Finset V))).Adj a b := by
  have hvb : ∀ b ∈ s, (facetGraph (x.support : Set (Finset V))).Adj v b := fun b hb => by
    have hbv : v ≠ b := (ne_of_mem_of_not_mem hb hvs).symm
    by_cases hbu : b = u
    · exact ⟨hbv, s₀, hs₀, hv₀, hbu ▸ hu₀⟩
    · exact ⟨hbv, _, hs', Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbu, hb⟩)⟩
  rcases Finset.mem_insert.mp ha with rfl | ha'
  · exact hvb b ((Finset.mem_insert.mp hb).resolve_left hab.symm)
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact (hvb a ha').symm
    · exact ⟨hab, s, hs, ha', hb'⟩

/-- **The decomposition of a minimal cycle** along the edge `uv`: it is a sum of lifts of minimal
cycles in the contraction and of boundaries of simplices with vertex sets `s ∪ {v}`, where `s` and
`s - u + v` are faces of the cycle. -/
theorem mem_span_edgeLifts (hx : IsMinimalChain d x) (huv : u ≠ v) {s₀ : Finset V}
    (hs₀ : s₀ ∈ x.support) (hu₀ : u ∈ s₀) (hv₀ : v ∈ s₀) :
    x ∈ Submodule.span (ZMod 2) ({z | ∃ c, IsMinimalChain d c ∧ IsEdgeLift d x u v c z} ∪
      {z | ∃ s ∈ x.support, u ∈ s ∧ v ∉ s ∧ insert v (s.erase u) ∈ x.support ∧
        z = bdFace (ZMod 2) (insert v s)}) := by
  classical
  set f := contractVertex u v with hf
  set y := pushTwo f x with hy
  set R : Set (Finset V →₀ ZMod 2) := {z | ∃ c, IsMinimalChain d c ∧ IsEdgeLift d x u v c z} ∪
      {z | ∃ s ∈ x.support, u ∈ s ∧ v ∉ s ∧ insert v (s.erase u) ∈ x.support ∧
        z = bdFace (ZMod 2) (insert v s)} with hR
  have hby : bd (ZMod 2) y = 0 := by rw [hy, bd_pushTwo, hx.bd_eq_zero, map_zero]
  have hycard : ∀ t ∈ y.support, t.card = d := fun t ht => by
    obtain ⟨s, hs, -, hc⟩ := exists_of_mem_support_pushTwo ht
    rw [← hc, hx.card_eq s hs]
  -- a lift of the contracted cycle
  have hspan : ∀ w ∈ Submodule.span (ZMod 2) {z | IsMinimalChain d z ∧ z.support ⊆ y.support},
      ∃ z ∈ Submodule.span (ZMod 2) R, pushTwo f z = w ∧
        ∀ s ∈ z.support, s ∈ x.support ∨ (u ∈ s ∧ v ∈ s) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | zero => exact ⟨0, zero_mem _, map_zero _, fun s hs => by simp at hs⟩
    | mem c hc =>
      obtain ⟨z, hz⟩ := exists_isEdgeLift hx huv hs₀ hu₀ hv₀ hc.1 hc.2
      exact ⟨z, Submodule.subset_span (.inl ⟨c, hc.1, hz⟩), hz.push_eq, hz.mem_or⟩
    | add a b _ _ ha hb =>
      obtain ⟨z, h1, h2, h3⟩ := ha
      obtain ⟨z', h1', h2', h3'⟩ := hb
      refine ⟨z + z', add_mem h1 h1', by rw [map_add, h2, h2'], fun s hs => ?_⟩
      rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
      · exact h3 s h
      · exact h3' s h
    | smul a c _ hc =>
      obtain ⟨z, h1, h2, h3⟩ := hc
      exact ⟨a • z, Submodule.smul_mem _ _ h1, by rw [map_smul, h2], fun s hs =>
        h3 s (Finsupp.support_smul hs)⟩
  obtain ⟨z, hzR, hfz, hzx⟩ := hspan y (mem_span_isMinimalChain y hycard hby)
  -- the difference is a sum of boundaries of simplices
  have hbz : bd (ZMod 2) z = 0 := by
    have hle : Submodule.span (ZMod 2) R ≤ LinearMap.ker (bd (ZMod 2)) :=
      Submodule.span_le.mpr fun z hz => by
        rcases hz with ⟨c, -, hz⟩ | ⟨s, -, -, -, -, rfl⟩
        · exact hz.isMinimalChain.bd_eq_zero
        · exact bd_bdFace _ _
    exact hle hzR
  have hD0 : pushTwo f (x + z) = 0 := by rw [map_add, hfz, ← hy, add_self_chain]
  have hD : x + z = bd (ZMod 2) (edgeHomotopy u v (x + z)) := by
    have h := bd_edgeHomotopy_add huv (x + z)
    rw [map_add (bd (ZMod 2)) x z, hx.bd_eq_zero, hbz, add_zero, map_zero, add_zero] at h
    rw [h]
    exact (add_eq_left.mpr hD0).symm
  have hDx : ∀ s ∈ (x + z).support, s ∈ x.support ∨ (u ∈ s ∧ v ∈ s) := fun s hs => by
    rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
    · exact .inl h
    · exact hzx s h
  have hDR : x + z ∈ Submodule.span (ZMod 2) R := by
    rw [hD, edgeHomotopy, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases h : u ∈ s ∧ v ∉ s
    · rw [edgeHomotopyFace_of h.1 h.2, bd_single_one]
      refine Submodule.subset_span (.inr ⟨s, (hDx s hs).resolve_right fun h' => h.2 h'.2, h.1, h.2,
        ?_,
        rfl⟩)
      refine (hDx _ (insert_erase_mem_support huv hD0 hs h.1 h.2)).resolve_right fun h' => ?_
      rcases Finset.mem_insert.mp h'.1 with h'' | h''
      · exact huv h''
      · exact Finset.notMem_erase u s h''
    · rw [edgeHomotopyFace_eq_zero h, map_zero]
      exact zero_mem _
  have := add_mem hDR hzR
  rwa [add_assoc, add_self_chain, add_zero] at this

end TopComb.Rigidity
