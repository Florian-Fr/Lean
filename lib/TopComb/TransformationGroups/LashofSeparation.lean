module

public import TopComb.TransformationGroups.TwistedJoin

/-!
# Separation axioms for Milnor joins

The label in a fixed coordinate is continuous on the open set where
that weight is positive. To construct closed neighbourhoods in the whole
space, impose a positive lower bound on this weight.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopComb.Lashof

open MilnorJoin

variable {L : Type*} [TopologicalSpace L]

private theorem label_open (n : ℕ) {V : Set L} (hv : IsOpen V) :
    IsOpen {z : MilnorJoin L | ∃ h : 0 < z.weight n, z.label n h ∈ V} :=
  isOpen_generateFrom_of_mem ⟨n, .inr ⟨V, hv, rfl⟩⟩

/-- Hausdorffness is preserved by the countable Milnor join. -/
theorem t2_join (L : Type*) [TopologicalSpace L] [T2Space L] : T2Space (MilnorJoin L) := by
  refine ⟨fun x y h => ?_⟩
  by_cases hw : ∀ n, x.weight n = y.weight n
  · have hl : ¬∀ n hx hy, x.label n hx = y.label n hy := fun hl => h (MilnorJoin.ext hw hl)
    push Not at hl
    obtain ⟨n, hx, hy, hne⟩ := hl
    obtain ⟨U, V, hu, hv, hxU, hyV, hd⟩ := t2_separation hne
    refine ⟨_, _, label_open n hu, label_open n hv, ⟨hx, hxU⟩, ⟨hy, hyV⟩, disjoint_left.mpr ?_⟩
    rintro z ⟨hz, hzu⟩ ⟨_, hzv⟩
    exact disjoint_left.mp hd hzu hzv
  · obtain ⟨n, hn⟩ := not_forall.mp hw
    obtain ⟨U, V, hu, hv, hxU, hyV, hd⟩ := t2_separation hn
    exact ⟨_, _, hu.preimage (continuous_weight n), hv.preimage (continuous_weight n),
      hxU, hyV, disjoint_left.mpr fun _ h₁ h₂ => disjoint_left.mp hd h₁ h₂⟩

private theorem label_closed_nhds [RegularSpace L] {x : MilnorJoin L} {n : ℕ}
    (hx : 0 < x.weight n) {V : Set L} (hv : IsOpen V) (hxv : x.label n hx ∈ V) :
    ∃ T ∈ 𝓝 x, IsClosed T ∧
      T ⊆ {z : MilnorJoin L | ∃ h : 0 < z.weight n, z.label n h ∈ V} := by
  obtain ⟨C, hcn, hcc, hcv⟩ := exists_mem_nhds_isClosed_subset (hv.mem_nhds hxv)
  obtain ⟨D, hd, he⟩ := isClosed_induced_iff.mp (hcc.preimage (continuous_label n))
  have heq (z : MilnorJoin L) (hz : 0 < z.weight n) : z ∈ D ↔ z.label n hz ∈ C :=
    Set.ext_iff.mp he ⟨z, hz⟩
  have hdn : D ∈ 𝓝 x := by
    refine mem_of_superset ((label_open n isOpen_interior).mem_nhds
      ⟨hx, mem_interior_iff_mem_nhds.mpr hcn⟩) ?_
    rintro z ⟨hz, hzc⟩
    exact (heq z hz).mpr (interior_subset hzc)
  obtain ⟨r, hr, hrx⟩ := exists_between hx
  exact ⟨D ∩ {z | r ≤ z.weight n}, inter_mem hdn
      ((continuous_weight n).continuousAt (Ici_mem_nhds hrx)),
    hd.inter (isClosed_le continuous_const (continuous_weight n)),
    fun z hz => ⟨hr.trans_le hz.2, hcv ((heq z _).mp hz.1)⟩⟩

/-- Regularity is preserved by the countable Milnor join. -/
theorem regular_join (L : Type*) [TopologicalSpace L] [RegularSpace L] :
    RegularSpace (MilnorJoin L) := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs => ?_
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp hs
  suffices ∃ T ∈ 𝓝 x, IsClosed T ∧ T ⊆ U by
    obtain ⟨T, ht, hc, hu⟩ := this
    exact ⟨T, ht, hc, hu.trans hU⟩
  clear hU
  induction ho using GenerateOpen.rec with
  | basic s hs =>
    rcases hs with ⟨n, (⟨V, hv, rfl⟩ | ⟨V, hv, rfl⟩)⟩
    · obtain ⟨C, hcn, hcc, hcv⟩ :=
        exists_mem_nhds_isClosed_subset (hv.mem_nhds (show x.weight n ∈ V from hx))
      exact ⟨_, (continuous_weight n).continuousAt hcn, hcc.preimage (continuous_weight n),
        fun _ h => hcv h⟩
    · obtain ⟨h, hl⟩ := hx
      exact label_closed_nhds h hv hl
  | univ => exact ⟨_, univ_mem, isClosed_univ, Subset.rfl⟩
  | inter _ _ _ _ hu hv =>
    obtain ⟨C, hn, hc, hcu⟩ := hu hx.1
    obtain ⟨D, hm, hd, hdv⟩ := hv hx.2
    exact ⟨_, inter_mem hn hm, hc.inter hd, inter_subset_inter hcu hdv⟩
  | sUnion S _ ih =>
    obtain ⟨U, hus, hxu⟩ := mem_sUnion.mp hx
    obtain ⟨C, hn, hc, hcu⟩ := ih U hus hxu
    exact ⟨C, hn, hc, hcu.trans (subset_sUnion_of_mem hus)⟩

end TopComb.Lashof
