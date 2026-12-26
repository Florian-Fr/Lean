module

public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The Bergman fan of a matroid

The **Bergman fan** of a matroid `M` is the set of the vectors `w` such that `w` attains its minimum
on every circuit at least twice (`TopComb.MatroidGeometry.bergmanFan`). It is the tropical linear
space of `M`. With the maximum in place of the minimum one gets the set of the vectors `-w`.

* `TopComb.MatroidGeometry.IsMaxWeightBase`: the bases of maximal weight; they are the bases of the
  initial matroid of `w`.
* `TopComb.MatroidGeometry.IsMaxWeightBase.isBasis_superlevel`: a base of maximal weight contains a
  basis of every superlevel set of `w`: **the greedy algorithm**.
* `TopComb.MatroidGeometry.mem_bergmanFan_iff_isFlat`: `w` is in the Bergman fan if and only if the
  superlevel sets of `w` are flats.
* `TopComb.MatroidGeometry.mem_bergmanFan_iff_exists_isMaxWeightBase`: `w` is in the Bergman fan if
  and only if every element is in a base of maximal weight, that is, if the initial matroid has no
  loops.

## References

* B. Sturmfels, *Solving systems of polynomial equations*, 2002.
* F. Ardila and C. J. Klivans, *The Bergman complex of a matroid and phylogenetic trees*, 2006.
* E. M. Feichtner and B. Sturmfels, *Matroid polytopes, nested sets and Bergman fans*, 2005.
-/

@[expose] public section

open Set Matroid

namespace TopComb.MatroidGeometry

variable {α : Type*} {M : Matroid α} {w : α → ℝ}

/-! ### The definition -/

/-- **The Bergman fan** of a matroid: the vectors that attain their minimum on every circuit at
least twice. -/
def bergmanFan (M : Matroid α) : Set (α → ℝ) :=
  {w | ∀ C, M.IsCircuit C → ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ w a = w b ∧ ∀ c ∈ C, w a ≤ w c}

/-- The superlevel set `{a ∈ M.E | t ≤ w a}`. -/
def superlevel (M : Matroid α) (w : α → ℝ) (t : ℝ) : Set α := {a | a ∈ M.E ∧ t ≤ w a}

theorem mem_superlevel {t : ℝ} {a : α} : a ∈ superlevel M w t ↔ a ∈ M.E ∧ t ≤ w a := Iff.rfl

/-- **The Bergman fan in terms of flats**: `w` is in the Bergman fan if and only if its superlevel
sets are flats. -/
theorem mem_bergmanFan_iff_isFlat [M.Finitary] :
    w ∈ bergmanFan M ↔ ∀ t, M.IsFlat (superlevel M w t) := by
  constructor
  · intro h t
    rw [isFlat_iff_closure_eq]
    refine subset_antisymm (fun e he => ?_)
      (M.subset_closure _ fun a (ha : a ∈ superlevel M w t) => ha.1)
    by_contra heS
    obtain ⟨C, hCS, hC, heC⟩ := exists_isCircuit_of_mem_closure he heS
    have hwe : w e < t := lt_of_not_ge fun h' => heS ⟨hC.subset_ground heC, h'⟩
    obtain ⟨a, ha, b, hb, hab, hwab, hmin⟩ := h C hC
    have key : ∀ c ∈ C, c ≠ e → t ≤ w c := fun c hc hce =>
      ((mem_insert_iff.1 (hCS hc)).resolve_left hce).2
    by_cases hae : a = e
    · exact absurd (hmin e heC) (not_le.2 (hwe.trans_le (hwab ▸ key b hb (hae ▸ hab.symm))))
    · exact absurd (hmin e heC) (not_le.2 (hwe.trans_le (key a ha hae)))
  · intro h C hC
    obtain ⟨a, ha, hmin⟩ := hC.finite.toFinset.exists_min_image w (hC.finite.toFinset_nonempty.2
      hC.nonempty)
    rw [Finite.mem_toFinset] at ha
    replace hmin : ∀ c ∈ C, w a ≤ w c := fun c hc => hmin c (hC.finite.mem_toFinset.2 hc)
    by_contra! hcon
    obtain ⟨t, hat, ht⟩ : ∃ t, w a < t ∧ ∀ c ∈ C \ {a}, t ≤ w c := by
      rcases (C \ {a}).eq_empty_or_nonempty with h0 | hne
      · exact ⟨w a + 1, by linarith, fun c hc => by simp [h0] at hc⟩
      · have hf : (C \ {a}).Finite := hC.finite.subset sdiff_subset
        obtain ⟨b, hb, hb'⟩ := hf.toFinset.exists_min_image w (hf.toFinset_nonempty.2 hne)
        rw [Finite.mem_toFinset] at hb
        refine ⟨w b, lt_of_le_of_ne (hmin b hb.1) fun h' => ?_, fun c hc =>
          hb' c (hf.mem_toFinset.2 hc)⟩
        obtain ⟨c, hc, hc'⟩ := hcon a ha b hb.1 (fun h => hb.2 h.symm) h'
        exact absurd (hmin c hc) (not_le.2 hc')
    have h1 : C \ {a} ⊆ superlevel M w t := fun c hc => ⟨hC.subset_ground hc.1, ht c hc⟩
    have h2 := M.closure_subset_closure h1 (hC.mem_closure_sdiff_singleton_of_mem ha)
    rw [(h t).closure] at h2
    exact absurd h2.2 (not_le.2 hat)

/-- A matroid whose Bergman fan is not empty has no loops. -/
theorem loopless_of_mem_bergmanFan (hw : w ∈ bergmanFan M) : M.Loopless := by
  refine loopless_iff_forall_isCircuit.2 fun C hC => ?_
  obtain ⟨a, ha, b, hb, hab, -⟩ := hw C hC
  exact ⟨a, ha, b, hb, hab⟩

/-- The Bergman fan is invariant under positive multiples and the addition of constant vectors. -/
theorem smul_add_const_mem_bergmanFan (hw : w ∈ bergmanFan M) {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    (fun a => s * w a + c) ∈ bergmanFan M := fun C hC => by
  obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := hw C hC
  exact ⟨a, ha, b, hb, hab, by simp only [h1], fun d hd => by
    have := mul_le_mul_of_nonneg_left (h2 d hd) hs
    simpa using this⟩

theorem isClosed_bergmanFan [M.Finitary] : IsClosed (bergmanFan M) := by
  have : bergmanFan M = ⋂ (C) (_ : M.IsCircuit C), ⋃ a ∈ C, ⋃ b ∈ C, ⋃ (_ : a ≠ b),
      {w : α → ℝ | w a = w b ∧ ∀ c ∈ C, w a ≤ w c} := by
    ext w
    simp only [bergmanFan, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
  rw [this]
  refine isClosed_iInter fun C => isClosed_iInter fun hC => ?_
  refine hC.finite.isClosed_biUnion fun a _ => hC.finite.isClosed_biUnion fun b _ =>
    isClosed_iUnion_of_finite fun _ => ?_
  rw [show {w : α → ℝ | w a = w b ∧ ∀ c ∈ C, w a ≤ w c} =
    {w : α → ℝ | w a = w b} ∩ ⋂ c ∈ C, {w : α → ℝ | w a ≤ w c} by ext; simp]
  exact (isClosed_eq (continuous_apply a) (continuous_apply b)).inter (isClosed_biInter fun c _ =>
    isClosed_le (continuous_apply a) (continuous_apply c))

/-! ### Bases of maximal weight -/

section Weight

variable [Fintype α]

/-- The weight of a set: the sum of the coordinates of `w` in the set. -/
noncomputable def setWeight (w : α → ℝ) (B : Set α) : ℝ := ∑ e, B.indicator w e

/-- The number of elements of a set as a sum. -/
theorem sum_indicator_one (S : Set α) : ∑ e, S.indicator (1 : α → ℝ) e = S.ncard := by
  classical
  simp only [indicator_apply, Pi.one_apply]
  rw [Finset.sum_boole, ncard_eq_toFinset_card']
  congr 2
  ext
  simp

omit [Fintype α] in
/-- An independent set has at most `r(S)` elements in `S`. -/
theorem ncard_inter_le_toNat_eRk [Finite α] {I : Set α} (hI : M.Indep I) (S : Set α) :
    (I ∩ S).ncard ≤ (M.eRk S).toNat := by
  refine ENat.toNat_le_toNat ?_ (M.eRk_ne_top_iff.2 (M.isRkFinite_set _))
  rw [← (hI.subset inter_subset_left).eRk_eq_encard]
  exact M.eRk_mono inter_subset_right

theorem setWeight_insert_sdiff_singleton {B : Set α} {e f : α} (he : e ∉ B) (hf : f ∈ B) :
    setWeight w (insert e (B \ {f})) = setWeight w B + w e - w f := by
  classical
  have h1 : (insert e (B \ {f})).indicator w =
      B.indicator w + ({e} : Set α).indicator w - ({f} : Set α).indicator w := by
    funext x
    by_cases hxe : x = e
    · subst hxe
      have : x ≠ f := fun h => he (h ▸ hf)
      simp [he, this]
    · by_cases hxf : x = f
      · subst hxf
        simp [hxe, hf]
      · by_cases hxB : x ∈ B <;> simp [hxe, hxf, hxB]
  have h2 : ∀ a, ∑ x, ({a} : Set α).indicator w x = w a := fun a => by
    simp [indicator_apply]
  simp only [setWeight, h1, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h2]

/-- The bases of maximal weight; they are the bases of the initial matroid of `w`. -/
structure IsMaxWeightBase (M : Matroid α) (w : α → ℝ) (B : Set α) : Prop where
  isBase : M.IsBase B
  le : ∀ B', M.IsBase B' → setWeight w B' ≤ setWeight w B

theorem exists_isMaxWeightBase (M : Matroid α) (w : α → ℝ) : ∃ B, IsMaxWeightBase M w B := by
  obtain ⟨B, hB, h⟩ := (toFinite {B | M.IsBase B}).exists_maximalFor (setWeight w) _ M.exists_isBase
  exact ⟨B, hB, fun B' hB' => (le_total _ _).elim id fun h' => h hB' h'⟩

/-- In the fundamental circuit of `e` with respect to a base of maximal weight, `e` has minimal
weight. -/
theorem IsMaxWeightBase.le_of_mem_fundCircuit {B : Set α} (hB : IsMaxWeightBase M w B) {e b : α}
    (he : e ∈ M.E) (heB : e ∉ B) (hb : b ∈ M.fundCircuit e B) : w e ≤ w b := by
  by_cases hbe : b = e
  · rw [hbe]
  have hbB : b ∈ B := (mem_insert_iff.1 (M.fundCircuit_subset_insert e B hb)).resolve_left hbe
  have hecl : e ∈ M.closure B := by rwa [hB.isBase.closure_eq]
  have h1 := hB.isBase.exchange_isBase_of_indep' hbB heB
    ((hB.isBase.indep.mem_fundCircuit_iff hecl heB).1 hb)
  rw [← insert_sdiff_singleton_comm (Ne.symm hbe)] at h1
  have h2 := hB.le _ h1
  rw [setWeight_insert_sdiff_singleton heB hbB] at h2
  linarith

/-- **The greedy algorithm**: a base of maximal weight contains a basis of every superlevel set. -/
theorem IsMaxWeightBase.isBasis_superlevel {B : Set α} (hB : IsMaxWeightBase M w B) (t : ℝ) :
    M.IsBasis (B ∩ superlevel M w t) (superlevel M w t) := by
  refine (hB.isBase.indep.subset inter_subset_left).isBasis_of_subset_of_subset_closure
    inter_subset_right fun e he => ?_
  by_cases heB : e ∈ B
  · exact M.mem_closure_of_mem ⟨heB, he⟩ (inter_subset_left.trans hB.isBase.subset_ground)
  · have hC := hB.isBase.fundCircuit_isCircuit he.1 heB
    refine M.closure_subset_closure ?_
      (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit e B))
    exact fun b hb => ⟨(mem_insert_iff.1 (M.fundCircuit_subset_insert e B hb.1)).resolve_left hb.2,
      hC.subset_ground hb.1, he.2.trans (hB.le_of_mem_fundCircuit he.1 heB hb.1)⟩

/-- **The Bergman fan in terms of bases**: `w` is in the Bergman fan if and only if every element of
the ground set is in a base of maximal weight, that is, the initial matroid of `w` has no loops. -/
theorem mem_bergmanFan_iff_exists_isMaxWeightBase :
    w ∈ bergmanFan M ↔ ∀ e ∈ M.E, ∃ B, IsMaxWeightBase M w B ∧ e ∈ B := by
  constructor
  · intro h e he
    obtain ⟨B, hB⟩ := exists_isMaxWeightBase M w
    by_cases heB : e ∈ B
    · exact ⟨B, hB, heB⟩
    have hecl : e ∈ M.closure B := by rwa [hB.isBase.closure_eq]
    obtain ⟨b, hb, hbe, hle⟩ : ∃ b ∈ M.fundCircuit e B, b ≠ e ∧ w b ≤ w e := by
      obtain ⟨a, ha, b, hb, hab, hwab, hmin⟩ := h _ (hB.isBase.fundCircuit_isCircuit he heB)
      have h' := hmin e (M.mem_fundCircuit e B)
      by_cases hae : a = e
      · exact ⟨b, hb, fun h => hab (hae.trans h.symm), hwab ▸ h'⟩
      · exact ⟨a, ha, hae, h'⟩
    have hbB : b ∈ B := (mem_insert_iff.1 (M.fundCircuit_subset_insert e B hb)).resolve_left hbe
    have h1 := hB.isBase.exchange_isBase_of_indep' hbB heB
      ((hB.isBase.indep.mem_fundCircuit_iff hecl heB).1 hb)
    rw [← insert_sdiff_singleton_comm (Ne.symm hbe)] at h1
    refine ⟨_, ⟨h1, fun B' hB' => (hB.le B' hB').trans ?_⟩, mem_insert _ _⟩
    rw [setWeight_insert_sdiff_singleton heB hbB]
    linarith
  · intro h C hC
    obtain ⟨a, ha, hmin⟩ := hC.finite.toFinset.exists_min_image w (hC.finite.toFinset_nonempty.2
      hC.nonempty)
    rw [Finite.mem_toFinset] at ha
    replace hmin : ∀ c ∈ C, w a ≤ w c := fun c hc => hmin c (hC.finite.mem_toFinset.2 hc)
    obtain ⟨B, hB, haB⟩ := h a (hC.subset_ground ha)
    obtain ⟨c, hc, hcB⟩ : ∃ c ∈ C \ {a}, c ∉ M.closure (B \ {a}) := by
      by_contra! hcon
      refine hB.isBase.indep.notMem_closure_sdiff_of_mem haB ?_
      have := M.closure_subset_closure hcon (hC.mem_closure_sdiff_singleton_of_mem ha)
      rwa [M.closure_closure] at this
    have hcB' : c ∉ B := fun h' => hcB (M.mem_closure_of_mem ⟨h', hc.2⟩
      (sdiff_subset.trans hB.isBase.subset_ground))
    have h1 : M.IsBase (insert c (B \ {a})) := hB.isBase.exchange_isBase_of_indep hcB'
      (((hB.isBase.indep.subset sdiff_subset).notMem_closure_iff_of_notMem (fun h' => hcB' h'.1)
        (hC.subset_ground hc.1)).1 hcB)
    have h2 := hB.le _ h1
    rw [setWeight_insert_sdiff_singleton hcB' haB] at h2
    exact ⟨a, ha, c, hc.1, fun h' => hc.2 h'.symm, le_antisymm (hmin c hc.1) (by linarith), hmin⟩

end Weight

end TopComb.MatroidGeometry
