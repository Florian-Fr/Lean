module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import TopComb.Nerve.OpenConvexNerve

/-!
# Two combs with a common point

The comb consists of the segment from `(0, -1)` to `(1, -1)` and of the teeth `{x} × [-1, 0]` for
`x = 0` and for `x = 1, 1/2, 1/3, …`. The double comb is the union of the comb and its image under
`p ↦ -p`; the two combs have only the origin in common, which is the end of the tooth at `x = 0`.

Both combs are contractible, and so is their intersection, but the double comb is not contractible
(`TopComb.ClosedCovers.not_contractibleSpace_doubleComb`). So the nerve theorem for finite closed
covers does not hold for all compact metric spaces
(`TopComb.ClosedCovers.not_nonempty_homotopyEquiv_nerve_halves`).

For the proof let `H` be a contraction. A path from the end of the tooth at `x = 1/n` to the other
comb passes through the segment at height `-1`. Points that are close to the origin have paths close
to that of the origin. So the origin cannot leave its place in the direction of one comb, since the
ends of the teeth of the other comb would have to follow it. Hence `H` contracts the space to the
origin and does not move the origin, and this is impossible by the same argument.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw-Hill, 1966, Chapter 1, Exercises.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, p. 1850.
-/

@[expose] public section

open Set Topology unitInterval Filter AbstractSimplicialComplex
open scoped ContinuousMap Pointwise

namespace TopComb.ClosedCovers

/-- The nerve of a family of nonempty sets is contractible if it has the same faces as the nerve of
a family of open convex sets with contractible union. -/
theorem contractibleSpace_nerve_of_convex {X ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ι → Set X} (hA : ∀ i, (A i).Nonempty) {U : ι → Set E} (hU : ∀ i, IsOpen (U i))
    (hconv : ∀ i, Convex ℝ (U i)) (hcontr : ContractibleSpace ↥(⋃ i, U i))
    (h : ∀ J : Finset ι, J.Nonempty → ((⋂ i ∈ J, A i).Nonempty ↔ (⋂ i ∈ J, U i).Nonempty)) :
    ContractibleSpace (nerve A hA).Realization := by
  obtain ⟨e⟩ := Nerve.nonempty_homotopyEquiv_iUnion_of_isOpen_of_convex
    (fun i => ⟨U i, hU i, (inter_eq_left.2 (subset_iUnion U i)).symm⟩) hconv
  have heq : (nerve A hA).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.nerve univ U := by
    ext J
    refine and_congr_right fun hJ => (h J hJ).trans ?_
    exact (and_iff_right (subset_univ _)).symm
  have h1 : ContractibleSpace (Nerve.Poly (PreAbstractSimplicialComplex.nerve univ U)) :=
    e.symm.contractibleSpace
  exact ((Nerve.realizationHomeomorph _).trans (Nerve.congrHomeomorph heq)).contractibleSpace

/-- **The comb**, with the teeth `{0} × [-1, 0]` and `{1/n} × [-1, 0]` for `n ≥ 1` on the segment
from `(0, -1)` to `(1, -1)`. -/
def comb : Set (ℝ × ℝ) :=
  {p | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0 ∧
    (p.2 = -1 ∨ p.1 = 0 ∨ ∃ n : ℕ, p.1 = 1 / ((n : ℝ) + 1))}

/-- **The double comb**: the comb and its image under `p ↦ -p`. -/
def doubleComb : Set (ℝ × ℝ) := comb ∪ -comb

theorem zero_mem_comb : (0 : ℝ × ℝ) ∈ comb :=
  ⟨⟨⟨le_rfl, zero_le_one⟩, neg_nonpos.2 zero_le_one, le_rfl⟩, Or.inr (Or.inl rfl)⟩

theorem tooth_mem_comb (n : ℕ) : ((1 / ((n : ℝ) + 1), 0) : ℝ × ℝ) ∈ comb :=
  ⟨⟨⟨by positivity, by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩,
    by norm_num⟩, Or.inr (Or.inr ⟨n, rfl⟩)⟩

theorem isClosed_comb : IsClosed comb := by
  have h : IsClosed (insert (0 : ℝ) (range fun n : ℕ => 1 / ((n : ℝ) + 1))) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range.isClosed
  have : comb = (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) ∩ ({p | p.2 = -1} ∪
      Prod.fst ⁻¹' insert (0 : ℝ) (range fun n : ℕ => 1 / ((n : ℝ) + 1))) := by
    ext p
    simp only [comb, mem_ofPred_eq, mem_inter_iff, mem_union, mem_preimage, mem_insert_iff,
      mem_range, eq_comm]
  rw [this]
  exact (isClosed_Icc.prod isClosed_Icc).inter
    ((isClosed_eq continuous_snd continuous_const).union (h.preimage continuous_fst))

/-- The two combs meet only at the origin. -/
theorem comb_inter_neg_comb : comb ∩ -comb = {0} := by
  ext p
  refine ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · obtain ⟨⟨h1, -⟩, -, h2⟩ := h.1
    obtain ⟨⟨h3, -⟩, -, h4⟩ := h'.1
    simp only [Prod.fst_neg, Prod.snd_neg] at h3 h4
    exact Prod.ext (by simp; linarith) (by simp; linarith)
  · rw [mem_singleton_iff.1 h]
    exact ⟨zero_mem_comb, by simpa using zero_mem_comb⟩

/-- The comb is contractible. -/
instance contractibleSpace_comb : ContractibleSpace comb := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨(0, -1), by simp [comb]⟩, ?_⟩
  let r : C(comb, comb) := ⟨fun p => ⟨(p.1.1, -1), ⟨p.2.1.1, by norm_num⟩, Or.inl rfl⟩, by fun_prop⟩
  have h1 : (ContinuousMap.id comb).Homotopic r :=
    ⟨⟨⟨fun q => ⟨(q.2.1.1, (1 - q.1) * q.2.1.2 - q.1),
      ⟨q.2.2.1.1, ?_⟩, ?_⟩, by fun_prop⟩, fun p => ?_, fun p => ?_⟩⟩
  · refine h1.trans ⟨⟨⟨fun q => ⟨((1 - q.1) * q.2.1.1, -1), ⟨⟨?_, ?_⟩, by norm_num⟩, Or.inl rfl⟩,
      by fun_prop⟩, fun p => ?_, fun p => ?_⟩⟩
    · exact mul_nonneg (by linarith [q.1.2.2]) q.2.2.1.1.1
    · nlinarith [q.1.2.1, q.1.2.2, q.2.2.1.1.1, q.2.2.1.1.2]
    · exact Subtype.ext (Prod.ext (by simp [r]) rfl)
    · exact Subtype.ext (Prod.ext (by simp) rfl)
  · obtain ⟨h, h'⟩ := q.2.2.1.2
    constructor <;> simp only <;> nlinarith [q.1.2.1, q.1.2.2]
  · rcases q.2.2.2 with h | h
    · left
      simp only [h]
      ring
    · exact Or.inr h
  · exact Subtype.ext (Prod.ext rfl (by simp))
  · exact Subtype.ext (Prod.ext rfl (by simp [r]))

/-! ### The double comb is not contractible -/

/-- A path in the double comb from the end of a tooth `{1/n} × [-1, 0]` to the opposite comb passes
through the segment at height `-1`. -/
theorem exists_snd_eq_neg_one {γ : I → ℝ × ℝ} (hγ : Continuous γ) (hmem : ∀ t, γ t ∈ doubleComb)
    {n : ℕ} (h0 : γ 0 = (1 / ((n : ℝ) + 1), 0)) {t : I} (ht : γ t ∈ -comb) :
    ∃ s ≤ t, (γ s).2 = -1 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  let v : ℝ := 1 / ((n : ℝ) + 3 / 2)
  have hv : 0 < v := by positivity
  have hneg : ∀ p : ℝ × ℝ, p ∈ -comb → p.1 ≤ 0 := fun p hp => by
    have := hp.1.1.1
    simp only [Prod.fst_neg] at this
    linarith
  obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc' (f := fun s => (γ s).1)
    (show (0 : I) ≤ t from t.2.1)
    (continuous_fst.comp hγ).continuousOn (show v ∈ Icc (γ t).1 (γ 0).1 from
      ⟨(hneg _ ht).trans hv.le, by
        rw [h0]
        exact one_div_le_one_div_of_le hn (by linarith)⟩)
  refine ⟨s, hs.2, ?_⟩
  simp only at hsv
  rcases hmem s with h | h
  · rcases h.2 with h | h | ⟨m, h⟩
    · exact h
    · exact absurd (hsv.symm.trans h) hv.ne'
    · have h2 : (n : ℝ) + 3 / 2 = m + 1 := by
        have h3 := hsv.symm.trans h
        simp only [v, one_div, inv_inj] at h3
        exact h3
      have h4 : (2 * n + 1 : ℝ) = 2 * m := by linarith
      norm_cast at h4
      omega
  · exact absurd (hneg _ h) (by rw [hsv]; exact not_le.2 hv)

theorem neg_mem_doubleComb {p : ℝ × ℝ} (h : p ∈ doubleComb) : -p ∈ doubleComb := by
  rcases h with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl h

/-- If a homotopy of the identity of the double comb keeps the origin close to height `0`, then it
does not move the origin into the comb below. -/
private theorem eq_zero_of_mem_comb (H : C(I × doubleComb, doubleComb)) (h0 : ∀ p, H (0, p) = p)
    {z : doubleComb} (hz : z.1 = 0) {t : I} (hsmall : ∀ s ≤ t, |(H (s, z)).1.2| < 1 / 2)
    (ht : (H (t, z)).1 ∈ comb) : (H (t, z)).1 = 0 := by
  by_contra hne
  have ht' : (H (t, z)).1 ∉ -comb := fun h =>
    hne (mem_singleton_iff.1 (comb_inter_neg_comb.subset ⟨ht, h⟩))
  let w : ℕ → doubleComb := fun n => ⟨-(1 / ((n : ℝ) + 1), 0), neg_mem_doubleComb
    (Or.inl (tooth_mem_comb n))⟩
  have hw : Tendsto w atTop (𝓝 z) := by
    rw [tendsto_subtype_rng, hz]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).prodMk_nhds
      (tendsto_const_nhds (x := (0 : ℝ)))
    simpa [w, ← Prod.mk_zero_zero] using this.neg
  have hU : IsOpen {p : doubleComb | ∀ s ∈ Iic t, (H (s, p)).1.2 < 1 / 2} := by
    have := (ContinuousMap.isOpen_setOfPred_mapsTo (isClosed_Iic (a := t)).isCompact
      (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const :
        IsOpen {q : doubleComb | q.1.2 < 1 / 2})).preimage
        (ContinuousMap.curry (H.comp ContinuousMap.prodSwap)).continuous
    exact this
  have hV : IsOpen {p : doubleComb | (H (t, p)).1 ∈ (-comb)ᶜ} :=
    (isClosed_comb.neg.isOpen_compl).preimage (by fun_prop)
  obtain ⟨n, hn1, hn2⟩ := ((hw.eventually (hU.mem_nhds fun s hs =>
    (abs_lt.1 (hsmall s hs)).2)).and (hw.eventually (hV.mem_nhds ht'))).exists
  obtain ⟨s, hs, hs1⟩ := exists_snd_eq_neg_one (γ := fun s => -(H (s, w n)).1) (by fun_prop)
    (fun s => neg_mem_doubleComb (H (s, w n)).2) (n := n) (by simp [h0, w]) (t := t) (by
      have := (H (t, w n)).2.resolve_right hn2
      simpa using this)
  have := hn1 s hs
  simp only [Prod.snd_neg] at hs1
  linarith

/-- **The double comb is not contractible.** -/
theorem not_contractibleSpace_doubleComb : ¬ ContractibleSpace doubleComb := by
  intro hcontr
  obtain ⟨c, ⟨H₀⟩⟩ := id_nullhomotopic doubleComb
  let H : C(I × doubleComb, doubleComb) := H₀.toContinuousMap
  have h0 : ∀ p, H (0, p) = p := H₀.apply_zero
  have h1 : ∀ p, H (1, p) = c := H₀.apply_one
  let z : doubleComb := ⟨0, Or.inl zero_mem_comb⟩
  let ν : C(doubleComb, doubleComb) := ⟨fun p => ⟨-p.1, neg_mem_doubleComb p.2⟩, by fun_prop⟩
  let H' : C(I × doubleComb, doubleComb) :=
    ν.comp (H.comp ⟨fun q => (q.1, ν q.2), by fun_prop⟩)
  have hνz : ν z = z := Subtype.ext (by simp [ν, z])
  have hH' : ∀ s, (H' (s, z)).1 = -(H (s, z)).1 := fun s => by
    change -(H (s, ν z)).1 = _
    rw [hνz]
  -- the origin does not move as long as it stays close to height `0`
  have key : ∀ t, (∀ s ≤ t, |(H (s, z)).1.2| < 1 / 2) → (H (t, z)).1 = 0 := fun t ht => by
    rcases (H (t, z)).2 with h | h
    · exact eq_zero_of_mem_comb H h0 rfl ht h
    · have := eq_zero_of_mem_comb H' (fun p => Subtype.ext (by simp [H', ν, h0])) (z := z) rfl
        (t := t) (fun s hs => by simpa [hH'] using ht s hs) (by rw [hH']; exact h)
      rwa [hH', neg_eq_zero] at this
  have hc : Continuous fun s => |(H (s, z)).1.2| := by fun_prop
  have hall : ∀ s, |(H (s, z)).1.2| < 1 / 2 := by
    by_contra! hex
    obtain ⟨t, ht, hmin⟩ := (isClosed_le continuous_const hc :
      IsClosed {s | 1 / 2 ≤ |(H (s, z)).1.2|}).isCompact.exists_isLeast hex
    have hlt : ∀ s < t, (H (s, z)).1 = 0 := fun s hs => key s fun s' hs' =>
      not_le.1 fun h => (hs'.trans_lt hs).not_ge (hmin h)
    have ht0 : t ≠ 0 := by
      rintro rfl
      norm_num [h0, z] at ht
    have hcl : t ∈ closure (Iio t) := by
      have hne : (Iio t).Nonempty := ⟨0, (show (0 : I) ≤ t from t.2.1).lt_of_ne' ht0⟩
      exact (closure_Iio' hne).ge self_mem_Iic
    have : (H (t, z)).1 = 0 := closure_minimal (s := Iio t) (t := {s | (H (s, z)).1 = 0}) hlt
      (isClosed_eq (by fun_prop) continuous_const) hcl
    norm_num [this] at ht
  have hc0 : c.1 = 0 := by rw [← h1 z]; exact key 1 fun s _ => hall s
  -- now move the ends of the teeth
  let w : ℕ → doubleComb := fun n => ⟨(1 / ((n : ℝ) + 1), 0), Or.inl (tooth_mem_comb n)⟩
  have hw : Tendsto w atTop (𝓝 z) := by
    rw [tendsto_subtype_rng]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).prodMk_nhds tendsto_const_nhds
  have hU : IsOpen {p : doubleComb | ∀ s ∈ (univ : Set I), |(H (s, p)).1.2| < 1 / 2} :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ
      (isOpen_lt (by fun_prop) continuous_const :
        IsOpen {q : doubleComb | |q.1.2| < 1 / 2})).preimage
        (ContinuousMap.curry (H.comp ContinuousMap.prodSwap)).continuous
  obtain ⟨n, hn⟩ := (hw.eventually (hU.mem_nhds fun s _ => hall s)).exists
  obtain ⟨s, -, hs⟩ := exists_snd_eq_neg_one (γ := fun s => (H (s, w n)).1) (by fun_prop)
    (fun s => (H (s, w n)).2) (n := n) (by simp [h0, w]) (t := 1) (by
      rw [h1, hc0]
      simpa using zero_mem_comb)
  have := hn s (mem_univ s)
  norm_num [hs] at this

/-! ### The cover by the two halves -/

/-- The two halves of the double comb. -/
def halves (b : Bool) : Set doubleComb := {p | (if b then -p.1 else p.1) ∈ comb}

theorem isClosed_halves (b : Bool) : IsClosed (halves b) := by
  cases b
  · exact isClosed_comb.preimage continuous_subtype_val
  · exact isClosed_comb.preimage (continuous_subtype_val.neg)

theorem iUnion_halves : ⋃ b, halves b = univ := by
  refine eq_univ_of_forall fun p => mem_iUnion.2 ?_
  rcases p.2 with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

theorem zero_mem_halves (b : Bool) : (⟨0, Or.inl zero_mem_comb⟩ : doubleComb) ∈ halves b := by
  cases b <;> simpa [halves] using zero_mem_comb

theorem halves_nonempty (b : Bool) : (halves b).Nonempty := ⟨_, zero_mem_halves b⟩

instance contractibleSpace_halves (b : Bool) : ContractibleSpace (halves b) := by
  cases b
  · exact (IsEmbedding.subtypeVal.homeomorphOfSubsetRange (s := comb) (by
      rw [Subtype.range_coe]
      exact subset_union_left)).contractibleSpace
  · exact (((Homeomorph.neg (ℝ × ℝ)).isEmbedding.comp
      (IsEmbedding.subtypeVal (p := (· ∈ doubleComb)))).homeomorphOfSubsetRange (s := comb)
        fun p hp => ⟨⟨-p, neg_mem_doubleComb (Or.inl hp)⟩, by simp⟩).contractibleSpace

/-- Every intersection of halves is contractible. -/
theorem contractibleSpace_biInter_halves (J : Finset Bool) (hJ : J.Nonempty) :
    ContractibleSpace ↥(⋂ b ∈ J, halves b) := by
  by_cases h : ∃ b, J = {b}
  · obtain ⟨b, rfl⟩ := h
    rw [show ⋂ b' ∈ ({b} : Finset Bool), halves b' = halves b by simp]
    infer_instance
  · have hf : false ∈ J ∧ true ∈ J := by
      obtain ⟨b, hb⟩ := hJ
      by_contra hne
      refine h ⟨b, Finset.eq_singleton_iff_unique_mem.2 ⟨hb, fun b' hb' => ?_⟩⟩
      cases b <;> cases b' <;> simp_all
    let x : ↥(⋂ b ∈ J, halves b) := ⟨_, mem_iInter₂.2 fun b _ => zero_mem_halves b⟩
    have : Unique ↥(⋂ b ∈ J, halves b) := ⟨⟨x⟩, fun y => by
      have h1 := mem_iInter₂.1 y.2 false hf.1
      have h2 := mem_iInter₂.1 y.2 true hf.2
      exact Subtype.ext (Subtype.ext (comb_inter_neg_comb.subset ⟨h1, h2⟩))⟩
    infer_instance

/-- The nerve of the cover by the two halves is a segment, so it is contractible. -/
theorem contractibleSpace_nerve_halves :
    ContractibleSpace (nerve halves halves_nonempty).Realization := by
  refine contractibleSpace_nerve_of_convex halves_nonempty (U := fun _ : Bool => (univ : Set ℝ))
    (fun _ => isOpen_univ) (fun _ => convex_univ) ?_ fun J _ => ?_
  · rw [iUnion_const]
    exact (Homeomorph.Set.univ ℝ).contractibleSpace
  · exact iff_of_true ⟨_, mem_iInter₂.2 fun b _ => zero_mem_halves b⟩ (by simp)

/-- **The nerve theorem does not hold for closed covers of arbitrary spaces.** The double comb is a
compact subset of the plane. Its two halves are closed, both halves and their intersection are
contractible, and the double comb is not homotopy equivalent to the nerve, which is a segment. -/
theorem not_nonempty_homotopyEquiv_nerve_halves :
    ¬ Nonempty (doubleComb ≃ₕ (nerve halves halves_nonempty).Realization) := fun ⟨e⟩ =>
  have := contractibleSpace_nerve_halves
  not_contractibleSpace_doubleComb e.contractibleSpace

/-- The double comb is compact. -/
theorem isCompact_doubleComb : IsCompact doubleComb := by
  have : IsCompact comb := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_comb
    fun p hp => hp.1
  exact this.union this.neg

end TopComb.ClosedCovers
