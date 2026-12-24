module

public import TopComb.Homotopy.CofibrationGluing
public import TopComb.Simplicial.StraightLine
public import TopComb.Nerve.LevelN

/-!
# The nerve lemma for finite closed covers

Let `X` be covered by finitely many nonempty closed sets `A i`.

* `TopComb.Nerve.exists_homotopyEquiv_nerve_of_isClosed`: if all nonempty finite intersections of
  the sets `A i` are cofibrations in `X`, and the nonempty ones are contractible, then **`X` is
  homotopy equivalent to the nerve of the cover**, by a map that sends `A i` into the set
  `TopComb.Nerve.maximalCoord K {i}` of points of the nerve whose `i`-th barycentric coordinate is
  largest.
* `TopComb.Nerve.nonempty_homotopyEquiv_nerve_of_subcomplexes`: this holds for a CW complex that is
  covered by finitely many subcomplexes.

The nerve is itself covered by the closed sets `maximalCoord K {i}`. Their intersections
`maximalCoord K J` are cofibrations (`TopComb.Nerve.hasHomotopyExtensionProperty_maximalCoord`), and
contractible if `J` is a face (`TopComb.Nerve.contractibleSpace_maximalCoord`) and empty otherwise.
A map from `X` to the nerve that carries one cover into the other is therefore a homotopy
equivalence, by the gluing lemma for closed cofibrations.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Remark 15.22, p. 269.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Theorem 10.6.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Set TauCeti TopComb.Simplicial
  unitInterval
open scoped ContinuousMap

namespace TopComb.Nerve

universe u v

/-! ### The points with a largest coordinate -/

section MaximalCoord

variable {ι : Type v} (K : AbstractSimplicialComplex ι)

/-- The points of `|K|` at which every coordinate with index in `J` is a largest coordinate. -/
def maximalCoord (J : Finset ι) : Set K.Realization := {t | ∀ i ∈ J, ∀ j, t.1 j ≤ t.1 i}

variable {K}

theorem mem_maximalCoord {J : Finset ι} {t : K.Realization} :
    t ∈ maximalCoord K J ↔ ∀ i ∈ J, ∀ j, t.1 j ≤ t.1 i := Iff.rfl

/-- The intersection of the sets `maximalCoord K {i}` for `i ∈ J` is `maximalCoord K J`. -/
theorem biInter_maximalCoord (J : Finset ι) :
    ⋂ i ∈ J, maximalCoord K {i} = maximalCoord K J := by
  ext t
  simp [mem_maximalCoord]

private theorem continuous_coord (i : ι) : Continuous fun t : K.Realization => t.1 i :=
  (continuous_apply i).comp (continuous_realization_coe K)

/-- The set `maximalCoord K J` is closed. -/
theorem isClosed_maximalCoord (J : Finset ι) : IsClosed (maximalCoord K J) := by
  simp only [maximalCoord, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j =>
    isClosed_le (continuous_coord j) (continuous_coord i)

/-- Some coordinate of a point of `|K|` is positive. -/
private theorem exists_coord_pos (t : K.Realization) : ∃ j, 0 < t.1 j := by
  obtain ⟨j, hj⟩ := (K.isRelLowerSet_faces (K.support_mem t)).1
  exact ⟨j, Realization.pos_of_mem_support K t hj⟩

/-- At a point of `maximalCoord K J`, the coordinates with index in `J` are positive. -/
theorem subset_support_of_mem_maximalCoord {J : Finset ι} {t : K.Realization}
    (ht : t ∈ maximalCoord K J) : J ⊆ t.1.support := fun i hi => by
  obtain ⟨j, hj⟩ := exists_coord_pos t
  exact Finsupp.mem_support_iff.2 (hj.trans_le (ht i hi j)).ne'

/-- If the nonempty set `J` is not a face, then no point has all the coordinates with index in `J`
as largest coordinates. -/
theorem maximalCoord_eq_empty {J : Finset ι} (hJ : J.Nonempty) (hK : J ∉ K) :
    maximalCoord K J = ∅ :=
  eq_empty_of_forall_notMem fun t ht => hK
    ((K.isRelLowerSet_faces (K.support_mem t)).2 (subset_support_of_mem_maximalCoord ht) hJ)

variable [Finite ι]

private theorem finite_faces : K.faces.Finite := Set.toFinite _

/-- Every coordinate is a largest one on some set `maximalCoord K {i}`. -/
theorem iUnion_maximalCoord : ⋃ i, maximalCoord K {i} = univ := by
  refine eq_univ_of_forall fun t => ?_
  have : Nonempty ι := ⟨(exists_coord_pos t).choose⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => t.1 i
  exact mem_iUnion.2 ⟨i, fun k hk j => Finset.mem_singleton.1 hk ▸ hi j⟩

/-- If `J` is a face, `maximalCoord K J` is star-shaped with respect to the barycentre `b` of `J`:
the straight lines to `b` contract it, and along these lines the supports do not grow. -/
theorem exists_contraction_maximalCoord {J : Finset ι} (hJ : J ∈ K) :
    ∃ (b : maximalCoord K J) (H : (ContinuousMap.id (maximalCoord K J)).Homotopy (.const _ b)),
      b.1.1.support ⊆ J ∧ ∀ p, (H p).1.1.support ⊆ p.2.1.1.support := by
  classical
  have := Fintype.ofFinite ι
  have hne : J.Nonempty := (K.isRelLowerSet_faces hJ).1
  have hc : (0 : ℝ) < J.card := by exact_mod_cast hne.card_pos
  let w : ι → ℝ := fun i => if i ∈ J then (J.card : ℝ)⁻¹ else 0
  have hw : ∑ i, w i = 1 := by simp [w, hc.ne']
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    simp only [w]; split_ifs <;> positivity
  have hwm : ∀ i ∈ J, ∀ j, w j ≤ w i := fun i hi j => by
    simp only [w, hi, ite_true]; split_ifs <;> first | exact le_rfl | positivity
  have hsum : ∀ t : K.Realization, ∑ i, t.1 i = 1 := fun t => by
    rw [← Realization.sum_eq_one K t, Finsupp.sum_fintype _ _ fun _ => rfl]
  let H : I × maximalCoord K J → K.Realization := fun p =>
    realizationMk (Finsupp.equivFunOnFinite.symm
      fun i => (1 - (p.1 : ℝ)) * p.2.1.1 i + (p.1 : ℝ) * w i) p.2.1.1.support
      (K.support_mem p.2.1)
      (fun i => add_nonneg (mul_nonneg (sub_nonneg.2 p.1.2.2) (Realization.nonneg K _ i))
        (mul_nonneg p.1.2.1 (hw0 i)))
      (by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hw]
        ring)
      (fun i hi => by
        by_contra h
        have h1 : p.2.1.1 i = 0 := Finsupp.notMem_support_iff.1 h
        have h2 : i ∉ J := fun hiJ => h (subset_support_of_mem_maximalCoord p.2.2 hiJ)
        exact Finsupp.mem_support_iff.1 hi (by simp [h1, w, h2]))
  have hH : ∀ p i, (H p).1 i = (1 - (p.1 : ℝ)) * p.2.1.1 i + (p.1 : ℝ) * w i := fun _ _ => rfl
  have hHc : Continuous H := continuous_realization_of_finite_faces finite_faces fun i => by
    simp only [hH]
    have h1 : Continuous fun p : I × maximalCoord K J => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : I × maximalCoord K J => p.2.1.1 i :=
      (continuous_coord i).comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub h1).mul h2).add (h1.mul continuous_const)
  have hHm : ∀ p, H p ∈ maximalCoord K J := fun p i hi j => by
    rw [hH, hH]
    exact add_le_add (mul_le_mul_of_nonneg_left (p.2.2 i hi j) (sub_nonneg.2 p.1.2.2))
      (mul_le_mul_of_nonneg_left (hwm i hi j) p.1.2.1)
  have hwJ : (Finsupp.equivFunOnFinite.symm w).support ⊆ J := fun i hi => by
    by_contra h
    exact Finsupp.mem_support_iff.1 hi (by simp [w, h])
  let b : K.Realization := realizationMk (Finsupp.equivFunOnFinite.symm w) J hJ hw0
    (by rw [Finsupp.sum_fintype _ _ fun _ => rfl]; exact hw) hwJ
  have hb : b ∈ maximalCoord K J := hwm
  refine ⟨⟨b, hb⟩, {
    toFun := fun p => ⟨H p, hHm p⟩
    continuous_toFun := hHc.subtype_mk _
    map_zero_left := fun t => Subtype.ext (Subtype.ext (Finsupp.ext fun i => by
      change (H (0, t)).1 i = t.1.1 i
      rw [hH]; simp))
    map_one_left := fun t => Subtype.ext (Subtype.ext (Finsupp.ext fun i => by
      change (H (1, t)).1 i = w i
      rw [hH]; simp)) }, hwJ, fun p i hi => Finsupp.mem_support_iff.2 fun h => ?_⟩
  have h2 : i ∉ J := fun hiJ =>
    Finsupp.mem_support_iff.1 (subset_support_of_mem_maximalCoord p.2.2 hiJ) h
  refine Finsupp.mem_support_iff.1 hi ?_
  change (H p).1 i = 0
  rw [hH, h]
  simp [w, h2]

/-- The set `maximalCoord K J` is contractible if `J` is a face. -/
theorem contractibleSpace_maximalCoord {J : Finset ι} (hJ : J ∈ K) :
    ContractibleSpace (maximalCoord K J) :=
  let ⟨b, H, _⟩ := exists_contraction_maximalCoord hJ
  (contractible_iff_id_nullhomotopic _).2 ⟨b, ⟨H⟩⟩

/-- The largest coordinate. -/
private def maxCoord [Fintype ι] [Nonempty ι] (t : K.Realization) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => t.1 i

omit [Finite ι] in
private theorem le_maxCoord [Fintype ι] [Nonempty ι] (t : K.Realization) (i : ι) :
    t.1 i ≤ maxCoord t := Finset.le_sup' (fun i => t.1 i) (Finset.mem_univ i)

omit [Finite ι] in
private theorem maxCoord_pos [Fintype ι] [Nonempty ι] (t : K.Realization) : 0 < maxCoord t :=
  let ⟨j, hj⟩ := exists_coord_pos t
  hj.trans_le (le_maxCoord t j)

omit [Finite ι] in
private theorem continuous_maxCoord [Fintype ι] [Nonempty ι] :
    Continuous (maxCoord : K.Realization → ℝ) :=
  Continuous.finset_sup'_apply _ fun i _ => continuous_coord i

/-- For nonempty `J`, the set `maximalCoord K J` is a neighbourhood deformation retract: near this
set, the coordinates with index in `J` can be raised to the largest coordinate. The supports do not
grow during the deformation. -/
theorem exists_ndrPair_maximalCoord {J : Finset ι} (hJ : J.Nonempty) :
    ∃ N : NDRPair (maximalCoord K J), ∀ p, (N.deformation p).1.support ⊆ p.2.1.support := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty ι := ⟨hJ.choose⟩
  have hsum : ∀ t : K.Realization, ∑ i, t.1 i = 1 := fun t => by
    rw [← Realization.sum_eq_one K t, Finsupp.sum_fintype _ _ fun _ => rfl]
  have h0 : ∀ (t : K.Realization) i, 0 ≤ t.1 i := Realization.nonneg K
  -- the quotient of the smallest coordinate in `J` by the largest coordinate
  let q : K.Realization → ℝ := fun t => (J.inf' hJ fun i => t.1 i) / maxCoord t
  have hqc : Continuous q :=
    (Continuous.finset_inf'_apply hJ fun i _ => continuous_coord i).div continuous_maxCoord
      fun t => (maxCoord_pos t).ne'
  have hq0 : ∀ t, 0 ≤ q t := fun t =>
    div_nonneg (Finset.le_inf' _ _ fun i _ => h0 t i) (maxCoord_pos t).le
  have hqle : ∀ t, ∀ i ∈ J, q t * maxCoord t ≤ t.1 i := fun t i hi => by
    rw [div_mul_cancel₀ _ (maxCoord_pos t).ne']
    exact Finset.inf'_le _ hi
  have hq1 : ∀ t, q t ≤ 1 := fun t => (div_le_one (maxCoord_pos t)).2
    ((Finset.inf'_le _ hJ.choose_spec).trans (le_maxCoord t _))
  have hqm : ∀ t, q t = 1 ↔ t ∈ maximalCoord K J := fun t => by
    refine ⟨fun h i hi j => ?_, fun h => ?_⟩
    · have := hqle t i hi
      rw [h, one_mul] at this
      exact (le_maxCoord t j).trans this
    · refine (hq1 t).antisymm ((one_le_div (maxCoord_pos t)).2 ?_)
      exact Finset.sup'_le _ _ fun j _ => Finset.le_inf' _ _ fun i hi => h i hi j
  -- the raised coordinates
  let s : I × K.Realization → ℝ := fun p => p.1 * min 1 (2 * q p.2)
  have hs0 : ∀ p, 0 ≤ s p := fun p =>
    mul_nonneg p.1.2.1 (le_min zero_le_one (mul_nonneg zero_le_two (hq0 _)))
  have hs1 : ∀ p, s p ≤ 1 := fun p =>
    (mul_le_of_le_one_right p.1.2.1 (min_le_left _ _)).trans p.1.2.2
  have hsc : Continuous s := (continuous_subtype_val.comp continuous_fst).mul
    (continuous_const.min (continuous_const.mul (hqc.comp continuous_snd)))
  let r : I × K.Realization → ι → ℝ := fun p i =>
    if i ∈ J then p.2.1 i + s p * (maxCoord p.2 - p.2.1 i) else p.2.1 i
  have hrc : ∀ i, Continuous fun p => r p i := fun i => by
    have h1 : Continuous fun p : I × K.Realization => p.2.1 i :=
      (continuous_coord i).comp continuous_snd
    simp only [r]
    split_ifs
    · exact h1.add (hsc.mul ((continuous_maxCoord.comp continuous_snd).sub h1))
    · exact h1
  have hrt : ∀ p i, p.2.1 i ≤ r p i := fun p i => by
    simp only [r]
    split_ifs
    · exact le_add_of_nonneg_right (mul_nonneg (hs0 p) (sub_nonneg.2 (le_maxCoord _ i)))
    · exact le_rfl
  have hrM : ∀ p i, r p i ≤ maxCoord p.2 := fun p i => by
    have h := le_maxCoord p.2 i
    simp only [r]
    split_ifs
    · nlinarith [mul_le_mul_of_nonneg_right (hs1 p) (sub_nonneg.2 h)]
    · exact h
  have hR : ∀ p, 0 < ∑ i, r p i := fun p =>
    zero_lt_one.trans_le ((hsum p.2).symm.trans_le (Finset.sum_le_sum fun i _ => hrt p i))
  have hrs : ∀ p i, p.2.1 i = 0 → r p i = 0 := fun p i hi => by
    simp only [r]
    split_ifs with h
    · have h1 : q p.2 = 0 := by
        have := hqle p.2 i h
        rw [hi] at this
        exact le_antisymm (nonpos_of_mul_nonpos_left this (maxCoord_pos _)) (hq0 _)
      simp [s, h1, hi]
    · exact hi
  let D : I × K.Realization → K.Realization := fun p =>
    realizationMk (Finsupp.equivFunOnFinite.symm fun i => r p i / ∑ j, r p j) p.2.1.support
      (K.support_mem p.2)
      (fun i => div_nonneg ((h0 _ i).trans (hrt p i)) (hR p).le)
      (by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [← Finset.sum_div, div_self (hR p).ne'])
      (fun i hi => by
        by_contra h
        refine Finsupp.mem_support_iff.1 hi ?_
        simp [hrs p i (Finsupp.notMem_support_iff.1 h)])
  have hD : ∀ p i, (D p).1 i = r p i / ∑ j, r p j := fun _ _ => rfl
  have hDc : Continuous D := continuous_realization_of_finite_faces finite_faces fun i => by
    simp only [hD]
    exact (hrc i).div (continuous_finsetSum _ fun j _ => hrc j) fun p => (hR p).ne'
  have hDid : ∀ p, r p = p.2.1 → D p = p.2 := fun p h => Subtype.ext (Finsupp.ext fun i => by
    rw [hD, h, hsum, div_one])
  refine ⟨{
    control := ⟨fun t => ⟨min 1 (2 * (1 - q t)), le_min zero_le_one (by linarith [hq1 t]),
      min_le_left _ _⟩, (continuous_const.min
        (continuous_const.mul (continuous_const.sub hqc))).subtype_mk _⟩
    control_eq_zero_iff := fun t => by
      rw [← hqm, ← Subtype.coe_inj]
      change min 1 (2 * (1 - q t)) = 0 ↔ _
      constructor
      · intro h
        rcases min_choice 1 (2 * (1 - q t)) with h' | h' <;> rw [h'] at h <;> linarith
      · intro h
        simp [h]
    deformation := ⟨D, hDc⟩
    deformation_zero := fun t => hDid (0, t) (funext fun i => by simp [r, s])
    deformation_of_mem := fun {a t} ht => hDid (a, t) (funext fun i => by
      simp only [r]
      split_ifs with hi
      · have : maxCoord t = t.1 i :=
          (Finset.sup'_le _ _ fun j _ => ht i hi j).antisymm (le_maxCoord t i)
        simp [this]
      · rfl)
    deformation_one_mem := fun {t} ht i hi j => ?_ }, fun p i hi =>
      Finsupp.mem_support_iff.2 fun h => Finsupp.mem_support_iff.1 hi ?_⟩
  swap
  · change (D p).1 i = 0
    rw [hD, hrs p i h, zero_div]
  have hq : 1 < 2 * q t := by
    have h : min 1 (2 * (1 - q t)) < 1 := ht
    rcases min_lt_iff.1 h with h | h <;> linarith
  have hsone : s (1, t) = 1 := by simp [s, hq.le]
  change (D (1, t)).1 j ≤ (D (1, t)).1 i
  rw [hD, hD]
  refine div_le_div_of_nonneg_right ((hrM _ j).trans_eq ?_) (hR _).le
  simp only [r, hi, ite_true, hsone]
  ring

/-- **The inclusion of `maximalCoord K J` is a cofibration** for nonempty `J`. -/
theorem hasHomotopyExtensionProperty_maximalCoord {J : Finset ι} (hJ : J.Nonempty) :
    HasHomotopyExtensionProperty (maximalCoord K J) :=
  let ⟨N, _⟩ := exists_ndrPair_maximalCoord (K := K) hJ
  (nonempty_ndrPair_iff.1 ⟨N⟩).2

end MaximalCoord

/-! ### The nerve lemma -/

section NerveLemma

variable {X : Type u} [TopologicalSpace X] {ι : Type v} [Finite ι]

/-- **The map to the nerve.** If `X` is covered by finitely many zero sets `A i` of continuous
functions `X → [0, 1]`, then there is a map from `X` to the nerve that sends every point of `A i`
to a point whose `i`-th coordinate is largest. -/
theorem exists_map_nerve_mapsTo_maximalCoord {A : ι → Set X} (hA : ∀ i, (A i).Nonempty)
    (hcover : ⋃ i, A i = univ) (c : ι → C(X, I)) (hc : ∀ i x, c i x = 0 ↔ x ∈ A i) :
    ∃ f : C(X, (nerve A hA).Realization), ∀ i, MapsTo f (A i) (maximalCoord (nerve A hA) {i}) := by
  classical
  have := Fintype.ofFinite ι
  let T : Finset (Finset ι) := Finset.univ.filter fun τ => τ.Nonempty ∧ τ ∉ nerve A hA
  let m : X → I := fun x => T.inf fun τ => τ.sup fun i => c i x
  have hmc : Continuous m := Continuous.finset_inf_apply fun τ _ =>
    Continuous.finset_sup_apply fun i _ => (c i).continuous
  have hm0 : ∀ x, 0 < m x := fun x => by
    refine (Finset.lt_inf_iff (zero_lt_one : (0 : I) < 1)).2 fun τ hτ => ?_
    obtain ⟨-, hne, hτ⟩ := Finset.mem_filter.1 hτ
    by_contra h
    refine hτ ⟨hne, x, mem_iInter₂.2 fun i hi => (hc i x).1 ?_⟩
    exact le_antisymm ((Finset.le_sup (f := fun i => c i x) hi).trans (not_lt.1 h)) (nonneg' )
  let w : X → ι → ℝ := fun x i => max 0 ((m x : ℝ) - c i x)
  have hwc : ∀ i, Continuous fun x => w x i := fun i => continuous_const.max
    ((continuous_subtype_val.comp hmc).sub (continuous_subtype_val.comp (c i).continuous))
  have hw0 : ∀ x i, 0 ≤ w x i := fun x i => le_max_left _ _
  have hwA : ∀ i, ∀ x ∈ A i, w x i = m x := fun i x hx => by
    simp only [w, (hc i x).2 hx, Icc.coe_zero, sub_zero]
    exact max_eq_right (m x).2.1
  have hwm : ∀ x i, w x i ≤ m x := fun x i =>
    max_le (m x).2.1 (sub_le_self _ (c i x).2.1)
  have hW : ∀ x, 0 < ∑ i, w x i := fun x => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x)
    exact Finset.sum_pos' (fun i _ => hw0 x i) ⟨i, Finset.mem_univ i, by
      rw [hwA i x hi]; exact hm0 x⟩
  have hface : ∀ x, (Finset.univ.filter fun i => 0 < w x i) ∈ nerve A hA := fun x => by
    by_contra h
    have hne : (Finset.univ.filter fun i => 0 < w x i).Nonempty := by
      obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
        (g := w x) (by simpa using hW x)
      exact ⟨i, by simpa using hi⟩
    have hlt : ((Finset.univ.filter fun i => 0 < w x i).sup fun i => c i x) < m x :=
      (Finset.sup_lt_iff (hm0 x)).2 fun i hi => by
        have h1 : 0 < w x i := (Finset.mem_filter.1 hi).2
        rcases lt_max_iff.1 h1 with h2 | h2
        · exact (lt_irrefl _ h2).elim
        · exact Subtype.coe_lt_coe.1 (sub_pos.1 h2)
    exact hlt.not_ge (Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, h⟩))
  let f : X → (nerve A hA).Realization := fun x =>
    realizationMk (Finsupp.equivFunOnFinite.symm fun i => w x i / ∑ j, w x j) _ (hface x)
      (fun i => div_nonneg (hw0 x i) (hW x).le)
      (by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [← Finset.sum_div, div_self (hW x).ne'])
      (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, (hw0 x i).lt_of_ne fun h =>
        Finsupp.mem_support_iff.1 hi (by simp [← h])⟩)
  have hf : ∀ x i, (f x).1 i = w x i / ∑ j, w x j := fun _ _ => rfl
  refine ⟨⟨f, continuous_realization_of_finite_faces (Set.toFinite _) fun i => ?_⟩,
    fun i x hx k hk j => ?_⟩
  · simp only [hf]
    exact (hwc i).div (continuous_finsetSum _ fun j _ => hwc j) fun x => (hW x).ne'
  · obtain rfl := Finset.mem_singleton.1 hk
    change (f x).1 j ≤ (f x).1 k
    rw [hf, hf, hwA k x hx]
    exact div_le_div_of_nonneg_right (hwm x j) (hW x).le

/-- **The nerve lemma for closed cofibrations.** Let `X` be covered by finitely many nonempty closed
sets `A i`, such that the inclusion of every finite intersection of at least one of them is a
cofibration and every nonempty such intersection is contractible. Then `X` is homotopy equivalent to
the nerve of the cover, by a map that sends every point of `A i` to a point whose `i`-th barycentric
coordinate is largest. -/
theorem exists_homotopyEquiv_nerve_of_isClosed {A : ι → Set X} (hA : ∀ i, (A i).Nonempty)
    (hcl : ∀ i, IsClosed (A i)) (hcover : ⋃ i, A i = univ)
    (hcof : ∀ J : Finset ι, J.Nonempty → HasHomotopyExtensionProperty (⋂ i ∈ J, A i))
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, A i)) :
    ∃ e : X ≃ₕ (nerve A hA).Realization,
      ∀ i, MapsTo e (A i) (maximalCoord (nerve A hA) {i}) := by
  classical
  have hN : ∀ i, Nonempty (NDRPair (A i)) := fun i => nonempty_ndrPair_iff.2 ⟨hcl i, by
    simpa using hcof {i} (Finset.singleton_nonempty i)⟩
  let N := fun i => (hN i).some
  obtain ⟨f, hf⟩ := exists_map_nerve_mapsTo_maximalCoord hA hcover (fun i => (N i).control)
    fun i x => (N i).control_eq_zero_iff x
  have hfJ : ∀ J : Finset ι,
      MapsTo f (⋂ i ∈ J, A i) (⋂ i ∈ J, maximalCoord (nerve A hA) {i}) := fun J x hx =>
    mem_iInter₂.2 fun i hi => hf i (mem_iInter₂.1 hx i hi)
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_iUnion_eq_univ (f := f) hcover
    (iUnion_maximalCoord (K := nerve A hA)) hcl (fun i => isClosed_maximalCoord {i}) hcof
    (fun J hJ => by
      rw [biInter_maximalCoord]
      exact hasHomotopyExtensionProperty_maximalCoord hJ)
    fun J hJ => by
      by_cases hJN : J ∈ nerve A hA
      · have := hcontr J hJ (mem_nerve_iff.1 hJN).2
        have : ContractibleSpace ↥(⋂ i ∈ J, maximalCoord (nerve A hA) {i}) := by
          rw [biInter_maximalCoord]
          exact contractibleSpace_maximalCoord hJN
        exact isHomotopyEquivOn_of_contractibleSpace f (hfJ J)
      · have h1 : IsEmpty ↥(⋂ i ∈ J, A i) := isEmpty_coe_sort.2
          (not_nonempty_iff_eq_empty.1 fun h => hJN (mem_nerve_iff.2 ⟨hJ, h⟩))
        have h2 : IsEmpty ↥(⋂ i ∈ J, maximalCoord (nerve A hA) {i}) := by
          rw [biInter_maximalCoord, maximalCoord_eq_empty hJ hJN]
          infer_instance
        exact ⟨(Homeomorph.empty (X := ↥(⋂ i ∈ J, A i))
          (Y := ↥(⋂ i ∈ J, maximalCoord (nerve A hA) {i}))).toHomotopyEquiv,
            fun x => isEmptyElim x⟩
  refine ⟨e, fun i x hx => ?_⟩
  have := hf i hx
  rwa [← he] at this

open Topology in
/-- **The nerve lemma for CW complexes.** Let a CW complex `X` be covered by finitely many nonempty
subcomplexes `A i`, such that every nonempty intersection of them is contractible. Then `X` is
homotopy equivalent to the nerve of the cover. -/
theorem nonempty_homotopyEquiv_nerve_of_subcomplexes [T2Space X] {D : Set X}
    [RelCWComplex (univ : Set X) D] (A : ι → RelCWComplex.Subcomplex (univ : Set X))
    (hA : ∀ i, (A i : Set X).Nonempty) (hcover : ⋃ i, (A i : Set X) = univ)
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, (A i : Set X)).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, (A i : Set X))) :
    Nonempty (X ≃ₕ (nerve (fun i => (A i : Set X)) hA).Realization) :=
  let ⟨e, _⟩ := exists_homotopyEquiv_nerve_of_isClosed hA (fun i => (A i).closed) hcover
    (fun _ hJ => hasHomotopyExtensionProperty_biInter_subcomplex A hJ) hcontr
  ⟨e⟩

end NerveLemma

end TopComb.Nerve
