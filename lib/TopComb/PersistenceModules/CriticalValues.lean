module

public import TopComb.PersistenceModules.Decomposition
public import Mathlib.Order.Interval.Set.LinearOrder

/-!
# Persistence modules with finitely many critical values

A finite set `C` of indices of a linear order is a set of *critical values* of a persistence module
`V` (`HasCriticalValues V C`) if `V_t = 0` for all `t` before `C`, and the map `V_s → V_t` is an
isomorphism if there is no element of `C` in the half-open interval `(s, t]`. The persistent
homology of a filtered finite simplicial complex has this property.

* `HasCriticalValues.eq_Ico_or_eq_Ici`: the nonempty bars of every interval decomposition are
  half-open: `[b, d)` or `[b, ∞)` with `b, d ∈ C`.
* `HasCriticalValues.finite`: if `V` is pointwise finite-dimensional, there are finitely many
  nonempty bars.
* `HasCriticalValues.nonempty_iso_iff_rankMap_eq`: two pointwise finite-dimensional modules of this
  kind are isomorphic if and only if their structure maps have the same ranks (`rankMap`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Set
open scoped Classical

universe u v

namespace TopComb.PersistenceModules

variable {k : Type u} [Field k] {P : Type*} [LinearOrder P]

/-- The finite set `C` contains all critical values of the persistence module `V`: `V_t = 0` for all
`t` before `C`, and `V_s → V_t` is bijective if there is no `c ∈ C` with `s < c ≤ t`. -/
structure HasCriticalValues (V : P ⥤ ModuleCat.{v} k) (C : Finset P) : Prop where
  eq_zero {t : P} (h : ∀ c ∈ C, t < c) (x : V.obj t) : x = 0
  bijective {s t : P} (h : s ≤ t) (hC : ∀ c ∈ C, ¬ (s < c ∧ c ≤ t)) :
    Function.Bijective (structureMap V h)

namespace HasCriticalValues

variable {V : P ⥤ ModuleCat.{v} k} {C : Finset P} (hV : HasCriticalValues V C) {A : Type*}
  {I : A → Set P}

include hV

theorem mem_iff_mem (D : IntervalDecomposition V I) {s t : P} (h : s ≤ t)
    (hC : ∀ c ∈ C, ¬ (s < c ∧ c ≤ t)) (a : A) : s ∈ I a ↔ t ∈ I a := by
  have hb := hV.bijective h hC
  constructor
  · intro hs
    by_contra ht
    refine D.gen_ne_zero hs (hb.1 ?_)
    rw [D.structureMap_gen h hs, D.gen_of_notMem ht, map_zero]
  · intro ht
    obtain ⟨x, hx⟩ := hb.2 (D.gen t a)
    refine (D.mem_range_structureMap_iff h).1 ⟨x, hx⟩ a ?_
    rw [D.coord_gen_self ht]
    exact one_ne_zero

/-- Every index of a bar has a largest critical value below it, and that value is in the bar. -/
theorem exists_floor (D : IntervalDecomposition V I) {t : P} {a : A} (ht : t ∈ I a) :
    ∃ c ∈ C, c ≤ t ∧ c ∈ I a ∧ ∀ x, c ≤ x → x ≤ t → x ∈ I a := by
  have hne : (C.filter (· ≤ t)).Nonempty := by
    by_contra h
    refine D.gen_ne_zero ht (hV.eq_zero (fun c hc ↦ ?_) _)
    by_contra hct
    exact h ⟨c, Finset.mem_filter.2 ⟨hc, not_lt.1 hct⟩⟩
  obtain ⟨hc, hct⟩ := Finset.mem_filter.1 ((C.filter (· ≤ t)).max'_mem hne)
  have key (x : P) (hx : (C.filter (· ≤ t)).max' hne ≤ x) (hxt : x ≤ t) : x ∈ I a := by
    refine (hV.mem_iff_mem D hxt (fun c hc h ↦ ?_) a).2 ht
    exact (h.1.trans_le' hx).not_ge (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hc, h.2⟩))
  exact ⟨_, hc, hct, key _ le_rfl hct, key⟩

/-- The nonempty bars of a persistence module with finitely many critical values are half-open
intervals `[b, d)` or `[b, ∞)`, and their end points are critical values. -/
theorem eq_Ico_or_eq_Ici (D : IntervalDecomposition V I) (a : A) (ha : (I a).Nonempty) :
    ∃ b ∈ C, I a = Ici b ∨ ∃ d ∈ C, b < d ∧ I a = Ico b d := by
  have hconn := D.ordConnected a
  have hne : (C.filter (· ∈ I a)).Nonempty := by
    obtain ⟨t, ht⟩ := ha
    obtain ⟨c, hc, -, hcI, -⟩ := hV.exists_floor D ht
    exact ⟨c, Finset.mem_filter.2 ⟨hc, hcI⟩⟩
  set b := (C.filter (· ∈ I a)).min' hne with hb
  obtain ⟨hbC, hbI⟩ := Finset.mem_filter.1 ((C.filter (· ∈ I a)).min'_mem hne)
  have hlow {t : P} (ht : t ∈ I a) : b ≤ t := by
    obtain ⟨c, hc, hct, hcI, -⟩ := hV.exists_floor D ht
    exact (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hc, hcI⟩)).trans hct
  -- an index after `b` belongs to the bar if its largest critical value does
  have hup {t : P} (hbt : b ≤ t) (h : ∀ c ∈ C, b ≤ c → c ≤ t → c ∈ I a) : t ∈ I a := by
    have hne' : (C.filter (· ≤ t)).Nonempty := ⟨b, Finset.mem_filter.2 ⟨hbC, hbt⟩⟩
    obtain ⟨hc, hct⟩ := Finset.mem_filter.1 ((C.filter (· ≤ t)).max'_mem hne')
    have hbc := Finset.le_max' (C.filter (· ≤ t)) b (Finset.mem_filter.2 ⟨hbC, hbt⟩)
    refine (hV.mem_iff_mem D hct (fun c hc h ↦ ?_) a).1 (h _ hc hbc hct)
    exact h.1.not_ge (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hc, h.2⟩))
  refine ⟨b, hbC, ?_⟩
  by_cases hd : (C.filter fun c ↦ b ≤ c ∧ c ∉ I a).Nonempty
  · right
    obtain ⟨hdC, hbd, hdI⟩ := Finset.mem_filter.1 ((C.filter fun c ↦ b ≤ c ∧ c ∉ I a).min'_mem hd)
    refine ⟨_, hdC, lt_of_le_of_ne hbd fun h ↦ hdI (h ▸ hbI), Subset.antisymm (fun t ht ↦ ?_)
      fun t ht ↦ hup ht.1 fun c hc hbc hct ↦ ?_⟩
    · exact ⟨hlow ht, not_le.1 fun h ↦ hdI (hconn.out hbI ht ⟨hbd, h⟩)⟩
    · by_contra hcI
      exact (hct.trans_lt ht.2).not_ge (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hc, hbc, hcI⟩))
  · left
    refine Subset.antisymm (fun t ht ↦ hlow ht) fun t ht ↦ hup ht fun c hc hbc _ ↦ ?_
    by_contra hcI
    exact hd ⟨c, Finset.mem_filter.2 ⟨hc, hbc, hcI⟩⟩

/-- A pointwise finite-dimensional persistence module with finitely many critical values has
finitely many nonempty bars. -/
theorem finite (D : IntervalDecomposition V I) [IsPointwiseFinite V] :
    {a | (I a).Nonempty}.Finite := by
  refine ((C.finite_toSet.biUnion fun c _ ↦ D.finite_bars c)).subset fun a ha ↦ ?_
  obtain ⟨t, ht⟩ := ha
  obtain ⟨c, hc, -, hcI, -⟩ := hV.exists_floor D ht
  exact mem_biUnion hc hcI

/-- The canonical barcode of a pointwise finite-dimensional persistence module with finitely many
critical values is finite. -/
theorem finite_barIndex [IsPointwiseFinite V] : Finite (BarIndex V) := by
  have h := hV.finite (intervalDecomposition V)
  rwa [eq_univ_of_forall (s := {a | (barcode V a).Nonempty}) (barcode_nonempty V),
    finite_univ_iff] at h

end HasCriticalValues

/-- The rank of a structure map of a persistence module, as a number that is zero for `t < s`. -/
def rankMap (V : P ⥤ ModuleCat.{v} k) (s t : P) : ℕ :=
  if h : s ≤ t then finrank k (LinearMap.range (structureMap V h)) else 0

theorem rankMap_eq {V : P ⥤ ModuleCat.{v} k} [IsPointwiseFinite V] {A : Type*} {I : A → Set P}
    (D : IntervalDecomposition V I) {s t : P} (h : s ≤ t) :
    rankMap V s t = {a | s ∈ I a ∧ t ∈ I a}.ncard := by
  rw [rankMap, dite_eq_left h, D.finrank_range_structureMap]

section Count

variable {A B : Type*} {I : A → Set P} {J : B → Set P}

private theorem ncard_start (hI : ∀ a, (I a).OrdConnected) (hfin : ∀ t, {a | t ∈ I a}.Finite)
    {x b t : P} (hxb : x ≤ b) (hbt : b ≤ t) :
    {a | b ∈ I a ∧ t ∈ I a ∧ ∀ y ∈ some x, y ∉ I a}.ncard =
      {a | b ∈ I a ∧ t ∈ I a}.ncard - {a | x ∈ I a ∧ t ∈ I a}.ncard := by
  have hsub : {a | x ∈ I a ∧ t ∈ I a} ⊆ {a | b ∈ I a ∧ t ∈ I a} := fun a ha ↦
    ⟨(hI a).out ha.1 ha.2 ⟨hxb, hbt⟩, ha.2⟩
  rw [← ncard_sdiff hsub ((hfin t).subset fun a ha ↦ ha.2)]
  congr 1
  ext a
  simp only [Option.mem_some_iff, forall_eq', mem_ofPred_eq, mem_sdiff]
  tauto

private theorem ncard_start_end (hI : ∀ a, (I a).OrdConnected) (hfin : ∀ t, {a | t ∈ I a}.Finite)
    (o : Option P) {b t d : P} (hbt : b ≤ t) (htd : t ≤ d) :
    {a | (b ∈ I a ∧ t ∈ I a ∧ ∀ x ∈ o, x ∉ I a) ∧ d ∉ I a}.ncard =
      {a | b ∈ I a ∧ t ∈ I a ∧ ∀ x ∈ o, x ∉ I a}.ncard -
        {a | b ∈ I a ∧ d ∈ I a ∧ ∀ x ∈ o, x ∉ I a}.ncard := by
  have hsub : {a | b ∈ I a ∧ d ∈ I a ∧ ∀ x ∈ o, x ∉ I a} ⊆
      {a | b ∈ I a ∧ t ∈ I a ∧ ∀ x ∈ o, x ∉ I a} := fun a ha ↦
    ⟨ha.1, (hI a).out ha.1 ha.2.1 ⟨hbt, htd⟩, ha.2.2⟩
  rw [← ncard_sdiff hsub ((hfin b).subset fun a ha ↦ ha.1)]
  congr 1
  ext a
  simp only [mem_ofPred_eq, mem_sdiff]
  tauto

/-- The number of bars that contain `b` and `t` but not `o` (if there is such an index) is
determined by the numbers of bars that contain two given indices. -/
private theorem ncard_start_eq (hI : ∀ a, (I a).OrdConnected) (hJ : ∀ a, (J a).OrdConnected)
    (hIfin : ∀ t, {a | t ∈ I a}.Finite) (hJfin : ∀ t, {a | t ∈ J a}.Finite)
    (h : ∀ s t, s ≤ t → {a | s ∈ I a ∧ t ∈ I a}.ncard = {a | s ∈ J a ∧ t ∈ J a}.ncard)
    (o : Option P) {b t : P} (ho : ∀ x ∈ o, x ≤ b) (hbt : b ≤ t) :
    {a | b ∈ I a ∧ t ∈ I a ∧ ∀ x ∈ o, x ∉ I a}.ncard =
      {a | b ∈ J a ∧ t ∈ J a ∧ ∀ x ∈ o, x ∉ J a}.ncard := by
  cases o with
  | none => simpa using h b t hbt
  | some x =>
    have hxb : x ≤ b := ho x rfl
    rw [ncard_start hI hIfin hxb hbt, ncard_start hJ hJfin hxb hbt, h b t hbt,
      h x t (hxb.trans hbt)]

/-- The number of bars that contain `b` and `t` but neither `o` nor `d` is determined by the numbers
of bars that contain two given indices. -/
private theorem ncard_start_end_eq (hI : ∀ a, (I a).OrdConnected) (hJ : ∀ a, (J a).OrdConnected)
    (hIfin : ∀ t, {a | t ∈ I a}.Finite) (hJfin : ∀ t, {a | t ∈ J a}.Finite)
    (h : ∀ s t, s ≤ t → {a | s ∈ I a ∧ t ∈ I a}.ncard = {a | s ∈ J a ∧ t ∈ J a}.ncard)
    (o : Option P) {b t d : P} (ho : ∀ x ∈ o, x ≤ b) (hbt : b ≤ t) (htd : t ≤ d) :
    {a | (b ∈ I a ∧ t ∈ I a ∧ ∀ x ∈ o, x ∉ I a) ∧ d ∉ I a}.ncard =
      {a | (b ∈ J a ∧ t ∈ J a ∧ ∀ x ∈ o, x ∉ J a) ∧ d ∉ J a}.ncard := by
  rw [ncard_start_end hI hIfin o hbt htd, ncard_start_end hJ hJfin o hbt htd,
    ncard_start_eq hI hJ hIfin hJfin h o ho hbt,
    ncard_start_eq hI hJ hIfin hJfin h o ho (hbt.trans htd)]

end Count

namespace HasCriticalValues

variable {V W : P ⥤ ModuleCat.{v} k} {C C' : Finset P} {A : Type*} {I : A → Set P}

theorem mono (hV : HasCriticalValues V C) (h : C ⊆ C') : HasCriticalValues V C' where
  eq_zero ht := hV.eq_zero fun c hc ↦ ht c (h hc)
  bijective hst hC := hV.bijective hst fun c hc ↦ hC c (h hc)

/-- The critical value before `b`, if there is one. -/
private def pred (C : Finset P) (b : P) : Option P := (C.filter (· < b)).max

private theorem pred_lt {b x : P} (hx : x ∈ pred C b) : x < b :=
  (Finset.mem_filter.1 (Finset.mem_of_max hx)).2

private theorem exists_pred {b c : P} (hc : c ∈ C) (hcb : c < b) : ∃ x ∈ pred C b, c ≤ x := by
  obtain ⟨x, hx⟩ := Finset.max_of_mem (Finset.mem_filter.2 ⟨hc, hcb⟩ : c ∈ C.filter (· < b))
  exact ⟨x, hx, Finset.le_max_of_eq (Finset.mem_filter.2 ⟨hc, hcb⟩) hx⟩

private theorem start_eq (D : IntervalDecomposition V I) {a : A} {b b' : P} (hb' : b' ∈ C)
    (hb'a : b' ∈ I a) (hlow : ∀ t ∈ I a, b' ≤ t) (hb : b ∈ I a)
    (ho : ∀ x ∈ pred C b, x ∉ I a) : b' = b := by
  refine (hlow b hb).eq_of_not_lt fun hlt ↦ ?_
  obtain ⟨x, hx, hbx⟩ := exists_pred hb' hlt
  exact ho x hx ((D.ordConnected a).out hb'a hb ⟨hbx, (pred_lt hx).le⟩)

private theorem eq_Ici_iff (hV : HasCriticalValues V C) (D : IntervalDecomposition V I) {b m : P}
    (hbm : b ≤ m) (hm : ∀ c ∈ C, c ≤ m) (a : A) :
    I a = Ici b ↔ b ∈ I a ∧ m ∈ I a ∧ ∀ x ∈ pred C b, x ∉ I a := by
  constructor
  · intro h
    rw [h]
    exact ⟨self_mem_Ici, hbm, fun x hx ↦ not_le.2 (pred_lt hx)⟩
  · rintro ⟨hb, hma, ho⟩
    obtain ⟨b', hb'C, h | ⟨d, hdC, hbd, h⟩⟩ := hV.eq_Ico_or_eq_Ici D a ⟨b, hb⟩
    · rw [h, start_eq D hb'C (h ▸ self_mem_Ici) (fun t ht ↦ by rw [h] at ht; exact ht) hb ho]
    · rw [h] at hma
      exact absurd (hm d hdC) (not_le.2 hma.2)

private theorem eq_Ico_iff (hV : HasCriticalValues V C) (D : IntervalDecomposition V I) {b d t : P}
    (hbt : b ≤ t) (htd : t < d) (ht : ∀ c ∈ C, c < d → c ≤ t) (a : A) :
    I a = Ico b d ↔ (b ∈ I a ∧ t ∈ I a ∧ ∀ x ∈ pred C b, x ∉ I a) ∧ d ∉ I a := by
  constructor
  · intro h
    rw [h]
    exact ⟨⟨⟨le_rfl, hbt.trans_lt htd⟩, ⟨hbt, htd⟩, fun x hx h ↦ (pred_lt hx).not_ge h.1⟩,
      fun h ↦ lt_irrefl _ h.2⟩
  · rintro ⟨⟨hb, hta, ho⟩, hd⟩
    obtain ⟨b', hb'C, h | ⟨d', hdC, hbd, h⟩⟩ := hV.eq_Ico_or_eq_Ici D a ⟨b, hb⟩
    · rw [h] at hd hb
      exact absurd ((mem_Ici.1 hb).trans (hbt.trans htd.le)) hd
    · obtain rfl := start_eq D hb'C (h ▸ ⟨le_rfl, hbd⟩)
        (fun t ht ↦ by rw [h] at ht; exact ht.1) hb ho
      rw [h] at hd hta ⊢
      have h1 : d' ≤ d := by
        by_contra hlt
        exact hd ⟨hbt.trans htd.le, not_le.1 hlt⟩
      rw [h1.eq_of_not_lt fun hlt ↦ (ht d' hdC hlt).not_gt hta.2]

/-- **The rank invariant determines the barcode**: two pointwise finite-dimensional persistence
modules with finitely many critical values are isomorphic if and only if their structure maps have
the same ranks. After G. Carlsson and A. Zomorodian, *The theory of multidimensional persistence*
(2009). -/
theorem nonempty_iso_iff_rankMap_eq [IsPointwiseFinite V] [IsPointwiseFinite W]
    (hV : HasCriticalValues V C) (hW : HasCriticalValues W C') :
    Nonempty (V ≅ W) ↔ ∀ s t, rankMap V s t = rankMap W s t := by
  let D := intervalDecomposition V
  let E := intervalDecomposition W
  constructor
  · rintro ⟨e⟩ s t
    by_cases h : s ≤ t
    · rw [rankMap_eq D h, rankMap_eq (D.ofIso e) h]
    · rw [rankMap, rankMap, dite_eq_right h, dite_eq_right h]
  · intro h
    have h' (s t : P) (hst : s ≤ t) : {a | s ∈ barcode V a ∧ t ∈ barcode V a}.ncard =
        {a | s ∈ barcode W a ∧ t ∈ barcode W a}.ncard := by
      rw [← rankMap_eq D hst, ← rankMap_eq E hst, h]
    have hV' := hV.mono (Finset.subset_union_left (s₂ := C'))
    have hW' := hW.mono (Finset.subset_union_right (s₁ := C))
    refine nonempty_iso_iff_barMultiplicity_eq.2 (funext fun S ↦ ?_)
    rw [← D.ncard_eq_barMultiplicity, ← E.ncard_eq_barMultiplicity]
    set K := C ∪ C'
    by_cases h1 : ∃ b ∈ K, (S : Set P) = Ici b
    · obtain ⟨b, hb, hS⟩ := h1
      have hm : ∀ c ∈ K, c ≤ K.max' ⟨b, hb⟩ := fun c hc ↦ K.le_max' c hc
      simp only [hS, hV'.eq_Ici_iff D (hm b hb) hm, hW'.eq_Ici_iff E (hm b hb) hm]
      exact ncard_start_eq D.ordConnected E.ordConnected D.finite_bars E.finite_bars h' _
        (fun x hx ↦ (pred_lt hx).le) (hm b hb)
    by_cases h2 : ∃ b ∈ K, ∃ d ∈ K, b < d ∧ (S : Set P) = Ico b d
    · obtain ⟨b, hb, d, hd, hbd, hS⟩ := h2
      have hne : b ∈ K.filter (· < d) := Finset.mem_filter.2 ⟨hb, hbd⟩
      have hbt := (K.filter (· < d)).le_max' b hne
      have htd := (Finset.mem_filter.1 ((K.filter (· < d)).max'_mem ⟨b, hne⟩)).2
      have ht : ∀ c ∈ K, c < d → c ≤ (K.filter (· < d)).max' ⟨b, hne⟩ := fun c hc hcd ↦
        (K.filter (· < d)).le_max' c (Finset.mem_filter.2 ⟨hc, hcd⟩)
      simp only [hS, hV'.eq_Ico_iff D hbt htd ht, hW'.eq_Ico_iff E hbt htd ht]
      exact ncard_start_end_eq D.ordConnected E.ordConnected D.finite_bars E.finite_bars h' _
        (fun x hx ↦ (pred_lt hx).le) hbt htd.le
    have key {V : P ⥤ ModuleCat.{v} k} {A : Type _} {I : A → Set P} (hV : HasCriticalValues V K)
        (D : IntervalDecomposition V I) : {a | I a = S} = ∅ := by
      refine eq_empty_of_forall_notMem fun a ha ↦ ?_
      obtain ⟨b, hb, h | ⟨d, hd, hbd, h⟩⟩ := hV.eq_Ico_or_eq_Ici D a (ha.symm ▸ S.2.2)
      · exact h1 ⟨b, hb, ha.symm.trans h⟩
      · exact h2 ⟨b, hb, d, hd, hbd, ha.symm.trans h⟩
    rw [key hV' D, key hW' E, ncard_empty, ncard_empty]

end HasCriticalValues

end TopComb.PersistenceModules
