module

public import TopologicalFLM.FaceWordCost
public import TopologicalFLM.HeightRelabeling

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine.FaceWords
open TopComb

open Sheets

@[instance_reducible] private def withEquality {U : Type} (O : LinearOrder U) (D : DecidableEq U) : LinearOrder U :=
  { O with
    toDecidableEq := D
    compare_eq_compareOfLessAndEq := by
      have h : D = O.toDecidableEq := Subsingleton.elim _ _
      cases h
      exact O.compare_eq_compareOfLessAndEq }

variable {V : Type} [Fintype V] [orig : LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

private theorem height_for_order (ls : Facets V) (hc : Covers (K := K) ls) (hs : ∀ w ∈ ls, w.Nodup)
    (contains : ∀ v, v ∈ ls.flatten) (sortedIx : StrictMono (fun v : V => ls.flatten.idxOf v)) :
    Maximum (PowerNonzero t (sheetClass t)) (fullHeight t.s ls) := by
  let vs := ls.flatten
  have card_bound (a : Finset V) : a.card ≤ vs.length :=
    (Finset.card_le_card (show a ⊆ vs.toFinset from fun x _ => List.mem_toFinset.mpr (contains x))).trans
      (List.toFinset_card_le _)
  apply maximum
  · rintro (_|n) h
    · omega
    by_contra! tooLarge
    apply h
    apply (sheet_formula t n).mpr
    refine ⟨fun _ => false,fun a _ he => ?_⟩
    have := card_bound a
    change vs.length < n+1 at tooLarge
    omega
  rintro (_|n) hd _
  · omega
  change (Height.power (sheetClass t) n ≠ 0) ↔ (!BinaryMatrix.consistent (rows t.s vs ls (n+1))) = true
  rw [Bool.not_eq_true',ne_eq,sheet_formula t n,←rows_exact t ls hc hs vs contains sortedIx (n+1) hd]
  cases BinaryMatrix.consistent (rows t.s vs ls (n+1)) <;> decide

/-- The order used for the sheet signs can be recovered from first occurrences in the input. -/
theorem fullHeight_correct (ls : Facets V) (hc : Covers (K := K) ls) (hs : ∀ w ∈ ls, w.Nodup) :
    Maximum (PowerNonzero t (sheetClass t)) (fullHeight t.s ls) := by
  let vs := ls.flatten
  have contains (v : V) : v ∈ vs := by
    obtain ⟨w,hw,he⟩ := (hc _).mp (K.singleton_mem v)
    apply List.mem_flatten.mpr
    exact ⟨w,hw,List.mem_toFinset.mp (he ▸ Finset.mem_singleton_self v)⟩
  let ix := fun v : V => vs.idxOf v
  have ix_inj : Function.Injective ix := fun a _ e => (List.idxOf_inj (contains a)).mp e
  let newOrder : LinearOrder V := withEquality (LinearOrder.lift' ix ix_inj) orig.toDecidableEq
  exact @height_for_order V _ newOrder K t ls hc hs contains (fun _ _ h => h)

omit [Fintype V] in
theorem partner_describes (e : V → Label) (he : Function.Injective e) (a : Action) (ha : Describes t e a)
    (v : V) : partner a (e v) = e (t.s v) := by
  let hits := (a.filter (fun p => decide (p.1 = e v))).map Prod.snd
  have all (y) (hy : y ∈ hits) : y = e (t.s v) := by
    obtain ⟨⟨b,c⟩,hp,rfl⟩ := List.mem_map.mp hy
    obtain ⟨w,eq⟩ := (ha _).mp (List.mem_filter.mp hp).1
    have hw : w = v := he ((congrArg Prod.fst eq).symm.trans (of_decide_eq_true (List.mem_filter.mp hp).2))
    rw [←hw];exact congrArg Prod.snd eq
  have yes : e (t.s v) ∈ hits := List.mem_map.mpr
    ⟨(e v,e (t.s v)),List.mem_filter.mpr ⟨(ha _).mpr ⟨v,rfl⟩,by simp⟩,rfl⟩
  change hits.headD (e v) = _
  cases h : hits with
  | nil => simp [h] at yes
  | cons b bs => exact all b (by simp [h])

theorem ordinary_correct (e : V → Label) (he : Function.Injective e) (a : Action) (ha : Describes t e a)
    (ls : Raw) (hl : Lists K e ls) (simple : Simple ls) :
    Maximum (PowerNonzero t (sheetClass t)) (ordinary (a,ls)) := by
  obtain ⟨ws,rfl,hfaces⟩ := hl
  obtain ⟨_,_,_,hword⟩ := simple
  have words (w : List V) (hw : w ∈ ws) : w ≠ [] ∧ w.Nodup := by
    have hh := hword (w.map e) (List.mem_map_of_mem hw)
    exact ⟨fun h => hh.1 (by rw [h];rfl), hh.2.1.of_map e⟩
  have cover : Covers (K := K) ws := by
    intro a
    rw [←hfaces]
    simp only [faces,Finset.mem_erase,List.mem_toFinset,List.mem_map]
    constructor
    · exact And.right
    rintro ⟨w,hw,rfl⟩
    exact ⟨by simpa using (words w hw).1,w,hw,rfl⟩
  change Maximum _ (fullHeight (partner a) (labeled e ws))
  rw [fullHeight_map e he (partner_describes t e he a ha)]
  exact fullHeight_correct t ws cover (fun w hw => (words w hw).2)

def faceHeight : FaceHeight where
  w := sheetClass
  compare s := canonicalComparison s
  index := sheet_index
  ordinary := ordinary
  poly := ordinary_poly
  correct := ordinary_correct

/-- Theorem 29(1) for the canonical singular class. One bit-stack program computes the
height from facets in quasipolynomial time, uniformly in the encoding and the complex. -/
theorem theorem29_height_verified :
    ∃ p k,∀ {V : Type} [Fintype V] [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K),
    2 ≤ Fintype.card V → ∀ (e : V → Label),Function.Injective e → ∀ a,Describes t e a →
    ∀ fs,Presents K fs → ∃ n,Executes p 8 k (a,labeled e fs) n ∧ Maximum (PowerNonzero t (sheetClass t)) n :=
  height_from_facets faceHeight

end TopologicalFLM.Algorithms.TapeMachine.FaceWords
