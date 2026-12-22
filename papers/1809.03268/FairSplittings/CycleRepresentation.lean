module

public import FairSplittings.Cycle
public import Mathlib.Data.Finset.Sort

/-!
# Fair representation on a cycle

Theorem 1.8 of Aharoni, Alon, Berger, Chudnovsky, Kotlar, Loebl and Ziv,
*Fair representation by independent sets* (arXiv:1611.03196).
After deleting one vertex from each nonempty even part, enumerate the remaining
vertices in cyclic order and apply Theorem 3.1 of arXiv:1809.03268.
-/

@[expose] public section

open Finset

namespace FairSplittings

variable {k m n : ℕ}

/-- Every edge whose ends survive the deletions remains an edge after closing the gaps. -/
private theorem cycle_step_of_orderEmb (e : Fin k ↪o Fin n) (i j : Fin k)
    (h : (e i - e j).val = 1) : (i - j).val = 1 := by
  have huv := Fin.intCast_val_sub_eq_sub_add_ite (e i) (e j)
  have hij := Fin.intCast_val_sub_eq_sub_add_ite i j
  rw [h] at huv
  by_cases hle : j ≤ i
  · have hle' := e.monotone hle
    have hgap : i.val ≤ j.val + 1 := by
      by_contra! hg
      let l : Fin k := ⟨j.val + 1, by omega⟩
      have ha := e.strictMono (show j < l from Fin.mk_lt_mk.mpr (by omega))
      have hb := e.strictMono (show l < i from Fin.mk_lt_mk.mpr hg)
      split_ifs at huv <;> omega
    have hne : i ≠ j := by
      rintro rfl
      split_ifs at huv <;> omega
    split_ifs at hij
    omega
  · have hlt := lt_of_not_ge hle
    have hlt' := e.strictMono hlt
    have hfirst : i.val = 0 := by
      by_contra! hi
      have ha := e.strictMono (show (⟨0, by omega⟩ : Fin k) < i from
        Fin.mk_lt_mk.mpr (by omega))
      split_ifs at huv <;> omega
    have hlast : j.val + 1 = k := by
      by_contra! hj
      have ha := e.strictMono (show j < (⟨j.val + 1, by omega⟩ : Fin k) from
        Fin.mk_lt_mk.mpr (by omega))
      split_ifs at huv <;> omega
    split_ifs at hij
    omega

private theorem cycle_indep_image (e : Fin k ↪o Fin n) {s : Finset (Fin k)}
    (hs : IsIndep (SimpleGraph.cycleGraph k) s) :
    IsIndep (SimpleGraph.cycleGraph n) (s.image e) := by
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  apply hs i hi j hj
  rw [SimpleGraph.cycleGraph_adj'] at hxy ⊢
  exact hxy.imp (cycle_step_of_orderEmb e i j) (cycle_step_of_orderEmb e j i)

private theorem exists_odd_subset (s : Finset (Fin n)) :
    ∃ t : Finset (Fin n), t ⊆ s ∧ s.card ≤ t.card + 1 ∧ (s.Nonempty → Odd t.card) := by
  by_cases hs : s.Nonempty
  · by_cases ho : Odd s.card
    · exact ⟨s, Subset.rfl, by omega, fun _ => ho⟩
    obtain ⟨a, ha⟩ := hs
    have hcard := card_erase_of_mem ha
    have hpos := card_pos.mpr (show s.Nonempty from ⟨a, ha⟩)
    refine ⟨s.erase a, erase_subset _ _, by omega, fun _ => ?_⟩
    rw [Nat.odd_iff] at ho ⊢
    omega
  · exact ⟨s, Subset.rfl, by omega, fun h => (hs h).elim⟩

/-- Theorem 1.8 of arXiv:1611.03196. An independent set of a cycle meets each
part of an arbitrary partition in at least half its size minus one. -/
theorem fair_representation_cycle (n : ℕ) (c : Fin n → Fin m) :
    ∃ S : Finset (Fin n), IsIndep (SimpleGraph.cycleGraph n) S ∧
      ∀ j, (part c j).card ≤ 2 * ((S ∩ part c j).card + 1) := by
  classical
  choose B hB hsize hodd using fun j => exists_odd_subset (part c j)
  let V := univ.biUnion B
  let e := V.orderEmbOfFin rfl
  let J := univ.image c
  let a := J.orderIsoOfFin rfl
  let b : Fin n → Fin J.card := fun v => a.symm ⟨c v, mem_image_of_mem c (mem_univ v)⟩
  let d : Fin V.card → Fin J.card := fun i => b (e i)
  have heq (i : Fin V.card) (j : Fin J.card) : d i = j ↔ c (e i) = (a j).val := by
    change a.symm _ = j ↔ _
    rw [OrderIso.symm_apply_eq]
    exact Subtype.ext_iff
  have himage (j : Fin J.card) : (part d j).image e = B (a j).val := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      obtain ⟨l, _, hl⟩ := mem_biUnion.mp (show e i ∈ V from orderEmbOfFin_mem V rfl i)
      have he : l = (a j).val :=
        (mem_part.mp (hB l hl)).symm.trans ((heq i j).mp (mem_part.mp hi))
      exact he ▸ hl
    · intro hv
      have hv' : v ∈ V := mem_biUnion.mpr ⟨_, mem_univ _, hv⟩
      have he : v ∈ univ.image e := by
        rw [show univ.image e = V from V.image_orderEmbOfFin_univ rfl]
        exact hv'
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      exact mem_image.mpr ⟨i, mem_part.mpr ((heq i j).mpr (mem_part.mp (hB _ hv))), rfl⟩
  have hcard (j : Fin J.card) : (part d j).card = (B (a j).val).card := by
    rw [← himage, card_image_of_injective _ e.injective]
  have hd (j : Fin J.card) : Odd (part d j).card := by
    rw [hcard]
    obtain ⟨v, _, hv⟩ := mem_image.mp (show (a j).val ∈ univ.image c from (a j).property)
    exact hodd _ ⟨v, mem_part.mpr hv⟩
  obtain ⟨S, hind, hfair, _⟩ := theorem_3_1 _ d hd
  refine ⟨(S 0).image e, cycle_indep_image e (hind 0), fun l => ?_⟩
  by_cases hl : l ∈ J
  · obtain ⟨j, hj⟩ := a.surjective ⟨l, hl⟩
    have hj' : (a j).val = l := congrArg Subtype.val hj
    have hsub : ((S 0 ∩ part d j).image e) ⊆ (S 0).image e ∩ part c l := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hi₀, hij⟩ := mem_inter.mp hi
      exact mem_inter.mpr ⟨mem_image_of_mem e hi₀, mem_part.mpr
        (((heq i j).mp (mem_part.mp hij)).trans hj')⟩
    have hc := card_le_card hsub
    rw [card_image_of_injective _ e.injective] at hc
    have hb := hfair.large 0 j
    rw [hcard, hj'] at hb
    have ho := hd j
    rw [hcard, hj', Nat.odd_iff] at ho
    have := hsize l
    omega
  · have hz : part c l = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      hl (mem_image.mpr ⟨i, mem_univ _, mem_part.mp hi⟩)
    simp [hz]

end FairSplittings
