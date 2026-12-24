module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.Set.Card
public import TopComb.Hom.CellularCohomology
import Mathlib.Tactic.Ring

/-!
# Coboundaries of sets of cells

Cochains with coefficients in `ℤ/2` on a complex of products of simplices can be identified with
sets of cells. The coboundary of a set `S` of cells of dimension `n` is the set of the cells of
dimension `n + 1` that have an odd number of facets in `S`.

* `ProductComplex.coboundarySet S`: the coboundary, with `coboundarySet_singleton` and
  `coboundarySet_symmDiff`: it is the symmetric difference of the sets `{τ | σ < τ}` for `σ ∈ S`.
* `HomComplex.HomSp.cochains_d_indicator`: for Hom complexes this is the coboundary of the cellular
  cochains modulo `2`.
* `ProductComplex.coboundarySet_union_eq`: let the vertex `v` of a graph have two neighbours `a` and
  `b`, let `K_W` be the complete graph with `d + 3` vertices, and let `ℓ` be one of them. The
  coboundary of the set of the cells `σ` of `Hom(G, K_W)` of dimension `d` with
  `σ(a) ∪ σ(b) = W ∖ {ℓ}` is the symmetric difference of the sets of the cells of dimension `d + 1`
  with `σ(a) = W ∖ {ℓ}` and with `σ(b) = W ∖ {ℓ}`.
* `ProductComplex.coboundarySet_oddCycle`: this statement for the odd cycles.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Lemma 19.14 and the notation
  before it, pp. 335–336.
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace TopComb

namespace ProductComplex

universe u

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {K : ProductComplex V W}
  {n : ℕ}

/-! ### The coboundary of a set of cells -/

/-- The coboundary of a set `S` of cells of dimension `n`, modulo `2`: the set of the cells of
dimension `n + 1` with an odd number of facets in `S`. -/
def coboundarySet (S : Set (K.Cell n)) : Set (K.Cell (n + 1)) :=
  {τ | Odd {σ | σ ∈ S ∧ σ.1 < τ.1}.ncard}

omit [LinearOrder V] [LinearOrder W] in
/-- A cell is in the coboundary of `S` if and only if it has an odd number of facets in `S`. -/
theorem mem_coboundarySet {S : Set (K.Cell n)} {τ : K.Cell (n + 1)} :
    τ ∈ coboundarySet S ↔ Odd {σ | σ ∈ S ∧ σ.1 < τ.1}.ncard := Iff.rfl

omit [LinearOrder V] [LinearOrder W] in
/-- A cell has finitely many faces. -/
theorem finite_setOf_lt (S : Set (K.Cell n)) (τ : V → NonemptyFinset W) :
    {σ | σ ∈ S ∧ σ.1 < τ}.Finite := by
  classical
  have h : (Set.univ.pi fun v => {A : NonemptyFinset W | A ≤ τ v}).Finite :=
    Set.Finite.pi fun v => ((τ v).1.powerset.finite_toSet.preimage
      Subtype.val_injective.injOn).subset fun A hA => mem_coe.2 (mem_powerset.2 hA)
  exact (h.preimage Subtype.val_injective.injOn).subset fun σ hσ v _ => hσ.2.le v

/-- The facets of `τ` in `S`, counted by the pairs `(v, w)` for which the element `w` of `τ v` can
be deleted. -/
theorem ncard_facets (S : Set (K.Cell n)) (τ : K.Cell (n + 1)) :
    {σ | σ ∈ S ∧ σ.1 < τ.1}.ncard =
      Set.ncard {p : Σ _ : V, W | p ∈ facetIndex τ.1 ∧
        ∃ σ ∈ S, σ.1 = del τ.1 p.1 p.2} := by
  have h (p) (hp : p ∈ {p : Σ _ : V, W | p ∈ facetIndex τ.1 ∧
      ∃ σ ∈ S, σ.1 = del τ.1 p.1 p.2}) := hp.2
  refine (Set.ncard_congr (fun p hp => (h p hp).choose) ?_ ?_ ?_).symm
  · intro p hp
    have h₁ := (h p hp).choose_spec
    refine ⟨h₁.1, ?_⟩
    rw [h₁.2]
    refine lt_of_le_of_ne (del_le _ _ _) fun h₂ => ?_
    have h₃ := mem_facetIndex.1 hp.1
    have h₄ := dim_del h₃.2 h₃.1
    rw [h₂] at h₄
    omega
  · intro p q hp hq hpq
    refine del_injOn τ.1 (mem_coe.2 hp.1) (mem_coe.2 hq.1) ?_
    dsimp only
    rw [← (h p hp).choose_spec.2, ← (h q hq).choose_spec.2, hpq]
  · rintro σ ⟨hσ, hlt⟩
    obtain ⟨p, hp, h₁⟩ := exists_del_eq hlt.le (by rw [σ.2.2, τ.2.2])
    have h₂ : p ∈ {p : Σ _ : V, W | p ∈ facetIndex τ.1 ∧ ∃ σ ∈ S, σ.1 = del τ.1 p.1 p.2} :=
      ⟨hp, σ, hσ, h₁.symm⟩
    exact ⟨p, h₂, Subtype.ext ((h p h₂).choose_spec.2.trans h₁)⟩

omit [LinearOrder V] [LinearOrder W] in
/-- The coboundary of one cell is the set of the cells of the next dimension that contain it. -/
theorem coboundarySet_singleton (σ : K.Cell n) : coboundarySet {σ} = {τ | σ.1 < τ.1} := by
  ext τ
  rw [mem_coboundarySet, Set.mem_ofPred_eq]
  by_cases h : σ.1 < τ.1
  · have : {σ' | σ' ∈ ({σ} : Set (K.Cell n)) ∧ σ'.1 < τ.1} = {σ} := by
      ext σ'
      exact ⟨fun h' => h'.1, fun h' => ⟨h', (Set.mem_singleton_iff.1 h') ▸ h⟩⟩
    rw [this, Set.ncard_singleton]
    exact iff_of_true odd_one h
  · have : {σ' | σ' ∈ ({σ} : Set (K.Cell n)) ∧ σ'.1 < τ.1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun σ' h' => h ((Set.mem_singleton_iff.1 h'.1) ▸ h'.2)
    rw [this, Set.ncard_empty]
    exact iff_of_false (by decide) h

omit [LinearOrder V] [LinearOrder W] in
/-- The coboundary is additive for the symmetric difference of sets of cells. -/
theorem coboundarySet_symmDiff (S S' : Set (K.Cell n)) :
    coboundarySet (S ∆ S') = coboundarySet S ∆ coboundarySet S' := by
  ext τ
  set A := {σ | σ ∈ S ∧ σ.1 < τ.1} with hA
  set B := {σ | σ ∈ S' ∧ σ.1 < τ.1} with hB
  have hAf : A.Finite := finite_setOf_lt S τ.1
  have hBf : B.Finite := finite_setOf_lt S' τ.1
  have h : {σ | σ ∈ S ∆ S' ∧ σ.1 < τ.1} = A \ B ∪ B \ A := by
    ext σ
    simp only [Set.mem_symmDiff, hA, hB, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]
    tauto
  have hd : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  rw [Set.mem_symmDiff, mem_coboundarySet, h]
  change _ ↔ Odd A.ncard ∧ ¬ Odd B.ncard ∨ Odd B.ncard ∧ ¬ Odd A.ncard
  rw [Set.ncard_union_eq hd hAf.sdiff hBf.sdiff, ← Set.ncard_inter_add_ncard_sdiff_eq_ncard A B hAf,
    ← Set.ncard_inter_add_ncard_sdiff_eq_ncard B A hBf, Set.inter_comm B A]
  simp only [Nat.odd_add, ← Nat.not_odd_iff_even]
  tauto

omit [LinearOrder V] [LinearOrder W] in
/-- The coboundary of the empty set is empty. -/
@[simp] theorem coboundarySet_empty : coboundarySet (∅ : Set (K.Cell n)) = ∅ := by
  ext τ
  simp [mem_coboundarySet]

/-! ### Two neighbours of one vertex -/

section TwoNeighbors

variable [Fintype W] {r : V → V → Prop} {a b v : V} {d : ℕ}

/-- **The coboundary of the cells with `σ(a) ∪ σ(b) = W ∖ {ℓ}`.** Let `a ≠ b` be neighbours of `v`,
and let `W` have `d + 3` elements. In `Hom(r, K_W)` the coboundary of the set of cells `σ` of
dimension `d` with `σ(a) ∪ σ(b) = W ∖ {ℓ}` consists of the cells of dimension `d + 1` for which
exactly one of the sets `σ(a)`, `σ(b)` is `W ∖ {ℓ}`. -/
theorem coboundarySet_union_eq (hW : Fintype.card W = d + 3) (ℓ : W) (hab : a ≠ b) (hva : r v a)
    (hvb : r v b) (hav : a ≠ v) (hbv : b ≠ v) :
    coboundarySet {σ : (homCells r (⊤ : SimpleGraph W).Adj).Cell d |
        (σ.1 a).1 ∪ (σ.1 b).1 = univ.erase ℓ} =
      {σ | (σ.1 a).1 = univ.erase ℓ} ∆ {σ | (σ.1 b).1 = univ.erase ℓ} := by
  ext τ
  have hda : Disjoint (τ.1 v).1 (τ.1 a).1 :=
    HomCell.disjoint_of_rel (r := r) (s := (⊤ : SimpleGraph W).Adj) ⟨τ.1, τ.2.1⟩ hva
  have hdb : Disjoint (τ.1 v).1 (τ.1 b).1 :=
    HomCell.disjoint_of_rel (r := r) (s := (⊤ : SimpleGraph W).Adj) ⟨τ.1, τ.2.1⟩ hvb
  have hE : #(univ.erase ℓ) = d + 2 := by rw [card_erase_of_mem (mem_univ _), card_univ, hW]; rfl
  -- if the union contains `W ∖ {ℓ}`, then it is equal to `W ∖ {ℓ}`, and `τ v = {ℓ}`
  have hU (h : univ.erase ℓ ⊆ (τ.1 a).1 ∪ (τ.1 b).1) :
      (τ.1 a).1 ∪ (τ.1 b).1 = univ.erase ℓ ∧ (τ.1 v).1 = {ℓ} := by
    have h₁ : (τ.1 v).1 = {ℓ} := (τ.1 v).2.subset_singleton_iff.1 fun x hx => by
      by_contra hne
      rcases mem_union.1 (h (mem_erase.2 ⟨fun h' => hne (mem_singleton.2 h'), mem_univ _⟩)) with
        h' | h'
      exacts [disjoint_left.1 hda hx h', disjoint_left.1 hdb hx h']
    have hℓ : ℓ ∈ (τ.1 v).1 := h₁ ▸ mem_singleton_self ℓ
    refine ⟨(subset_antisymm h fun x hx => mem_erase.2 ⟨?_, mem_univ _⟩).symm, h₁⟩
    rintro rfl
    rcases mem_union.1 hx with h' | h'
    exacts [disjoint_left.1 hda hℓ h', disjoint_left.1 hdb hℓ h']
  -- the numbers of facets in the direction `w`
  let c (w : V) : ℕ := #{x ∈ (τ.1 w).1 | 1 < #(τ.1 w).1 ∧
    (del τ.1 w x a).1 ∪ (del τ.1 w x b).1 = univ.erase ℓ}
  have hN : {σ | σ ∈ {σ : (homCells r (⊤ : SimpleGraph W).Adj).Cell d |
      (σ.1 a).1 ∪ (σ.1 b).1 = univ.erase ℓ} ∧ σ.1 < τ.1}.ncard = ∑ w, c w := by
    rw [ncard_facets, ← card_sigma, ← Set.ncard_coe_finset]
    congr 1
    ext ⟨w, x⟩
    rw [Set.mem_ofPred_eq, mem_coe, mem_sigma, mem_filter, mem_facetIndex]
    dsimp only
    refine ⟨fun ⟨h₁, σ, hσ, h₂⟩ => ⟨mem_univ _, h₁.1, h₁.2, h₂ ▸ hσ⟩, fun ⟨_, h₁, h₂, h₃⟩ =>
      ⟨⟨h₁, h₂⟩, ⟨_, (homCells r _).lower (del_le _ _ _) τ.2.1, ?_⟩, h₃, rfl⟩⟩
    have := dim_del h₂ h₁
    have := τ.2.2
    omega
  rw [mem_coboundarySet, hN, Set.mem_symmDiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  by_cases h : univ.erase ℓ ⊆ (τ.1 a).1 ∪ (τ.1 b).1
  swap
  · -- no facet of `τ` belongs to the set
    have h₀ : ∑ w, c w = 0 := sum_eq_zero fun w _ => card_eq_zero.2 <|
      filter_eq_empty_iff.2 fun x _ ⟨_, h'⟩ => h <| h' ▸ union_subset_union (del_le τ.1 w x a)
        (del_le τ.1 w x b)
    rw [h₀]
    refine iff_of_false (by decide) ?_
    rintro (⟨h', -⟩ | ⟨h', -⟩)
    exacts [h (h' ▸ subset_union_left), h (h' ▸ subset_union_right)]
  obtain ⟨hUE, hv⟩ := hU h
  -- the dimension
  let O : Finset V := (univ.erase a).erase b
  have hbO : b ∈ univ.erase a := mem_erase.2 ⟨hab.symm, mem_univ _⟩
  have hsum (f : V → ℕ) : ∑ w, f w = f a + (f b + ∑ w ∈ O, f w) := by
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ hbO]
  have hvO : v ∈ O := mem_erase.2 ⟨hbv.symm, mem_erase.2 ⟨hav.symm, mem_univ _⟩⟩
  have hI := card_union_add_card_inter (τ.1 a).1 (τ.1 b).1
  rw [hUE, hE] at hI
  have hdim := τ.2.2
  rw [dim, hsum] at hdim
  have ha₀ := (τ.1 a).2.card_pos
  have hb₀ := (τ.1 b).2.card_pos
  have hone : #((τ.1 a).1 ∩ (τ.1 b).1) + ∑ w ∈ O, (#(τ.1 w).1 - 1) = 1 := by omega
  -- the directions different from `a` and `b`
  have hcO : ∀ w ∈ O, c w = 2 * (#(τ.1 w).1 - 1) := by
    intro w hw
    have hwb : b ≠ w := (ne_of_mem_erase hw).symm
    have hwa : a ≠ w := (ne_of_mem_erase (mem_of_mem_erase hw)).symm
    have h₁ : #(τ.1 w).1 - 1 ≤ 1 := by
      have := single_le_sum (f := fun w => #(τ.1 w).1 - 1) (fun _ _ => Nat.zero_le _) hw
      omega
    have h₂ : c w = #{x ∈ (τ.1 w).1 | 1 < #(τ.1 w).1} := by
      refine congrArg card (filter_congr fun x _ => and_iff_left ?_)
      rw [del_of_ne hwa, del_of_ne hwb, hUE]
    rw [h₂, filter_const]
    have := (τ.1 w).2.card_pos
    split_ifs with h₃
    · omega
    · rw [card_empty]
      omega
  have hca : c a = if 1 < #(τ.1 a).1 then #((τ.1 a).1 ∩ (τ.1 b).1) else 0 := by
    split_ifs with h₁
    · refine congrArg card (Finset.ext fun x => ?_)
      rw [mem_filter, mem_inter]
      refine and_congr_right fun hx => ?_
      rw [coe_del_self h₁, del_of_ne hab.symm, ← hUE]
      refine ⟨fun h₂ => ?_, fun hxb => ⟨h₁, ?_⟩⟩
      · have := h₂.2.ge (mem_union_left _ hx)
        simpa using this
      · ext y
        simp only [mem_union, mem_erase]
        refine ⟨fun h => h.imp And.right id, fun h => ?_⟩
        by_cases hy : y = x
        · exact Or.inr (hy ▸ hxb)
        · exact h.imp (And.intro hy) id
    · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ h₂ => h₁ h₂.1)
  have hcb : c b = if 1 < #(τ.1 b).1 then #((τ.1 a).1 ∩ (τ.1 b).1) else 0 := by
    split_ifs with h₁
    · refine congrArg card (Finset.ext fun x => ?_)
      rw [mem_filter, inter_comm, mem_inter]
      refine and_congr_right fun hx => ?_
      rw [coe_del_self h₁, del_of_ne hab, ← hUE]
      refine ⟨fun h₂ => ?_, fun hxb => ⟨h₁, ?_⟩⟩
      · have := h₂.2.ge (mem_union_right _ hx)
        simpa using this
      · ext y
        simp only [mem_union, mem_erase]
        refine ⟨fun h => h.imp id And.right, fun h => ?_⟩
        by_cases hy : y = x
        · exact Or.inl (hy ▸ hxb)
        · exact h.imp id (And.intro hy)
    · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ h₂ => h₁ h₂.1)
  have hA : (τ.1 a).1 = univ.erase ℓ ↔ #(τ.1 a).1 = d + 2 :=
    ⟨fun h' => h' ▸ hE, fun h' => eq_of_subset_of_card_le (hUE ▸ subset_union_left) (by omega)⟩
  have hB : (τ.1 b).1 = univ.erase ℓ ↔ #(τ.1 b).1 = d + 2 :=
    ⟨fun h' => h' ▸ hE, fun h' => eq_of_subset_of_card_le (hUE ▸ subset_union_right) (by omega)⟩
  rw [hsum, sum_congr rfl hcO, ← mul_sum, hca, hcb, hA, hB]
  have hIa := card_le_card (inter_subset_left (s₁ := (τ.1 a).1) (s₂ := (τ.1 b).1))
  have hIb := card_le_card (inter_subset_right (s₁ := (τ.1 a).1) (s₂ := (τ.1 b).1))
  rw [Nat.odd_iff]
  generalize ∑ w ∈ O, (#(τ.1 w).1 - 1) = s at *
  split_ifs <;> omega

end TwoNeighbors

/-! ### Odd cycles -/

/-- The set `A_v` for the cycle `C_{2r+1}` and the complete graph with `d + 3` vertices: the cells
`σ` of dimension `d + 1` such that `σ(v)` contains all vertices except the last one. -/
def oddCycleFull (r d : ℕ) (v : Fin (2 * r + 1)) : Set ((homCells
    (SimpleGraph.cycleGraph (2 * r + 1)).Adj (⊤ : SimpleGraph (Fin (d + 3))).Adj).Cell (d + 1)) :=
  {σ | (σ.1 v).1 = univ.erase (Fin.last (d + 2))}

/-- The set `B_v` for the cycle `C_{2r+1}` and the complete graph with `d + 3` vertices: the cells
`σ` of dimension `d` such that `σ(v - 1) ∪ σ(v + 1)` is the set of all vertices except the last
one. -/
def oddCycleCover (r d : ℕ) (v : Fin (2 * r + 1)) : Set ((homCells
    (SimpleGraph.cycleGraph (2 * r + 1)).Adj (⊤ : SimpleGraph (Fin (d + 3))).Adj).Cell d) :=
  {σ | (σ.1 (v - 1)).1 ∪ (σ.1 (v + 1)).1 = univ.erase (Fin.last (d + 2))}

/-- **The coboundary of `B_v`** for the odd cycle `C_{2r+1}` with `r ≥ 1`:
`∂ B_v = A_{v-1} ⊕ A_{v+1}`. -/
theorem coboundarySet_oddCycle {r : ℕ} (hr : 1 ≤ r) (d : ℕ) (v : Fin (2 * r + 1)) :
    coboundarySet (oddCycleCover r d v) = oddCycleFull r d (v - 1) ∆ oddCycleFull r d (v + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h1 : (1 : Fin (2 * r + 1 + 2)) ≠ 0 := by simp
  have h2 : (1 : Fin (2 * r + 1 + 2)) + 1 ≠ 0 := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at this
    omega
  change Fin (2 * r + 1 + 2) at v
  refine coboundarySet_union_eq (r := (SimpleGraph.cycleGraph (2 * r + 1 + 2)).Adj) (v := v)
    (by simp) (Fin.last (d + 2)) (fun h => h2 ?_) ?_ ?_ (fun h => h1 ?_) fun h => h1 ?_
  · have h' : v + (1 + 1) = v := by rw [← add_assoc, ← h, sub_add_cancel]
    exact add_eq_left.1 h'
  · rw [SimpleGraph.cycleGraph_adj]
    exact Or.inl (sub_sub_cancel _ _)
  · rw [SimpleGraph.cycleGraph_adj]
    exact Or.inr (add_sub_cancel_left _ _)
  · exact sub_eq_self.1 h
  · exact add_eq_left.1 h

end ProductComplex

/-! ### Comparison with cellular cochains -/

namespace HomComplex.HomSp

open ProductComplex

variable {V W : Type} [Fintype V] [Fintype W] [LinearOrder V] [LinearOrder W] {r : V → V → Prop}
  {s : W → W → Prop} {n : ℕ}

open Classical in
/-- **The coboundary of a set of cells is the coboundary modulo `2`** of the cellular cochain that
is `1` on the cells of the set and `0` on the other cells. -/
theorem cochains_d_indicator (S : Set ((homCells r s).Cell n)) :
    ((cochains r s (ModuleCat.of (ZMod 2) (ZMod 2))).d n (n + 1)
      (fun σ : (homCells r s).Cell n => if σ ∈ S then (1 : ZMod 2) else 0) :
        (homCells r s).Cell (n + 1) → ZMod 2) =
      fun τ => if τ ∈ coboundarySet S then 1 else 0 := by
  funext τ
  rw [cochains_d_apply_of_charTwo]
  have h (p : Σ _ : V, W) : cochainValue (M := ModuleCat.of (ZMod 2) (ZMod 2))
      (fun σ : (homCells r s).Cell n => if σ ∈ S then (1 : ZMod 2) else 0) (del τ.1 p.1 p.2) =
        if ∃ σ ∈ S, σ.1 = del τ.1 p.1 p.2 then (1 : ZMod 2) else 0 := by
    by_cases hp : del τ.1 p.1 p.2 ∈ homCells r s ∧ dim (del τ.1 p.1 p.2) = n
    · rw [cochainValue_of_mem _ hp.1 hp.2]
      exact if_congr ⟨fun h => ⟨_, h, rfl⟩, fun ⟨σ, hσ, h⟩ => (Subtype.ext h : σ = ⟨_, hp⟩) ▸ hσ⟩
        rfl rfl
    · refine (dite_eq_right hp).trans (ite_eq_right ?_).symm
      rintro ⟨σ, -, h⟩
      exact hp (h ▸ σ.2)
  rw [sum_congr rfl fun p _ => h p]
  refine (sum_boole _ _).trans ?_
  have hc : #{p ∈ facetIndex τ.1 | ∃ σ ∈ S, σ.1 = del τ.1 p.1 p.2} =
      {σ | σ ∈ S ∧ σ.1 < τ.1}.ncard := by
    rw [ncard_facets, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  rw [hc]
  split_ifs with hτ
  · exact ZMod.natCast_eq_one_iff_odd.2 hτ
  · exact ZMod.natCast_eq_zero_iff_even.2 (Nat.not_odd_iff_even.1 hτ)

end HomComplex.HomSp

end TopComb
