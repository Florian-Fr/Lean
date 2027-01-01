module

public import TopComb.TverbergGraphs.BlockGraphsEndBlocks
public import TopComb.TverbergGraphs.RootedInduction

/-!
# Connectivity of list coloring complexes of rooted graphs

Let `F` be a finite graph whose blocks are chordal graphs or cycles, with a root in every connected
component, and let `L_w` be lists of colors. Let `χ(w) = 1` if `w` is a root or lies on an induced
cycle of length at least four, and `χ(w) = 0` otherwise. The complex of partial proper list
colorings of `F` is homologically `(v - 2 - κ)`-connected, where `v` is the number of vertices and
`κ = ∑_w max {0, 2 deg(w) + χ(w) - |L_w|}`.

* `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_isBlockChordalOrCycle`:
  **Theorem 3.3 of arXiv:2611.41670**;
* `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_two_mul_degree_lt`: the case of
  lists with more than `2 deg(w)` colors. -/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.TverbergGraphs

section

variable {Y : Type*} {F : SimpleGraph Y} {s : Finset Y}

/-- The vertex `w` of the subgraph induced on `s` lies on an induced cycle of length at least four
of this subgraph. -/
def OnLongInducedCycleIn (F : SimpleGraph Y) (s : Finset Y) (w : Y) : Prop :=
  ∃ h : w ∈ (s : Set Y), OnLongInducedCycle (F.induce (s : Set Y)) ⟨w, h⟩

theorem OnLongInducedCycleIn.mono (s t : Finset Y) (w : Y) (hst : s ⊆ t)
    (h : OnLongInducedCycleIn F s w) : OnLongInducedCycleIn F t w :=
  ⟨hst h.1, h.2.map (F.induceHomOfLE (coe_subset.2 hst))⟩

theorem OnLongInducedCycleIn.onLongInducedCycle {w : Y} (h : OnLongInducedCycleIn F s w) :
    OnLongInducedCycle F w := h.2.map (SimpleGraph.Embedding.induce _)

theorem reachable_induce_iff_linked {x y : Y} (hx : x ∈ (s : Set Y)) (hy : y ∈ (s : Set Y)) :
    (F.induce (s : Set Y)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ ↔ Linked F s x y := by
  constructor
  · rintro ⟨p⟩
    suffices h : ∀ a b : (s : Set Y), (F.induce (s : Set Y)).Walk a b → Linked F s a b from h _ _ p
    intro a b p
    induction p with
    | nil => exact .refl _
    | @cons a b c h _ ih => exact .trans (.of_adj a.2 b.2 h) ih
  · intro h
    induction h with
    | refl => exact .rfl
    | @tail b c _ h ih =>
      have h' : (F.induce (s : Set Y)).Adj ⟨b, h.1⟩ ⟨c, hy⟩ := h.2.2
      exact (ih h.1).trans h'.reachable

theorem degreeIn_eq_ncard {w : Y} (hw : w ∈ (s : Set Y)) :
    degreeIn F s w = ((F.induce (s : Set Y)).neighborSet ⟨w, hw⟩).ncard := by
  classical
  rw [degreeIn, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext y
  simp only [coe_filter, Set.mem_ofPred_eq, Set.mem_image, SimpleGraph.mem_neighborSet,
    SimpleGraph.comap_adj, Function.Embedding.subtype_apply, Subtype.exists, exists_and_right,
    exists_eq_right, mem_coe, exists_prop]

/-- Graphs whose blocks are chordal graphs or cycles have the vertices described in Step 3 of the
proof of Theorem 3.3 of arXiv:2611.41670. -/
theorem IsBlockChordalOrCycle.hasReduction [Finite Y] [DecidableEq Y] (hF : IsBlockChordalOrCycle F)
    {ρ : Finset Y} (hs : s.Nonempty) (hiso : ∀ v ∈ s, ∃ w ∈ s, F.Adj v w)
    (hρ : IsRootSet F s ρ) : HasReduction F (OnLongInducedCycleIn F) s ρ := by
  have : Nonempty (s : Set Y) := hs.to_subtype
  have hF' := hF.of_embedding (SimpleGraph.Embedding.induce (G := F) (s : Set Y))
  rcases hF'.exists_simplicial_or_cycle_vertex (ρ := {x | x.1 ∈ ρ})
    (fun v => by
      obtain ⟨w, hw, h⟩ := hiso v.1 v.2
      exact ⟨⟨w, hw⟩, h⟩)
    (fun v => by
      obtain ⟨x, hx, h⟩ := hρ.exists_linked v.1 v.2
      exact ⟨⟨x, hρ.subset hx⟩, hx, (reachable_induce_iff_linked _ _).2 h⟩)
    (fun x hx y hy h => Subtype.ext
      (hρ.eq_of_linked x.1 hx y.1 hy ((reachable_induce_iff_linked x.2 y.2).1 h))) with
    ⟨w, hw, h⟩ | ⟨u, hu, y₁, y₂, h12, hN, -, hTu, hT₁, hT₂, hd₁, hd₂, h₁, h₂, hT₁', hT₂', hr⟩
  · refine .inl ⟨w.1, w.2, hw, fun y hy z hz hwy hwz hyz => ?_⟩
    exact h ⟨y, hy⟩ ⟨z, hz⟩ hwy hwz fun h' => hyz (congrArg Subtype.val h')
  · -- the subgraph without `u`
    have hmem (x : (s.erase u.1 : Finset Y)) : x.1 ∈ (s : Set Y) := mem_of_mem_erase x.2
    have hcompl (x : (((s.erase u.1 : Finset Y) : Set Y))) :
        (⟨x.1, mem_of_mem_erase x.2⟩ : (s : Set Y)) ∈ ({u}ᶜ : Set (s : Set Y)) :=
      fun h => (mem_erase.1 x.2).1 (congrArg Subtype.val h)
    let i : F.induce ((s.erase u.1 : Finset Y) : Set Y) ↪g
        (F.induce (s : Set Y)).induce ({u}ᶜ : Set (s : Set Y)) :=
      { toFun := fun x => ⟨⟨x.1, mem_of_mem_erase x.2⟩, hcompl x⟩
        inj' := fun x y h => Subtype.ext (congrArg (fun z => z.1.1) h)
        map_rel_iff' := Iff.rfl }
    have hne (y : (s : Set Y)) (hy : y ∈ ({u}ᶜ : Set (s : Set Y))) : y.1 ∈ s.erase u.1 :=
      mem_erase.2 ⟨fun h => hy (Subtype.ext h), y.2⟩
    let j : (F.induce (s : Set Y)).induce ({u}ᶜ : Set (s : Set Y)) →g
        F.induce ((s.erase u.1 : Finset Y) : Set Y) :=
      { toFun := fun x => ⟨x.1.1, hne x.1 x.2⟩
        map_rel' := fun h => h }
    refine .inr ⟨u.1, u.2, hu, y₁.1, y₁.2, y₂.1, y₂.2, fun h => h12 (Subtype.ext h), fun y hy => ?_,
      ⟨u.2, hTu⟩, ⟨y₁.2, hT₁⟩, ⟨y₂.2, hT₂⟩, (degreeIn_eq_ncard y₁.2).trans hd₁,
      (degreeIn_eq_ncard y₂.2).trans hd₂, fun h => hT₁' (h.2.map i), fun h => hT₂' (h.2.map i),
      (reachable_induce_iff_linked (hne y₁ h₁) (hne y₂ h₂)).1 (hr.map j)⟩
    exact (hN ⟨y, hy⟩).trans (or_congr Subtype.ext_iff Subtype.ext_iff)

end

variable {Y κ : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq κ] {F : SimpleGraph Y}
  {L : Y → Finset κ} {R : Type*} [CommRing R]

/-- **Theorem 3.3 of arXiv:2611.41670.** Let `F` be a graph with `v` vertices whose blocks are
chordal graphs or cycles, let `ρ` be a set of roots that contains exactly one vertex of every
connected component, and let `L_w` be lists of colors. Let `χ(w) = 1` if `w` is a root or lies on an
induced cycle of length at least four, `χ(w) = 0` otherwise, and `κ = ∑_w max {0, 2 deg(w) + χ(w) -
|L_w|}`. Then the complex of partial proper list colorings of `F` is homologically `(v - 2 -
κ)`-connected over every commutative ring. -/
theorem isAcyclicBelow_listColoringComplex_of_isBlockChordalOrCycle (hF : IsBlockChordalOrCycle F)
    {ρ : Set Y} (hρ : ∀ C : F.ConnectedComponent, ∃! x, x ∈ ρ ∧ F.connectedComponentMk x = C)
    (L : Y → Finset κ) :
    IsAcyclicBelow R (listColoringComplex F L) (Fintype.card Y -
      ∑ w, (2 * (F.neighborSet w).ncard +
        (open scoped Classical in if w ∈ ρ ∨ OnLongInducedCycle F w then 1 else 0) - #(L w))) := by
  classical
  -- an infinite set of colors
  let f : κ ↪ κ ⊕ ℕ := ⟨Sum.inl, Sum.inl_injective⟩
  have hf := isAcyclicBelow_listColoringComplex_iff_of_embedding (R := R)
    (m := Fintype.card Y - ∑ w, (2 * (F.neighborSet w).ncard +
      (if w ∈ ρ ∨ OnLongInducedCycle F w then 1 else 0) - #(L w))) (F := F) (F' := F)
    (SimpleGraph.Embedding.refl) f (L := fun w => (L w).map f) (L₀ := L) (fun _ => rfl)
    fun w hw => absurd ⟨w, rfl⟩ hw
  rw [← hf]
  rcases Nat.lt_or_ge (Fintype.card Y) (∑ w, (2 * (F.neighborSet w).ncard +
      (if w ∈ ρ ∨ OnLongInducedCycle F w then 1 else 0) - #(L w))) with hlt | hge
  · rw [Nat.sub_eq_zero_of_le hlt.le]
    exact isAcyclicBelow_zero
  have hlink {x y : Y} :
      Linked F univ x y ↔ F.connectedComponentMk x = F.connectedComponentMk y := by
    rw [← reachable_induce_iff_linked (F := F) (s := univ) (by simp) (by simp),
      SimpleGraph.ConnectedComponent.eq]
    constructor
    · exact fun h => h.map (SimpleGraph.Embedding.induce _).toHom
    · exact fun h => h.map (⟨fun x => ⟨x, by simp⟩, fun h => h⟩ :
        F →g F.induce ((univ : Finset Y) : Set Y))
  have hroot : IsRootSet F univ ({x | x ∈ ρ} : Finset Y) := by
    refine ⟨subset_univ _, fun v _ => ?_, fun x hx y hy h => ?_⟩
    · obtain ⟨x, ⟨hx, hxv⟩, -⟩ := hρ (F.connectedComponentMk v)
      exact ⟨x, by simpa using hx, hlink.2 hxv⟩
    · exact (hρ (F.connectedComponentMk y)).unique ⟨by simpa using hx, hlink.1 h⟩
        ⟨by simpa using hy, rfl⟩
  refine isAcyclicBelow_listColoringComplex_of_hasReduction (F := F) (T := OnLongInducedCycleIn F)
    OnLongInducedCycleIn.mono (fun s ρ' hs hiso hρ' => hF.hasReduction hs hiso hρ') univ _ _ _ hroot
    (fun w hw => absurd (mem_univ w) hw) ?_
  have hle : deficit F (OnLongInducedCycleIn F) univ {x | x ∈ ρ} (fun w => (L w).map f) ≤
      ∑ w, (2 * (F.neighborSet w).ncard +
        (if w ∈ ρ ∨ OnLongInducedCycle F w then 1 else 0) - #(L w)) := by
    refine sum_le_sum fun w _ => ?_
    have hd : degreeIn F univ w = (F.neighborSet w).ncard := by
      rw [degreeIn, ← Set.ncard_coe_finset]
      congr 1
      ext y
      simp
    rw [card_map, colorBound, hd]
    refine tsub_le_tsub_right (Nat.add_le_add_left ?_ _) _
    split_ifs with h h' h'
    · exact le_rfl
    · exact absurd (h.imp (fun h => by simpa using h) fun h => h.onLongInducedCycle) h'
    · exact Nat.zero_le _
    · exact le_rfl
  rw [card_univ]
  omega

/-- **The last statement of Theorem 3.3 of arXiv:2611.41670.** If every list `L_w` has at least
`2 deg(w) + 1` colors, the complex of partial proper list colorings of a graph with `v` vertices
whose blocks are chordal graphs or cycles is homologically `(v - 2)`-connected. -/
theorem isAcyclicBelow_listColoringComplex_of_two_mul_degree_lt (hF : IsBlockChordalOrCycle F)
    (hL : ∀ w, 2 * (F.neighborSet w).ncard + 1 ≤ #(L w)) :
    IsAcyclicBelow R (listColoringComplex F L) (Fintype.card Y) := by
  classical
  have h := isAcyclicBelow_listColoringComplex_of_isBlockChordalOrCycle (R := R) hF
    (ρ := Set.range fun C : F.ConnectedComponent => C.out) (fun C => ?_) L
  · rwa [sum_eq_zero fun w _ => ?_, Nat.sub_zero] at h
    have := hL w
    split_ifs <;> omega
  · refine ⟨C.out, ⟨⟨C, rfl⟩, Quot.out_eq C⟩, ?_⟩
    rintro _ ⟨⟨C', rfl⟩, h'⟩
    rw [← h']
    exact congrArg _ (Quot.out_eq C').symm

end TopComb.TverbergGraphs
