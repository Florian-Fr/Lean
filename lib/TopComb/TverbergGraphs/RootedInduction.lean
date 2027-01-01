module

public import TopComb.TverbergGraphs.ConnectivityLemmas
public import TopComb.TverbergGraphs.RootSets

/-!
# The induction for complexes of partial proper list colorings of rooted graphs

Let `F` be a graph with a root in every component, and let `φ(w) = 2 deg(w) + χ(w)`, where `χ(w)` is
`0` or `1`, and `χ(w) = 1` for the roots. This file contains the induction that proves the
connectivity bound `v - 2 - κ`, `κ = ∑ max{0, φ(w) - |L_w|}`, of Theorem 3.3 of arXiv:2611.41670.
The induction uses only two properties of the graph: the condition for `χ(w) = 1` is inherited from
induced subgraphs, and every induced subgraph without isolated vertices contains a vertex as in Step
3 of the printed proof.

* `TopComb.TverbergGraphs.HasReduction`: the conclusion of Step 3 for an induced subgraph;
* `TopComb.TverbergGraphs.isAcyclicBelow_listColoringComplex_of_hasReduction`: the induction.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.TverbergGraphs

variable {Y κ : Type*} [DecidableEq Y] [DecidableEq κ] {F : SimpleGraph Y} {L : Y → Finset κ}
  {R : Type*} [CommRing R] {T : Finset Y → Y → Prop} {s ρ : Finset Y}

/-- The conclusion of Step 3 in the proof of Theorem 3.3 of arXiv:2611.41670 for the subgraph of `F`
induced on `s` with the root set `ρ`: there is a simplicial vertex that is not a root, or a vertex
`u` that is not a root, satisfies the condition `T`, and whose neighbors are two vertices `y₁`, `y₂`
of degree two that satisfy the condition `T`, and that after the deletion of `u` remain linked and
do not satisfy `T`. -/
def HasReduction (F : SimpleGraph Y) (T : Finset Y → Y → Prop) (s ρ : Finset Y) : Prop :=
  (∃ w ∈ s, w ∉ ρ ∧ ∀ y ∈ s, ∀ z ∈ s, F.Adj w y → F.Adj w z → y ≠ z → F.Adj y z) ∨
  ∃ u ∈ s, u ∉ ρ ∧ ∃ y₁ ∈ s, ∃ y₂ ∈ s, y₁ ≠ y₂ ∧ (∀ y ∈ s, F.Adj u y ↔ y = y₁ ∨ y = y₂) ∧
    T s u ∧ T s y₁ ∧ T s y₂ ∧ degreeIn F s y₁ = 2 ∧ degreeIn F s y₂ = 2 ∧
    ¬T (s.erase u) y₁ ∧ ¬T (s.erase u) y₂ ∧ Linked F (s.erase u) y₁ y₂

/-- The sum `κ = ∑ max{0, φ(w) - |L_w|}` over the vertices of the subgraph induced on `s`. -/
def deficit (F : SimpleGraph Y) (T : Finset Y → Y → Prop) (s ρ : Finset Y) (L : Y → Finset κ) : ℕ :=
  ∑ w ∈ s, (colorBound F T s ρ w - #(L w))

/-- The statement of the theorem for the subgraph induced on `s`, all root sets and all lists. -/
def BoundHolds (F : SimpleGraph Y) (T : Finset Y → Y → Prop) (R κ : Type*) [CommRing R]
    (s : Finset Y) : Prop :=
  ∀ (ρ : Finset Y) (L : Y → Finset κ) (m : ℕ), IsRootSet F s ρ → (∀ w ∉ s, L w = ∅) →
    m + deficit F T s ρ L ≤ #s → IsAcyclicBelow R (listColoringComplex F L) m

omit [DecidableEq κ] in
theorem deficit_eq_zero (h : ∀ w ∈ s, colorBound F T s ρ w ≤ #(L w)) : deficit F T s ρ L = 0 :=
  sum_eq_zero fun w hw => Nat.sub_eq_zero_of_le (h w hw)

/-- **Steps 2 and 4** of the proof of Theorem 3.3 of arXiv:2611.41670: a simplicial vertex `w` whose
deletion does not require additional roots. -/
theorem isAcyclicBelow_of_simplicial (hT : ∀ s t w, s ⊆ t → T s w → T t w)
    (ih : ∀ x ∈ s, BoundHolds F T R κ (s.erase x)) (hρ : IsRootSet F s ρ)
    (hL : ∀ w ∉ s, L w = ∅) (h0 : ∀ w ∈ s, colorBound F T s ρ w ≤ #(L w)) {w : Y} (hw : w ∈ s)
    (hLw : (L w).Nonempty) (hsimp : ∀ y ∈ s, ∀ z ∈ s, F.Adj w y → F.Adj w z → y ≠ z → F.Adj y z)
    {ρ' : Finset Y} (hρ' : IsRootSet F (s.erase w) ρ') (hsub : ρ' ⊆ ρ) :
    IsAcyclicBelow R (listColoringComplex F L) #s := by
  classical
  obtain ⟨c₀, hc₀⟩ := hLw
  have hcard (x) (hx : x ∈ s) : #s - 1 = #(s.erase x) := (card_erase_of_mem hx).symm
  let N : Finset Y := {y ∈ s | F.Adj w y ∧ c₀ ∈ L y}
  have hN (y : Y) : y ∈ N.toList ↔ F.Adj w y ∧ c₀ ∈ L y := by
    rw [mem_toList, mem_filter]
    refine and_iff_right_of_imp fun h => ?_
    by_contra hy
    rw [hL y hy] at h
    exact notMem_empty _ h.2
  have hNs (y : Y) (h : y ∈ N.toList) : y ∈ s ∧ F.Adj w y :=
    ⟨(mem_filter.1 (mem_toList.1 h)).1, ((hN y).1 h).1⟩
  refine isAcyclicBelow_listColoringComplex_of_chain hc₀ N.nodup_toList hN (fun ys₁ y ys₂ h => ?_)
    fun c hc hcc₀ => ?_
  · have hy := hNs y (by simp [h])
    have hnd := N.nodup_toList
    rw [h] at hnd
    have hys (z) (hz : z ∈ ys₁) : F.Adj y z := by
      have hz' := hNs z (by simp [h, hz])
      exact hsimp y hy.1 z hz'.1 hy.2 hz'.2 fun h' =>
        (List.nodup_append.1 hnd).2.2 z hz y (by simp) h'.symm
    obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := hρ.exists_erase y
    refine ih y hy.1 ρ₁ _ _ hρ₁ (fun z hz => eq_empty_of_forall_notMem fun b hb => ?_) ?_
    · obtain ⟨hb, hzy, -⟩ := mem_linkLists.1 hb
      have hb := (mem_dropColor.1 hb).1
      rw [hL z fun h => hz (mem_erase.2 ⟨hzy, h⟩)] at hb
      exact notMem_empty _ hb
    · rw [deficit_eq_zero fun z hz => ?_, add_zero, hcard y hy.1]
      obtain ⟨hzy, hzs⟩ := mem_erase.1 hz
      have hO := colorBound_erase_le (y := z) hT hy.1 hρ₁'
      have h1 := h0 z hzs
      by_cases hyz : F.Adj y z
      · have h2 : #((L z).erase c₀) ≤ #(linkLists F (dropColor L ys₁.toFinset c₀) y c₀ z) :=
          card_le_card fun b hb => mem_linkLists.2 ⟨mem_dropColor.2 ⟨mem_of_mem_erase hb,
            fun _ => ne_of_mem_erase hb⟩, hzy, fun _ => ne_of_mem_erase hb⟩
        have h3 := pred_card_le_card_erase (s := L z) (a := c₀)
        have h4 := hO.2.1 hyz
        omega
      · have h2 : #(L z) ≤ #(linkLists F (dropColor L ys₁.toFinset c₀) y c₀ z) :=
          card_le_card fun b hb => mem_linkLists.2 ⟨mem_dropColor.2 ⟨hb,
            fun h => absurd (hys z (List.mem_toFinset.1 h)) hyz⟩, hzy, fun h => absurd h hyz⟩
        have h4 := hO.1 hyz
        omega
  · refine ih w hw ρ' _ _ hρ' (fun z hz => eq_empty_of_forall_notMem fun b hb => ?_) ?_
    · obtain ⟨hb, hzy, -⟩ := mem_linkLists.1 hb
      have hb := (mem_dropColor.1 hb).1
      rw [hL z fun h => hz (mem_erase.2 ⟨hzy, h⟩)] at hb
      exact notMem_empty _ hb
    · rw [deficit_eq_zero fun z hz => ?_, add_zero, hcard w hw]
      obtain ⟨hzw, hzs⟩ := mem_erase.1 hz
      have hO := colorBound_erase_le (F := F) (y := z) hT hw fun y hy => .inl (hsub hy)
      have h1 := h0 z hzs
      by_cases hwz : F.Adj w z
      · have h2 : #(((L z).erase c₀).erase c) ≤
            #(linkLists F (dropColor L N.toList.toFinset c₀) w c z) :=
          card_le_card fun b hb => mem_linkLists.2 ⟨mem_dropColor.2
            ⟨mem_of_mem_erase (mem_of_mem_erase hb),
              fun _ => ne_of_mem_erase (mem_of_mem_erase hb)⟩, hzw, fun _ => ne_of_mem_erase hb⟩
        have h3 := pred_card_le_card_erase (s := L z) (a := c₀)
        have h3' := pred_card_le_card_erase (s := (L z).erase c₀) (a := c)
        have h4 := hO.2.2 hwz fun h => hsub h
        omega
      · have h2 : #(L z) ≤ #(linkLists F (dropColor L N.toList.toFinset c₀) w c z) :=
          card_le_card fun b hb => mem_linkLists.2 ⟨mem_dropColor.2 ⟨hb,
            fun h => absurd ((hN z).1 (List.mem_toFinset.1 h)).1 hwz⟩, hzw, fun h => absurd h hwz⟩
        have h4 := hO.1 hwz
        omega

/-- **Step 5** of the proof of Theorem 3.3 of arXiv:2611.41670: a vertex `u` on a cycle whose
neighbors have degree two. -/
theorem isAcyclicBelow_of_cycle_vertex (hT : ∀ s t w, s ⊆ t → T s w → T t w)
    (hρ : IsRootSet F s ρ) (hL : ∀ w ∉ s, L w = ∅)
    (h0 : ∀ w ∈ s, colorBound F T s ρ w ≤ #(L w)) {u y₁ y₂ : Y} (hu : u ∈ s)
    (ih : BoundHolds F T R κ (s.erase u)) (huρ : u ∉ ρ) (hy₁ : y₁ ∈ s) (hy₂ : y₂ ∈ s)
    (h12 : y₁ ≠ y₂) (hN : ∀ y ∈ s, F.Adj u y ↔ y = y₁ ∨ y = y₂) (hTu : T s u) (hT₁ : T s y₁)
    (hT₂ : T s y₂) (hd₁ : degreeIn F s y₁ = 2) (hd₂ : degreeIn F s y₂ = 2)
    (hT₁' : ¬T (s.erase u) y₁) (hT₂' : ¬T (s.erase u) y₂) (hlink : Linked F (s.erase u) y₁ y₂) :
    IsAcyclicBelow R (listColoringComplex F L) #s := by
  classical
  have hcard : #(s.erase u) + 1 = #s := card_erase_add_one hu
  have hu₁ : F.Adj u y₁ := (hN y₁ hy₁).2 (.inl rfl)
  have hu₂ : F.Adj u y₂ := (hN y₂ hy₂).2 (.inr rfl)
  have hρ' : IsRootSet F (s.erase u) ρ := hρ.erase_of_linked huρ fun y hy z hz h h' => by
    rcases (hN y (mem_of_mem_erase hy)).1 h with h1 | h1 <;>
      rcases (hN z (mem_of_mem_erase hz)).1 h' with h2 | h2 <;> rw [h1, h2]
    · exact .refl _
    · exact hlink
    · exact hlink.symm
    · exact .refl _
  have hbound (y) (hd : degreeIn F s y = 2) (hTy : T s y) : colorBound F T s ρ y = 5 := by
    rw [colorBound, hd, ite_eq_left (.inr hTy)]
  have hL₁ := (hbound y₁ hd₁ hT₁).symm.le.trans (h0 y₁ hy₁)
  have hL₂ := (hbound y₂ hd₂ hT₂).symm.le.trans (h0 y₂ hy₂)
  have hdu : degreeIn F s u = 2 := by
    rw [degreeIn, ← card_pair h12]
    congr 1
    ext y
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · exact fun h => (hN y h.1).1 h.2
    · rintro (rfl | rfl)
      · exact ⟨hy₁, hu₁⟩
      · exact ⟨hy₂, hu₂⟩
  have hLu := (hbound u hdu hTu).symm.le.trans (h0 u hu)
  -- the values of `φ` at `y₁` and `y₂` after the deletion of `u`
  have hafter (y) (hd : degreeIn F s y = 2) (hTy : ¬T (s.erase u) y) (huy : F.Adj u y) :
      colorBound F T (s.erase u) ρ y = 2 + if y ∈ ρ then 1 else 0 := by
    have := degreeIn_erase_of_adj hu huy
    rw [colorBound, show degreeIn F (s.erase u) y = 1 by omega]
    simp [hTy]
  have hroot : ¬(y₁ ∈ ρ ∧ y₂ ∈ ρ) := fun h =>
    h12 (hρ.eq_of_linked y₁ h.1 y₂ h.2 (hlink.mono (erase_subset _ _)))
  have hΓ (Γ : Finset κ) (m : ℕ) (h3 : #Γ ≤ 3) (hm : m + (#Γ - 2) ≤ #(s.erase u)) :
      IsAcyclicBelow R (listColoringComplex F (dropColors F L u Γ)) m := by
    refine ih ρ _ _ hρ' (fun z hz => eq_empty_of_forall_notMem fun b hb => ?_) ?_
    · obtain ⟨hb, hzu, -⟩ := mem_dropColors.1 hb
      rw [hL z fun h => hz (mem_erase.2 ⟨hzu, h⟩)] at hb
      exact notMem_empty _ hb
    · refine le_trans (Nat.add_le_add_left ?_ m) hm
      have hy₁' : y₁ ∈ s.erase u := mem_erase.2 ⟨hu₁.ne', hy₁⟩
      have hy₂' : y₂ ∈ (s.erase u).erase y₁ := mem_erase.2 ⟨h12.symm, mem_erase.2 ⟨hu₂.ne', hy₂⟩⟩
      have hlist (y) (hy : y ≠ u) : #(L y) - #Γ ≤ #(dropColors F L u Γ y) :=
        (le_card_sdiff Γ (L y)).trans (card_le_card fun b hb => mem_dropColors.2
          ⟨(mem_sdiff.1 hb).1, hy, fun _ => (mem_sdiff.1 hb).2⟩)
      rw [deficit, ← add_sum_erase _ _ hy₁', ← add_sum_erase _ _ hy₂', sum_eq_zero fun z hz => ?_]
      · rw [hafter y₁ hd₁ hT₁' hu₁, hafter y₂ hd₂ hT₂' hu₂]
        have h1 := hlist y₁ hu₁.ne'
        have h2 := hlist y₂ hu₂.ne'
        split_ifs with h h' h'
        · exact absurd ⟨h, h'⟩ hroot
        all_goals omega
      · obtain ⟨hz₂, hz⟩ := mem_erase.1 hz
        obtain ⟨hz₁, hz⟩ := mem_erase.1 hz
        obtain ⟨hzu, hz⟩ := mem_erase.1 hz
        have hadj : ¬F.Adj u z := fun h => ((hN z hz).1 h).elim hz₁ hz₂
        have h1 := (colorBound_erase_le (F := F) (y := z) (ρ := ρ) (ρ' := ρ) hT hu
          fun _ h => .inl h).1 hadj
        have h2 : #(L z) ≤ #(dropColors F L u Γ z) := card_le_card fun b hb =>
          mem_dropColors.2 ⟨hb, hzu, fun h => absurd h hadj⟩
        have h3 := h0 z hz
        omega
  obtain ⟨S, hSu, hS⟩ := exists_subset_card_eq ((by omega : 3 ≤ 5).trans hLu)
  refine isAcyclicBelow_listColoringComplex_of_cones (S := S) (card_pos.1 (by omega)) hSu
    (fun σ hσ => ?_) (fun Γ hΓS h2 => ?_) fun c _ => ?_
  · -- the vertices `y₁` and `y₂` have at most two colors
    have hσu (v) (hv : v ∈ σ) : v.1 ≠ u := by
      intro h
      have := hσ.2.1 v hv
      rw [h, Function.update_self] at this
      exact notMem_empty _ this
    have hle : #((σ.filter fun v => v.1 ∈ ({y₁, y₂} : Finset Y)).image Sigma.snd) < #S := by
      have h1 : #(σ.filter fun v => v.1 ∈ ({y₁, y₂} : Finset Y)) ≤ #({y₁, y₂} : Finset Y) :=
        card_le_card_of_injOn Sigma.fst (fun v hv => (mem_filter.1 hv).2) fun v hv w hw h =>
          hσ.2.2.1 v (mem_filter.1 hv).1 w (mem_filter.1 hw).1 h
      have h2 := card_image_le (s := σ.filter fun v => v.1 ∈ ({y₁, y₂} : Finset Y)) (f := Sigma.snd)
      rw [card_pair h12] at h1
      omega
    obtain ⟨c, hc, hcσ⟩ := exists_mem_notMem_of_card_lt_card hle
    refine ⟨c, hc, hσ.1, fun v hv => mem_linkLists.2 ?_, hσ.2.2⟩
    have hvL := hσ.2.1 v hv
    rw [Function.update_of_ne (hσu v hv)] at hvL
    refine ⟨hvL, hσu v hv, fun hadj h => hcσ (mem_image.2 ⟨v, mem_filter.2 ⟨hv, ?_⟩, h⟩)⟩
    have hvs : v.1 ∈ s := by
      by_contra hvs
      rw [hL _ hvs] at hvL
      exact notMem_empty _ hvL
    rw [mem_insert, mem_singleton]
    exact (hN _ hvs).1 hadj
  · have := card_le_card hΓS
    have hs2 : 1 < #s := one_lt_card.2 ⟨y₁, hy₁, y₂, hy₂, h12⟩
    exact hΓ Γ _ (by omega) (by omega)
  · rw [← dropColors_singleton]
    exact hΓ {c} _ (by simp) (by rw [card_singleton]; omega)

/-- **The induction in the proof of Theorem 3.3 of arXiv:2611.41670.** Let `F` be a graph and let
`T s w` be a condition for a vertex `w` of the subgraph induced on `s` that is inherited by larger
sets `s`. Assume that every nonempty induced subgraph without isolated vertices has a reduction in
the sense of `HasReduction` for every root set. Then for every finite set `s` of vertices, every
root set `ρ` of `F[s]`, and lists `L` with an infinite set of possible colors, the complex of
partial proper list colorings of `F[s]` is homologically `(v - 2 - κ)`-connected, `v = |s|`. -/
theorem isAcyclicBelow_listColoringComplex_of_hasReduction [Infinite κ]
    (hT : ∀ s t w, s ⊆ t → T s w → T t w)
    (hred : ∀ s ρ : Finset Y, s.Nonempty → (∀ v ∈ s, ∃ w ∈ s, F.Adj v w) → IsRootSet F s ρ →
      HasReduction F T s ρ) (s : Finset Y) : BoundHolds F T R κ s := by
  classical
  induction s using Finset.strongInduction with
  | H s ihs =>
  have ih (x) (hx : x ∈ s) : BoundHolds F T R κ (s.erase x) := ihs _ (erase_ssubset hx)
  suffices h : ∀ (k : ℕ) (ρ : Finset Y) (L : Y → Finset κ) (m : ℕ), IsRootSet F s ρ →
      (∀ w ∉ s, L w = ∅) → deficit F T s ρ L ≤ k → m + k ≤ #s →
        IsAcyclicBelow R (listColoringComplex F L) m from
    fun ρ L m hρ hL hm => h _ ρ L m hρ hL le_rfl hm
  intro k
  induction k with
  | zero =>
    intro ρ L m hρ hL hk hm
    refine IsAcyclicBelow.mono ?_ hm
    have h0 (w) (hw : w ∈ s) : colorBound F T s ρ w ≤ #(L w) :=
      Nat.sub_eq_zero_iff_le.1 (sum_eq_zero_iff.1 (Nat.le_zero.1 hk) w hw)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact isAcyclicBelow_zero
    by_cases hiso : ∃ w ∈ s, ∀ y ∈ s, ¬F.Adj w y
    · obtain ⟨w, hw, hwN⟩ := hiso
      refine isAcyclicBelow_of_simplicial hT ih hρ hL h0 hw ?_
        (fun y hy _ _ h => absurd h (hwN y hy)) (hρ.erase_of_forall_not_adj hwN) (erase_subset _ _)
      have h1 := h0 w hw
      rw [colorBound, ite_eq_left (.inl (hρ.mem_of_forall_not_adj hw hwN))] at h1
      exact card_pos.1 (by omega)
    · push Not at hiso
      rcases hred s ρ hs hiso hρ with ⟨w, hw, hwρ, hsimp⟩ | ⟨u, hu, huρ, y₁, hy₁, y₂, hy₂, h12, hN,
        hTu, hT₁, hT₂, hd₁, hd₂, hT₁', hT₂', hlink⟩
      · refine isAcyclicBelow_of_simplicial hT ih hρ hL h0 hw ?_ hsimp
          (hρ.erase_of_linked hwρ fun y hy z hz h h' => ?_) subset_rfl
        · obtain ⟨y, hy, hwy⟩ := hiso w hw
          have h1 := h0 w hw
          have h2 := degreeIn_erase_of_adj hy hwy.symm
          rw [colorBound] at h1
          exact card_pos.1 (by omega)
        · by_cases hyz : y = z
          · exact hyz ▸ .refl y
          · exact .of_adj hy hz (hsimp y (mem_of_mem_erase hy) z (mem_of_mem_erase hz) h h' hyz)
      · exact isAcyclicBelow_of_cycle_vertex hT hρ hL h0 hu (ih u hu) huρ hy₁ hy₂ h12 hN hTu hT₁
          hT₂ hd₁ hd₂ hT₁' hT₂' hlink
  | succ k ihk =>
    intro ρ L m hρ hL hk hm
    by_cases hle : deficit F T s ρ L ≤ k
    · exact ihk ρ L m hρ hL hle (by omega)
    obtain ⟨w, hw, hwk⟩ : ∃ w ∈ s, 0 < colorBound F T s ρ w - #(L w) := by
      by_contra! hno
      refine hle (le_of_eq_of_le (sum_eq_zero fun w hw => ?_) (Nat.zero_le k))
      exact Nat.le_zero.1 (hno w hw)
    -- a color `c` that lies in no list
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (s.biUnion L)
    have hcL (y) : c ∉ L y := by
      by_cases hy : y ∈ s
      · exact fun h => hc (mem_biUnion.2 ⟨y, hy, h⟩)
      · rw [hL y hy]
        exact notMem_empty _
    have hsum := add_sum_erase s (fun w => colorBound F T s ρ w - #(L w)) hw
    rw [deficit, ← hsum] at hk
    let L' := Function.update L w (insert c (L w))
    have hL'w : L' w = insert c (L w) := Function.update_self ..
    have hL' (y) (hy : y ≠ w) : L' y = L y := Function.update_of_ne hy ..
    have h1 : IsAcyclicBelow R (listColoringComplex F L') m := by
      refine (ihk ρ L' (m + 1) hρ (fun y hy => ?_) ?_ (by omega)).mono (Nat.le_succ m)
      · rw [hL' y fun h => hy (h ▸ hw), hL y hy]
      · rw [deficit, ← add_sum_erase _ _ hw, hL'w, card_insert_of_notMem (hcL w),
          sum_congr rfl fun y hy => by rw [hL' y (ne_of_mem_erase hy)]]
        omega
    have h2 : IsAcyclicBelow R (listColoringComplex F (linkLists F L' w c)) m := by
      obtain ⟨ρ', hρ', hρ''⟩ := hρ.exists_erase w
      have hsub (y) (hy : y ≠ w) : L y ⊆ linkLists F L' w c y := fun b hb =>
        mem_linkLists.2 ⟨by rwa [hL' y hy], hy, fun _ h => hcL y (h ▸ hb)⟩
      refine ih w hw ρ' _ m hρ' (fun z hz => eq_empty_of_forall_notMem fun b hb => ?_) ?_
      · obtain ⟨hb, hzw, -⟩ := mem_linkLists.1 hb
        rw [hL' z hzw, hL z fun h => hz (mem_erase.2 ⟨hzw, h⟩)] at hb
        exact notMem_empty _ hb
      · have h3 : deficit F T (s.erase w) ρ' (linkLists F L' w c) ≤
            ∑ y ∈ s.erase w, (colorBound F T s ρ y - #(L y)) := by
          refine sum_le_sum fun y hy => tsub_le_tsub ?_
            (card_le_card (hsub y (ne_of_mem_erase hy)))
          have hO := colorBound_erase_le (y := y) hT hw hρ''
          by_cases hwy : F.Adj w y
          · exact (Nat.le_succ _).trans (hO.2.1 hwy)
          · exact hO.1 hwy
        have h4 := card_erase_add_one hw
        omega
    have h3 := isAcyclicBelow_erase (F := F) (L := L') (w := w) (c := c)
      (by rw [hL'w]; exact mem_insert_self _ _) h1 h2
    rwa [hL'w, erase_insert (hcL w), Function.update_idem, Function.update_eq_self] at h3

end TopComb.TverbergGraphs
