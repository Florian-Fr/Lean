module

public import TopComb.TreePartitions.CommonWeights
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Inward partitions and rainbow partitions of tree orders

Let `V` be a rooted tree as an order (`IsTreeOrder`), whose edges are the elements other than the
root.

* `IsTreeOrder.exists_inward_parts`: for the colors `c` of a set with `|V|` elements, all but one of
  which carry an orientation of the edges, there are a nonempty set `F` of edges and a bijection `γ`
  from the colors to the vertices such that the part of `γ c` given by `F` is inward for the
  orientation `c`: all edges of `F` at this part are directed towards it.
* `IsTreeOrder.exists_rainbow`: if `E c` contains fewer than `k` edges for each of `k` colors `c`,
  then the vertices can be colored such that the vertices of each color `c` form a subtree, if there
  are any, and this subtree contains no edge of `E c`.

## References

* M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, Z. Lonc, P. Rzążewski, *A rainbow partition
  theorem for trees and connected maximin share allocations of chores*, arXiv:2609.38628,
  Theorems 1.2 and 1.4.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace TopComb.TreePartitions

variable {V : Type*} [PartialOrder V] {F : Finset V} {r s t x : V} {κ : Type*}

/-- The part with the top `s` given by the set `F` of edges is **inward** for the orientation in
which the edges of `up` are directed towards the root: the edge above `s` is directed downwards,
and the edges of `F` below the part are directed upwards. -/
def IsInwardPart (up : V → Prop) (F : Finset V) (s : V) : Prop :=
  (s ∈ F → ¬ up s) ∧ ∀ f ∈ branches F s, up f

/-- **Inward partitions of an oriented tree.** -/
theorem IsTreeOrder.exists_inward_parts [Fintype V] (hV : IsTreeOrder V) (hr : ∀ x, x ≤ r)
    [Fintype κ] (hκ : Fintype.card κ = Fintype.card V) (h2 : 2 ≤ Fintype.card V) (c₀ : κ)
    (up : κ → V → Prop) :
    ∃ F : Finset V, F.Nonempty ∧ r ∉ F ∧ ∃ γ : κ ≃ V,
      ∀ c, c ≠ c₀ → IsInwardPart (up c) F (partTop F r (γ c)) := by
  obtain ⟨L, hL⟩ : ∃ L, Fintype.card V = L + 1 := ⟨Fintype.card V - 1, by omega⟩
  have e : {c : κ // c ≠ c₀} ≃ Fin L := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, hκ, hL, Fintype.card_subtype_eq]; rfl)
  obtain ⟨w, hw, hwr, hsum, β, hβ, hmin⟩ :=
    hV.exists_common_weights hr (by omega) hL fun c => up (e.symm c)
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Set.range β := by
    by_contra! h
    have := Fintype.card_le_of_surjective β h
    rw [Fintype.card_fin] at this
    omega
  let γ : κ → V := fun c => if h : c = c₀ then v else β (e ⟨c, h⟩)
  have hγ : Function.Injective γ := by
    intro c c' h
    simp only [γ] at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · exact absurd ⟨_, h.symm⟩ hv
    · exact absurd ⟨_, h⟩ hv
    · simpa using e.injective (hβ h)
  refine ⟨univ.filter fun f => w f ≠ 0, ?_, by simp [hwr],
    Equiv.ofBijective γ ((Fintype.bijective_iff_injective_and_card γ).2 ⟨hγ, hκ⟩), fun c hc => ?_⟩
  · by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    rw [sum_eq_zero fun f hf => not_not.1 (h hf)] at hsum
    exact zero_ne_one hsum
  · have hm : ∀ z, awayCost w (up c) (γ c) ≤ awayCost w (up c) z := fun z => by
      have := hmin (e ⟨c, hc⟩) z
      rw [e.symm_apply_apply] at this
      simpa [γ, hc] using this
    exact ⟨fun h => hV.not_up_top hr hw hwr hm (mem_filter.1 h).2, fun f hf =>
      hV.up_branch hr hw hm hf⟩

/-! ### Parts in a subset -/

theorem IsTreeOrder.partTop_subtype (hV : IsTreeOrder V) {p : V → Prop} (F : Finset (Subtype p))
    (r x : Subtype p) :
    partTop (F.map (Function.Embedding.subtype p)) r.1 x.1 = (partTop F r x).1 := by
  rcases (hV.subtype p).partTop_cases F r x with h | h
  · refine partTop_eq_of_least (mem_map_of_mem _ h.1) h.2.1 fun g hg hxg => ?_
    obtain ⟨g, hg', rfl⟩ := mem_map.1 hg
    exact h.2.2 g hg' hxg
  · rw [h.2]
    refine partTop_eq_root fun g hg hxg => ?_
    obtain ⟨g, hg', rfl⟩ := mem_map.1 hg
    exact h.1 g hg' hxg

theorem mem_branches_subtype {p : V → Prop} {F : Finset (Subtype p)} {s f : Subtype p} :
    f.1 ∈ branches (F.map (Function.Embedding.subtype p)) s.1 ↔ f ∈ branches F s := by
  simp only [mem_branches, mem_map, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨⟨f', hf, h⟩, h1, h2⟩
    exact ⟨Subtype.ext h ▸ hf, h1, fun g hg hfg => h2 g.1 ⟨g, hg, rfl⟩ hfg⟩
  · rintro ⟨hf, h1, h2⟩
    exact ⟨⟨f, hf, rfl⟩, h1, by rintro _ ⟨g, hg, rfl⟩ hfg; exact h2 g hg hfg⟩

/-! ### The splitting step -/

/-- **The splitting step.** Let `U` be a subtree with the top `t`, and let `C` be a set of colors
`c` with sets `E c` of `|C| - 1` edges of `U` each. Then there are a nonempty set `F` of edges of
one color `c₀` and a distribution of the colors to the parts given by `F`, by means of a bijection
`γ` from `C` to `E c₀ ∪ {t}`, such that every part that receives the color `c` contains fewer
edges of `E c` than it receives colors. -/
theorem IsTreeOrder.exists_splitting (hV : IsTreeOrder V) {U : Finset V} (hU : IsSubtree t U)
    {C : Finset κ} {E : κ → Finset V} (hEU : ∀ c ∈ C, E c ⊆ U.erase t)
    (hE : ∀ c ∈ C, #(E c) + 1 = #C) (h2 : 2 ≤ #C) {c₀ : κ} (hc₀ : c₀ ∈ C) :
    ∃ F ⊆ E c₀, F.Nonempty ∧ ∃ γ : κ → V, Set.BijOn γ C (insert t (E c₀) : Finset V) ∧
      ∀ c ∈ C, #{x ∈ E c | partTop F t x = partTop F t (γ c) ∧ x ≠ partTop F t (γ c)} <
        #{c' ∈ C | partTop F t (γ c') = partTop F t (γ c)} := by
  have htE : t ∉ E c₀ := fun h => notMem_erase t U (hEU c₀ hc₀ h)
  have hDU : insert t (E c₀) ⊆ U :=
    insert_subset hU.top_mem ((hEU c₀ hc₀).trans (erase_subset t U))
  have hDcard : #(insert t (E c₀)) = #C := by rw [card_insert_of_notMem htE, hE c₀ hc₀]
  let p : V → Prop := (· ∈ insert t (E c₀))
  let r : Subtype p := ⟨t, mem_insert_self t _⟩
  have hcardp : Fintype.card (Subtype p) = #C := by rw [Fintype.card_coe]; exact hDcard
  let up : κ → V → Prop := fun c f => #{x ∈ insert t (E c₀) | x ≤ f} ≤ #{x ∈ E c | x ≤ f}
  obtain ⟨F', hF', hrF', γ', hγ'⟩ := (hV.subtype p).exists_inward_parts (r := r)
    (fun x => hU.le_top x.1 (hDU x.2)) (κ := C) (by rw [hcardp, Fintype.card_coe])
    (by rw [hcardp]; exact h2) ⟨c₀, hc₀⟩ fun c f => up c.1 f.1
  let F : Finset V := F'.map (Function.Embedding.subtype p)
  have hFD : F ⊆ insert t (E c₀) := fun f hf => by
    obtain ⟨f, -, rfl⟩ := mem_map.1 hf
    exact f.2
  have htF : t ∉ F := fun h => by
    obtain ⟨f, hf, h⟩ := mem_map.1 h
    exact hrF' ((Subtype.ext h : f = r) ▸ hf)
  let γ : κ → V := fun c => if h : c ∈ C then (γ' ⟨c, h⟩).1 else t
  have hγeq : ∀ c (h : c ∈ C), γ c = (γ' ⟨c, h⟩).1 := fun c h => by simp only [γ, h, dite_true]
  have hbij : Set.BijOn γ C (insert t (E c₀) : Finset V) := by
    refine ⟨fun c hc => ?_, fun c hc c' hc' h => ?_, fun x hx => ?_⟩
    · rw [hγeq c hc]; exact (γ' ⟨c, hc⟩).2
    · rw [hγeq c hc, hγeq c' hc'] at h
      simpa using γ'.injective (Subtype.ext h)
    · refine ⟨(γ'.symm ⟨x, hx⟩).1, (γ'.symm ⟨x, hx⟩).2, ?_⟩
      rw [hγeq _ (γ'.symm ⟨x, hx⟩).2]
      exact congrArg Subtype.val (γ'.apply_symm_apply ⟨x, hx⟩)
  have hcount : ∀ s, #{c ∈ C | partTop F t (γ c) = s} =
      #{x ∈ insert t (E c₀) | partTop F t x = s} := fun s => by
    refine card_bij (fun c _ => γ c) (fun c hc => ?_) (fun c hc c' hc' h => ?_) fun x hx => ?_
    · rw [mem_filter] at hc ⊢
      exact ⟨hbij.1 hc.1, hc.2⟩
    · exact hbij.2.1 (mem_filter.1 hc).1 (mem_filter.1 hc').1 h
    · rw [mem_filter] at hx
      obtain ⟨c, hc, rfl⟩ := hbij.2.2 hx.1
      exact ⟨c, mem_filter.2 ⟨hc, hx.2⟩, rfl⟩
  refine ⟨F, fun f hf => (mem_insert.1 (hFD hf)).resolve_left fun h => htF (h ▸ hf),
    hF'.map, γ, hbij, fun c hc => ?_⟩
  rw [hcount]
  have hFt : ∀ f ∈ F, f ≤ t := fun f hf => hU.le_top f (hDU (hFD hf))
  have hs : partTop F t (γ c) ∈ insert t F := hV.partTop_mem_insert
  have hsD : partTop F t (γ c) ∈ insert t (E c₀) := by
    rcases mem_insert.1 hs with h | h
    · rw [h]; exact mem_insert_self _ _
    · exact hFD h
  have hself := hV.partTop_self hFt hs
  by_cases hcc : c = c₀
  · subst hcc
    refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
    · rw [mem_filter] at hx ⊢
      exact ⟨mem_insert_of_mem hx.1, hx.2.1⟩
    · exact (mem_filter.1 (h (mem_filter.2 ⟨hsD, hself⟩))).2.2 rfl
  · have hin : IsInwardPart (up c) F (partTop F t (γ c)) := by
      have h := hγ' ⟨c, hc⟩ fun h => hcc (congrArg Subtype.val h)
      have heq : partTop F t (γ c) = (partTop F' r (γ' ⟨c, hc⟩)).1 := by
        rw [hγeq c hc]
        exact hV.partTop_subtype F' r _
      rw [heq]
      refine ⟨fun h' => ?_, fun f hf => ?_⟩
      · obtain ⟨f, hf, h'⟩ := mem_map.1 h'
        exact h.1 ((Subtype.ext h' : f = _) ▸ hf)
      · obtain ⟨f, -, rfl⟩ := mem_map.1 (mem_branches.1 hf).1
        exact h.2 f (mem_branches_subtype.1 hf)
    set s := partTop F t (γ c)
    -- the difference of the numbers of edges of the two colors
    let μ : V → ℤ := fun x => (if x ∈ insert t (E c₀) then 1 else 0) - if x ∈ E c then 1 else 0
    have hμ : ∀ q : V → Prop, ∑ x ∈ U with q x, μ x =
        (#{x ∈ insert t (E c₀) | q x} : ℤ) - #{x ∈ E c | q x} := fun q => by
      have h : ∀ A ⊆ U, ∑ x ∈ U with q x, (if x ∈ A then (1 : ℤ) else 0) = #{x ∈ A | q x} :=
        fun A hA => by
          rw [sum_boole]
          congr 2
          ext x
          simp only [mem_filter]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hA h.1, h.2⟩, h.1⟩⟩
      simp only [μ, sum_sub_distrib]
      rw [h _ hDU, h _ ((hEU c hc).trans (erase_subset t U))]
    have h := hV.sum_le_sum_part hU (hFD.trans hDU) hs μ fun f hf => by
      rw [hμ]
      have : up c f := hin.2 f hf
      simp only [up] at this
      omega
    have hpos : 0 < ∑ x ∈ U with x ≤ s, μ x := by
      rw [hμ]
      rcases mem_insert.1 hs with h | h
      · rw [h, filter_true_of_mem fun x hx => hU.le_top x (hDU hx),
          filter_true_of_mem fun x hx => hU.le_top x (mem_of_mem_erase (hEU c hc hx)), hDcard,
          ← hE c hc]
        push_cast
        omega
      · have : ¬ up c s := hin.1 h
        simp only [up] at this
        omega
    have h3 := hpos.trans_le h
    rw [hμ] at h3
    have h4 : #{x ∈ E c | partTop F t x = s ∧ x ≠ s} ≤ #{x ∈ E c | partTop F t x = s} :=
      card_le_card (monotone_filter_right _ fun x _ hx => hx.1)
    omega

/-! ### Rainbow partitions -/

/-- **Rainbow partitions of a tree order.** Let `U` be a subtree with the top `t`, and let `C` be
a nonempty set of colors `c` with sets `E c`, each of which contains fewer than `|C|` edges of
`U`. Then the vertices of `U` can be colored with the colors of `C` such that the set of the
vertices of each color `c` is empty or a subtree without edges of `E c`. -/
theorem IsTreeOrder.exists_rainbow (hV : IsTreeOrder V) (E : κ → Finset V) :
    ∀ (n : ℕ) (C : Finset κ), #C = n → C.Nonempty → ∀ (t : V) (U : Finset V), IsSubtree t U →
      (∀ c ∈ C, #{x ∈ U | x ≠ t ∧ x ∈ E c} < #C) →
      ∃ χ : V → κ, (∀ x ∈ U, χ x ∈ C) ∧ ∀ c ∈ C, {x ∈ U | χ x = c}.Nonempty →
        ∃ s, IsSubtree s {x ∈ U | χ x = c} ∧ ∀ x ∈ U, χ x = c → x ∈ E c → x = s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C hn hC t U hU hE
  by_cases hUC : #U ≤ #C
  · -- single vertices
    obtain ⟨χ, hχ, hinj⟩ : ∃ χ : V → κ, (∀ x ∈ U, χ x ∈ C) ∧ Set.InjOn χ U := by
      obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := U) (β := C)
        (by rwa [Fintype.card_coe, Fintype.card_coe])
      refine ⟨fun x => if h : x ∈ U then (g ⟨x, h⟩).1 else hC.choose, fun x hx => ?_,
        fun x hx y hy h => ?_⟩
      · simp only [hx, dite_true]; exact (g ⟨x, hx⟩).2
      · rw [mem_coe] at hx hy
        simp only [hx, hy, dite_true] at h
        simpa using g.injective (Subtype.ext h)
    refine ⟨χ, hχ, fun c hc ⟨x, hx⟩ => ⟨x, ?_, fun y hy hyc _ => ?_⟩⟩
    · rw [mem_filter] at hx
      convert isSubtree_singleton x using 1
      ext y
      rw [mem_filter, mem_singleton]
      exact ⟨fun h => hinj h.1 hx.1 (h.2.trans hx.2.symm), fun h => h ▸ hx⟩
    · rw [mem_filter] at hx
      exact hinj hy hx.1 (hyc.trans hx.2.symm)
  push Not at hUC
  by_cases h1 : #C = 1
  · -- one color
    obtain ⟨c, rfl⟩ := card_eq_one.1 h1
    refine ⟨fun _ => c, fun _ _ => mem_singleton_self c,
      fun c' hc' _ => ⟨t, ?_, fun x hx _ hxE => ?_⟩⟩
    · rw [mem_singleton] at hc'
      rwa [filter_true_of_mem fun _ _ => hc'.symm]
    · by_contra hxt
      have := hE c' hc'
      rw [card_singleton, Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff] at this
      exact this hx ⟨hxt, hxE⟩
  have h2 : 2 ≤ #C := by have := hC.card_pos; omega
  -- all colors get exactly `|C| - 1` edges
  have hex : ∀ c ∈ C, ∃ E' : Finset V, {x ∈ U | x ≠ t ∧ x ∈ E c} ⊆ E' ∧ E' ⊆ U.erase t ∧
      #E' = #C - 1 := fun c hc => by
    refine exists_subsuperset_card_eq (fun x hx => ?_) (Nat.le_sub_one_of_lt (hE c hc)) ?_
    · rw [mem_filter] at hx
      exact mem_erase.2 ⟨hx.2.1, hx.1⟩
    · rw [card_erase_of_mem hU.top_mem]; omega
  choose! E' hEE' hE'U hE'card using hex
  obtain ⟨c₀, hc₀⟩ := hC
  obtain ⟨F, hFE, hF, γ, hγ, hlt⟩ := hV.exists_splitting hU hE'U
    (fun c hc => by rw [hE'card c hc]; omega) h2 hc₀
  have hFU : F ⊆ U := hFE.trans ((hE'U c₀ hc₀).trans (erase_subset t U))
  have hFt : ∀ f ∈ F, f ≤ t := fun f hf => hU.le_top f (hFU hf)
  have htF : t ∉ F := fun h => notMem_erase t U (hE'U c₀ hc₀ (hFE h))
  let G : V → Finset κ := fun s => {c ∈ C | partTop F t (γ c) = s}
  have hGne : ∀ s ∈ insert t F, (G s).Nonempty := fun s hs => by
    obtain ⟨c, hc, h⟩ := hγ.2.2 (insert_subset_insert t hFE hs)
    exact ⟨c, mem_filter.2 ⟨hc, by rw [h]; exact hV.partTop_self hFt hs⟩⟩
  have hGlt : ∀ s ∈ insert t F, #(G s) < n := fun s hs => by
    obtain ⟨s', hs', hne⟩ : ∃ s' ∈ insert t F, s' ≠ s := by
      obtain ⟨f, hf⟩ := hF
      by_cases h : s = t
      · exact ⟨f, mem_insert_of_mem hf, fun h' => htF (h ▸ h' ▸ hf)⟩
      · exact ⟨t, mem_insert_self t F, Ne.symm h⟩
    obtain ⟨c, hc⟩ := hGne s' hs'
    rw [← hn]
    refine card_lt_card ⟨filter_subset _ C, fun h => hne ?_⟩
    rw [mem_filter] at hc
    rw [← hc.2, (mem_filter.1 (h hc.1)).2]
  have hstep : ∀ s ∈ insert t F, ∃ χ : V → κ,
      (∀ x ∈ U.filter fun x => partTop F t x = s, χ x ∈ G s) ∧
      ∀ c ∈ G s, {x ∈ U.filter fun x => partTop F t x = s | χ x = c}.Nonempty →
        ∃ s', IsSubtree s' {x ∈ U.filter fun x => partTop F t x = s | χ x = c} ∧
          ∀ x ∈ U.filter fun x => partTop F t x = s, χ x = c → x ∈ E c → x = s' := fun s hs => by
    refine ih _ (hGlt s hs) (G s) rfl (hGne s hs) s _ (hV.isSubtree_part hU hFU hs) fun c hc => ?_
    rw [mem_filter] at hc
    refine (card_le_card fun x hx => ?_).trans_lt (hc.2 ▸ hlt c hc.1)
    simp only [mem_filter] at hx ⊢
    refine ⟨hEE' c hc.1 (mem_filter.2 ⟨hx.1.1, fun h => hx.2.1 ?_, hx.2.2⟩), ?_, ?_⟩
    · rw [← hx.1.2, h]
      exact (hV.partTop_self hFt (mem_insert_self t F)).symm
    · exact hx.1.2
    · exact hx.2.1
  have : Nonempty κ := ⟨c₀⟩
  choose! χ hχ hχ' using hstep
  have hmem : ∀ x, partTop F t x ∈ insert t F := fun x => hV.partTop_mem_insert
  have hχG : ∀ x ∈ U, χ (partTop F t x) x ∈ G (partTop F t x) := fun x hx =>
    hχ _ (hmem x) x (mem_filter.2 ⟨hx, rfl⟩)
  refine ⟨fun x => χ (partTop F t x) x, fun x hx => (mem_filter.1 (hχG x hx)).1, fun c hc hne => ?_⟩
  -- the vertices of the color `c` belong to one part
  have hpart : ∀ x ∈ U, χ (partTop F t x) x = c → partTop F t x = partTop F t (γ c) := fun x hx h =>
    (mem_filter.1 (h ▸ hχG x hx)).2.symm
  have hset : {x ∈ U | χ (partTop F t x) x = c} =
      {x ∈ U.filter fun x => partTop F t x = partTop F t (γ c) | χ (partTop F t (γ c)) x = c} := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, h⟩
      have h' := hpart x hx h
      exact ⟨⟨hx, h'⟩, h' ▸ h⟩
    · rintro ⟨⟨hx, h'⟩, h⟩
      exact ⟨hx, h'.symm ▸ h⟩
  rw [hset] at hne ⊢
  obtain ⟨s', hs', h⟩ := hχ' _ (hmem (γ c)) c (mem_filter.2 ⟨hc, rfl⟩) hne
  refine ⟨s', hs', fun x hx hxc => ?_⟩
  have h' := hpart x hx hxc
  exact h x (mem_filter.2 ⟨hx, h'⟩) (h' ▸ hxc)

end TopComb.TreePartitions
