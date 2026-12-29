module

public import TopComb.AntichainCutsets.ExchangeFamilies
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Interval.Set.Basic

/-!
# Maximal chains in subsets of a poset

For a subset `S` of a poset `P` let `maxChainsIn S` be the set of the maximal chains of `S`, as
subsets of `P`. This file has the operations on maximal chains that are used for strong
connectivity:

* `inter_Icc_mem_maxChainsIn`: a maximal chain that contains `a ≤ b` gives a maximal chain of the
  interval `[a, b]`;
* `replaceIcc E a b c`, `replaceIcc_mem_maxChainsIn`: the part of a maximal chain `E` in `[a, b]`
  can be replaced by any maximal chain `c` of `[a, b]`;
* `glue_mem_maxChainsIn`: the part of `E` below `y` and the part of `E'` above `y` form a maximal
  chain, if `E` and `E'` are maximal chains that contain `y`;
* `union_mem_maxChainsIn_Icc`: maximal chains of `[a, z]` and `[z, b]` form one of `[a, b]`;
* `mem_maxChainsIn_iff_subtype`: comparison with the maximal chains of the subtype `S`.
-/

@[expose] public section

open Set

namespace TopComb.AntichainCutsets

variable {P : Type*} [PartialOrder P] {S : Set P} {a b x y z : P} {c d E E' : Set P}

/-- The maximal chains of the subset `S` of a poset: the chains in `S` that contain each element of
`S` that is comparable to all their elements. -/
def maxChainsIn (S : Set P) : Set (Set P) :=
  {c | c ⊆ S ∧ IsChain (· ≤ ·) c ∧ ∀ x ∈ S, (∀ y ∈ c, x ≤ y ∨ y ≤ x) → x ∈ c}

theorem isMaxChain_iff_forall : IsMaxChain (· ≤ ·) c ↔
    IsChain (· ≤ ·) c ∧ ∀ x, (∀ y ∈ c, x ≤ y ∨ y ≤ x) → x ∈ c := by
  refine and_congr_right fun hc => ⟨fun h x hx => ?_, fun h d hd hcd => hcd.antisymm fun x hx =>
    h x fun y hy => hd.total hx (hcd hy)⟩
  rw [h (hc.insert fun y hy _ => hx y hy) (subset_insert x c)]
  exact mem_insert x c

theorem mem_maxChainsIn_univ : c ∈ maxChainsIn univ ↔ IsMaxChain (· ≤ ·) c := by
  simp [maxChainsIn, isMaxChain_iff_forall]

theorem image_val_mem_maxChainsIn {T : Set S} {c : Set S} :
    Subtype.val '' c ∈ maxChainsIn (Subtype.val '' T) ↔ c ∈ maxChainsIn T := by
  refine and_congr (image_subset_image_iff Subtype.val_injective) (and_congr ?_ ?_)
  · exact IsChain.image_embedding_iff (φ := OrderEmbedding.subtype (· ∈ S))
  · simp only [mem_image, Subtype.exists, Subtype.forall, exists_and_right, exists_eq_right,
      forall_exists_index, Subtype.mk_le_mk]
    exact forall₂_congr fun x hx => forall_congr' fun _ => forall_congr' fun _ =>
      exists_prop_of_true hx

/-- The maximal chains of `S` are the images of the maximal chains of the subtype `S`. -/
theorem mem_maxChainsIn_iff_subtype :
    c ∈ maxChainsIn S ↔ ∃ c' : Set S, IsMaxChain (· ≤ ·) c' ∧ Subtype.val '' c' = c := by
  have key (c' : Set S) : Subtype.val '' c' ∈ maxChainsIn S ↔ IsMaxChain (· ≤ ·) c' := by
    rw [← mem_maxChainsIn_univ, ← image_val_mem_maxChainsIn, image_univ, Subtype.range_val]
  constructor
  · intro h
    have e : Subtype.val '' (Subtype.val ⁻¹' c : Set S) = c := by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 h.1]
    exact ⟨_, (key _).1 (e.symm ▸ h), e⟩
  · rintro ⟨c', h, rfl⟩
    exact (key c').2 h

theorem exists_subset_maxChainsIn (hc : IsChain (· ≤ ·) c) (hS : c ⊆ S) :
    ∃ d ∈ maxChainsIn S, c ⊆ d := by
  have h : IsChain (· ≤ ·) (Subtype.val ⁻¹' c : Set S) :=
    hc.preimage_embedding (OrderEmbedding.subtype (· ∈ S))
  obtain ⟨d, hd, hcd⟩ := h.exists_maxChain
  exact ⟨_, mem_maxChainsIn_iff_subtype.2 ⟨d, hd, rfl⟩,
    fun x hx => ⟨⟨x, hS hx⟩, hcd hx, rfl⟩⟩

theorem exists_maxChainsIn_pair (hxy : x ≤ y) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ d ∈ maxChainsIn S, x ∈ d ∧ y ∈ d := by
  obtain ⟨d, hd, h⟩ := exists_subset_maxChainsIn (IsChain.pair (r := (· ≤ ·)) hxy)
    (pair_subset hx hy)
  exact ⟨d, hd, h (by simp), h (by simp)⟩

theorem isAntichain_maxChainsIn (S : Set P) : IsAntichain (· ⊆ ·) (maxChainsIn S) :=
  fun _ hc _ hd hne h => hne (h.antisymm fun x hx => hc.2.2 x (hd.1 hx) fun _ hy =>
    hd.2.1.total hx (h hy))

theorem left_mem_of_maxChainsIn_Icc (hab : a ≤ b) (hc : c ∈ maxChainsIn (Icc a b)) : a ∈ c :=
  hc.2.2 a (left_mem_Icc.2 hab) fun _ hy => .inl (hc.1 hy).1

theorem right_mem_of_maxChainsIn_Icc (hab : a ≤ b) (hc : c ∈ maxChainsIn (Icc a b)) : b ∈ c :=
  hc.2.2 b (right_mem_Icc.2 hab) fun _ hy => .inr (hc.1 hy).2

theorem singleton_mem_maxChainsIn_Icc (a : P) : {a} ∈ maxChainsIn (Icc a a) := by
  rw [Icc_self]
  exact ⟨Subset.rfl, IsChain.singleton, fun x hx _ => hx⟩

theorem pair_mem_maxChainsIn_Icc (h : a ⋖ b) : {a, b} ∈ maxChainsIn (Icc a b) := by
  rw [h.Icc_eq]
  exact ⟨Subset.rfl, IsChain.pair h.le, fun x hx _ => hx⟩

theorem inter_Icc_mem_maxChainsIn (hE : E ∈ maxChainsIn S) (ha : a ∈ E) (hb : b ∈ E)
    (hS : Icc a b ⊆ S) : E ∩ Icc a b ∈ maxChainsIn (Icc a b) := by
  refine ⟨inter_subset_right, hE.2.1.mono inter_subset_left, fun x hx h =>
    ⟨hE.2.2 x (hS hx) fun y hy => ?_, hx⟩⟩
  rcases hE.2.1.total hy ha with h₁ | h₁
  · exact .inr (h₁.trans hx.1)
  rcases hE.2.1.total hy hb with h₂ | h₂
  · exact h y ⟨hy, h₁, h₂⟩
  · exact .inl (hx.2.trans h₂)

/-- The part of `E` below `y` and the part of `E'` above `y` form a maximal chain. -/
theorem glue_mem_maxChainsIn (hE : E ∈ maxChainsIn S) (hE' : E' ∈ maxChainsIn S) (hy : y ∈ E)
    (hy' : y ∈ E') : E ∩ Iic y ∪ E' ∩ Ici y ∈ maxChainsIn S := by
  refine ⟨union_subset (inter_subset_left.trans hE.1) (inter_subset_left.trans hE'.1), ?_, ?_⟩
  · refine isChain_union.2 ⟨hE.2.1.mono inter_subset_left, hE'.2.1.mono inter_subset_left,
      fun u hu v hv _ => .inl (hu.2.trans hv.2)⟩
  · intro x hx h
    rcases h y (.inl ⟨hy, self_mem_Iic⟩) with h' | h'
    · refine .inl ⟨hE.2.2 x hx fun z hz => ?_, h'⟩
      rcases hE.2.1.total hz hy with h₁ | h₁
      · exact h z (.inl ⟨hz, h₁⟩)
      · exact .inl (h'.trans h₁)
    · refine .inr ⟨hE'.2.2 x hx fun z hz => ?_, h'⟩
      rcases hE'.2.1.total hz hy' with h₁ | h₁
      · exact .inr (h₁.trans h')
      · exact h z (.inr ⟨hz, h₁⟩)

/-- The chain `E` with the part in `[a, b]` replaced by `c`. -/
def replaceIcc (E : Set P) (a b : P) (c : Set P) : Set P := E ∩ (Iic a ∪ Ici b) ∪ c

theorem replaceIcc_mem_maxChainsIn (hE : E ∈ maxChainsIn S) (ha : a ∈ E) (hb : b ∈ E)
    (hab : a ≤ b) (hS : Icc a b ⊆ S) (hc : c ∈ maxChainsIn (Icc a b)) :
    replaceIcc E a b c ∈ maxChainsIn S := by
  have hac := left_mem_of_maxChainsIn_Icc hab hc
  have hbc := right_mem_of_maxChainsIn_Icc hab hc
  refine ⟨union_subset (inter_subset_left.trans hE.1) (hc.1.trans hS), ?_, fun x hx h => ?_⟩
  · refine isChain_union.2 ⟨hE.2.1.mono inter_subset_left, hc.2.1, fun u hu v hv _ => ?_⟩
    exact hu.2.imp (fun h => le_trans h (hc.1 hv).1) (fun h => (hc.1 hv).2.trans h)
  · have key (h' : x ≤ a ∨ b ≤ x) : x ∈ replaceIcc E a b c := by
      refine .inl ⟨hE.2.2 x hx fun z hz => ?_, h'⟩
      by_cases hz' : z ∈ Iic a ∪ Ici b
      · exact h z (.inl ⟨hz, hz'⟩)
      · simp only [mem_union, mem_Iic, mem_Ici, not_or] at hz'
        rcases h' with h' | h'
        · exact .inl (h'.trans ((hE.2.1.total hz ha).resolve_left hz'.1))
        · exact .inr (((hE.2.1.total hz hb).resolve_right hz'.2).trans h')
    rcases h a (.inr hac) with h₁ | h₁
    · exact key (.inl h₁)
    rcases h b (.inr hbc) with h₂ | h₂
    · exact .inr (hc.2.2 x ⟨h₁, h₂⟩ fun y hy => h y (.inr hy))
    · exact key (.inr h₂)

theorem replaceIcc_sdiff (hab : a ≤ b) (hc : c ∈ maxChainsIn (Icc a b))
    (hd : d ∈ maxChainsIn (Icc a b)) : replaceIcc E a b c \ replaceIcc E a b d = c \ d := by
  have had := left_mem_of_maxChainsIn_Icc hab hd
  have hbd := right_mem_of_maxChainsIn_Icc hab hd
  ext x
  constructor
  · rintro ⟨h | h, h'⟩
    · exact absurd (.inl h) h'
    · exact ⟨h, fun h'' => h' (.inr h'')⟩
  · rintro ⟨h, h'⟩
    refine ⟨.inr h, ?_⟩
    rintro (⟨-, h₁ | h₁⟩ | h₁)
    · exact h' (le_antisymm h₁ (hc.1 h).1 ▸ had)
    · exact h' (le_antisymm (hc.1 h).2 h₁ ▸ hbd)
    · exact h' h₁

theorem replaceIcc_inter_self (hE : IsChain (· ≤ ·) E) (ha : a ∈ E) (hb : b ∈ E) :
    replaceIcc E a b (E ∩ Icc a b) = E := by
  rw [replaceIcc, ← inter_union_distrib_left, inter_eq_left]
  intro x hx
  by_cases h₁ : x ≤ a
  · exact .inl (.inl h₁)
  by_cases h₂ : b ≤ x
  · exact .inl (.inr h₂)
  · exact .inr ⟨(hE.total hx ha).resolve_left h₁, (hE.total hx hb).resolve_right h₂⟩

theorem union_mem_maxChainsIn_Icc (haz : a ≤ z) (hzb : z ≤ b) (hc : c ∈ maxChainsIn (Icc a z))
    (hd : d ∈ maxChainsIn (Icc z b)) : c ∪ d ∈ maxChainsIn (Icc a b) ∧ c ∩ d = {z} := by
  have hzc := right_mem_of_maxChainsIn_Icc haz hc
  have hzd := left_mem_of_maxChainsIn_Icc hzb hd
  refine ⟨⟨union_subset (hc.1.trans (Icc_subset_Icc_right hzb))
    (hd.1.trans (Icc_subset_Icc_left haz)), isChain_union.2 ⟨hc.2.1, hd.2.1, fun u hu v hv _ =>
      .inl ((hc.1 hu).2.trans (hd.1 hv).1)⟩, fun x hx h => ?_⟩, ?_⟩
  · rcases h z (.inl hzc) with h' | h'
    · exact .inl (hc.2.2 x ⟨hx.1, h'⟩ fun y hy => h y (.inl hy))
    · exact .inr (hd.2.2 x ⟨h', hx.2⟩ fun y hy => h y (.inr hy))
  · ext x
    refine ⟨fun h => le_antisymm (hc.1 h.1).2 (hd.1 h.2).1, ?_⟩
    rintro rfl
    exact ⟨hzc, hzd⟩

/-- If the maximal chains of `[u, v]` are joined by exchanges, the part in `[u, v]` of a maximal
chain can be changed by exchanges. -/
theorem reflTransGen_replaceIcc (h : IsExchangeConnected (maxChainsIn (Icc x y))) (hxy : x ≤ y)
    (hS : Icc x y ⊆ S) (hE : E ∈ maxChainsIn S) (hx : x ∈ E) (hy : y ∈ E)
    (hc : c ∈ maxChainsIn (Icc x y)) :
    Relation.ReflTransGen (ExchangeStep (maxChainsIn S)) E (replaceIcc E x y c) := by
  have h' := (h _ (inter_Icc_mem_maxChainsIn hE hx hy hS) c hc).lift
    (p := ExchangeStep (maxChainsIn S)) (replaceIcc E x y) ?_
  · rwa [Function.onFun, replaceIcc_inter_self hE.2.1 hx hy] at h'
  · rintro c d ⟨hc, hd, h₁⟩
    refine ⟨replaceIcc_mem_maxChainsIn hE hx hy hxy hS hc,
      replaceIcc_mem_maxChainsIn hE hx hy hxy hS hd, ?_⟩
    rwa [symmDiff_def, replaceIcc_sdiff hxy hc hd, replaceIcc_sdiff hxy hd hc]

end TopComb.AntichainCutsets
