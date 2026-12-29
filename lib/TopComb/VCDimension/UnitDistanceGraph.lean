module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# The unit distance graph of a set system

The *unit distance graph* (or one-inclusion graph) of a finite family `𝒜` of finite sets has the
members of `𝒜` as vertices; two members are adjacent if they differ in one element. An edge is
given by its larger endpoint `S` and an element `a ∈ S` with `S \ {a} ∈ 𝒜`.

* `TopComb.VCDimension.sum_card_erase_mem_le`: for VC dimension at most `d` the graph has at most
  `d |𝒜|` edges.
* `TopComb.VCDimension.sum_sum_min_erase_le`: the weighted form: if every member `S` has a weight
  `w S` and an edge has the smaller weight of its endpoints, then the total weight of the edges is
  at most `d` times the total weight of the vertices.

The first bound is proved by induction on the ground set: for an element `a` let `ℬ` be the family
of the members without `a` and `𝒞` the family of the sets `S \ {a}` for the members `S` with `a`.
The edges of `𝒜` correspond to the edges of `ℬ` and `𝒞` and to the members of `ℬ ∩ 𝒞`, and the VC
dimension of `ℬ ∩ 𝒞` is smaller than that of `𝒜`. The second bound is the sum of the first over
the families `{S | t < w S}`.

## References

* D. Haussler, *Sphere packing numbers for subsets of the Boolean n-cube with bounded
  Vapnik–Chervonenkis dimension*, J. Combin. Theory Ser. A 69 (1995), 217–232.
* J. Matoušek, *Geometric Discrepancy*, Section 5.3.
-/

@[expose] public section

open Finset

namespace TopComb.VCDimension

variable {α : Type*} [DecidableEq α]

/-- The edges of the unit distance graph, as pairs of the larger endpoint and the element. -/
private def unitEdges (𝒜 : Finset (Finset α)) : Finset (Σ _ : Finset α, α) :=
  𝒜.sigma fun S => {a ∈ S | S.erase a ∈ 𝒜}

private theorem mem_unitEdges {𝒜 : Finset (Finset α)} {e : Σ _ : Finset α, α} :
    e ∈ unitEdges 𝒜 ↔ e.1 ∈ 𝒜 ∧ e.2 ∈ e.1 ∧ e.1.erase e.2 ∈ 𝒜 := by
  simp [unitEdges]

private theorem card_unitEdges_add_le (ℬ 𝒞 : Finset (Finset α)) :
    #(unitEdges ℬ) + #(unitEdges 𝒞) ≤ #(unitEdges (ℬ ∪ 𝒞)) + #(unitEdges (ℬ ∩ 𝒞)) := by
  rw [← card_union_add_card_inter]
  refine Nat.add_le_add (card_le_card fun e he => ?_) (card_le_card fun e he => ?_)
  · simp only [mem_union, mem_unitEdges] at he ⊢
    tauto
  · simp only [mem_inter, mem_unitEdges] at he ⊢
    tauto

private theorem card_unitEdges_le_add (a : α) (𝒜 : Finset (Finset α)) :
    #(unitEdges 𝒜) ≤ #(unitEdges (𝒜.nonMemberSubfamily a)) + #(unitEdges (𝒜.memberSubfamily a)) +
      #(𝒜.nonMemberSubfamily a ∩ 𝒜.memberSubfamily a) := by
  have hsub : unitEdges 𝒜 ⊆ unitEdges (𝒜.nonMemberSubfamily a) ∪
      (unitEdges (𝒜.memberSubfamily a)).image (fun e => ⟨insert a e.1, e.2⟩) ∪
      (𝒜.nonMemberSubfamily a ∩ 𝒜.memberSubfamily a).image (fun S => ⟨insert a S, a⟩) := by
    rintro ⟨S, x⟩ he
    obtain ⟨hS, hx, hSx⟩ := mem_unitEdges.1 he
    dsimp only at hS hx hSx
    simp only [mem_union, mem_image, mem_unitEdges, mem_inter, mem_nonMemberSubfamily,
      mem_memberSubfamily]
    by_cases ha : a ∈ S
    · rcases eq_or_ne x a with rfl | hxa
      · exact Or.inr ⟨S.erase x, ⟨⟨hSx, notMem_erase _ _⟩, by rwa [insert_erase ha],
          notMem_erase _ _⟩, by rw [insert_erase ha]⟩
      · refine Or.inl (Or.inr ⟨⟨S.erase a, x⟩, ⟨⟨by rwa [insert_erase ha], notMem_erase _ _⟩,
          mem_erase.2 ⟨hxa, hx⟩, ?_, fun h => notMem_erase a S (mem_of_mem_erase h)⟩,
          by rw [insert_erase ha]⟩)
        dsimp only
        rwa [erase_right_comm, insert_erase (mem_erase.2 ⟨hxa.symm, ha⟩)]
    · exact Or.inl (Or.inl ⟨⟨hS, ha⟩, hx, hSx, fun h => ha (mem_of_mem_erase h)⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    card_image_le

private theorem card_unitEdges_le (u : Finset α) :
    ∀ (𝒜 : Finset (Finset α)) (d : ℕ), (∀ S ∈ 𝒜, S ⊆ u) → 𝒜.vcDim ≤ d →
      #(unitEdges 𝒜) ≤ d * #𝒜 := by
  induction u using Finset.induction with
  | empty =>
    intro 𝒜 d h𝒜 _
    rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun e he => ?_)]
    · exact Nat.zero_le _
    · obtain ⟨hS, hx, -⟩ := mem_unitEdges.1 he
      exact notMem_empty _ (h𝒜 _ hS hx)
  | insert a u ha ih =>
    intro 𝒜 d h𝒜 hd
    set ℬ := 𝒜.nonMemberSubfamily a with hℬ
    set 𝒞 := 𝒜.memberSubfamily a with h𝒞
    have hB : ∀ S ∈ ℬ, S ⊆ u := fun S hS => by
      rw [hℬ, mem_nonMemberSubfamily] at hS
      exact (subset_insert_iff_of_notMem hS.2).1 (h𝒜 S hS.1)
    have hC : ∀ S ∈ 𝒞, S ⊆ u := fun S hS => by
      rw [h𝒞, mem_memberSubfamily] at hS
      exact (insert_subset_insert_iff hS.2).1 (h𝒜 _ hS.1)
    -- sets shattered by the union and by the intersection
    have h1 : (ℬ ∪ 𝒞).vcDim ≤ d := by
      refine Finset.sup_le fun T hT => ?_
      have hT := mem_shatterer.1 hT
      refine le_trans (Shatters.card_le_vcDim fun T' hT' => ?_) hd
      have haT : a ∉ T := fun h => by
        obtain ⟨S, hS, hTS⟩ := hT.exists_superset
        exact ha ((mem_union.1 hS).elim (hB S) (hC S) (hTS h))
      obtain ⟨S, hS, hTS⟩ := hT hT'
      rcases mem_union.1 hS with hS | hS
      · exact ⟨S, (mem_nonMemberSubfamily.1 hS).1, hTS⟩
      · exact ⟨insert a S, (mem_memberSubfamily.1 hS).1, by rwa [inter_insert_of_notMem haT]⟩
    have h2 : (ℬ ∩ 𝒞).Nonempty → (ℬ ∩ 𝒞).vcDim + 1 ≤ d := fun hne => by
      obtain ⟨T, hT, hTc⟩ := exists_mem_eq_sup (ℬ ∩ 𝒞).shatterer
        ⟨∅, mem_shatterer.2 (shatters_empty.2 hne)⟩ card
      have hT := mem_shatterer.1 hT
      have haT : a ∉ T := fun h => by
        obtain ⟨S, hS, hTS⟩ := hT.exists_superset
        exact ha (hB S (mem_inter.1 hS).1 (hTS h))
      rw [vcDim, hTc, ← card_insert_of_notMem haT]
      refine le_trans (Shatters.card_le_vcDim fun T' hT' => ?_) hd
      obtain ⟨S, hS, hTS⟩ := hT (subset_insert_iff.1 hT')
      rw [mem_inter, hℬ, h𝒞, mem_nonMemberSubfamily, mem_memberSubfamily] at hS
      by_cases haT' : a ∈ T'
      · exact ⟨insert a S, hS.2.1, by rw [← insert_inter_distrib, hTS, insert_erase haT']⟩
      · exact ⟨S, hS.1.1, by rw [insert_inter_of_notMem hS.1.2, hTS, erase_eq_of_notMem haT']⟩
    have h3 := ih (ℬ ∪ 𝒞) d (fun S hS => (mem_union.1 hS).elim (hB S) (hC S)) h1
    have h4 := ih (ℬ ∩ 𝒞) _ (fun S hS => hB S (mem_inter.1 hS).1) le_rfl
    have h5 : ((ℬ ∩ 𝒞).vcDim + 1) * #(ℬ ∩ 𝒞) ≤ d * #(ℬ ∩ 𝒞) := by
      rcases (ℬ ∩ 𝒞).eq_empty_or_nonempty with h0 | h0
      · simp [h0]
      · exact Nat.mul_le_mul_right _ (h2 h0)
    have h6 : d * #𝒜 = d * #(ℬ ∪ 𝒞) + d * #(ℬ ∩ 𝒞) := by
      rw [← mul_add, card_union_add_card_inter, add_comm,
        card_memberSubfamily_add_card_nonMemberSubfamily]
    have h7 := card_unitEdges_le_add a 𝒜
    have h8 := card_unitEdges_add_le ℬ 𝒞
    rw [← hℬ, ← h𝒞] at h7
    rw [add_mul, one_mul] at h5
    omega

/-- **The number of edges of the unit distance graph** (D. Haussler). If the VC dimension of `𝒜` is
at most `d`, then at most `d |𝒜|` pairs of members of `𝒜` differ in exactly one element. The sum
counts the pairs `S \ {a}, S` with `a ∈ S`. -/
theorem sum_card_erase_mem_le {𝒜 : Finset (Finset α)} {d : ℕ} (hd : 𝒜.vcDim ≤ d) :
    ∑ S ∈ 𝒜, #{a ∈ S | S.erase a ∈ 𝒜} ≤ d * #𝒜 := by
  rw [← card_sigma]
  exact card_unitEdges_le (𝒜.sup id) 𝒜 d (fun S hS => le_sup (f := id) hS) hd

/-- **The unit distance graph with weights.** If the VC dimension of `𝒜` is at most `d` and
`w S` is a weight of `S ∈ 𝒜`, then the sum of `min (w S) (w (S \ {a}))` over the edges
`S \ {a}, S` of the unit distance graph is at most `d` times the sum of the weights. -/
theorem sum_sum_min_erase_le {𝒜 : Finset (Finset α)} {d : ℕ} (hd : 𝒜.vcDim ≤ d)
    (w : Finset α → ℕ) :
    ∑ S ∈ 𝒜, ∑ a ∈ S with S.erase a ∈ 𝒜, min (w S) (w (S.erase a)) ≤ d * ∑ S ∈ 𝒜, w S := by
  have hw : ∀ S ∈ 𝒜, w S = #{t ∈ range (𝒜.sup w) | t < w S} := fun S hS => by
    have : ({t ∈ range (𝒜.sup w) | t < w S} : Finset ℕ) = range (w S) := by
      ext t
      simp only [mem_filter, mem_range]
      exact ⟨fun h => h.2, fun h => ⟨h.trans_le (le_sup hS), h⟩⟩
    rw [this, card_range]
  have hmin : ∀ S ∈ 𝒜, ∀ a ∈ ({a ∈ S | S.erase a ∈ 𝒜} : Finset α), min (w S) (w (S.erase a)) =
      ∑ t ∈ range (𝒜.sup w), if t < w S ∧ t < w (S.erase a) then 1 else 0 := fun S hS a _ => by
    rw [← card_filter]
    have : ({t ∈ range (𝒜.sup w) | t < w S ∧ t < w (S.erase a)} : Finset ℕ) =
        range (min (w S) (w (S.erase a))) := by
      ext t
      simp only [mem_filter, mem_range, lt_min_iff]
      exact ⟨fun h => h.2, fun h => ⟨h.1.trans_le (le_sup hS), h⟩⟩
    rw [this, card_range]
  calc ∑ S ∈ 𝒜, ∑ a ∈ S with S.erase a ∈ 𝒜, min (w S) (w (S.erase a))
      = ∑ t ∈ range (𝒜.sup w), ∑ S ∈ 𝒜, ∑ a ∈ S with S.erase a ∈ 𝒜,
          if t < w S ∧ t < w (S.erase a) then 1 else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun S hS => ?_
        rw [sum_comm]
        exact sum_congr rfl (hmin S hS)
    _ = ∑ t ∈ range (𝒜.sup w), ∑ S ∈ 𝒜 with t < w S,
          #{a ∈ S | S.erase a ∈ ({S ∈ 𝒜 | t < w S} : Finset (Finset α))} := by
        refine sum_congr rfl fun t _ => ?_
        rw [sum_filter]
        refine sum_congr rfl fun S _ => ?_
        rw [← card_filter, filter_filter]
        split_ifs with h
        · simp [h]
        · simp [h]
    _ ≤ ∑ t ∈ range (𝒜.sup w), d * #{S ∈ 𝒜 | t < w S} :=
        sum_le_sum fun t _ => sum_card_erase_mem_le ((vcDim_mono (filter_subset _ _)).trans hd)
    _ = d * ∑ S ∈ 𝒜, w S := by
        rw [← mul_sum, sum_congr rfl hw]
        simp only [card_filter]
        rw [sum_comm]

end TopComb.VCDimension
