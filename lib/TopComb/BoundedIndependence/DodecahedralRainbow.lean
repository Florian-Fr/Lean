module

public import TopComb.BoundedIndependence.Dodecahedral
public import Mathlib.Combinatorics.Hall.Basic

/-!
# Rainbow independent sets in the dodecahedral graph

For the dodecahedral graph `G` the complex `I₈(G)` has Leray number at least `16`, but `11`
independent sets with `8` elements are enough for a rainbow independent set with `8` elements:
`f_G(8) = 11` (`TopComb.BoundedIndependence.rainbowIndepNumber_dodecahedralGraph`).

A family of independent sets with `8` elements consists of copies of the five sets `J₀, …, J₄`.
Every vertex is in two of these sets, and two of them have two common vertices. If the family has
`11` members and `Jₖ` occurs most often, then Hall's marriage theorem gives an assignment of
different members of the family to the elements of `Jₖ`. For five copies of `J₀` and five copies of
`J₁` there is no rainbow independent set with `8` elements.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Section 7.2.
-/

@[expose] public section

open Finset TopComb.Leray

namespace TopComb.BoundedIndependence

/-- The numerical form of Hall's condition for five sets with multiplicities `m`. -/
theorem two_mul_card_le_of_sum_eq {m : Fin 5 → ℕ} (hm : ∑ j, m j = 11) {k : Fin 5}
    (hk : ∀ j, m j ≤ m k) {T : Finset (Fin 5)} (hT : T ⊆ univ.erase k) :
    2 * #T ≤ m k + ∑ j ∈ T, m j := by
  have h1 : #(univ.erase k \ T) + #T = 4 := by
    rw [card_sdiff_add_card_eq_card hT, card_erase_of_mem (mem_univ k)]
    simp
  have h2 : ∑ j ∈ univ.erase k \ T, m j + ∑ j ∈ T, m j + m k = 11 := by
    rw [sum_sdiff hT, sum_erase_add _ _ (mem_univ k), hm]
  have h3 : ∑ j ∈ univ.erase k \ T, m j ≤ #(univ.erase k \ T) * m k := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun j _ => hk j
  have h4 : #T ≤ 4 := by omega
  obtain ⟨t, ht⟩ : ∃ t, t = #T := ⟨_, rfl⟩
  rw [← ht] at h1 h4 ⊢
  rw [show #(univ.erase k \ T) = 4 - t by omega] at h3
  interval_cases t <;> omega

/-- Let `S₀, …, S₄` be sets such that every element of a set is in another one of the sets, and two
of them have at most two common elements. In every family of eleven copies of these sets, different
members of the family can be assigned to the elements of the set that occurs most often. -/
theorem exists_injective_of_card_inter_le {V : Type*} [DecidableEq V] {S : Fin 5 → Finset V}
    (hcover : ∀ k, ∀ v ∈ S k, ∃ j ≠ k, v ∈ S j) (hinter : ∀ k j, j ≠ k → #(S k ∩ S j) ≤ 2)
    (c : Fin 11 → Fin 5) :
    ∃ k, ∃ f : S k → Fin 11, Function.Injective f ∧ ∀ v, (v : V) ∈ S (c (f v)) := by
  obtain ⟨k, -, hk⟩ := (univ : Finset (Fin 5)).exists_max_image (fun j => #{i | c i = j})
    univ_nonempty
  have hsum : ∑ j, #{i | c i = j} = 11 := by
    rw [← card_eq_sum_card_fiberwise fun x _ => mem_coe.2 (mem_univ _), card_univ,
      Fintype.card_fin]
  refine ⟨k, ?_⟩
  -- Hall's condition
  have hHall : ∀ s : Finset (S k), #s ≤ #(s.biUnion fun v => {i | (v : V) ∈ S (c i)}) := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · simp
    let T : Finset (Fin 5) := {j ∈ univ.erase k | ∃ v ∈ s, (v : V) ∈ S j}
    have h1 : #s ≤ #T * 2 := by
      rw [← card_image_of_injective s Subtype.val_injective]
      refine (card_le_card fun x hx => ?_).trans (card_biUnion_le_card_mul T
        (fun j => S k ∩ S j) 2 fun j hj => hinter k j (mem_erase.1 (mem_filter.1 hj).1).1)
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      obtain ⟨j, hj, hvj⟩ := hcover k v v.2
      exact mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_erase.2 ⟨hj, mem_univ j⟩, v, hv, hvj⟩,
        mem_inter.2 ⟨v.2, hvj⟩⟩
    have h2 : 2 * #T ≤ #{i | c i = k} + ∑ j ∈ T, #{i | c i = j} :=
      two_mul_card_le_of_sum_eq hsum (fun j => hk j (mem_univ j))
      (filter_subset _ _ : T ⊆ univ.erase k)
    have hkT : k ∉ T := fun h => (mem_erase.1 (mem_filter.1 h).1).1 rfl
    have h3 : #{i | c i ∈ insert k T} = #{i | c i = k} + ∑ j ∈ T, #{i | c i = j} := by
      rw [card_eq_sum_card_fiberwise (f := c) (t := insert k T) fun x hx => mem_coe.2
        (mem_filter.1 (mem_coe.1 hx)).2, ← sum_insert hkT (f := fun j => #{i | c i = j})]
      refine sum_congr rfl fun j hj => congrArg card (ext fun i => ?_)
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      exact fun h => h ▸ hj
    have h4 : ({i | c i ∈ insert k T} : Finset (Fin 11)) ⊆
        s.biUnion fun v => {i | (v : V) ∈ S (c i)} := fun i hi => by
      rcases mem_insert.1 (mem_filter.1 hi).2 with h | h
      · exact mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨mem_univ i, h ▸ w.2⟩⟩
      · obtain ⟨-, v, hv, hvj⟩ := mem_filter.1 h
        exact mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨mem_univ i, hvj⟩⟩
    have h5 := card_le_card h4
    omega
  obtain ⟨f, hf, hfm⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hHall
  exact ⟨f, hf, fun v => (mem_filter.1 (hfm v)).2⟩

theorem hasRainbowIndepSets_dodecahedralGraph : HasRainbowIndepSets dodecahedralGraph 8 11 := by
  intro J hJ hJ8
  choose c hc using fun i => exists_eq_dodecahedralIndepSet (hJ i) (hJ8 i).ge
  have hcover : ∀ k, ∀ v ∈ dodecahedralIndepSet k, ∃ j ≠ k, v ∈ dodecahedralIndepSet j := by
    decide +kernel
  have hinter : ∀ k j, j ≠ k → #(dodecahedralIndepSet k ∩ dodecahedralIndepSet j) ≤ 2 := by
    decide +kernel
  obtain ⟨k, f, hf, hfm⟩ := exists_injective_of_card_inter_le hcover hinter c
  refine ⟨dodecahedralIndepSet k, ⟨f, hf, fun v => ?_⟩, isIndepSet_dodecahedralIndepSet k,
    card_dodecahedralIndepSet k⟩
  rw [hc]
  exact hfm v

/-- Let `S₀`, `S₁` be sets such that each of them has at least six elements that are not in the
other one. Then different members of a family with five copies of each set cannot be assigned to the
elements of `S₀` or of `S₁`. -/
theorem not_injective_of_card_filter {V : Type*} [DecidableEq V] {S : Fin 2 → Finset V}
    (hS : ∀ q, 6 ≤ #{x ∈ S q | ∀ q', x ∈ S q' → q' = q}) (q : Fin 2) (c : S q → Fin 2 × Fin 5)
    (hc : ∀ x, (x : V) ∈ S (c x).1) : ¬ Function.Injective c := by
  intro hinj
  let A := {x ∈ S q | ∀ q', x ∈ S q' → q' = q}
  have h1 : ∀ x : A, (x : V) ∈ S q := fun x => (mem_filter.1 x.2).1
  have h2 : ∀ x : A, (c ⟨x, h1 x⟩).1 = q := fun x => (mem_filter.1 x.2).2 _ (hc _)
  have h3 : Function.Injective fun x : A => (c ⟨x, h1 x⟩).2 := fun x y hxy => by
    have h := hinj (Prod.ext ((h2 x).trans (h2 y).symm) hxy)
    exact Subtype.ext (congrArg (fun z : S q => (z : V)) h)
  have h4 := Fintype.card_le_of_injective _ h3
  rw [Fintype.card_coe, Fintype.card_fin] at h4
  have h5 : 6 ≤ #A := hS q
  omega

theorem not_hasRainbowIndepSets_dodecahedralGraph :
    ¬ HasRainbowIndepSets dodecahedralGraph 8 10 := by
  intro h
  let e : Fin 10 ≃ Fin 2 × Fin 5 := (finProdFinEquiv (m := 2) (n := 5)).symm
  let p : Fin 2 → Fin 5 := ![0, 1]
  obtain ⟨I, ⟨c, hc, hcI⟩, hI, hI8⟩ := h (fun i => dodecahedralIndepSet (p (e i).1))
    (fun i => isIndepSet_dodecahedralIndepSet _) fun i => card_dodecahedralIndepSet _
  obtain ⟨k, rfl⟩ := exists_eq_dodecahedralIndepSet hI hI8.ge
  have h1 : ∀ k, (∀ x ∈ dodecahedralIndepSet k, ∃ q, x ∈ dodecahedralIndepSet (p q)) →
      ∃ q, k = p q := by decide +kernel
  obtain ⟨q, rfl⟩ := h1 k fun x hx => ⟨_, hcI ⟨x, hx⟩⟩
  have h2 : ∀ q, 6 ≤ #{x ∈ dodecahedralIndepSet (p q) |
      ∀ q', x ∈ dodecahedralIndepSet (p q') → q' = q} := by decide +kernel
  exact not_injective_of_card_filter (S := fun q => dodecahedralIndepSet (p q)) h2 q
    (fun x => e (c x)) hcI (e.injective.comp hc)

/-- **Rainbow independent sets in the dodecahedral graph** (Section 7.2 of arXiv:1912.12605):
`f_G(8) = 11`. So the bound `f_G(n) ≤ ⌈(Δ + 1) / 2⌉ (n - 1) + 1`, which is `15` here, holds for this
graph, in contrast to the bound for the collapsibility number. -/
theorem rainbowIndepNumber_dodecahedralGraph : rainbowIndepNumber dodecahedralGraph 8 = 11 := by
  refine le_antisymm ?_ ?_
  · exact_mod_cast rainbowIndepNumber_le_iff.2 hasRainbowIndepSets_dodecahedralGraph
  · by_contra! hlt
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
    rw [← ht] at hlt
    refine not_hasRainbowIndepSets_dodecahedralGraph (rainbowIndepNumber_le_iff.1 ?_)
    rw [← ht]
    have : t < 11 := by exact_mod_cast hlt
    exact_mod_cast Nat.le_of_lt_succ this

end TopComb.BoundedIndependence
