module

public import TopComb.FacetTransversals.PatchedSphere

/-!
# Transversals of the modified facet families

The full blocks give the lower bound from Lemma 5.2 of arXiv:2407.19693.
For the upper bound it suffices to take all even positions in each full block
and the entire remaining tail. Here and throughout, positions start at zero.
-/

@[expose] public section

open Finset TopComb.HypergraphMatching

namespace TopComb.FacetTransversals

variable {m r b d k M : ℕ} {L : List (Finset (Fin b))}
  {T F : Finset (Fin (m + 1) × Fin b)}

theorem card_ground (m : ℕ) (hr : r < b) : #(ground m b r) = m * b + r := by
  have hlast : (Fin.last m).val = m := rfl
  let A := univ.image (Fin.castSucc : Fin m → Fin (m + 1))
  let B := Iio (⟨r, hr⟩ : Fin b)
  have ha (i : Fin (m + 1)) : i ∈ A ↔ i.val < m := by
    refine ⟨fun hi => ?_, fun hi => mem_image.2 ⟨⟨i.val, hi⟩, mem_univ _, Fin.ext rfl⟩⟩
    obtain ⟨j, _, rfl⟩ := mem_image.1 hi
    exact j.isLt
  have he : ground m b r = A ×ˢ univ ∪ {Fin.last m} ×ˢ B := by
    ext ⟨i, j⟩
    simp only [mem_ground, mem_union, mem_product, mem_univ, and_true, ha,
      mem_singleton, B, mem_Iio]
    change i.val < m ∨ j.val < r ↔ i.val < m ∨ i = Fin.last m ∧ j.val < r
    omega
  have hd : Disjoint (A ×ˢ (univ : Finset (Fin b))) ({Fin.last m} ×ˢ B) := by
    intro S hs hs' i hi
    have h := (ha _).1 (mem_product.1 (hs hi)).1
    have h' := mem_singleton.1 (mem_product.1 (hs' hi)).1
    omega
  rw [he, card_union_of_disjoint hd, card_product, card_product, card_univ, Fintype.card_fin,
    card_singleton, one_mul, Fin.card_Iio]
  have heA : #A = m := by
    rw [show A = univ.image (Fin.castSucc : Fin m → Fin (m + 1)) from rfl,
      card_image_of_injective _ (Fin.castSucc_injective m), card_univ, Fintype.card_fin]
  rw [heA]

/-- Alternating positions in a full block. -/
def evenSites (b : ℕ) : Finset (Fin b) := univ.filter fun i => Even i.val

@[simp] theorem mem_evenSites {j : Fin b} : j ∈ evenSites b ↔ Even j.val := by simp [evenSites]

theorem map_evenSites (hb : b + 1 = 2 * d) (i : Fin m) :
    (evenSites b).map (row i) = alternatingBlock hb i := by
  ext ⟨u, v⟩
  simp [mem_map, mem_alternatingBlock, eq_comm, and_comm]

theorem card_evenSites (hb : b + 1 = 2 * d) : #(evenSites b) = d := by
  rw [← card_map (f := row (0 : Fin 1)), map_evenSites hb, card_alternatingBlock]

theorem lower_replacements (hb : b + 1 = 2 * (2 * k)) (hk : 2 ≤ k)
    (hM : b ≤ M) (hl : evenSites b ∈ L)
    (hT : IsTransversal (ground m b r) (replacements m r (2 * k) M L) T) :
    (m + 1) * (2 * k) - k * (2 * k) ≤ #T := by
  apply count_of_light
  by_contra! h
  have hc : k ≤ #((light T (2 * k)).erase (Fin.last m)) := by
    have : #(light T (2 * k)) - 1 ≤ #((light T (2 * k)).erase (Fin.last m)) :=
      pred_card_le_card_erase
    omega
  obtain ⟨A, ha, hc⟩ := exists_subset_card_eq hc
  have hfull (i) (hi : i ∈ A) : i.val < m := by
    have := (mem_erase.1 (ha hi)).1
    have hlast : (Fin.last m).val = m := rfl
    omega
  have hsel (i) (hi : i ∈ A) : ∃ j : Fin b, Even j.val ∧ (i, j) ∈ T := by
    have hm : (evenSites b).map (row i) ∈ replacements m r (2 * k) M L := by
      refine mem_replacements.2 ⟨⟨?_, by rw [card_map, card_evenSites hb]⟩,
        Or.inr ⟨i, hfull i hi, _, hl, rfl⟩⟩
      intro x hx
      obtain ⟨j, _, rfl⟩ := mem_map.1 hx
      exact mem_ground.2 (Or.inl (hfull i hi))
    obtain ⟨x, hx, ht⟩ := hT.2 _ hm
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
    exact ⟨j, mem_evenSites.1 hj, ht⟩
  have : NeZero b := ⟨by omega⟩
  choose! u v hadj hu hv using fun i hi =>
    pair_of_light hb i (mem_erase.1 (ha hi)).2 (hsel i hi)
  have hsub : pairBlocks A u v ⊆ ground m b r := by
    intro x hx
    obtain ⟨i, hi, rfl | rfl⟩ := mem_pairBlocks.1 hx <;>
      exact mem_ground.2 (Or.inl (hfull i hi))
  have hn : ¬LocalBlock (pairBlocks A u v) := by
    have hm := pairBlocks_mixed (hk.trans_eq hc.symm) u v
    rintro ⟨i, _, B, he⟩
    rw [he] at hm
    obtain ⟨x, hx, y, hy, hne⟩ := hm
    obtain ⟨j, _, rfl⟩ := mem_map.1 hx
    obtain ⟨l, _, rfl⟩ := mem_map.1 hy
    exact hne rfl
  have hp : pairBlocks A u v ∈ replacements m r (2 * k) M L :=
    mem_replacements.2 ⟨⟨hsub, by rw [card_pairBlocks A hadj, hc]⟩,
      Or.inl ⟨hn, 1, fun i _ hi => by rw [one_mul]; exact pairBlocks_prod_pos hM A hadj i hi⟩⟩
  obtain ⟨x, hx, ht⟩ := hT.2 _ hp
  obtain ⟨i, hi, rfl | rfl⟩ := mem_pairBlocks.1 hx
  · exact hu i hi ht
  exact hv i hi ht

private theorem straddled (hM : b ≤ M) (hc : CyclicTest M r F)
    {x y z : Fin (m + 1) × Fin b} (hx : x ∈ F)
    (hy : y ∈ ground m b r) (hz : z ∈ ground m b r)
    (hyx : node M y = node M x - 1) (hzx : node M z = node M x + 1) :
    y ∈ F ∨ z ∈ F := by
  by_contra! h
  obtain ⟨a, ha⟩ := hc
  have hp := mul_pos (ha y hy h.1) (ha z hz h.2)
  rw [mul_mul_mul_comm, ← prod_mul_distrib, ← mul_prod_erase _ _ hx, hyx, hzx] at hp
  have hn : 0 ≤ ∏ j ∈ F.erase x,
      (node M x - 1 - node M j) * (node M x + 1 - node M j) := by
    refine prod_nonneg fun j hj => ?_
    have hb := node_sep hM (mem_erase.1 hj).1.symm
    rcases le_abs.1 hb with h' | h'
    · exact mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _)
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hn))

private theorem cyclic_hit (hb : b + 1 = 2 * d) (hM : b ≤ M) (hd : 0 < d)
    (hF : #F = d) (h : CyclicTest M r F) :
    ∃ x ∈ F, Even x.2.val ∨ x.1 = Fin.last m := by
  obtain ⟨⟨i, j⟩, hx⟩ := card_pos.1 (hF.symm ▸ hd : 0 < #F)
  by_cases he : Even j.val ∨ i = Fin.last m
  · exact ⟨_, hx, he⟩
  obtain ⟨hne, hlast⟩ := not_or.1 he
  obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.1 hne
  have hlast' : (Fin.last m).val = m := rfl
  have hi : i.val < m := by omega
  let u : Fin b := ⟨2 * t, by omega⟩
  let v : Fin b := ⟨2 * t + 2, by omega⟩
  have hu : (i, u) ∈ ground m b r := mem_ground.2 (Or.inl hi)
  have hv : (i, v) ∈ ground m b r := mem_ground.2 (Or.inl hi)
  have hu' : node M (i, u) = node M (i, j) - 1 := by simp [node, ht, u]; ring
  have hv' : node M (i, v) = node M (i, j) + 1 := by simp [node, ht, v]; ring
  rcases straddled hM h hx hu hv hu' hv' with h' | h'
  · exact ⟨_, h', Or.inl (even_two_mul _)⟩
  exact ⟨_, h', Or.inl ⟨t + 1, by dsimp [v]; omega⟩⟩

private theorem local_hit (hb : b + 1 = 2 * d) {i : Fin (m + 1)} {B : Finset (Fin b)}
    (hc : #(B.map (row i)) = d) :
    ∃ x ∈ B.map (row i), Even x.2.val ∨ x.1 = Fin.last m := by
  have hn : ¬Disjoint B (evenSites b) := by
    intro h
    have hcard := card_le_univ (B ∪ evenSites b)
    rw [card_union_of_disjoint h, card_evenSites hb, Fintype.card_fin] at hcard
    rw [card_map] at hc
    omega
  obtain ⟨j, hj, hj'⟩ := not_disjoint_iff.1 hn
  exact ⟨_, mem_map_of_mem _ hj, Or.inl (mem_evenSites.1 hj')⟩

/-- An explicit transversal using at most `d` positions per block and a
bounded number of tail positions. -/
theorem upper_replacements (hb : b + 1 = 2 * d) (hM : b ≤ M) (hd : 0 < d) :
    transversalNumber (ground m b r) (replacements m r d M L) ≤ (m + 1) * d + b := by
  let E := (univ : Finset (Fin (m + 1))) ×ˢ evenSites b
  let A := {Fin.last m} ×ˢ (univ : Finset (Fin b))
  let S := ground m b r ∩ (E ∪ A)
  have ht : IsTransversal (ground m b r) (replacements m r d M L) S := by
    refine ⟨inter_subset_left, fun F hF => ?_⟩
    obtain ⟨⟨hf, hc⟩, h⟩ := mem_replacements.1 hF
    have hex : ∃ x ∈ F, Even x.2.val ∨ x.1 = Fin.last m := by
      rcases h with ⟨_, h⟩ | ⟨i, _, B, _, rfl⟩
      · exact cyclic_hit hb hM hd hc h
      exact local_hit hb hc
    obtain ⟨x, hx, h⟩ := hex
    refine ⟨x, hx, mem_inter.2 ⟨hf hx, mem_union.2 ?_⟩⟩
    exact h.imp (fun he => mem_product.2 ⟨mem_univ _, mem_evenSites.2 he⟩)
      fun ha => mem_product.2 ⟨mem_singleton.2 ha, mem_univ _⟩
  refine ht.number_le.trans ((card_le_card inter_subset_right).trans
    ((card_union_le E A).trans ?_))
  simp [E, A, card_evenSites hb]

/-- Two-sided estimates allowing a partial block at the end. -/
theorem replacement_bounds (hb : b + 1 = 2 * (2 * k)) (hk : 2 ≤ k)
    (hM : b ≤ M) (hl : evenSites b ∈ L) :
    let t := transversalNumber (ground m b r) (replacements m r (2 * k) M L)
    (m + 1) * (2 * k) - k * (2 * k) ≤ t ∧ t ≤ (m + 1) * (2 * k) + b := by
  refine ⟨?_, upper_replacements hb hM (by omega)⟩
  have hu : Uniform (ground m b r) (2 * k) (replacements m r (2 * k) M L) :=
    fun _ h => (mem_replacements.1 h).1
  obtain ⟨T, ht, he⟩ := exists_min_transversal hu (by omega)
  exact (lower_replacements hb hk hM hl ht).trans_eq he

end TopComb.FacetTransversals
