module

public import TopComb.ColourfulDepth.Slices

/-!
# Incidences with umbrellas of distinct colours

For a set of tuples, count incidences with at most one coordinate line in each direction.
Projecting away a coordinate identifies all points on its line and is injective on each other
line. This gives the forest bound in Proposition 4 of arXiv:1402.3413.
-/

@[expose] public section
noncomputable section
namespace TopComb.ColourfulDepth
open Finset Function
open scoped Classical

variable {n : ℕ} {f : System n} {i j a b : Fin n}

theorem agree_of_small (hi : Ignores j f) (hs : size f < 2 * n) {x y : Tuple n}
    (hx : f x ≠ 0) (hy : f y ≠ 0) : Agree j x y := by
  by_contra h
  suffices (n : ℤ) * 2 ≤ size f by linarith
  apply size_of_const f j
  intro a
  have hne : update x j a ≠ update y j a := by
    intro he
    apply h
    intro k hk
    rw [← update_of_ne hk a x, ← update_of_ne hk a y, he]
  have hmem {z : Tuple n} (hz : f z ≠ 0) : update z j a ∈ edges (slice f j a) :=
    mem_slice.mpr ⟨(hi (agree_update z j a)).symm ▸ hz, update_self ..⟩
  unfold size
  have := one_lt_card.mpr ⟨_, hmem hx, _, hmem hy, hne⟩
  omega

theorem agree_links (hi : Ignores j (piece f i a b))
    (hs : size (piece f i a b) < 2 * n)
    {x y : Tuple n} (hx : x ∈ links f i a b) (hy : y ∈ links f i a b) : Agree j x y := by
  obtain ⟨hx, hx'⟩ := mem_filter.mp hx
  obtain ⟨hy, hy'⟩ := mem_filter.mp hy
  intro k hk
  by_cases h : k = i
  · rw [h, (mem_slice.mp hx).2, (mem_slice.mp hy).2]
  rw [← update_of_ne h b x, ← update_of_ne h b y]
  exact agree_of_small hi hs hx' hy' k hk

theorem incidence (P : Finset (Fin n)) (c : Fin n → Fin n) (A : Finset (Tuple n))
    (L : Fin n → Finset (Tuple n)) (ha : A.Nonempty)
    (hc : Set.InjOn c P) (hl : ∀ j ∈ P, L j ⊆ A)
    (he : ∀ j ∈ P, ∀ x ∈ L j, ∀ y ∈ L j, Agree (c j) x y) :
    (∑ j ∈ P, (L j).card) + 1 ≤ A.card + P.card := by
  induction P using Finset.induction_on generalizing A L with
  | empty => simpa using card_pos.mpr ha
  | @insert j P hj ih =>
    let u (x : Tuple n) := update x (c j) j
    have hp : (L j).card + (A.image u).card ≤ A.card + 1 := by
      have h1 : ((L j).image u).card ≤ 1 := by
        apply card_le_one.mpr
        rintro _ hx _ hy
        obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
        obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
        exact (he j (mem_insert_self ..) x hx' y hy').update_eq j
      have h2 : (A.image u).card ≤ (A \ L j).card + 1 := by
        have h3 := card_union_le ((A \ L j).image u) ((L j).image u)
        rw [← image_union, sdiff_union_of_subset (hl j (mem_insert_self ..))] at h3
        exact h3.trans (Nat.add_le_add card_image_le h1)
      have := card_sdiff_add_card_eq_card (hl j (mem_insert_self ..))
      omega
    have inc : P ⊆ insert j P := subset_insert j _
    have hle := ih (A.image u) (fun k => (L k).image u) (ha.image _) (hc.mono inc)
      (fun k hk => image_mono u (hl k (inc hk))) (by
        intro k hk x hx y hy l hne
        obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
        obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
        by_cases h : l = c j
        · simp [u, h]
        simp only [u, update_of_ne h, he k (inc hk) a ha' b hb' l hne])
    have hsum : ∑ k ∈ P, ((L k).image u).card = ∑ k ∈ P, (L k).card := by
      apply sum_congr rfl
      intro k hk
      apply card_image_of_injOn
      intro x hx y hy hxy
      have hne : c j ≠ c k := fun e => hj ((hc (mem_insert_self ..) (inc hk) e).symm ▸ hk)
      apply Agree.rewrite (i := c j)
      · intro l h
        rw [← update_of_ne h j x, ← update_of_ne h j y]
        exact congrFun hxy l
      exact he k (inc hk) x hx y hy _ hne
    rw [hsum] at hle
    rw [sum_insert hj, card_insert_of_notMem hj]
    omega

end TopComb.ColourfulDepth
