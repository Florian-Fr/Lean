module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation

/-!
# Redistricting the square grid

Unlabeled partitions into edge-connected districts of equal size, as in §1 of arXiv:2311.13550.
The edges between districts determine the partition. An indexed cover with the right sizes
gives a partition by counting cell incidences.
-/

@[expose] public section

namespace TopComb.Redistricting

open Finset

/-- Row and column, both numbered from zero. -/
abbrev Cell := ℕ × ℕ

/-- The cells of the square grid of side length `n`. -/
def board (n : ℕ) : Finset Cell := range n ×ˢ range n

/-- Each edge is represented once by its initial cell and a direction, down or right. -/
def neighbor (p : Cell) (b : Bool) : Cell :=
  if b then (p.1 + 1, p.2) else (p.1, p.2 + 1)

/-- Reachability by undirected grid edges with both ends in `D`. -/
def Joined (D : Finset Cell) : Cell → Cell → Prop :=
  Relation.EqvGen fun p q => p ∈ D ∧ q ∈ D ∧ ∃ b, neighbor p b = q

variable {D E : Finset Cell} {p q r : Cell} {x y : ℕ}

theorem Joined.refl (p : Cell) : Joined D p p :=
  Relation.EqvGen.refl _

theorem Joined.symm (h : Joined D p q) : Joined D q p :=
  Relation.EqvGen.symm _ _ h

theorem Joined.trans (h : Joined D p q) (g : Joined D q r) : Joined D p r :=
  Relation.EqvGen.trans _ _ _ h g

theorem Joined.down (h : (y, x) ∈ D) (g : (y + 1, x) ∈ D) :
    Joined D (y, x) (y + 1, x) :=
  Relation.EqvGen.rel _ _ ⟨h, g, true, rfl⟩

theorem Joined.right (h : (y, x) ∈ D) (g : (y, x + 1) ∈ D) :
    Joined D (y, x) (y, x + 1) :=
  Relation.EqvGen.rel _ _ ⟨h, g, false, rfl⟩

/-- Vertical segments give paths in a district. -/
theorem Joined.column {a b : ℕ} (hab : a ≤ b)
    (h : ∀ y, a ≤ y → y ≤ b → (y, x) ∈ D) : Joined D (a, x) (b, x) := by
  induction b, hab using Nat.le_induction with
  | base => exact .refl _
  | succ b hb ih =>
    exact (ih fun y hy hy' => h y hy (by omega)).trans
      (.down (h b hb (by omega)) (h _ (by omega) le_rfl))

/-- A district is connected if every pair of its cells is joined within it. -/
def Contiguous (D : Finset Cell) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, Joined D p q

/-- A plan has `n` connected districts of size `n` and covers each cell exactly once. -/
structure IsPlan (n : ℕ) (P : Finset (Finset Cell)) : Prop where
  count : #P = n
  inside : ∀ D ∈ P, D ⊆ board n
  size : ∀ D ∈ P, #D = n
  contiguous : ∀ D ∈ P, Contiguous D
  cover : ∀ p ∈ board n, ∃! D, D ∈ P ∧ p ∈ D

open scoped Classical in
/-- The set `Pₙ` of redistricting plans, counted without district labels. -/
noncomputable def plans (n : ℕ) : Finset (Finset (Finset Cell)) :=
  (board n).powerset.powerset.filter (IsPlan n)

variable {n : ℕ} {P Q : Finset (Finset Cell)}

theorem mem_plans : P ∈ plans n ↔ IsPlan n P := by
  classical
  rw [plans, mem_filter]
  exact ⟨And.right, fun h => ⟨mem_powerset.mpr fun D hD =>
    mem_powerset.mpr (h.inside D hD), h⟩⟩

theorem IsPlan.eq_of_mem (h : IsPlan n P) (hD : D ∈ P) (hE : E ∈ P)
    (hp : p ∈ D) (hq : p ∈ E) : D = E :=
  (h.cover p (h.inside D hD hp)).unique ⟨hD, hp⟩ ⟨hE, hq⟩

/-- Forgetting labels in a cover of the correct size gives an unlabeled plan. -/
theorem isPlan_image {α : Type*} (I : Finset α) (d : α → Finset Cell) (hn : 0 < n)
    (hc : #I = n) (hs : ∀ i ∈ I, #(d i) = n)
    (ht : ∀ i ∈ I, Contiguous (d i))
    (hu : ∀ p ∈ board n, ∃ i ∈ I, p ∈ d i) : IsPlan n (I.image d) := by
  let S : Finset (Σ _ : α, Cell) := I.sigma d
  let f : (Σ _ : α, Cell) → Cell := Sigma.snd
  have hsub : board n ⊆ S.image f := by
    intro p hp
    obtain ⟨i, hi, hip⟩ := hu p hp
    exact mem_image.mpr ⟨⟨i, p⟩, mem_sigma.mpr ⟨hi, hip⟩, rfl⟩
  have hcard : #S = #(board n) := by
    rw [show S = I.sigma d from rfl, card_sigma, sum_congr rfl hs]
    simp [hc, board]
  have heq := eq_of_subset_of_card_le hsub (card_image_le.trans hcard.le)
  have hinj : Set.InjOn f S := card_image_iff.mp (heq.symm ▸ hcard.symm)
  have uniq : ∀ i ∈ I, ∀ j ∈ I, ∀ p ∈ d i, p ∈ d j → i = j := by
    intro i hi j hj p hp hp'
    exact (Sigma.mk.inj (hinj (x₁ := ⟨i, p⟩) (x₂ := ⟨j, p⟩)
      (mem_sigma.mpr ⟨hi, hp⟩) (mem_sigma.mpr ⟨hj, hp'⟩) rfl)).1
  constructor
  · refine (card_image_iff.mpr ?_).trans hc
    intro i hi j hj hij
    obtain ⟨p, hp⟩ := card_pos.mp (hn.trans_eq (hs i hi).symm)
    exact uniq i hi j hj p hp (hij ▸ hp)
  · intro D hD p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hD
    rw [heq]
    exact mem_image.mpr ⟨⟨i, p⟩, mem_sigma.mpr ⟨hi, hp⟩, rfl⟩
  · intro D hD
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hD
    exact hs i hi
  · intro D hD
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hD
    exact ht i hi
  · intro p hp
    obtain ⟨i, hi, hip⟩ := hu p hp
    refine ⟨d i, ⟨mem_image_of_mem d hi, hip⟩, ?_⟩
    rintro D ⟨hD, hpD⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hD
    exact congrArg d (uniq j hj i hi p hpD hip)

/-- Grid edges across districts. The endpoint test omits outward boundary directions. -/
def cuts (n : ℕ) (P : Finset (Finset Cell)) : Finset (Cell × Bool) :=
  (board n ×ˢ univ).filter fun e =>
    neighbor e.1 e.2 ∈ board n ∧ ¬ ∃ D ∈ P, e.1 ∈ D ∧ neighbor e.1 e.2 ∈ D

/-- The cut score of §1 of arXiv:2311.13550. -/
def cutScore (n : ℕ) (P : Finset (Finset Cell)) : ℕ := #(cuts n P)

private theorem mem_iff_of_joined (h : IsPlan n P) (g : IsPlan n Q)
    (he : cuts n P = cuts n Q) (hD : D ∈ P) (hE : E ∈ Q) (hpq : Joined D p q) :
    p ∈ E ↔ q ∈ E := by
  induction hpq with
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel a b hab =>
    obtain ⟨ha, hb, c, rfl⟩ := hab
    have hsame : ∃ F ∈ Q, a ∈ F ∧ neighbor a c ∈ F := by
      by_contra hnot
      have hm : (a, c) ∈ cuts n Q :=
        mem_filter.mpr ⟨mem_product.mpr ⟨h.inside _ hD ha, mem_univ _⟩, h.inside _ hD hb, hnot⟩
      rw [← he] at hm
      exact (mem_filter.mp hm).2.2 ⟨D, hD, ha, hb⟩
    obtain ⟨F, hF, haF, hbF⟩ := hsame
    exact ⟨fun hx => (g.eq_of_mem hF hE haF hx) ▸ hbF,
      fun hx => (g.eq_of_mem hF hE hbF hx) ▸ haF⟩

/-- Connected districts are determined by the cut edges, as used in Theorem 4 of
arXiv:2311.13550. -/
theorem cuts_injOn (n : ℕ) : Set.InjOn (cuts n) (plans n) := by
  intro P hP Q hQ he
  have h := mem_plans.mp hP
  have g := mem_plans.mp hQ
  refine eq_of_subset_of_card_le ?_ (g.count.trans h.count.symm).le
  intro D hD
  obtain ⟨p, hp⟩ := card_pos.mp
    ((card_pos.mpr ⟨D, hD⟩).trans_eq (h.count.trans (h.size D hD).symm))
  obtain ⟨E, ⟨hE, hpE⟩, _⟩ := g.cover p (h.inside _ hD hp)
  have hsub : D ⊆ E := fun q hq =>
    (mem_iff_of_joined h g he hD hE (h.contiguous D hD p hp q hq)).mp hpE
  rwa [eq_of_subset_of_card_le hsub ((g.size E hE).trans (h.size D hD).symm).le]

end TopComb.Redistricting
