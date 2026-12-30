module

public import TopComb.Por.Ramsey
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Find

/-!
# Ramsey numbers of complete graphs and Kneser graphs

The Ramsey numbers of arXiv:2510.25734 are minima of forcing predicates. The color type is
finite, with a target clique size for each color. Symmetric functions on all ordered pairs
encode edge colorings. Values away from edges play no role in the forcing predicates.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.KneserRamsey

variable {ι : Type} {m n r s t : ℕ}

/-- Every edge coloring of the complete graph on `n` vertices has a clique of the target
size in some color. -/
def CompleteForces (n : ℕ) (sizes : ι → ℕ) : Prop :=
  ∀ c : Fin n → Fin n → ι, (∀ a b, c a b = c b a) →
  ∃ (i : ι) (e : Fin (sizes i) ↪ Fin n), ∀ j j', j ≠ j' → c (e j) (e j') = i

/-- Every edge coloring of `KG(n,r)` has a clique of the target size in some color.
For positive `r`, pairwise disjointness ensures the vertices are distinct. -/
def Forces (n r : ℕ) (sizes : ι → ℕ) : Prop :=
  ∀ c : Finset (Fin n) → Finset (Fin n) → ι, (∀ a b, c a b = c b a) →
  ∃ (i : ι) (A : Fin (sizes i) → Finset (Fin n)), (∀ j, (A j).card = r) ∧
    ∀ j j', j ≠ j' → Disjoint (A j) (A j') ∧ c (A j) (A j') = i

/-- The red (`true`) and blue (`false`) target sizes. -/
def targets (s t : ℕ) (i : Bool) : ℕ := if i then s else t

/-- A two-element subset in increasing order. -/
def orderedPair {a b : Fin n} (h : a < b) : Fin 2 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => if i = 0 then a else b) (by
    intro i j hij
    simp only [ite_eq_left (show i = 0 by omega), ite_eq_right (show j ≠ 0 by omega)]
    exact h)

/-- Existence of a multicolor graph Ramsey number, by the finite Ramsey theorem. -/
theorem exists_completeForces [Fintype ι] (sizes : ι → ℕ) :
    ∃ n, CompleteForces n sizes := by
  obtain ⟨N, hN⟩ := ramsey_fin 2 ι (univ.sup sizes)
  refine ⟨N, fun c hc => ?_⟩
  obtain ⟨e, i, hi⟩ := hN N le_rfl (fun f => c (f 0) (f 1))
  let g := Fin.castLEEmb (le_sup (f := sizes) (mem_univ i))
  refine ⟨i, g.trans e.toEmbedding, fun a b hab => ?_⟩
  rcases lt_or_gt_of_ne (g.injective.ne hab) with h | h
  · exact hi (orderedPair h)
  · rw [hc]
    exact hi (orderedPair h)

/-- A family of `m` disjoint `r`-sets fits on `n` points if `m * r ≤ n`. -/
theorem exists_blocks (hn : m * r ≤ n) :
    ∃ A : Fin m → Finset (Fin n), (∀ j, (A j).card = r) ∧
      ∀ j j', j ≠ j' → Disjoint (A j) (A j') := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m × Fin r) (β := Fin n)
    (by simpa only [Fintype.card_prod, Fintype.card_fin] using hn)
  let e (j : Fin m) : Fin r ↪ Fin n :=
    ⟨fun a => f (j, a), fun _ _ h => (Prod.mk.inj (f.injective h)).2⟩
  refine ⟨fun j => univ.map (e j), fun j => by rw [card_map, card_fin], ?_⟩
  intro j k hjk
  refine disjoint_left.mpr fun _ hx hy => ?_
  obtain ⟨a, -, rfl⟩ := mem_map.mp hx
  obtain ⟨b, -, h⟩ := mem_map.mp hy
  exact hjk (Prod.mk.inj (f.injective (show f (j, a) = f (k, b) from h.symm))).1

/-- Any family of `m` disjoint `r`-sets uses `m * r` points. -/
theorem blocks_le (A : Fin m → Finset (Fin n)) (hA : ∀ j, (A j).card = r)
    (hd : ∀ j j', j ≠ j' → Disjoint (A j) (A j')) : m * r ≤ n := by
  have h := card_le_univ (univ.biUnion A)
  rw [card_biUnion (fun j _ j' _ hj => hd j j' hj)] at h
  simpa only [hA, sum_const, card_fin, smul_eq_mul, Fintype.card_fin] using h

variable {sizes : ι → ℕ}

/-- Increasing the size of the ground set preserves the forcing property. -/
theorem Forces.mono (h : Forces m r sizes) (hmn : m ≤ n) : Forces n r sizes := by
  intro c hc
  let e := Fin.castLEEmb hmn
  obtain ⟨i, A, hA, hd⟩ := h (fun x y => c (x.map e) (y.map e)) (fun _ _ => hc _ _)
  exact ⟨i, fun j => (A j).map e, fun j => (card_map _).trans (hA j),
    fun j k hjk => ⟨(disjoint_map e).mpr (hd j k hjk).1, (hd j k hjk).2⟩⟩

/-- A complete subgraph gives a Kneser Ramsey bound. -/
theorem CompleteForces.forces (h : CompleteForces m sizes) (hn : m * r ≤ n) :
    Forces n r sizes := by
  intro c hc
  obtain ⟨A, hA, hd⟩ := exists_blocks hn
  obtain ⟨i, e, he⟩ := h (fun j k => c (A j) (A k)) (fun _ _ => hc _ _)
  exact ⟨i, fun j => A (e j), fun _ => hA _, fun j k hjk =>
    ⟨hd _ _ (e.injective.ne hjk), he j k hjk⟩⟩

/-- A proper vertex coloring transports Kneser forcing to the complete graph. -/
theorem Forces.completeForces (h : Forces n r sizes)
    (p : Finset (Fin n) → Fin m)
    (hp : ∀ x y, x.card = r → y.card = r → Disjoint x y → p x ≠ p y) :
    CompleteForces m sizes := by
  intro c hc
  obtain ⟨i, A, hA, hd⟩ := h (fun x y => c (p x) (p y)) (fun _ _ => hc _ _)
  refine ⟨i, ⟨fun j => p (A j), ?_⟩, fun j k h => (hd j k h).2⟩
  intro j k hjk
  exact by_contra fun h => hp _ _ (hA j) (hA k) (hd _ _ h).1 hjk

/-- Existence of a multicolor Kneser Ramsey number, Section 1 of arXiv:2510.25734. -/
theorem exists_forces [Fintype ι] (r : ℕ) (sizes : ι → ℕ) :
    ∃ n, Forces n r sizes := by
  obtain ⟨m, hm⟩ := exists_completeForces sizes
  exact ⟨m * r, hm.forces le_rfl⟩

open scoped Classical

/-- The multicolor Ramsey number on complete graphs. -/
def multiRamsey [Fintype ι] (sizes : ι → ℕ) : ℕ :=
  Nat.find (exists_completeForces sizes)

/-- The multicolor Kneser Ramsey number from Section 5 of arXiv:2510.25734. -/
def multiKneserRamsey [Fintype ι] (r : ℕ) (sizes : ι → ℕ) : ℕ :=
  Nat.find (exists_forces r sizes)

/-- The two-color Ramsey number `R(s, t)`. -/
def ramsey (s t : ℕ) : ℕ := multiRamsey (targets s t)

/-- Definition 1 of arXiv:2510.25734, the two-color Kneser Ramsey number. -/
def kneserRamsey (r s t : ℕ) : ℕ := multiKneserRamsey r (targets s t)

variable [Fintype ι]

theorem completeForces_multiRamsey (sizes : ι → ℕ) :
    CompleteForces (multiRamsey sizes) sizes :=
  Nat.find_spec (exists_completeForces sizes)

theorem forces_multiKneserRamsey (r : ℕ) (sizes : ι → ℕ) :
    Forces (multiKneserRamsey r sizes) r sizes :=
  Nat.find_spec (exists_forces r sizes)

theorem CompleteForces.multiRamsey_le (h : CompleteForces n sizes) :
    multiRamsey sizes ≤ n :=
  Nat.find_min' (exists_completeForces sizes) h

theorem Forces.multiKneserRamsey_le (h : Forces n r sizes) :
    multiKneserRamsey r sizes ≤ n :=
  Nat.find_min' (exists_forces r sizes) h

theorem completeForces_ramsey (s t : ℕ) : CompleteForces (ramsey s t) (targets s t) :=
  completeForces_multiRamsey _

theorem forces_kneserRamsey (r s t : ℕ) : Forces (kneserRamsey r s t) r (targets s t) :=
  forces_multiKneserRamsey _ _

theorem lt_kneserRamsey (_hr : 1 ≤ r) (h : ¬ Forces n r (targets s t)) :
    n < kneserRamsey r s t :=
  lt_of_not_ge fun hn => h ((forces_kneserRamsey r s t).mono hn)

/-- The upper bound by a complete subgraph in Section 1 of arXiv:2510.25734. -/
theorem kneserRamsey_le_mul (r s t : ℕ) : kneserRamsey r s t ≤ ramsey s t * r :=
  ((completeForces_ramsey s t).forces le_rfl).multiKneserRamsey_le

end TopComb.KneserRamsey
