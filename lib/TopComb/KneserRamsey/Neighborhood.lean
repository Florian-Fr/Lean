module

public import TopComb.KneserRamsey.Bounds

/-!
# Ramsey bounds from a neighborhood

The multicolor argument of Section 5 of arXiv:2510.25734 specializes to the two-color bound
in Theorem 7. The ground set left after reserving one or more vertices supports a matching
of a prescribed size in one part of a partition. Ordinary Ramsey theory then gives a
monochromatic clique in that part.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.KneserRamsey

variable {ι κ : Type} {n r s t k : ℕ} {c : Finset (Fin n) → Finset (Fin n) → ι}
  {a : ι} {P Q : Finset (Fin n) → Prop}

/-- A monochromatic clique with all its vertices in the class `P`. -/
def HasClique (r : ℕ) (c : Finset (Fin n) → Finset (Fin n) → ι) (a : ι) (k : ℕ)
    (P : Finset (Fin n) → Prop) : Prop :=
  ∃ A : Fin k → Finset (Fin n), (∀ j, (A j).card = r) ∧
    (∀ j j', j ≠ j' → Disjoint (A j) (A j') ∧ c (A j) (A j') = a) ∧ ∀ j, P (A j)

/-- Forget the restriction on the vertices of the clique. -/
theorem HasClique.forget (h : HasClique r c a k P) :
    ∃ A : Fin k → Finset (Fin n), (∀ j, (A j).card = r) ∧
      ∀ j j', j ≠ j' → Disjoint (A j) (A j') ∧ c (A j) (A j') = a := by
  obtain ⟨A, hA, hd, -⟩ := h
  exact ⟨A, hA, hd⟩

/-- Adjoin a vertex joined to all the others by edges of the same color. -/
theorem HasClique.extend (h : HasClique r c a k P) (hc : ∀ x y, c x y = c y x)
    {u : Finset (Fin n)} (hu : u.card = r)
    (he : ∀ x, P x → Disjoint u x ∧ c u x = a)
    (huQ : Q u) (hPQ : ∀ x, P x → Q x) :
    HasClique r c a (k + 1) Q := by
  obtain ⟨A, hA, hd, hP⟩ := h
  refine ⟨Fin.cons u A, ?_, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact hu
    | succ j => exact hA j
  · intro j j' hj
    cases j using Fin.cases <;> cases j' using Fin.cases
    · exact (hj rfl).elim
    · exact he _ (hP _)
    · rename_i i
      have hh := he _ (hP i)
      exact ⟨hh.1.symm, (hc _ _).trans hh.2⟩
    · exact hd _ _ (fun h => hj (congrArg Fin.succ h))
  · intro j
    cases j using Fin.cases with
    | zero => exact huQ
    | succ j => exact hPQ _ (hP j)

/-- Extend a clique by one vertex and forget its class. -/
theorem HasClique.adjoin (h : HasClique r c a k P) (hc : ∀ x y, c x y = c y x)
    {u : Finset (Fin n)} (hu : u.card = r)
    (he : ∀ x, P x → Disjoint u x ∧ c u x = a) :
    HasClique r c a (k + 1) (fun _ => True) :=
  h.extend hc hu he trivial (fun _ _ => trivial)

/-- Theorem 15 of arXiv:2510.25734 followed by ordinary Ramsey theory, on the
complement of a set `X` of reserved points. -/
theorem partition_ramsey [Fintype κ] [DecidableEq κ]
    (hr : 1 ≤ r) (hc : ∀ x y, c x y = c y x)
    (X : Finset (Fin n)) (f : Finset (Fin n) → κ)
    (sizes : κ → ι → ℕ) (k : κ → ℕ) (i₀ : κ)
    (hR : ∀ i, CompleteForces (k i) (sizes i))
    (hk : ∀ i, k i ≤ k i₀) (hk₀ : 2 ≤ k i₀)
    (hn : k i₀ * r + ∑ i ∈ univ.erase i₀, (k i - 1) ≤ n - X.card) :
    ∃ i a, HasClique r c a (sizes i a) (fun y => Disjoint X y ∧ f y = i) := by
  let e : ↥(Xᶜ) ↪ Fin n := Function.Embedding.subtype _
  obtain ⟨i, B, hB, hd⟩ := exists_disjoint_of_color (α := ↥(Xᶜ)) hr k i₀ hk hk₀
    (by rw [Fintype.card_coe, card_compl, Fintype.card_fin]; exact hn)
    (fun x => f (x.map e))
  let A (j : Fin (k i)) := (B j).map e
  obtain ⟨a, g, hg⟩ := hR i (fun j j' => c (A j) (A j')) (fun _ _ => hc _ _)
  refine ⟨i, a, fun j => A (g j), fun j => (card_map _).trans (hB _).1,
    fun j j' hj => ⟨(disjoint_map e).mpr (hd _ _ (g.injective.ne hj)), hg j j' hj⟩,
    fun j => ⟨?_, (hB _).2⟩⟩
  refine disjoint_left.mpr fun _ hx hy => ?_
  obtain ⟨x, -, rfl⟩ := mem_map.mp hy
  exact mem_compl.mp x.property hx

variable [Fintype ι] [DecidableEq ι]

/-- The smaller targets associated to the neighborhood of color `i`. -/
def reduced (sizes : ι → ℕ) (i j : ι) : ℕ :=
  if j = i then sizes j - 1 else sizes j

/-- The ordinary Ramsey number with the `i`-th target reduced by one. -/
def neighborRamsey (sizes : ι → ℕ) (i : ι) : ℕ :=
  multiRamsey (reduced sizes i)

/-- Theorem 21 of arXiv:2510.25734. The largest neighborhood Ramsey number has
coefficient `r` in the multicolor upper bound. -/
theorem multiKneserRamsey_le_neighbors {sizes : ι → ℕ}
    (hr : 1 ≤ r) (hs : ∀ i, 3 ≤ sizes i) (i₀ : ι)
    (hm : ∀ i, neighborRamsey sizes i ≤ neighborRamsey sizes i₀) :
    multiKneserRamsey r sizes ≤ (neighborRamsey sizes i₀ + 1) * r +
      ∑ i ∈ univ.erase i₀, (neighborRamsey sizes i - 1) := by
  let N := (neighborRamsey sizes i₀ + 1) * r +
    ∑ i ∈ univ.erase i₀, (neighborRamsey sizes i - 1)
  change multiKneserRamsey r sizes ≤ N
  apply Forces.multiKneserRamsey_le
  intro c hc
  have hrN : r ≤ N := by unfold N; rw [Nat.succ_mul]; omega
  obtain ⟨u, -, hu⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := r)
    (by rw [card_fin]; exact hrN)
  have h₂ : ∀ i, 2 ≤ reduced sizes i₀ i := by
    intro i
    have := hs i
    unfold reduced
    split <;> omega
  have hm₀ : 2 ≤ neighborRamsey sizes i₀ := (h₂ i₀).trans (le_multiRamsey h₂ i₀)
  obtain ⟨i, a, h⟩ := partition_ramsey hr hc u (c u) (reduced sizes) (neighborRamsey sizes)
    i₀ (fun _ => completeForces_multiRamsey _) hm hm₀ (by
      rw [hu]
      unfold N
      rw [Nat.succ_mul]
      omega)
  refine ⟨a, ?_⟩
  by_cases ha : a = i
  · subst a
    have he := h.adjoin hc hu (fun _ hx => hx)
    rw [reduced, ite_eq_left rfl, Nat.sub_add_cancel (by have := hs i; omega)] at he
    exact he.forget
  · rw [reduced, ite_eq_right ha] at h
    exact h.forget

/-- Theorem 7 of arXiv:2510.25734, the two-color neighborhood bound. -/
theorem kneserRamsey_le_neighbors (hr : 1 ≤ r) (hs : 3 ≤ s) (ht : 3 ≤ t)
    (hm : ramsey s (t - 1) ≤ ramsey (s - 1) t) :
    kneserRamsey r s t ≤ (ramsey (s - 1) t + 1) * r + ramsey s (t - 1) - 1 := by
  have h₁ : neighborRamsey (targets s t) true = ramsey (s - 1) t := by
    have e : reduced (targets s t) true = targets (s - 1) t := by
      funext i
      cases i <;> rfl
    unfold neighborRamsey
    rw [e]
    rfl
  have h₂ : neighborRamsey (targets s t) false = ramsey s (t - 1) := by
    have e : reduced (targets s t) false = targets s (t - 1) := by
      funext i
      cases i <;> rfl
    unfold neighborRamsey
    rw [e]
    rfl
  have h := multiKneserRamsey_le_neighbors (sizes := targets s t) hr
    (by intro i; cases i <;> assumption) true
    (by intro i; cases i <;> simp [h₁, h₂, hm])
  rw [show univ.erase true = {false} by decide, sum_singleton, h₁, h₂] at h
  have := max_le_ramsey (s := s) (t := t - 1) (by omega) (by omega)
  unfold kneserRamsey
  omega

/-- The diagonal case in Theorem 7 of arXiv:2510.25734. -/
theorem kneserRamsey_diag_le (hr : 1 ≤ r) (hs : 3 ≤ s) :
    kneserRamsey r s s ≤ (ramsey s (s - 1) + 1) * r + ramsey s (s - 1) - 1 := by
  have he := ramsey_comm (s - 1) s
  simpa only [he] using kneserRamsey_le_neighbors hr hs hs he.ge

end TopComb.KneserRamsey
