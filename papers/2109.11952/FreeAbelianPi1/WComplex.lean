module

public import FreeAbelianPi1.Spur
public import TopComb.GroupTheory.FreeAbelianDeficiency
public import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# The complexes `W_n`

Definition 2.1 of arXiv:2109.11952: the complex `W_n` on `n² + n + 1` vertices `u`, `v_{i,k}`
(`i ∈ [n]`, `k ∈ [2]`) and `w_{i,j,k}` (`i < j`, `k ∈ [2]`). It contains the triangle boundaries
`u v_{i,1} v_{i,2}` and, for every pair `i < j`, the 14 triangles of the 7-vertex torus drawn in
the paper on `u, v_{i,1}, v_{i,2}, v_{j,1}, v_{j,2}, w_{i,j,1}, w_{i,j,2}`.

Indices are `0`-based: `v i k` with `i : Fin n`, `k : Fin 2`, and `w p k` with `p : LtPair n`.
The torus block is described once on the local vertex set `Fin 7` (`blockTriangles`) and
transported along `blockVertex p`.

## Main results

* `FreeAbelianPi1.W`: the complex `W_n`; `FreeAbelianPi1.card_wVertex`: it has `n² + n + 1`
  vertices.
* `FreeAbelianPi1.adj_u_w`, `FreeAbelianPi1.adj_w`, `FreeAbelianPi1.eq_u_of_adj_w_of_adj_w`:
  the neighbourhood of a vertex `w_{i,j,k}` used in Lemma 2.7.
-/

@[expose] public section

namespace FreeAbelianPi1

open TopComb (LtPair)

section Generators

variable {V : Type*}

/-- The simplicial complex whose faces are the nonempty subsets of members of `G`, together with
all singletons. -/
def ofGenerators (G : Set (Finset V)) : AbstractSimplicialComplex V :=
  PreAbstractSimplicialComplex.addSingletons (ι := V)
    { faces := {σ | σ.Nonempty ∧ ∃ τ ∈ G, σ ⊆ τ}
      isRelLowerSet_faces := fun {σ} h => by
        refine ⟨h.1, fun {ρ} hρ hne => ?_⟩
        obtain ⟨τ, hτ, hστ⟩ := h.2
        exact ⟨hne, τ, hτ, hρ.trans hστ⟩ }

theorem mem_ofGenerators {G : Set (Finset V)} {σ : Finset V} :
    σ ∈ ofGenerators G ↔ (σ.Nonempty ∧ ∃ τ ∈ G, σ ⊆ τ) ∨ ∃ v, σ = {v} := by
  change σ ∈ {σ : Finset V | σ.Nonempty ∧ ∃ τ ∈ G, σ ⊆ τ} ∪ _ ↔ _
  simp only [Set.mem_union, Set.mem_ofPred_eq]

theorem adj_ofGenerators_iff {G : Set (Finset V)} {a b : V} :
    Adj (ofGenerators G) a b ↔ a ≠ b ∧ ∃ τ ∈ G, a ∈ τ ∧ b ∈ τ := by
  refine ⟨fun ⟨hab, σ, hσ, ha, hb⟩ => ⟨hab, ?_⟩, fun ⟨hab, τ, hτ, ha, hb⟩ =>
    ⟨hab, τ, mem_ofGenerators.mpr (Or.inl ⟨⟨a, ha⟩, τ, hτ, subset_rfl⟩), ha, hb⟩⟩
  rcases mem_ofGenerators.mp hσ with ⟨-, τ, hτ, hστ⟩ | ⟨v, rfl⟩
  · exact ⟨τ, hτ, hστ ha, hστ hb⟩
  · simp only [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab

end Generators

/-- The vertices of `W_n`: `u`, `v i k` (the paper's `v_{i+1,k+1}`) and `w p k` for a pair
`p = (i, j)` with `i < j` (the paper's `w_{i+1,j+1,k+1}`). -/
inductive WVertex (n : ℕ) where
  | u : WVertex n
  | v (i : Fin n) (k : Fin 2) : WVertex n
  | w (p : LtPair n) (k : Fin 2) : WVertex n
  deriving DecidableEq, Fintype

namespace WVertex

variable {n : ℕ}

/-- `WVertex n` as an option of a sum, used to count vertices. -/
def equivOption : WVertex n ≃ Option ((Fin n × Fin 2) ⊕ (LtPair n × Fin 2)) where
  toFun
    | u => none
    | v i k => some (.inl (i, k))
    | w p k => some (.inr (p, k))
  invFun
    | none => u
    | some (.inl (i, k)) => v i k
    | some (.inr (p, k)) => w p k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨i, k⟩ | ⟨p, k⟩ <;> rfl

end WVertex

open WVertex

/-- `W_n` has `n² + n + 1` vertices. -/
theorem card_wVertex (n : ℕ) : Fintype.card (WVertex n) = n ^ 2 + n + 1 := by
  rw [Fintype.card_congr WVertex.equivOption, Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, TopComb.card_ltPair, Fintype.card_fin, Fintype.card_fin]
  rcases n with _ | m
  · simp
  · rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have h2 : 2 ∣ (m + 1) * m := (Nat.even_mul_pred_self (m + 1)).two_dvd
    have := Nat.div_mul_cancel h2
    nlinarith

variable {n : ℕ}

/-- The seven vertices of the torus block of the pair `p = (i, j)`, numbered
`0 = u, 1 = v_{i,1}, 2 = v_{i,2}, 3 = v_{j,1}, 4 = v_{j,2}, 5 = w_{i,j,1}, 6 = w_{i,j,2}`. -/
def blockVertex (p : LtPair n) : Fin 7 → WVertex n
  | 0 => u
  | 1 => v p.1.1 0
  | 2 => v p.1.1 1
  | 3 => v p.1.2 0
  | 4 => v p.1.2 1
  | 5 => w p 0
  | 6 => w p 1

/-- The 14 triangles of the 7-vertex torus in Definition 2.1, on the local vertex set `Fin 7`. -/
def blockTriangles : Finset (Finset (Fin 7)) :=
  {{0, 1, 5}, {0, 3, 5}, {1, 2, 5}, {0, 2, 3}, {1, 3, 4}, {0, 1, 4}, {3, 5, 6},
    {1, 3, 6}, {1, 2, 6}, {0, 2, 6}, {0, 4, 6}, {4, 5, 6}, {2, 4, 5}, {2, 3, 4}}

/-- The maximal faces of `W_n`: the edges `u v_{i,1}`, `v_{i,1} v_{i,2}`, `v_{i,2} u`, and the
triangles of the torus blocks. -/
def wGenerators (n : ℕ) : Set (Finset (WVertex n)) :=
  {σ | (∃ i : Fin n, σ = {u, v i 0} ∨ σ = {v i 0, v i 1} ∨ σ = {v i 1, u}) ∨
    ∃ p : LtPair n, ∃ t ∈ blockTriangles, σ = t.image (blockVertex p)}

/-- **Definition 2.1 of arXiv:2109.11952**: the simplicial complex `W_n`. -/
def W (n : ℕ) : AbstractSimplicialComplex (WVertex n) := ofGenerators (wGenerators n)

theorem blockVertex_injective (p : LtPair n) : Function.Injective (blockVertex p) := by
  have hp : p.1.1 ≠ p.1.2 := p.2.ne
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [blockVertex, eq_comm]

theorem eq_of_blockVertex_eq_w {p q : LtPair n} {a : Fin 7} {k : Fin 2}
    (h : blockVertex q a = w p k) : q = p := by
  fin_cases a <;> simp_all [blockVertex]

/-- A face of `W_n` containing `w_{i,j,k}` lies in the torus block of `(i, j)`. -/
theorem exists_block_of_w_mem {p : LtPair n} {k : Fin 2} {σ : Finset (WVertex n)}
    (hσ : σ ∈ wGenerators n) (hw : w p k ∈ σ) :
    ∃ t ∈ blockTriangles, σ = t.image (blockVertex p) := by
  rcases hσ with ⟨i, rfl | rfl | rfl⟩ | ⟨q, t, ht, rfl⟩
  · simp at hw
  · simp at hw
  · simp at hw
  · obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hw
    exact eq_of_blockVertex_eq_w ha ▸ ⟨t, ht, rfl⟩

/-- Every neighbour of `w_{i,j,k}` in `W_n` is a vertex of the torus block of `(i, j)`. -/
theorem adj_w {p : LtPair n} {k : Fin 2} {y : WVertex n} (h : Adj (W n) (w p k) y) :
    ∃ a, blockVertex p a = y := by
  obtain ⟨-, σ, hσ, hw, hy⟩ := adj_ofGenerators_iff.mp h
  obtain ⟨t, -, rfl⟩ := exists_block_of_w_mem hσ hw
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hy
  exact ⟨a, ha⟩

/-- Two vertices `w_{i,j,k}`, `w_{i',j',k'}` are adjacent only if `(i, j) = (i', j')`. -/
theorem eq_of_adj_w_w {p q : LtPair n} {k k' : Fin 2} (h : Adj (W n) (w p k) (w q k')) :
    p = q := by
  obtain ⟨a, ha⟩ := adj_w h
  exact eq_of_blockVertex_eq_w ha

/-- `u` is adjacent to every `w_{i,j,k}`. -/
theorem adj_u_w (p : LtPair n) (k : Fin 2) : Adj (W n) u (w p k) := by
  refine adj_ofGenerators_iff.mpr ⟨by simp, ?_⟩
  fin_cases k
  · exact ⟨({0, 1, 5} : Finset (Fin 7)).image (blockVertex p),
      Or.inr ⟨p, _, by decide, rfl⟩, by simp [blockVertex], by simp [blockVertex]⟩
  · exact ⟨({0, 2, 6} : Finset (Fin 7)).image (blockVertex p),
      Or.inr ⟨p, _, by decide, rfl⟩, by simp [blockVertex], by simp [blockVertex]⟩

/-- `w_{i,j,1}` and `w_{i,j,2}` are adjacent. -/
theorem adj_w_w (p : LtPair n) : Adj (W n) (w p 0) (w p 1) := by
  refine adj_ofGenerators_iff.mpr ⟨by simp, ({3, 5, 6} : Finset (Fin 7)).image (blockVertex p),
    Or.inr ⟨p, _, by decide, rfl⟩, by simp [blockVertex], by simp [blockVertex]⟩

/-- The pairs `p`, `q` share no index. -/
def PairDisjoint (p q : LtPair n) : Prop :=
  p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2

/-- Torus blocks of pairs without a common index meet only in `u`. -/
theorem eq_u_of_block_of_block {p q : LtPair n} (hpq : PairDisjoint p q) {a b : Fin 7}
    (h : blockVertex p a = blockVertex q b) : blockVertex p a = u := by
  have hne : p ≠ q := fun e => hpq.1 (e ▸ rfl)
  obtain ⟨h1, h2, h3, h4⟩ := hpq
  fin_cases a <;> fin_cases b <;> simp_all [blockVertex, eq_comm]

/-- **Neighbourhood of `w` (Lemma 2.7).** If `(i, j)` and `(i', j')` share no index, the only
common neighbour of `w_{i,j,k}` and `w_{i',j',k'}` is `u`. -/
theorem eq_u_of_adj_w_of_adj_w {p q : LtPair n} (hpq : PairDisjoint p q) {k k' : Fin 2}
    {x : WVertex n} (hx : Adj (W n) (w p k) x) (hx' : Adj (W n) (w q k') x) : x = u := by
  obtain ⟨a, rfl⟩ := adj_w hx
  obtain ⟨b, hb⟩ := adj_w hx'
  exact eq_u_of_block_of_block hpq hb.symm

end FreeAbelianPi1
