module

public import TopComb.Laplacian.DegreeZero
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Edge expansion and the Laplace matrix

The edge expansion `Φ(G)` of a graph `G` on `n ≥ 2` vertices is the smallest value of
`e(A, V ∖ A) / |A|` over the nonempty sets `A` of at most `n / 2` vertices. A lower bound `μ` for
the Laplace matrix on the functions with sum zero gives `Φ(G) ≥ μ / 2`.

## Main definitions

* `IsExpanderFamily G r`: the graphs `G i` are `r`-regular, their numbers of vertices tend to
  infinity, and their edge expansions have a common positive lower bound.

## Main results

* `isLeast_edgeExpansion`: `Φ(G)` is the minimum of `e(A, V ∖ A) / |A|`, `1 ≤ |A| ≤ n / 2`.
* `LapGap.card_mul_card_compl_le`: `μ |A| |V ∖ A| ≤ n e(A, V ∖ A)`.
* `LapGap.le_two_mul_edgeExpansion`: `μ ≤ 2 Φ(G)`, the elementary part of Cheeger's inequality.
* `edgeExpansion_grid_le`, `tendsto_edgeExpansion_grid`: the edge expansion of the `n × n` grid is
  at most `3 / n` and tends to `0`.

## References

* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.5.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace TopComb.Expanders

open Laplacian Expansion

variable {V : Type*} [Fintype V]

/-! ### The Laplace matrix and the energy -/

/-- The quadratic form of the Laplace matrix is the energy. -/
theorem dotProduct_lapMatrix_eq_energy [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) : f ⬝ᵥ (G.lapMatrix ℝ).mulVec f = Spectral.energy G f := by
  have h1 := G.lapMatrix_toLinearMap₂' ℝ f
  rw [Matrix.toLinearMap₂'_apply'] at h1
  rw [h1, Spectral.energy]
  congr 1
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by congr

theorem energy_nonneg (G : SimpleGraph V) (f : V → ℝ) : 0 ≤ Spectral.energy G f :=
  div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
    split_ifs <;> positivity) zero_le_two

/-- Every edge contributes to the energy. -/
theorem sq_sub_le_energy {G : SimpleGraph V} {u v : V} (h : G.Adj u v) (f : V → ℝ) :
    (f u - f v) ^ 2 ≤ Spectral.energy G f := by
  classical
  have h0 : ∀ a b, 0 ≤ if G.Adj a b then (f a - f b) ^ 2 else 0 := fun a b => by
    split_ifs <;> positivity
  have h1 : ∀ {a b}, G.Adj a b → (f a - f b) ^ 2 ≤
      ∑ v, if G.Adj a v then (f a - f v) ^ 2 else 0 := fun {a b} hab =>
    (ite_eq_left hab).symm.le.trans
      (Finset.single_le_sum (f := fun v => if G.Adj a v then (f a - f v) ^ 2 else 0)
        (fun v _ => h0 a v) (Finset.mem_univ b))
  have h2 : (f u - f v) ^ 2 + (f v - f u) ^ 2 ≤
      ∑ a, ∑ b, if G.Adj a b then (f a - f b) ^ 2 else 0 := by
    refine (add_le_add (h1 h) (h1 h.symm)).trans ?_
    rw [← Finset.sum_pair (f := fun a => ∑ b, if G.Adj a b then (f a - f b) ^ 2 else 0) h.ne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
      Finset.sum_nonneg fun b _ => h0 a b
  unfold Spectral.energy
  convert (le_div_iff₀ (zero_lt_two' ℝ)).2 ?_
  calc (f u - f v) ^ 2 * 2 = (f u - f v) ^ 2 + (f v - f u) ^ 2 := by ring
    _ ≤ _ := h2

theorem _root_.TopComb.Laplacian.LapGap.mono {G : SimpleGraph V} {μ ν : ℝ} (h : LapGap G μ)
    (hν : ν ≤ μ) : LapGap G ν :=
  fun f hf => (mul_le_mul_of_nonneg_right hν (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
    (h f hf)

/-! ### Cuts -/

variable [DecidableEq V]

open scoped Classical in
/-- The energy of a function that takes one value on `A` and another one on the complement. -/
theorem energy_cut (G : SimpleGraph V) (A : Finset V) (a b : ℝ) :
    Spectral.energy G (fun v => if v ∈ A then a else b) =
      #(G.interedges A Aᶜ) * (a - b) ^ 2 := by
  have h1 : ∀ B C : Finset V, (#(G.interedges B C) : ℝ) =
      ∑ u, ∑ v, if u ∈ B ∧ v ∈ C ∧ G.Adj u v then 1 else 0 := fun B C => by
    rw [← Fintype.sum_prod_type' (f := fun u v => if u ∈ B ∧ v ∈ C ∧ G.Adj u v then (1 : ℝ) else 0),
      Finset.sum_boole]
    congr 2
    ext x
    simp [SimpleGraph.mem_interedges_iff]
  have h2 : #(G.interedges Aᶜ A) = #(G.interedges A Aᶜ) :=
    have := G.symm
    Rel.card_interedges_comm (r := G.Adj) _ _
  have h3 : (∑ u, ∑ v, if G.Adj u v then
      ((if u ∈ A then a else b) - if v ∈ A then a else b) ^ 2 else 0) =
      (#(G.interedges A Aᶜ) + #(G.interedges Aᶜ A)) * (a - b) ^ 2 := by
    rw [h1, h1, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> by_cases h : G.Adj u v <;> simp [hu, hv, h]
    ring
  rw [Spectral.energy, h3, h2]
  ring

open scoped Classical in
/-- **The edges of a cut**: if `μ ‖x‖² ≤ xᵀ L x` for all `x` with sum zero, then at least
`μ |A| |V ∖ A| / n` edges join a set `A` to its complement. -/
theorem _root_.TopComb.Laplacian.LapGap.card_mul_card_compl_le {G : SimpleGraph V} {μ : ℝ}
    (h : LapGap G μ) (A : Finset V) : μ * (#A * #Aᶜ) ≤ Fintype.card V * #(G.interedges A Aᶜ) := by
  have hn : (#A : ℝ) + #Aᶜ = Fintype.card V := by exact_mod_cast Finset.card_add_card_compl A
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card V)).eq_or_lt with h0 | h0
  · have h1 : (#A : ℝ) = 0 := by
      have := Nat.cast_nonneg (α := ℝ) #A
      have := Nat.cast_nonneg (α := ℝ) #Aᶜ
      linarith
    rw [h1, ← h0]
    simp
  have hsum : ∀ a b : ℝ, ∑ v, (if v ∈ A then a else b) = #A * a + #Aᶜ * b := fun a b => by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    congr 3
    · simp
    · congr 1; ext; simp
  have h1 := h (fun v => if v ∈ A then (#Aᶜ : ℝ) else -#A) (by rw [hsum]; ring)
  rw [energy_cut, sub_neg_eq_add, add_comm (#Aᶜ : ℝ), hn] at h1
  simp only [ite_pow] at h1
  rw [hsum] at h1
  refine le_of_mul_le_mul_right ?_ h0
  calc μ * (#A * #Aᶜ) * Fintype.card V
      = μ * (#A * #Aᶜ ^ 2 + #Aᶜ * (-#A) ^ 2) := by rw [← hn]; ring
    _ ≤ _ := h1
    _ = _ := by ring

open scoped Classical in
/-- **The edge expansion** of a graph with `n ≥ 2` vertices is the smallest value of
`e(A, V ∖ A) / |A|` over the nonempty sets `A` of at most `n / 2` vertices
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem isLeast_edgeExpansion (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V) :
    IsLeast {r : ℝ | ∃ A : Finset V, A.Nonempty ∧ 2 * #A ≤ Fintype.card V ∧
      r = #(G.interedges A Aᶜ) / #A} (edgeExpansion G) := by
  have h1 : {r : ℝ | ∃ A : Finset V, A.Nonempty ∧ 2 * #A ≤ Fintype.card V ∧
      r = #(G.interedges A Aᶜ) / #A} =
      {r | ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
        r = #(G.interedges A Aᶜ) / min (#A : ℝ) #Aᶜ} := by
    ext r
    constructor
    · rintro ⟨A, hA, hc, rfl⟩
      have h2 := Finset.card_add_card_compl A
      have h3 := hA.card_pos
      refine ⟨A, hA, Finset.card_pos.1 (by omega), ?_⟩
      rw [min_eq_left (by exact_mod_cast (by omega : #A ≤ #Aᶜ))]
    · rintro ⟨A, hA, hA', rfl⟩
      have h2 := Finset.card_add_card_compl A
      rcases le_total #A #Aᶜ with h | h
      · refine ⟨A, hA, by omega, ?_⟩
        rw [min_eq_left (by exact_mod_cast h)]
      · refine ⟨Aᶜ, hA', by omega, ?_⟩
        rw [min_eq_right (by exact_mod_cast h), compl_compl]
        congr 2
        have := G.symm
        exact Rel.card_interedges_comm (r := G.Adj) _ _
  have h2 : {r : ℝ | ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
        r = #(G.interedges A Aᶜ) / min (#A : ℝ) #Aᶜ}.Finite :=
    (Set.finite_range fun A : Finset V => #(G.interedges A Aᶜ) / min (#A : ℝ) #Aᶜ).subset (by
      rintro r ⟨A, -, -, rfl⟩
      exact ⟨A, rfl⟩)
  have h3 : {r : ℝ | ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
        r = #(G.interedges A Aᶜ) / min (#A : ℝ) #Aᶜ}.Nonempty := by
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    refine ⟨_, {v}, by simp, Finset.card_pos.1 ?_, rfl⟩
    rw [Finset.card_compl, Finset.card_singleton]
    omega
  rw [h1, edgeExpansion]
  exact ⟨h3.csInf_mem h2, fun r hr => csInf_le h2.bddBelow hr⟩

/-- **The elementary part of Cheeger's inequality**: a lower bound `μ` for the Laplace matrix on the
functions with sum zero satisfies `μ ≤ 2 Φ(G)`
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem _root_.TopComb.Laplacian.LapGap.le_two_mul_edgeExpansion (hV : 2 ≤ Fintype.card V)
    {G : SimpleGraph V} {μ : ℝ} (h : LapGap G μ) : μ ≤ 2 * edgeExpansion G := by
  classical
  obtain ⟨⟨A, hA, hc, hr⟩, -⟩ := isLeast_edgeExpansion hV G
  rw [hr]
  have h1 := h.card_mul_card_compl_le A
  have hn : (#A : ℝ) + #Aᶜ = Fintype.card V := by exact_mod_cast Finset.card_add_card_compl A
  have hc' : (2 : ℝ) * #A ≤ Fintype.card V := by exact_mod_cast hc
  have hA0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  rcases le_or_gt μ 0 with hμ | hμ
  · exact hμ.trans (by positivity)
  have hn0 : (0 : ℝ) < Fintype.card V := by linarith
  have h2 : μ * #A ≤ 2 * #(G.interedges A Aᶜ) := by
    refine le_of_mul_le_mul_right ?_ hn0
    nlinarith [mul_pos hμ hA0]
  rw [← mul_div_assoc, le_div_iff₀ hA0]
  convert h2

/-! ### Families of expanders -/

/-- **A family of constant-degree expanders**: all graphs `G i` are `r`-regular, their numbers of
vertices tend to infinity, and their edge expansions are bounded below by a positive constant
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
def IsExpanderFamily {W : ℕ → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (G : ∀ i, SimpleGraph (W i)) (r : ℕ) : Prop :=
  (∀ i v, ((G i).neighborSet v).ncard = r) ∧ Tendsto (fun i => Fintype.card (W i)) atTop atTop ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ edgeExpansion (G i)

/-! ### The grid -/

/-- The `n × n` square grid. -/
abbrev squareGrid (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  (SimpleGraph.pathGraph n).boxProd (SimpleGraph.pathGraph n)

/-- The edge expansion of the `n × n` grid is at most `3 / n`: consider the union of `⌊n / 2⌋`
consecutive rows (J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem edgeExpansion_grid_le {n : ℕ} (hn : 2 ≤ n) : edgeExpansion (squareGrid n) ≤ 3 / n := by
  classical
  set k := n / 2 with hk
  have hk1 : 1 ≤ k := by omega
  set A : Finset (Fin n × Fin n) := (univ.filter fun i : Fin n => (i : ℕ) < k) ×ˢ univ with hA
  have hcard : #A = k * n := by
    rw [hA, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Fin.card_filter_val_lt]
    omega
  have hmem : ∀ x, x ∈ A ↔ (x.1 : ℕ) < k := fun x => by simp [hA]
  have hedges : #((squareGrid n).interedges A Aᶜ) ≤ n := by
    have h1 : ∀ e ∈ (squareGrid n).interedges A Aᶜ, (e.1.1 : ℕ) + 1 = k ∧ (e.2.1 : ℕ) = k ∧
        e.1.2 = e.2.2 := fun e he => by
      obtain ⟨h1, h2, h3⟩ := (SimpleGraph.mem_interedges_iff _).1 he
      rw [Finset.mem_compl, hmem] at h2
      rw [hmem] at h1
      rw [SimpleGraph.boxProd_adj] at h3
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [SimpleGraph.pathGraph_adj] at h3
        exact ⟨by omega, by omega, h4⟩
      · rw [h4] at h1
        omega
    calc #((squareGrid n).interedges A Aᶜ) ≤ #(univ : Finset (Fin n)) := by
          refine Finset.card_le_card_of_injOn (fun e => e.1.2) (fun _ _ => Finset.mem_univ _) ?_
          intro e he e' he' h
          obtain ⟨a1, a2, a3⟩ := h1 e he
          obtain ⟨b1, b2, b3⟩ := h1 e' he'
          have h : e.1.2 = e'.1.2 := h
          refine Prod.ext (Prod.ext (Fin.ext (by omega)) h)
            (Prod.ext (Fin.ext (by omega)) ?_)
          rw [← a3, ← b3, h]
      _ = n := by simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have h3 : (n : ℝ) ≤ 3 * k := by exact_mod_cast (by omega : n ≤ 3 * k)
  refine ((isLeast_edgeExpansion (by simp; nlinarith) (squareGrid n)).2
    ⟨A, Finset.card_pos.1 (by rw [hcard]; positivity), ?_, rfl⟩).trans ?_
  · rw [hcard, Fintype.card_prod, Fintype.card_fin, ← mul_assoc]
    exact Nat.mul_le_mul_right n (by omega)
  · have h4 : (#((squareGrid n).interedges A Aᶜ) : ℝ) ≤ n := by exact_mod_cast hedges
    rw [hcard, Nat.cast_mul, div_le_div_iff₀ (by positivity) hn0]
    convert (mul_le_mul_of_nonneg_right h4 hn0.le).trans ?_
    nlinarith

theorem edgeExpansion_nonneg (G : SimpleGraph V) : 0 ≤ edgeExpansion G := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨A, -, -, rfl⟩
  positivity

/-- The edge expansion of the `n × n` grid tends to `0`
(J. Matoušek, *Lectures on Discrete Geometry*, Section 15.5). -/
theorem tendsto_edgeExpansion_grid :
    Tendsto (fun n => edgeExpansion (squareGrid n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat 3)
    (Eventually.of_forall fun _ => edgeExpansion_nonneg _)
    (eventually_atTop.2 ⟨2, fun _ hn => edgeExpansion_grid_le hn⟩)

end TopComb.Expanders
