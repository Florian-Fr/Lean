module

public import TopComb.DenseRips.LpJung
public import TopComb.Simplicial.VertexComponents
import Mathlib.Tactic.Linarith

/-!
# Rips thresholds in the coordinate spaces

The dimension-dependent power bound together with coordinatewise rounding
gives the scales in Theorem 3 of arXiv:2406.08664. In the sup norm these
thresholds are sharp because the complex below them has isolated vertices.
-/

@[expose] public section
noncomputable section

open TopComb.Nerve TopComb.VertexComponents
open scoped ENNReal

namespace TopComb.DenseRips

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}

/-- The density of the integer lattice at a finite exponent (Lemma 24). -/
theorem covers_grid (hp : p ≠ ∞) (n : ℕ) :
    Covers (grid p n) ((n : ℝ) ^ (1 / p.toReal) / 2) := by
  intro x
  obtain ⟨y, hy, hd⟩ := grid_round p n x
  refine ⟨y, hy, (coordinate_dist hp (by norm_num) hd).trans_eq ?_⟩
  simp only [one_div]
  ring

/-- The density of the integer lattice in the sup norm. -/
theorem covers_top (n : ℕ) [NeZero n] : Covers (grid ∞ n) (1 / 2) := by
  intro x
  obtain ⟨y, hy, hd⟩ := grid_round ∞ n x
  refine ⟨y, hy, ?_⟩
  rw [PiLp.dist_eq_iSup]
  exact ciSup_le hd

/-- The scale rₚ,ₙ of (2) in Wang and Zhou. -/
def lpScale (p : ℝ) (n : ℕ) := (n : ℝ) ^ (1 / p) / (2 * (1 - lpBound p n))

theorem threshold_le_lpScale (hp : p ≠ ∞) (n : ℕ) :
    (n : ℝ) ^ (1 / p.toReal) / 2 / (1 - jung (Space p n)) ≤ lpScale p.toReal n := by
  unfold lpScale
  rw [← div_div]
  exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr (lpBound_lt_one hp n))
    (sub_le_sub_left (jung_lp hp n) _)

/-- **Theorem 3 of arXiv:2406.08664**, all finite exponents 1 ≤ p < ∞. -/
theorem grid_finite_p (hp : p ≠ ∞) (n : ℕ) (r : ℝ) :
    (lpScale p.toReal n < r → ContractibleSpace (Poly (vietorisRipsLt (grid p n) r))) ∧
    (lpScale p.toReal n ≤ r → ContractibleSpace (Poly (vietorisRipsLe (grid p n) r))) :=
  ⟨fun hr => open_contractible (covers_grid hp n) ((threshold_le_lpScale hp n).trans_lt hr),
   fun hr => closed_contractible (covers_grid hp n) (grid_locallyFinite p n)
     ((threshold_le_lpScale hp n).trans hr)⟩

/-- On the integer lattice all distinct sites have distance at least one. -/
theorem grid_separated (x y : grid p n) (h : dist x y < 1) : x = y := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  have hi := (PiLp.dist_apply_le x.val y.val i).trans_lt h
  obtain ⟨k, hk⟩ := x.property i
  obtain ⟨j, hj⟩ := y.property i
  rw [Real.dist_eq, hk, hj, ← Int.cast_sub, ← Int.cast_abs] at hi
  have hz : |k - j| < 1 := by exact_mod_cast hi
  rw [hk, hj, sub_eq_zero.mp (Int.abs_lt_one_iff.mp hz)]

theorem grid_nontrivial (p : ℝ≥0∞) (n : ℕ) [NeZero n] : Nontrivial (grid p n) := by
  let a : grid p n := ⟨WithLp.toLp p (fun _ => 0), fun _ => ⟨0, by simp⟩⟩
  let b : grid p n := ⟨WithLp.toLp p (fun _ => 1), fun _ => ⟨1, by simp⟩⟩
  refine ⟨a, b, fun he => ?_⟩
  exact zero_ne_one (congrArg (fun x : grid p n => x.val 0) he : (0 : ℝ) = 1)

/-- A complex whose only faces are vertices cannot be contractible
if it has at least two vertices. -/
theorem no_edges {V : Type*} [Nontrivial V] (K : AbstractSimplicialComplex V)
    (h : ∀ s ∈ K, ∀ x ∈ s, ∀ y ∈ s, x = y) :
    ¬ContractibleSpace (Poly K.toPreAbstractSimplicialComplex) := by
  classical
  intro hc
  have := (realizationHomeomorph K).contractibleSpace
  obtain ⟨x, y, hne⟩ := exists_pair_ne V
  have he := component_of_joined K (PathConnectedSpace.joined (K.vertex x) (K.vertex y))
  rw [component_on_star K (vertex_mem_star K x), component_on_star K (vertex_mem_star K y)] at he
  let f : Components K → V :=
    Quot.lift id (fun a b hab => h _ hab a (by simp) b (by simp))
  exact hne (congrArg f he)

theorem open_necessary [NeZero n] {r : ℝ}
    (hc : ContractibleSpace (Poly (vietorisRipsLt (grid p n) r))) : 1 < r := by
  obtain ⟨z⟩ := (inferInstance : Nonempty (Poly (vietorisRipsLt (grid p n) r)))
  obtain ⟨y, hy⟩ := z.2.1
  have hr : 0 < r := by simpa using z.2.2 y hy y hy
  have := grid_nontrivial p n
  by_contra! h
  exact no_edges (vietorisRipsLtComplex (grid p n) hr)
    (fun _ hs x hx y hy => grid_separated x y ((hs.2 x hx y hy).trans_le h)) hc

theorem closed_necessary [NeZero n] {r : ℝ}
    (hc : ContractibleSpace (Poly (vietorisRipsLe (grid p n) r))) : 1 ≤ r := by
  obtain ⟨z⟩ := (inferInstance : Nonempty (Poly (vietorisRipsLe (grid p n) r)))
  obtain ⟨y, hy⟩ := z.2.1
  have hr : 0 ≤ r := by simpa using z.2.2 y hy y hy
  have := grid_nontrivial p n
  by_contra! h
  exact no_edges (vietorisRipsLeComplex (grid p n) hr)
    (fun _ hs x hx y hy => grid_separated x y ((hs.2 x hx y hy).trans_lt h)) hc

/-- **Theorem 3 of arXiv:2406.08664**, exact sup-norm thresholds. -/
theorem grid_top (n : ℕ) [NeZero n] (r : ℝ) :
    (ContractibleSpace (Poly (vietorisRipsLt (grid ∞ n) r)) ↔ 1 < r) ∧
    (ContractibleSpace (Poly (vietorisRipsLe (grid ∞ n) r)) ↔ 1 ≤ r) := by
  have he : (1 / 2 : ℝ) / (1 - jung (Space ∞ n)) = 1 := by rw [jung_top]; norm_num
  exact ⟨⟨open_necessary, fun hr => open_contractible (covers_top n) (he.trans_lt hr)⟩,
    ⟨closed_necessary, fun hr =>
      closed_contractible (covers_top n) (grid_locallyFinite ∞ n) (he.trans_le hr)⟩⟩

end TopComb.DenseRips
