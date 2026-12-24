module

public import TopComb.Index.HomTestGraphs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

/-!
# Odd cycles are Stiefel–Whitney test graphs

Let `T` be a connected graph with an involution `γ` that flips an edge `{v, γ v}` and fixes a
vertex. For every finite graph `G` the equivariant map `Hom(T, G) → Hom(K₂, G)`,
`x ↦ (x_v, x_{γ v})`, is homotopic to a map that takes the same value at `x` and `γ x`: along a path
from the fixed vertex to `v` the maps `x ↦ (x_a, x_b)` of consecutive edges are homotopic up to the
exchange of the two coordinates, and `x ↦ (x_a, x_b)` for a fixed vertex `a` is homotopic to
`x ↦ (x_a, (x_b + x_{γ b})/2)`. By the transfer sequence the height drops:

* `ht_add_one_le_of_fixed`: `ht Hom(T, G) + 1 ≤ ht Hom(K₂, G)`.

If `T` also has an equivariant homomorphism to `K₃`, then `T` is a Stiefel–Whitney test graph with
`χ(T) = 3` (`isStiefelWhitneyTestGraph_of_fixed`). This applies to odd cycles.

* `oddCycleInvolution r`: the involution `v ↦ -v` of the cycle `C_{2r+1}` on `ℤ/(2r+1)`; it fixes
  `0` and flips the edge `{r, r+1}`.
* `ht_oddCycle_add_one_le`: `ht Hom(C_{2r+1}, G) + 1 ≤ ht Hom(K₂, G)`.
* `ht_oddCycle_completeGraph`: `ht Hom(C_{2r+1}, K_{d+3}) = d`.
* `isStiefelWhitneyTestGraph_oddCycle`: odd cycles are Stiefel–Whitney test graphs.
* `oddCycle_add_four_le_chromaticNumber`: if `Hom(C_{2r+1}, G)` is `k`-connected and `k ≥ -1`, then
  `χ(G) ≥ k + 4`.
* `isStiefelWhitneyTestGraph_evenCycle`: the same for even cycles.

## References

* E. Babson, D. N. Kozlov, *Proof of the Lovász conjecture*, Ann. of Math. 165 (2007), 965–1007.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 19.2, pp. 334–337.
-/

noncomputable section

open Finset

namespace TopComb.HomComplex

variable {V W : Type} [Fintype W]

/-! ### Graphs with a fixed vertex and a flipped edge -/

section Fixed

variable {T : SimpleGraph V} {G : SimpleGraph W}

/-- The map `Hom(T, G) → Hom(K₂, G)`, `x ↦ (x_a, x_b)`, of an edge `{a, b}` of `T`. -/
def edgeMap (G : SimpleGraph W) {a b : V} (h : T.Adj a b) :
    C(HomSp T.Adj G.Adj, HomSp (⊤ : SimpleGraph (Fin (0 + 2))).Adj G.Adj) :=
  HomSp.comap (edgeHom h)

private theorem fin_two_cases (P : Fin 2 → Fin 2 → Prop) (h01 : P 0 1) (h10 : P 1 0) {i j : Fin 2}
    (hij : i ≠ j) : P i j := by
  have h2 : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
  rcases h2 i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h01, h10]

/-- The maps of two edges `{a, b}` and `{a, c}` with a common vertex are homotopic. -/
theorem edgeMap_homotopic (G : SimpleGraph W) {a b c : V} (hb : T.Adj a b) (hc : T.Adj a c) :
    (edgeMap G hb).Homotopic (edgeMap G hc) := by
  refine HomSp.homotopic_of_joined _ _ fun x i j hij => ?_
  refine fin_two_cases (fun i j => ∀ u w,
    ((edgeMap G hb x).pt i u ≠ 0 ∨ (edgeMap G hc x).pt i u ≠ 0) →
    ((edgeMap G hb x).pt j w ≠ 0 ∨ (edgeMap G hc x).pt j w ≠ 0) → G.Adj u w) ?_ ?_ hij
  · rintro u w (hu | hu) (hw | hw)
    · exact x.rel hb hu hw
    · exact x.rel hc hu hw
    · exact x.rel hb hu hw
    · exact x.rel hc hu hw
  · rintro u w (hu | hu) (hw | hw)
    · exact x.rel hb.symm hu hw
    · exact x.rel hb.symm hu hw
    · exact x.rel hc.symm hu hw
    · exact x.rel hc.symm hu hw

/-- The exchange of the two coordinates of `Hom(K₂, G)`. -/
def swapMap (G : SimpleGraph W) : C(HomSp (⊤ : SimpleGraph (Fin (0 + 2))).Adj G.Adj,
    HomSp (⊤ : SimpleGraph (Fin (0 + 2))).Adj G.Adj) :=
  HomSp.comap (swapInvolution 0).toRelHom

/-- The exchange of the coordinates turns the map of `{a, b}` into the map of `{b, a}`. -/
theorem swapMap_comp_edgeMap (G : SimpleGraph W) {a b : V} (h : T.Adj a b) :
    (swapMap G).comp (edgeMap G h) = edgeMap G h.symm := by
  refine ContinuousMap.ext fun x => HomSp.ext (funext fun i => ?_)
  have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases h2 i with rfl | rfl
  · change x.pt (edgeHom h (Equiv.swap (0 : Fin 2) 1 0)) = x.pt b
    rw [Equiv.swap_apply_left, edgeHom_one]
  · change x.pt (edgeHom h (Equiv.swap (0 : Fin 2) 1 1)) = x.pt a
    rw [Equiv.swap_apply_right, edgeHom_zero]

/-- For a vertex `a` fixed by `γ` and a neighbour `b` of `a`, the map
`x ↦ (x_a, (x_b + x_{γ b})/2)`. -/
def midMap (G : SimpleGraph W) (γ : RelInvolution T.Adj) {a b : V} (ha : γ a = a)
    (h : T.Adj a b) : C(HomSp T.Adj G.Adj, HomSp (⊤ : SimpleGraph (Fin (0 + 2))).Adj G.Adj) where
  toFun x := HomSp.mk (fun i w => if i = 0 then x.pt a w else (x.pt b w + x.pt (γ b) w) / 2) <| by
    have h' : T.Adj a (γ b) := ha ▸ γ.map_rel h
    have hs {w : W} (hw : (x.pt b w + x.pt (γ b) w) / 2 ≠ 0) :
        x.pt b w ≠ 0 ∨ x.pt (γ b) w ≠ 0 := by
      by_contra! hc
      exact hw (by simp [hc.1, hc.2])
    refine ⟨fun i w => ?_, fun i => ?_, fun i j hij => ?_⟩
    · dsimp only
      split_ifs
      · exact x.pt_nonneg _ _
      · exact div_nonneg (add_nonneg (x.pt_nonneg _ _) (x.pt_nonneg _ _)) zero_le_two
    · dsimp only
      split_ifs
      · exact x.sum_pt a
      · rw [← sum_div, sum_add_distrib, x.sum_pt, x.sum_pt]
        norm_num
    · refine fin_two_cases (fun i j => ∀ u w,
        (if i = 0 then x.pt a u else (x.pt b u + x.pt (γ b) u) / 2) ≠ 0 →
        (if j = 0 then x.pt a w else (x.pt b w + x.pt (γ b) w) / 2) ≠ 0 → G.Adj u w) ?_ ?_ hij
      · intro u w hu hw
        simp only [ite_true, one_ne_zero, ite_false] at hu hw
        exact (hs hw).elim (fun hw => x.rel h hu hw) (fun hw => x.rel h' hu hw)
      · intro u w hu hw
        simp only [ite_true, one_ne_zero, ite_false] at hu hw
        exact (hs hu).elim (fun hu => x.rel h.symm hu hw) (fun hu => x.rel h'.symm hu hw)
  continuous_toFun := by
    refine HomSp.continuous_of_continuous_pt (continuous_pi fun i => continuous_pi fun w => ?_)
    have hc (v : V) : Continuous fun x : HomSp T.Adj G.Adj => x.pt v w :=
      (continuous_apply w).comp (HomSp.continuous_pt_apply v)
    by_cases hi : i = 0
    · simpa only [HomSp.pt_mk, hi, ite_true] using hc a
    · simp only [HomSp.pt_mk, hi, ite_false]
      exact ((hc b).add (hc (γ b))).div_const 2

/-- The first vector of `midMap` is `x_a`. -/
theorem pt_midMap_zero (γ : RelInvolution T.Adj) {a b : V} (ha : γ a = a) (h : T.Adj a b)
    (x : HomSp T.Adj G.Adj) : (midMap G γ ha h x).pt (0 : Fin 2) = x.pt a := rfl

/-- The second vector of `midMap` is `(x_b + x_{γ b})/2`. -/
theorem pt_midMap_one (γ : RelInvolution T.Adj) {a b : V} (ha : γ a = a) (h : T.Adj a b)
    (x : HomSp T.Adj G.Adj) (w : W) :
    (midMap G γ ha h x).pt (1 : Fin 2) w = (x.pt b w + x.pt (γ b) w) / 2 := rfl

/-- The map `midMap` takes the same value at `x` and at `γ x`. -/
theorem midMap_flip (γ : RelInvolution T.Adj) {a b : V} (ha : γ a = a) (h : T.Adj a b)
    (x : HomSp T.Adj G.Adj) :
    midMap G γ ha h (HomSp.comap γ.toRelHom x) = midMap G γ ha h x := by
  refine HomSp.ext (funext fun i => funext fun w => ?_)
  have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases h2 i with rfl | rfl
  · rw [pt_midMap_zero, pt_midMap_zero, HomSp.pt_comap]
    exact congrArg (fun v => x.pt v w) ha
  · rw [pt_midMap_one, pt_midMap_one, HomSp.pt_comap, HomSp.pt_comap]
    change (x.pt (γ b) w + x.pt (γ (γ b)) w) / 2 = _
    rw [γ.apply_apply, add_comm]

/-- The map of an edge at a fixed vertex is homotopic to `midMap`. -/
theorem edgeMap_homotopic_midMap (G : SimpleGraph W) (γ : RelInvolution T.Adj) {a b : V}
    (ha : γ a = a) (h : T.Adj a b) : (edgeMap G h).Homotopic (midMap G γ ha h) := by
  have h' : T.Adj a (γ b) := ha ▸ γ.map_rel h
  refine HomSp.homotopic_of_joined _ _ fun x i j hij => ?_
  have hs {w : W} (hw : (midMap G γ ha h x).pt (1 : Fin 2) w ≠ 0) :
      x.pt b w ≠ 0 ∨ x.pt (γ b) w ≠ 0 := by
    by_contra! hc
    exact hw (by rw [pt_midMap_one, hc.1, hc.2]; simp)
  refine fin_two_cases (fun i j => ∀ u w,
    ((edgeMap G h x).pt i u ≠ 0 ∨ (midMap G γ ha h x).pt i u ≠ 0) →
    ((edgeMap G h x).pt j w ≠ 0 ∨ (midMap G γ ha h x).pt j w ≠ 0) → G.Adj u w) ?_ ?_ hij
  · intro u w hu hw
    have hu' : x.pt a u ≠ 0 := hu.elim id id
    have hw' : x.pt b w ≠ 0 ∨ x.pt (γ b) w ≠ 0 := hw.elim Or.inl hs
    exact hw'.elim (fun hw => x.rel h hu' hw) (fun hw => x.rel h' hu' hw)
  · intro u w hu hw
    have hw' : x.pt a w ≠ 0 := hw.elim id id
    have hu' : x.pt b u ≠ 0 ∨ x.pt (γ b) u ≠ 0 := hu.elim Or.inl hs
    exact hu'.elim (fun hu => x.rel h.symm hu hw') (fun hu => x.rel h'.symm hu hw')

/-- **The key homotopy.** If `γ` fixes a vertex and `T` is connected, then for every edge `{a, b}`
of `T` the map `x ↦ (x_a, x_b)` from `Hom(T, G)` to `Hom(K₂, G)` is homotopic to a map that takes
the same value at `x` and at `γ x`. -/
theorem exists_invariant_homotopic (G : SimpleGraph W) (γ : RelInvolution T.Adj) (hT : T.Connected)
    {v₀ : V} (h₀ : γ v₀ = v₀) {a b : V} (h : T.Adj a b) :
    ∃ k : C(HomSp T.Adj G.Adj, HomSp (⊤ : SimpleGraph (Fin (0 + 2))).Adj G.Adj),
      (∀ x, k (HomSp.comap γ.toRelHom x) = k x) ∧ (edgeMap G h).Homotopic k := by
  obtain ⟨p⟩ := hT.preconnected v₀ a
  let S (a : V) : Prop := ∀ b (h : T.Adj a b),
    ∃ k : C(HomSp T.Adj G.Adj, HomSp (⊤ : SimpleGraph (Fin (0 + 2))).Adj G.Adj),
      (∀ x, k (HomSp.comap γ.toRelHom x) = k x) ∧ (edgeMap G h).Homotopic k
  have step {a c : V} (p : T.Walk a c) : S a → S c := by
    induction p with
    | nil => exact id
    | cons hab _ ih =>
      refine fun hS => ih fun b hb => ?_
      obtain ⟨k, hk, hhk⟩ := hS _ hab
      refine ⟨(swapMap G).comp k, fun x => congrArg (swapMap G) (hk x), ?_⟩
      refine (edgeMap_homotopic G hb hab.symm).trans ?_
      rw [← swapMap_comp_edgeMap G hab]
      exact (ContinuousMap.Homotopic.refl (swapMap G)).comp hhk
  exact step p (fun b hb => ⟨midMap G γ h₀ hb, midMap_flip γ h₀ hb,
    edgeMap_homotopic_midMap G γ h₀ hb⟩) b h

/-- The equivariant map `Hom(T, G) → Hom(K₂, G)`, `x ↦ (x_v, x_{γ v})`, of an edge flipped
by `γ`. -/
def flippedEdgeMap (G : SimpleGraph W) (γ : RelInvolution T.Adj) {v : V} (hv : T.Adj v (γ v)) :
    EquivariantMap ℤˣ (HomInv γ G.Adj) (HomInv (swapInvolution 0) G.Adj) :=
  HomInv.comapEquivariant (edgeHom hv) fun i => by
    have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases h2 i with rfl | rfl
    · change edgeHom hv (Equiv.swap (0 : Fin 2) 1 0) = _
      rw [Equiv.swap_apply_left, edgeHom_zero, edgeHom_one]
    · change edgeHom hv (Equiv.swap (0 : Fin 2) 1 1) = _
      rw [Equiv.swap_apply_right, edgeHom_zero, edgeHom_one, γ.apply_apply]

/-- **The height drops**: if `T` is connected and `γ` flips an edge and fixes a vertex, then
`ht Hom(T, G) + 1 ≤ ht Hom(K₂, G)` for every finite graph `G`. -/
theorem ht_add_one_le_of_fixed (G : SimpleGraph W) (γ : RelInvolution T.Adj) [γ.FlipsEdge]
    (hT : T.Connected) {v₀ : V} (h₀ : γ v₀ = v₀) :
    Z2.ht (HomInv γ G.Adj) + 1 ≤ Z2.ht (HomInv (swapInvolution 0) G.Adj) := by
  obtain ⟨v, hv⟩ := RelInvolution.FlipsEdge.exists_rel (γ := γ)
  obtain ⟨k, hk, hhk⟩ := exists_invariant_homotopic G γ hT h₀ hv
  refine Z2.ht_add_one_le_of_homotopic_invariant (X := HomInv γ G.Adj)
    (Y := HomInv (swapInvolution 0) G.Adj) (flippedEdgeMap G γ hv) k (fun x => ?_) hhk
  rw [HomInv.neg_one_smul]
  exact hk x

/-- If `T` is connected and `γ` flips an edge and fixes a vertex, then `T` has no colouring with two
colours. -/
theorem not_colorable_two_of_fixed (γ : RelInvolution T.Adj) [γ.FlipsEdge] (hT : T.Connected)
    {v₀ : V} (h₀ : γ v₀ = v₀) : ¬ T.Colorable 2 :=
  fun ⟨c⟩ => coloring_ne_of_flipsEdge (γ := γ) hT c v₀ (congrArg c h₀)

/-- `ht Hom(T, K_{d+2}) + 1 ≤ d` for a connected graph `T` with an involution that flips an edge and
fixes a vertex. -/
theorem ht_completeGraph_add_one_le_of_fixed (γ : RelInvolution T.Adj) [γ.FlipsEdge]
    (hT : T.Connected) {v₀ : V} (h₀ : γ v₀ = v₀) (d : ℕ) :
    Z2.ht (HomInv γ (SimpleGraph.completeGraph (Fin (d + 2))).Adj) + 1 ≤ d := by
  refine (ht_add_one_le_of_fixed _ γ hT h₀).trans_eq ?_
  have h := HomInv.ht_top_completeGraph (swapInvolution 0) d
  rwa [show 0 + d + 2 = d + 2 by omega] at h

/-- **A test graph criterion.** Let `T` be a connected graph with an involution `γ` that flips an
edge and fixes a vertex, and suppose that `T` has an equivariant homomorphism to `K₃` for some
involution of `K₃`. Then `χ(T) = 3` and `T` is a Stiefel–Whitney test graph. -/
theorem isStiefelWhitneyTestGraph_of_fixed (γ : RelInvolution T.Adj) [γ.FlipsEdge]
    (hT : T.Connected) {v₀ : V} (h₀ : γ v₀ = v₀)
    {δ : RelInvolution (⊤ : SimpleGraph (Fin (1 + 2))).Adj}
    (ψ : T →g (⊤ : SimpleGraph (Fin (1 + 2)))) (hψ : ∀ v, ψ (γ v) = δ (ψ v)) :
    T.chromaticNumber = 3 ∧ IsStiefelWhitneyTestGraph γ := by
  have hχ : T.chromaticNumber = (3 : ℕ) :=
    SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
      ⟨⟨ψ⟩, not_colorable_two_of_fixed γ hT h₀⟩
  have : δ.FlipsEdge := .of_relHom (γ := γ) ψ hψ
  refine ⟨hχ, (isStiefelWhitneyTestGraph_iff hχ).mpr fun d => le_antisymm ?_ ?_⟩
  · have h := ht_completeGraph_add_one_le_of_fixed γ hT h₀ (d + 1)
    rw [show d + 1 + 2 = 3 + d by omega] at h
    refine Z2.ht_le_iff.mpr (Z2.heightLE_iff_not_heightGE.mpr fun hc => ?_)
    have h1 : (((d + 1 : ℕ) : WithBot ℕ∞)) + 1 ≤ ((d + 1 : ℕ) : WithBot ℕ∞) :=
      (add_le_add_left hc.le_ht 1).trans h
    have h2 : d + 1 + 1 ≤ d + 1 := by exact_mod_cast h1
    omega
  · have h := HomInv.ht_top_completeGraph δ d
    rw [show 1 + d + 2 = 3 + d by omega] at h
    exact h.ge.trans (HomInv.ht_le_of_relHom_left ψ hψ)

end Fixed

/-! ### Odd cycles -/

section OddCycle

/-- The involution `v ↦ -v` of the cycle `C_{2r+1}` on `ℤ/(2r+1)`. -/
def oddCycleInvolution (r : ℕ) : RelInvolution (SimpleGraph.cycleGraph (2 * r + 1)).Adj where
  toFun v := -v
  map_rel' {a b} h := by
    rw [SimpleGraph.cycleGraph_adj'] at h ⊢
    rw [neg_sub_neg, neg_sub_neg]
    exact h.symm
  involutive := neg_neg

/-- The involution of `C_{2r+1}` is `v ↦ -v`. -/
@[simp] theorem oddCycleInvolution_apply (r : ℕ) (v : Fin (2 * r + 1)) :
    oddCycleInvolution r v = -v := rfl

private theorem val_neg_of_ne_zero {r : ℕ} {v : Fin (2 * r + 1)} (hv : v.val ≠ 0) :
    (-v).val = 2 * r + 1 - v.val := by
  rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]

/-- The adjacency of the cycle `C_{2r+1}` in terms of representatives: consecutive numbers, or the
pair `0`, `2r`. -/
theorem oddCycle_adj_iff {r : ℕ} [NeZero r] {u v : Fin (2 * r + 1)} :
    (SimpleGraph.cycleGraph (2 * r + 1)).Adj u v ↔ u.val = v.val + 1 ∨ v.val = u.val + 1 ∨
      (u.val = 0 ∧ v.val = 2 * r) ∨ (v.val = 0 ∧ u.val = 2 * r) := by
  have hr : r ≠ 0 := NeZero.ne r
  have key (a b : Fin (2 * r + 1)) :
      (a - b).val = 1 ↔ a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val = 2 * r) := by
    have ha := a.isLt
    have hb := b.isLt
    rw [Fin.val_sub]
    rcases le_or_gt b.val a.val with h | h
    · rw [show 2 * r + 1 - b.val + a.val = (a.val - b.val) + (2 * r + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [SimpleGraph.cycleGraph_adj', key, key]
  tauto

/-- The involution of `C_{2r+1}` flips the edge `{r, r+1}`. -/
instance (r : ℕ) [NeZero r] : (oddCycleInvolution r).FlipsEdge := by
  have hr : r ≠ 0 := NeZero.ne r
  refine ⟨⟨r, by omega⟩, ?_⟩
  have h := val_neg_of_ne_zero (r := r) (v := ⟨r, by omega⟩) hr
  refine oddCycle_adj_iff.mpr (Or.inr (Or.inl ?_))
  rw [oddCycleInvolution_apply, h]
  change 2 * r + 1 - r = r + 1
  omega

/-- A colouring of `C_{2r+1}` with the colours `0`, `1`, `2`: the vertex `0` has the colour `2`, the
colours of `1, …, r` alternate, and `-v` has the other one of the colours `0`, `1` of `v`. -/
def oddCycleColor (r : ℕ) (v : Fin (2 * r + 1)) : Fin (1 + 2) :=
  if v.val = 0 then 2 else if v.val ≤ r then (if v.val % 2 = 0 then 0 else 1)
    else (if (2 * r + 1 - v.val) % 2 = 0 then 1 else 0)

/-- The equivariant homomorphism `C_{2r+1} → K₃` given by `oddCycleColor`. -/
def oddCycleHom (r : ℕ) [NeZero r] :
    SimpleGraph.cycleGraph (2 * r + 1) →g (⊤ : SimpleGraph (Fin (1 + 2))) where
  toFun := oddCycleColor r
  map_rel' {u v} h := by
    have hr : r ≠ 0 := NeZero.ne r
    have hu := u.isLt
    have hv := v.isLt
    rw [oddCycle_adj_iff] at h
    change oddCycleColor r u ≠ oddCycleColor r v
    unfold oddCycleColor
    split_ifs <;> first | (exfalso; omega) | decide

/-- The colouring of `C_{2r+1}` is equivariant for the exchange of the colours `0` and `1`. -/
theorem oddCycleHom_neg (r : ℕ) [NeZero r] (v : Fin (2 * r + 1)) :
    oddCycleHom r (oddCycleInvolution r v) = swapInvolution 1 (oddCycleHom r v) := by
  change oddCycleColor r (-v) = Equiv.swap 0 1 (oddCycleColor r v)
  have hv := v.isLt
  unfold oddCycleColor
  by_cases h0 : v.val = 0
  · have : v = 0 := Fin.ext h0
    subst this
    simp only [neg_zero, Fin.val_zero, ite_true]
    decide
  · rw [val_neg_of_ne_zero h0]
    split_ifs <;> first | (exfalso; omega) | decide

variable (r : ℕ) [NeZero r]

/-- **Odd cycles are Stiefel–Whitney test graphs** with `χ(C_{2r+1}) = 3` (Babson–Kozlov). -/
theorem isStiefelWhitneyTestGraph_oddCycle :
    (SimpleGraph.cycleGraph (2 * r + 1)).chromaticNumber = 3 ∧
      IsStiefelWhitneyTestGraph (oddCycleInvolution r) :=
  isStiefelWhitneyTestGraph_of_fixed _ SimpleGraph.connected_cycleGraph_add_one (v₀ := 0)
    (neg_zero (G := Fin (2 * r + 1))) (oddCycleHom r) (oddCycleHom_neg r)

/-- **`ht Hom(C_{2r+1}, G) + 1 ≤ ht Hom(K₂, G)`** for every finite graph `G`. -/
theorem ht_oddCycle_add_one_le (G : SimpleGraph W) :
    Z2.ht (HomInv (oddCycleInvolution r) G.Adj) + 1 ≤ Z2.ht (HomInv (swapInvolution 0) G.Adj) :=
  ht_add_one_le_of_fixed G _ SimpleGraph.connected_cycleGraph_add_one (v₀ := 0)
    (neg_zero (G := Fin (2 * r + 1)))

/-- **`ht Hom(C_{2r+1}, K_{d+3}) = d`** for all `r ≥ 1` and `d ≥ 0`. -/
theorem ht_oddCycle_completeGraph (d : ℕ) :
    Z2.ht (HomInv (oddCycleInvolution r) (SimpleGraph.completeGraph (Fin (d + 3))).Adj) = d := by
  obtain ⟨hχ, h⟩ := isStiefelWhitneyTestGraph_oddCycle r
  have := (isStiefelWhitneyTestGraph_iff (c := 3) hχ).mp h d
  rwa [show 3 + d = d + 3 by omega] at this

/-- **`w₁^{n-2}(Hom(C_{2r+1}, K_n)) = 0`** for all `r ≥ 1` and `n ≥ 2` (Babson–Kozlov; Kozlov,
*Combinatorial Algebraic Topology*, Theorem 19.13). -/
theorem w₁Power_oddCycle_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    Z2.w₁Power (HomInv (oddCycleInvolution r) (SimpleGraph.completeGraph (Fin n)).Adj) (n - 2) =
      0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  by_contra hc
  have h1 := (Z2.w₁Power_ne_zero_iff.mp hc).le_ht
  have h2 := (add_le_add_left h1 1).trans (ht_completeGraph_add_one_le_of_fixed
    (oddCycleInvolution r) SimpleGraph.connected_cycleGraph_add_one (v₀ := 0)
    (neg_zero (G := Fin (2 * r + 1))) d)
  have h3 : d + 1 ≤ d := by exact_mod_cast h2
  omega

/-- **The Lovász conjecture for odd cycles** (Babson–Kozlov): if `Hom(C_{2r+1}, G)` is
`(n - 1)`-connected, then `χ(G) ≥ n + 3`. -/
theorem oddCycle_add_three_le_chromaticNumber {G : SimpleGraph W} {n : ℕ}
    (h : ConnGE (HomSp (SimpleGraph.cycleGraph (2 * r + 1)).Adj G.Adj) ((n : ℤ) - 1)) :
    ((n + 3 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  obtain ⟨hχ, hT⟩ := isStiefelWhitneyTestGraph_oddCycle r
  have := hT.add_le_chromaticNumber
    (ConnGE.heightGE (X := HomInv (oddCycleInvolution r) G.Adj) h)
  rw [hχ] at this
  exact_mod_cast this

/-- If `Hom(C_{2r+1}, G)` is `k`-connected for an integer `k ≥ -1`, then `χ(G) ≥ k + 4`. -/
theorem oddCycle_add_four_le_chromaticNumber {G : SimpleGraph W} {k : ℤ} (hk : -1 ≤ k)
    (h : ConnGE (HomSp (SimpleGraph.cycleGraph (2 * r + 1)).Adj G.Adj) k) :
    (((k + 4).toNat : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  have := oddCycle_add_three_le_chromaticNumber r (G := G) (n := (k + 1).toNat)
    (by rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel_right])
  rwa [show (k + 1).toNat + 3 = (k + 4).toNat by omega] at this

end OddCycle

/-- **Even cycles are Stiefel–Whitney test graphs**, with every involution that flips an edge. -/
theorem isStiefelWhitneyTestGraph_evenCycle {n : ℕ} (hn : Even n)
    (γ : RelInvolution (SimpleGraph.cycleGraph n).Adj) [γ.FlipsEdge] :
    IsStiefelWhitneyTestGraph γ := by
  obtain ⟨v, -⟩ := RelInvolution.FlipsEdge.exists_rel (γ := γ)
  cases n with
  | zero => exact v.elim0
  | succ n =>
    exact isStiefelWhitneyTestGraph_of_bipartite γ SimpleGraph.connected_cycleGraph_add_one
      (SimpleGraph.IsBipartite.cycleGraph_of_even hn)

end TopComb.HomComplex
