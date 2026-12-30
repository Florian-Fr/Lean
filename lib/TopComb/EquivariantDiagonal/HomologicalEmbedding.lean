module

public import TopComb.EquivariantDiagonal.IntersectionNumber
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Algebra.Module.ZMod

/-!
# Homological ℤ/2-embeddings of simplicial complexes

Let `K` be a simplicial complex and `M` a manifold of dimension `2k`. A homological `ℤ/2`-embedding
of `K` in `M` is a chain map `a` from the simplicial chains of `K` to the singular chains of `M`,
with coefficients in `ℤ/2`, with the following properties
(`TopComb.EquivariantDiagonal.IsHomologicalEmbedding`).

* For every vertex `v` the chain `a(v)` consists of an odd number of points.
* If `σ` and `τ` are disjoint faces with `dim σ + dim τ < 2k`, then the supports of `a(σ)` and
  `a(τ)` are disjoint.
* If `σ` and `τ` are disjoint faces of dimension `k`, then the intersection number of `a(σ)` and
  `a(τ)` is zero.

An equivariant diagonal cocycle `f₀, …, f_{2k}` of `M` can be evaluated on the products
`a(σ) × a(τ)`. The result is a family of functions `TopComb.EquivariantDiagonal.pairValue f a` on
pairs of faces. It is a cocycle in the sense that the sum of the values on the boundary cells of
`σ × τ` is the sum of the values on `σ × τ` and `τ × σ` (`pairValue_boundary`). It is zero on all
pairs of disjoint faces (`pairValue_disjoint`), and it has the value one on every pair `(v, v)`
(`pairValue_vertex`).
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.InvolutionDegree

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

variable {M V : Type} [TopologicalSpace M] [DecidableEq V]

/-- **A homological `ℤ/2`-embedding** of a simplicial complex `K` in a manifold `M` of dimension
`2k`. The chain map is given by the images `a q s` of the faces `s` with `q + 1` vertices; the
values of `a` on other pairs `(q, s)` are not used. -/
structure IsHomologicalEmbedding (K : PreAbstractSimplicialComplex V) (k : ℕ)
    (a : ∀ q, Finset V → Chain M q) : Prop where
  /-- The map `a` commutes with the boundary. -/
  bd_eq : ∀ q, ∀ s ∈ K.faces, s.card = q + 2 → bd M q (a (q + 1) s) = ∑ x ∈ s, a q (s.erase x)
  /-- The image of a vertex consists of an odd number of points. -/
  augm_eq : ∀ v, {v} ∈ K.faces → augm (a 0 {v}) = 1
  /-- Disjoint faces with `dim s + dim t < 2k` have images with disjoint supports. -/
  disjoint : ∀ p q, ∀ s ∈ K.faces, ∀ t ∈ K.faces, s.card = p + 1 → t.card = q + 1 → Disjoint s t →
    p + q < 2 * k → Disjoint (chainSupport (a p s)) (chainSupport (a q t))
  /-- Disjoint faces of dimension `k` have images with intersection number zero. -/
  intersection : ∀ s ∈ K.faces, ∀ t ∈ K.faces, s.card = k + 1 → t.card = k + 1 → Disjoint s t →
    intersectionNumber (a k s) (a k t) = 0

/-- An equivariant diagonal cocycle of a manifold of dimension `m`: a relative equivariant cocycle
of the pair `(M × M, (M × M) ∖ Δ)` whose component of degree `m` is the chosen cocycle of the
diagonal, and whose component of degree zero has the value one on every point of the diagonal. -/
structure IsEquivDiagonal (m : ℕ) (f : ∀ q, Cochain (M × M) q) : Prop where
  equiv : IsEquivCocycle (swapMap M) (offDiag M) m f
  top_eq : f m = diagonalCocycle M m
  vertex : ∀ x : M, f 0 (pt (x, x)) = 1

/-- The value of an equivariant cocycle on the square of a chain of degree zero is the sum of the
coefficients of the chain, if it has the value one on every point of the diagonal. -/
theorem ev_cross_self {m : ℕ} {f : ∀ q, Cochain (M × M) q}
    (hf : IsEquivCocycle (swapMap M) (offDiag M) m f) (hv : ∀ x : M, f 0 (pt (x, x)) = 1)
    (c : Chain M 0) : ev (f 0) (cross (rfl : 0 + 0 = 0) c c) = augm c := by
  have hs : ∀ x y : Chain M 0, ev (f 0) (cross (rfl : 0 + 0 = 0) x y) =
      ev (f 0) (cross (rfl : 0 + 0 = 0) y x) := fun x y ↦ by
    have h1 := congrArg (fun φ ↦ ev φ (cross (rfl : 0 + 0 = 0) x y)) hf.bot
    simp only [ev_add, ev_zero] at h1
    rw [ev_pull_swap_cross (f 0) rfl rfl] at h1
    exact SmithComplex.eq_of_add_eq_zero h1
  let Q : Chain M 0 →+ ZMod 2 :=
    { toFun := fun x ↦ ev (f 0) (cross (rfl : 0 + 0 = 0) x x)
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun x y ↦ by
        simp only [map_add, LinearMap.add_apply]
        rw [hs y x]
        have h2 := CharTwo.add_self_eq_zero (ev (f 0) (cross (rfl : 0 + 0 = 0) x y))
        linear_combination h2 }
  have h3 : AddMonoidHom.toZModLinearMap 2 Q = augm := by
    refine TauCeti.singularChains_linearMap_ext fun σ ↦ ?_
    obtain ⟨x, rfl⟩ : ∃ x : M, σ = pt x :=
      ⟨TopCat.toSSetObj₀Equiv σ, (Equiv.symm_apply_apply _ _).symm⟩
    refine Eq.trans (b := ev (f 0) (cross (rfl : 0 + 0 = 0) (simplexChain (pt x))
      (simplexChain (pt x)))) rfl ?_
    rw [cross_pt, ev_simplexChain, hv]
    exact (ev_simplexChain (fun _ : Simp M 0 ↦ (1 : ZMod 2)) (pt x)).symm
  exact LinearMap.congr_fun h3 c

/-- The component of the highest degree of an equivariant cocycle is symmetric on cycles. -/
theorem ev_cross_comm {m k : ℕ} {f : ∀ q, Cochain (M × M) q} (hm : k + 1 + (k + 1) = m)
    (hf : IsEquivCocycle (swapMap M) (offDiag M) m f) {x y : Chain M (k + 1)}
    (hx : bd M k x = 0) (hy : bd M k y = 0) :
    ev (f m) (cross hm x y) = ev (f m) (cross hm y x) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨k + 1 + k, by omega⟩
  have h1 : ev (cobd n (f n)) (cross hm x y) = 0 := by
    rw [← ev_bd, bd_cross hm x y, hx, hy, map_zero, map_zero, LinearMap.zero_apply, add_zero,
      map_zero]
  rw [hf.step n (Nat.lt_succ_self n), ev_add, ev_pull_swap_cross (f (n + 1)) hm hm] at h1
  exact SmithComplex.eq_of_add_eq_zero h1

/-- The value of an equivariant cochain on the product of the images of two faces, where the degree
of the chains is given by the number of vertices. It is zero if one of the faces is empty. -/
def pairValue (f : ∀ q, Cochain (M × M) q) (a : ∀ q, Finset V → Chain M q) (s t : Finset V) :
    ZMod 2 :=
  if s.Nonempty ∧ t.Nonempty then
    ev (f (s.card - 1 + (t.card - 1))) (cross rfl (a (s.card - 1) s) (a (t.card - 1) t))
  else 0

variable {f : ∀ q, Cochain (M × M) q} {a : ∀ q, Finset V → Chain M q} {p q n k : ℕ}
  {s t : Finset V}

omit [DecidableEq V] in
theorem pairValue_empty_left : pairValue f a ∅ t = 0 := by simp [pairValue]

omit [DecidableEq V] in
theorem pairValue_empty_right : pairValue f a s ∅ = 0 := by simp [pairValue]

omit [DecidableEq V] in
theorem pairValue_eq (hs : s.card = p + 1) (ht : t.card = q + 1) (h : p + q = n) :
    pairValue f a s t = ev (f n) (cross h (a p s) (a q t)) := by
  obtain rfl : p = s.card - 1 := by omega
  obtain rfl : q = t.card - 1 := by omega
  subst h
  rw [pairValue, ite_eq_left]
  exact ⟨Finset.card_pos.1 (by omega), Finset.card_pos.1 (by omega)⟩

variable {K : PreAbstractSimplicialComplex V}

/-- The values of an equivariant diagonal cocycle on pairs of disjoint faces are zero. -/
theorem pairValue_disjoint (hf : IsEquivDiagonal (k + k) f) (ha : IsHomologicalEmbedding K k a)
    (hK : ∀ s ∈ K.faces, s.card ≤ k + 1) (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (h : Disjoint s t) : pairValue f a s t = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, s.card = p + 1 := ⟨s.card - 1, by
    have := Finset.card_pos.2 (K.isRelLowerSet_faces hs).1
    omega⟩
  obtain ⟨q, hq⟩ : ∃ q, t.card = q + 1 := ⟨t.card - 1, by
    have := Finset.card_pos.2 (K.isRelLowerSet_faces ht).1
    omega⟩
  have h1 := hK s hs
  have h2 := hK t ht
  rw [pairValue_eq hp hq rfl]
  by_cases h3 : p + q < 2 * k
  · exact ev_cross_eq_zero (hf.equiv.van _ (by omega)) rfl
      (ha.disjoint p q s hs t ht hp hq h h3)
  · obtain rfl : p = k := by omega
    obtain rfl : q = p := by omega
    rw [hf.top_eq]
    exact ha.intersection s hs t ht hp hq h

theorem sum_pairValue_left (ha : IsHomologicalEmbedding K k a) (hs : s ∈ K.faces)
    (hc : s.card = p + 1 + 1) (ht : t.card = q + 1) (h : p + q = n) :
    ∑ x ∈ s, pairValue f a (s.erase x) t = ev (f n) (cross h (bd M p (a (p + 1) s)) (a q t)) := by
  rw [ha.bd_eq p s hs hc, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun x hx ↦ pairValue_eq ?_ ht h
  rw [Finset.card_erase_of_mem hx, hc]
  rfl

theorem sum_pairValue_right (ha : IsHomologicalEmbedding K k a) (ht : t ∈ K.faces)
    (hs : s.card = p + 1) (hc : t.card = q + 1 + 1) (h : p + q = n) :
    ∑ y ∈ t, pairValue f a s (t.erase y) = ev (f n) (cross h (a p s) (bd M q (a (q + 1) t))) := by
  rw [ha.bd_eq q t ht hc, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x hx ↦ pairValue_eq hs ?_ h
  rw [Finset.card_erase_of_mem hx, hc]
  rfl

/-- **The cocycle property**: the sum of the values on the cells in the boundary of `s × t` is the
sum of the values on `s × t` and `t × s`. -/
theorem pairValue_boundary {m : ℕ} (hf : IsEquivCocycle (swapMap M) (offDiag M) m f)
    (ha : IsHomologicalEmbedding K k a) (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (h : s.card + t.card ≤ m + 2) :
    ∑ x ∈ s, pairValue f a (s.erase x) t + ∑ y ∈ t, pairValue f a s (t.erase y) =
      pairValue f a s t + pairValue f a t s := by
  have key : ∀ (r p q : ℕ) (hr : p + q = r + 1), r < m → ∀ (c : Chain M p) (c' : Chain M q),
      ev (f r) (bd (M × M) r (cross hr c c')) =
        ev (f (r + 1)) (cross hr c c') + ev (f (r + 1)) (cross (by omega) c' c) := by
    intro r p q hr hm c c'
    rw [ev_bd, hf.step r hm, ev_add, ev_pull_swap_cross (f (r + 1)) hr (by omega)]
  have h1 := Finset.card_pos.2 (K.isRelLowerSet_faces hs).1
  have h2 := Finset.card_pos.2 (K.isRelLowerSet_faces ht).1
  have h0 : ∀ {u w : Finset V}, u.card = 1 → ∑ x ∈ u, pairValue f a (u.erase x) w = 0 := by
    intro u w hu
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hu
    rw [Finset.sum_singleton, Finset.erase_singleton, pairValue_empty_left]
  have h0' : ∀ {u w : Finset V}, u.card = 1 → ∑ x ∈ u, pairValue f a w (u.erase x) = 0 := by
    intro u w hu
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hu
    rw [Finset.sum_singleton, Finset.erase_singleton, pairValue_empty_right]
  obtain ⟨p, hp⟩ : ∃ p, s.card = p + 1 := ⟨s.card - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, t.card = q + 1 := ⟨t.card - 1, by omega⟩
  rcases p with _ | p <;> rcases q with _ | q
  · rw [h0 hp, h0' hq, pairValue_eq hp hq (n := 0) rfl, pairValue_eq hq hp (n := 0) rfl, zero_add]
    have h3 := congrArg (fun φ ↦ ev φ (cross (rfl : 0 + 0 = 0) (a 0 s) (a 0 t))) hf.bot
    simp only [ev_add, ev_zero] at h3
    rw [ev_pull_swap_cross (f 0) rfl rfl] at h3
    exact h3.symm
  · rw [h0 hp, sum_pairValue_right ha ht hp hq (n := q) (by omega), zero_add,
      ← bd_cross_zero_left (by omega), key q 0 (q + 1) (by omega) (by omega),
      pairValue_eq hp hq (n := q + 1) (by omega), pairValue_eq hq hp (n := q + 1) (by omega)]
  · rw [h0' hq, sum_pairValue_left ha hs hp hq (n := p) (by omega), add_zero,
      ← bd_cross_zero_right (by omega), key p (p + 1) 0 (by omega) (by omega),
      pairValue_eq hp hq (n := p + 1) (by omega), pairValue_eq hq hp (n := p + 1) (by omega)]
  · rw [sum_pairValue_left ha hs hp hq (n := p + 1 + q) (by omega),
      sum_pairValue_right ha ht hp hq (n := p + 1 + q) (by omega), ← map_add,
      ← bd_cross (by omega), key (p + 1 + q) (p + 1) (q + 1) (by omega) (by omega),
      pairValue_eq hp hq (n := p + 1 + q + 1) (by omega),
      pairValue_eq hq hp (n := p + 1 + q + 1) (by omega)]

/-- The value of an equivariant diagonal cocycle on the square of the image of a vertex is one. -/
theorem pairValue_vertex {m : ℕ} (hf : IsEquivDiagonal m f) (ha : IsHomologicalEmbedding K k a)
    {v : V} (hv : {v} ∈ K.faces) : pairValue f a {v} {v} = 1 := by
  rw [pairValue_eq (p := 0) (q := 0) (n := 0) (Finset.card_singleton v) (Finset.card_singleton v)
    rfl, ev_cross_self hf.equiv hf.vertex, ha.augm_eq v hv]

end TopComb.EquivariantDiagonal
