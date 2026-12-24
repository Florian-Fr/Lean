module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import TopComb.Kneser.AlmostBounds
public import TopComb.Kneser.Box

/-!
# Chromatic numbers of hypergraphs and the Kneser hypergraphs

For a hypergraph `H` (Mathlib's `Hypergraph`), a colouring of the vertices is proper if no hyperedge
is monochromatic. `hypergraphChromaticNumber H` is the least number of colours of a proper
colouring, in `ℕ∞`. The Kneser hypergraph `kneserHypergraph n k r` has the `k`-subsets of `[n]` as
vertices and the sets of `r` pairwise disjoint `k`-subsets as hyperedges.

* `hypergraphVertexColorable_finsetHypergraph_iff`: for a set of finite hyperedges on a finite type
  this is `TopComb.HypergraphColorable`, the notion of `TopComb.Kneser.Box`.
* `hypergraphVertexColorable_kneserHypergraph_iff`: the proper colourings of `KG^r(n, k)` with `m`
  colours are those of `TopComb.FamilyColorable`, the notion used in `TopComb.Kneser`.
* `hypergraphChromaticNumber_kneserHypergraph`: **the Alon–Frankl–Lovász theorem**,
  `χ(KG^r(n, k)) = ⌈(n - rk + r) / (r - 1)⌉` for `r ≥ 2`, `k ≥ 1`, `n ≥ rk`, from
  `TopComb.familyChromatic_kSets`.

## References

* N. Alon, P. Frankl, L. Lovász, *The chromatic number of Kneser hypergraphs*, Trans. Amer. Math.
  Soc. 298 (1986), 359–370.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 17.3.6, p. 307.
-/

@[expose] public section

open Finset

namespace TopComb

open scoped Hypergraph

variable {α : Type*} {n k r m : ℕ}

/-- A hypergraph is `m`-colourable if its vertices have a colouring with `m` colours such that no
hyperedge is monochromatic: every hyperedge contains two vertices of different colours. -/
def HypergraphVertexColorable (H : Hypergraph α) (m : ℕ) : Prop :=
  ∃ c : V(H) → Fin m, ∀ e ∈ E(H), ∃ x y : V(H), x.1 ∈ e ∧ y.1 ∈ e ∧ c x ≠ c y

/-- More colours keep a hypergraph colourable. -/
theorem HypergraphVertexColorable.mono {H : Hypergraph α} {l : ℕ}
    (h : HypergraphVertexColorable H m) (hl : m ≤ l) : HypergraphVertexColorable H l := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun x => Fin.castLE hl (c x), fun e he => ?_⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := hc e he
  exact ⟨x, y, hx, hy, (Fin.castLE_injective hl).ne hxy⟩

/-- The hypergraph on a type `α` whose hyperedges are the sets of a family of finite sets. -/
def finsetHypergraph (F : Set (Finset α)) : Hypergraph α where
  vertexSet := Set.univ
  edgeSet := (fun e : Finset α => (e : Set α)) '' F
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- For a family of finite sets on a finite type, the colourings are those of
`HypergraphColorable`. -/
theorem hypergraphVertexColorable_finsetHypergraph_iff {β : Type} {F : Set (Finset β)} :
    HypergraphVertexColorable (finsetHypergraph F) m ↔ HypergraphColorable F m := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun x => c ⟨x, Set.mem_univ x⟩, fun e he => ?_⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := hc e ⟨e, he, rfl⟩
    exact ⟨x, hx, y, hy, hxy⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun x => c x.1, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hc e he
    exact ⟨⟨x, Set.mem_univ x⟩, ⟨y, Set.mem_univ y⟩, hx, hy, hxy⟩

/-- The chromatic number of a hypergraph: the least number of colours of a colouring of the vertices
without monochromatic hyperedges, and `⊤` if there is no such colouring. -/
noncomputable def hypergraphChromaticNumber (H : Hypergraph α) : ℕ∞ :=
  ⨅ m ∈ {m : ℕ | HypergraphVertexColorable H m}, (m : ℕ∞)

/-- The **Kneser hypergraph** `KG^r(n, k)`: the vertices are the `k`-subsets of `[n]`, the
hyperedges are the sets of `r` pairwise disjoint `k`-subsets. -/
def kneserHypergraph (n k r : ℕ) : Hypergraph (Finset (Fin n)) where
  vertexSet := kSets n k
  edgeSet := {e | e ⊆ kSets n k ∧ e.ncard = r ∧ e.PairwiseDisjoint id}
  subset_vertexSet_of_mem_edgeSet' _ he := he.1

/-- The vertices of `KG^r(n, k)` are the `k`-subsets of `[n]`. -/
@[simp] theorem mem_vertexSet_kneserHypergraph {S : Finset (Fin n)} :
    S ∈ V(kneserHypergraph n k r) ↔ S.card = k := Iff.rfl

/-- The hyperedges of `KG^r(n, k)` are the sets of `r` pairwise disjoint `k`-subsets. -/
theorem mem_edgeSet_kneserHypergraph {e : Set (Finset (Fin n))} : e ∈ E(kneserHypergraph n k r) ↔
    (∀ S ∈ e, S.card = k) ∧ e.ncard = r ∧ e.PairwiseDisjoint id := Iff.rfl

/-- The proper colourings of `KG^r(n, k)` with `m` colours exist if and only if the family of the
`k`-subsets is `m`-colourable in the sense of `FamilyColorable`. -/
theorem hypergraphVertexColorable_kneserHypergraph_iff (hr : 1 ≤ r) (hk : 1 ≤ k) :
    HypergraphVertexColorable (kneserHypergraph n k r) m ↔ FamilyColorable r m (kSets n k) := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun S => if h : S ∈ V(kneserHypergraph n k r) then c ⟨S, h⟩ else 0,
      fun S hS => ?_, fun σ hσ hd => ?_⟩
    · have hS' : S ∈ V(kneserHypergraph n k r) := hS
      simpa only [hS', dite_true] using (c ⟨S, hS'⟩).2
    · have hinj : Function.Injective σ := fun i j hij => by
        by_contra hne
        have h := hd i j hne
        rw [hij, disjoint_self_iff_empty] at h
        have h2 : (σ j).card = k := hσ j
        rw [h, card_empty] at h2
        omega
      obtain ⟨⟨_, hx⟩, ⟨_, hy⟩, ⟨i, rfl⟩, ⟨j, rfl⟩, hij⟩ := hc (Set.range σ)
        ⟨Set.range_subset_iff.2 hσ, by
          rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin],
          by
            rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
            exact hd i j fun h => hij (h ▸ rfl)⟩
      refine ⟨i, j, ?_⟩
      simp only [hx, hy, dite_true]
      exact fun h => hij (Fin.ext h)
  · rintro ⟨c, hc, hp⟩
    refine ⟨fun S => ⟨c S.1, hc _ S.2⟩, fun e ⟨heF, her, hed⟩ => ?_⟩
    have hfin : e.Finite := Set.finite_of_ncard_pos (by omega)
    have := hfin.to_subtype
    let φ : Fin r ≃ e := (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, her])).symm
    obtain ⟨i, j, hij⟩ := hp (fun i => (φ i).1) (fun i => heF (φ i).2) fun i j hne =>
      hed (φ i).2 (φ j).2 fun h => hne (φ.injective (Subtype.ext h))
    exact ⟨⟨_, heF (φ i).2⟩, ⟨_, heF (φ j).2⟩, (φ i).2, (φ j).2, fun h => hij (congrArg Fin.val h)⟩

/-- The quotient of two natural numbers, rounded up. -/
private theorem ceil_natCast_div (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ⌈(a : ℚ) / b⌉₊ = (a + b - 1) / b := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  refine le_antisymm (Nat.ceil_le.2 ?_) ?_
  · rw [div_le_iff₀ hb']
    have h := Nat.lt_div_mul_add (a := a + b - 1) hb
    exact_mod_cast (show a ≤ (a + b - 1) / b * b by omega)
  · rw [Nat.div_le_iff_le_mul_add_pred hb]
    have h := (div_le_iff₀ hb').1 (Nat.le_ceil ((a : ℚ) / b))
    have h' : a ≤ ⌈(a : ℚ) / b⌉₊ * b := by exact_mod_cast h
    rw [mul_comm]
    omega

/-- **The Alon–Frankl–Lovász theorem**: the chromatic number of the Kneser hypergraph `KG^r(n, k)`
is `⌈(n - rk + r) / (r - 1)⌉` for `r ≥ 2`, `k ≥ 1` and `n ≥ rk`. -/
theorem hypergraphChromaticNumber_kneserHypergraph (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * k ≤ n) :
    hypergraphChromaticNumber (kneserHypergraph n k r) =
      (⌈((n : ℚ) - r * k + r) / (r - 1)⌉₊ : ℕ) := by
  have h0 : ∅ ∉ kSets n k := by simp only [mem_kSets, card_empty]; omega
  have hval : ⌈((n : ℚ) - r * k + r) / (r - 1)⌉₊ = familyChromatic r (kSets n k) := by
    rw [familyChromatic_kSets hr hk hn]
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, n = (s + 2) * (j + 1) + d := ⟨_, (Nat.add_sub_of_le hn).symm⟩
    have e1 : (s + 2) * (j + 1) + d - (s + 2) * (j + 1 - 1) + (s + 2) - 2 =
        d + (s + 2) + (s + 1) - 1 := by
      rw [Nat.add_sub_cancel, mul_add]
      omega
    have e2 : ((((s + 2) * (j + 1) + d : ℕ) : ℚ) - ((s + 2 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) +
        ((s + 2 : ℕ) : ℚ)) / (((s + 2 : ℕ) : ℚ) - 1) =
        ((d + (s + 2) : ℕ) : ℚ) / ((s + 1 : ℕ) : ℚ) := by
      push_cast
      ring_nf
    rw [e1, e2, show s + 2 - 1 = s + 1 by omega]
    exact ceil_natCast_div _ s.succ_pos
  rw [hval]
  refine le_antisymm (iInf₂_le _ ((hypergraphVertexColorable_kneserHypergraph_iff (by omega) hk).2
    (familyColorable_familyChromatic hr h0))) (le_iInf₂ fun m hm => ?_)
  exact_mod_cast familyChromatic_le
    ((hypergraphVertexColorable_kneserHypergraph_iff (by omega) hk).1 hm)

end TopComb
