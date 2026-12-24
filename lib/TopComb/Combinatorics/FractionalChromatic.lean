module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The fractional chromatic number

A graph homomorphism from `G` to the Kneser graph `KG(n, k)` (`SimpleGraph.kneserGraph (Fin n) k`)
gives every vertex `k` of `n` colours, with disjoint sets of colours at adjacent vertices. The
fractional chromatic number `χ_f(G)` (`TopComb.fractionalChromaticNumber G`) is the infimum of the
quotients `n / k` over all such homomorphisms with `k ≥ 1`.

* `homKneserEquiv`: homomorphisms `G → KG(n, k)` are the families of `n` independent sets that cover
  every vertex exactly `k` times; `nonempty_hom_kneserGraph_iff`: it is enough to cover every vertex
  at least `k` times.
* `IsFractionalColoring`, `fractionalWeight`: fractional colourings of a finite graph, weights on
  the independent sets with total weight at least `1` at every vertex.
  `fractionalChromaticNumber_eq_sInf_weight`: `χ_f(G)` is the infimum of the weights of the
  fractional colourings.
* `exists_rat_isFractionalColoring`: the infimum is attained by a fractional colouring with rational
  values. Hence `χ_f(G) = n / k` for some homomorphism `G → KG(n, k)`
  (`exists_hom_kneserGraph_eq`), and `χ_f(G)` is rational.
* `fractionalChromaticNumber_le_of_hom`, `fractionalChromaticNumber_le_of_colorable`,
  `cliqueNum_le_fractionalChromaticNumber`, `card_le_indepNum_mul_fractionalChromaticNumber`:
  `χ_f` is monotone under homomorphisms, `ω(G) ≤ χ_f(G) ≤ χ(G)` and `|V| ≤ α(G) χ_f(G)`.
* `indepNum_mul_fractionalChromaticNumber_of_transitive`: `α(G) χ_f(G) = |V|` for a
  vertex-transitive graph; `fractionalChromaticNumber_kneserGraph`: `χ_f(KG(n, k)) = n / k` for
  `n ≥ 2k`.

The condition `n ≥ 2k` is not part of the definition. It holds as soon as `G` has an edge
(`two_mul_le_of_hom_kneserGraph`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 17.2.2, pp. 298–300.
* C. Godsil, G. Royle, *Algebraic Graph Theory*, Springer, 2001, Chapter 7.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph

namespace TopComb

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n k : ℕ}

/-! ### Homomorphisms to Kneser graphs and covers by independent sets -/

/-- Homomorphisms `G → KG(n, k)` correspond to the families of `n` independent sets of `G` that
cover every vertex exactly `k` times: the `i`-th set consists of the vertices whose set of colours
contains `i`. -/
def homKneserEquiv (G : SimpleGraph V) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (G →g kneserGraph (Fin n) k) ≃
      {I : Fin n → Set V // (∀ i, G.IsIndepSet (I i)) ∧ ∀ v, {i | v ∈ I i}.ncard = k} where
  toFun φ := ⟨fun i => {v | i ∈ (φ v).1}, fun _ _ hv _ hw _ h =>
      Finset.disjoint_left.1 (φ.map_rel h).2 hv hw, fun v => by
        rw [show {i | v ∈ {v | i ∈ (φ v).1}} = ((φ v).1 : Set (Fin n)) from rfl,
          Set.ncard_coe_finset, (φ v).2]⟩
  invFun I := ⟨fun v => ⟨(Set.toFinite {i | v ∈ I.1 i}).toFinset, by
      rw [← Set.ncard_eq_toFinset_card, I.2.2]⟩, fun {v w} h =>
      (kneserGraph_adj_iff_disjoint hk _ _).2 <| Finset.disjoint_left.2 fun i hv hw =>
        I.2.1 i (by simpa using hv) (by simpa using hw) h.ne h⟩
  left_inv φ := by ext v; simp
  right_inv I := by ext i; simp

/-- A vertex `v` lies in the `i`-th independent set of `φ` if and only if `i ∈ φ v`. -/
@[simp] theorem homKneserEquiv_apply (hk : 1 ≤ k) (φ : G →g kneserGraph (Fin n) k) (i : Fin n) :
    (homKneserEquiv G n hk φ).1 i = {v | i ∈ (φ v).1} := rfl

/-- A finite family of independent sets, indexed by a set with `n` elements, that covers every
vertex at least `k` times gives a homomorphism to `KG(n, k)`. -/
theorem nonempty_hom_kneserGraph_of_cover {ι : Type*} [Finite ι] (hn : Nat.card ι = n) (hk : 1 ≤ k)
    {I : ι → Set V} (hI : ∀ i, G.IsIndepSet (I i)) (hc : ∀ v, k ≤ {i | v ∈ I i}.ncard) :
    Nonempty (G →g kneserGraph (Fin n) k) := by
  classical
  let e : ι ≃ Fin n := Finite.equivFinOfCardEq hn
  have h (v : V) : ∃ s : Finset ι, (∀ i ∈ s, v ∈ I i) ∧ s.card = k := by
    have := hc v
    rw [Set.ncard_eq_toFinset_card] at this
    obtain ⟨s, hs, hsk⟩ := exists_subset_card_eq this
    exact ⟨s, fun i hi => by simpa using hs hi, hsk⟩
  choose s hs hsk using h
  refine ⟨⟨fun v => ⟨(s v).map e.toEmbedding, by simp [hsk]⟩, fun {v w} h => ?_⟩⟩
  rw [kneserGraph_adj_iff_disjoint hk, disjoint_map, Finset.disjoint_left]
  exact fun i hv hw => hI i (hs v i hv) (hs w i hw) h.ne h

/-- There is a homomorphism `G → KG(n, k)` if and only if `n` independent sets of `G` cover every
vertex at least `k` times. -/
theorem nonempty_hom_kneserGraph_iff (hk : 1 ≤ k) : Nonempty (G →g kneserGraph (Fin n) k) ↔
    ∃ I : Fin n → Set V, (∀ i, G.IsIndepSet (I i)) ∧ ∀ v, k ≤ {i | v ∈ I i}.ncard := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨_, (homKneserEquiv G n hk φ).2.1, fun v => ((homKneserEquiv G n hk φ).2.2 v).ge⟩
  · rintro ⟨I, hI, hc⟩
    exact nonempty_hom_kneserGraph_of_cover (by simp) hk hI hc

/-- If a graph with an edge has a homomorphism to `KG(n, k)`, then `n ≥ 2k`. -/
theorem two_mul_le_of_hom_kneserGraph (φ : G →g kneserGraph (Fin n) k) {v w : V}
    (h : G.Adj v w) : 2 * k ≤ n := by
  by_contra hn
  have h0 : kneserGraph (Fin n) k = ⊥ := kneserGraph_eq_bot_of_card_lt_two_mul (by simpa using hn)
  exact (iff_of_eq (congrArg (fun K => K.Adj (φ v) (φ w)) h0)).1 (φ.map_rel h)

/-- A colouring with `n` colours is a homomorphism to `KG(n, 1)`. -/
theorem nonempty_hom_kneserGraph_one_iff :
    Nonempty (G →g kneserGraph (Fin n) 1) ↔ G.Colorable n :=
  ⟨fun ⟨φ⟩ => ⟨(kneserGraphOneIsoTop (Fin n)).toHom.comp φ⟩,
    fun ⟨c⟩ => ⟨(kneserGraphOneIsoTop (Fin n)).symm.toHom.comp c⟩⟩

/-! ### The fractional chromatic number -/

/-- The quotients `n / k` for the homomorphisms `G → KG(n, k)` with `k ≥ 1`. -/
def kneserRatios (G : SimpleGraph V) : Set ℝ :=
  {x | ∃ n k : ℕ, 1 ≤ k ∧ Nonempty (G →g kneserGraph (Fin n) k) ∧ x = n / k}

/-- The **fractional chromatic number** `χ_f(G)`: the infimum of `n / k` over all homomorphisms
`G → KG(n, k)`, `k ≥ 1`. If there are none, which happens only for infinite chromatic number, the
value is `0`. -/
def fractionalChromaticNumber (G : SimpleGraph V) : ℝ := sInf (kneserRatios G)

/-- The ratios `n / k` are bounded below by `0`. -/
theorem bddBelow_kneserRatios (G : SimpleGraph V) : BddBelow (kneserRatios G) :=
  ⟨0, by rintro _ ⟨n, k, -, -, rfl⟩; positivity⟩

/-- The fractional chromatic number is nonnegative. -/
theorem fractionalChromaticNumber_nonneg (G : SimpleGraph V) : 0 ≤ fractionalChromaticNumber G :=
  Real.sInf_nonneg <| by rintro _ ⟨n, k, -, -, rfl⟩; positivity

/-- `χ_f(G) ≤ n / k` for a homomorphism `G → KG(n, k)`. -/
theorem fractionalChromaticNumber_le (hk : 1 ≤ k) (φ : G →g kneserGraph (Fin n) k) :
    fractionalChromaticNumber G ≤ n / k :=
  csInf_le (bddBelow_kneserRatios G) ⟨n, k, hk, ⟨φ⟩, rfl⟩

/-- `χ_f(G) ≤ n` for a graph with a colouring by `n` colours. -/
theorem fractionalChromaticNumber_le_of_colorable (h : G.Colorable n) :
    fractionalChromaticNumber G ≤ n := by
  obtain ⟨φ⟩ := nonempty_hom_kneserGraph_one_iff.2 h
  simpa using fractionalChromaticNumber_le le_rfl φ

/-- A graph with a colouring by finitely many colours has a homomorphism to a Kneser graph. -/
theorem kneserRatios_nonempty (h : G.Colorable n) : (kneserRatios G).Nonempty :=
  ⟨_, n, 1, le_rfl, nonempty_hom_kneserGraph_one_iff.2 h, rfl⟩

/-- A finite graph has a homomorphism to a Kneser graph. -/
theorem kneserRatios_nonempty_of_finite [Finite V] (G : SimpleGraph V) :
    (kneserRatios G).Nonempty :=
  have := Fintype.ofFinite V
  kneserRatios_nonempty G.colorable_of_fintype

/-- The fractional chromatic number is monotone under homomorphisms to graphs with finite chromatic
number. -/
theorem fractionalChromaticNumber_le_of_hom (φ : G →g H) (h : H.Colorable n) :
    fractionalChromaticNumber G ≤ fractionalChromaticNumber H :=
  csInf_le_csInf (bddBelow_kneserRatios G) (kneserRatios_nonempty h) <| by
    rintro _ ⟨n, k, hk, ⟨ψ⟩, rfl⟩
    exact ⟨n, k, hk, ⟨ψ.comp φ⟩, rfl⟩

/-- Isomorphic graphs have the same fractional chromatic number. -/
theorem fractionalChromaticNumber_congr (e : G ≃g H) :
    fractionalChromaticNumber G = fractionalChromaticNumber H := by
  unfold fractionalChromaticNumber
  congr 1
  ext x
  exact ⟨fun ⟨n, k, hk, ⟨φ⟩, hx⟩ => ⟨n, k, hk, ⟨φ.comp e.symm.toHom⟩, hx⟩,
    fun ⟨n, k, hk, ⟨φ⟩, hx⟩ => ⟨n, k, hk, ⟨φ.comp e.toHom⟩, hx⟩⟩

/-- For a graph with an edge, the infimum may be taken over the pairs with `n ≥ 2k`. -/
theorem fractionalChromaticNumber_eq_sInf_two_mul_le (h : G ≠ ⊥) :
    fractionalChromaticNumber G = sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ k ∧ 2 * k ≤ n ∧
      Nonempty (G →g kneserGraph (Fin n) k) ∧ x = n / k} := by
  obtain ⟨v, w, hvw⟩ := ne_bot_iff_exists_adj.1 h
  unfold fractionalChromaticNumber kneserRatios
  congr 1
  ext x
  exact ⟨fun ⟨n, k, hk, hφ, hx⟩ => ⟨n, k, hk, two_mul_le_of_hom_kneserGraph hφ.some hvw, hφ, hx⟩,
    fun ⟨n, k, hk, _, hφ, hx⟩ => ⟨n, k, hk, hφ, hx⟩⟩

/-- `χ_f(G)` is the infimum of `n / k` over the families of `n` independent sets that cover every
vertex at least `k` times. -/
theorem fractionalChromaticNumber_eq_sInf_cover (G : SimpleGraph V) :
    fractionalChromaticNumber G = sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ k ∧ (∃ I : Fin n → Set V,
      (∀ i, G.IsIndepSet (I i)) ∧ ∀ v, k ≤ {i | v ∈ I i}.ncard) ∧ x = n / k} := by
  unfold fractionalChromaticNumber kneserRatios
  congr 1
  ext x
  exact exists₂_congr fun n k => and_congr_right fun hk =>
    and_congr_left fun _ => nonempty_hom_kneserGraph_iff hk

/-! ### Fractional colourings -/

/-- The finite independent sets of a graph. -/
abbrev IndepSets (G : SimpleGraph V) : Type _ := {I : Finset V // G.IsIndepSet (I : Set V)}

section Finite

variable [Fintype V]

instance (G : SimpleGraph V) : Fintype (IndepSets G) := Fintype.ofFinite _

open scoped Classical in
/-- A **fractional colouring** of a finite graph: nonnegative weights on the independent sets such
that at every vertex the sum of the weights of the sets that contain it is at least `1`. -/
structure IsFractionalColoring (G : SimpleGraph V) (f : IndepSets G → ℝ) : Prop where
  nonneg : ∀ I, 0 ≤ f I
  one_le : ∀ v, 1 ≤ ∑ I with v ∈ I.1, f I

/-- The weight of a fractional colouring: the sum of its values. -/
def fractionalWeight (f : IndepSets G → ℝ) : ℝ := ∑ I, f I

/-- The weight of a fractional colouring is nonnegative. -/
theorem IsFractionalColoring.weight_nonneg {f : IndepSets G → ℝ} (hf : IsFractionalColoring G f) :
    0 ≤ fractionalWeight f := sum_nonneg fun I _ => hf.nonneg I

open scoped Classical in
/-- Double counting: for `s ⊆ V` the numbers `|I ∩ s| f(I)` have sum at least `|s|`. -/
theorem IsFractionalColoring.card_le_sum {f : IndepSets G → ℝ} (hf : IsFractionalColoring G f)
    (s : Finset V) : (s.card : ℝ) ≤ ∑ I : IndepSets G, (I.1 ∩ s).card * f I := by
  calc (s.card : ℝ) = ∑ v ∈ s, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ s, ∑ I with v ∈ I.1, f I := sum_le_sum fun v _ => hf.one_le v
    _ = ∑ v ∈ s, ∑ I : IndepSets G, if v ∈ I.1 then f I else 0 :=
      sum_congr rfl fun v _ => sum_filter _ _
    _ = ∑ I : IndepSets G, ∑ v ∈ s, if v ∈ I.1 then f I else 0 := sum_comm
    _ = ∑ I : IndepSets G, (I.1 ∩ s).card * f I := sum_congr rfl fun I _ => by
      rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_comm]

open scoped Classical in
/-- A family of `n` independent sets that covers every vertex at least `k` times gives a fractional
colouring of weight `n / k`: the value at `I` is the number of times that `I` occurs, divided by
`k`. -/
theorem exists_isFractionalColoring_of_cover (hk : 1 ≤ k) {I : Fin n → Set V}
    (hI : ∀ i, G.IsIndepSet (I i)) (hc : ∀ v, k ≤ {i | v ∈ I i}.ncard) :
    ∃ f : IndepSets G → ℝ, IsFractionalColoring G f ∧ fractionalWeight f = n / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let J (i : Fin n) : IndepSets G := ⟨(I i).toFinset, by simpa using hI i⟩
  refine ⟨fun S => (univ.filter fun i => J i = S).card / k,
    ⟨fun _ => by positivity, fun v => ?_⟩, ?_⟩
  · rw [← sum_div, le_div_iff₀ hk', one_mul, ← Nat.cast_sum]
    have h : (univ.filter fun i => v ∈ I i).card =
        ∑ S : IndepSets G with v ∈ S.1, (univ.filter fun i => J i = S).card := by
      rw [card_eq_sum_card_fiberwise (f := J) (t := univ.filter fun S : IndepSets G => v ∈ S.1)
        fun i hi => by simpa [J] using hi]
      refine sum_congr rfl fun S hS => congrArg card ?_
      ext i
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp] at hS ⊢
      rintro rfl
      simpa [J] using hS
    rw [← h]
    have := hc v
    rw [Set.ncard_eq_toFinset_card'] at this
    exact_mod_cast this.trans_eq (congrArg card (by ext; simp))
  · rw [fractionalWeight, ← sum_div, ← Nat.cast_sum,
      ← card_eq_sum_card_fiberwise (f := J) (t := univ) fun _ _ => mem_univ _, card_univ,
      Fintype.card_fin]

open scoped Classical in
/-- Multiplicities `g(I)` of independent sets that cover every vertex at least `k` times give a
homomorphism to `KG(n, k)`, where `n` is the sum of the multiplicities. -/
theorem nonempty_hom_kneserGraph_of_multiplicity (hk : 1 ≤ k) (g : IndepSets G → ℕ)
    (hg : ∀ v, k ≤ ∑ I with v ∈ I.1, g I) :
    Nonempty (G →g kneserGraph (Fin (∑ I, g I)) k) := by
  refine nonempty_hom_kneserGraph_of_cover (ι := Σ I : IndepSets G, Fin (g I)) (by simp) hk
    (I := fun i => (i.1.1 : Set V)) (fun i => i.1.2) fun v => (hg v).trans_eq ?_
  rw [Set.ncard_eq_toFinset_card']
  have : ({i | v ∈ (i.1.1 : Set V)} : Set (Σ I : IndepSets G, Fin (g I))).toFinset =
      (univ.filter fun I : IndepSets G => v ∈ I.1).sigma fun _ => univ := by ext; simp
  rw [this, card_sigma]
  simp

/-- A fractional colouring of weight `w` bounds the fractional chromatic number, `χ_f(G) ≤ w`. -/
theorem IsFractionalColoring.fractionalChromaticNumber_le {f : IndepSets G → ℝ}
    (hf : IsFractionalColoring G f) : fractionalChromaticNumber G ≤ fractionalWeight f := by
  classical
  -- round `k f` up to an integer, for large `k`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt ((Fintype.card (IndepSets G) : ℝ) / ε)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  obtain ⟨φ⟩ := nonempty_hom_kneserGraph_of_multiplicity (G := G) hk1 (fun I => ⌈k * f I⌉₊)
    fun v => by
      have : (k : ℝ) ≤ ∑ I : IndepSets G with v ∈ I.1, (⌈k * f I⌉₊ : ℝ) :=
        calc (k : ℝ) ≤ k * ∑ I : IndepSets G with v ∈ I.1, f I :=
              le_mul_of_one_le_right hk0.le (hf.one_le v)
          _ = ∑ I : IndepSets G with v ∈ I.1, k * f I := mul_sum _ _ _
          _ ≤ _ := sum_le_sum fun I _ => Nat.le_ceil _
      exact_mod_cast this
  refine (TopComb.fractionalChromaticNumber_le hk1 φ).trans ?_
  rw [div_le_iff₀ hk0, Nat.cast_sum]
  calc ∑ I : IndepSets G, (⌈k * f I⌉₊ : ℝ) ≤ ∑ I : IndepSets G, (k * f I + 1) :=
        sum_le_sum fun I _ => (Nat.ceil_lt_add_one (mul_nonneg hk0.le (hf.nonneg I))).le
    _ = k * fractionalWeight f + Fintype.card (IndepSets G) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, card_univ]; rfl
    _ ≤ (fractionalWeight f + ε) * k := by
        have := (div_lt_iff₀ hε).1 hk
        nlinarith

/-- The fractional chromatic number of a finite graph is the infimum of the weights of its
fractional colourings. -/
theorem fractionalChromaticNumber_eq_sInf_weight (G : SimpleGraph V) :
    fractionalChromaticNumber G =
      sInf {x | ∃ f : IndepSets G → ℝ, IsFractionalColoring G f ∧ fractionalWeight f = x} := by
  have hsub : kneserRatios G ⊆
      {x | ∃ f : IndepSets G → ℝ, IsFractionalColoring G f ∧ fractionalWeight f = x} := by
    rintro _ ⟨n, k, hk, hφ, rfl⟩
    obtain ⟨I, hI, hc⟩ := (nonempty_hom_kneserGraph_iff hk).1 hφ
    exact exists_isFractionalColoring_of_cover hk hI hc
  refine le_antisymm (le_csInf ((kneserRatios_nonempty_of_finite G).mono hsub) ?_)
    (csInf_le_csInf ⟨0, ?_⟩ (kneserRatios_nonempty_of_finite G) hsub)
  · rintro _ ⟨f, hf, rfl⟩
    exact hf.fractionalChromaticNumber_le
  · rintro _ ⟨f, hf, rfl⟩
    exact hf.weight_nonneg

/-- To bound `χ_f(G)` from below it is enough to bound the weights of the fractional colourings. -/
theorem le_fractionalChromaticNumber {x : ℝ}
    (h : ∀ f : IndepSets G → ℝ, IsFractionalColoring G f → x ≤ fractionalWeight f) :
    x ≤ fractionalChromaticNumber G := by
  refine le_csInf (kneserRatios_nonempty_of_finite G) ?_
  rintro _ ⟨n, k, hk, hφ, rfl⟩
  obtain ⟨I, hI, hc⟩ := (nonempty_hom_kneserGraph_iff hk).1 hφ
  obtain ⟨f, hf, hw⟩ := exists_isFractionalColoring_of_cover hk hI hc
  exact hw ▸ h f hf

/-! ### Bounds -/

/-- `|V| ≤ α(G) χ_f(G)`. -/
theorem card_le_indepNum_mul_fractionalChromaticNumber (G : SimpleGraph V) :
    (Fintype.card V : ℝ) ≤ G.indepNum * fractionalChromaticNumber G := by
  classical
  have key (f : IndepSets G → ℝ) (hf : IsFractionalColoring G f) :
      (Fintype.card V : ℝ) ≤ G.indepNum * fractionalWeight f := by
    rw [fractionalWeight, mul_sum]
    refine (hf.card_le_sum univ).trans (sum_le_sum fun I _ => ?_)
    rw [inter_univ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast I.2.card_le_indepNum) (hf.nonneg I)
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · simp
  have hα : (0 : ℝ) < G.indepNum := by
    have : ({v} : Finset V).card ≤ G.indepNum := IsIndepSet.card_le_indepNum (by simp)
    exact_mod_cast (by simpa using this : 1 ≤ G.indepNum)
  rw [mul_comm, ← div_le_iff₀ hα]
  exact le_fractionalChromaticNumber fun f hf => by
    rw [div_le_iff₀ hα, mul_comm]; exact key f hf

/-- A clique with `m` vertices gives `m ≤ χ_f(G)`. -/
theorem card_le_fractionalChromaticNumber_of_isClique {s : Finset V} (hs : G.IsClique (s : Set V)) :
    (s.card : ℝ) ≤ fractionalChromaticNumber G := by
  classical
  refine le_fractionalChromaticNumber fun f hf => (hf.card_le_sum s).trans <|
    sum_le_sum fun I _ => ?_
  refine mul_le_of_le_one_left (hf.nonneg I) ?_
  have : (I.1 ∩ s).card ≤ 1 := card_le_one.2 fun a ha b hb => by
    by_contra hab
    rw [mem_inter] at ha hb
    exact I.2 ha.1 hb.1 hab (hs ha.2 hb.2 hab)
  exact_mod_cast this

/-- `ω(G) ≤ χ_f(G)`. -/
theorem cliqueNum_le_fractionalChromaticNumber (G : SimpleGraph V) :
    (G.cliqueNum : ℝ) ≤ fractionalChromaticNumber G := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  exact card_le_fractionalChromaticNumber_of_isClique hs.isClique

/-- `χ_f(K_n) = n`. -/
theorem fractionalChromaticNumber_top (n : ℕ) :
    fractionalChromaticNumber (⊤ : SimpleGraph (Fin n)) = n :=
  le_antisymm (fractionalChromaticNumber_le_of_colorable (by
      simpa using (⊤ : SimpleGraph (Fin n)).colorable_of_fintype))
    (by
      have h : (⊤ : SimpleGraph (Fin n)).IsClique ((univ : Finset (Fin n)) : Set (Fin n)) :=
        fun _ _ _ _ h => h
      simpa using card_le_fractionalChromaticNumber_of_isClique h)

/-- For a vertex-transitive graph, `α(G) χ_f(G) = |V|`: the translates of a largest independent set
cover all vertices equally often. -/
theorem indepNum_mul_fractionalChromaticNumber_of_transitive
    (hG : ∀ v w : V, ∃ e : G ≃g G, e v = w) :
    G.indepNum * fractionalChromaticNumber G = Fintype.card V := by
  classical
  refine le_antisymm ?_ (card_le_indepNum_mul_fractionalChromaticNumber G)
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · simp
  have : Finite (G ≃g G) := DFunLike.finite _
  have := Fintype.ofFinite (G ≃g G)
  -- every vertex is covered by `k` of the sets `e⁻¹(s)`
  let c (v : V) : ℕ := (univ.filter fun e : G ≃g G => e v ∈ s).card
  have hconst (v : V) : c v = c v₀ := by
    obtain ⟨e₀, he₀⟩ := hG v₀ v
    refine card_bij' (fun e _ => e₀.trans e) (fun e _ => e₀.symm.trans e) ?_ ?_ ?_ ?_
    · intro e he
      simpa [he₀] using he
    · intro e he
      simpa [← he₀] using he
    · intro e _; ext x; simp
    · intro e _; ext x; simp
  have hsum : Fintype.card V * c v₀ = Fintype.card (G ≃g G) * G.indepNum := by
    calc Fintype.card V * c v₀ = ∑ v, c v := by simp [hconst]
      _ = ∑ v, ∑ e : G ≃g G, if e v ∈ s then 1 else 0 :=
        sum_congr rfl fun v _ => card_filter _ _
      _ = ∑ e : G ≃g G, ∑ v, if e v ∈ s then 1 else 0 := sum_comm
      _ = ∑ e : G ≃g G, G.indepNum := sum_congr rfl fun e _ => by
        rw [← card_filter, ← hs.card_eq]
        exact card_bij (fun v _ => e v) (by simp) (fun _ _ _ _ h => e.injective h)
          fun w hw => ⟨e.symm w, by simpa using hw, by simp⟩
      _ = Fintype.card (G ≃g G) * G.indepNum := by simp
  have hα : 1 ≤ G.indepNum := by
    have : ({v₀} : Finset V).card ≤ G.indepNum := IsIndepSet.card_le_indepNum (by simp)
    simpa using this
  have hA : 0 < Fintype.card (G ≃g G) := Fintype.card_pos_iff.2 ⟨Iso.refl⟩
  have hc : 1 ≤ c v₀ := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hsum
    exact absurd hsum.symm (by positivity)
  obtain ⟨φ⟩ := nonempty_hom_kneserGraph_of_cover (G := G) (ι := G ≃g G) (k := c v₀) rfl hc
    (I := fun e => {v | e v ∈ s}) (fun e v hv w hw hvw h =>
      hs.isIndepSet hv hw (e.injective.ne hvw) (e.map_rel_iff.2 h)) fun v => by
      rw [Set.ncard_eq_toFinset_card', ← hconst v]
      exact (congrArg card (by ext; simp)).le
  have hle := TopComb.fractionalChromaticNumber_le hc φ
  have hc' : (0 : ℝ) < c v₀ := by exact_mod_cast hc
  have hsum' : (Fintype.card V : ℝ) * c v₀ = Fintype.card (G ≃g G) * G.indepNum := by
    exact_mod_cast hsum
  rw [Nat.card_eq_fintype_card] at hle
  calc (G.indepNum : ℝ) * fractionalChromaticNumber G
      ≤ G.indepNum * (Fintype.card (G ≃g G) / c v₀) :=
        mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    _ = Fintype.card V := by
        rw [← mul_div_assoc, div_eq_iff hc'.ne', hsum']; ring

/-! ### Optimal fractional colourings with rational values -/

/-- Real numbers can be approximated by a `ℚ`-linear map with rational values: given a finite set
`F`, `ε > 0` and a linearly independent set `s` over `ℚ` with `1 ∈ s`, there is a `ℚ`-linear
`ψ : ℝ → ℚ` with `ψ 1 = 1` that moves the elements of `F` by less than `ε` and decreases the
elements of `s` other than `1`. -/
theorem exists_ratLinearMap_near {s : Set ℝ} (hs : LinearIndepOn ℚ id s) (h1 : (1 : ℝ) ∈ s)
    (F : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ →ₗ[ℚ] ℚ, ψ 1 = 1 ∧ (∀ x ∈ F, |(ψ x : ℝ) - x| < ε) ∧ ∀ x ∈ s, x ≠ 1 → (ψ x : ℝ) < x := by
  classical
  let b := Module.Basis.extend hs
  have hb (i) : b i = (i : ℝ) := Module.Basis.extend_apply_self hs i
  have hsub : s ⊆ hs.extend (Set.subset_univ s) := hs.subset_extend _
  set C : ℝ := ∑ x ∈ F, (b.repr x).sum fun _ c => |(c : ℝ)|
  have hC (x) (hx : x ∈ F) : ((b.repr x).sum fun _ c => |(c : ℝ)|) ≤ C :=
    single_le_sum (f := fun x => (b.repr x).sum fun _ c => |(c : ℝ)|)
      (fun x _ => sum_nonneg fun _ _ => abs_nonneg _) hx
  have hC0 : 0 ≤ C := sum_nonneg fun x _ => sum_nonneg fun _ _ => abs_nonneg _
  have hδ : 0 < ε / (C + 1) := by positivity
  have hq (i : ℝ) : ∃ q : ℚ, i - ε / (C + 1) < q ∧ (q : ℝ) < i := exists_rat_btwn (by linarith)
  choose q hq1 hq2 using hq
  let p (i : hs.extend (Set.subset_univ s)) : ℚ := if (i : ℝ) = 1 then 1 else q i
  have hp (i) : |(p i : ℝ) - i| ≤ ε / (C + 1) := by
    by_cases hi : (i : ℝ) = 1
    · simp [p, hi, hδ.le]
    · rw [abs_le]
      simp only [p, hi, ite_false]
      constructor <;> linarith [hq1 i, hq2 i]
  have hψ (i : ℝ) (hi : i ∈ s) : b.constr ℚ p i = p ⟨i, hsub hi⟩ := by
    conv_lhs => rw [show i = b ⟨i, hsub hi⟩ from (hb ⟨i, hsub hi⟩).symm]
    exact b.constr_basis ℚ p _
  refine ⟨b.constr ℚ p, ?_, fun x hx => ?_, fun x hx hx1 => ?_⟩
  · rw [hψ 1 h1]
    simp [p]
  · have e1 : x = (b.repr x).sum fun i c => (c : ℝ) * i := by
      conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
      exact Finsupp.sum_congr fun i _ => by rw [hb, Rat.smul_def]
    have e2 : (b.constr ℚ p x : ℝ) = (b.repr x).sum fun i c => (c : ℝ) * p i := by
      rw [b.constr_apply, Finsupp.sum, Finsupp.sum, Rat.cast_sum]
      simp
    have e3 : (b.constr ℚ p x : ℝ) - x = (b.repr x).sum fun i c => (c : ℝ) * (p i - i) := by
      simp only [Finsupp.sum, mul_sub, sum_sub_distrib]
      exact congrArg₂ _ e2 e1
    rw [e3]
    calc |(b.repr x).sum fun i c => (c : ℝ) * (p i - i)|
        ≤ (b.repr x).sum fun i c => |(c : ℝ)| * (ε / (C + 1)) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hp i) (abs_nonneg _)
      _ = ((b.repr x).sum fun _ c => |(c : ℝ)|) * (ε / (C + 1)) := by
          simp only [Finsupp.sum, sum_mul]
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_right (hC x hx) hδ.le
      _ < ε := by
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
          nlinarith
  · rw [hψ x hx]
    simpa [p, hx1] using hq2 x

/-- Finitely many positive numbers have a positive lower bound. -/
private theorem exists_pos_forall_le {ι : Type*} [Finite ι] (g : ι → ℝ) :
    ∃ ε > 0, ∀ i, 0 < g i → ε ≤ g i := by
  classical
  have := Fintype.ofFinite ι
  let T : Finset ℝ := insert 1 ((univ.image g).filter (0 < ·))
  have hT : T.Nonempty := insert_nonempty _ _
  refine ⟨T.min' hT, ?_, fun i hi => T.min'_le _ (by simp [T, hi])⟩
  have := T.min'_mem hT
  rw [mem_insert, mem_filter] at this
  rcases this with h | h
  · rw [h]; exact one_pos
  · exact h.2

/-- The weights of the fractional colourings have a minimum. -/
theorem exists_isFractionalColoring_weight_eq (G : SimpleGraph V) :
    ∃ f : IndepSets G → ℝ, IsFractionalColoring G f ∧
      fractionalWeight f = fractionalChromaticNumber G := by
  classical
  have hne : {x | ∃ f : IndepSets G → ℝ, IsFractionalColoring G f ∧
      fractionalWeight f = x}.Nonempty := by
    obtain ⟨x, n, k, hk, hφ, rfl⟩ := kneserRatios_nonempty_of_finite G
    obtain ⟨I, hI, hc⟩ := (nonempty_hom_kneserGraph_iff hk).1 hφ
    exact ⟨_, exists_isFractionalColoring_of_cover hk hI hc⟩
  obtain ⟨x, f₀, hf₀, -⟩ := hne
  have hcont : Continuous (fractionalWeight : (IndepSets G → ℝ) → ℝ) :=
    continuous_finsetSum _ fun I _ => continuous_apply I
  let K : Set (IndepSets G → ℝ) :=
    {f | IsFractionalColoring G f} ∩ Set.Icc 0 fun _ => fractionalWeight f₀
  have hK : IsCompact K := by
    refine isCompact_Icc.inter_left ?_
    have : {f : IndepSets G → ℝ | IsFractionalColoring G f} =
        (⋂ I, {f | 0 ≤ f I}) ∩ ⋂ v, {f | 1 ≤ ∑ I with v ∈ I.1, f I} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [this]
    exact (isClosed_iInter fun I => isClosed_le continuous_const (continuous_apply I)).inter
      (isClosed_iInter fun v => isClosed_le continuous_const
        (continuous_finsetSum _ fun I _ => continuous_apply I))
  have hmem (f : IndepSets G → ℝ) (hf : IsFractionalColoring G f)
      (hw : fractionalWeight f ≤ fractionalWeight f₀) : f ∈ K :=
    ⟨hf, fun I => hf.nonneg I, fun I =>
      (single_le_sum (fun J _ => hf.nonneg J) (mem_univ I)).trans hw⟩
  obtain ⟨f, hfK, hmin⟩ := hK.exists_isMinOn ⟨f₀, hmem f₀ hf₀ le_rfl⟩ hcont.continuousOn
  refine ⟨f, hfK.1, le_antisymm (le_fractionalChromaticNumber fun g hg => ?_)
    hfK.1.fractionalChromaticNumber_le⟩
  rcases le_total (fractionalWeight g) (fractionalWeight f₀) with h | h
  · exact hmin (hmem g hg h)
  · exact (hmin (hmem f₀ hf₀ le_rfl)).trans h

/-- **The infimum of the weights is attained by a fractional colouring with rational values.** -/
theorem exists_rat_isFractionalColoring (G : SimpleGraph V) :
    ∃ g : IndepSets G → ℚ, IsFractionalColoring G (fun I => (g I : ℝ)) ∧
      fractionalWeight (fun I => (g I : ℝ)) = fractionalChromaticNumber G := by
  classical
  obtain ⟨f, hf, hw⟩ := exists_isFractionalColoring_weight_eq G
  set w := fractionalWeight f with hwdef
  -- a `ℚ`-linear map `ψ` close to the identity turns `f` into a rational fractional colouring
  obtain ⟨ε, hε, hεf⟩ := exists_pos_forall_le (Sum.elim f fun v => ∑ I with v ∈ I.1, f I - 1)
  let F : Finset ℝ := univ.image (Sum.elim f fun v => ∑ I with v ∈ I.1, f I)
  have key (ψ : ℝ →ₗ[ℚ] ℚ) (h1 : ψ 1 = 1) (hψ : ∀ x ∈ F, |(ψ x : ℝ) - x| < ε) :
      IsFractionalColoring G (fun I => (ψ (f I) : ℝ)) ∧
        fractionalWeight (fun I => (ψ (f I) : ℝ)) = ψ w := by
    refine ⟨⟨fun I => ?_, fun v => ?_⟩, ?_⟩
    · rcases (hf.nonneg I).eq_or_lt with h | h
      · rw [← h, map_zero, Rat.cast_zero]
      · have h2 := abs_lt.1 (hψ (f I) (mem_image.2 ⟨.inl I, mem_univ _, rfl⟩))
        have h3 : ε ≤ f I := hεf (.inl I) h
        linarith
    · rw [← Rat.cast_sum, ← map_sum]
      rcases (hf.one_le v).eq_or_lt with h | h
      · rw [← h, h1, Rat.cast_one]
      · have h2 := abs_lt.1 (hψ _ (mem_image.2 ⟨.inr v, mem_univ _, rfl⟩))
        have h3 : ε ≤ ∑ I with v ∈ I.1, f I - 1 := hεf (.inr v) (sub_pos.2 h)
        simp only [Sum.elim_inr] at h2
        linarith
    · rw [fractionalWeight, ← Rat.cast_sum, ← map_sum]
      rfl
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = w
  · obtain ⟨q, hq⟩ := hrat
    have hs : LinearIndepOn ℚ id ({1} : Set ℝ) := LinearIndepOn.singleton one_ne_zero
    obtain ⟨ψ, h1, hψ, -⟩ := exists_ratLinearMap_near hs rfl F hε
    obtain ⟨hg, hgw⟩ := key ψ h1 hψ
    refine ⟨_, hg, hgw.trans ?_⟩
    have : ψ w = q := by
      rw [← hq, show (q : ℝ) = q • (1 : ℝ) by rw [Rat.smul_def, mul_one], map_smul, h1,
        smul_eq_mul, mul_one]
    rw [this, hq, hw]
  · exfalso
    have hs : LinearIndepOn ℚ id ({1, w} : Set ℝ) := by
      have hne : (1 : ℝ) ≠ w := fun h => hrat ⟨1, by simpa using h⟩
      rw [LinearIndepOn.pair_iff _ hne]
      intro a c hac
      simp only [id_eq, Rat.smul_def, mul_one] at hac
      have hc : c = 0 := by
        by_contra hc
        have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
        refine hrat ⟨-a / c, ?_⟩
        push_cast
        rw [div_eq_iff hc']
        linarith
      subst hc
      simpa using hac
    obtain ⟨ψ, h1, hψ, hlt⟩ := exists_ratLinearMap_near hs (by simp) F hε
    obtain ⟨hg, hgw⟩ := key ψ h1 hψ
    have h2 := hg.fractionalChromaticNumber_le
    rw [hgw, ← hw] at h2
    exact absurd (hlt w (by simp) fun h => hrat ⟨1, by simpa using h.symm⟩) (not_lt.2 h2)

/-- The infimum in the definition of `χ_f(G)` is a minimum: `χ_f(G) = n / k` for some homomorphism
`G → KG(n, k)` with `k ≥ 1`. -/
theorem exists_hom_kneserGraph_eq (G : SimpleGraph V) : ∃ n k : ℕ, 1 ≤ k ∧
    Nonempty (G →g kneserGraph (Fin n) k) ∧ fractionalChromaticNumber G = n / k := by
  classical
  obtain ⟨g, hg, hw⟩ := exists_rat_isFractionalColoring G
  -- `k` is a common denominator
  let k : ℕ := ∏ I, (g I).den
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (prod_ne_zero_iff.2 fun I _ => (g I).den_nz)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm (I : IndepSets G) : ∃ m : ℕ, (m : ℝ) = k * g I := by
    obtain ⟨c, hc⟩ : (g I).den ∣ k := dvd_prod_of_mem _ (mem_univ I)
    have h0 : 0 ≤ g I := by exact_mod_cast hg.nonneg I
    refine ⟨c * (g I).num.toNat, ?_⟩
    have h1 : (((g I).num.toNat : ℤ) : ℚ) = (g I).num := by
      rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 h0)]
    have h2 : ((c * (g I).num.toNat : ℕ) : ℚ) = k * g I := by
      have h3 := Rat.den_mul_eq_num (g I)
      rw [hc]
      push_cast at h1 ⊢
      rw [h1, ← h3]
      ring
    exact_mod_cast h2
  choose m hm using hm
  refine ⟨∑ I, m I, k, hk, nonempty_hom_kneserGraph_of_multiplicity hk m fun v => ?_, ?_⟩
  · have : (k : ℝ) ≤ ∑ I : IndepSets G with v ∈ I.1, (m I : ℝ) := by
      simp only [hm]
      rw [← mul_sum]
      exact le_mul_of_one_le_right hk'.le (hg.one_le v)
    exact_mod_cast this
  · rw [← hw, eq_div_iff hk'.ne', Nat.cast_sum]
    simp only [hm]
    rw [← mul_sum, mul_comm]
    rfl

end Finite

/-- **The fractional chromatic number of the Kneser graphs**: `χ_f(KG(n, k)) = n / k` for
`n ≥ 2k ≥ 2`. The lower bound is the Erdős–Ko–Rado theorem. -/
theorem fractionalChromaticNumber_kneserGraph (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    fractionalChromaticNumber (kneserGraph (Fin n) k) = n / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine le_antisymm (fractionalChromaticNumber_le hk Hom.id) ?_
  have h := card_le_indepNum_mul_fractionalChromaticNumber (kneserGraph (Fin n) k)
  rw [indepNum_kneserGraph hk (by simpa using hn), Fintype.card_finset_len, Fintype.card_fin] at h
  have hc : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
  have hc' : (0 : ℝ) < (n - 1).choose (k - 1) := by exact_mod_cast hc
  have e : n * (n - 1).choose (k - 1) = n.choose k * k := by
    have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hk] at this
  have e' : (n : ℝ) * (n - 1).choose (k - 1) = n.choose k * k := by exact_mod_cast e
  rw [div_le_iff₀ hk']
  refine le_of_mul_le_mul_right ?_ hc'
  rw [e']
  nlinarith

end TopComb
