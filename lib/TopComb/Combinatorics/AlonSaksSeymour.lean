module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import TopComb.Combinatorics.BicliqueCoverings

/-!
# The chromatic number and partitions into complete bipartite graphs

N. Alon, M. Saks and P. Seymour conjectured that a graph whose edges can be partitioned into `k`
complete bipartite graphs has chromatic number at most `k + 1`. H. Huang and B. Sudakov constructed
graphs whose chromatic number is larger. The vertices of the graph are the points of `[n]^7`, and
two vertices are adjacent if the set of the coordinates in which they differ belongs to a certain
family of subsets of the seven coordinates.

* `TopComb.BicliquePartition.comparisonGraph n`: the graph on `[n]^7`;
* `TopComb.BicliquePartition.indepNum_comparisonGraph_le`: its independence number is at most `3 n`;
* `TopComb.BicliquePartition.bicliquePartitionNumber_comparisonGraph_le`: its edges can be
  partitioned into `30 n^5` complete bipartite graphs;
* `TopComb.BicliquePartition.exists_rpow_bicliquePartitionNumber_le`: the chromatic number is at
  least `c bp(G)^{6 / 5}`;
* `TopComb.BicliquePartition.exists_bicliquePartitionNumber_add_one_lt`: there is a finite graph
  with `χ(G) > bp(G) + 1`;
* `TopComb.BicliquePartition.orPower G t`: the `OR` product of `t` copies of `G`;
* `TopComb.BicliquePartition.exists_bicliqueCoverNumber_orPower_le`: for the products
  `bp_t ≤ c χ^{5 / (6 t)}`;
* `TopComb.BicliquePartition.exists_bicliqueCoverNumber_lt`: no inequality
  `bp_t(G) ≥ c χ(G)^{1 / t}` with `c > 0` holds for all graphs.

## References

* H. Huang, B. Sudakov, *A counterexample to the Alon–Saks–Seymour conjecture and related problems*,
  Combinatorica 32 (2012), 205–219, arXiv:1002.4687.
-/

@[expose] public section

namespace TopComb.BicliquePartition

open Finset

variable {V W ι : Type*}

/-! ### Independent sets and unions of graphs -/

/-- The number of vertices is at most the product of the chromatic number and the independence
number. -/
theorem card_le_chromaticNumber_mul_indepNum [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ G.chromaticNumber.toNat * G.indepNum := by
  classical
  have hfin : G.chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩
  have h1 : G.Colorable G.chromaticNumber.toNat :=
    SimpleGraph.chromaticNumber_le_iff_colorable.1 (ENat.natCast_toNat hfin).ge
  obtain ⟨c⟩ := h1
  have h2 := card_le_mul_card_image (f := c) (univ : Finset V) G.indepNum fun a _ => by
    refine SimpleGraph.IsIndepSet.card_le_indepNum fun u hu v hv _ huv => ?_
    exact c.valid huv ((mem_filter.1 hu).2.trans (mem_filter.1 hv).2.symm)
  rw [card_univ, mul_comm] at h2
  exact h2.trans (Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp)))

/-- The union of partitions of edge-disjoint graphs `H i`. -/
theorem IsBicliquePartition.sigma {κ : ι → Type*} {G : SimpleGraph V} {H : ι → SimpleGraph V}
    (hG : ∀ u v, G.Adj u v ↔ ∃ i, (H i).Adj u v)
    (hH : ∀ u v i j, (H i).Adj u v → (H j).Adj u v → i = j)
    {A B : (i : ι) → κ i → Set V} (h : ∀ i, IsBicliquePartition (H i) (A i) (B i)) :
    IsBicliquePartition G (fun p : Σ i, κ i => A p.1 p.2) fun p => B p.1 p.2 where
  disjoint p := (h p.1).disjoint p.2
  adj_iff u v := by
    rw [hG]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨k, hk⟩ := ((h i).adj_iff u v).1 hi
      exact ⟨⟨i, k⟩, hk⟩
    · rintro ⟨⟨i, k⟩, hk⟩
      exact ⟨i, ((h i).adj_iff u v).2 ⟨k, hk⟩⟩
  unique u v := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hi hj
    obtain rfl := hH u v i j (((h i).adj_iff u v).2 ⟨k, hi⟩) (((h j).adj_iff u v).2 ⟨l, hj⟩)
    rw [(h i).unique u v k l hi hj]

/-! ### The graph -/

section Graph

/-- The set `S` of H. Huang and B. Sudakov: all vectors in `{0, 1}^7` other than those that begin
with `1111` and do not end with `000` or `111`, and the two vectors `0000000` and `0000111`. -/
def IsAdmissible (r : Fin 7 → Bool) : Prop :=
  ¬ ((r 0 ∧ r 1 ∧ r 2 ∧ r 3) ∧ ¬ (r 4 = r 5 ∧ r 5 = r 6)) ∧
    ¬ ((¬ r 0 ∧ ¬ r 1 ∧ ¬ r 2 ∧ ¬ r 3) ∧ r 4 = r 5 ∧ r 5 = r 6)

instance : DecidablePred IsAdmissible := fun r => by unfold IsAdmissible; infer_instance

/-- **The graph of H. Huang and B. Sudakov** with vertex set `[n]^7`. Two vertices are adjacent if
the vector that records the coordinates in which they differ is in `S`. -/
def comparisonGraph (n : ℕ) : SimpleGraph (Fin 7 → Fin n) where
  Adj x y := IsAdmissible fun i => decide (x i ≠ y i)
  symm := ⟨fun x y h => by simpa only [ne_comm] using h⟩
  loopless := ⟨fun x h => by simp [IsAdmissible] at h⟩

variable {n : ℕ}

theorem comparisonGraph_adj {x y : Fin 7 → Fin n} :
    (comparisonGraph n).Adj x y ↔ IsAdmissible fun i => decide (x i ≠ y i) := Iff.rfl

private theorem of_not_adj {x y : Fin 7 → Fin n} (h : ¬ (comparisonGraph n).Adj x y) :
    (x 0 ≠ y 0 ∧ (x 4 = y 4 ∨ x 5 = y 5 ∨ x 6 = y 6)) ∨
      (x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 ∧
        ((x 4 = y 4 ∧ x 5 = y 5 ∧ x 6 = y 6) ∨ (x 4 ≠ y 4 ∧ x 5 ≠ y 5 ∧ x 6 ≠ y 6))) := by
  rw [comparisonGraph_adj, IsAdmissible] at h
  by_cases h0 : x 0 = y 0 <;> by_cases h1 : x 1 = y 1 <;> by_cases h2 : x 2 = y 2 <;>
    by_cases h3 : x 3 = y 3 <;> by_cases h4 : x 4 = y 4 <;> by_cases h5 : x 5 = y 5 <;>
    by_cases h6 : x 6 = y 6 <;> simp_all

/-- **Proposition 2.1 of H. Huang and B. Sudakov**, arXiv:1002.4687: the independence number of the
graph is at most `3 n`. -/
theorem indepNum_comparisonGraph_le (n : ℕ) : (comparisonGraph n).indepNum ≤ 3 * n := by
  classical
  obtain ⟨I, hI⟩ := (comparisonGraph n).exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  have hadj : ∀ x ∈ I, ∀ y ∈ I, ¬ (comparisonGraph n).Adj x y := fun x hx y hy h =>
    hI.isIndepSet hx hy h.ne h
  -- vertices with the same first coordinate differ in the last three coordinates
  have hsame : ∀ x ∈ I, ∀ y ∈ I, x 0 = y 0 → x ≠ y → x 4 ≠ y 4 ∧ x 5 ≠ y 5 ∧ x 6 ≠ y 6 := by
    intro x hx y hy h0 hne
    rcases of_not_adj (hadj x hx y hy) with h | ⟨-, h1, h2, h3, h | h⟩
    · exact absurd h0 h.1
    · refine absurd (funext fun i => ?_) hne
      fin_cases i
      exacts [h0, h1, h2, h3, h.1, h.2.1, h.2.2]
    · exact h
  by_cases h3 : ∀ a ∈ I.image fun x => x 0, #{x ∈ I | x 0 = a} ≤ 3
  · refine (card_le_mul_card_image I 3 h3).trans (Nat.mul_le_mul_left 3 ?_)
    exact (card_le_univ _).trans (by simp)
  · push Not at h3
    obtain ⟨a, -, ha⟩ := h3
    -- all vertices of `I` have the first coordinate `a`
    have hall : ∀ z ∈ I, z 0 = a := by
      intro z hz
      by_contra hza
      have h4 : ∀ x ∈ ({x ∈ I | x 0 = a} : Finset _), ∃ i : Fin 3, z (Fin.natAdd 4 i) =
          x (Fin.natAdd 4 i) := by
        intro x hx
        have hx' := mem_filter.1 hx
        rcases of_not_adj (hadj z hz x hx'.1) with ⟨-, h | h | h⟩ | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact absurd (h.1.trans hx'.2) hza
      choose! g hg using h4
      obtain ⟨x, hx, y, hy, hxy, hgxy⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
        (t := (univ : Finset (Fin 3))) (by simpa using ha) (f := g) fun x _ => mem_univ _
      have hx' := mem_filter.1 hx
      have hy' := mem_filter.1 hy
      have h5 := hsame x hx'.1 y hy'.1 (hx'.2.trans hy'.2.symm) hxy
      have h6 := (hg x hx).symm.trans (hgxy ▸ hg y hy)
      generalize g x = i at h6
      fin_cases i
      exacts [h5.1 h6, h5.2.1 h6, h5.2.2 h6]
    have h4 : #I ≤ n := by
      refine (card_le_card_of_injOn (t := (univ : Finset (Fin n))) (fun x => x 4)
        (fun x _ => mem_coe.2 (mem_univ _)) fun x hx y hy hxy => ?_).trans (by simp)
      by_contra hne
      exact (hsame x hx y hy ((hall x hx).trans (hall y hy).symm) hne).1 hxy
    omega

/-- `n^6 ≤ 3 χ` for the graph on `[n]^7`. -/
theorem pow_le_chromaticNumber_comparisonGraph (hn : 1 ≤ n) :
    n ^ 6 ≤ 3 * (comparisonGraph n).chromaticNumber.toNat := by
  have h1 := card_le_chromaticNumber_mul_indepNum (comparisonGraph n)
  have h2 := h1.trans (Nat.mul_le_mul_left _ (indepNum_comparisonGraph_le n))
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h2
  refine Nat.le_of_mul_le_mul_right (c := n) ?_ hn
  calc n ^ 6 * n = n ^ 7 := by ring
    _ ≤ _ := h2
    _ = _ := by ring

/-! ### The partition of the edges -/

/-- The partition of `S` into `30` two-dimensional subcubes. The entry `none` stands for a
coordinate that is not fixed. -/
private def subcube : Fin 30 → Fin 7 → Option Bool :=
  ![![some false, some false, some false, none, some false, none, some true],
    ![some false, some false, some false, none, none, some true, some false],
    ![some false, some false, some false, none, some true, some false, none],
    ![none, some false, some true, some true, some false, none, some true],
    ![none, some false, some true, some true, none, some true, some false],
    ![none, some false, some true, some true, some true, some false, none],
    ![some false, some true, none, some true, some false, none, some true],
    ![some false, some true, none, some true, none, some true, some false],
    ![some false, some true, none, some true, some true, some false, none],
    ![some true, none, some false, some true, some false, none, some true],
    ![some true, none, some false, some true, none, some true, some false],
    ![some true, none, some false, some true, some true, some false, none],
    ![some true, none, none, some true, some false, some false, some false],
    ![some true, none, none, some true, some true, some true, some true],
    ![some false, none, none, some true, some false, some false, some false],
    ![some false, none, none, some true, some true, some true, some true],
    ![some false, some false, some true, some false, some false, none, none],
    ![some false, some false, some true, some false, some true, none, none],
    ![some false, some true, some false, some false, some false, none, none],
    ![some false, some true, some false, some false, some true, none, none],
    ![some true, some false, some false, some false, some false, none, none],
    ![some true, some false, some false, some false, some true, none, none],
    ![some false, some true, some true, some false, some false, none, none],
    ![some false, some true, some true, some false, some true, none, none],
    ![some true, some false, some true, some false, some false, none, none],
    ![some true, some false, some true, some false, some true, none, none],
    ![some true, some true, some false, some false, some false, none, none],
    ![some true, some true, some false, some false, some true, none, none],
    ![some true, some true, some true, some false, some false, none, none],
    ![some true, some true, some true, some false, some true, none, none]]

private def InCube (r : Fin 7 → Bool) (i : Fin 30) : Prop :=
  ∀ j b, subcube i j = some b → r j = b

/-- **Lemma 2.4 of H. Huang and B. Sudakov**: the subcubes partition the set `S`. -/
private theorem isAdmissible_iff (r : Fin 7 → Bool) : IsAdmissible r ↔ ∃ i, InCube r i := by
  have key : ∀ a b c d e f g : Bool, IsAdmissible ![a, b, c, d, e, f, g] ↔
      ∃ i, ∀ j, subcube i j = none ∨ subcube i j = some (![a, b, c, d, e, f, g] j) := by
    decide +kernel
  have h1 : r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, key]
  refine exists_congr fun i => forall_congr' fun j => ⟨fun h b hb => ?_, fun h => ?_⟩
  · rcases h with h | h
    · rw [h] at hb
      exact absurd hb (by simp)
    · exact Option.some_injective _ (h.symm.trans hb)
  · rcases hs : subcube i j with _ | b
    · exact .inl rfl
    · exact .inr (by rw [h b hs])

private theorem inCube_unique {r : Fin 7 → Bool} {i i' : Fin 30} (h : InCube r i)
    (h' : InCube r i') : i = i' := by
  by_contra hne
  have key : ∀ i i' : Fin 30, i ≠ i' →
      ∃ j, ∃ b, subcube i j = some b ∧ subcube i' j = some (!b) := by decide +kernel
  obtain ⟨j, b, h1, h2⟩ := key i i' hne
  have h3 := (h j b h1).symm.trans (h' j _ h2)
  cases b <;> simp at h3

private abbrev Fixed (i : Fin 30) : Type := {j : Fin 7 // (subcube i j).isSome}

private theorem card_fixed (i : Fin 30) : Fintype.card (Fixed i) = 5 := by
  revert i
  decide +kernel

/-- The graph on the points with coordinates in the fixed directions of a subcube. -/
private def cubeGraph (n : ℕ) (i : Fin 30) : SimpleGraph (Fixed i → Fin n) where
  Adj x y := x ≠ y ∧ ∀ (j : Fixed i) b, subcube i j = some b → decide (x j ≠ y j) = b
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa only [ne_comm] using h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

private theorem comap_cubeGraph_adj (i : Fin 30) (x y : Fin 7 → Fin n) :
    ((cubeGraph n i).comap fun (x : Fin 7 → Fin n) (j : Fixed i) => x j).Adj x y ↔
      InCube (fun j => decide (x j ≠ y j)) i := by
  constructor
  · rintro ⟨-, h⟩ j b hb
    exact h ⟨j, by rw [hb]; rfl⟩ b hb
  · intro h
    refine ⟨fun hxy => ?_, fun j b hb => h j b hb⟩
    -- a subcube of `S` does not contain the vector `0`
    have h1 : InCube (fun _ => false) i := by
      intro j b hb
      have h2 := h j b hb
      have h3 : x j = y j := congrFun hxy ⟨j, by rw [hb]; rfl⟩
      simpa [h3] using h2
    have h2 := (isAdmissible_iff _).2 ⟨i, h1⟩
    simp [IsAdmissible] at h2

/-- **Proposition 2.3 of H. Huang and B. Sudakov**, arXiv:1002.4687, as a statement on partitions:
the edges of the graph on `[n]^7` can be partitioned into complete bipartite graphs that are indexed
by a set with `30 n^5` elements. -/
theorem exists_isBicliquePartition_comparisonGraph (n : ℕ) :
    ∃ A B : Fin (30 * n ^ 5) → Set (Fin 7 → Fin n),
      IsBicliquePartition (comparisonGraph n) A B := by
  classical
  have h1 := IsBicliquePartition.sigma (G := comparisonGraph n)
    (H := fun i => (cubeGraph n i).comap fun (x : Fin 7 → Fin n) (j : Fixed i) => x j)
    (fun x y => by
      rw [comparisonGraph_adj, isAdmissible_iff]
      exact exists_congr fun i => (comap_cubeGraph_adj i x y).symm)
    (fun x y i i' h h' => inCube_unique ((comap_cubeGraph_adj i x y).1 h)
      ((comap_cubeGraph_adj i' x y).1 h'))
    (fun i => by
      let _ : LinearOrder (Fixed i → Fin n) :=
        LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
      exact (isBicliquePartition_star (cubeGraph n i)).comap
        fun (x : Fin 7 → Fin n) (j : Fixed i) => x j)
  have h2 : Fintype.card (Σ i : Fin 30, (Fixed i → Fin n)) = 30 * n ^ 5 := by
    simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, card_fixed]
    simp
  let e := (Fintype.equivFinOfCardEq h2).symm
  exact ⟨_, _, h1.restrict e e.injective fun i _ _ => ⟨e.symm i, by simp⟩⟩

/-- **Proposition 2.3 of H. Huang and B. Sudakov**, arXiv:1002.4687: `bp(G) ≤ 30 n^5`. -/
theorem bicliquePartitionNumber_comparisonGraph_le (n : ℕ) :
    bicliquePartitionNumber (comparisonGraph n) ≤ 30 * n ^ 5 := by
  obtain ⟨A, B, h⟩ := exists_isBicliquePartition_comparisonGraph n
  simpa using h.bicliquePartitionNumber_le

/-- **Theorem 1.2 of H. Huang and B. Sudakov**, *A counterexample to the Alon–Saks–Seymour
conjecture and related problems*, arXiv:1002.4687: there is a constant `c > 0` such that
`χ(G) ≥ c bp(G)^{6 / 5}` for infinitely many graphs. The graphs have the vertex sets `[n]^7`, and
their chromatic numbers are not bounded. -/
theorem exists_rpow_bicliquePartitionNumber_le :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (bicliquePartitionNumber (comparisonGraph n) : ℝ) ^ (6 / 5 : ℝ) ≤
          (comparisonGraph n).chromaticNumber.toNat ∧
        n ^ 6 ≤ 3 * (comparisonGraph n).chromaticNumber.toNat := by
  refine ⟨1 / (3 * 30 ^ (6 / 5 : ℝ)), by positivity, fun n hn => ⟨?_,
    pow_le_chromaticNumber_comparisonGraph hn⟩⟩
  have h1 : (n : ℝ) ^ 6 ≤ 3 * (comparisonGraph n).chromaticNumber.toNat := by
    exact_mod_cast pow_le_chromaticNumber_comparisonGraph hn
  have h2 : (bicliquePartitionNumber (comparisonGraph n) : ℝ) ≤ 30 * n ^ 5 := by
    exact_mod_cast bicliquePartitionNumber_comparisonGraph_le n
  have h3 : (bicliquePartitionNumber (comparisonGraph n) : ℝ) ^ (6 / 5 : ℝ) ≤
      30 ^ (6 / 5 : ℝ) * n ^ 6 := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) h2 (by norm_num)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (n : ℝ) 5,
      ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_natCast (n : ℝ) 6]
    norm_num
  have h4 : (0 : ℝ) < 30 ^ (6 / 5 : ℝ) := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 h4.le]

/-- **The conjecture of N. Alon, M. Saks and P. Seymour does not hold** (H. Huang and B. Sudakov,
arXiv:1002.4687): there is a finite graph `G` with `χ(G) > bp(G) + 1`. -/
theorem exists_bicliquePartitionNumber_add_one_lt :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
      bicliquePartitionNumber G + 1 < G.chromaticNumber.toNat := by
  have h1 := pow_le_chromaticNumber_comparisonGraph (n := 91) (by norm_num)
  have h2 := bicliquePartitionNumber_comparisonGraph_le 91
  have h3 : bicliquePartitionNumber (comparisonGraph 91) + 1 <
      (comparisonGraph 91).chromaticNumber.toNat := by omega
  let e := (Fintype.equivFin (Fin 7 → Fin 91)).symm
  let f : (comparisonGraph 91).comap e ≃g comparisonGraph 91 := SimpleGraph.Iso.comap e _
  refine ⟨_, (comparisonGraph 91).comap e, ?_⟩
  rw [SimpleGraph.chromaticNumber_congr f]
  refine lt_of_le_of_lt (Nat.add_le_add_right ?_ 1) h3
  obtain ⟨A, B, h⟩ := hasBicliquePartition_bicliquePartitionNumber (comparisonGraph 91)
  simpa using (h.comap e).bicliquePartitionNumber_le

end Graph

/-! ### Powers -/

section Powers

/-- **The `OR` product of `t` copies of a graph**: two vectors are adjacent if they are adjacent in
some coordinate. -/
def orPower (G : SimpleGraph V) (t : ℕ) : SimpleGraph (Fin t → V) where
  Adj x y := ∃ i, G.Adj (x i) (y i)
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => h.ne rfl⟩

/-- **Claim 3.3 of H. Huang and B. Sudakov**, arXiv:1002.4687: `α(G^t) ≤ α(G)^t`. -/
theorem indepNum_orPower_le [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    (orPower G t).indepNum ≤ G.indepNum ^ t := by
  classical
  obtain ⟨I, hI⟩ := (orPower G t).exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  have h1 : I ⊆ Fintype.piFinset fun i => I.image fun x => x i := fun x hx =>
    Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hx
  refine (card_le_card h1).trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_pow_card _ _ G.indepNum fun i _ => ?_).trans (by simp)
  refine SimpleGraph.IsIndepSet.card_le_indepNum fun a ha b hb _ hab => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 ha)
  obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hb)
  have h2 : (orPower G t).Adj x y := ⟨i, hab⟩
  exact hI.isIndepSet hx hy h2.ne h2

/-- **Claim 3.5 of H. Huang and B. Sudakov**, arXiv:1002.4687: `bp_t(G^t) ≤ t bp(G)`. -/
theorem bicliqueCoverNumber_orPower_le [Finite V] (G : SimpleGraph V) (t : ℕ) :
    bicliqueCoverNumber t (orPower G t) ≤ t * bicliquePartitionNumber G := by
  obtain ⟨A, B, h⟩ := hasBicliquePartition_bicliquePartitionNumber G
  have h1 : IsBicliqueCovering t (orPower G t)
      (fun p : Fin t × Fin (bicliquePartitionNumber G) => {x | x p.1 ∈ A p.2})
      fun p => {x | x p.1 ∈ B p.2} := by
    refine ⟨fun p => Set.disjoint_left.2 fun x hx hx' =>
      Set.disjoint_left.1 (h.disjoint p.2) hx hx', fun x y => ?_, fun x y => ?_⟩
    · constructor
      · rintro ⟨i, hi⟩
        obtain ⟨j, hj⟩ := (h.adj_iff _ _).1 hi
        exact ⟨(i, j), hj⟩
      · rintro ⟨⟨i, j⟩, hj⟩
        exact ⟨i, (h.adj_iff _ _).2 ⟨j, hj⟩⟩
    · -- an edge belongs to at most one of the graphs for every coordinate
      refine (Set.ncard_le_ncard_of_injOn (t := (Set.univ : Set (Fin t))) Prod.fst
        (fun _ _ => Set.mem_univ _) ?_).trans (by simp)
      rintro ⟨i, j⟩ hj ⟨i', j'⟩ hj' (rfl : i = i')
      exact congrArg _ (h.unique _ _ j j' hj hj')
  simpa using h1.bicliqueCoverNumber_le

variable {n : ℕ}

/-- **Corollary 3.4 of H. Huang and B. Sudakov**, arXiv:1002.4687: the chromatic number of the
product of `t` copies of the graph on `[n]^7` is at least `(n^6 / 3)^t`. -/
theorem pow_le_chromaticNumber_orPower (hn : 1 ≤ n) (t : ℕ) :
    (n ^ 6) ^ t ≤ 3 ^ t * (orPower (comparisonGraph n) t).chromaticNumber.toNat := by
  have h1 := (card_le_chromaticNumber_mul_indepNum (orPower (comparisonGraph n) t)).trans
    (Nat.mul_le_mul_left _ ((indepNum_orPower_le _ t).trans
      (Nat.pow_le_pow_left (indepNum_comparisonGraph_le n) t)))
  simp only [Fintype.card_fun, Fintype.card_fin] at h1
  refine Nat.le_of_mul_le_mul_right (c := n ^ t) ?_ (Nat.pow_pos hn)
  calc (n ^ 6) ^ t * n ^ t = (n ^ 7) ^ t := by rw [← mul_pow]; ring
    _ ≤ _ := h1
    _ = _ := by rw [mul_pow]; ring

private theorem pow_five_le (hn : 1 ≤ n) {t : ℕ} (ht : 1 ≤ t) :
    (n : ℝ) ^ 6 / 3 ≤
      ((orPower (comparisonGraph n) t).chromaticNumber.toNat : ℝ) ^ (1 / t : ℝ) := by
  have h1 : ((n : ℝ) ^ 6) ^ t ≤ 3 ^ t * (orPower (comparisonGraph n) t).chromaticNumber.toNat := by
    exact_mod_cast pow_le_chromaticNumber_orPower hn t
  have h2 : ((n : ℝ) ^ 6 / 3) ^ t ≤ (orPower (comparisonGraph n) t).chromaticNumber.toNat := by
    rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
    exact h1
  have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : (0 : ℝ) ≤ 1 / t)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (by exact_mod_cast (by omega : t ≠ 0)), Real.rpow_one] at h3

/-- **Claim 3.6 of H. Huang and B. Sudakov**, arXiv:1002.4687: for every `t ≥ 1` there is a constant
`c` such that `bp_t(G^t) ≤ c χ(G^t)^{5 / (6 t)}` for the graphs `G` on `[n]^7`. -/
theorem exists_bicliqueCoverNumber_orPower_le {t : ℕ} (ht : 1 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      (bicliqueCoverNumber t (orPower (comparisonGraph n) t) : ℝ) ≤
        c * ((orPower (comparisonGraph n) t).chromaticNumber.toNat : ℝ) ^ (5 / (6 * t) : ℝ) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨t * (30 * 3 ^ (5 / 6 : ℝ)), by positivity, fun n hn => ?_⟩
  have h1 : (bicliqueCoverNumber t (orPower (comparisonGraph n) t) : ℝ) ≤ t * (30 * n ^ 5) := by
    exact_mod_cast (bicliqueCoverNumber_orPower_le _ t).trans
      (Nat.mul_le_mul_left t (bicliquePartitionNumber_comparisonGraph_le n))
  have h2 := Real.rpow_le_rpow (by positivity) (pow_five_le hn ht) (by norm_num : (0 : ℝ) ≤ 5 / 6)
  rw [← Real.rpow_mul (Nat.cast_nonneg _), show (1 / t * (5 / 6) : ℝ) = 5 / (6 * t) by
    field_simp, Real.div_rpow (by positivity) (by norm_num), div_le_iff₀ (by positivity),
    ← Real.rpow_natCast (n : ℝ) 6, ← Real.rpow_mul (Nat.cast_nonneg n),
    show ((6 : ℕ) : ℝ) * (5 / 6) = (5 : ℕ) by norm_num, Real.rpow_natCast] at h2
  refine h1.trans ?_
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ t * 30)
  linarith

/-- **The answer to Question 3.2 of H. Huang and B. Sudakov**, arXiv:1002.4687: for no `t ≥ 1` is
there a constant `c > 0` such that `bp_t(G) ≥ c χ(G)^{1 / t}` for all finite graphs `G`. -/
theorem exists_bicliqueCoverNumber_lt {t : ℕ} (ht : 1 ≤ t) {c : ℝ} (hc : 0 < c) :
    ∃ n : ℕ, (bicliqueCoverNumber t (orPower (comparisonGraph n) t) : ℝ) <
      c * ((orPower (comparisonGraph n) t).chromaticNumber.toNat : ℝ) ^ (1 / t : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (90 * t / c)
  have hn : 1 ≤ m + 1 := by omega
  refine ⟨m + 1, ?_⟩
  have h1 : (bicliqueCoverNumber t (orPower (comparisonGraph (m + 1)) t) : ℝ) ≤
      t * (30 * ((m + 1 : ℕ) : ℝ) ^ 5) := by
    exact_mod_cast (bicliqueCoverNumber_orPower_le _ t).trans
      (Nat.mul_le_mul_left t (bicliquePartitionNumber_comparisonGraph_le (m + 1)))
  have h2 := mul_le_mul_of_nonneg_left (pow_five_le hn ht) hc.le
  refine lt_of_le_of_lt h1 (lt_of_lt_of_le ?_ h2)
  rw [div_lt_iff₀ hc] at hm
  have h3 : (90 * t : ℝ) < ((m + 1 : ℕ) : ℝ) * c := by
    push_cast
    linarith
  have h4 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 5 := by positivity
  nlinarith [mul_lt_mul_of_pos_right h3 h4]

end Powers

end TopComb.BicliquePartition
