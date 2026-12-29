module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Order.Extension.Linear
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Ring

/-!
# Monochromatic monotone paths in ordered hypergraphs

Color the `k`-element subsets of `{1, …, N}` with `q` colors. A *monotone path* of length `n`
consists of the `n` edges `{x_i, …, x_{i + k - 1}}` for vertices `x_1 < … < x_{n + k - 1}`. Let
`N_k(q, n)` be the least `N` such that every coloring has a monochromatic monotone path of length
`n`. By a theorem of G. Moshkovitz and A. Shapira, `N_k(q, n) - 1` is the number of partitions of
order `k`: for `k = 2` these are the points of `[n]^q`, and the partitions of order `k + 1` are the
down-sets of the partially ordered set of the partitions of order `k`.

* `TopComb.HasMonochromaticPath`: monochromatic monotone paths;
* `TopComb.monotonePathNumber k q n`: the number `N_k(q, n)`;
* `TopComb.IteratedLowerSet P j`: the partially ordered set obtained from `P` by taking `j` times
  the set of all down-sets;
* `TopComb.exists_coloring_iff`: for a set of `N` vertices there is a coloring without a
  monochromatic monotone path of length `n` if and only if `N` is at most the number of partitions
  of order `k`;
* `TopComb.monotonePathNumber_eq`: **the theorem of Moshkovitz and Shapira** for all `k ≥ 2`.

## Implementation notes

For a partially ordered set `P` consider functions `D` from the `r`-element subsets of the vertex
set to `P` such that `D(x_2, …, x_{r + 1}) ≤ D(x_1, …, x_r)` does not hold for any
`x_1 < … < x_{r + 1}`. For `r = k - 1` and `P = [n]^q` such functions correspond to colorings
without a monochromatic monotone path of length `n`: the coordinates of `D` are the lengths of the
longest monochromatic paths. Such a function `D` for `r + 1` and `P` exists if and only if there is
one for `r` and the down-sets of `P`. For `r = 1` it exists if and only if the number of vertices is
at most the number of elements of `P`.

## References

* G. Moshkovitz, A. Shapira, *Ramsey theory, integer partitions and a new proof of the
  Erdős–Szekeres theorem*, Adv. Math. 262 (2014), 1107–1129, arXiv:1206.4001.
-/

@[expose] public section

open Finset

namespace TopComb

/-! ### Colorings and paths -/

section Paths

/-- The edges `{x_i, …, x_{i + k - 1}}`, `i < n`, of a monotone path with the `n + k - 1` vertices
`x_0 < x_1 < …` have the same color. The function `c` assigns colors to the `k`-element subsets of
`V`. Its values at other sets, and the values of `x` at other indices, are irrelevant. -/
def HasMonochromaticPath {V κ : Type*} [LinearOrder V] (k : ℕ) (c : Finset V → κ) (n : ℕ) : Prop :=
  ∃ x : ℕ → V, StrictMonoOn x (Set.Iio (n + k - 1)) ∧
    ∃ i, ∀ j < n, c ((range k).image fun l => x (j + l)) = i

/-- **The number `N_k(q, n)`**: the least `N` such that every coloring of the `k`-element subsets of
a set of `N` vertices with `q` colors has a monochromatic monotone path with `n` edges. -/
noncomputable def monotonePathNumber (k q n : ℕ) : ℕ :=
  sInf {N | ∀ c : Finset (Fin N) → Fin q, HasMonochromaticPath k c n}

end Paths

/-! ### Iterated down-sets -/

section Iterated

/-- The partially ordered set obtained from `P` by taking `j` times the set of all down-sets,
ordered by inclusion. -/
def IteratedLowerSet (P : Type) [PartialOrder P] : ℕ → PartOrd.{0}
  | 0 => .of P
  | j + 1 => .of (LowerSet (IteratedLowerSet P j))

theorem finite_lowerSet (P : Type*) [LE P] [Finite P] : Finite (LowerSet P) :=
  .of_injective (fun S : LowerSet P => (S : Set P)) SetLike.coe_injective

instance (P : Type) [PartialOrder P] [Finite P] (j : ℕ) : Finite (IteratedLowerSet P j) := by
  induction j with
  | zero => exact ‹Finite P›
  | succ j ih => exact finite_lowerSet (IteratedLowerSet P j)

/-- **The number of partitions of order `k`**, for `k ≥ 2`. The partitions of order `2` are the
points of `[n]^q`, and the partitions of order `k + 1` are the down-sets of the set of partitions of
order `k`. -/
noncomputable def orderedPartitionCount (k q n : ℕ) : ℕ :=
  Nat.card (IteratedLowerSet (Fin q → Fin n) (k - 2))

theorem orderedPartitionCount_two (q n : ℕ) : orderedPartitionCount 2 q n = n ^ q := by
  change Nat.card (Fin q → Fin n) = _
  simp

end Iterated

/-! ### Functions on the subsets of the vertices -/

section Ascending

variable {V P : Type*} [LinearOrder V]

/-- There is a function `D` of the increasing sequences of `r` vertices with values in `P` such that
`D(x_2, …, x_{r + 1}) ≤ D(x_1, …, x_r)` does not hold for any `x_1 < … < x_{r + 1}`. -/
private def HasAscending (r : ℕ) (P V : Type*) [LE P] [LinearOrder V] : Prop :=
  ∃ D : (Fin r → V) → P, ∀ x : Fin (r + 1) → V, StrictMono x →
    ¬ D (Fin.tail x) ≤ D (Fin.init x)

private theorem strictMono_tail {r : ℕ} {x : Fin (r + 1) → V} (hx : StrictMono x) :
    StrictMono (Fin.tail x) :=
  fun _ _ h => hx (Fin.succ_lt_succ_iff.2 h)

private theorem strictMono_init {r : ℕ} {x : Fin (r + 1) → V} (hx : StrictMono x) :
    StrictMono (Fin.init x) :=
  fun _ _ h => hx (Fin.castSucc_lt_castSucc_iff.2 h)

/-- **The passage to down-sets.** -/
private theorem hasAscending_succ_iff [PartialOrder P] [Nonempty P] {r : ℕ} (hr : 1 ≤ r) :
    HasAscending (r + 1) P V ↔ HasAscending r (LowerSet P) V := by
  classical
  obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨fun y => ⟨{p | ∃ v < y 0, p ≤ D (Fin.cons v y)}, fun p p' h ⟨v, hv, hp⟩ =>
      ⟨v, hv, h.trans hp⟩⟩, fun z hz hle => ?_⟩
    have h1 : D z ∈ {p | ∃ v < Fin.tail z 0, p ≤ D (Fin.cons v (Fin.tail z))} :=
      ⟨z 0, hz (Fin.succ_pos 0), by rw [Fin.cons_self_tail]⟩
    obtain ⟨v, hv, hle⟩ := hle h1
    have hv0 : v < z 0 := hv
    refine hD (Fin.cons v z) ?_ ?_
    · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hv0
      · simpa [← Fin.succ_castSucc] using hz (Fin.castSucc_lt_succ (i := i))
    · have h2 : Fin.init (Fin.cons v z : Fin (r + 3) → V) = Fin.cons v (Fin.init z) := by
        ext i
        refine Fin.cases rfl (fun i => ?_) i
        simp [Fin.init]
      rwa [Fin.tail_cons, h2]
  · rintro ⟨D, hD⟩
    have h1 : ∀ z : Fin (r + 2) → V, ∃ p, StrictMono z →
        p ∈ D (Fin.tail z) ∧ p ∉ D (Fin.init z) := by
      intro z
      by_cases hz : StrictMono z
      · obtain ⟨p, hp, hp'⟩ := Set.not_subset.1 (hD z hz)
        exact ⟨p, fun _ => ⟨hp, hp'⟩⟩
      · exact ⟨Classical.arbitrary P, fun h => absurd h hz⟩
    choose δ hδ using h1
    refine ⟨δ, fun w hw hle => ?_⟩
    have h2 := (hδ _ (strictMono_tail hw)).2
    have h3 := (hδ _ (strictMono_init hw)).1
    rw [Fin.tail_init_eq_init_tail] at h3
    exact h2 ((D (Fin.init (Fin.tail w))).lower hle h3)

/-- For single vertices the condition bounds the number of vertices. -/
private theorem hasAscending_one_iff [PartialOrder P] [Finite P] {N : ℕ} :
    HasAscending 1 P (Fin N) ↔ N ≤ Nat.card P := by
  constructor
  · rintro ⟨D, hD⟩
    have h1 : ∀ u v : Fin N, u < v → D ![u] ≠ D ![v] := by
      intro u v huv h
      refine hD ![u, v] (by simp [huv]) ?_
      have h2 : Fin.tail ![u, v] = ![v] := by ext i; simp [Fin.tail]
      have h3 : Fin.init ![u, v] = ![u] :=
        funext fun i => by rw [Subsingleton.elim i 0]; rfl
      rw [h2, h3, h]
    have h2 : Function.Injective fun v : Fin N => D ![v] := fun u v h => by
      rcases lt_trichotomy u v with h3 | h3 | h3
      · exact absurd h (h1 u v h3)
      · exact h3
      · exact absurd h.symm (h1 v u h3)
    simpa using Nat.card_le_card_of_injective _ h2
  · intro hN
    have : Fintype (LinearExtension P) := Fintype.ofFinite P
    have hc : Fintype.card (LinearExtension P) = Nat.card P := Nat.card_eq_fintype_card.symm
    let e := Fintype.orderIsoFinOfCardEq (LinearExtension P) hc
    refine ⟨fun y => (e (Fin.castLE hN (y 0)) : LinearExtension P), fun x hx hle => ?_⟩
    have h1 := toLinearExtension.monotone' hle
    have h2 : e (Fin.castLE hN (Fin.tail x 0)) ≤ e (Fin.castLE hN (Fin.init x 0)) := h1
    rw [e.le_iff_le] at h2
    exact absurd h2 (not_le.2 (hx (Fin.castSucc_lt_succ (i := 0))))

private theorem hasAscending_iff (P : Type) [PartialOrder P] [Finite P] [Nonempty P] {N : ℕ}
    (j : ℕ) : ∀ i, HasAscending (j + 1) (IteratedLowerSet P i) (Fin N) ↔
      N ≤ Nat.card (IteratedLowerSet P (i + j)) := by
  induction j with
  | zero => exact fun i => hasAscending_one_iff
  | succ j ih =>
    intro i
    have : Nonempty (IteratedLowerSet P i) := by
      cases i with
      | zero => exact ‹Nonempty P›
      | succ i => exact ⟨(⊥ : LowerSet (IteratedLowerSet P i))⟩
    rw [hasAscending_succ_iff (by omega), show i + (j + 1) = i + 1 + j by ring]
    exact ih (i + 1)

end Ascending

/-! ### Colorings without long monochromatic paths -/

section Colorings

variable {V : Type*} [LinearOrder V] {r q n : ℕ}

/-- The increasing sequence of the elements of an edge. -/
private theorem exists_tuple_eq (c : (Fin r → V) → Fin q) (hq : 0 < q) :
    ∃ c' : Finset V → Fin q, ∀ y : Fin r → V, StrictMono y → c' (univ.image y) = c y := by
  classical
  refine ⟨fun s => if h : #s = r then c (s.orderEmbOfFin h) else ⟨0, hq⟩, fun y hy => ?_⟩
  have h1 : #(univ.image y) = r := by
    rw [card_image_of_injective _ hy.injective, card_univ, Fintype.card_fin]
  dsimp only
  rw [dite_eq_left h1, ← orderEmbOfFin_unique h1 (fun i => mem_image_of_mem y (mem_univ i)) hy]

private theorem image_range_eq (x : ℕ → V) (j r : ℕ) :
    (range r).image (fun l => x (j + l)) = univ.image fun l : Fin r => x (j + l) := by
  ext v
  simp only [mem_image, mem_range, mem_univ, true_and]
  exact ⟨fun ⟨l, hl, h⟩ => ⟨⟨l, hl⟩, h⟩, fun ⟨l, h⟩ => ⟨l, l.2, h⟩⟩

private theorem strictMono_window {x : ℕ → V} {m j : ℕ} (hx : StrictMonoOn x (Set.Iio m))
    (h : j + r ≤ m) : StrictMono fun l : Fin r => x (j + l) :=
  fun a b hab => hx (by have := a.2; simp only [Set.mem_Iio]; omega)
    (by have := b.2; simp only [Set.mem_Iio]; omega) (by simpa using hab)

/-- A coloring without a monochromatic monotone path of length `n` from a function `D`: the color
of an edge is a coordinate in which `D` increases. -/
private theorem exists_coloring_of_hasAscending (hq : 0 < q)
    (h : HasAscending r (Fin q → Fin n) V) :
    ∃ c : Finset V → Fin q, ¬ HasMonochromaticPath (r + 1) c n := by
  classical
  obtain ⟨D, hD⟩ := h
  have h1 : ∀ z : Fin (r + 1) → V, ∃ i, StrictMono z → D (Fin.init z) i < D (Fin.tail z) i := by
    intro z
    by_cases hz : StrictMono z
    · have h2 := hD z hz
      rw [Pi.le_def] at h2
      push Not at h2
      exact h2.imp fun i hi _ => hi
    · exact ⟨⟨0, hq⟩, fun h => absurd h hz⟩
  choose c₀ hc₀ using h1
  obtain ⟨c, hc⟩ := exists_tuple_eq c₀ hq
  refine ⟨c, fun ⟨x, hx, i, hi⟩ => ?_⟩
  -- the coordinate `i` increases along the path
  let f (j : ℕ) : Fin n := D (fun l : Fin r => x (j + l)) i
  have h2 : ∀ j < n, f j < f (j + 1) := by
    intro j hj
    have h3 := strictMono_window (r := r + 1) (j := j) hx (by omega)
    have h4 := hc₀ _ h3
    rw [← hc _ h3, ← image_range_eq, hi j hj] at h4
    have h5 : (fun l : Fin r => x (j + 1 + l)) = Fin.tail fun l : Fin (r + 1) => x (j + l) :=
      funext fun l => by rw [Fin.tail, Fin.val_succ, add_assoc, add_comm 1]
    simp only [f, h5]
    exact h4
  have h3 : ∀ j ≤ n, j ≤ (f j : ℕ) := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have := Fin.lt_def.1 (h2 j (by omega))
      omega
  exact absurd (h3 n le_rfl) (not_le.2 (f n).2)

/-- The lengths of the longest monochromatic monotone paths ending with given vertices. -/
private theorem hasAscending_of_coloring (hr : 1 ≤ r) (hn : 1 ≤ n) (c : Finset V → Fin q)
    (hc : ¬ HasMonochromaticPath (r + 1) c n) : HasAscending r (Fin q → Fin n) V := by
  classical
  -- there is a path of length `m` and color `i` whose last vertices are given by `y`
  let R (y : Fin r → V) (i : Fin q) (m : ℕ) : Prop :=
    ∃ x : ℕ → V, StrictMonoOn x (Set.Iio (m + r)) ∧
      (∀ j < m, c ((range (r + 1)).image fun l => x (j + l)) = i) ∧ ∀ l : Fin r, x (m + l) = y l
  refine ⟨fun y i => ⟨Nat.findGreatest (R y i) (n - 1), by
    have := Nat.findGreatest_le (P := R y i) (n - 1); omega⟩, fun z hz hle => ?_⟩
  set i := c (univ.image z) with hi
  set m := Nat.findGreatest (R (Fin.init z) i) (n - 1) with hm
  have hmn : m ≤ n - 1 := Nat.findGreatest_le _
  have h0 : R (Fin.init z) i 0 := by
    refine ⟨fun l => if h : l < r then Fin.init z ⟨l, h⟩ else z 0, fun a ha b hb hab => ?_,
      fun j hj => absurd hj (Nat.not_lt_zero j), fun l => by simp⟩
    have ha' : a < r := by simpa using ha
    have hb' : b < r := by simpa using hb
    simpa only [ha', hb', dite_eq_left] using strictMono_init hz (Fin.mk_lt_mk.2 hab)
  obtain ⟨x, hx, hxc, hxz⟩ : R (Fin.init z) i m := Nat.findGreatest_spec (Nat.zero_le _) h0
  -- the path is extended by the last vertex
  let x' : ℕ → V := Function.update x (m + r) (z (Fin.last r))
  have h1 : ∀ l < m + r, x' l = x l := fun l hl => Function.update_of_ne hl.ne _ _
  have h2 : x' (m + r) = z (Fin.last r) := Function.update_self _ _ _
  have h3 : ∀ l : Fin (r + 1), x' (m + l) = z l := by
    intro l
    refine Fin.lastCases (by simpa using h2) (fun l => ?_) l
    rw [h1 _ (by simp)]
    exact hxz l
  have h4 : R (Fin.tail z) i (m + 1) := by
    refine ⟨x', fun a ha b hb hab => ?_, fun j hj => ?_, fun l => ?_⟩
    · simp only [Set.mem_Iio] at ha hb
      rcases (show b ≤ m + r by omega).lt_or_eq with hb' | rfl
      · rw [h1 a (hab.trans hb'), h1 b hb']
        exact hx (hab.trans hb') hb' hab
      · rw [h1 a hab, h2]
        have h5 : x (m + (r - 1)) < z (Fin.last r) := by
          have := hxz ⟨r - 1, by omega⟩
          simp only at this
          rw [this]
          exact hz (Fin.castSucc_lt_last _)
        refine lt_of_le_of_lt ?_ h5
        exact hx.monotoneOn hab (by simp only [Set.mem_Iio]; omega) (by omega)
    · rcases (show j ≤ m by omega).lt_or_eq with hj' | rfl
      · rw [← hxc j hj']
        congr 1
        refine image_congr fun l hl => h1 _ ?_
        have := mem_range.1 (mem_coe.1 hl)
        omega
      · rw [image_range_eq, hi]
        exact congrArg c (congrArg (fun g => univ.image g) (funext h3))
    · have := h3 l.succ
      rw [Fin.val_succ] at this
      rw [Fin.tail, ← this]
      congr 1
      ring
  rcases (show m + 1 ≤ n by omega).lt_or_eq with hlt | heq
  · have h5 := Nat.le_findGreatest (P := R (Fin.tail z) i) (n := n - 1) (by omega) h4
    have h6 := Fin.le_def.1 (hle i)
    simp only at h6
    omega
  · obtain ⟨x'', hx'', hxc'', -⟩ := h4
    rw [heq] at hx'' hxc''
    exact hc ⟨x'', by simpa using hx'', i, hxc''⟩

/-- **Colorings and partitions** (G. Moshkovitz and A. Shapira, arXiv:1206.4001, Lemmas 3.2 and 3.4
and their extension to `q` colors). For `k ≥ 2` and `n, q ≥ 1` the `k`-element subsets of a set of
`N` vertices have a coloring with `q` colors without a monochromatic monotone path of length `n` if
and only if `N` is at most the number of partitions of order `k`. -/
theorem exists_coloring_iff {k q n N : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (∃ c : Finset (Fin N) → Fin q, ¬ HasMonochromaticPath k c n) ↔
      N ≤ orderedPartitionCount k q n := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have : Nonempty (Fin q → Fin n) := ⟨fun _ => ⟨0, hn⟩⟩
  have h1 := hasAscending_iff (Fin q → Fin n) (N := N) j 0
  rw [zero_add] at h1
  rw [orderedPartitionCount, Nat.add_sub_cancel, ← h1]
  exact ⟨fun ⟨c, hc⟩ => hasAscending_of_coloring (by omega) hn c hc,
    exists_coloring_of_hasAscending hq⟩

/-- **Theorem 5 of G. Moshkovitz and A. Shapira**, *Ramsey theory, integer partitions and a new
proof of the Erdős–Szekeres theorem*, arXiv:1206.4001, for every number `q` of colors, as in
equation (10) of the paper: `N_k(q, n) = ρ_{k, q}(n) + 1` for the number
`ρ_{k, q}(n)` of partitions of order `k`. -/
theorem monotonePathNumber_eq {k q n : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    monotonePathNumber k q n = orderedPartitionCount k q n + 1 := by
  have h1 : {N | ∀ c : Finset (Fin N) → Fin q, HasMonochromaticPath k c n} =
      Set.Ici (orderedPartitionCount k q n + 1) := by
    ext N
    have := exists_coloring_iff (N := N) hk hq hn
    rw [← not_iff_not] at this
    push Not at this
    exact this
  rw [monotonePathNumber, h1, csInf_Ici]

/-- The defining property of `N_k(q, n)`: every coloring of the `k`-element subsets of a set of
`N` vertices with `q` colors has a monochromatic monotone path of length `n` if and only if
`N ≥ N_k(q, n)`. -/
theorem forall_hasMonochromaticPath_iff {k q n N : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (∀ c : Finset (Fin N) → Fin q, HasMonochromaticPath k c n) ↔ monotonePathNumber k q n ≤ N := by
  have := exists_coloring_iff (N := N) hk hq hn
  rw [← not_iff_not] at this
  push Not at this
  rw [this, monotonePathNumber_eq hk hq hn, Nat.succ_le_iff]

end Colorings

end TopComb
