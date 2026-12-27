module

public import TopComb.Combinatorics.InjectiveBoxes
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Copies of complete multipartite hypergraphs

A `k`-uniform hypergraph on a finite set `V` is given by its set `F` of edges, a finite set of
subsets with `k` elements. The complete `k`-partite hypergraph `K⁽ᵏ⁾(t)` has `k` disjoint classes
with `t` vertices each; its edges are the sets that contain one vertex of each class.

* `TopComb.IsCompleteMultipartite`: a set of edges forms a `K⁽ᵏ⁾(t)`.
* `TopComb.multipartiteCopies`: the copies of `K⁽ᵏ⁾(t)` in a hypergraph, counted by their sets of
  edges.
* `TopComb.isCompleteMultipartite_iff`: description by `k × t` arrays with distinct entries.
* `TopComb.pow_div_le_card_multipartiteCopies`: **the theorem of Erdős and Simonovits**: a
  hypergraph with `n` vertices and at least `α C(n, k)` edges contains at least
  `c α ^ (t ^ k) n ^ (k t)` copies of `K⁽ᵏ⁾(t)` if `α ^ (t ^ (k - 1)) n ≥ C`; here `c > 0` and `C`
  depend on `k` and `t` only and are explicit.
* `TopComb.card_multipartiteCopies_le`: there are never more than `n ^ (k t)` copies.
* `TopComb.card_filter_image_mem`: the number of orderings of the edges of a hypergraph.

The bound follows from the count of arrays with distinct entries in
`TopComb.Combinatorics.InjectiveBoxes`: a copy of `K⁽ᵏ⁾(t)` comes from at most `(k t)!` arrays.

## References

* P. Erdős, M. Simonovits, *Supersaturated graphs and hypergraphs*, Combinatorica 3 (1983),
  181–192.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 9.2.2.
-/

@[expose] public section

open Finset

namespace TopComb

/-- For `k ≤ n` the falling factorial `n (n - 1) ⋯ (n - k + 1)` is at least `(n / k) ^ k`. -/
theorem pow_le_pow_mul_descFactorial {k n : ℕ} (h : k ≤ n) :
    n ^ k ≤ k ^ k * n.descFactorial k := by
  rw [Nat.descFactorial_eq_prod_range]
  have h1 : ∏ _i ∈ range k, n = n ^ k := by simp
  have h2 : ∏ _i ∈ range k, k = k ^ k := by simp
  rw [← h1, ← h2, ← prod_mul_distrib]
  refine prod_le_prod fun i hi => ?_
  have hi := mem_range.1 hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show i + j + 1 + m - i = j + 1 + m by omega]
  nlinarith [Nat.zero_le (i * j), Nat.zero_le (i * m), Nat.zero_le (j * m), Nat.zero_le (j * j)]

variable {V : Type*} [DecidableEq V]

/-- A finite set `S` with `|ι|` elements has `|ι|!` orderings `w : ι → V`. -/
theorem card_filter_image_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] {S : Finset V}
    (hS : #S = Fintype.card ι) :
    #{w : ι → V | univ.image w = S} = (Fintype.card ι).factorial := by
  have e : ι ≃ S := Fintype.equivOfCardEq (by simp [hS])
  rw [← Fintype.card_equiv e, ← card_univ]
  have hinj : ∀ w : ι → V, univ.image w = S → Function.Injective w := fun w hw => by
    rw [← Set.injOn_univ, ← coe_univ]
    exact injOn_of_card_image_eq (by rw [hw, hS, card_univ])
  refine card_bij' (fun w hw => Equiv.ofBijective
    (fun i => ⟨w i, (mem_filter.1 hw).2 ▸ mem_image_of_mem w (mem_univ i)⟩) ⟨fun i j hij => ?_,
      fun x => ?_⟩) (fun f _ i => (f i : V)) ?_ ?_ ?_ ?_
  · exact hinj w (mem_filter.1 hw).2 (congrArg Subtype.val hij)
  · have hx : (x : V) ∈ univ.image w := (mem_filter.1 hw).2 ▸ x.2
    obtain ⟨i, -, hi⟩ := mem_image.1 hx
    exact ⟨i, Subtype.ext hi⟩
  · intro _ _
    exact mem_univ _
  · intro f _
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    ext x
    simp only [mem_image, mem_univ, true_and]
    refine ⟨?_, fun hx => ⟨f.symm ⟨x, hx⟩, by simp⟩⟩
    rintro ⟨i, rfl⟩
    exact (f i).2
  · intro _ _
    rfl
  · intro f _
    ext i
    rfl

/-- The edges of a `k`-uniform hypergraph have `k! |F|` orderings. -/
theorem card_filter_image_mem {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    {F : Finset (Finset V)} (hF : ∀ S ∈ F, #S = Fintype.card ι) :
    #{w : ι → V | univ.image w ∈ F} = (Fintype.card ι).factorial * #F := by
  rw [card_eq_sum_card_fiberwise (s := {w : ι → V | univ.image w ∈ F})
    (f := fun w => univ.image w) (t := F)
    fun w hw => (mem_filter.1 (mem_coe.1 hw)).2, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  rw [← card_filter_image_eq (hF S hS), filter_filter]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  exact hS

/-- A set `E` of edges forms a complete `k`-partite hypergraph `K⁽ᵏ⁾(t)`: there are pairwise
disjoint classes `U i`, `i = 1, …, k`, with `t` elements each, and the members of `E` are the sets
that consist of one element of each class. -/
def IsCompleteMultipartite (k t : ℕ) (E : Finset (Finset V)) : Prop :=
  ∃ U : Fin k → Finset V, (∀ i, #(U i) = t) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
    ∀ e, e ∈ E ↔ e ⊆ univ.biUnion U ∧ ∀ i, #(e ∩ U i) = 1

open Classical in
/-- The copies of the complete `k`-partite hypergraph `K⁽ᵏ⁾(t)` in the hypergraph with the set `F`
of edges. A copy is given by its set of edges. -/
noncomputable def multipartiteCopies (F : Finset (Finset V)) (k t : ℕ) :
    Finset (Finset (Finset V)) :=
  {E ∈ F.powerset | IsCompleteMultipartite k t E}

theorem mem_multipartiteCopies {F : Finset (Finset V)} {k t : ℕ} {E : Finset (Finset V)} :
    E ∈ multipartiteCopies F k t ↔ E ⊆ F ∧ IsCompleteMultipartite k t E := by
  classical
  rw [multipartiteCopies, mem_filter, mem_powerset]

/-- The sets of entries of the transversals of an array. -/
def arrayEdges {k t : ℕ} (v : Fin k → Fin t → V) : Finset (Finset V) :=
  univ.image fun g : Fin k → Fin t => univ.image fun i => v i (g i)

theorem mem_arrayEdges {k t : ℕ} {v : Fin k → Fin t → V} {e : Finset V} :
    e ∈ arrayEdges v ↔ ∃ g : Fin k → Fin t, univ.image (fun i => v i (g i)) = e := by
  simp [arrayEdges]

/-- The complete `k`-partite hypergraphs with classes of size `t` are given by the `k × t` arrays
with distinct entries. -/
theorem isCompleteMultipartite_iff {k t : ℕ} {E : Finset (Finset V)} :
    IsCompleteMultipartite k t E ↔ ∃ v : Fin k → Fin t → V,
      (Function.Injective fun p : Fin k × Fin t => v p.1 p.2) ∧ arrayEdges v = E := by
  constructor
  · rintro ⟨U, hU, hd, hE⟩
    let f : ∀ i, Fin t ≃ U i := fun i => (finCongr (hU i).symm).trans (U i).equivFin.symm
    have hUi : ∀ {i j} (a : Fin t), (f i a : V) ∈ U j → i = j := fun {i j} a h => by
      by_contra hij
      exact disjoint_left.1 (hd i j hij) (f i a).2 h
    refine ⟨fun i a => f i a, fun ⟨i, a⟩ ⟨j, b⟩ h => ?_, ?_⟩
    · obtain rfl : i = j := hUi a (by
        have h' : (f i a : V) = f j b := h
        rw [h']
        exact (f j b).2)
      rw [Prod.mk.injEq]
      exact ⟨rfl, (f i).injective (Subtype.ext h)⟩
    · ext e
      rw [mem_arrayEdges, hE]
      constructor
      · rintro ⟨g, rfl⟩
        refine ⟨fun x hx => ?_, fun i => card_eq_one.2 ⟨f i (g i), ?_⟩⟩
        · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
          exact mem_biUnion.2 ⟨i, mem_univ _, (f i (g i)).2⟩
        · ext x
          simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨⟨j, rfl⟩, hj⟩
            rw [hUi _ hj]
          · rintro rfl
            exact ⟨⟨i, rfl⟩, (f i (g i)).2⟩
      · rintro ⟨h1, h2⟩
        choose x hx using fun i => card_eq_one.1 (h2 i)
        have hxi : ∀ i, x i ∈ e ∧ x i ∈ U i := fun i =>
          mem_inter.1 ((hx i).symm ▸ mem_singleton_self _)
        refine ⟨fun i => (f i).symm ⟨x i, (hxi i).2⟩, ?_⟩
        ext y
        simp only [Equiv.apply_symm_apply, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact (hxi i).1
        · intro hy
          obtain ⟨i, -, hi⟩ := mem_biUnion.1 (h1 hy)
          exact ⟨i, (mem_singleton.1 (hx i ▸ mem_inter.2 ⟨hy, hi⟩)).symm⟩
  · rintro ⟨v, hv, rfl⟩
    have hv' : ∀ {i j a b}, v i a = v j b → i = j ∧ a = b := fun {i j a b} h => by
      simpa using hv (a₁ := (i, a)) (a₂ := (j, b)) h
    refine ⟨fun i => univ.image (v i), fun i => ?_, fun i j hij => ?_, fun e => ?_⟩
    · rw [card_image_of_injective _ fun a b h => (hv' h).2, card_univ, Fintype.card_fin]
    · rw [disjoint_left]
      rintro x hx hy
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      obtain ⟨b, -, hb⟩ := mem_image.1 hy
      exact hij (hv' hb).1.symm
    · rw [mem_arrayEdges]
      constructor
      · rintro ⟨g, rfl⟩
        refine ⟨fun x hx => ?_, fun i => card_eq_one.2 ⟨v i (g i), ?_⟩⟩
        · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
          exact mem_biUnion.2 ⟨i, mem_univ _, mem_image_of_mem _ (mem_univ _)⟩
        · ext x
          simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨⟨j, rfl⟩, b, hb⟩
            rw [(hv' hb).1]
          · rintro rfl
            exact ⟨⟨i, rfl⟩, g i, rfl⟩
      · rintro ⟨h1, h2⟩
        choose x hx using fun i => card_eq_one.1 (h2 i)
        have hxi : ∀ i, x i ∈ e ∧ ∃ a, v i a = x i := fun i => by
          have h3 := mem_inter.1 ((hx i).symm ▸ mem_singleton_self (x i))
          exact ⟨h3.1, by simpa using h3.2⟩
        choose hxe g hg using hxi
        refine ⟨g, ?_⟩
        ext y
        simp only [hg, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact hxe i
        · intro hy
          obtain ⟨i, -, hi⟩ := mem_biUnion.1 (h1 hy)
          exact ⟨i, (mem_singleton.1 (hx i ▸ mem_inter.2 ⟨hy, hi⟩)).symm⟩

variable [Fintype V]

/-- A hypergraph on `n` vertices contains at most `n ^ (k t)` copies of `K⁽ᵏ⁾(t)`. -/
theorem card_multipartiteCopies_le (F : Finset (Finset V)) (k t : ℕ) :
    #(multipartiteCopies F k t) ≤ Fintype.card V ^ (k * t) := by
  have h : multipartiteCopies F k t ⊆ (univ : Finset (Fin k → Fin t → V)).image arrayEdges := by
    intro E hE
    obtain ⟨v, -, hv⟩ := isCompleteMultipartite_iff.1 (mem_multipartiteCopies.1 hE).2
    exact mem_image.2 ⟨v, mem_univ _, hv⟩
  refine ((card_le_card h).trans card_image_le).trans_eq ?_
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

/-- The arrays with distinct entries in each row that span a box in the set of orderings of the
edges of a `k`-uniform hypergraph are copies of `K⁽ᵏ⁾(t)`, and each copy comes from at most `(k t)!`
arrays. -/
theorem card_injective_boxArrays_le {F : Finset (Finset V)} {k t : ℕ} (hF : ∀ S ∈ F, #S = k) :
    #{v ∈ boxArrays {w : Fin k → V | univ.image w ∈ F} t | ∀ i, Function.Injective (v i)} ≤
      (k * t).factorial * #(multipartiteCopies F k t) := by
  set T := {v ∈ boxArrays {w : Fin k → V | univ.image w ∈ F} t |
    ∀ i, Function.Injective (v i)} with hT
  have hbox : ∀ v ∈ T, ∀ g : Fin k → Fin t, univ.image (fun i => v i (g i)) ∈ F := by
    intro v hv g
    simpa using mem_boxArrays.1 (mem_filter.1 hv).1 g
  have hinj : ∀ v ∈ T, Function.Injective fun p : Fin k × Fin t => v p.1 p.2 := by
    rintro v hv ⟨i, a⟩ ⟨j, b⟩ (h : v i a = v j b)
    by_cases hij : i = j
    · subst hij
      rw [(mem_filter.1 hv).2 i h]
    · exfalso
      have h1 := hbox v hv (Function.update (fun _ => a) j b)
      have h2 : Set.InjOn (fun l => v l (Function.update (fun _ => a) j b l))
          (univ : Finset (Fin k)) := injOn_of_card_image_eq (by rw [hF _ h1, card_fin])
      exact hij (h2 (by simp) (by simp) (by simpa [Function.update_of_ne hij] using h))
  have himage : T.image arrayEdges ⊆ multipartiteCopies F k t := by
    intro E hE
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hE
    refine mem_multipartiteCopies.2 ⟨fun e he => ?_,
      isCompleteMultipartite_iff.2 ⟨v, hinj v hv, rfl⟩⟩
    obtain ⟨g, rfl⟩ := mem_arrayEdges.1 he
    exact hbox v hv g
  refine (card_le_mul_card_image T (k * t).factorial fun E hE => ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card himage))
  obtain ⟨v₀, hv₀, rfl⟩ := mem_image.1 hE
  let W : Finset V := univ.image fun p : Fin k × Fin t => v₀ p.1 p.2
  have hW : #W = k * t := by
    rw [card_image_of_injective _ (hinj v₀ hv₀), card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  have hmem : ∀ v : Fin k → Fin t → V, arrayEdges v = arrayEdges v₀ → ∀ i a, v i a ∈ W := by
    intro v hv i a
    have h1 : univ.image (fun l => v l a) ∈ arrayEdges v₀ :=
      hv ▸ mem_arrayEdges.2 ⟨fun _ => a, rfl⟩
    obtain ⟨g, hg⟩ := mem_arrayEdges.1 h1
    have h2 : v i a ∈ univ.image fun l => v₀ l (g l) := hg ▸ mem_image_of_mem _ (mem_univ i)
    obtain ⟨l, -, hl⟩ := mem_image.1 h2
    exact mem_image.2 ⟨(l, g l), mem_univ _, hl⟩
  have hcard : Fintype.card (Fin k × Fin t ↪ W) = (k * t).factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, hW, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Nat.descFactorial_self]
  rw [← hcard, ← card_univ]
  refine card_le_card_of_injOn (fun v => if h : v ∈ T ∧ arrayEdges v = arrayEdges v₀ then
    ⟨fun p => ⟨v p.1 p.2, hmem v h.2 p.1 p.2⟩, fun p q hpq =>
      hinj v h.1 (congrArg Subtype.val hpq)⟩ else
    ⟨fun p => ⟨v₀ p.1 p.2, hmem v₀ rfl p.1 p.2⟩, fun p q hpq =>
      hinj v₀ hv₀ (congrArg Subtype.val hpq)⟩) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro v hv v' hv' h
  have hv := mem_filter.1 (mem_coe.1 hv)
  have hv' := mem_filter.1 (mem_coe.1 hv')
  simp only [dite_eq_left hv, dite_eq_left hv'] at h
  ext i a
  exact congrArg Subtype.val (DFunLike.congr_fun h (i, a))

/-- A `k`-uniform hypergraph with at least `α C(n, k)` edges, `k ≤ n`, has at least `(α / k ^ k) n
^ k` ordered edges. -/
theorem div_mul_pow_le_card_filter_image_mem {k : ℕ} {F : Finset (Finset V)}
    (hF : ∀ S ∈ F, #S = k) {α : ℝ} (hα : 0 ≤ α) (hk : k ≤ Fintype.card V)
    (h : α * (Fintype.card V).choose k ≤ #F) :
    α / (k : ℝ) ^ k * (Fintype.card V : ℝ) ^ k ≤ #{w : Fin k → V | univ.image w ∈ F} := by
  rw [card_filter_image_mem (ι := Fin k) (by simpa using hF), Fintype.card_fin, Nat.cast_mul]
  have h1 : ((Fintype.card V : ℝ)) ^ k ≤
      (k : ℝ) ^ k * (k.factorial * (Fintype.card V).choose k) := by
    have := pow_le_pow_mul_descFactorial hk
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have h0 : (0 : ℝ) < (k : ℝ) ^ k := by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · positivity
  calc α / (k : ℝ) ^ k * (Fintype.card V : ℝ) ^ k
      ≤ α / (k : ℝ) ^ k * ((k : ℝ) ^ k * (k.factorial * (Fintype.card V).choose k)) := by gcongr
    _ = k.factorial * (α * (Fintype.card V).choose k) := by field_simp
    _ ≤ _ := by gcongr

/-- **The theorem of Erdős and Simonovits**, with explicit constants. Let `F` be the set of edges
of a `k`-uniform hypergraph with `n ≥ k` vertices and at least `α C(n, k)` edges, and let `t ≥ 1`.
If `(α / k ^ k) ^ (t ^ (k - 1)) n ≥ 2 t boxConstant (k - 1) t`, then the hypergraph contains at
least `(α / k ^ k) ^ (t ^ k) n ^ (k t) / (boxConstant k t (k t)!)` copies of `K⁽ᵏ⁾(t)`. -/
theorem pow_div_le_card_multipartiteCopies {k t : ℕ} (ht : 0 < t)
    {F : Finset (Finset V)} (hF : ∀ S ∈ F, #S = k) {α : ℝ} (hα : 0 ≤ α)
    (hk : k ≤ Fintype.card V) (h : α * (Fintype.card V).choose k ≤ #F)
    (hlarge : 2 * t * (boxConstant (k - 1) t : ℝ) ≤
      (α / (k : ℝ) ^ k) ^ t ^ (k - 1) * Fintype.card V) :
    (α / (k : ℝ) ^ k) ^ t ^ k / (boxConstant k t * (k * t).factorial) *
      (Fintype.card V : ℝ) ^ (k * t) ≤ #(multipartiteCopies F k t) := by
  have h1 := pow_div_le_card_injective_boxArrays ht {w : Fin k → V | univ.image w ∈ F}
    (ε := α / (k : ℝ) ^ k) (by positivity)
    (by simpa using div_mul_pow_le_card_filter_image_mem hF hα hk h) (by simpa using hlarge)
  have h2 : (#{v ∈ boxArrays {w : Fin k → V | univ.image w ∈ F} t |
      ∀ i, Function.Injective (v i)} : ℝ) ≤
      (k * t).factorial * #(multipartiteCopies F k t) := by
    exact_mod_cast card_injective_boxArrays_le hF
  have h3 := h1.trans (by convert h2)
  rw [Fintype.card_fin] at h3
  have hf : (0 : ℝ) < (k * t).factorial := by positivity
  rw [← mul_le_mul_iff_right₀ hf]
  refine le_trans (le_of_eq ?_) h3
  have := boxConstant_pos k t
  field_simp

end TopComb
