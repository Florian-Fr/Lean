import SphericalRips.RipsTightSound
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Graphs given by a symmetric relation, as bit sequences

Manuscript, Appendix A, §"Reduction to graphs". A labelling `g` of the vertices `0, …, q-1` by
the points of a set and a symmetric relation `R` (tightness) give the bit sequence `bitsR q R g`
of the graph "`g i` and `g j` are related". This module proves the combinatorial facts that
connect such graphs with the search of `RipsTightEnum`:

* `adjF_bitsR`: the adjacency of the bit sequence is the relation;
* `sum_deg_eq`: the degrees sum to twice the number of set bits (edges);
* `exists_lexMax`: some relabelling is lexicographically largest (orderly generation: every
  graph has a good labelling).

The facts about the pair positions for `q = 8, 9` are checked by `decide` (`qFacts8`,
`qFacts9`).
-/

namespace SphericalRips.TightEnum

open Finset

/-- Facts about the pair positions, checked for `q = 8, 9`. -/
structure QFacts (q : ℕ) : Prop where
  pos : 0 < q
  lt : ∀ i < q, ∀ j < q, i ≠ j → pidx q i j < nP q
  get : ∀ i < q, ∀ j < q, i < j → (pairList q).getD (pidx q i j) (0, 0) = (i, j)
  fib : ∀ k < nP q, ((range q ×ˢ range q).filter fun x => x.1 ≠ x.2 ∧ pidx q x.1 x.2 = k).card = 2

theorem qFacts8 : QFacts 8 := ⟨by decide, by decide, by decide, by decide⟩

theorem qFacts9 : QFacts 9 := ⟨by decide, by decide, by decide, by decide⟩

theorem pidx_comm (q i j : ℕ) (h : i ≠ j) : pidx q i j = pidx q j i := by
  unfold pidx; split_ifs <;> omega

theorem mem_pairList {q i j : ℕ} : (i, j) ∈ pairList q ↔ i < j ∧ j < q := by
  simp only [pairList, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_range',
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, x, ⟨y, hy, rfl⟩, rfl, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨i, by omega, j, ⟨j - (i + 1), by omega, by omega⟩, rfl, rfl⟩

theorem getD_pairList_lt (q k : ℕ) (hq : 0 < q) :
    ((pairList q).getD k (0, 0)).1 < q ∧ ((pairList q).getD k (0, 0)).2 < q := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (pairList q)[k]? with
  | none => simp [hq]
  | some x =>
    have hx := mem_pairList.1 (List.mem_of_getElem? h)
    simp only [Option.getD_some]; omega

/-! ## The bit sequence of a relation -/

section Rel

variable {α : Type*} (R : α → α → Prop) [DecidableRel R]

/-- The bit sequence of the graph on `0, …, q-1` in which `i` and `j` are joined when
`R (g i) (g j)`. -/
def bitsR (q : ℕ) (g : ℕ → α) (k : ℕ) : Bool :=
  decide (R (g ((pairList q).getD k (0, 0)).1) (g ((pairList q).getD k (0, 0)).2))

variable {R}

theorem bitsR_pidx {q : ℕ} (hF : QFacts q) (hR : ∀ x y, R x y → R y x) (g : ℕ → α) {i j : ℕ}
    (hi : i < q) (hj : j < q) (hij : i ≠ j) :
    bitsR R q g (pidx q i j) = decide (R (g i) (g j)) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · simp only [bitsR, hF.get i hi j hj h]
  · rw [pidx_comm q i j hij]
    simp only [bitsR, hF.get j hj i hi h]
    exact decide_eq_decide.2 ⟨hR _ _, hR _ _⟩

theorem adjF_bitsR {q : ℕ} (hF : QFacts q) (hR : ∀ x y, R x y → R y x) (g : ℕ → α) {i j : ℕ}
    (hi : i < q) (hj : j < q) : adjF q (bitsR R q g) i j = true ↔ i ≠ j ∧ R (g i) (g j) := by
  by_cases hij : i = j
  · subst hij; simp [adjF]
  · simp [adjF, hij, bitsR_pidx hF hR g hi hj hij]

theorem bitsR_congr {q : ℕ} (hF : QFacts q) {g g' : ℕ → α} (h : ∀ n < q, g n = g' n) :
    bitsR R q g = bitsR R q g' := by
  funext k
  obtain ⟨h1, h2⟩ := getD_pairList_lt q k hF.pos
  simp only [bitsR, h _ h1, h _ h2]

theorem code_bitsR {q : ℕ} (hF : QFacts q) (hR : ∀ x y, R x y → R y x) (g : ℕ → α)
    {σ : ℕ → ℕ} (hσ : ∀ i < q, σ i < q) (hinj : ∀ i < q, ∀ j < q, σ i = σ j → i = j) :
    code q (bitsR R q g) σ = code q (bitsR R q (g ∘ σ)) id := by
  unfold code
  congr 1
  apply List.map_congr_left
  rintro ⟨i, j⟩ hij
  obtain ⟨h1, h2⟩ := mem_pairList.1 hij
  have hne : σ i ≠ σ j := fun e => by have := hinj i (by omega) j h2 e; omega
  simp only [id]
  rw [bitsR_pidx hF hR g (hσ i (by omega)) (hσ j h2) hne,
    bitsR_pidx hF hR (g ∘ σ) (by omega) h2 (by omega)]
  rfl

/-- The extension of a labelling of `Fin q` to `ℕ`. -/
def extL {q : ℕ} (hq : 0 < q) (h : Fin q → α) (n : ℕ) : α :=
  if hn : n < q then h ⟨n, hn⟩ else h ⟨0, hq⟩

/-- **Orderly generation**: some relabelling of a labelling is lexicographically largest. -/
theorem exists_lexMax {q : ℕ} (hF : QFacts q) (hR : ∀ x y, R x y → R y x) (g₀ : Fin q → α) :
    ∃ π : Equiv.Perm (Fin q), ∀ σ : ℕ → ℕ, (∀ i < q, σ i < q) →
      (∀ i < q, ∀ j < q, σ i = σ j → i = j) →
        code q (bitsR R q (extL hF.pos (g₀ ∘ π))) σ ≤
          code q (bitsR R q (extL hF.pos (g₀ ∘ π))) id := by
  obtain ⟨π, -, hπ⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin q)))
    (fun π => code q (bitsR R q (extL hF.pos (g₀ ∘ π))) id) Finset.univ_nonempty
  refine ⟨π, fun σ hσ hinj => ?_⟩
  let τ : Fin q → Fin q := fun i => ⟨σ i, hσ i i.2⟩
  have hτ : Function.Injective τ := fun i j h =>
    Fin.ext (hinj i i.2 j j.2 (congrArg Fin.val h))
  let τe : Equiv.Perm (Fin q) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)
  have key : bitsR R q (extL hF.pos (g₀ ∘ π) ∘ σ) = bitsR R q (extL hF.pos (g₀ ∘ (τe.trans π))) :=
    bitsR_congr hF fun n hn => by
      simp only [extL, Function.comp, hn, hσ n hn, dite_true]
      rfl
  rw [code_bitsR hF hR _ hσ hinj, key]
  exact hπ _ (Finset.mem_univ _)

end Rel

/-! ## Degrees and edges -/

theorem sum_deg_eq {q : ℕ} (hF : QFacts q) (b : ℕ → Bool) :
    ∑ v ∈ range q, ((range q).filter fun u => adjF q b v u = true).card =
      2 * ((range (nP q)).filter fun k => b k = true).card := by
  have h1 : ∑ v ∈ range q, ((range q).filter fun u => adjF q b v u = true).card =
      ((range q ×ˢ range q).filter fun x => adjF q b x.1 x.2 = true).card := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun v _ => card_filter _ _
  rw [h1, card_eq_sum_card_fiberwise (f := fun x => pidx q x.1 x.2) (t := range (nP q))]
  · rw [card_filter, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [filter_filter]
    by_cases hb : b k = true
    · simp only [hb, ite_true, mul_one]
      rw [← hF.fib k (mem_range.1 hk)]
      congr 1
      apply filter_congr
      rintro ⟨i, j⟩ _
      simp only [adjF, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hb⟩, h2⟩
    · simp only [hb, Bool.false_eq_true, ite_false, mul_zero]
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro ⟨i, j⟩ _ ⟨h1, h2⟩
      simp only [adjF, Bool.and_eq_true] at h1
      exact hb (h2 ▸ h1.2)
  · rintro ⟨i, j⟩ hx
    rw [mem_coe, mem_filter, mem_product, mem_range, mem_range] at hx
    rw [mem_coe]
    simp only [adjF, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hx
    exact mem_range.2 (hF.lt i hx.1.1 j hx.1.2 hx.2.1)

end SphericalRips.TightEnum
