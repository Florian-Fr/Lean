module

public import TopComb.LexShelling.RecursiveAtomOrder
public import TopComb.Shelling.PosetLabeling

/-!
# Lattices with a maximal chain of left modular elements

An element `m` of a lattice is *left modular* if `(x ⊔ m) ⊓ y = x ⊔ (m ⊓ y)` for all `x ≤ y`. Let
`L` be a finite lattice with a maximal chain `⊥ = m₀ < m₁ < ⋯ < mₙ = ⊤` of left modular elements.
The label of a covering relation `x ⋖ y` is the least `i` with `y ≤ x ⊔ mᵢ`. This is an EL-labeling,
so the order complex of the proper part of `L` is shellable; `L` need not be graded.

Examples are the supersolvable lattices of R. Stanley, in particular the lattices of the subgroups
of finite supersolvable groups, see `TopComb.ShellableLattices.SubgroupLattices`.

## Main results

* `TopComb.ShellableLattices.IsLeftModular`, `TopComb.ShellableLattices.IsLeftModularChain`: the
  definitions.
* `TopComb.ShellableLattices.IsLeftModularChain.isELLabeling`: **the labeling is an EL-labeling.**
* `TopComb.ShellableLattices.IsLeftModularChain.isNonpureShellable_orderComplex`: the order complex
  of the proper part is shellable.

## References

* A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
  (1980), 159–183.
* L. S.-C. Liu, *Left-modular elements and edge labellings*, PhD thesis, Michigan State University,
  1999.
* R. P. Stanley, *Supersolvable lattices*, Algebra Universalis 2 (1972), 197–217.
-/

@[expose] public section

open CategoryTheory TauCeti.AbstractSimplicialComplex

universe u

namespace TopComb.ShellableLattices

open AcyclicCat ArrowChain LexShelling

variable {L : Type u} [Lattice L]

/-- An element `m` of a lattice is **left modular** if `(x ⊔ m) ⊓ y = x ⊔ (m ⊓ y)` for all
`x ≤ y`. -/
def IsLeftModular (m : L) : Prop := ∀ ⦃x y : L⦄, x ≤ y → (x ⊔ m) ⊓ y = x ⊔ (m ⊓ y)

/-- In a modular lattice all elements are left modular. -/
theorem isLeftModular_of_isModularLattice [IsModularLattice L] (m : L) : IsLeftModular m :=
  fun _ _ h => sup_inf_assoc_of_le m h

variable [BoundedOrder L]

/-- The first `n + 1` members of the sequence `m` form a maximal chain from `⊥` to `⊤` that consists
of left modular elements. -/
structure IsLeftModularChain (m : ℕ → L) (n : ℕ) : Prop where
  /-- The chain starts with the least element. -/
  zero : m 0 = ⊥
  /-- The chain ends with the greatest element. -/
  last : m n = ⊤
  /-- Consecutive members are covering relations. -/
  covBy : ∀ i < n, m i ⋖ m (i + 1)
  /-- The members are left modular. -/
  isLeftModular : ∀ i ≤ n, IsLeftModular (m i)

omit [BoundedOrder L] in
/-- The labels: `chainLabel m x y` is the least number `i` with `y ≤ x ⊔ m i`. -/
noncomputable def chainLabel (m : ℕ → L) (x y : L) : ℕ := sInf {i | y ≤ x ⊔ m i}

namespace IsLeftModularChain

variable {m : ℕ → L} {n : ℕ} (h : IsLeftModularChain m n)
include h

theorem monotone {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : m i ≤ m j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.covBy j (by omega)).le

/-- For a covering relation `x ⋖ y` and `j ≤ n`, the label is at most `j` if and only if `m j ⊓ y`
does not lie below `x`. -/
theorem chainLabel_le_iff {x y : L} (hxy : x ⋖ y) {j : ℕ} (hj : j ≤ n) :
    chainLabel m x y ≤ j ↔ ¬ m j ⊓ y ≤ x := by
  have hset : ({i | y ≤ x ⊔ m i} : Set ℕ).Nonempty := ⟨n, by simp [h.last]⟩
  constructor
  · intro hle hmj
    have h₁ : y ≤ x ⊔ m (chainLabel m x y) := Nat.sInf_mem hset
    have h₂ : y ≤ x ⊔ m j := h₁.trans (sup_le_sup_left (h.monotone hle hj) x)
    have h₃ := h.isLeftModular j hj hxy.le
    rw [inf_eq_right.2 h₂, sup_eq_left.2 hmj] at h₃
    exact hxy.ne' h₃
  · intro hmj
    refine Nat.sInf_le ?_
    have h₁ : x ⊔ (m j ⊓ y) = y := (hxy.eq_or_eq le_sup_left
      (sup_le hxy.le inf_le_right)).resolve_left fun e => hmj (sup_eq_left.1 e)
    change y ≤ x ⊔ m j
    rw [← h₁]
    exact sup_le_sup_left inf_le_left x

/-- If `m i ⊓ z` does not lie below `b`, every maximal chain from `b` to `z` has a label that is at
most `i`. -/
theorem exists_label_le {b z : L} {i : ℕ} (hi : i ≤ n) (hb : ¬ m i ⊓ z ≤ b) (d : ArrowChain b z)
    (hd : d.IsSaturated) : ∃ l ∈ d.labels (edgeLabeling (chainLabel m)), l ≤ i := by
  induction d with
  | nil => exact absurd inf_le_right hb
  | @cons b c z f hf d ih =>
    have hbc : b ⋖ c := (indecomposable_iff_covBy f).1 hd.1
    by_cases hc : m i ⊓ z ≤ c
    · refine ⟨chainLabel m b c, by simp [labels_cons], (h.chainLabel_le_iff hbc hi).2 fun hle => ?_⟩
      exact hb ((le_inf inf_le_left hc).trans hle)
    · obtain ⟨l, hl, hli⟩ := ih hc hd.2
      exact ⟨l, by rw [labels_cons]; exact List.mem_cons_of_mem _ hl, hli⟩

/-- **A maximal chain of left modular elements gives an EL-labeling** of a finite lattice. -/
theorem isELLabeling [Finite L] : IsELLabeling (edgeLabeling (chainLabel m)) := by
  classical
  refine isELLabeling_of_first_step fun x z hxz => ?_
  have hex : ∃ i, ¬ m i ⊓ z ≤ x := ⟨n, by rw [h.last, top_inf_eq]; exact hxz.not_ge⟩
  obtain ⟨i, hi, hmin⟩ : ∃ i, ¬ m i ⊓ z ≤ x ∧ ∀ j < i, m j ⊓ z ≤ x :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_not.1 (Nat.find_min hex hj)⟩
  have hin : i ≤ n := by
    by_contra hin
    exact hxz.not_ge (by simpa [h.last] using hmin n (by omega))
  cases i with
  | zero => exact absurd (by simp [h.zero]) hi
  | succ i =>
    have hprev := hmin i (Nat.lt_succ_self i)
    have hcov := h.covBy i (by omega)
    set a := x ⊔ (m (i + 1) ⊓ z) with ha
    have haz : a ≤ z := sup_le hxz.le inf_le_right
    have hxa : x ⋖ a := by
      refine ⟨left_lt_sup.2 hi, fun w hxw hwa => ?_⟩
      have hle : m i ⊔ (m (i + 1) ⊓ w) ≤ m (i + 1) := sup_le hcov.le inf_le_left
      rcases hcov.eq_or_eq le_sup_left hle with e | e
      · -- `m (i + 1) ⊓ w ≤ m i`, so `w ≤ x`
        have h₁ : m (i + 1) ⊓ w ≤ x :=
          (le_inf (sup_eq_left.1 e) (inf_le_right.trans (hwa.le.trans haz))).trans hprev
        have h₂ := h.isLeftModular (i + 1) hin hxw.le
        rw [sup_eq_left.2 h₁, inf_eq_right.2 (hwa.le.trans (sup_le_sup_left inf_le_left x))] at h₂
        exact hxw.ne' h₂
      · -- `m (i + 1) ⊓ z ≤ w`, so `a ≤ w`
        have h₁ : m (i + 1) ⊓ w ≤ m (i + 1) ⊓ z := inf_le_inf_left _ (hwa.le.trans haz)
        have h₂ := h.isLeftModular i (by omega) h₁
        rw [sup_comm, e, inf_eq_right.2 inf_le_left] at h₂
        have h₃ : m (i + 1) ⊓ z ≤ w := by
          rw [h₂]
          exact sup_le inf_le_right ((inf_le_inf_left _ inf_le_right).trans (hprev.trans hxw.le))
        exact hwa.not_ge (sup_le hxw.le h₃)
    have hxa' : chainLabel m x a ≤ i + 1 := (h.chainLabel_le_iff hxa hin).2 fun hle =>
      hi ((le_inf inf_le_left le_sup_right).trans hle)
    refine ⟨a, hxa, haz, fun b hab hbz => ?_, fun b hxb hbz hba => ?_⟩
    · refine hxa'.trans_lt (not_le.1 fun hle => ?_)
      exact (h.chainLabel_le_iff hab hin).1 hle ((inf_le_inf_left _ hbz).trans le_sup_right)
    · have hlt : i + 1 < chainLabel m x b := not_le.1 fun hle => by
        have h₁ := (h.chainLabel_le_iff hxb hin).1 hle
        have h₂ : x ⊔ (m (i + 1) ⊓ b) = b := (hxb.eq_or_eq le_sup_left
          (sup_le hxb.le inf_le_right)).resolve_left fun e => h₁ (sup_eq_left.1 e)
        have h₃ : b ≤ a := h₂ ▸ sup_le_sup_left (inf_le_inf_left _ hbz) x
        exact hba ((hxa.eq_or_eq hxb.le h₃).resolve_left hxb.ne')
      refine ⟨hxa'.trans_lt hlt, fun d hd => ?_⟩
      obtain ⟨l, hl, hli⟩ := h.exists_label_le hin (b := b) (fun hle => hba
        ((hxb.eq_or_eq hxa.le (sup_le hxb.le hle)).resolve_left hxa.ne').symm) d hd
      exact ⟨l, hl, fun hlt' => absurd (hlt.trans hlt') (not_lt.2 hli)⟩

/-- **Finite lattices with a maximal chain of left modular elements are shellable**: this holds for
the order complex of the proper part, which is not necessarily pure. -/
theorem isNonpureShellable_orderComplex [Finite L] {P : Type u} [PartialOrder P] [Nonempty P]
    {ι : P ↪o L} (hι : ∀ x, (∃ p, ι p = x) ↔ x ≠ ⊥ ∧ x ≠ ⊤) :
    IsNonpureShellable (orderComplex P).toPreAbstractSimplicialComplex :=
  isNonpureShellable_orderComplex_of_hasImprovements hι h.isELLabeling.hasImprovements

end IsLeftModularChain

end TopComb.ShellableLattices
