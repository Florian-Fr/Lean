module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

/-!
# Counting colorings of the maxima of a matrix, arXiv:0804.1361, §6

There is a distinguished column and a group of `r` columns per row. The
distinguished column and the group of the homogenizing row have fixed colors.
The ordering of the other groups records one permutation per coordinate.
-/

@[expose] public section
noncomputable section
namespace TopComb.MaxPlus
open Equiv Finset
open scoped Classical
variable {D : Type} {r : ℕ}

/-- One distinguished column and `r` matched columns per homogeneous coordinate. -/
abbrev Slot (D : Type) (r : ℕ) := Option (Option D × Fin r)

/-- A fixed column of each color, independent of the choice of permutations. -/
def anchor (D : Type) : Fin (r+1) → Slot D r := Fin.cases none (fun t => some (none,t))

/-- Colors obtained by omitting `g i` from the group at row `i`. -/
def label (σ : D → Perm (Fin r)) (g : D → Fin (r+1)) : Slot D r → Fin (r+1)
  | none => 0
  | some (none,t) => t.succ
  | some (some i,t) => swap 0 (g i) (σ i t).succ

@[simp] theorem label_anchor (σ : D → Perm (Fin r)) (g : D → Fin (r+1)) (k) :
    label σ g (anchor D k) = k := by
  cases k using Fin.cases <;> simp [anchor, label]

private theorem other (σ : Perm (Fin r)) (a k : Fin (r+1)) (hne : k ≠ a) :
    ∃ t, swap 0 a (σ t).succ = k := by
  have hn : swap 0 a k ≠ 0 := by
    intro h
    exact hne ((swap 0 a).injective (h.trans (swap_apply_right _ _).symm))
  obtain ⟨t,ht⟩ := Fin.exists_succ_eq_of_ne_zero hn
  exact ⟨σ.symm t, by simp [ht]⟩

theorem label_inj {σ τ : D → Perm (Fin r)} {g h : D → Fin (r+1)}
    (he : label σ g = label τ h) : σ = τ := by
  funext i
  have hf (t) : swap 0 (g i) (σ i t).succ = swap 0 (h i) (τ i t).succ :=
    congrFun he (some (some i,t))
  have hg : g i = h i := by
    by_contra hne
    obtain ⟨t,ht⟩ := other (τ i) (h i) (g i) hne
    have := (swap 0 (g i)).injective ((hf t).trans (ht.trans (swap_apply_left _ _).symm))
    exact Fin.succ_ne_zero _ this
  apply Equiv.ext
  intro t
  exact Fin.succ_injective _ ((swap 0 (h i)).injective (by simpa [hg] using hf t))

private def known (s : Finset D) : Slot D r → Prop
  | none => True
  | some (none,_) => True
  | some (some i,_) => i ∈ s

variable [Fintype D]

private theorem extend [NeZero r] (R : Option D → Slot D r → Prop)
    (hp : ∀ k, ∃ p : Perm (Slot D r), p none = k ∧ ∀ x, R x.1 (p (some x)))
    (s : Finset D) (hs : s ≠ univ) :
    ∃ i ∉ s, ∃ u, known s u ∧ R (some i) u := by
  have hex : ∃ i, i ∉ s := by
    by_contra! h
    exact hs (eq_univ_of_forall h)
  obtain ⟨i,hi⟩ := hex
  let u : Slot D r := some (some i,0)
  obtain ⟨p,he,hp⟩ := hp u
  let T := univ.filter fun v : Slot D r => ¬ known s v
  have hu : u ∈ T := mem_filter.mpr ⟨mem_univ _,hi⟩
  by_contra! h
  have hm : Set.MapsTo p (T : Set _) (T : Set _) := by
    rintro (_|⟨(_|j),t⟩) hx
    · exact ((mem_filter.mp hx).2 trivial).elim
    · exact ((mem_filter.mp hx).2 trivial).elim
    · have hj : j ∉ s := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _, fun hy => h j hj _ hy (hp (some j,t))⟩
  obtain ⟨v,hv,hv'⟩ := surjOn_of_injOn_of_card_le p hm p.injective.injOn le_rfl hu
  have : v = none := p.injective (hv'.trans he.symm)
  exact (mem_filter.mp hv).2 (by rw [this]; trivial)

/-- The multiplicity step of Theorem 12 in arXiv:0804.1361. For each prescribed
ordering in each variable group, all colors occur at every row. -/
theorem exists_label [NeZero r] (R : Option D → Slot D r → Prop)
    (hr : R none none) (ho : ∀ i t, R i (some (i,t)))
    (hp : ∀ k, ∃ p : Perm (Slot D r), p none = k ∧ ∀ x, R x.1 (p (some x)))
    (σ : D → Perm (Fin r)) :
    ∃ g, ∀ i k, ∃ u, R i u ∧ label σ g u = k := by
  let P (s : Finset D) := ∃ g : D → Fin (r+1), ∀ i ∈ s, ∀ k,
    ∃ u, known s u ∧ R (some i) u ∧ label σ g u = k
  let A := univ.filter P
  have ha : A.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, fun _ => 0,
    fun i hi => (notMem_empty i hi).elim⟩⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image A card ha
  obtain ⟨g,hg⟩ := (mem_filter.mp hs).2
  have hs' : s = univ := by
    by_contra hne
    obtain ⟨j,hj,u,hu,hrj⟩ := extend R hp s hne
    let f := Function.update g j (label σ g u)
    have h (v : Slot D r) (hv : known s v) :
        known (insert j s) v ∧ label σ f v = label σ g v := by
      rcases v with (_|⟨(_|i),t⟩)
      · exact ⟨trivial,rfl⟩
      · exact ⟨trivial,rfl⟩
      · have hi : i ∈ s := hv
        have hij : i ≠ j := fun e => hj (e ▸ hi)
        exact ⟨mem_insert_of_mem hi, by simp [label, f, hij]⟩
    suffices P (insert j s) by
      exact (not_le_of_gt (card_lt_card (ssubset_insert hj)))
        (hmax _ (mem_filter.mpr ⟨mem_univ _,this⟩))
    refine ⟨f, fun i hi k => ?_⟩
    rcases mem_insert.mp hi with rfl|hi
    · by_cases hk : k = f i
      · exact ⟨u,(h u hu).1,hrj,(h u hu).2.trans (by simp [hk,f])⟩
      obtain ⟨t,ht⟩ := other (σ i) (f i) k hk
      exact ⟨some (some i,t), mem_insert_self .., ho _ _, ht⟩
    · obtain ⟨v,hv,hrv,hk⟩ := hg i hi k
      exact ⟨v,(h v hv).1,hrv,(h v hv).2.trans hk⟩
  refine ⟨g, fun i k => ?_⟩
  cases i with
  | none =>
    refine ⟨anchor D k, ?_, label_anchor ..⟩
    cases k using Fin.cases
    · exact hr
    · exact ho _ _
  | some i =>
    obtain ⟨u,_,hu,he⟩ := hg i (hs' ▸ mem_univ i) k
    exact ⟨u,hu,he⟩

end TopComb.MaxPlus
