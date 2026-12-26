module

public import Mathlib.Order.CompleteLattice.Chain
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.SupClosed
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Complete lattices and the fixed point property

A poset has the fixed point property if every order-preserving self-map has a fixed point.

* `TopComb.forall_exists_apply_eq_iff_forall_exists_isLUB`: **the theorem of A. C. Davis and
  A. Tarski**: a lattice has the fixed point property if and only if it is complete, that is, every
  subset has a least upper bound.

Tarski proved that complete lattices have the fixed point property (`OrderHom.lfp` in Mathlib), and
Davis proved the converse: in a lattice with a subset that has no least upper bound there are a
subset `C` in which all nonempty subsets have least elements and a subset `D` in which all nonempty
subsets have greatest elements such that no `x` satisfies `c ≤ x ≤ d` for all `c ∈ C` and `d ∈ D`.
The map that sends `x` to the least `c ∈ C` with `¬ c ≤ x`, if there is such a `c`, and otherwise to
the greatest `d ∈ D` with `¬ x ≤ d` is order-preserving and has no fixed points.

## References

* A. C. Davis, *A characterization of complete lattices*, Pacific J. Math. 5 (1955), 311–319.
* A. Tarski, *A lattice-theoretical fixpoint theorem and its applications*, Pacific J. Math. 5
  (1955), 285–309.
-/

@[expose] public section

namespace TopComb

/-- Every chain has a cofinal subset in which all nonempty subsets have least elements. -/
theorem exists_cofinal_subset_of_isChain {P : Type*} [PartialOrder P] {N : Set P}
    (hN : IsChain (· ≤ ·) N) : ∃ C ⊆ N, (∀ n ∈ N, ∃ c ∈ C, n ≤ c) ∧
      ∀ A ⊆ C, A.Nonempty → ∃ m ∈ A, ∀ a ∈ A, m ≤ a := by
  let R : P → P → Prop := WellOrderingRel
  have hR : WellFounded R := WellOrderingRel.isWellOrder.wf
  -- the elements that are larger than all elements of `N` before them in the well-order
  refine ⟨{x | x ∈ N ∧ ∀ y ∈ N, R y x → y < x}, fun x hx => hx.1, fun n hn => ?_,
    fun A hA hne => ?_⟩
  · obtain ⟨x, ⟨hx, hnx⟩, hmin⟩ := hR.has_min {x | x ∈ N ∧ n ≤ x} ⟨n, hn, le_rfl⟩
    refine ⟨x, ⟨hx, fun y hy hyx => ?_⟩, hnx⟩
    have h : ¬ n ≤ y := fun h => hmin y ⟨hy, h⟩ hyx
    exact (((hN.total hn hy).resolve_left h).lt_of_ne fun e => h e.ge).trans_le hnx
  · obtain ⟨m, hm, hmin⟩ := hR.has_min A hne
    refine ⟨m, hm, fun a ha => ?_⟩
    by_cases h : R m a
    · exact ((hA ha).2 m (hA hm).1 h).le
    · exact (Std.Trichotomous.trichotomous (r := WellOrderingRel) m a h (hmin a ha)).le

section Lattice

variable {L : Type*} [Lattice L]

/-- In a subset `V` of a lattice that is closed under suprema of two elements there is a subset `C`
in which all nonempty subsets have least elements and such that every upper bound of `C` in `V` is
an upper bound of `V`. -/
theorem exists_subset_forall_le_of_supClosed {V : Set L} (hV : SupClosed V) :
    ∃ C ⊆ V, (∀ A ⊆ C, A.Nonempty → ∃ m ∈ A, ∀ a ∈ A, m ≤ a) ∧
      ∀ x ∈ V, (∀ c ∈ C, c ≤ x) → ∀ v ∈ V, v ≤ x := by
  have hM : IsMaxChain (· ≤ ·) (maxChain ((· ≤ ·) : V → V → Prop)) := maxChain_spec
  obtain ⟨C, hCN, hcof, hmin⟩ := exists_cofinal_subset_of_isChain
    (hM.1.image_of_map_rel (· ≤ ·) (· ≤ ·) Subtype.val fun _ _ h => h)
  refine ⟨C, fun c hc => ?_, hmin, fun x hx hCx v hv => ?_⟩
  · obtain ⟨y, -, rfl⟩ := hCN hc
    exact y.2
  · have hMx : ∀ y ∈ maxChain ((· ≤ ·) : V → V → Prop), (y : L) ≤ x := fun y hy => by
      obtain ⟨c, hc, hyc⟩ := hcof y ⟨y, hy, rfl⟩
      exact hyc.trans (hCx c hc)
    let w : V := ⟨x ⊔ v, hV hx hv⟩
    have hw : w ∈ maxChain ((· ≤ ·) : V → V → Prop) := by
      rw [hM.2 (hM.1.insert (a := w) fun y hy _ => .inr ((hMx y hy).trans le_sup_left))
        (Set.subset_insert _ _)]
      exact Set.mem_insert _ _
    exact le_sup_right.trans (hMx w hw)

/-- The dual statement for subsets that are closed under infima of two elements. -/
theorem exists_subset_forall_ge_of_infClosed {U : Set L} (hU : InfClosed U) :
    ∃ D ⊆ U, (∀ A ⊆ D, A.Nonempty → ∃ m ∈ A, ∀ a ∈ A, a ≤ m) ∧
      ∀ x ∈ U, (∀ d ∈ D, x ≤ d) → ∀ u ∈ U, x ≤ u :=
  exists_subset_forall_le_of_supClosed (L := Lᵒᵈ) (V := U) hU

/-- **The theorem of Davis**: if every order-preserving self-map of a lattice has a fixed point,
then every subset of the lattice has a least upper bound. -/
theorem exists_isLUB_of_forall_exists_apply_eq (h : ∀ f : L → L, Monotone f → ∃ x, f x = x)
    (S : Set L) : ∃ a, IsLUB S a := by
  classical
  by_contra! hS
  obtain ⟨D, hDU, hmax, hD⟩ := exists_subset_forall_ge_of_infClosed (U := upperBounds S)
    fun a ha b hb s hs => le_inf (ha hs) (hb hs)
  obtain ⟨C, hCV, hmin, hC⟩ := exists_subset_forall_le_of_supClosed (V := lowerBounds D)
    fun a ha b hb d hd => sup_le (ha hd) (hb hd)
  -- no element lies between `C` and `D`
  have hgap : ∀ x, (∀ c ∈ C, c ≤ x) → ∃ d ∈ D, ¬ x ≤ d := by
    intro x hCx
    by_contra! hxD
    have hSx : x ∈ upperBounds S := fun s hs => hC x (fun d hd => hxD d hd) hCx s
      fun d hd => hDU hd hs
    exact hS x ⟨hSx, fun u hu => hD x hSx hxD u hu⟩
  have h₁ (x : L) (hx : ∃ c ∈ C, ¬ c ≤ x) : ∃ m ∈ C, ¬ m ≤ x ∧ ∀ c ∈ C, ¬ c ≤ x → m ≤ c := by
    obtain ⟨m, ⟨hm, hmx⟩, hle⟩ := hmin {c | c ∈ C ∧ ¬ c ≤ x} (fun _ hc => hc.1) hx
    exact ⟨m, hm, hmx, fun c hc hcx => hle c ⟨hc, hcx⟩⟩
  have h₂ (x : L) (hx : ¬ ∃ c ∈ C, ¬ c ≤ x) : ∃ m ∈ D, ¬ x ≤ m ∧ ∀ d ∈ D, ¬ x ≤ d → d ≤ m := by
    push Not at hx
    obtain ⟨m, ⟨hm, hmx⟩, hle⟩ := hmax {d | d ∈ D ∧ ¬ x ≤ d} (fun _ hd => hd.1) (hgap x hx)
    exact ⟨m, hm, hmx, fun d hd hdx => hle d ⟨hd, hdx⟩⟩
  choose c hcC hcx hcle using h₁
  choose d hdD hdx hdle using h₂
  let f : L → L := fun x => if hx : ∃ c ∈ C, ¬ c ≤ x then c x hx else d x hx
  have hf : Monotone f := by
    intro x y hxy
    by_cases hy : ∃ c ∈ C, ¬ c ≤ y
    · have hx : ∃ c ∈ C, ¬ c ≤ x := hy.imp fun _ h => ⟨h.1, fun h' => h.2 (h'.trans hxy)⟩
      simp only [f, hx, hy, dite_true]
      exact hcle x hx _ (hcC y hy) fun h' => hcx y hy (h'.trans hxy)
    · by_cases hx : ∃ c ∈ C, ¬ c ≤ x
      · simp only [f, hx, hy, dite_true, dite_false]
        exact hCV (hcC x hx) (hdD y hy)
      · simp only [f, hx, hy, dite_false]
        exact hdle y hy _ (hdD x hx) fun h' => hdx x hx (hxy.trans h')
  obtain ⟨x, hx⟩ := h f hf
  by_cases hx' : ∃ c ∈ C, ¬ c ≤ x
  · simp only [f, hx', dite_true] at hx
    exact hcx x hx' hx.le
  · simp only [f, hx', dite_false] at hx
    exact hdx x hx' hx.ge

/-- **The theorem of A. C. Davis and A. Tarski**: a lattice is complete if and only if every
order-preserving self-map of the lattice has a fixed point. -/
theorem forall_exists_apply_eq_iff_forall_exists_isLUB :
    (∀ f : L → L, Monotone f → ∃ x, f x = x) ↔ ∀ S : Set L, ∃ a, IsLUB S a := by
  refine ⟨exists_isLUB_of_forall_exists_apply_eq, fun h f hf => ?_⟩
  obtain ⟨a, ha⟩ := h {x | x ≤ f x}
  have hle : a ≤ f a := ha.2 fun x hx => le_trans hx (hf (ha.1 hx))
  exact ⟨a, le_antisymm (ha.1 (hf hle)) hle⟩

end Lattice

end TopComb
