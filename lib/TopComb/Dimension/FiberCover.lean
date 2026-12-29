module

public import TopComb.Dimension.Covering
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Coverings of fibers and covering dimension

Let `f : X → Y` be a continuous map from a compact space to a Hausdorff space of
covering dimension at most `k`. If every fiber is contained in the union of at most
`t` members of a finite family of open sets, then there is an open refinement of that
family of order at most `t (k + 1)`. This is the cover construction used in Lemma 2
and Theorem 5 of P. Soberón, *Tverberg cores and Kalai's cascade conjecture*,
arXiv:2605.21305v2.
-/

noncomputable section
open Set Finset

namespace TopComb

/-- An open cover of each fiber by at most `t` members of a fixed family gives an open
cover of the domain of order at most `t (k+1)`, refining that family. -/
theorem exists_refinement_of_fiber_cover {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {ι : Type*} [Fintype ι] {f : X → Y} (hf : Continuous f)
    {k t : ℕ} (hdim : CoveringDimLE Y k)
    (O : ι → Set X) (ho : ∀ i, IsOpen (O i))
    (hcover : ∀ y, ∃ A : Finset ι, A.card ≤ t ∧ f ⁻¹' {y} ⊆ ⋃ i ∈ A, O i) :
    ∃ (κ : Type) (_ : Fintype κ) (W : κ → Set X) (l : κ → ι),
      (∀ j, IsOpen (W j)) ∧ (⋃ j, W j) = univ ∧
      (∀ j, W j ⊆ O (l j)) ∧
      (∀ x, {j | x ∈ W j}.encard ≤ t * (k + 1)) ∧
      ∀ x x', f x = f x' → (∀ i, x ∈ O i ↔ x' ∈ O i) →
        ∀ j, x ∈ W j ↔ x' ∈ W j := by
  classical
  let I := {A : Finset ι // A.card ≤ t}
  let U : I → Set Y := fun A => (f '' (⋃ i ∈ A.1, O i)ᶜ)ᶜ
  have huo : ∀ A, IsOpen (U A) := fun A =>
    ((isOpen_biUnion fun i _ => ho i).isClosed_compl.isCompact.image hf).isClosed.isOpen_compl
  have huc : ⋃ A, U A = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨A, hA, hAy⟩ := hcover y
    refine mem_iUnion.mpr ⟨⟨A, hA⟩, ?_⟩
    rintro ⟨x, hx, hxy⟩
    exact hx (hAy hxy)
  have hUsub (A : I) : f ⁻¹' U A ⊆ ⋃ i ∈ A.1, O i := by
    intro x hx
    by_contra h
    exact hx ⟨x, h, rfl⟩
  obtain ⟨κ, hκ, V, hvo, hvc, hvr, hvord⟩ := hdim.exists_refinement U huo huc
  let : Fintype κ := Fintype.ofFinite κ
  choose A hA using hvr
  let α := Σ j : κ, {i : ι // i ∈ (A j).1}
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let W₀ : α → Set X := fun p => f ⁻¹' V p.1 ∩ O p.2.1
  let W : Fin m → Set X := fun j => W₀ (e.symm j)
  refine ⟨Fin m, inferInstance, W, fun j => (e.symm j).2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ((hvo _).preimage hf).inter (ho _)
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hvc ▸ mem_univ (f x))
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hUsub (A j) (hA j hj))
    refine mem_iUnion.mpr ⟨e ⟨j, ⟨i, hi⟩⟩, ?_⟩
    change x ∈ W₀ (e.symm (e ⟨j, ⟨i, hi⟩⟩))
    rw [Equiv.symm_apply_apply]
    exact ⟨hj, hx⟩
  · exact fun j => inter_subset_right
  · intro x
    let B := univ.filter fun j : κ => f x ∈ V j
    let C := B.sigma fun j => (A j).1
    have hB : (B.card : ℕ∞) ≤ k + 1 := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (show (B : Set κ) = {j | f x ∈ V j} from by ext j; simp [B]) ▸ hvord (f x)
    have hC : C.card ≤ t * (k + 1) := by
      rw [Finset.card_sigma]
      calc
        ∑ j ∈ B, (A j).1.card ≤ ∑ _j ∈ B, t := Finset.sum_le_sum fun j _ => (A j).2
        _ = B.card * t := by simp
        _ ≤ t * (k + 1) := by
          rw [Nat.mul_comm t]
          exact Nat.mul_le_mul_right t (by exact_mod_cast hB)
    let ψ : Fin m → (Σ _ : κ, ι) := fun j => ⟨(e.symm j).1, (e.symm j).2.1⟩
    have hψ : Function.Injective ψ := by
      intro a b hab
      apply e.symm.injective
      unfold ψ at hab
      generalize ha : e.symm a = x at hab ⊢
      generalize hb : e.symm b = y at hab ⊢
      obtain ⟨i, u⟩ := x
      obtain ⟨j, v⟩ := y
      have hij : i = j := congrArg Sigma.fst hab
      subst j
      have huv : u.1 = v.1 := congrArg (fun z : Σ _ : κ, ι => z.2) hab
      obtain rfl := Subtype.ext huv
      rfl
    have hmaps : Set.MapsTo ψ {j | x ∈ W j} (C : Set (Σ _ : κ, ι)) := by
      intro j hj
      have hx : f x ∈ V (e.symm j).1 := hj.1
      exact Finset.mem_sigma.mpr ⟨by simpa [B, ψ] using hx, (e.symm j).2.2⟩
    exact (Set.encard_le_encard_of_injOn hmaps hψ.injOn).trans (by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hC)

  · intro x x' hxx' hOO j
    change (f x ∈ V (e.symm j).1 ∧ x ∈ O (e.symm j).2.1) ↔
      (f x' ∈ V (e.symm j).1 ∧ x' ∈ O (e.symm j).2.1)
    rw [hxx', hOO]

end TopComb
