module

public import TopComb.BigradedAlgorithm.Relabel

/-! # Exactness and minimality after simultaneous cancellation -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

namespace Cancellation

variable [Fintype I] [Fintype J] (P : Boundary K I J)
  (hs : Separate P.row P.rel P.mat) {g : Grade}

include hs

theorem lift {x : I → K} (hx : x ∈ piece K P.row g)
    {y : Subtype (cols P) → K} (hy : y ∈ piece K (trim P).rel g)
    (he : ∀ i : Subtype (rows P), ((trim P).mat *ᵥ y) i = x i.val) :
    ∃ z ∈ piece K P.rel g, (full P).mat *ᵥ z = x ∧
      ∀ j : Subtype (cols P), z j.val = y j := by
  have hy' : pad (cols P) y ∈ piece K P.rel g := pad_mem hy
  have hmem := (piece K P.row g).sub_mem hx ((full P).graded.mulVec hy')
  have hz (i) (hi : rows P i) : (x - (full P).mat *ᵥ pad (cols P) y) i = 0 := by
    have hl := he ⟨i, hi⟩
    rw [trim_apply] at hl
    exact sub_eq_zero.mpr hl.symm
  obtain ⟨u, ⟨hu, hu'⟩, he'⟩ := removed_image hs hmem hz
  refine ⟨u + pad (cols P) y, (piece K P.rel g).add_mem hu hy', ?_, ?_⟩
  · rw [mulVec_add]
    exact (eq_sub_iff_add_eq.mp he')
  intro j
  rw [Pi.add_apply, hu' _ j.2, zero_add, pad_val]

/-- Theorem 13, preservation of the cokernel when matched rows and columns
are removed. -/
def quotient {V : Persistence K} (pr : (full P).Presentation V) :
    (trim P).Presentation V where
  proj g := (pr.proj g).comp (embed (rows P))
  natural h x hx := pr.natural h _ (pad_mem hx)
  onto g v := by
    obtain ⟨x, hx, rfl⟩ := pr.onto g v
    let y := fun i : Subtype (rows P) => x i.val
    have hy : y ∈ piece K (P.row ∘ Subtype.val) g := unpad_mem hx
    have hxy := (piece K P.row g).sub_mem (pad_mem hy) hx
    have he : ∀ i, rows P i → (pad (rows P) y - x) i = 0 :=
      fun i hi => sub_eq_zero.mpr (pad_val y ⟨i, hi⟩)
    obtain ⟨z, ⟨hz, _⟩, he'⟩ := removed_image hs hxy he
    refine ⟨y, hy, ?_⟩
    change pr.proj g (pad (rows P) y) = pr.proj g x
    rw [← sub_eq_zero, ← map_sub, pr.exact_at _ _ hxy]
    exact ⟨z, hz, he'⟩
  exact_at g x hx := by
    change pr.proj g (pad (rows P) x) = 0 ↔ _
    have hx' : pad (rows P) x ∈ piece K P.row g := pad_mem hx
    rw [pr.exact_at g _ hx']
    constructor
    · rintro ⟨y, hy, he⟩
      refine ⟨fun j => y j.val, unpad_mem hy, ?_⟩
      funext i
      rw [trim_apply]
      exact (stripped_forget hs y i.2).symm.trans
        ((congrFun he i.val).trans (pad_val _ i))
    · rintro ⟨y, hy, he⟩
      obtain ⟨z, hz, hz', _⟩ := lift P hs hx' hy (fun i => by rw [he, pad_val])
      exact ⟨z, hz, hz'⟩

theorem minimal (hi : NoRedundancy P.mat P.rel) : (trim P).Minimal where
  strict i j he := stripped_zero P.graded hs i.2 j.val he
  irredundant j x hx hz := by
    obtain ⟨z, hmem, he, he'⟩ := lift P hs
      ((piece K P.row ((trim P).rel j)).zero_mem) hx (fun i => congrFun hz i)
    have hzero := (below_iff.mp (full_irredundant P hi hmem he)).2 j.val rfl
    exact (he' j).symm.trans hzero

end Cancellation

end TopComb.BigradedAlgorithm
