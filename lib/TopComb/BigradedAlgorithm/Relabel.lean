module

public import TopComb.BigradedAlgorithm.Preprocess

/-! # Changing the target of a presentation and restricting its labels -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

namespace Cancellation

variable [Fintype I] [Fintype J] (P : Boundary K I J)

/-- Target expressed in the basis of matched columns. -/
def full : Boundary K I J where
  row := P.row
  rel := P.rel
  mat := stripped P.row P.rel P.mat
  graded := stripped_graded P.graded

theorem full_irredundant (hi : NoRedundancy P.mat P.rel) :
    NoRedundancy (full P).mat P.rel := by
  intro g x hx hz
  apply hi hx
  change (inverse (targetChange P.graded).mat * P.mat) *ᵥ x = 0 at hz
  rw [← mulVec_mulVec] at hz
  exact (inverse_right (targetChange P.graded).inj _).symm.trans
    (by rw [hz, mulVec_zero])

/-- The quotient maps in the new target basis. -/
def fullPresentation {V : Persistence K} (pr : P.Presentation V) :
    (full P).Presentation V where
  proj g := (pr.proj g).comp (targetChange P.graded).mat.mulVecLin
  natural h x hx := pr.natural h _ ((targetChange P.graded).graded.mulVec hx)
  onto g v := by
    let C := targetChange P.graded
    obtain ⟨x, hx, he⟩ := pr.onto g v
    refine ⟨_, C.inv_mem hx, ?_⟩
    change pr.proj g (C.mat *ᵥ inverse C.mat *ᵥ x) = v
    rw [inverse_right C.inj, he]
  exact_at g x hx := by
    let C := targetChange P.graded
    change pr.proj g (C.mat *ᵥ x) = 0 ↔
      ∃ y ∈ piece K P.rel g, (inverse C.mat * P.mat) *ᵥ y = x
    rw [pr.exact_at g _ (C.graded.mulVec hx)]
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, by rw [← mulVec_mulVec, he, inverse_left C.inj]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by rw [← mulVec_mulVec, inverse_right C.inj]⟩

/-- Rows after cancellation. -/
def rows := keepRow P.row P.rel P.mat

/-- Columns after cancellation. -/
def cols := keepCol P.row P.rel P.mat

/-- Presentation after cancelling all equal-grade pairs. -/
def trim : Boundary K (Subtype (rows P)) (Subtype (cols P)) where
  row := P.row ∘ Subtype.val
  rel := P.rel ∘ Subtype.val
  mat := restrictRows (rows P) (select (full P).mat (cols P))
  graded j i hi := (full P).graded j.val i.val hi

theorem trim_apply (x : Subtype (cols P) → K) (i : Subtype (rows P)) :
    ((trim P).mat *ᵥ x) i = ((full P).mat *ᵥ pad (cols P) x) i.val := by
  exact congrFun (select_apply (full P).mat _ x) _

/-- Inclusion of the retained target coordinates. -/
def embed (Q : I → Prop) : (Subtype Q → K) →ₗ[K] (I → K) where
  toFun := pad Q
  map_add' x y := by ext i; by_cases h : Q i <;> simp [pad, h]
  map_smul' c x := by ext i; by_cases h : Q i <;> simp [pad, h]

end Cancellation

end TopComb.BigradedAlgorithm
