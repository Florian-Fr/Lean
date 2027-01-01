module

public import TopComb.BigradedAlgorithm.Sorting

/-! # Free graded kernel and coordinate maps -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

variable [Fintype I] [Fintype J] [Fintype L]

/-- A basis of the kernel, with ambient coordinates and both ordered pivots. -/
structure Kernel (A : Matrix I J K) (b : J → Grade) (L : Type) [Fintype L] where
  /-- Kernel columns. -/
  mat : Matrix J L K
  /-- A left inverse defined also off the nullspace. -/
  coords : Matrix L J K
  /-- The two pivot rows. -/
  tips : Tips mat b
  left : ∀ x, coords *ᵥ mat *ᵥ x = x
  right : ∀ x, A *ᵥ x = 0 → mat *ᵥ coords *ᵥ x = x
  null : ∀ x, A *ᵥ mat *ᵥ x = 0

/-- Algorithm 2. The output labels are the zero-column indices of the first pass. -/
def kernel (reduce : Reducer K) (A : Matrix I J K) (b : J → Grade) :
    Σ P : J → Prop, Kernel A b (Subtype P) := by
  letI := (byGrade (fun _ : I => (0, 0))).ord
  letI := (byGrade b).ord
  let o := byGrade (Prod.swap ∘ b)
  let r := reduce A
  let s : First.Second r o :=
    @reduce J (Subtype (First.zero r)) _ _ o.ord _ (First.Z r)
  exact ⟨First.zero r, First.basis r s, First.coeff r s,
    ⟨Subtype.val, fun j => (First.colex_exists r s j).choose,
      First.lex_pivot r s, fun j => (First.colex_exists r s j).choose_spec,
      First.lex_reduced r s, First.colex_reduced r s⟩,
    First.basis_left r s, First.basis_right r s, First.basis_null r s⟩

namespace Kernel

omit [Fintype I]

variable {A : Matrix I J K} {b : J → Grade} (H : Kernel A b L)

theorem injective : Function.Injective H.mat.mulVec := by
  intro x y he
  exact (H.left x).symm.trans ((congrArg H.coords.mulVec he).trans (H.left y))

theorem coordinates {x : J → K} {g : Grade} (hx : x ∈ piece K b g) (hz : A *ᵥ x = 0) :
    H.coords *ᵥ x ∈ piece K H.tips.deg g :=
  H.tips.reflects (by rwa [H.right _ hz])

/-- Theorem 9. At every grade the available basis columns give unique coordinates. -/
theorem graded_basis (g : Grade) (x : J → K) :
    (x ∈ piece K b g ∧ A *ᵥ x = 0) ↔
      ∃! y, y ∈ piece K H.tips.deg g ∧ H.mat *ᵥ y = x := by
  constructor
  · rintro ⟨hx, hz⟩
    exact ⟨_, ⟨H.coordinates hx hz, H.right x hz⟩, fun _ hy =>
      H.injective (hy.2.trans (H.right x hz).symm)⟩
  · rintro ⟨y, ⟨hy, rfl⟩, _⟩
    exact ⟨H.tips.graded.mulVec hy, H.null y⟩

end Kernel

end TopComb.BigradedAlgorithm
