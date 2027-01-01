module

public import TopComb.BigradedAlgorithm.Kernel
public import TopComb.BigradedReduction.Cokernel

/-! # Homology of two consecutive differentials and Algorithm 3 -/

@[expose] public section

noncomputable section

open Matrix Finset TopComb.PresentationReduction TopComb.BigradedReduction
open scoped Classical

namespace TopComb.BigradedAlgorithm

universe u

variable {K : Type u} [Field K] {I J L : Type}

open CategoryTheory TopComb.PersistenceModules

variable [Fintype J] [Fintype L] (A : Matrix I J K) (P : Boundary K J L)

/-- Cycles at the indicated grade of the free chain complex. -/
def cycles (g : Grade) := piece K P.row g ⊓ LinearMap.ker A.mulVecLin

/-- Boundaries in the cycle space. -/
def boundaries (g : Grade) : Submodule K (cycles A P g) :=
  (Submodule.map P.mat.mulVecLin (piece K P.rel g)).comap (cycles A P g).subtype

omit [Fintype L] in
theorem cycles_mono {g t : Grade} (h : g ≤ t) : cycles A P g ≤ cycles A P t :=
  fun _ hx => ⟨piece_mono h hx.1, hx.2⟩

theorem mem_boundaries (g : Grade) (x : cycles A P g) :
    x ∈ boundaries A P g ↔ ∃ y ∈ piece K P.rel g, P.mat *ᵥ y = x.val := Iff.rfl

/-- The homology structure map induced by the inclusions of cycle spaces. -/
def inclusion {g t : Grade} (h : g ≤ t) :
    (cycles A P g ⧸ boundaries A P g) →ₗ[K] (cycles A P t ⧸ boundaries A P t) :=
  (boundaries A P g).mapQ _ (Submodule.inclusion (cycles_mono A P h)) (by
    intro x hx
    obtain ⟨y, hy, he⟩ := (mem_boundaries A P g x).mp hx
    exact ⟨y, piece_mono h hy, he⟩)

/-- Homology of the incoming and outgoing matrices in coefficient coordinates. -/
def homology : Persistence K where
  obj g := ModuleCat.of K (cycles A P g ⧸ boundaries A P g)
  map h := ModuleCat.ofHom (inclusion A P (leOfHom h))
  map_id g := by ext x; rfl
  map_comp {g t s} h k := by ext x; rfl

variable {I' : Type} [Fintype I']

/-- The grade-wise presentation in the cycle basis. -/
def homPres (chain : A * P.mat = 0) (H : Kernel A P.row I') : Boundary K I' L where
  row := H.tips.deg
  rel := P.rel
  mat := H.coords * P.mat
  graded j := by
    rw [col_apply]
    apply H.coordinates (P.graded j)
    rw [← col_apply, chain]
    rfl

/-- Express coefficient vectors in the cycle basis at a given grade. -/
def expand (H : Kernel A P.row I') (g : Grade) :
    piece K H.tips.deg g →ₗ[K] cycles A P g :=
  (H.mat.mulVecLin.comp (piece K H.tips.deg g).subtype).codRestrict _
    (fun x => ⟨H.tips.graded.mulVec x.2, H.null _⟩)

/-- Theorem 10. The presentation represents the quotient of cycles by boundaries,
including all its structure maps. -/
def presentation (chain : A * P.mat = 0) (H : Kernel A P.row I') :
    (homPres A P chain H).Presentation (homology A P) where
  proj g := (boundaries A P g).mkQ.comp
    ((expand A P H g).comp (Boundary.truncate H.tips.deg g))
  natural {g t} h x hx := by
    change inclusion A P h ((boundaries A P g).mkQ
      (expand A P H g (Boundary.truncate H.tips.deg g x))) =
      (boundaries A P t).mkQ (expand A P H t (Boundary.truncate H.tips.deg t x))
    change x ∈ piece K H.tips.deg g at hx
    rw [Boundary.truncate_eq hx, Boundary.truncate_eq (piece_mono h hx)]
    rfl
  onto g v := by
    obtain ⟨x, rfl⟩ := (boundaries A P g).mkQ_surjective v
    have hx := H.coordinates x.2.1 x.2.2
    refine ⟨_, hx, congrArg (boundaries A P g).mkQ ?_⟩
    change expand A P H g (Boundary.truncate _ _ _) = x
    rw [Boundary.truncate_eq hx]
    exact Subtype.ext (H.right _ x.2.2)
  exact_at g x hx := by
    change x ∈ piece K H.tips.deg g at hx
    change (boundaries A P g).mkQ (expand A P H g
      (Boundary.truncate H.tips.deg g x)) = 0 ↔
      ∃ y ∈ piece K P.rel g, (H.coords * P.mat) *ᵥ y = x
    rw [Boundary.truncate_eq hx]
    refine (Submodule.Quotient.mk_eq_zero (boundaries A P g)).trans ?_
    rw [mem_boundaries]
    change (∃ y ∈ piece K P.rel g, P.mat *ᵥ y = H.mat *ᵥ x) ↔ _
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, by rw [← mulVec_mulVec, he, H.left]⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, hy, ?_⟩
      rw [← mulVec_mulVec, H.right _ (by rw [mulVec_mulVec, chain, zero_mulVec])]

/-- Every vector is a cycle for the zero differential. -/
def zeroExpand (g : Grade) : piece K P.row g →ₗ[K] cycles (0 : Matrix I J K) P g :=
  Submodule.inclusion (fun x hx => ⟨hx, show (0 : Matrix I J K) *ᵥ x = 0 from zero_mulVec _⟩)

/-- In the zero outgoing case the module reduces to the original cokernel. -/
def zeroPresentation :
    P.Presentation (homology (0 : Matrix I J K) P) where
  proj g := (boundaries (0 : Matrix I J K) P g).mkQ.comp
    ((zeroExpand P g).comp (Boundary.truncate _ _))
  natural {g t} h x hx := by
    change inclusion (0 : Matrix I J K) P h ((boundaries (0 : Matrix I J K) P g).mkQ
      (zeroExpand P g (Boundary.truncate P.row g x))) =
      (boundaries (0 : Matrix I J K) P t).mkQ (zeroExpand P t (Boundary.truncate P.row t x))
    rw [Boundary.truncate_eq hx, Boundary.truncate_eq (piece_mono h hx)]
    rfl
  onto g v := by
    obtain ⟨x, rfl⟩ := (boundaries (0 : Matrix I J K) P g).mkQ_surjective v
    refine ⟨_, x.2.1, congrArg (boundaries (0 : Matrix I J K) P g).mkQ ?_⟩
    simp only [LinearMap.comp_apply, Boundary.truncate_eq x.2.1]
    rfl
  exact_at g x hx := by
    change (boundaries (0 : Matrix I J K) P g).mkQ
      (zeroExpand P g (Boundary.truncate P.row g x)) = 0 ↔ _
    rw [Boundary.truncate_eq hx]
    exact Submodule.Quotient.mk_eq_zero _

end TopComb.BigradedAlgorithm
