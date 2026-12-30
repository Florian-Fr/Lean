module

public import TopComb.BorelDiagonal.Gram.Clique
public import TopComb.ExteriorRank.RobustConicRank
public import TopComb.BorelDiagonal.SetChainBridge

/-!
# The cycle Gram matrix of a map of a skeleton

Let `S` be a finite face family and `truncated S D` its faces with at most `D` vertices. The
canonical coordinates of the cycle space of `S` in dimension `D - 1` (from `TopComb.ExteriorRank`)
define a linear map `basisChain` onto the `(D - 1)`-cycles of `truncated S D`. For a map `a` of
chains that is a chain map on the faces of `truncated S D` and preserves dimensions into a target
`T`, `actualB S D a f` is the Gram matrix of `f` evaluated on the images of the basis cycles. If `T`
carries a periodic diagonal class `u` of length `2(D - 1)`, the Gram matrix of `u 0` is symmetric
(`TopComb.BorelDiagonal.RobustAdapter.actualB_symm`), has rank at most the dimension of the homology
of `T` in degree `D - 1` (`TopComb.BorelDiagonal.RobustAdapter.actualB_rank`), and vanishes on the
boundaries of disjoint faces with `D + 1` vertices when `a` sends disjoint faces to chains supported
on disjoint faces (`TopComb.BorelDiagonal.RobustAdapter.actualB_C1`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp Matrix
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.RobustAdapter
open Gram
open ExteriorRank ExteriorRank.Ambient
variable {V W : Type*} [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W]

/-- The faces of `S` with at most `D` vertices. -/
def truncated (S : Set (Finset V)) (D : ℕ) : Set (Finset V) :=
 {s | s∈S ∧ s.card≤D}

omit [LinearOrder V] [Fintype V] in
theorem truncated_closed (S : Set (Finset V)) (hS : ClosedFaces S) (D : ℕ) :
 ClosedFaces (truncated S D) :=
 fun s hs t ht=>⟨hS s hs.1 t ht,(card_le_card ht).trans hs.2⟩

/-- The cycle with the given coordinates in the canonical basis of the cycles of `S`. -/
def basisChain (S : Set (Finset V)) (D : ℕ)
 (x : Fin (cycleDim (F:=F) S D)→F) : BorelDiagonal.Chains V :=
 (chainEquiv (F:=F) (α:=V)).symm (extendRow (canonicalCycleMatrix (F:=F) S D *ᵥ x))

theorem basisChain_grade (S : Set (Finset V)) (D : ℕ)
 (x : Fin (cycleDim (F:=F) S D)→F) :
 basisChain S D x∈chainGrade (truncated S D) D := by
 rw [chainGrade_iff]
 intro s hs
 have hz := Finsupp.mem_support_iff.mp hs
 by_contra h
 have hbad : ¬(s∈S ∧ s.card=D) := fun hh=>h ⟨⟨hh.1,by omega⟩,hh.2⟩
 simp [basisChain,chainEquiv_symm_apply,extendRow,hbad] at hz

theorem basisChain_bd (S : Set (Finset V)) (hS : ClosedFaces S) (D : ℕ)
 (x : Fin (cycleDim (F:=F) S D)→F) :
 chainBd (basisChain S D x)=0 := by
 have hr : (canonicalCycleMatrix (F:=F) S D *ᵥ x)∈LinearMap.ker (boundaryMatrix (F:=F) S
     D).mulVecLin := by
   rw [← canonicalCycleMatrix_range]
   exact ⟨x,rfl⟩
 have h := extendRow_boundary_zero hS _ (LinearMap.mem_ker.mp hr)
 unfold functionBd at h
 apply (chainEquiv (F:=F) (α:=V)).injective
 rw [chainBd_eq_setChain_bd]
 exact h

theorem basisChain_linear (S : Set (Finset V)) (D : ℕ) :
 ∃ a : (Fin (cycleDim (F:=F) S D)→F)→ₗ[F] BorelDiagonal.Chains V,
  ∀ x, a x=basisChain S D x := by
 let E : (Face S D→F)→ₗ[F] ExteriorRank.Chains F V := {
   toFun := extendRow
   map_add' := by intro x y; funext s; by_cases hs : s∈S∧s.card=D <;> simp [extendRow,hs]
   map_smul' := by intro r x; funext s; by_cases hs : s∈S∧s.card=D <;> simp [extendRow,hs]}
 exact ⟨(chainEquiv (F:=F) (α:=V)).symm.toLinearMap.comp
   (E.comp (canonicalCycleMatrix (F:=F) S D).mulVecLin),fun _=>rfl⟩

theorem basisChain_boundary (S : Set (Finset V)) (hS : ClosedFaces S) (D : ℕ)
 (A : Face S (D+1)) :
 basisChain S D (canonicalBoundaryCoords S D hS A)=chainBd (e A.val) := by
 unfold basisChain
 rw [canonicalBoundaryCoords_spec S D hS,chainBd_eq_setChain_bd]
 apply (chainEquiv (F:=F) (α:=V)).injective
 rw [LinearEquiv.apply_symm_apply]
 ext s : 1
 by_cases hs : s∈S∧s.card=D
 · simp [extendRow,hs,boundaryVector,chainEquiv_apply,e,TopComb.SetChain.bd_single_one]
 · have hh : TopComb.SetChain.bdFace F A.val s=0 := by
     by_contra hn
     obtain ⟨h1,h2⟩ := bdFace_nonzero_support hS A.property.1 hn
     exact hs ⟨h1,by rw [h2,A.property.2]; omega⟩
   simp [extendRow,hs,chainEquiv_apply,e,TopComb.SetChain.bd_single_one,hh]

/-- The image of a basis cycle, as a cycle of the target. -/
def actualImageCycle (S : Set (Finset V)) (D : ℕ) (hD : 0<D) (hS : ClosedFaces S)
 {T : Set (Finset W)} (a : BorelDiagonal.Chains V→ₗ[F] BorelDiagonal.Chains W)
 (ha : Gram.ChainMapOn (truncated S D) a)
 (hg : GradedMap (truncated S D) T a)
 (x : Fin (cycleDim (F:=F) S D)→F) : cycles T (D-1) := by
 have hz : basisChain S D x∈cycles (truncated S D) (D-1) :=
   ⟨by simpa [Nat.sub_add_cancel (by
       omega : 1≤D)] using basisChain_grade S D x,basisChain_bd S hS D x⟩
 exact ⟨a (basisChain S D x),map_actual_cycle hg ha ⟨_,hz⟩⟩

/-- The `i`-th unit coordinate vector. -/
def unitCoord {n : ℕ} (i : Fin n) : Fin n→F := fun j=>if i=j then 1 else 0

/-- The Gram matrix of `f` on the images of the canonical basis cycles. -/
abbrev actualB (S : Set (Finset V)) (D : ℕ)
 (a : BorelDiagonal.Chains V→ₗ[F] BorelDiagonal.Chains W) (f : Cochain W) :
 Matrix (Fin (cycleDim (F:=F) S D)) (Fin (cycleDim (F:=F) S D)) F :=
 fun i j=>linEval f (a (basisChain S D (unitCoord i))) (a (basisChain S D (unitCoord j)))

theorem actualB_rank (S : Set (Finset V)) (D : ℕ) (hD : 1<D) (hS : ClosedFaces S)
 {T : Set (Finset W)} (a : BorelDiagonal.Chains V→ₗ[F] BorelDiagonal.Chains W)
 (ha : Gram.ChainMapOn (truncated S D) a) (hg : GradedMap (truncated S D) T a)
 {u : ℕ→Cochain W} (hu : DiagonalData T u (2*(D-1))) :
 (actualB S D a (u 0)).rank≤Module.finrank F (Homology T (D-1)) := by
 exact gram_rank_le_homology T (D-1) (by omega) u hu
    (fun i=>actualImageCycle S D (by omega) hS a ha hg (unitCoord i))

omit [Fintype W] in
theorem actualB_symm (S : Set (Finset V)) (D : ℕ) (hD : 1<D) (hS : ClosedFaces S)
 {T : Set (Finset W)} (a : BorelDiagonal.Chains V→ₗ[F] BorelDiagonal.Chains W)
 (ha : Gram.ChainMapOn (truncated S D) a) (hg : GradedMap (truncated S D) T a)
 {u : ℕ→Cochain W} (hu : DiagonalData T u (2*(D-1))) :
 (actualB S D a (u 0)).transpose=actualB S D a (u 0) := by
 ext i j
 exact pairing_cycles_symm hu (by omega)
   (actualImageCycle S D (by omega) hS a ha hg (unitCoord j))
   (actualImageCycle S D (by omega) hS a ha hg (unitCoord i))

theorem basisChain_sum (S : Set (Finset V)) (D : ℕ)
 (x : Fin (cycleDim (F:=F) S D)→F) :
 basisChain S D x=∑ i, x i • basisChain S D (unitCoord i) := by
 obtain ⟨q,hq⟩ := basisChain_linear S D
 have hs : x=∑ i, x i • unitCoord i := by
   funext j
   simp [unitCoord]
 calc
   basisChain S D x=q x := (hq x).symm
   _=q (∑ i,x i • unitCoord i) := congrArg q hs
   _=_ := by rw [map_sum]; simp only [map_smul]; simp only [hq]

omit [LinearOrder W] [Fintype W] in
theorem actualB_eval (S : Set (Finset V)) (D : ℕ)
 (a : BorelDiagonal.Chains V→ₗ[F] BorelDiagonal.Chains W) (f : Cochain W)
 (x y : Fin (cycleDim (F:=F) S D)→F) :
 dotProduct x (actualB S D a f *ᵥ y)=
 linEval f (a (basisChain S D x)) (a (basisChain S D y)) := by
 unfold dotProduct Matrix.mulVec
 conv_rhs => rw [basisChain_sum S D x,basisChain_sum S D y,map_sum,map_sum,
    map_sum,LinearMap.sum_apply]
 apply sum_congr rfl
 intro i hi
 simp only [map_smul,LinearMap.smul_apply,map_sum,smul_eq_mul]
 change x i*(∑ j, actualB S D a f i j*y j)=_
 rw [Finset.mul_sum]
 apply sum_congr rfl
 intro j hj
 simp [actualB]
 ring

omit [LinearOrder W] [Fintype W] in
theorem actualB_boundary_eval (S : Set (Finset V)) (hS : ClosedFaces S) (D : ℕ) (a :
    BorelDiagonal.Chains V→ₗ[F] BorelDiagonal.Chains W) (f : Cochain W)
 (A C : Face S (D+1)) :
 dotProduct (canonicalBoundaryCoords S D hS A)
    (actualB S D a f *ᵥ canonicalBoundaryCoords S D hS C)=
 linEval f (a (chainBd (e A.val))) (a (chainBd (e C.val))) := by
 rw [actualB_eval,basisChain_boundary S hS,basisChain_boundary S hS]

omit [Fintype W] in
theorem actualB_C1 (S : Set (Finset V)) (D : ℕ) (hD : 1<D) (hS : ClosedFaces S)
 {T : Set (Finset W)} (a : BorelDiagonal.Chains V→ₗ[F] BorelDiagonal.Chains W)
 (_ha : Gram.ChainMapOn (truncated S D) a) (hg : GradedMap (truncated S D) T a)
 (hd : DisjointMapOn (truncated S D) a)
 {u : ℕ→Cochain W} (hu : DiagonalData T u (2*(D-1)))
 (A C : Face S (D+1)) (hAC : Disjoint A.val C.val) :
 dotProduct (canonicalBoundaryCoords S D hS A)
    (actualB S D a (u 0) *ᵥ canonicalBoundaryCoords S D hS C)=0 := by
 rw [actualB_boundary_eval S hS]
 rw [chainBd_e,chainBd_e,map_sum,map_sum,map_sum,LinearMap.sum_apply]
 apply sum_eq_zero
 intro x hx
 rw [map_sum]
 apply sum_eq_zero
 intro y hy
 have hAs : A.val.erase x∈truncated S D := by
   exact ⟨hS _ A.property.1 _ (erase_subset _ _),by rw [card_erase_of_mem hx,A.property.2]; omega⟩
 have hCs : C.val.erase y∈truncated S D := by
   exact ⟨hS _ C.property.1 _ (erase_subset _ _),by rw [card_erase_of_mem hy,C.property.2]; omega⟩
 apply linEval_zero_of
 intro s hs t ht
 exact hu.1 0 (by omega) _ ((chainGrade_iff _ _ _).mp (hg _ hAs) s hs).1
   _ ((chainGrade_iff _ _ _).mp (hg _ hCs) t ht).1
   (hd _ hAs _ hCs ((hAC.mono_left (erase_subset _ _)).mono_right (erase_subset _ _)) _ hs _ ht)

end TopComb.BorelDiagonal.RobustAdapter
