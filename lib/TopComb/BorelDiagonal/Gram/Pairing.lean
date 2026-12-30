module

public import TopComb.BorelDiagonal.Periodic.Columns
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Quotient.Pi
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The pairing of cycles given by a diagonal cocycle

For a face family `T`, `cycles T k` is the space of mod-two cycles on the faces of `T` with `k + 1`
vertices and `Homology T k` its quotient by the boundaries. If `T` carries a periodic diagonal class
`u` of length `2k`, evaluation of `u 0` on pairs of cycles is symmetric
(`TopComb.BorelDiagonal.Gram.pairing_cycles_symm`), vanishes on boundaries
(`TopComb.BorelDiagonal.Gram.pairing_boundary_zero`) and on cycles with disjoint supports
(`TopComb.BorelDiagonal.Gram.pairing_disjoint_zero`). Hence it descends to a symmetric bilinear form
on `Homology T k` (`TopComb.BorelDiagonal.Gram.homPair_exists`), and the Gram matrix of any family
of `k`-cycles has rank at most `dim Homology T k`
(`TopComb.BorelDiagonal.Gram.gram_rank_le_homology`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.Gram
variable {W : Type*} [DecidableEq W]

theorem chainBd_sq (x : Chains W) : chainBd (chainBd x)=0 := by
 induction x using Finsupp.induction_linear with
 | zero => simp
 | add a b ha hb => rw [map_add,map_add,ha,hb,zero_add]
 | single s r =>
   rw [← smul_single_one,← e,map_smul,map_smul,chainBd_e,map_sum]
   have h : (∑ x∈s, chainBd (e (s.erase x)))=0 := by
    ext t
    simp only [chainBd_e]
    change (Finsupp.lapply (R:=F) t) (∑ x∈s, ∑ y∈s.erase x,e ((s.erase x).erase y)) = 0
    simp only [map_sum,Finsupp.lapply_apply]
    exact doubleErase_sum_zero s (fun L=>e L t)
   rw [h,smul_zero]

/-- Actual degree-graded chains supported on faces of T. -/
abbrev chainGrade (T : Set (Finset W)) (n : ℕ) : Submodule F (Chains W) where
 carrier := {z | ∀ s, ¬(s∈T ∧ s.card=n) → z s=0}
 zero_mem' := by simp
 add_mem' := by intro a b ha hb s hs; simp [Finsupp.add_apply,ha s hs,hb s hs]
 smul_mem' := by intro a b hb s hs; simp [Finsupp.smul_apply,hb s hs]

omit [DecidableEq W] in
theorem chainGrade_iff (T : Set (Finset W)) (n : ℕ) (z : Chains W) :
 z∈chainGrade T n ↔ ∀ s∈z.support,s∈T ∧ s.card=n := by
 constructor
 · intro h s hs
   by_contra hn
   exact (Finsupp.mem_support_iff.mp hs) (h s hn)
 · intro h s hs
   exact Finsupp.notMem_support_iff.mp (fun h'=>hs (h s h'))

omit [DecidableEq W] in
theorem chainGrade_e (T : Set (Finset W)) (n : ℕ) (s : Finset W) (hs : s∈T) (hc : s.card=n) :
 e s∈chainGrade T n := by
 rw [chainGrade_iff]
 intro t ht
 have h : t=s := by simpa [e,Finsupp.support_single,one_ne_zero] using ht
 subst t
 exact ⟨hs,hc⟩

theorem bd_grade (T : Set (Finset W)) (hT : ClosedFaces T) (n : ℕ)
 {z : Chains W} (hz : z∈chainGrade T (n+1)) :
 chainBd z∈chainGrade T n := by
 classical
 have hsum : z=∑ t∈z.support,z t • e t := by
  conv_lhs => rw [← Finsupp.sum_single z]
  unfold Finsupp.sum
  apply sum_congr rfl
  intro t ht
  simp [e]
 rw [hsum,map_sum]
 apply Submodule.sum_mem
 intro t ht
 rw [map_smul,chainBd_e]
 apply Submodule.smul_mem
 apply Submodule.sum_mem
 intro x hx
 have h := (chainGrade_iff T (n+1) z).mp hz t ht
 exact chainGrade_e T n _ (hT _ h.1 _ (erase_subset _ _)) (by rw [card_erase_of_mem hx,h.2]; omega)

/-- The mod-two cycles on the faces of `T` with `k + 1` vertices. -/
abbrev cycles (T : Set (Finset W)) (k : ℕ) : Submodule F (Chains W) :=
 chainGrade T (k+1) ⊓ chainBd.ker

/-- The boundaries of chains on the faces of `T` with `k + 2` vertices. -/
def boundaries (T : Set (Finset W)) (k : ℕ) : Submodule F (Chains W) :=
 (chainGrade T (k+2)).map chainBd

theorem boundaries_le_cycles (T : Set (Finset W)) (hT : ClosedFaces T) (k : ℕ) :
 boundaries T k≤cycles T k := by
 intro x hx
 obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hx
 exact ⟨bd_grade T hT (k+1) hz,chainBd_sq z⟩

/-- The boundaries, as a subspace of the cycles. -/
def boundaryInCycles (T : Set (Finset W)) (k : ℕ) : Submodule F (cycles T k) :=
 (boundaries T k).comap (cycles T k).subtype

instance instCycleAddCommGroup (T : Set (Finset W)) (k : ℕ) : AddCommGroup (cycles T k) :=
    Submodule.addCommGroup _
instance instCycleModule (T : Set (Finset W)) (k : ℕ) : Module F (cycles T k) := inferInstance

/-- The mod-two homology of `T` in degree `k`. -/
abbrev Homology (T : Set (Finset W)) (k : ℕ) := (↥(cycles T k)) ⧸ boundaryInCycles T k

/-- The homology class of a cycle. -/
def homClass (T : Set (Finset W)) (k : ℕ) :
 cycles T k →ₗ[F] Homology T k := (boundaryInCycles T k).mkQ

theorem cycle_support {T : Set (Finset W)} {k : ℕ} (z : cycles T k) :
 ∀ s∈z.val.support,s∈T := fun s hs=>((chainGrade_iff T (k+1) z.val).mp z.property.1 s hs).1

theorem cycle_bd {T : Set (Finset W)} {k : ℕ} (z : cycles T k) :
 chainBd z.val=0 := z.property.2

omit [DecidableEq W] in
theorem eval_on_eq (T : Set (Finset W)) {f g : Cochain W} (h : EqOnFaces T f g)
 (x y : Chains W) (hx : ∀ s∈x.support,s∈T) (hy : ∀ s∈y.support,s∈T) :
 linEval f x y=linEval g x y := by
 rw [linEval_expand,linEval_expand]
 apply sum_congr rfl
 intro s hs
 apply sum_congr rfl
 intro t ht
 rw [h _ (hx s hs) _ (hy t ht)]

/-- The pairing of actual supported cycles is symmetric, since norm u0
is an actual coboundary on the target faces. -/
theorem pairing_cycles_symm {T : Set (Finset W)} {k : ℕ} {u : ℕ→Cochain W}
 (h : DiagonalData T u (2*k)) (hk : 0<k) (x y : cycles T k) :
 linEval (u 0) x.val y.val=linEval (u 0) y.val x.val := by
 have hh : EqOnFaces T (delta (u 1)) (norm (u 0)) := h.2.2.1 0 (by omega)
 have he := eval_on_eq T hh x.val y.val (cycle_support x) (cycle_support y)
 rw [linEval_delta,linEval_norm,cycle_bd,cycle_bd,map_zero,map_zero,LinearMap.zero_apply,zero_add]
     at he
 have h' := congrArg (fun w : F => w+linEval (u 0) y.val x.val) he
 rw [zero_add,add_assoc,sum_self_zmod2,add_zero] at h'
 exact h'.symm

/-- Ordinary diagonal cocycle annihilates a boundary paired with any cycle. -/
theorem pairing_boundary_zero {T : Set (Finset W)} {k : ℕ}
 {f : Cochain W} (hf : EqOnFaces T (delta f) 0)
 {z : cycles T k} (hz : z∈boundaryInCycles T k) (y : cycles T k) :
 linEval f z.val y.val=0 := by
 change z.val∈boundaries T k at hz
 obtain ⟨x,hx,hxz⟩ := Submodule.mem_map.mp hz
 have hs : ∀ s∈x.support,s∈T := fun s hs=>((chainGrade_iff T (k+2) x).mp hx s hs).1
 have he := eval_on_eq T hf x y.val hs (cycle_support y)
 rw [linEval_delta,hxz,cycle_bd y,map_zero,add_zero] at he
 exact he.trans (linEval_zero_of _ _ _ (by simp))

/-- Disjoint support gives independence on arbitrary cycles, not just
octahedron basis cycles. -/
theorem pairing_disjoint_zero {T : Set (Finset W)} {k : ℕ} {f : Cochain W}
 (hf : RelativeOn T f) (x y : cycles T k)
 (hd : ∀ s∈x.val.support, ∀ t∈y.val.support, Disjoint s t) :
 linEval f x.val y.val=0 :=
 linEval_zero_of _ _ _ (fun s hs t ht=>hf _ (cycle_support x s hs) _ (cycle_support y t ht) (hd s hs
     t ht))

/-- The bilinear pairing of cycles given by a cochain on pairs of faces. -/
def cyclePair (T : Set (Finset W)) (k : ℕ) (f : Cochain W) :
 cycles T k→ₗ[F] cycles T k→ₗ[F] F where
 toFun z := (linEval f z.val).comp (cycles T k).subtype
 map_add' x y := by
   ext z
   change linEval f (x.val+y.val) z.val=linEval f x.val z.val+linEval f y.val z.val
   rw [map_add,LinearMap.add_apply]
 map_smul' a x := by
   ext z
   change linEval f (a • x.val) z.val=a • linEval f x.val z.val
   rw [map_smul,LinearMap.smul_apply]

/-- Actual pairing on the cycle/boundary quotient, induced by the
constructed ordinary diagonal cocycle (no geometric intersection-form
identification is needed for the rank estimate). -/
theorem homPair_exists (T : Set (Finset W)) (k : ℕ) (hk : 0<k) (u : ℕ→Cochain W)
 (hu : DiagonalData T u (2*k)) :
 ∃ B : Homology T k→ₗ[F] Homology T k→ₗ[F] F,
   (∀ x y : cycles T k, B (homClass T k x) (homClass T k y)=linEval (u 0) x.val y.val) ∧
   (∀ x y, B x y=B y x) := by
 classical
 let P := cyclePair T k (u 0)
 have hP : boundaryInCycles T k≤P.ker := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  ext y
  exact pairing_boundary_zero hu.2.1 hx y
 let P' : Homology T k→ₗ[F] cycles T k→ₗ[F]F := (boundaryInCycles T k).liftQ P hP
 have hP' (x y : cycles T k) : P' (homClass T k x) y=linEval (u 0) x.val y.val := by
  change ((boundaryInCycles T k).liftQ P hP ((boundaryInCycles T k).mkQ x)) y=_
  rw [← LinearMap.comp_apply,Submodule.liftQ_mkQ]
  rfl
 have hright (a : Homology T k) : boundaryInCycles T k≤(P' a).ker := by
  obtain ⟨x,rfl⟩ := (boundaryInCycles T k).mkQ_surjective a
  intro y hy
  apply LinearMap.mem_ker.mpr
  change P' (homClass T k x) y=0
  rw [hP',pairing_cycles_symm hu hk]
  exact pairing_boundary_zero hu.2.1 hy x
 let B : Homology T k→ₗ[F] Homology T k→ₗ[F] F := {
  toFun := fun a=>(boundaryInCycles T k).liftQ (P' a) (hright a)
  map_add' := by
   intro a b
   ext z
   rw [Submodule.liftQ_mkQ,LinearMap.add_comp,Submodule.liftQ_mkQ,Submodule.liftQ_mkQ,map_add]
  map_smul' := by
   intro r a
   ext z
   rw [Submodule.liftQ_mkQ,LinearMap.smul_comp,Submodule.liftQ_mkQ,map_smul]; rfl }
 have hB (x y : cycles T k) : B (homClass T k x) (homClass T k y)=linEval (u 0) x.val y.val := by
   change ((boundaryInCycles T k).liftQ (P' (homClass T k x)) _ ((boundaryInCycles T k).mkQ y))=_
   rw [← LinearMap.comp_apply,Submodule.liftQ_mkQ,hP']
 refine ⟨B,hB,?_⟩
 intro x y
 obtain ⟨a,rfl⟩ := (boundaryInCycles T k).mkQ_surjective x
 obtain ⟨b,rfl⟩ := (boundaryInCycles T k).mkQ_surjective y
 exact (hB a b).trans ((pairing_cycles_symm hu hk a b).trans (hB b a).symm)

/-- Gram matrix of cycles has rank at most the dimension of the actual
cycle/boundary quotient. -/
theorem gram_rank_le_homology [Fintype W] {I : Type*} [Fintype I]
 (T : Set (Finset W)) (k : ℕ) (hk : 0<k) (u : ℕ→Cochain W)
 (hu : DiagonalData T u (2*k)) (z : I→cycles T k) :
 Matrix.rank (Matrix.of (fun i j=>linEval (u 0) (z i).val (z j).val) : Matrix I I F) ≤
    Module.finrank F (Homology T k) := by
 classical
 obtain ⟨B,hB,hs⟩ := homPair_exists T k hk u hu
 let r := Module.finrank F (Homology T k)
 let basis := Module.finBasis F (Homology T k)
 let q := fun i=>homClass T k (z i)
 let X : Matrix I (Fin r) F := fun i j=>basis.repr (q i) j
 let Y : Matrix (Fin r) I F := fun j i=>B (basis j) (q i)
 have hxy : Matrix.of (fun i j=>linEval (u 0) (z i).val (z j).val)=X*Y := by
  ext i j
  change linEval (u 0) (z i).val (z j).val=∑ t : Fin r, basis.repr (q i) t * B (basis t) (q j)
  rw [← hB]
  change B (q i) (q j)=_
  calc
   B (q i) (q j) = B (∑ t, basis.repr (q i) t • basis t) (q j) := by rw [basis.sum_repr]
   _ = _ := by
       simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]; rfl
 rw [hxy]
 exact (Matrix.rank_mul_le_left X Y).trans (by simpa [r] using Matrix.rank_le_card_width X)

end TopComb.BorelDiagonal.Gram
