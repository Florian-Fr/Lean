module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic

@[expose] public section

/-!
# Linear algebra of ambient lifts

Finite-dimensional linear algebra for lifting a form on a subspace to an ambient matrix
supported on a prescribed set of entries.

* `pair U B = ∑ i j, U i j * B i j`, and every linear functional on square matrices is of this
  form (`dual_as_pair`).
* `rank_codim_bound`: the rank cost of an ambient lift is at most twice the codimension.
* `overlap_lift_of_annihilator`: a form on a subspace has a lift supported on the allowed
  entries if it pairs to zero with every allowed-supported matrix of the annihilator.
-/

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical


open Matrix
open scoped BigOperators
noncomputable section
namespace TopComb.ExteriorRank.Ambient
variable {F : Type*} [Field F]

section LinearAlgebra
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Entrywise bilinear pairing on finite matrices. -/
def pair (U B : Matrix J J F) : F := ∑ i, ∑ j, U i j * B i j

/-- All linear functionals on a finite matrix space are represented entrywise. -/
theorem dual_as_pair (f : Matrix J J F →ₗ[F] F) :
    ∃ U : Matrix J J F, ∀ B, f B = pair U B := by
  classical
  let U : Matrix J J F := fun i j => f (Matrix.single i j 1)
  refine ⟨U, ?_⟩
  intro B
  have h := congrArg f (Matrix.matrix_eq_sum_single B)
  rw [map_sum] at h
  simp only [map_sum] at h
  unfold pair
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← show (B i j) • Matrix.single i j (1:F) = Matrix.single i j (B i j) by
    rw [Matrix.smul_single,smul_eq_mul,mul_one], map_smul, smul_eq_mul]
  exact mul_comm _ _

/-- A rectangular matrix with injective multiplication has a matrix left inverse. -/
theorem exists_leftInverse_matrix [DecidableEq J] (T : Matrix I J F)
    (hT : Function.Injective T.mulVecLin) :
    ∃ S : Matrix J I F, S*T = 1 := by
  classical
  obtain ⟨g,hg⟩ := T.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one, Matrix.toLin'_apply']
  exact hg

/-- Congruence by an injective rectangular matrix is injective. -/
theorem conjugate_injective (T : Matrix I J F) (hT : Function.Injective T.mulVecLin) :
    Function.Injective (fun U : Matrix J J F => T * U * T.transpose) := by
  classical
  obtain ⟨S,hS⟩ := exists_leftInverse_matrix T hT
  have hSt : T.transpose * S.transpose = 1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hS
  intro U V h
  have he (W : Matrix J J F) : S * (T * W * T.transpose) * S.transpose = W := by
    calc
      _ = (S*T) * W * (T.transpose*S.transpose) := by simp only [Matrix.mul_assoc]
      _ = W := by rw [hS,hSt,Matrix.one_mul,Matrix.mul_one]
  change T*U*T.transpose = T*V*T.transpose at h
  rw [← he U, ← he V, h]

/-- The rank cost of an ambient lift is at most twice its codimension. -/
theorem rank_codim_bound (T : Matrix I J F) (hT : Function.Injective T.mulVecLin)
    (L : Matrix I I F) :
    L.rank ≤ (T.transpose*L*T).rank + 2*(Fintype.card I-Fintype.card J) := by
  have hr : T.rank = Fintype.card J := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hT, Module.finrank_pi]
  have ht := Matrix.rank_mul_ge T.transpose L
  have hm := Matrix.rank_mul_ge (T.transpose * L) T
  have hle : Fintype.card J ≤ Fintype.card I := by
    rw [← hr, ← Matrix.rank_transpose T]
    exact Matrix.rank_le_card_width T.transpose
  rw [Matrix.rank_transpose, hr] at ht
  rw [hr] at hm
  omega

/-- Matrices supported on the complement of a specified forbidden-pair relation. -/
def supported (disj : I → I → Prop) : Submodule F (Matrix I I F) where
  carrier := { L | ∀ i j, disj i j → L i j = 0 }
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY i j hij
    change X i j + Y i j = 0
    rw [hX i j hij,hY i j hij,zero_add]
  smul_mem' := by
    intro c X hX i j hij
    change c * X i j = 0
    rw [hX i j hij,mul_zero]

/-- Restriction to a subspace in an explicit coordinate basis. -/
def restrictForm (T : Matrix I J F) : Matrix I I F →ₗ[F] Matrix J J F where
  toFun L := T.transpose * L * T
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

lemma pair_restrict_single (T : Matrix I J F) (U : Matrix J J F) (i j : I) [DecidableEq I] :
    pair U (restrictForm T (Matrix.single i j 1)) = (T * U * T.transpose) i j := by
  classical
  have he (a b : J) : (restrictForm T (Matrix.single i j 1)) a b = T i a * T j b := by
    have hh (x : I) : (T.transpose * (Matrix.single i j 1 : Matrix I I F)) a x =
        if j=x then T i a else 0 := by
      rw [Matrix.mul_apply]
      by_cases hx : j=x <;> simp [Matrix.single_apply,Matrix.transpose_apply,hx,mul_ite]
    change (T.transpose * (Matrix.single i j 1 : Matrix I I F) * T) a b = _
    rw [Matrix.mul_apply]
    simp [hh,ite_mul]
  unfold pair
  simp_rw [he]
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Finite-dimensional separation criterion for an overlap-supported lift. -/
theorem overlap_lift_of_annihilator (T : Matrix I J F) (B : Matrix J J F)
    (disj : I → I → Prop)
    (hAnn : ∀ U : Matrix J J F, (∀ i j, ¬ disj i j → (T*U*T.transpose) i j = 0) →
      pair U B = 0) :
    ∃ L : Matrix I I F, (∀ i j, disj i j → L i j = 0) ∧ T.transpose * L * T = B := by
  classical
  let S := supported (F:=F) disj
  let P := S.map (restrictForm T)
  have hB : B ∈ P := by
    by_contra hn
    obtain ⟨f,hf,hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    obtain ⟨U,hU⟩ := dual_as_pair f
    have hz (i j : I) (hij : ¬disj i j) :
        (T * U * T.transpose) i j = 0 := by
      have hsingle : (Matrix.single i j 1 : Matrix I I F) ∈ S := by
        intro x y hxy
        by_cases he : i=x ∧ j=y
        · exact False.elim (hij (he.1.symm ▸ he.2.symm ▸ hxy))
        · simp [he]
      have hm : restrictForm T (Matrix.single i j 1) ∈ P := Submodule.mem_map_of_mem hsingle
      have hmf := Submodule.mem_map_of_mem (f:=f) hm
      rw [hzero,Submodule.mem_bot] at hmf
      rw [hU, pair_restrict_single] at hmf
      exact hmf
    exact hf ((hU B).trans (hAnn U hz))
  obtain ⟨L,hL,hE⟩ := hB
  exact ⟨L,hL,hE⟩

end LinearAlgebra
