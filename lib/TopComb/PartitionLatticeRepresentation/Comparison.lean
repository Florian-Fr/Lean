module

public import TopComb.PartitionLatticeRepresentation.PartitionHomology
public import TopComb.PartitionLatticeRepresentation.WordProducts

/-!
# From the homology of the partition lattice to products of classes

Let `A` be an algebra over `R` with elements `α i j` for the pairs of elements of a set `ι` with
`n + 1` elements, which satisfy the relations of the classes of pairs in the cohomology of the
configuration space of `ℝ^d`, `d = m + 1` (`IsArnoldSystem`). This module constructs a linear map
from the homology of the partition lattice of `ι` to `A` that maps the class of the cycle `ρ_u` of a
word `u` to `sign(u)^d • (α u₀ u₁ * α u₁ u₂ * ⋯)`.

## Main definitions and results

* `numberingSign w₀ u`: the sign of the word `u` in comparison with the word `w₀`.
* `wordProd_eq_sum`: the product along a word is a combination of the products along the words that
  begin with a given letter.
* `latticeToAlgebra`, `latticeToAlgebra_latticeClass`: the linear map.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.PartitionRep

/-! ### Signs of words -/

section Signs

variable {ι : Type*} {k : ι → ℕ}

theorem ordSign_pow (ε : ℤˣ) (m : ℕ) (l : List ι) :
    ordSign (ε ^ m) k l = ordSign ε k l ^ m := by
  induction l with
  | nil => simp [ordSign]
  | cons a l ih => rw [ordSign, ordSign, ih, mul_pow, ← pow_mul, ← pow_mul, mul_comm m]

theorem ordSign_ofFn : ∀ {n : ℕ} (f : Fin n → ι), Function.Injective (k ∘ f) →
    ordSign (-1) k (List.ofFn f) = ∏ i, ∏ j ∈ Ioi i, if k (f i) < k (f j) then 1 else -1
  | 0, f, _ => by simp [ordSign]
  | n + 1, f, hf => by
    have ih := ordSign_ofFn (fun i => f i.succ) (hf.comp (Fin.succ_injective n))
    rw [List.ofFn_succ, ordSign, ih, Fin.prod_univ_succ]
    congr 1
    · rw [Fin.Ioi_zero_eq_map, prod_map]
      have h (l : List ι) : ((-1 : ℤˣ)) ^ (l.countP fun b => k b < k (f 0)) =
          (l.map fun b => if k b < k (f 0) then (-1 : ℤˣ) else 1).prod := by
        induction l with
        | nil => simp
        | cons b l ih =>
          rw [List.countP_cons, pow_add, ih, List.map_cons, List.prod_cons, mul_comm]
          congr 1
          by_cases h : k b < k (f 0) <;> simp [h]
      rw [h, List.map_ofFn, List.prod_ofFn]
      refine prod_congr rfl fun j _ => ?_
      have hne : k (f 0) ≠ k (f j.succ) := fun e => absurd (hf e) (Fin.succ_ne_zero j).symm
      change (if k (f j.succ) < k (f 0) then (-1 : ℤˣ) else 1) =
        if k (f 0) < k (f j.succ) then 1 else -1
      by_cases h : k (f j.succ) < k (f 0)
      · rw [ite_eq_left h, ite_eq_right h.not_gt]
      · rw [ite_eq_right h, ite_eq_left (lt_of_le_of_ne (not_lt.1 h) hne)]
    · refine prod_congr rfl fun i _ => ?_
      rw [Fin.Ioi_succ, prod_map]
      rfl

variable {n : ℕ}

/-- The sign of the word `u` in comparison with the word `w₀`. -/
def numberingSign (w₀ u : Fin n ≃ ι) : ℤˣ := Equiv.Perm.sign (u.trans w₀.symm)

theorem ordSign_ofFn_equiv (w₀ u : Fin n ≃ ι) :
    ordSign (-1) (fun x => (w₀.symm x : ℕ)) (List.ofFn u) = numberingSign w₀ u := by
  rw [ordSign_ofFn (k := fun x => (w₀.symm x : ℕ)) u
    (Fin.val_injective.comp (w₀.symm.injective.comp u.injective)), numberingSign,
    Equiv.Perm.sign_eq_prod_prod_Ioi]
  rfl

theorem numberingSign_self (w₀ : Fin n ≃ ι) : numberingSign w₀ w₀ = 1 := by
  rw [numberingSign, Equiv.self_trans_symm]
  exact Equiv.Perm.sign_refl

theorem numberingSign_mul (w₀ u w : Fin n ≃ ι) :
    Equiv.Perm.sign (w.trans u.symm) * numberingSign w₀ w = numberingSign w₀ u := by
  have h : w.trans w₀.symm = (u.trans w₀.symm) * (w.trans u.symm) := Equiv.ext fun i => by simp
  rw [numberingSign, h, map_mul, mul_comm, mul_assoc, Int.units_mul_self, mul_one, numberingSign]

theorem numberingSign_trans [Fintype ι] [DecidableEq ι] (w₀ u : Fin n ≃ ι) (σ : Equiv.Perm ι) :
    numberingSign w₀ (u.trans σ) = Equiv.Perm.sign σ * numberingSign w₀ u := by
  have h : (u.trans σ).trans w₀.symm = (w₀.trans (σ.trans w₀.symm)) * (u.trans w₀.symm) :=
    Equiv.ext fun i => by simp
  rw [numberingSign, h, map_mul, numberingSign]
  congr 1
  exact Equiv.Perm.sign_symm_trans_trans σ w₀.symm

/-- A list that contains each element of `ι` once is the list of the values of a bijection. -/
theorem exists_ofFn_eq [DecidableEq ι] {l : List ι} (hl : l.Nodup) (h : ∀ x, x ∈ l)
    (hn : l.length = n) : ∃ w : Fin n ≃ ι, List.ofFn w = l := by
  subst hn
  exact ⟨hl.getEquivOfForallMemList _ h, List.ofFn_get l⟩

end Signs

/-! ### The expansion in words with a given first letter -/

section Expansion

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type*} [Ring A] {n m : ℕ} {π : Setoid ι}
  {α : ι → ι → A} (R : Type) [CommRing R] [Algebra R A]

omit [Fintype ι] [DecidableEq ι] in
theorem units_smul_eq (ε : ℤˣ) (z : A) : ε • z = ((ε : ℤ) : R) • z := by
  rw [Units.smul_def, Int.cast_smul_eq_zsmul]

/-- **The product along a word as a combination of the products along the words that begin with
`v`.** The coefficients are, up to signs, coefficients of iterated brackets. -/
theorem wordProd_eq_sum (h : IsArnoldSystem ((-1) ^ m) π α) (hπ : ∀ x y, π x y)
    (w₀ u : Fin (n + 1) ≃ ι) (v : ι) :
    numberingSign w₀ u ^ m • wordProd α (List.ofFn u) = ∑ w : RootedWord ι n v,
      wordCoeff R (List.ofFn u) (wordBracket R w.1) •
        numberingSign w₀ w.1 ^ m • wordProd α (List.ofFn w.1) := by
  let k : ι → ℕ := fun x => w₀.symm x
  have hk : Function.Injective k := Fin.val_injective.comp w₀.symm.injective
  have hsign (w : Fin (n + 1) ≃ ι) : numberingSign w₀ w ^ m =
      ordSign ((-1) ^ m) k (List.ofFn w) := by
    rw [ordSign_pow, ordSign_ofFn_equiv]
  obtain ⟨s, t, hst⟩ := List.append_of_mem (List.mem_ofFn.2 (u.surjective v))
  have hu : List.ofFn u = s.reverse.reverse ++ v :: t := by rw [List.reverse_reverse, hst]
  generalize s.reverse = l at hu
  have hperm : (List.ofFn u).Perm (v :: (l ++ t)) := by
    rw [hu]
    exact List.perm_middle.trans (((List.reverse_perm l).append_right t).cons v)
  have hn : (v :: (l ++ t)).Nodup := hperm.nodup_iff.1 (List.nodup_ofFn.2 u.injective)
  let F : List ι → A := fun w => ordSign ((-1) ^ m) k (v :: w) • wordProd α (v :: w)
  let T : RootedWord ι n v → List ι := fun w => List.ofFn fun i => w.1 i.succ
  have hT (w : RootedWord ι n v) : List.ofFn w.1 = v :: T w := by rw [List.ofFn_succ, w.2]
  have hTinj : Function.Injective T := fun w w' e => Subtype.ext (DFunLike.coe_injective
    (List.ofFn_injective (by rw [hT, hT, e])))
  have hcoeff (w : RootedWord ι n v) : wordCoeff R (List.ofFn u) (wordBracket R w.1) =
      if T w ∈ shuffles l t then (-1 : R) ^ l.length else 0 := by
    have hv : v ∉ T w := fun e => by
      have := List.nodup_ofFn.2 w.1.injective
      rw [hT] at this
      exact (List.nodup_cons.1 this).1 e
    rw [coe_wordBracket, hu, w.2]
    exact wordCoeff_leftBracket_eq R _ hn hv
  rw [hu] at hcoeff
  rw [hsign, hu, h.wordProd_reverse_append hk l t v hn fun y _ => hπ v y,
    ← List.sum_toFinset F (nodup_shuffles (List.nodup_cons.1 hn).2)]
  have hsum : ∑ w ∈ (shuffles l t).toFinset, F w =
      ∑ w : RootedWord ι n v with T w ∈ shuffles l t, F (T w) := by
    symm
    refine sum_nbij T (fun w hw => ?_) (hTinj.injOn) (fun w hw => ?_) fun _ _ => rfl
    · exact List.mem_toFinset.2 (mem_filter.1 hw).2
    · have hw := List.mem_toFinset.1 (mem_coe.1 hw)
      have hp : (List.ofFn u).Perm (v :: w) := hperm.trans ((perm_of_mem_shuffles hw).symm.cons v)
      obtain ⟨w', hw'⟩ := exists_ofFn_eq (n := n + 1)
        (hp.nodup_iff.1 (List.nodup_ofFn.2 u.injective))
        (fun x => hp.mem_iff.1 (List.mem_ofFn.2 (u.surjective x)))
        (by rw [← hp.length_eq, List.length_ofFn])
      rw [List.ofFn_succ] at hw'
      obtain ⟨h₁, h₂⟩ := List.cons.inj hw'
      refine ⟨⟨w', h₁⟩, mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩), h₂⟩
      change (List.ofFn fun i => w' i.succ) ∈ _
      rwa [h₂]
  rw [hsum, sum_filter, smul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [hcoeff, hsign, hT]
  split_ifs
  · rw [units_smul_eq R]
    simp [F]
  · rw [smul_zero, zero_smul]

/-- **The linear map from the homology of the partition lattice** that maps the class of the cycle
`ρ_u` of a word `u` to `sign(u)^(m+1) • (α u₀ u₁ * α u₁ u₂ * ⋯)`. The word `w₀` is used for the
signs. -/
def latticeToAlgebra (α : ι → ι → A) (m : ℕ) (w₀ : Fin (n + 1) ≃ ι) :
    LatticeHomology R ι (n + 1) →ₗ[R] A :=
  (latticeBasis R (w₀ 0) ((Fintype.card_congr w₀.symm).trans (Fintype.card_fin _))).constr R
    fun w => numberingSign w₀ w.1 ^ (m + 1) • wordProd α (List.ofFn w.1)

/-- The value of the linear map at the class of an arbitrary word. -/
theorem latticeToAlgebra_latticeClass (h : IsArnoldSystem ((-1) ^ m) π α) (hπ : ∀ x y, π x y)
    (w₀ u : Fin (n + 1) ≃ ι) : latticeToAlgebra R α m w₀ (latticeClass R u) =
      numberingSign w₀ u ^ (m + 1) • wordProd α (List.ofFn u) := by
  rw [latticeToAlgebra, Module.Basis.constr_apply_fintype, pow_succ', mul_smul,
    wordProd_eq_sum R h hπ w₀ u (w₀ 0), smul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Module.Basis.equivFun_apply, ← Module.Basis.coord_apply, coord_latticeBasis,
    ← numberingSign_mul w₀ u w.1, units_smul_eq R (_ * _), smul_smul, units_smul_eq R (_ ^ (m + 1)),
    units_smul_eq R (_ ^ m), smul_smul, smul_smul]
  congr 1
  push_cast
  ring

end Expansion

end TopComb.PartitionRep
