module

public import TopComb.PosetHomology.PartitionLatticeLie

/-!
# The homology of the partition lattice for sets with any number of points

Let `V` be a set with `n` points. The reduced homology of the order complex of the partitions of `V`
different from `⊥` and `⊤` is concentrated in degree `n - 3`. This module treats this group for all
`n ≥ 1`, with the conventions `H̃_{-2}(Π̄_1; R) = H̃_{-1}(Π̄_2; R) = R`, on which the permutations
act trivially.

## Main definitions and results

* `LatticeHomology R V n`: the group `H̃_{n-3}(Π̄_V; R)`, to be used for `n = |V|`.
* `latticeRep R V n`: the action of the permutations of `V`.
* `latticeClass R u`: the class of the cycle `ρ_u` of a word `u` that contains each element of `V`
  once.
* `latticeBasis R v`: the classes of the words that begin with `v` are a basis.
* `coord_latticeBasis`: the coordinates of `ρ_u` are, up to signs, coefficients of iterated brackets
  in the free associative algebra.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 3.
* M. L. Wachs, *On the (co)homology of the partition lattice and the free Lie algebra*, Discrete
  Math. 193 (1998), 287–319.
-/

@[expose] public section

noncomputable section

open TopComb.SetChain

namespace TopComb.PartitionRep

variable (R : Type) [CommRing R]

/-- The reduced homology in degree `n - 3` of the order complex of the partitions of `V` different
from `⊥` and `⊤`, where `V` has `n` points, with the convention that the group is `R` for
`n ≤ 2`. -/
def LatticeHomology (V : Type) : ℕ → Type
  | 0 => R
  | 1 => R
  | 2 => R
  | m + 3 => RedHom R (cxFaces (partitionComplex V)) m

instance (V : Type) : ∀ n, AddCommGroup (LatticeHomology R V n)
  | 0 => inferInstanceAs (AddCommGroup R)
  | 1 => inferInstanceAs (AddCommGroup R)
  | 2 => inferInstanceAs (AddCommGroup R)
  | m + 3 => inferInstanceAs (AddCommGroup (RedHom R (cxFaces (partitionComplex V)) m))

instance (V : Type) : ∀ n, Module R (LatticeHomology R V n)
  | 0 => inferInstanceAs (Module R R)
  | 1 => inferInstanceAs (Module R R)
  | 2 => inferInstanceAs (Module R R)
  | m + 3 => inferInstanceAs (Module R (RedHom R (cxFaces (partitionComplex V)) m))

/-- The action of the permutations of `V` on `LatticeHomology R V n`: for `n ≥ 3` this is the
action on the homology of the order complex, for `n ≤ 2` the trivial action. -/
def latticeRep (V : Type) : ∀ n, Representation R (Equiv.Perm V) (LatticeHomology R V n)
  | 0 => (Representation.trivial R (Equiv.Perm V) R :)
  | 1 => (Representation.trivial R (Equiv.Perm V) R :)
  | 2 => (Representation.trivial R (Equiv.Perm V) R :)
  | m + 3 => partitionHomologyRep R V m

theorem latticeRep_add_three (V : Type) (m : ℕ) :
    latticeRep R V (m + 3) = partitionHomologyRep R V m := rfl

variable {V : Type}

/-- The class of the cycle `ρ_u` of a word `u` that contains each element of `V` once. -/
def latticeClass : ∀ {n : ℕ}, (Fin n ≃ V) → LatticeHomology R V n
  | 0, _ => (1 : R)
  | 1, _ => (1 : R)
  | 2, _ => (1 : R)
  | _ + 3, u => wordClass R u

theorem latticeRep_latticeClass (σ : Equiv.Perm V) : ∀ {n : ℕ} (u : Fin n ≃ V),
    latticeRep R V n σ (latticeClass R u) = latticeClass R (u.trans σ)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, u => partitionHomologyRep_wordCycle R σ u

/-- The words with `n + 1` letters that contain each element of `V` once and begin with `v`. -/
abbrev RootedWord (V : Type) (n : ℕ) (v : V) : Type := {w : Fin (n + 1) ≃ V // w 0 = v}

/-- For a set with at most two points there is one word that begins with a given point. -/
theorem subsingleton_rootedWord {n : ℕ} (hn : n ≤ 1) (v : V) : Subsingleton (RootedWord V n v) := by
  refine ⟨fun w w' => Subtype.ext (Equiv.ext fun i => ?_)⟩
  have h (i : Fin (n + 1)) (hi : i ≠ 0) : w.1 i = w'.1 i := by
    by_contra hne
    have h₁ : w'.1.symm (w.1 i) ≠ 0 := fun h => hi (w.1.injective
      (((Equiv.symm_apply_eq _).1 h).trans (w'.2.trans w.2.symm)))
    have h₂ : w'.1.symm (w.1 i) = i := by omega
    exact hne ((Equiv.symm_apply_eq _).1 h₂)
  by_cases hi : i = 0
  · rw [hi, w.2, w'.2]
  · exact h i hi

section Basis

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem exists_rootedWord {n : ℕ} (hV : Fintype.card V = n + 1) (v : V) :
    Nonempty (RootedWord V n v) := by
  let w : Fin (n + 1) ≃ V := (Fintype.equivFinOfCardEq hV).symm
  exact ⟨(Equiv.swap 0 (w.symm v)).trans w, by simp⟩

/-- For a set with at most two points, a basis with one element. -/
def smallBasis {n : ℕ} (hn : n ≤ 1) (hV : Fintype.card V = n + 1) (v : V) :
    Module.Basis (RootedWord V n v) R R :=
  haveI := subsingleton_rootedWord hn v
  haveI : Unique (RootedWord V n v) := uniqueOfSubsingleton (exists_rootedWord hV v).some
  Module.Basis.singleton _ R

omit [DecidableEq V] in
theorem smallBasis_apply {n : ℕ} (hn : n ≤ 1) (hV : Fintype.card V = n + 1) (v : V)
    (w : RootedWord V n v) : smallBasis R hn hV v w = 1 := by
  rw [smallBasis, Module.Basis.singleton_apply]

omit [DecidableEq V] in
theorem smallBasis_coord {n : ℕ} (hn : n ≤ 1) (hV : Fintype.card V = n + 1) (v : V)
    (w : RootedWord V n v) (r : R) : (smallBasis R hn hV v).coord w r = r := by
  rw [smallBasis, Module.Basis.coord_apply, Module.Basis.singleton_repr]

/-- **A basis of the homology of the partition lattice**: the classes of the words that begin with
`v`. -/
def latticeBasis (v : V) : ∀ {n : ℕ}, Fintype.card V = n + 1 →
    Module.Basis (RootedWord V n v) R (LatticeHomology R V (n + 1))
  | 0, hV => smallBasis R zero_le_one hV v
  | 1, hV => smallBasis R le_rfl hV v
  | _ + 2, hV => partitionHomologyBasis R (Nat.card_eq_fintype_card.trans hV) v

omit [DecidableEq V] in
theorem latticeBasis_apply (v : V) : ∀ {n : ℕ} (hV : Fintype.card V = n + 1)
    (w : RootedWord V n v), latticeBasis R v hV w = latticeClass R w.1
  | 0, hV, w => smallBasis_apply R zero_le_one hV v w
  | 1, hV, w => smallBasis_apply R le_rfl hV v w
  | _ + 2, hV, w => partitionHomologyBasis_apply R (Nat.card_eq_fintype_card.trans hV) v w

/-- **The coordinates of the class of a word** `u` with respect to the classes of the words that
begin with `v`: they are, up to the sign of the permutation from `w` to `u`, the coefficients of the
brackets `⁅⋯⁅⁅w₀, w₁⁆, w₂⁆, ⋯⁆` at the associative word `u`. -/
theorem coord_latticeBasis (v : V) : ∀ {n : ℕ} (hV : Fintype.card V = n + 1) (w : RootedWord V n v)
    (u : Fin (n + 1) ≃ V), (latticeBasis R v hV).coord w (latticeClass R u) =
      ((Equiv.Perm.sign (w.1.trans u.symm) : ℤ) : R) * wordCoeff R (List.ofFn u) (wordBracket R w.1)
  | 0, hV, w, u => by
    have h : u = w.1 := Equiv.ext fun i => by
      exact Fintype.card_le_one_iff.1 hV.le _ _
    refine (smallBasis_coord R zero_le_one hV v w _).trans ?_
    rw [h, wordCoeff_wordBracket rfl, ite_eq_left rfl, Equiv.self_trans_symm]
    simp [latticeClass, Equiv.Perm.sign_refl]
  | 1, hV, w, u => by
    have h₂ : ∀ x : Fin (1 + 1), x = 0 ∨ x = 1 := by decide
    refine (smallBasis_coord R le_rfl hV v w _).trans ?_
    by_cases h : u 0 = w.1 0
    · obtain rfl : u = w.1 := by
        have := subsingleton_rootedWord le_rfl v
        exact congrArg Subtype.val (Subsingleton.elim (⟨u, h.trans w.2⟩ : RootedWord V 1 v) w)
      rw [wordCoeff_wordBracket rfl, ite_eq_left rfl, Equiv.self_trans_symm]
      simp [latticeClass, Equiv.Perm.sign_refl]
    · have h₀ : w.1.symm (u 0) = 1 := by
        have : w.1.symm (u 0) ≠ 0 := fun e => h ((Equiv.symm_apply_eq _).1 e)
        exact (h₂ _).resolve_left this
      have h₁ : u 0 = w.1 1 := (Equiv.symm_apply_eq _).1 h₀
      have h₂ : u 1 = w.1 0 := by
        have h₃ : w.1.symm (u 1) ≠ 1 := fun e => by
          have := u.injective ((Equiv.symm_apply_eq _).1 e |>.trans h₁.symm)
          exact absurd this (by decide)
        have h₄ : w.1.symm (u 1) = 0 :=
          (h₂ _).resolve_right h₃
        exact (Equiv.symm_apply_eq _).1 h₄
      have hs : w.1.trans u.symm = Equiv.swap 0 1 := Equiv.ext fun i => by
        rw [Equiv.trans_apply, Equiv.symm_apply_eq]
        fin_cases i
        · simpa using h₂.symm
        · simpa using h₁.symm
      have hne : w.1 0 ≠ w.1 1 := fun e => absurd (w.1.injective e) (by decide)
      rw [hs, Equiv.Perm.sign_swap (by decide)]
      have hu : List.ofFn u = [w.1 1, w.1 0] := by simp [List.ofFn_succ, h₁, h₂]
      have hw : (wordBracket R w.1 : FreeLieAlgebra R V) =
          ⁅FreeLieAlgebra.of R (w.1 0), FreeLieAlgebra.of R (w.1 1)⁆ := by
        rw [coe_wordBracket]
        have : (List.ofFn fun i : Fin 1 => w.1 i.succ) = [] ++ [w.1 1] := by simp [List.ofFn_succ]
        rw [this, leftBracket_concat, leftBracket_nil]
      rw [hu, hw, wordCoeff_lie_of _ (w.1 1) (l := [w.1 1, w.1 0]) (l₁ := [w.1 1]) (l₂ := [w.1 0])
        (x₁ := w.1 0) (x₂ := w.1 1) rfl rfl, wordCoeff_of]
      simp [latticeClass, hne, wordCoeff_of]
  | _ + 2, hV, w, u => by
    refine (coord_partitionHomologyBasis R (Nat.card_eq_fintype_card.trans hV) w u).trans ?_
    exact wordCycle_apply_flagVertices_eq_wordCoeff R u w.1

end Basis

end TopComb.PartitionRep
