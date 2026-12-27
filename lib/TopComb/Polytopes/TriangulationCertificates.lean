module

public import TopComb.Polytopes.IntegralTriangulations
public import TopComb.StrictImplications.MaskCertificates

/-!
# Certificates for triangulations with integral vertices

A list of tetrahedra with integral vertices is given by a list `S` of natural numbers, whose binary
digits are the indices of the vertices. A certificate is a list of integral planes, each with the
two masks of the points on its closed sides. The arithmetic is done once for each plane and each
point; the conditions on pairs of tetrahedra and on the sides of the tetrahedra are then
computations with masks.

* `TopComb.Polytopes.IntegralPlane`: a plane with the masks of its closed sides.
* `TopComb.Polytopes.checkTriangulation`: the Boolean test.
* `TopComb.Polytopes.isLatticeTriangulation_of_check`: **a list that passes the test is a
  triangulation.**
-/

@[expose] public section

open TopComb.StrictImplications TauCeti TauCeti.PreAbstractSimplicialComplex

namespace TopComb.Polytopes

/-- An integral plane with two bit masks: the indices of the points at which the affine function
with the coefficients `coeff` is nonnegative and nonpositive. -/
structure IntegralPlane where
  /-- The coefficients of the affine function. -/
  coeff : ℤ × ℤ × ℤ × ℤ
  /-- The mask of the points at which the function is nonnegative. -/
  nonneg : ℕ
  /-- The mask of the points at which the function is nonpositive. -/
  nonpos : ℕ

variable {n : ℕ} (c : Fin n → ℤ × ℤ × ℤ) (S : List ℕ) (L : List IntegralPlane)

/-- The test that the masks of the plane `p` belong to its affine function. -/
def checkPlane (p : IntegralPlane) : Bool :=
  (List.finRange n).all fun i =>
    let v := latticeValue c p.coeff i
    (p.nonneg.testBit i == decide (0 ≤ v)) && (p.nonpos.testBit i == decide (v ≤ 0))

/-- The test that the plane `p` separates the sets `s` and `t`, and that its points in one of the
sets are common points. -/
def separates (s t : ℕ) (p : IntegralPlane) : Bool :=
  (s &&& p.nonneg == s) && ((t &&& p.nonpos == t) &&
    (((s &&& p.nonpos) &&& t == s &&& p.nonpos) && ((t &&& p.nonneg) &&& s == t &&& p.nonneg)))

/-- The test that any two sets of the list are separated by one of the planes. -/
def checkPairs : List ℕ → Bool
  | [] => true
  | s :: R => (R.all fun t => L.any fun p => separates s t p || separates t s p) && checkPairs R

/-- The test that a set consists of four affinely independent points. -/
def checkTetrahedron (s : ℕ) : Bool :=
  match (List.finRange n).filter fun i : Fin n => s.testBit i with
  | [i, j, k, l] => decide (tripleDet c i j k l ≠ 0)
  | _ => false

/-- The test that the side of `s` opposite to the vertex `x` is contained in another set of the
list, or in one of the planes that have all sets of the list on one side. -/
def checkSide (s x : ℕ) : Bool :=
  (S.any fun t => t != s && oppLE s x t) || L.any fun p =>
    (S.all fun t => t &&& p.nonneg == t) && ((S.any fun t => t &&& p.nonpos != t) &&
      oppLE s x p.nonpos)

/-- **The test for a triangulation** by the tetrahedra in the list `S` with the planes in the list
`L`. -/
def checkTriangulation : Bool :=
  (S.all fun s => decide (s < 2 ^ n)) && ((L.all (checkPlane c)) && (checkPairs L S &&
    ((S.all (checkTetrahedron c)) && S.all fun s => (List.range n).all fun x =>
      !s.testBit x || checkSide S L s x)))

variable {c S L}

private theorem nonneg_iff {p : IntegralPlane} (hp : checkPlane c p = true) (i : Fin n) :
    (p.nonneg.testBit i = true ↔ 0 ≤ latticeValue c p.coeff i) ∧
      (p.nonpos.testBit i = true ↔ latticeValue c p.coeff i ≤ 0) := by
  simp only [checkPlane, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    beq_iff_eq] at hp
  rw [(hp i).1, (hp i).2, decide_eq_true_iff, decide_eq_true_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

private theorem pairwise_of_checkPairs (h : checkPairs L S = true) :
    S.Pairwise fun s t => ∃ p ∈ L, separates s t p = true ∨ separates t s p = true := by
  induction S with
  | nil => exact .nil
  | cons s R ih =>
    simp only [checkPairs, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true] at h
    exact List.pairwise_cons.2 ⟨h.1, ih h.2⟩

private theorem separates_iff {s t : ℕ} {p : IntegralPlane} (hs : s < 2 ^ n) (ht : t < 2 ^ n)
    (hp : checkPlane c p = true) (h : separates s t p = true) :
    (∀ i ∈ maskFace n s, 0 ≤ latticeValue c p.coeff i) ∧
      (∀ i ∈ maskFace n t, latticeValue c p.coeff i ≤ 0) ∧
      (∀ i ∈ maskFace n s, latticeValue c p.coeff i = 0 → i ∈ maskFace n t) ∧
      ∀ i ∈ maskFace n t, latticeValue c p.coeff i = 0 → i ∈ maskFace n s := by
  simp only [separates, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1' := (maskFace_subset_maskFace_iff hs).2 h1
  have h2' := (maskFace_subset_maskFace_iff ht).2 h2
  refine ⟨fun i hi => ((nonneg_iff hp i).1).1 (mem_maskFace.1 (h1' hi)),
    fun i hi => ((nonneg_iff hp i).2).1 (mem_maskFace.1 (h2' hi)), fun i hi h0 => ?_,
    fun i hi h0 => ?_⟩
  · refine maskFace_subset_maskFace h3 (mem_maskFace.2 ?_)
    rw [Nat.testBit_and, mem_maskFace.1 hi, ((nonneg_iff hp i).2).2 h0.le]
    rfl
  · refine maskFace_subset_maskFace h4 (mem_maskFace.2 ?_)
    rw [Nat.testBit_and, mem_maskFace.1 hi, ((nonneg_iff hp i).1).2 h0.ge]
    rfl

/-- **A list that passes the test is a triangulation** of the convex hull of its points. -/
theorem isLatticeTriangulation_of_check (h : checkTriangulation c S L = true) :
    IsLatticeTriangulation c fun s : Fin S.length => maskFace n (S.get s) := by
  simp only [checkTriangulation, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hS, hL, hpairs, htet, hside⟩ := h
  have hget : ∀ s : Fin S.length, S.get s < 2 ^ n := fun s => hS _ (List.get_mem S s)
  refine ⟨?_, fun s => ?_, fun s x hx => ?_⟩
  · have key : ∀ s t : Fin S.length, ∃ ρ : ℤ × ℤ × ℤ × ℤ, s < t →
        (∀ i ∈ maskFace n (S.get s), 0 ≤ latticeValue c ρ i) ∧
        (∀ i ∈ maskFace n (S.get t), latticeValue c ρ i ≤ 0) ∧
        (∀ i ∈ maskFace n (S.get s), latticeValue c ρ i = 0 → i ∈ maskFace n (S.get t)) ∧
        ∀ i ∈ maskFace n (S.get t), latticeValue c ρ i = 0 → i ∈ maskFace n (S.get s) := by
      intro s t
      by_cases hst : s < t
      · obtain ⟨p, hp, h1⟩ := List.pairwise_iff_get.1 (pairwise_of_checkPairs hpairs) s t hst
        rcases h1 with h1 | h1
        · exact ⟨p.coeff, fun _ => separates_iff (hget s) (hget t) (hL p hp) h1⟩
        · obtain ⟨h2, h3, h4, h5⟩ := separates_iff (hget t) (hget s) (hL p hp) h1
          have hneg : ∀ i, latticeValue c (-p.coeff) i = -latticeValue c p.coeff i := fun i => by
            simp only [latticeValue, Prod.fst_neg, Prod.snd_neg]
            ring
          refine ⟨-p.coeff, fun _ => ⟨fun i hi => ?_, fun i hi => ?_, fun i hi h0 => ?_,
            fun i hi h0 => ?_⟩⟩
          · rw [hneg]
            exact neg_nonneg.2 (h3 i hi)
          · rw [hneg]
            exact neg_nonpos.2 (h2 i hi)
          · exact h5 i hi (neg_eq_zero.1 (hneg i ▸ h0))
          · exact h4 i hi (neg_eq_zero.1 (hneg i ▸ h0))
      · exact ⟨0, fun h => (hst h).elim⟩
    choose σ hσ using key
    exact ⟨σ, hσ⟩
  · have h1 := htet _ (List.get_mem S s)
    unfold checkTetrahedron at h1
    split at h1
    · rename_i i j k l he
      refine ⟨i, j, k, l, ?_, by simpa using h1⟩
      ext x
      have h2 : x ∈ (List.finRange n).filter (fun i : Fin n => (S.get s).testBit i) ↔
          (S.get s).testBit x = true := by simp
      rw [he] at h2
      rw [mem_maskFace, ← h2]
      simp
    · simp at h1
  · have hx' := mem_maskFace.1 hx
    have h1 := hside _ (List.get_mem S s) x (List.mem_range.2 x.2)
    rw [hx', Bool.not_true, Bool.false_or] at h1
    simp only [checkSide, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne,
      List.all_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨t, ht, hts, h2⟩ | ⟨p, hp, h2, ⟨t, ht, h3⟩, h4⟩
    · obtain ⟨t, rfl⟩ := List.get_of_mem ht
      exact .inl ⟨t, fun he => hts (maskFace_injOn (hget t) (hget s) he),
        (oppLE_iff (hget s) hx').1 h2⟩
    · refine .inr ⟨p.coeff, fun t i hi => ?_, ?_, fun i hi => ?_⟩
      · exact ((nonneg_iff (hL p hp) i).1).1 (mem_maskFace.1
          (maskFace_subset_maskFace (h2 _ (List.get_mem S t)) hi))
      · obtain ⟨t, rfl⟩ := List.get_of_mem ht
        rw [ne_eq, ← maskFace_subset_maskFace_iff (hget t), Finset.not_subset] at h3
        obtain ⟨i, hi, hi'⟩ := h3
        rw [mem_maskFace, (nonneg_iff (hL p hp) i).2, not_le] at hi'
        exact ⟨t, i, hi, hi'⟩
      · refine le_antisymm (((nonneg_iff (hL p hp) i).2).1 (mem_maskFace.1
          ((oppLE_iff (hget s) hx').1 h4 hi))) ?_
        exact ((nonneg_iff (hL p hp) i).1).1 (mem_maskFace.1 (maskFace_subset_maskFace
          (h2 _ (List.get_mem S s)) (Finset.mem_of_mem_erase hi)))

end TopComb.Polytopes
