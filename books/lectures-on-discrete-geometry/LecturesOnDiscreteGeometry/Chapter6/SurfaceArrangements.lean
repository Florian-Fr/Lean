module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Arrangement.FaceCounts.FaceComponents
public import TopComb.RealAlg.ArrangementComponents
public import TopComb.RealAlg.UnivariateSigns
public import TopComb.RealAlg.ZeroPatterns

/-!
# Chapter 6: Arrangements of zero sets of polynomials

J. Matoušek, *Lectures on Discrete Geometry*, Section 6.2, pp. 130–131 and 135–136.

For sets `A_1, …, A_n` in a topological space the set `SetArrangement.membershipClass A x` consists
of the points that lie in the same sets `A_i` as `x`. The faces of the arrangement of the sets `A_i`
are the connected components of these classes; `SetArrangement.face A x` is the face that contains
`x`, and `SetArrangement.faces A` is the set of all faces.
-/

public section

open MvPolynomial Module TopComb TopComb.AffineArrangement

namespace LecturesOnDiscreteGeometry

variable {n d D : ℕ}

/-- **The arrangement of arbitrary sets** (p. 130). The faces of the arrangement of `A_1, …, A_n`
are the maximal connected sets whose points all lie in the same sets `A_i`. They form a partition of
the space. -/
theorem page_130_arrangement (A : Fin n → Set (EuclideanSpace ℝ (Fin d))) :
    (∀ F, F ∈ SetArrangement.faces A ↔
      Maximal (fun C => IsConnected C ∧ ∀ x ∈ C, ∀ y ∈ C, ∀ i, x ∈ A i ↔ y ∈ A i) F) ∧
      Setoid.IsPartition (SetArrangement.faces A) := by
  refine ⟨fun F => ⟨?_, fun hF => ?_⟩, SetArrangement.isPartition_faces⟩
  · rintro ⟨x, rfl⟩
    refine ⟨⟨SetArrangement.isConnected_face, fun y hy z hz i =>
      (SetArrangement.face_subset hy i).trans (SetArrangement.face_subset hz i).symm⟩, ?_⟩
    intro C hC hFC
    have hx : x ∈ C := hFC SetArrangement.mem_face_self
    exact SetArrangement.subset_face hC.1.isPreconnected hx fun y hy i => hC.2 y hy x hx i
  · obtain ⟨x, hx⟩ := hF.prop.1.nonempty
    have h1 : F ⊆ SetArrangement.face A x := SetArrangement.subset_face hF.prop.1.isPreconnected hx
      fun y hy i => hF.prop.2 y hy x hx i
    refine ⟨x, Set.Subset.antisymm (hF.le_of_ge ⟨SetArrangement.isConnected_face,
      fun y hy z hz i => (SetArrangement.face_subset hy i).trans
        (SetArrangement.face_subset hz i).symm⟩ h1) h1⟩

/-- **The two definitions agree for hyperplanes** (p. 130). The faces of the arrangement of the sets
`{x | f_i x = 0}`, for affine forms `f_i`, are the nonempty sets of points with given signs of the
forms. -/
theorem page_130_hyperplanes (f : Fin n → EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    SetArrangement.faces (fun i => {x | f i x = 0}) =
      {F | ∃ σ : Fin n → SignType, F = faceSet f σ ∧ F.Nonempty} := by
  have h1 : (fun i => (hyperplane (f i) : Set (EuclideanSpace ℝ (Fin d)))) =
      fun i => {x | f i x = 0} := by
    funext i
    ext x
    exact mem_hyperplane
  rw [← h1, faces_hyperplanes]
  ext F
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ, rfl, hσ⟩
  · rintro ⟨σ, rfl, hσ⟩
    exact ⟨σ, hσ, rfl⟩

/-- **Theorem 6.2.1** (p. 131), with the constant `48 e` for the faces and `32 e` for the sign
patterns. Let `p_1, …, p_n` be real polynomials of degree at most `D ≥ 1` in `d` variables, `n ≥ d`.
The arrangement of their zero sets has finitely many faces, at most `(48 e D n / d)^d`. The number
of the sign patterns `(sign p_1(x), …, sign p_n(x))` is at most the number of the faces and at most
`(32 e D n / d)^d`. -/
theorem theorem_6_2_1 (p : Fin n → MvPolynomial (Fin d) ℝ) (hD : 1 ≤ D)
    (hp : ∀ i, (p i).totalDegree ≤ D) (hn : d ≤ n) :
    (SetArrangement.faces fun i => {x | eval x (p i) = 0}).Finite ∧
      ((SetArrangement.faces fun i => {x | eval x (p i) = 0}).ncard : ℝ) ≤
        (48 * Real.exp 1 * D * n / d) ^ d ∧
      {σ : Fin n → SignType | ∃ x, ∀ i, SignType.sign (eval x (p i)) = σ i}.ncard ≤
        (SetArrangement.faces fun i => {x | eval x (p i) = 0}).ncard ∧
      ({σ : Fin n → SignType | ∃ x, ∀ i, SignType.sign (eval x (p i)) = σ i}.ncard : ℝ) ≤
        (32 * Real.exp 1 * D * n / d) ^ d := by
  have h1 := RealAlg.ncard_faces_zeroSets_le hD p hp (by simpa using hn)
  have h2 := RealAlg.ncard_signPatterns_le hD p hp (by simpa using hn)
  have h3 : {σ : Fin n → SignType | ∃ x, ∀ i, SignType.sign (eval x (p i)) = σ i} =
      RealAlg.signPatterns p := by
    ext σ
    exact exists_congr fun x => funext_iff.symm
  rw [Fintype.card_fin, Fintype.card_fin] at h1 h2
  refine ⟨RealAlg.finite_faces_zeroSets p, h1, ?_, h3 ▸ h2⟩
  rw [h3]
  -- the sign pattern of a face
  choose! g hg using fun (F : Set (Fin d → ℝ))
    (hF : F ∈ SetArrangement.faces fun i => {x | eval x (p i) = 0}) => hF
  have hfin := RealAlg.finite_faces_zeroSets p
  refine (Set.ncard_le_ncard ?_ (hfin.image fun F i => SignType.sign (eval (g F) (p i)))).trans
    (Set.ncard_image_le hfin)
  rintro _ ⟨x, rfl⟩
  have hF : SetArrangement.face (fun i => {x | eval x (p i) = 0}) x ∈
    SetArrangement.faces fun i => {x | eval x (p i) = 0} := ⟨x, rfl⟩
  refine ⟨_, hF, funext fun i => ?_⟩
  refine SetArrangement.sign_eq_of_mem_face (p := fun i (x : Fin d → ℝ) => eval x (p i))
    (fun i => continuous_eval (p i)) ?_ i
  exact (hg _ hF).subset SetArrangement.mem_face_self

/-- **The bound `C(d, D) n^d`** (p. 131). For `d` and `D` fixed the arrangement of the zero sets of
`n ≥ 1` real polynomials of degree at most `D ≥ 1` in `d` variables has finitely many
faces, at most `(48 e D n)^d`, without a condition on `n` and `d`. -/
theorem page_131_faces (p : Fin n → MvPolynomial (Fin d) ℝ) (hD : 1 ≤ D)
    (hp : ∀ i, (p i).totalDegree ≤ D) (hn : 1 ≤ n) :
    (SetArrangement.faces fun i => {x | eval x (p i) = 0}).Finite ∧
      ((SetArrangement.faces fun i => {x | eval x (p i) = 0}).ncard : ℝ) ≤
        (48 * Real.exp 1 * D * n) ^ d := by
  refine ⟨RealAlg.finite_faces_zeroSets p, ?_⟩
  have : NeZero n := ⟨by omega⟩
  have h1 := RealAlg.ncard_faces_zeroSets_le_pow hD p hp
  rwa [Fintype.card_fin, Fintype.card_fin] at h1

/-- **Exercise 6.2.1** (p. 131 and p. 139). `n` real polynomials of degree at most `D` in one
variable have at most `2 n D + 1` sign patterns. -/
theorem exercise_6_2_1 (p : Fin n → Polynomial ℝ) (hp : ∀ i, (p i).natDegree ≤ D) :
    {σ : Fin n → SignType | ∃ x, ∀ i, SignType.sign ((p i).eval x) = σ i}.ncard ≤
      2 * n * D + 1 := by
  have h1 := RealAlg.ncard_range_sign_eval_le p hp
  rw [Fintype.card_fin] at h1
  convert h1 using 2
  ext σ
  exact exists_congr fun x => funext_iff.symm

/-- **The number of cells** (p. 135), with the constant `32 e`. The cells are the faces on which
none of the polynomials vanishes, which means the components of the complement of the union of the
zero sets. For `n ≥ d` polynomials of degree at most `D ≥ 1` there are finitely many cells, at most
`(32 e D n / d)^d`. -/
theorem page_135_cells (p : Fin n → MvPolynomial (Fin d) ℝ) (hD : 1 ≤ D)
    (hp : ∀ i, (p i).totalDegree ≤ D) (hn : d ≤ n) :
    Finite (ConnectedComponents ↥{x : Fin d → ℝ | ∀ i, eval x (p i) ≠ 0}) ∧
      (Nat.card (ConnectedComponents ↥{x : Fin d → ℝ | ∀ i, eval x (p i) ≠ 0}) : ℝ) ≤
        (32 * Real.exp 1 * D * n / d) ^ d := by
  have h1 := RealAlg.ncard_cells_zeroSets_le hD p hp (by simpa using hn)
  rw [Fintype.card_fin, Fintype.card_fin] at h1
  set W : Set (Fin d → ℝ) := {x | ∀ i, eval x (p i) ≠ 0} with hW
  have hfin : (SetArrangement.face (RealAlg.zeroSets p) '' W).Finite :=
    (RealAlg.finite_faces_zeroSets p).subset (Set.image_subset_range _ _)
  -- a component of the complement is mapped to the face of one of its points
  have hclass : ∀ x ∈ W, SetArrangement.membershipClass (RealAlg.zeroSets p) x = W := fun x hx => by
    ext y
    exact forall_congr' fun i => ⟨fun h h0 => hx i (h.1 h0), fun h => iff_of_false h (hx i)⟩
  choose r hr using fun c : ConnectedComponents W => ConnectedComponents.surjective_coe c
  let f : ConnectedComponents W → SetArrangement.face (RealAlg.zeroSets p) '' W := fun c =>
    ⟨SetArrangement.face (RealAlg.zeroSets p) (r c), r c, (r c).2, rfl⟩
  have hf : Function.Injective f := fun c c' h => by
    have h3 : (r c').1 ∈ SetArrangement.face (RealAlg.zeroSets p) (r c) :=
      (Subtype.ext_iff.1 h).symm.subset SetArrangement.mem_face_self
    rw [SetArrangement.face, hclass _ (r c).2, connectedComponentIn_eq_image (r c).2] at h3
    obtain ⟨y, hy, hyr⟩ := h3
    rw [Subtype.ext hyr] at hy
    rw [← hr c, ← hr c']
    exact (ConnectedComponents.coe_eq_coe'.2 hy).symm
  have := hfin.to_subtype
  refine ⟨Finite.of_injective f hf, le_trans (Nat.cast_le.2 ?_) h1⟩
  exact (Nat.card_le_card_of_injective f hf).trans_eq (Nat.card_coe_set_eq _)

/-- **Zero patterns** (p. 136). Let `p_1, …, p_n` be polynomials of degree at most `D` in `d`
variables over a field. There are at most `C(D n + d, d)` sets of the form `{i | p_i(x) = 0}`. -/
theorem page_136_zero_patterns {F : Type*} [Field F] (p : Fin n → MvPolynomial (Fin d) F)
    (hp : ∀ i, (p i).totalDegree ≤ D) :
    {Z : Set (Fin n) | ∃ x, ∀ i, eval x (p i) = 0 ↔ i ∈ Z}.ncard ≤ (D * n + d).choose d := by
  have h1 := RealAlg.ncard_zeroPatterns_le hp
  rw [Fintype.card_fin, Fintype.card_fin] at h1
  convert h1 using 2
  ext Z
  exact exists_congr fun x => (Set.ext_iff (a := {i | eval x (p i) = 0})).symm

end LecturesOnDiscreteGeometry
