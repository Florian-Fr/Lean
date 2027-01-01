module

public import TopComb.CubeColorings.ArrangementFaces
public import TopComb.CubeColorings.InvolutiveComplexes

/-!
# Cellular chains of the fan of a central arrangement

Let `l i` be finitely many linear forms on a real vector space of finite dimension that have only
the zero vector as a common zero. The cones of the fan `TopComb.AffineArrangement.fan l` other than
the origin are the cells of a regular cell decomposition of the unit sphere, see
`TopComb.Arrangement.Salvetti.SphereCells`. This module contains the cellular chains of this
decomposition with coefficients in the field with two elements, with the augmentation and the
antipodal involution.

H. Wu and N. Yang, arXiv:2607.19276, Section 4, use polyhedral chains modulo subdivisions. The
chains of one arrangement have the properties that are used of them: Proposition 4.5 (a boundary map
with square zero), Proposition 4.6 (an augmentation), Lemma 4.7 (the kernel of `1 + U` is its image,
for the antipodal involution `U`), and no chains above the dimension of the sphere.

## Main definitions

* `TopComb.CubeColorings.ArrangementCell l j`: the cells of dimension `j`.
* `TopComb.CubeColorings.arrangementComplex`: the complex of the cellular chains.

## Main results

* `TopComb.CubeColorings.cellBoundary_cellBoundary`, `TopComb.CubeColorings.sum_cellBoundary`: the
  boundary of a boundary is zero, and a boundary has the augmentation zero.
* `TopComb.CubeColorings.ker_one_add_inv_arrangementComplex`: the kernel and the image of `1 + U`.
* `TopComb.CubeColorings.subsingleton_arrangementComplex`: the degrees above the dimension of the
  sphere.
-/

@[expose] public section

open Module Set
open scoped TopComb.SignVector

namespace TopComb.CubeColorings

open AffineArrangement SignVector

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] {l : ι → Dual ℝ V} {j : ℕ}

/-- **The cells of dimension `j`** of the unit sphere for a central arrangement: the faces of the
arrangement, that is, the cones of the fan `AffineArrangement.fan l`, whose linear span has the
dimension `j + 1`. -/
abbrev ArrangementCell (l : ι → Dual ℝ V) (j : ℕ) : Type _ :=
  {σ : Face (centralForms l) // finrank ℝ (faceSubspace l σ.signs) = j + 1}

noncomputable instance [Finite ι] (l : ι → Dual ℝ V) (j : ℕ) : Fintype (ArrangementCell l j) :=
  Fintype.ofFinite _

/-- The cone of a cell is not the origin. -/
theorem ArrangementCell.signs_ne_zero (h : HasTrivialKernel l) (σ : ArrangementCell l j) :
    σ.1.signs ≠ 0 := fun h0 => by
  have h1 := σ.2
  rw [h0, faceSubspace_zero h, finrank_bot] at h1
  omega

/-- The opposite cell. -/
noncomputable def ArrangementCell.neg (σ : ArrangementCell l j) : ArrangementCell l j :=
  ⟨σ.1.opp, (congrArg (fun S : Submodule ℝ V => finrank ℝ S) faceSubspace_neg).trans σ.2⟩

@[simp]
theorem ArrangementCell.signs_neg (σ : ArrangementCell l j) : σ.neg.1.signs = -σ.1.signs := rfl

theorem ArrangementCell.neg_involutive :
    Function.Involutive (ArrangementCell.neg (l := l) (j := j)) := fun _ =>
  Subtype.ext (Face.ext (neg_neg _))

theorem ArrangementCell.neg_ne (h : HasTrivialKernel l) (σ : ArrangementCell l j) :
    σ.neg ≠ σ := fun h' => by
  refine σ.signs_ne_zero h (funext fun i => ?_)
  have h1 : ∀ s : SignType, -s = s → s = 0 := by decide
  exact h1 _ (congrFun (congrArg (fun σ : ArrangementCell l j => σ.1.signs) h') i)

theorem ArrangementCell.neg_le_neg {k : ℕ} {τ : ArrangementCell l j} {σ : ArrangementCell l k} :
    τ.neg.1 ≤ σ.neg.1 ↔ τ.1 ≤ σ.1 := neg_conforms_neg

variable [Finite ι]

open Classical in
/-- The number of the cells of dimension `j` between two faces whose dimensions are `j` and `j + 2`
is even. The dimension of a cell is one less than that of its cone. -/
theorem card_cells_between [FiniteDimensional ℝ V] {τ σ : Face (centralForms l)}
    (hτ : finrank ℝ (faceSubspace l τ.signs) = j)
    (hσ : finrank ℝ (faceSubspace l σ.signs) = j + 2) :
    ((Finset.univ.filter fun ρ : ArrangementCell l j => τ ≤ ρ.1 ∧ ρ.1 ≤ σ).card : ZMod 2) = 0 := by
  by_cases h : τ ≤ σ
  · obtain ⟨ρ₁, ρ₂, hne, hρ⟩ := exists_two_faces_between h (by rw [hσ, hτ])
    rw [hτ] at hρ
    obtain ⟨h1, h1', h1''⟩ := (hρ ρ₁).2 (Or.inl rfl)
    obtain ⟨h2, h2', h2''⟩ := (hρ ρ₂).2 (Or.inr rfl)
    have h3 : (Finset.univ.filter fun ρ : ArrangementCell l j => τ ≤ ρ.1 ∧ ρ.1 ≤ σ) =
        {⟨ρ₁, h1''⟩, ⟨ρ₂, h2''⟩} := by
      ext ρ
      have h4 := hρ ρ.1
      simp only [ρ.2, and_true] at h4
      simp [h4, Subtype.ext_iff]
    rw [h3, Finset.card_pair fun h => hne (congrArg Subtype.val h)]
    rfl
  · rw [Finset.filter_false_of_mem fun ρ _ h' => h (h'.1.trans h'.2)]
    simp

/-- The kernel and the image of `1 + σ` for an involution `σ` without fixed points of a finite set,
on the functions on this set. -/
theorem ker_one_add_funLeft_eq_range {B : Type*} [Finite B] {σ : B → B}
    (hσ : Function.Involutive σ) (h : ∀ b, σ b ≠ b) :
    LinearMap.ker (1 + LinearMap.funLeft (ZMod 2) (ZMod 2) σ) =
      LinearMap.range (1 + LinearMap.funLeft (ZMod 2) (ZMod 2) σ) := by
  have h1 := (ker_one_add_eq_range_one_add_iff hσ).2 h
  have := Fintype.ofFinite B
  let e := Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) B
  have he : ∀ x, (1 + LinearMap.funLeft (ZMod 2) (ZMod 2) σ) (e x) =
      e ((1 + Finsupp.lmapDomain (ZMod 2) (ZMod 2) σ) x) := fun x => by
    funext b
    have h2 := Finsupp.mapDomain_apply_of_injective hσ.injective x (σ b)
    rw [hσ b] at h2
    simp [e, LinearMap.funLeft, h2]
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [LinearMap.mem_ker, he, LinearEquiv.map_eq_zero_iff, ← LinearMap.mem_ker, h1]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨e z, he z⟩
  · rintro ⟨z, hz⟩
    obtain ⟨z, rfl⟩ := e.surjective z
    exact ⟨z, e.injective ((he z).symm.trans hz)⟩

open Classical in
/-- The boundary map: the value of the boundary of a chain at a cell is the sum of the values at the
cells whose facet it is. The boundary of a cell is the sum of its facets. -/
noncomputable def cellBoundary (l : ι → Dual ℝ V) (j : ℕ) :
    (ArrangementCell l (j + 1) → ZMod 2) →ₗ[ZMod 2] ArrangementCell l j → ZMod 2 where
  toFun f τ := ∑ σ with τ.1 ≤ σ.1, f σ
  map_add' f g := by
    funext τ
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c f := by
    funext τ
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]

open Classical in
theorem cellBoundary_apply (f : ArrangementCell l (j + 1) → ZMod 2) (τ : ArrangementCell l j) :
    cellBoundary l j f τ = ∑ σ with τ.1 ≤ σ.1, f σ := rfl

open Classical in
/-- **The boundary of a boundary is zero**, the analogue of Proposition 4.5 of arXiv:2607.19276. -/
theorem cellBoundary_cellBoundary [FiniteDimensional ℝ V]
    (f : ArrangementCell l (j + 2) → ZMod 2) :
    cellBoundary l j (cellBoundary l (j + 1) f) = 0 := by
  funext τ
  simp only [cellBoundary_apply]
  rw [Finset.sum_comm' (t' := Finset.univ)
    (s' := fun σ => Finset.univ.filter fun ρ => τ.1 ≤ ρ.1 ∧ ρ.1 ≤ σ.1) (by simp)]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_cells_between τ.2 σ.2, zero_mul]

open Classical in
/-- **The sum of the values of a boundary of dimension zero is zero**, the analogue of Proposition
4.6 of arXiv:2607.19276. -/
theorem sum_cellBoundary [FiniteDimensional ℝ V] (h : HasTrivialKernel l)
    (f : ArrangementCell l 1 → ZMod 2) : ∑ ρ, cellBoundary l 0 f ρ = 0 := by
  simp only [cellBoundary_apply]
  rw [Finset.sum_comm' (t' := Finset.univ)
    (s' := fun σ => Finset.univ.filter fun ρ => ρ.1 ≤ σ.1) (by simp)]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have h0 : ∀ ρ : Face (centralForms l), faceOf (centralForms l) 0 ≤ ρ := fun ρ i hi =>
    absurd (signVector_eq_zero_iff.2 (map_zero (l i))) hi
  have h1 : signVector (centralForms l) 0 = 0 :=
    funext fun i => signVector_eq_zero_iff.2 (map_zero (l i))
  have h2 := card_cells_between (l := l) (τ := faceOf (centralForms l) 0) (σ := σ.1) (j := 0)
    (by rw [signs_faceOf, h1, faceSubspace_zero h, finrank_bot]) σ.2
  simp only [h0, true_and] at h2
  rw [Finset.sum_const, nsmul_eq_mul, h2, zero_mul]

theorem cellBoundary_neg (f : ArrangementCell l (j + 1) → ZMod 2) :
    cellBoundary l j (fun σ => f σ.neg) = fun τ => cellBoundary l j f τ.neg := by
  classical
  funext τ
  simp only [cellBoundary_apply]
  refine Finset.sum_equiv ArrangementCell.neg_involutive.toPerm (fun σ => ?_) fun σ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ArrangementCell.neg_le_neg.symm

/-- **The cellular chains of the fan of a central arrangement**, with coefficients in the field with
two elements. The forms `l i` have the common zero `0` only. A chain in the degree `j` is a function
on the cells of dimension `j`, the boundary of a cell is the sum of its facets, the augmentation of
a cell of dimension `0` is `1`, and the involution exchanges opposite cells. This complex has the
role of the complex of polyhedral chains in arXiv:2607.19276, Section 4: the properties that are
used are Propositions 4.5 and 4.6 and Lemma 4.7 of that paper. -/
noncomputable def arrangementComplex [FiniteDimensional ℝ V] (l : ι → Dual ℝ V)
    (h : HasTrivialKernel l) : InvolutiveComplex where
  X j := ArrangementCell l j → ZMod 2
  d j := cellBoundary l j
  d_d _ f := cellBoundary_cellBoundary f
  aug :=
    { toFun := fun f => ∑ σ, f σ
      map_add' := fun f g => by simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply] }
  aug_d f := sum_cellBoundary h f
  inv j := LinearMap.funLeft (ZMod 2) (ZMod 2) ArrangementCell.neg
  inv_inv _ f := funext fun σ => congrArg f (ArrangementCell.neg_involutive σ)
  d_inv _ f := cellBoundary_neg f
  aug_inv f := Fintype.sum_equiv ArrangementCell.neg_involutive.toPerm _ _ fun _ => rfl

variable [FiniteDimensional ℝ V] {h : HasTrivialKernel l}

open Classical in
theorem arrangementComplex_d_apply (f : ArrangementCell l (j + 1) → ZMod 2)
    (τ : ArrangementCell l j) :
    (arrangementComplex l h).d j f τ = ∑ σ with τ.1 ≤ σ.1, f σ := rfl

open Classical in
/-- The boundary of a cell is the sum of its facets. -/
theorem arrangementComplex_d_single (σ : ArrangementCell l (j + 1)) :
    (arrangementComplex l h).d j (Pi.single σ 1 : ArrangementCell l (j + 1) → ZMod 2) =
      ∑ τ : ArrangementCell l j with τ.1 ≤ σ.1, (Pi.single τ 1 : ArrangementCell l j → ZMod 2) := by
  funext τ
  rw [arrangementComplex_d_apply]
  simp [Pi.single_apply, Finset.sum_apply]

theorem arrangementComplex_aug_apply (f : ArrangementCell l 0 → ZMod 2) :
    (arrangementComplex l h).aug f = ∑ σ, f σ := rfl

theorem arrangementComplex_inv_apply (f : ArrangementCell l j → ZMod 2) (σ : ArrangementCell l j) :
    (arrangementComplex l h).inv j f σ = f σ.neg := rfl

/-- There are no chains above the dimension of the unit sphere. -/
theorem subsingleton_arrangementComplex (hj : finrank ℝ V ≤ j) :
    Subsingleton ((arrangementComplex l h).X j) :=
  haveI : IsEmpty (ArrangementCell l j) := ⟨fun σ => by
    have h1 := σ.2
    have h2 := Submodule.finrank_le (faceSubspace l σ.1.signs)
    omega⟩
  inferInstanceAs (Subsingleton (ArrangementCell l j → ZMod 2))

/-- **The kernel and the image of `1 + U` for the antipodal involution `U`**: the analogue of Lemma
4.7 of arXiv:2607.19276 for the cellular chains of the fan. -/
theorem ker_one_add_inv_arrangementComplex (j : ℕ) :
    LinearMap.ker (1 + (arrangementComplex l h).inv j) =
      LinearMap.range (1 + (arrangementComplex l h).inv j) :=
  ker_one_add_funLeft_eq_range ArrangementCell.neg_involutive fun σ => σ.neg_ne h

end TopComb.CubeColorings
