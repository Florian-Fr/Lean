module

public import TopComb.CellShelling.Polytopes
public import TopComb.CellShelling.RegularCW
public import TopComb.CellPosets.ShellableExamples
public import TopComb.LexShelling.BruhatLabeling

/-!
# Shellable regular cell decompositions of spheres

Let `P` be a finite graded thin poset with least element `⊥` and greatest element `⊤`, of rank
`d + 2`. If the dual of `P` is CL-shellable, that is, if `P ∖ {⊤}` has a shelling as a poset of
faces, then the open interval from `⊥` to `⊤` is the face poset of a regular CW decomposition of the
sphere of dimension `d`, and this decomposition has a shelling. This is applied to face lattices of
polytopes, to oriented matroids and to intervals in the Bruhat order.

## Main results

* `isShellable_withBot_iff`: the poset of the faces of a cell complex, given as an open interval.
* `exists_regular_sphere_of_isShellable`, `exists_regular_sphere_of_isCLShellable_dual`: **thin dual
  CL-shellable posets are face posets of shellable regular cell decompositions of spheres.**
* `exists_regular_sphere_polytope`: the boundary of a polytope.
* `exists_regular_sphere_orientedMatroid`: the big sphere of an oriented matroid.
* `isShellable_Iio_top_bruhat`, `exists_regular_sphere_bruhat`: Bruhat intervals.

## References

* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984), 7–16.
* A. Björner, M. Wachs, *Bruhat order of Coxeter groups and shellability*, Adv. Math. 43 (1982),
  87–100.
* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented matroids*, second
  edition, Cambridge University Press, 1999.
* G. Danaraj, V. Klee, *Shellings of spheres and polytopes*, Duke Math. J. 41 (1974), 443–451.
-/

@[expose] public section

open OrderDual Set Metric Topology TopComb.LexShelling TopComb.CW
open TauCeti.AbstractSimplicialComplex

universe u

namespace TopComb.CellShelling

section Poset

variable {P : Type u} [PartialOrder P] [BoundedOrder P]

/-- Let the poset `Q` of the cells of a complex be isomorphic to the open interval from `⊥` to `⊤`
in a poset `P`. Then `Q` with the empty face is shellable if and only if `P ∖ {⊤}` is. -/
theorem isShellable_withBot_iff {Q : Type*} [PartialOrder Q] (e : Q ≃o Ioo (⊥ : P) ⊤)
    (hP : (⊥ : P) < ⊤) :
    IsShellable (univ : Set (WithBot Q)) ↔ IsShellable (Iio (⊤ : P)) := by
  let f : WithBot Q → P := WithBot.recBotCoe ⊥ fun q => (e q).1
  have hf : ∀ x y, f x ≤ f y ↔ x ≤ y := fun x y => by
    cases x with
    | bot => exact iff_of_true (bot_le (α := P)) bot_le
    | coe x =>
      cases y with
      | bot => exact iff_of_false (e x).2.1.not_ge (WithBot.not_coe_le_bot x)
      | coe y => exact (e.le_iff_le (x := x) (y := y)).trans WithBot.coe_le_coe.symm
  refine (isShellable_congr_of_image (OrderEmbedding.ofMapLEIff f hf) isLowerSet_univ ?_
    (IsLowerSet.Iio _)).symm
  ext x
  rw [image_univ, mem_Iio]
  constructor
  · rintro ⟨q, rfl⟩
    cases q with
    | bot => exact hP
    | coe q => exact (e q).2.2
  · intro hx
    rcases (bot_le (a := x)).eq_or_lt with rfl | hx'
    · exact ⟨⊥, rfl⟩
    · exact ⟨(e.symm ⟨x, hx', hx⟩ : Q), congrArg Subtype.val (e.apply_symm_apply _)⟩

variable [GradeOrder ℕ P] [Finite P]

/-- **Shellable thin posets are face posets of shellable regular cell decompositions of spheres**
(G. Danaraj and V. Klee, 1974; A. Björner, 1984). Let `P` be a finite graded poset of rank `d + 2`
with least and greatest element in which every interval of rank two has four elements, and let
`P ∖ {⊤}` have a shelling as a poset of faces. The order complex of the open interval from `⊥` to
`⊤` is homeomorphic to the sphere of dimension `d`. It has the structure of a finite regular CW
complex whose face poset is the open interval, and this CW complex has a shelling. -/
theorem exists_regular_sphere_of_isShellable (hP : Order.IsThinPoset P) {d : ℕ}
    (hrank : grade ℕ (⊤ : P) = grade ℕ (⊥ : P) + (d + 2)) (h : IsShellable (Iio (⊤ : P))) :
    Nonempty ((orderComplex (Ioo (⊥ : P) ⊤)).Realization ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
    ∃ _ : CWComplex (univ : Set (orderComplex (Ioo (⊥ : P) ⊤)).Realization),
      CW.IsRegularCW (univ : Set (orderComplex (Ioo (⊥ : P) ⊤)).Realization) ∧
      RelCWComplex.Finite (univ : Set (orderComplex (Ioo (⊥ : P) ⊤)).Realization) ∧
      Nonempty (Ioo (⊥ : P) ⊤ ≃o FacePoset (orderComplex (Ioo (⊥ : P) ⊤)).Realization) ∧
      ∃ l : List (FacePoset (orderComplex (Ioo (⊥ : P) ⊤)).Realization), IsCWShelling univ l := by
  have hlt : (⊥ : P) < ⊤ := bot_le.lt_of_ne fun h => by
    rw [← h] at hrank
    omega
  have hshell : (orderComplex (Ioo (⊥ : P) ⊤)).IsShellable d := by
    rw [AbstractSimplicialComplex.isShellable_def, isShellable_iff_isNonpureShellable]
    refine ⟨h.isNonpureShellable_orderComplex_Ioo, ?_⟩
    have h := Order.isPure_orderComplex_Ioo (⊥ : P) ⊤
    rwa [show grade ℕ (⊤ : P) - grade ℕ (⊥ : P) - 2 = d by omega] at h
  obtain ⟨⟨e⟩, C, h1, h2, ⟨φ⟩⟩ := CellPosets.exists_regular_sphere_of_isThinPoset hP hrank hshell
  obtain ⟨x⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin (d + 1))))
    (r := 1)).mpr zero_le_one |>.coe_sort
  have : Nonempty (orderComplex (Ioo (⊥ : P) ⊤)).Realization := ⟨e.symm x⟩
  exact ⟨⟨e⟩, C, h1, h2, ⟨φ⟩,
    exists_isCWShelling_iff.mpr ((isShellable_withBot_iff φ.symm hlt).mpr h)⟩

/-- **Thin posets with CL-shellable dual are face posets of regular cell decompositions of spheres**
(A. Björner, 1984), and these decompositions have shellings. -/
theorem exists_regular_sphere_of_isCLShellable_dual (hP : Order.IsThinPoset P) {d : ℕ}
    (hrank : grade ℕ (⊤ : P) = grade ℕ (⊥ : P) + (d + 2)) (h : IsCLShellable Pᵒᵈ) :
    Nonempty ((orderComplex (Ioo (⊥ : P) ⊤)).Realization ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
    ∃ _ : CWComplex (univ : Set (orderComplex (Ioo (⊥ : P) ⊤)).Realization),
      CW.IsRegularCW (univ : Set (orderComplex (Ioo (⊥ : P) ⊤)).Realization) ∧
      RelCWComplex.Finite (univ : Set (orderComplex (Ioo (⊥ : P) ⊤)).Realization) ∧
      Nonempty (Ioo (⊥ : P) ⊤ ≃o FacePoset (orderComplex (Ioo (⊥ : P) ⊤)).Realization) ∧
      ∃ l : List (FacePoset (orderComplex (Ioo (⊥ : P) ⊤)).Realization), IsCWShelling univ l :=
  exists_regular_sphere_of_isShellable hP hrank (isShellable_Iio_top_iff.mpr h)

end Poset

/-! ### Polytopes -/

/-- **The boundary of a polytope.** The faces of a polytope `P` of dimension `d + 1`, without the
empty face and `P`, are the cells of a regular CW decomposition of the sphere of dimension `d`, and
this decomposition has a shelling (H. Bruggesser and P. Mani, 1971). -/
theorem exists_regular_sphere_polytope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P) (hne : P.Nonempty) {d : ℕ}
    (hd : Convex.affineDim P = d + 1) :
    Nonempty ((orderComplex (Ioo (⊥ : Polytopes.FaceLattice P) ⊤)).Realization ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
    ∃ _ : CWComplex (univ : Set (orderComplex (Ioo (⊥ : Polytopes.FaceLattice P) ⊤)).Realization),
      CW.IsRegularCW (univ : Set (orderComplex (Ioo (⊥ : Polytopes.FaceLattice P) ⊤)).Realization) ∧
      RelCWComplex.Finite
        (univ : Set (orderComplex (Ioo (⊥ : Polytopes.FaceLattice P) ⊤)).Realization) ∧
      Nonempty (Ioo (⊥ : Polytopes.FaceLattice P) ⊤ ≃o
        FacePoset (orderComplex (Ioo (⊥ : Polytopes.FaceLattice P) ⊤)).Realization) ∧
      ∃ l : List (FacePoset (orderComplex (Ioo (⊥ : Polytopes.FaceLattice P) ⊤)).Realization),
        IsCWShelling univ l := by
  have : Fact (Convex.IsPolytope P) := ⟨hP⟩
  refine exists_regular_sphere_of_isShellable Polytopes.isThinPoset_faceLattice ?_
    (isShellable_boundary_polytope hP)
  rw [Polytopes.grade_faceLattice, Polytopes.grade_faceLattice]
  change Polytopes.faceRank P = Polytopes.faceRank (∅ : Set E) + (d + 2)
  rw [Polytopes.faceRank_empty, Polytopes.faceRank_of_nonempty hne, hd, zero_add]

/-! ### Oriented matroids -/

/-- **The big sphere of an oriented matroid** (J. Folkman and J. Lawrence, 1978; A. Björner and
others). The nonzero covectors of an oriented matroid of rank `d + 1` are the cells of a regular CW
decomposition of the sphere of dimension `d`, and this decomposition has a shelling. -/
theorem exists_regular_sphere_orientedMatroid {E : Type*} [Finite E] (M : OrientedMatroid E) {d : ℕ}
    (hr : M.rank = d + 1) :
    Nonempty ((orderComplex (Ioo (⊥ : M.FaceLattice) ⊤)).Realization ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
    ∃ _ : CWComplex (univ : Set (orderComplex (Ioo (⊥ : M.FaceLattice) ⊤)).Realization),
      CW.IsRegularCW (univ : Set (orderComplex (Ioo (⊥ : M.FaceLattice) ⊤)).Realization) ∧
      RelCWComplex.Finite (univ : Set (orderComplex (Ioo (⊥ : M.FaceLattice) ⊤)).Realization) ∧
      Nonempty (Ioo (⊥ : M.FaceLattice) ⊤ ≃o
        FacePoset (orderComplex (Ioo (⊥ : M.FaceLattice) ⊤)).Realization) ∧
      ∃ l : List (FacePoset (orderComplex (Ioo (⊥ : M.FaceLattice) ⊤)).Realization),
        IsCWShelling univ l := by
  have : Finite M.FaceLattice := inferInstanceAs (Finite (Option M.Covector))
  refine exists_regular_sphere_of_isCLShellable_dual M.isThinPoset_faceLattice ?_
    (isCLShellable_dual_faceLattice M)
  simp [hr, show M.faceRank ⊥ = 0 from M.corank_zero]

/-! ### The Bruhat order -/

section Bruhat

open BruhatPoset

variable {B W : Type u} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {u v : BruhatPoset cs}

/-- **Boundaries of Bruhat intervals are shellable** (A. Björner and M. Wachs, 1982). For `u ≤ v` in
the Bruhat order of a Coxeter group the elements `x` with `u ≤ x < v` have a shelling as a poset of
faces, with `u` as the empty face. -/
theorem isShellable_Iio_top_bruhat [Fact (u ≤ v)] : IsShellable (Iio (⊤ : Icc u v)) := by
  have : Fact (toDual v ≤ toDual u) := ⟨toDual_le_toDual.mpr (Fact.out : u ≤ v)⟩
  have hfin : Finite (Icc (toDual v) (toDual u)) := (Set.finite_Icc _ _).to_subtype
  let φ : (Icc u v)ᵒᵈ ≃o Icc (toDual v) (toDual u) :=
    { toFun := fun x => ⟨toDual (ofDual x).1, (ofDual x).2.2, (ofDual x).2.1⟩
      invFun := fun x => toDual ⟨ofDual x.1, x.2.2, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have : Finite (Icc u v)ᵒᵈ := .of_equiv _ φ.symm.toEquiv
  have : Finite (Icc u v) := this
  refine isShellable_Iio_top_iff.mpr ((isCLShellable_dual_Icc cs u v).of_orderEmbedding
    φ.toOrderEmbedding ?_)
  rw [show range φ.toOrderEmbedding = univ from φ.surjective.range_eq]
  exact ordConnected_univ

/-- **Bruhat intervals as cell decompositions of spheres** (A. Björner, 1984). Let `u ≤ v` in the
Bruhat order of a Coxeter group and `ℓ v = ℓ u + d + 2`. The elements between `u` and `v` are the
cells of a regular CW decomposition of the sphere of dimension `d`, and this decomposition has a
shelling. -/
theorem exists_regular_sphere_bruhat [Fact (u ≤ v)] {d : ℕ}
    (hd : cs.length (val v) = cs.length (val u) + (d + 2)) :
    Nonempty ((orderComplex (Ioo (⊥ : Icc u v) ⊤)).Realization ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
    ∃ _ : CWComplex (univ : Set (orderComplex (Ioo (⊥ : Icc u v) ⊤)).Realization),
      CW.IsRegularCW (univ : Set (orderComplex (Ioo (⊥ : Icc u v) ⊤)).Realization) ∧
      RelCWComplex.Finite (univ : Set (orderComplex (Ioo (⊥ : Icc u v) ⊤)).Realization) ∧
      Nonempty (Ioo (⊥ : Icc u v) ⊤ ≃o
        FacePoset (orderComplex (Ioo (⊥ : Icc u v) ⊤)).Realization) ∧
      ∃ l : List (FacePoset (orderComplex (Ioo (⊥ : Icc u v) ⊤)).Realization),
        IsCWShelling univ l := by
  let _ : GradeOrder ℕ (Icc u v) := Order.gradeOrderOrdConnected ordConnected_Icc
  have : Finite (Icc (toDual v) (toDual u)) := (Set.finite_Icc _ _).to_subtype
  have : Finite (Icc u v) := .of_injective (β := Icc (toDual v) (toDual u))
    (fun x => ⟨toDual x.1, x.2.2, x.2.1⟩) fun x y h => Subtype.ext
      (congrArg (fun z : Icc (toDual v) (toDual u) => ofDual z.1) h)
  exact exists_regular_sphere_of_isShellable (BruhatPoset.isThinPoset.Icc u v) hd
    isShellable_Iio_top_bruhat

end Bruhat

end TopComb.CellShelling
