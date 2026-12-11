module

public import TopComb.Cohomology.Grassmann.Isotropic
import all TopComb.Cohomology.Grassmann.Isotropic
import all TopComb.Cohomology.LieGroups.LineRotationBlocks
import all TopComb.Cohomology.Projective.LinearTest
import all TopComb.Cohomology.Flags.OrthogonalCuts
public import TopComb.Cohomology.Grassmann.Defs
public import TopComb.Cohomology.Projective.LineProjection

public section

/-!
# Real planes from complex flags

An ordered complex flag determines a real plane: each of its complex
lines contributes a conjugate pair, and fixed real axes supply any padding.
The real plane is constructed by descent of the orthogonal projector.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/RealGrassmannFlagTest.lean`.
-/

noncomputable section
namespace TopComb.Geometry.Isotropic
open Matrix Projectivization ContinuousMap TauCeti PlaneMatrix LineConfigurations
open scoped InnerProductSpace ComplexConjugate
variable {m t r u : ℕ}

abbrev ambient (t m : ℕ) := t+(m+m)
abbrev count (u r : ℕ) := u+(r+r)

private def headVec (m : ℕ) (i : Fin t) : ComplexEuclidean (ambient t m) :=
  EuclideanSpace.single (i.castAdd (m+m)) 1

private theorem head_ne (m : ℕ) (i : Fin t) : headVec m i≠0 := by simp [headVec]
private def headLine (m : ℕ) (i : Fin t) : ComplexLines (ambient t m) :=
  mk ℂ (headVec m i) (head_ne m i)

private theorem head_real (i : Fin t) : bar (ambient t m) (headLine m i) = headLine m i := by
  have h : conjugate (ambient t m) (headVec m i)=headVec m i := by
    ext j
    change conj (EuclideanSpace.single (i.castAdd (m+m)) (1:ℂ) j) = _
    by_cases e : j=i.castAdd (m+m) <;> simp [headVec,PiLp.single_apply,e]
  change mk ℂ (conjugate _ (headVec m i)) _ = mk ℂ (headVec m i) _
  simp only [h]

private theorem head_pair {i j : Fin t} (h : i≠j) :
    (headLine m j).submodule ≤ (headLine m i).submoduleᗮ := by
  apply mk_ortho
  have hn : i.castAdd (m+m) ≠ j.castAdd (m+m) := fun eq => h (Fin.ext (congrArg (fun a : Fin (ambient t m) => a.val) eq))
  simp [headVec,Ne.symm hn]

private theorem head_plus (i : Fin t) (L : ComplexLines m) :
    (plus t m L).submodule ≤ (headLine m i).submoduleᗮ := by
  induction L using ind with | h v hv =>
    apply mk_ortho
    change ⟪EuclideanSpace.single (i.castAdd (m+m)) (1:ℂ),embedding t m v⟫_ℂ=0
    simp [embed_head]

private theorem head_minus (i : Fin t) (L : ComplexLines m) :
    (minus t m L).submodule ≤ (headLine m i).submoduleᗮ := by
  have h := bar_ortho (head_plus i L)
  rwa [head_real] at h

private theorem switch {A B : ComplexLines m} (h : B.submodule ≤ A.submoduleᗮ) : A.submodule ≤ B.submoduleᗮ :=
  (Submodule.IsOrtho.symm h).le

private theorem ortho_ne (p : OrthogonalLines m r) {i j : Fin r} (h : i≠j) :
    (p.val j).submodule ≤ (p.val i).submoduleᗮ :=
  (lt_or_gt_of_ne h).elim (p.property i j) (fun e => switch (p.property j i e))

private def tuple (h : u≤t) (p : OrthogonalLines m r) : Fin (count u r) → ComplexLines (ambient t m) :=
  Fin.append (fun i => headLine m (Fin.castLE h i)) (Fin.append (fun i => plus t m (p.val i)) (fun i => minus t m (p.val i)))

private theorem tuple_ortho (h : u≤t) (p : OrthogonalLines m r) (a b : Fin (count u r)) (hn : a≠b) :
    (tuple h p b).submodule ≤ (tuple h p a).submoduleᗮ := by
  revert hn
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · intro ne
      simp only [tuple,Fin.append_left]
      exact head_pair (fun e => ne (congrArg (Fin.castAdd (r+r)) (Fin.ext (congrArg (fun a : Fin t => a.val) e))))
    · refine Fin.addCases (fun j _ => ?_) (fun j _ => ?_) j
      · simp only [tuple,Fin.append_left,Fin.append_right]; exact head_plus _ _
      · simp only [tuple,Fin.append_left,Fin.append_right]; exact head_minus _ _
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · refine Fin.addCases (fun i _ => ?_) (fun i _ => ?_) i
      · simp only [tuple,Fin.append_left,Fin.append_right]; exact switch (head_plus _ _)
      · simp only [tuple,Fin.append_left,Fin.append_right]; exact switch (head_minus _ _)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro ne; simp only [tuple,Fin.append_left,Fin.append_right]
        exact plus_ortho (ortho_ne p (fun e => ne (by rw [e])))
      · intro _; simp only [tuple,Fin.append_left,Fin.append_right]; exact pair_ortho _ _
      · intro _; simp only [tuple,Fin.append_left,Fin.append_right]; exact switch (pair_ortho _ _)
      · intro ne; simp only [tuple,Fin.append_right]
        exact bar_ortho (plus_ortho (ortho_ne p (fun e => ne (by rw [e]))))

/-- The orthogonal flag in the complexification of the real test plane. -/
def testFlag (m r : ℕ) (h : u≤t) :
    C(OrthogonalLines m r,OrthogonalLines (ambient t m) (count u r)) := by
  refine ⟨fun p => ⟨tuple h p,fun i j hij => tuple_ortho h p i j hij.ne⟩,Continuous.subtype_mk ?_ _⟩
  apply continuous_pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [tuple,Fin.append_left] using (continuous_const (y := headLine m (j.castLE h)))
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [tuple,Fin.append_left,Fin.append_right]
      exact (plus t m).continuous.comp ((continuous_apply j).comp continuous_subtype_val)
    · simp only [tuple,Fin.append_right]
      exact (minus t m).continuous.comp ((continuous_apply j).comp continuous_subtype_val)

private theorem test_head (h : u≤t) (p : OrthogonalLines m r) (i : Fin u) :
    (testFlag m r h p).val (i.castAdd (r+r)) = headLine m (i.castLE h) := by
  change tuple h p _ = _
  simp only [tuple,Fin.append_left]

private theorem test_plus (h : u≤t) (p : OrthogonalLines m r) (i : Fin r) :
    (testFlag m r h p).val ((i.castAdd r).natAdd u) = plus t m (p.val i) := by
  change tuple h p _ = _
  simp only [tuple,Fin.append_left,Fin.append_right]

private theorem test_minus (h : u≤t) (p : OrthogonalLines m r) (i : Fin r) :
    (testFlag m r h p).val ((i.natAdd r).natAdd u) = minus t m (p.val i) := by
  change tuple h p _ = _
  simp only [tuple,Fin.append_right]

private theorem proj_real (h : u≤t) (p : OrthogonalLines m r) (a b : Fin (ambient t m)) :
    conj (proj (spanPlane _ _ (testFlag m r h p)) a b) = proj (spanPlane _ _ (testFlag m r h p)) a b := by
  rw [proj_span]
  simp only [Matrix.sum_apply,Fin.sum_univ_add,map_add,map_sum,test_head,test_plus,test_minus]
  change (∑ i : Fin u, conj (lineMat (headLine m (i.castLE h)) a b)) +
    ((∑ i : Fin r, conj (lineMat (plus t m (p.val i)) a b)) + (∑ i : Fin r, conj (lineMat (minus t m (p.val i)) a b))) =
    (∑ i : Fin u, lineMat (headLine m (i.castLE h)) a b) +
    ((∑ i : Fin r, lineMat (plus t m (p.val i)) a b) + (∑ i : Fin r, lineMat (minus t m (p.val i)) a b))
  have fixed (i : Fin t) : conj (lineMat (headLine m i) a b) = lineMat (headLine m i) a b := by rw [←bar_matrix,head_real]
  have paired (L : ComplexLines m) : lineMat (minus t m L) a b=conj (lineMat (plus t m L) a b) := bar_matrix _ _ _
  simp only [fixed,paired,Complex.conj_conj,add_comm (∑ i : Fin r, conj _) (∑ i : Fin r, lineMat _ a b)]

/-- The resulting actual real plane, with equality of its complexified
orthogonal projection and the sum of the projectors of the test flag. -/
theorem real_flag_test (m r : ℕ) (h : u≤t) : ∃ g : C(OrthogonalLines m r,RGr (count u r) (ambient t m)),
    ∀ p, complexify _ (proj (g p)) = proj (spanPlane _ _ (testFlag m r h p)) := by
  apply descend ((spanPlane _ _).comp (testFlag m r h))
  intro p a b
  exact Complex.conj_eq_iff_re.mp (proj_real h p a b)

end TopComb.Geometry.Isotropic
