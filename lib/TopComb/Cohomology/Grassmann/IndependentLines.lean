module

public import TopComb.ProjectiveConf.Flag
public import TopComb.Cohomology.Grassmann.Height

public section

/-!
# Independent lines and the orientation class

On the open set of independent tuples of lines, the orientation class of the span
is the sum of the line classes. A change of sign of any one unit representative
reverses the orientation of the frame.
-/

noncomputable section
namespace TopComb.Geometry

open TauCeti ProjectiveConf Examples Height Topology Height.DoubleCover CategoryTheory
open TopComb.Postnikov (pull)
open scoped MatrixGroups Simplicial RealInnerProductSpace

namespace IndependentLines

variable {k : ℕ+} {n : ℕ}

private abbrev spheres (k : ℕ+) (n : ℕ) := Fin k.val → Sphere n
private abbrev lines (k : ℕ+) (n : ℕ) := Fin k.val → RP n

private abbrev pr (k : ℕ+) (n : ℕ) : C(spheres k n, lines k n) :=
  piProj (fun _ : Fin k.val => projection n)

private lemma covers (k : ℕ+) (n : ℕ) :
    ∀ _ : Fin k.val, IsQuotientCoveringMap (projection n) ℤˣ :=
  fun _ => isQuotientCoveringMap_projection n

private lemma open_quotient (k : ℕ+) (n : ℕ) : IsOpenQuotientMap (pr k n) :=
  ⟨surjective_piProj (covers k n), (pr k n).continuous, isOpenMap_piProj (covers k n)⟩

private def vectors (x : spheres k n) (i : Fin k.val) : Fin (n+1) → ℝ :=
  (EuclideanSpace.equiv _ ℝ) (x i).val

private lemma continuous_vectors : Continuous (vectors (k := k) (n := n)) :=
  continuous_pi fun i => (EuclideanSpace.equiv _ ℝ).continuous.comp
    (continuous_subtype_val.comp (continuous_apply i))

private def indep (k : ℕ+) (n : ℕ) : Set (spheres k n) :=
  {x | LinearIndependent ℝ (vectors x)}

private def locus (k : ℕ+) (n : ℕ) : Set (lines k n) := pr k n '' indep k n

private lemma open_locus (k : ℕ+) (n : ℕ) : IsOpen (locus k n) :=
  (open_quotient k n).isOpenMap _ (isOpen_setOfPred_linearIndependent.preimage continuous_vectors)

private lemma orthogonal_mem (x : spheres k n)
    (h : ∀ i j, i < j → ⟪(x i).val, (x j).val⟫ = 0) : pr k n x ∈ locus k n := by
  have hx : LinearIndependent ℝ (fun i => (x i).val) := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i hi
      have ho := inner_self_sphere (x i)
      simp [hi] at ho
    · intro i j hij
      rcases lt_or_gt_of_ne hij with lt | gt
      · exact h i j lt
      · exact inner_eq_zero_symm.mp (h j i gt)
  exact ⟨x, hx.map' _ (EuclideanSpace.equiv _ ℝ).toLinearEquiv.ker, rfl⟩

private lemma pr_flip (x : spheres k n) (a : Fin k.val) :
    pr k n (DoubleCover.flip x a) = pr k n x := by
  funext i
  change projection n (DoubleCover.flip x a i) = projection n (x i)
  by_cases hi : i = a
  · subst i
    simp only [DoubleCover.flip, Function.update_self, TauCeti.Sphere.neg_one_smul, projection_neg]
  · rw [DoubleCover.flip, Function.update_of_ne hi]

private lemma indep_flip (x : spheres k n) (a : Fin k.val) (hx : x ∈ indep k n) :
    DoubleCover.flip x a ∈ indep k n := by
  let s : Fin k.val → ℝˣ := fun i => if i = a then -1 else 1
  have he : vectors (DoubleCover.flip x a) = s • vectors x := by
    funext i
    by_cases hi : i = a
    · subst i
      simp [vectors, DoubleCover.flip, TauCeti.Sphere.neg_one_smul, s]
    · simp [vectors, DoubleCover.flip, s, hi]
  change LinearIndependent ℝ (vectors (DoubleCover.flip x a))
  rw [he]
  exact LinearIndependent.units_smul hx s

private abbrev reps (k : ℕ+) (n : ℕ) := ↥(pr k n ⁻¹' locus k n)

private def proj (k : ℕ+) (n : ℕ) : C(reps k n, locus k n) :=
  (pr k n).restrictPreimage (locus k n)

private lemma quotient (k : ℕ+) (n : ℕ) : IsQuotientMap (proj k n) :=
  ((open_quotient k n).restrictPreimage _).isQuotientMap

private def changeSign (x : reps k n) (a : Fin k.val) : reps k n :=
  ⟨DoubleCover.flip x.val a, by rw [Set.mem_preimage, pr_flip]; exact x.property⟩

private lemma factors {α : Type*} (f : reps k n → α)
    (hf : ∀ x i, f (changeSign x i) = f x) : Function.FactorsThrough f (proj k n) := by
  classical
  intro x y h
  let S := pr k n ⁻¹' locus k n
  let F (z : spheres k n) := if hz : z ∈ S then f ⟨z, hz⟩ else f x
  have hs (z : spheres k n) (i : Fin k.val) (hz : z ∈ S) : DoubleCover.flip z i ∈ S :=
    (changeSign ⟨z, hz⟩ i).property
  have hF (z : spheres k n) (i : Fin k.val) (hz : z ∈ S) : F (DoubleCover.flip z i) = F z := by
    simp only [F, dite_eq_left (hs z i hz), dite_eq_left hz]
    exact hf ⟨z, hz⟩ i
  have he : pr k n x.val = pr k n y.val := congrArg Subtype.val h
  have ht := (eq_of_piProj_eq (covers k n) S F hs hF he y.property).2
  unfold F at ht
  rw [dite_eq_left x.property, dite_eq_left y.property] at ht
  exact ht

private def frame (x : reps k n) : finiteFullRankFrame ℝ k.val (n+1) := by
  refine ⟨vectors x.val, ?_⟩
  obtain ⟨y, hy, he⟩ := x.property
  exact (eq_of_piProj_eq (covers k n) (indep k n) (fun _ => ()) indep_flip
    (fun _ _ _ => rfl) he.symm hy).1

private lemma continuous_frame : Continuous (frame (k := k) (n := n)) :=
  (continuous_vectors.comp continuous_subtype_val).subtype_mk _

private def oriented (k : ℕ+) (n : ℕ) : C(reps k n, finiteOrientedGrassmannian k (n+1)) :=
  ⟨fun z => finiteOrientedGrassmannian.orientedFrameSpan (frame z),
    finiteOrientedGrassmannian.continuous_orientedFrameSpan.comp continuous_frame⟩

private lemma oriented_flip (x : reps k n) (a : Fin k.val) :
    oriented k n (changeSign x a) = VectorBundleOrientationCover.deck (oriented k n x) := by
  let s : Fin k.val → ℝ := fun i => if i = a then -1 else 1
  have hd : (Matrix.diagonal s).det = -1 := by
    simp [Matrix.det_diagonal, s, Finset.prod_ite_eq']
  let A : GL (Fin k.val) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal s)
    (by rw [hd]; norm_num)
  have ha : frame (changeSign x a) = A • frame x := by
    apply Subtype.ext
    rw [finiteFullRankFrame.coe_smul]
    funext i
    change vectors (DoubleCover.flip x.val a) i = ∑ j, Matrix.diagonal s i j • vectors x.val j
    by_cases hi : i = a
    · subst i
      simp [Matrix.diagonal_apply, s, vectors, DoubleCover.flip, TauCeti.Sphere.neg_one_smul]
    · simp [Matrix.diagonal_apply, s, vectors, DoubleCover.flip, hi]
  change finiteOrientedGrassmannian.orientedFrameSpan (r := k) (frame (changeSign x a)) = _
  rw [ha]
  apply finiteOrientedGrassmannian.orientedFrameSpan_smul_of_det_neg
  change (Matrix.diagonal s).det < 0
  rw [hd]
  norm_num

private lemma forget_factors (k : ℕ+) (n : ℕ) : Function.FactorsThrough
    (finiteOrientedGrassmannian.forget.comp (oriented k n)) (proj k n) := by
  apply factors
  intro z i
  rw [ContinuousMap.comp_apply, oriented_flip]
  exact VectorBundleOrientationCover.proj_deck _

private def plane (k : ℕ+) (n : ℕ) : C(locus k n, RGr k (n+1)) :=
  (quotient k n).lift _ (forget_factors k n)

private lemma plane_proj (x : reps k n) :
    finiteOrientedGrassmannian.forget (oriented k n x) = plane k n (proj k n x) :=
  (DFunLike.congr_fun ((quotient k n).lift_comp _ (forget_factors k n)) x).symm

private lemma lift_edge (s : E₁ (locus k n)) :
    ∃ t : E₁ (reps k n), (singMap (proj k n)).app _ t = s := by
  obtain ⟨t, ht⟩ := lift_pi_edge (covers k n)
    ((singMap (ContinuousMap.subtypeVal (locus k n))).app _ s)
  have he (v) : pr k n (path t v) = (path s v).val :=
    DFunLike.congr_fun (congrArg ((TopCat.of (lines k n)).toSSetObjEquiv _) ht) v
  have hm (v) : path t v ∈ pr k n ⁻¹' locus k n := by
    rw [Set.mem_preimage, he]
    exact (path s v).property
  let w : E₁ (reps k n) :=
    ((TopCat.of (reps k n)).toSSetObjEquiv _).symm ⟨fun v => ⟨path t v, hm v⟩,
      (path t).continuous.subtype_mk _⟩
  refine ⟨w, ((TopCat.of (locus k n)).toSSetObjEquiv _).injective ?_⟩
  ext v : 1
  exact Subtype.ext (he v)

private lemma edge_sub_sum {X : Type} [TopologicalSpace X]
    (z : Z (Sing X)) (w : Fin k.val → Z (Sing X)) (s : E₁ X) :
    edge (z - ∑ i, w i) s = edge z s - ∑ i, edge (w i) s := by
  let L : Z (Sing X) →+ F :=
    { toFun := fun t => edge t s
      map_zero' := by
        unfold edge
        rw [map_zero]
        exact congrFun (valC _ 1).map_zero s
      map_add' := by
        intro a b
        unfold edge
        rw [map_add]
        exact congrFun ((valC _ 1).map_add _ _) s }
  exact (map_sub L _ _).trans (congrArg (L z - ·) (map_sum L w Finset.univ))

private lemma edge_lift {T B : Type} [TopologicalSpace T] [TopologicalSpace B]
    [MulAction ℤˣ T] {u : C(T, B)} (hu : IsQuotientCoveringMap u ℤˣ) (a : Label T)
    (f : C(reps k n, T)) (g : C(locus k n, B)) (h : ∀ x, u (f x) = g (proj k n x))
    (t : E₁ (reps k n)) :
    edge (mapZ (singMap g) (cocycle hu a)) ((singMap (proj k n)).app _ t) =
      a.value (f (lst t)) - a.value (f (fst t)) := by
  have he : (singMap g).app _ ((singMap (proj k n)).app _ t) =
      (singMap u).app _ ((singMap f).app _ t) := by
    apply ((TopCat.of B).toSSetObjEquiv _).injective
    ext v : 1
    exact (h _).symm
  rw [edge_map, he, edge_cocycle, parity_lift, target_map, source_map]

private lemma class_eq {T B : Type} [TopologicalSpace T] [TopologicalSpace B]
    [MulAction ℤˣ T] {u : C(T, B)} (hu : IsQuotientCoveringMap u ℤˣ)
    (f : C(reps k n, T)) (g : C(locus k n, B)) (h : ∀ x, u (f x) = g (proj k n x))
    (hr : ∀ x i, f (changeSign x i) = (-1 : ℤˣ) • f x) :
    pull g R 1 (w₁ hu) = pull (ContinuousMap.subtypeVal (locus k n)) R 1
      (∑ i : Fin k.val, pull (ContinuousMap.eval i : C(lines k n, RP n)) R 1 (rpClass n)) := by
  let hp := isQuotientCoveringMap_projection n
  let a := chosenLabel hp
  let l := chosenLabel hu
  let c (x : reps k n) := l.value (f x) - ∑ i, a.value (x.val i)
  have hc : Function.FactorsThrough c (proj k n) := by
    apply factors
    intro x i
    have hs : ∑ j, a.value ((changeSign x i).val j) = ∑ j, a.value (x.val j) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => a.value (x.val j)) (Finset.mem_univ i),
        Finset.sum_congr (g := fun j => a.value (x.val j)) rfl fun j hj => by
          simp only [changeSign, DoubleCover.flip, Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      simp only [changeSign, DoubleCover.flip, Function.update_self, a.flip]
      abel
    simp only [c, hr, l.flip, hs]
    abel
  let corr (x : locus k n) := c ((quotient k n).surjective x).choose
  have hd (z : reps k n) : corr (proj k n z) = c z :=
    hc ((quotient k n).surjective (proj k n z)).choose_spec
  let base (i : Fin k.val) := (ContinuousMap.eval i).comp (ContinuousMap.subtypeVal (locus k n))
  let src (i : Fin k.val) := (ContinuousMap.eval i).comp
    (ContinuousMap.subtypeVal (pr k n ⁻¹' locus k n))
  let w (i : Fin k.val) := mapZ (singMap (base i)) (cocycle hp a)
  have hw (i : Fin k.val) : pull (base i) R 1 (rpClass n) = cl _ (w i) :=
    map_cl (singMap (base i)) (cocycle hp a)
  rw [map_sum]
  simp_rw [← Postnikov.pull_comp]
  change pull g R 1 (w₁ hu) = ∑ i, pull (base i) R 1 (rpClass n)
  simp_rw [hw]
  have hg : pull g R 1 (w₁ hu) = cl _ (mapZ (singMap g) (cocycle hu l)) :=
    map_cl (singMap g) (cocycle hu l)
  apply sub_eq_zero.mp
  rw [hg, ← map_sum, ← map_sub, cob]
  refine ⟨fun v => corr (TopCat.toSSetObj₀Equiv v), fun s => ?_⟩
  obtain ⟨t, rfl⟩ := lift_edge s
  have hi (i : Fin k.val) : edge (w i) ((singMap (proj k n)).app _ t) =
      a.value ((lst t).val i) - a.value ((fst t).val i) :=
    edge_lift hp a (src i) (base i) (fun _ => rfl) t
  rw [edge_sub_sum, edge_lift hu l f g h, Finset.sum_congr rfl fun i _ => hi i,
    Finset.sum_sub_distrib]
  dsimp only
  rw [TauCeti.TopCat.toSSetObj₀Equiv_δ_zero, TauCeti.TopCat.toSSetObj₀Equiv_δ_one]
  change _ = corr (lst ((singMap (proj k n)).app _ t)) - corr (fst ((singMap (proj k n)).app _ t))
  rw [target_map, source_map, hd, hd]
  dsimp only [c]
  abel

end IndependentLines

open IndependentLines in
/-- The sum of the line classes is pulled back from the Grassmannian on an open neighbourhood
of the mutually orthogonal tuples of lines. -/
theorem independent_lines (k : ℕ+) (n : ℕ) :
    ∃ U : Set (Fin k.val → RP n), IsOpen U ∧
      (∀ x : Fin k.val → Sphere n, (∀ i j, i < j → ⟪(x i).val, (x j).val⟫ = 0) →
        (fun i => projection n (x i)) ∈ U) ∧
      ∃ g : C(↥U, RGr k (n+1)), pull g Height.R 1 (grassmannOrientationClass k (n+1)) =
        pull (ContinuousMap.subtypeVal U) Height.R 1
          (∑ i : Fin k.val, pull (ContinuousMap.eval i : C((Fin k.val → RP n), RP n))
            Height.R 1 (rpClass n)) := by
  let := grassmannOrientationSigns k (n+1)
  exact ⟨locus k n, open_locus k n, orthogonal_mem, plane k n,
    class_eq (grassmann_orientation_principal k (n+1)) (oriented k n) (plane k n)
      plane_proj oriented_flip⟩

end TopComb.Geometry
