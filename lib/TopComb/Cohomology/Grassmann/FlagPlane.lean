module

public import TopComb.Cohomology.Grassmann.Height
public import TopComb.ProjectiveConf.Flag
public import TopComb.Cohomology.DoubleCover.Product
import all TopComb.Cohomology.DoubleCover.Product

public section

/-!
# The plane spanned by a pair of orthogonal lines

Changing the sign of either unit vector reverses the orientation of the plane. Thus the
orientation class pulls back to the sum of the line classes, whose powers are detected by
the cut lemma for orthogonal pairs.
-/

noncomputable section
namespace TopComb.Geometry

open ProjectiveConf Examples Height
open TauCeti Topology Height.DoubleCover CategoryTheory
open scoped MatrixGroups Simplicial RealInnerProductSpace

variable {n N : ℕ}

private abbrev FlagRep (n : ℕ) := ↥(proj₂ n ⁻¹' Fl n)

private def flProj (n : ℕ) : C(FlagRep n, Fl n) := (proj₂ n).restrictPreimage (Fl n)

private lemma quotient_flProj (n : ℕ) : IsQuotientMap (flProj n) :=
  ((isOpenQuotientMap_proj₂ n).restrictPreimage _).isQuotientMap

private def negL (a : FlagRep n) : FlagRep n :=
  ⟨(-a.1.1, a.1.2), by
    change (projection n (-a.1.1), projection n a.1.2) ∈ Fl n
    rw [projection_neg]
    exact a.2⟩

private def negR (a : FlagRep n) : FlagRep n :=
  ⟨(a.1.1, -a.1.2), by
    change (projection n a.1.1, projection n (-a.1.2)) ∈ Fl n
    rw [projection_neg]
    exact a.2⟩

private lemma fl_factors {α : Type*} (f : FlagRep n → α)
    (hl : ∀ a, f (negL a) = f a) (hr : ∀ a, f (negR a) = f a) :
    Function.FactorsThrough f (flProj n) := by
  intro a b h
  have hp : proj₂ n a.1 = proj₂ n b.1 := congrArg Subtype.val h
  obtain ⟨h1 | h1, h2 | h2⟩ := (proj₂_eq_iff _ _).mp hp
  · exact congrArg f (Subtype.ext (Prod.ext h1 h2))
  · exact (congrArg f (show a = negR b from Subtype.ext (Prod.ext h1 h2))).trans (hr b)
  · exact (congrArg f (show a = negL b from Subtype.ext (Prod.ext h1 h2))).trans (hl b)
  · exact (congrArg f (show a = negL (negR b) from Subtype.ext (Prod.ext h1 h2))).trans
      ((hl _).trans (hr b))

private def pad (_h : n+1 ≤ N) : Vec n →ₗ[ℝ] (Fin N → ℝ) where
  toFun v i := if hi : i.val < n+1 then v ⟨i.val, hi⟩ else 0
  map_add' x y := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' a x := by funext i; simp only [RingHom.id_apply, Pi.smul_apply]; split <;> simp

private lemma pad_apply (h : n+1 ≤ N) (v : Vec n) (i : Fin (n+1)) :
    pad h v (i.castLE h) = v i := by
  change (if hi : i.val < n+1 then v ⟨i.val, hi⟩ else 0) = _
  rw [dite_eq_left i.isLt]

private lemma pad_injective (h : n+1 ≤ N) : Function.Injective (pad h) := by
  intro x y he
  ext i
  rw [← pad_apply h x i, ← pad_apply h y i, he]

private def repVectors (a : FlagRep n) : Fin 2 → Vec n := ![(a.1.1 : Vec n), (a.1.2 : Vec n)]

private lemma rep_indep (a : FlagRep n) : LinearIndependent ℝ (repVectors a) := by
  have he : cosSq n (proj₂ n a.1) = 0 := a.2
  rw [cosSq_proj₂, sq_eq_zero_iff] at he
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · intro i hi
    have ho : ⟪repVectors a i, repVectors a i⟫ = 1 := by
      fin_cases i
      · exact inner_self_sphere a.1.1
      · exact inner_self_sphere a.1.2
    simp [hi] at ho
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact he
    · exact inner_eq_zero_symm.mp he
    · exact (hij rfl).elim

private def pairFrame (h : n+1 ≤ N) (a : FlagRep n) : finiteFullRankFrame ℝ 2 N :=
  ⟨pad h ∘ repVectors a, (rep_indep a).map' _ (LinearMap.ker_eq_bot.mpr (pad_injective h))⟩

private lemma continuous_pairFrame (h : n+1 ≤ N) : Continuous (pairFrame h) := by
  refine (continuous_pi fun i => (pad h).continuous_of_finiteDimensional.comp
    (show Continuous (fun a : FlagRep n => repVectors a i) from ?_)).subtype_mk _
  fin_cases i <;> simp [repVectors] <;> fun_prop

private def orientRep (h : n+1 ≤ N) : C(FlagRep n, finiteOrientedGrassmannian 2 N) :=
  ⟨fun a => finiteOrientedGrassmannian.orientedFrameSpan (r := 2) (pairFrame h a),
    finiteOrientedGrassmannian.continuous_orientedFrameSpan.comp (continuous_pairFrame h)⟩

private lemma orientRep_negL (h : n+1 ≤ N) (a : FlagRep n) :
    orientRep h (negL a) = VectorBundleOrientationCover.deck (orientRep h a) := by
  let A : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![-1, 1])
    (by simp [Matrix.det_diagonal, Fin.prod_univ_two])
  have ha : pairFrame h (negL a) = A • pairFrame h a := by
    apply Subtype.ext
    rw [finiteFullRankFrame.coe_smul]
    funext i
    change _ = ∑ j, Matrix.diagonal ![(-1 : ℝ), 1] i j • _
    fin_cases i <;> simp [pairFrame, repVectors, negL, Matrix.diagonal_apply]
  change finiteOrientedGrassmannian.orientedFrameSpan (r := 2) (pairFrame h (negL a)) = _
  rw [ha]
  apply finiteOrientedGrassmannian.orientedFrameSpan_smul_of_det_neg
  change (Matrix.diagonal ![(-1 : ℝ), 1]).det < 0
  simp [Matrix.det_diagonal, Fin.prod_univ_two]

private lemma orientRep_negR (h : n+1 ≤ N) (a : FlagRep n) :
    orientRep h (negR a) = VectorBundleOrientationCover.deck (orientRep h a) := by
  let A : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![1, -1])
    (by simp [Matrix.det_diagonal, Fin.prod_univ_two])
  have ha : pairFrame h (negR a) = A • pairFrame h a := by
    apply Subtype.ext
    rw [finiteFullRankFrame.coe_smul]
    funext i
    change _ = ∑ j, Matrix.diagonal ![(1 : ℝ), -1] i j • _
    fin_cases i <;> simp [pairFrame, repVectors, negR, Matrix.diagonal_apply]
  change finiteOrientedGrassmannian.orientedFrameSpan (r := 2) (pairFrame h (negR a)) = _
  rw [ha]
  apply finiteOrientedGrassmannian.orientedFrameSpan_smul_of_det_neg
  change (Matrix.diagonal ![(1 : ℝ), -1]).det < 0
  simp [Matrix.det_diagonal, Fin.prod_univ_two]

private lemma orientRep_factors (h : n+1 ≤ N) :
    Function.FactorsThrough (finiteOrientedGrassmannian.forget.comp (orientRep h)) (flProj n) := by
  apply fl_factors
  · intro a
    rw [ContinuousMap.comp_apply, orientRep_negL]
    exact VectorBundleOrientationCover.proj_deck _
  · intro a
    rw [ContinuousMap.comp_apply, orientRep_negR]
    exact VectorBundleOrientationCover.proj_deck _

/-- The plane spanned by an orthogonal pair of lines, extended by zero coordinates in ℝᴺ. -/
def flagPlaneIn (h : n+1 ≤ N) : C(Fl n, RGr 2 N) :=
  (quotient_flProj n).lift _ (orientRep_factors h)

private lemma flagPlaneIn_proj (h : n+1 ≤ N) (a : FlagRep n) :
    flagPlaneIn h (flProj n a) = finiteOrientedGrassmannian.forget (orientRep h a) :=
  DFunLike.congr_fun ((quotient_flProj n).lift_comp _ (orientRep_factors h)) a

/-- Computing the plane from any pair of unit representatives. -/
theorem flagPlaneIn_proj₂ (u v : Sphere n) (h : proj₂ n (u, v) ∈ Fl n)
    (f : finiteFullRankFrame ℝ 2 (n+1))
    (hf : f.val = ![(EuclideanSpace.equiv _ ℝ) u.val, (EuclideanSpace.equiv _ ℝ) v.val]) :
    flagPlaneIn (n := n) (N := n+1) le_rfl ⟨proj₂ n (u, v), h⟩ =
      finiteGrassmannian.frameSpan f := by
  let a : FlagRep n := ⟨(u, v), h⟩
  refine (flagPlaneIn_proj le_rfl a).trans ?_
  refine (finiteOrientedGrassmannian.proj_orientedFrameSpan (r := 2)
    (pairFrame (N := n+1) le_rfl a)).trans (congrArg finiteGrassmannian.frameSpan ?_)
  apply Subtype.ext
  rw [hf]
  funext i j
  fin_cases i
  · exact pad_apply le_rfl (u : Vec n) j
  · exact pad_apply le_rfl (v : Vec n) j

/-! ### The sum formula on the orthogonal locus -/

private lemma lift_flag_edge (s : E₁ (Fl n)) :
    ∃ t : E₁ (FlagRep n), (singMap (flProj n)).app _ t = s := by
  have hp := isQuotientCoveringMap_projection n
  obtain ⟨t, ht⟩ := lift_product_edge hp hp ((singMap (ContinuousMap.subtypeVal (Fl n))).app _ s)
  have he (v) : proj₂ n (path t v) = (path s v).val :=
    DFunLike.congr_fun (congrArg ((TopCat.of (RP n × RP n)).toSSetObjEquiv _) ht) v
  have hm (v) : path t v ∈ proj₂ n ⁻¹' Fl n := by
    rw [Set.mem_preimage, he]
    exact (path s v).property
  let w : E₁ (FlagRep n) :=
    ((TopCat.of (FlagRep n)).toSSetObjEquiv _).symm ⟨fun v => ⟨path t v, hm v⟩,
      (path t).continuous.subtype_mk _⟩
  refine ⟨w, ((TopCat.of (Fl n)).toSSetObjEquiv _).injective ?_⟩
  ext v : 1
  exact Subtype.ext (he v)

/-- The sheet discrepancy descends to a zero-cochain on orthogonal pairs. -/
private lemma pull_flag_class {T Z' : Type} [TopologicalSpace T] [TopologicalSpace Z']
    [MulAction ℤˣ T] {u : C(T, Z')} (hu : IsQuotientCoveringMap u ℤˣ)
    (f : C(FlagRep n, T)) (g : C(Fl n, Z')) (proj : ∀ z, u (f z) = g (flProj n z))
    (left : ∀ z, f (negL z) = (-1 : ℤˣ) • f z)
    (right : ∀ z, f (negR z) = (-1 : ℤˣ) • f z) :
    Postnikov.pull g Height.R 1 (w₁ hu) = flClass n := by
  have hp := isQuotientCoveringMap_projection n
  let a := chosenLabel hp
  let l := chosenLabel hu
  let c (z : FlagRep n) := l.value (f z) - (a.value z.1.1 + a.value z.1.2)
  have hneg (x : Sphere n) : a.value (-x) = a.value x + 1 := by
    simpa only [TauCeti.Sphere.neg_one_smul] using a.flip x
  have hf : Function.FactorsThrough c (flProj n) := by
    apply fl_factors
    · intro z
      simp only [c, left, l.flip]
      simp only [negL, hneg]
      abel
    · intro z
      simp only [c, right, l.flip]
      simp only [negR, hneg]
      abel
  let corr (z : Fl n) := c ((quotient_flProj n).surjective z).choose
  have hc (z : FlagRep n) : corr (flProj n z) = c z :=
    hf ((quotient_flProj n).surjective (flProj n z)).choose_spec
  let lbase := ContinuousMap.fst.comp (ContinuousMap.subtypeVal (Fl n))
  let rbase := ContinuousMap.snd.comp (ContinuousMap.subtypeVal (Fl n))
  let lsrc := ContinuousMap.fst.comp (ContinuousMap.subtypeVal (proj₂ n ⁻¹' Fl n))
  let rsrc := ContinuousMap.snd.comp (ContinuousMap.subtypeVal (proj₂ n ⁻¹' Fl n))
  rw [flClass, xClass, map_add, ← Postnikov.pull_comp, ← Postnikov.pull_comp]
  apply sub_eq_zero.mp
  change HomologicalComplex.homologyMap (mapC (singMap g)) 1 (cl _ (cocycle hu l)) -
    (HomologicalComplex.homologyMap (mapC (singMap lbase)) 1 (cl _ (cocycle hp a)) +
     HomologicalComplex.homologyMap (mapC (singMap rbase)) 1 (cl _ (cocycle hp a))) = 0
  rw [map_cl, map_cl, map_cl, ← map_add, ← map_sub, cob]
  refine ⟨fun v => corr (TopCat.toSSetObj₀Equiv v), fun s => ?_⟩
  obtain ⟨t, rfl⟩ := lift_flag_edge s
  rw [edge_sub_add, Pi.sub_apply, Pi.add_apply, edge_map, edge_map, edge_map,
    compare_maps (flProj n) u f g proj,
    compare_maps (flProj n) (projection n) lsrc lbase (fun _ => rfl),
    compare_maps (flProj n) (projection n) rsrc rbase (fun _ => rfl),
    edge_cocycle, edge_cocycle, edge_cocycle, parity_lift, parity_lift, parity_lift]
  dsimp only
  rw [TauCeti.TopCat.toSSetObj₀Equiv_δ_zero, TauCeti.TopCat.toSSetObj₀Equiv_δ_one]
  change _ = corr (lst ((singMap (flProj n)).app _ t)) - corr (fst ((singMap (flProj n)).app _ t))
  simp only [target_map, source_map, hc]
  change _ - ((a.value (lst t).1.1 - a.value (fst t).1.1) +
    (a.value (lst t).1.2 - a.value (fst t).1.2)) = _
  dsimp only [c]
  abel

/-- The orientation class of the spanned plane is the sum of the two line classes. -/
theorem pull_flagPlaneIn (h : n+1 ≤ N) :
    Postnikov.pull (flagPlaneIn h) Height.R 1 (grassmannOrientationClass 2 N) = flClass n := by
  let := grassmannOrientationSigns 2 N
  exact pull_flag_class (grassmann_orientation_principal 2 N) (orientRep h) (flagPlaneIn h)
    (fun a => (flagPlaneIn_proj h a).symm) (orientRep_negL h) (orientRep_negR h)

/-- The rank-two orientation class has nonzero power of degree `2^(k+1) - 2` for `N > 2^k`. -/
theorem mono_grassmannOrientationClass_two_ne_zero (k N : ℕ) (h : 2^k < N) :
    Height.mono (grassmannOrientationClass 2 N) (2 * 2^k - 2) ≠ 0 := by
  intro hz
  apply power_ne_zero_fl k
  rw [← pull_flagPlaneIn (n := 2^k) (N := N) h]
  refine (Height.pull_mono (flagPlaneIn (n := 2^k) (N := N) h)
    (grassmannOrientationClass 2 N) (2 * 2^k - 2)).symm.trans ?_
  exact (congrArg _ hz).trans (map_zero _)

end TopComb.Geometry
