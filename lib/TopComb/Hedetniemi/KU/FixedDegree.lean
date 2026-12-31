module

public import TopComb.Hedetniemi.KU.Landweber
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CircleMaps
public import TopComb.Homotopy.DiskHomeomorphismCircle

/-!
# The group of the degrees of families of nullhomotopies

Let `nullDegrees n K` be the set of the degrees of the based self-maps `b` of the fixed circle for
which there is an odd map from the unit sphere of `ℝⁿ` to the space of based nullhomotopies of `b`
in sign dimension `K`. The sum of two families is formed on the two arcs of the circle, so
`nullDegrees n K` is a subgroup of `ℤ`. A number in this group is realized by every based self-map
of this degree (`exists_family_of_mem_nullDegrees`).
-/

@[expose] public section

noncomputable section
open Set hiding inclusion
open Metric Topology
open scoped unitInterval
open TopComb.Hedetniemi.Height
open TauCeti.EuclideanSpace (sphereHomeomorphCircle)

namespace TopComb.Hedetniemi.NullFamily

section Degree

/-- The self-map of the unit circle of `ℂ` that corresponds to a self-map of the fixed circle. -/
def toCircleMap (g : C(FixedCircle, FixedCircle)) : C(Circle, Circle) :=
  (sphereHomeomorphCircle : C(FixedCircle, Circle)).comp
    (g.comp (sphereHomeomorphCircle.symm : C(Circle, FixedCircle)))

/-- The self-map of the fixed circle that corresponds to a self-map of the unit circle of `ℂ`. -/
def ofCircleMap (g : C(Circle, Circle)) : C(FixedCircle, FixedCircle) :=
  (sphereHomeomorphCircle.symm : C(Circle, FixedCircle)).comp
    (g.comp (sphereHomeomorphCircle : C(FixedCircle, Circle)))

theorem toCircleMap_ofCircleMap (g : C(Circle, Circle)) : toCircleMap (ofCircleMap g) = g := by
  ext1 z
  change sphereHomeomorphCircle (sphereHomeomorphCircle.symm
    (g (sphereHomeomorphCircle (sphereHomeomorphCircle.symm z)))) = g z
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem fixedCircleDegree_ofCircleMap (g : C(Circle, Circle)) :
    fixedCircleDegree (ofCircleMap g) = g.circleDegree :=
  congrArg ContinuousMap.circleDegree (toCircleMap_ofCircleMap g)

theorem fixedCircleDegree_comp (f g : C(FixedCircle, FixedCircle)) :
    fixedCircleDegree (f.comp g) = fixedCircleDegree f * fixedCircleDegree g := by
  have h : toCircleMap (f.comp g) = (toCircleMap f).comp (toCircleMap g) := by
    ext1 z
    change sphereHomeomorphCircle (f (g _)) = sphereHomeomorphCircle (f
      (sphereHomeomorphCircle.symm (sphereHomeomorphCircle (g _))))
    rw [Homeomorph.symm_apply_apply]
  exact (congrArg ContinuousMap.circleDegree h).trans (circleDegree_comp _ _)

theorem fixedCircleDegree_id : fixedCircleDegree (ContinuousMap.id FixedCircle) = 1 := by
  have h : toCircleMap (ContinuousMap.id FixedCircle) = ContinuousMap.id Circle := by
    ext1 z
    exact sphereHomeomorphCircle.apply_symm_apply z
  exact (congrArg ContinuousMap.circleDegree h).trans ContinuousMap.circleDegree_id

theorem fixedCircleDegree_const (x : FixedCircle) :
    fixedCircleDegree (ContinuousMap.const FixedCircle x) = 0 :=
  ContinuousMap.circleDegree_const (sphereHomeomorphCircle x)

/-- The degree is additive for the multiplication of the circle. -/
theorem fixedCircleDegree_eq_add {f g h : C(FixedCircle, FixedCircle)}
    (H : ∀ x, sphereHomeomorphCircle (h x) =
      sphereHomeomorphCircle (f x) * sphereHomeomorphCircle (g x)) :
    fixedCircleDegree h = fixedCircleDegree f + fixedCircleDegree g := by
  have e : toCircleMap h = toCircleMap f * toCircleMap g := by
    ext1 z
    exact H _
  exact (congrArg ContinuousMap.circleDegree e).trans (CircleMaps.circleDegree_mul _ _)

theorem fixedCircleDegree_mul_left (a : Circle) (g : C(FixedCircle, FixedCircle)) :
    fixedCircleDegree (ofCircleMap (ContinuousMap.const Circle a * toCircleMap g)) =
      fixedCircleDegree g := by
  rw [fixedCircleDegree_ofCircleMap, CircleMaps.circleDegree_mul, ContinuousMap.circleDegree_const,
    zero_add]
  rfl

end Degree

section Arcs

theorem circleSquare_eq_circlePt {x : FixedCircle} (hx : x.val 1 = 0) :
    circleSquare x = circlePt := by
  have h1 := EuclideanSpace.real_norm_sq_eq x.val
  rw [norm_eq_of_mem_sphere x, one_pow, Fin.sum_univ_two, hx] at h1
  apply sphereHomeomorphCircle.injective
  apply Subtype.ext
  have h2 : (sphereHomeomorphCircle x : ℂ) = (x.val 0 : ℂ) := by
    rw [TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply]
    change planeCoord x.val = _
    simp [hx]
  simp only [circleSquare, circlePt, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply,
    Circle.coe_pow, Circle.coe_one, h2]
  exact_mod_cast (by linarith : x.val 0 ^ 2 = 1)

/-- The map that agrees with `φ₁` after squaring on the upper half circle and with `φ₂` after
squaring on the lower half circle. -/
def arcGlue {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T] (φ₁ φ₂ : C(FixedCircle × Y, T))
    (h : ∀ y, φ₁ (circlePt, y) = φ₂ (circlePt, y)) : C(FixedCircle × Y, T) :=
  ⟨fun q => if 0 ≤ q.1.val 1 then φ₁ (circleSquare q.1, q.2) else φ₂ (circleSquare q.1, q.2), by
    have hs : Continuous fun q : FixedCircle × Y => (circleSquare q.1, q.2) :=
      (circleSquare.continuous.comp continuous_fst).prodMk continuous_snd
    refine Continuous.if_le (φ₁.continuous.comp hs) (φ₂.continuous.comp hs) continuous_const
      ((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_fst)) ?_
    intro q hq
    rw [circleSquare_eq_circlePt hq.symm, h]⟩

/-- The sum of two based self-maps of the fixed circle. -/
def arcSum (b₁ b₂ : C(FixedCircle, FixedCircle)) (h₁ : b₁ circlePt = circlePt)
    (h₂ : b₂ circlePt = circlePt) : C(FixedCircle, FixedCircle) :=
  (arcGlue (Y := Unit) (b₁.comp ContinuousMap.fst) (b₂.comp ContinuousMap.fst)
    (fun _ => h₁.trans h₂.symm)).comp ⟨fun x => (x, ()), by fun_prop⟩

theorem arcSum_apply {b₁ b₂ : C(FixedCircle, FixedCircle)} (h₁ : b₁ circlePt = circlePt)
    (h₂ : b₂ circlePt = circlePt) (x : FixedCircle) : arcSum b₁ b₂ h₁ h₂ x =
      if 0 ≤ x.val 1 then b₁ (circleSquare x) else b₂ (circleSquare x) := rfl

theorem arcSum_circlePt {b₁ b₂ : C(FixedCircle, FixedCircle)} (h₁ : b₁ circlePt = circlePt)
    (h₂ : b₂ circlePt = circlePt) : arcSum b₁ b₂ h₁ h₂ circlePt = circlePt := by
  rw [arcSum_apply, circleSquare_fixed, h₁, h₂, ite_self]

theorem sphereHomeomorphCircle_circlePt : sphereHomeomorphCircle circlePt = 1 :=
  sphereHomeomorphCircle.apply_symm_apply 1

theorem fixedCircleDegree_arcSum {b₁ b₂ : C(FixedCircle, FixedCircle)}
    (h₁ : b₁ circlePt = circlePt) (h₂ : b₂ circlePt = circlePt) :
    fixedCircleDegree (arcSum b₁ b₂ h₁ h₂) = fixedCircleDegree b₁ + fixedCircleDegree b₂ := by
  let e := ContinuousMap.id FixedCircle
  let c := ContinuousMap.const FixedCircle circlePt
  have he : e circlePt = circlePt := rfl
  have hc : c circlePt = circlePt := rfl
  let P := arcSum e c he hc
  let Q := arcSum c e hc he
  let N : C(FixedCircle, FixedCircle) := ofCircleMap (ContinuousMap.const Circle (-1) *
    toCircleMap (ContinuousMap.id FixedCircle))
  have hN : ∀ x, N x = -x := by
    intro x
    apply sphereHomeomorphCircle.injective
    change sphereHomeomorphCircle (sphereHomeomorphCircle.symm (-1 * sphereHomeomorphCircle
      (sphereHomeomorphCircle.symm (sphereHomeomorphCircle x)))) = _
    rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
    apply Subtype.ext
    rw [Circle.coe_mul, TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply,
      TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply]
    change ((-1 : Circle) : ℂ) * planeCoord x.val = planeCoord (-x.val)
    rw [map_neg]
    simp
  have hQ : Q = P.comp N := by
    ext1 x
    rw [ContinuousMap.comp_apply, hN]
    have hs : circleSquare (-x) = circleSquare x := by
      rw [← hN]
      change sphereHomeomorphCircle.symm (sphereHomeomorphCircle (sphereHomeomorphCircle.symm
        (-1 * sphereHomeomorphCircle (sphereHomeomorphCircle.symm (sphereHomeomorphCircle x)))) ^ 2)
          = sphereHomeomorphCircle.symm (sphereHomeomorphCircle x ^ 2)
      rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply, mul_pow]
      simp
    change arcSum c e hc he x = arcSum e c he hc (-x)
    rw [arcSum_apply, arcSum_apply, hs]
    change (if 0 ≤ x.val 1 then circlePt else circleSquare x) =
      if 0 ≤ -(x.val 1) then circleSquare x else circlePt
    rcases lt_trichotomy (x.val 1) 0 with h | h | h
    · rw [ite_eq_right (not_le.mpr h), ite_eq_left (by linarith)]
    · rw [circleSquare_eq_circlePt h, ite_self, ite_self]
    · rw [ite_eq_left h.le, ite_eq_right (by linarith)]
  have hPQ : fixedCircleDegree P + fixedCircleDegree Q = 2 := by
    have h2 := fixedCircleDegree_iterateCircle_square 1
    rw [pow_one] at h2
    rw [← h2]
    refine (fixedCircleDegree_eq_add fun x => ?_).symm
    change sphereHomeomorphCircle (circleSquare x) = sphereHomeomorphCircle (arcSum e c he hc x) *
      sphereHomeomorphCircle (arcSum c e hc he x)
    rw [arcSum_apply, arcSum_apply]
    change _ = sphereHomeomorphCircle (if 0 ≤ x.val 1 then circleSquare x else circlePt) *
      sphereHomeomorphCircle (if 0 ≤ x.val 1 then circlePt else circleSquare x)
    split_ifs <;> simp [sphereHomeomorphCircle_circlePt]
  have hQP : fixedCircleDegree Q = fixedCircleDegree P := by
    rw [hQ, fixedCircleDegree_comp, fixedCircleDegree_mul_left, fixedCircleDegree_id, mul_one]
  have hP : fixedCircleDegree P = 1 := by omega
  have h := fixedCircleDegree_eq_add (f := b₁.comp P) (g := b₂.comp Q) (h := arcSum b₁ b₂ h₁ h₂)
    fun x => by
      change sphereHomeomorphCircle (arcSum b₁ b₂ h₁ h₂ x) =
        sphereHomeomorphCircle (b₁ (if 0 ≤ x.val 1 then circleSquare x else circlePt)) *
        sphereHomeomorphCircle (b₂ (if 0 ≤ x.val 1 then circlePt else circleSquare x))
      rw [arcSum_apply]
      split_ifs <;> simp [sphereHomeomorphCircle_circlePt, h₁, h₂]
  rw [h, fixedCircleDegree_comp, fixedCircleDegree_comp, hQP, hP, mul_one, mul_one]

end Arcs

section Families
variable {n K : ℕ}

/-- There is an odd map from the unit sphere of `ℝⁿ` to the space of based nullhomotopies of `b` in
sign dimension `K`. -/
def HasOddFamily (n K : ℕ) (b : C(FixedCircle, FixedCircle)) : Prop :=
  ∃ f : C(Metric.sphere (0 : Height.W n) 1, NullSpace circlePt b K),
    ∀ z, f (-z) = Height.flip (f z)

/-- Families of nullhomotopies from one jointly continuous map. -/
theorem hasOddFamily_of_map {b : C(FixedCircle, FixedCircle)}
    (G : C(FixedCircle × (I × Metric.sphere (0 : Height.W n) 1), ModelSphere K))
    (h0 : ∀ x z, G (x, (0, z)) = inclusion (b x)) (h1 : ∀ x z, G (x, (1, z)) = inclusion circlePt)
    (hp : ∀ t z, G (circlePt, (t, z)) = inclusion circlePt)
    (hG : ∀ x t z, G (x, (t, -z)) = reflect (G (x, (t, z)))) : HasOddFamily n K b := by
  let F : C(Metric.sphere (0 : Height.W n) 1 × (FixedCircle × I), ModelSphere K) :=
    G.comp ⟨fun q => (q.2.1, (q.2.2, q.1)), by fun_prop⟩
  refine ⟨⟨fun z => ⟨F.curry z, fun x => h0 x z, fun x => h1 x z, fun t => hp t z⟩,
    F.curry.continuous.subtype_mk _⟩, fun z => ?_⟩
  apply Subtype.ext
  ext1 q
  exact hG q.1 q.2 z

/-- The jointly continuous map of a family of nullhomotopies. -/
def familyEval {b : C(FixedCircle, FixedCircle)}
    (f : C(Metric.sphere (0 : Height.W n) 1, NullSpace circlePt b K)) :
    C(FixedCircle × (I × Metric.sphere (0 : Height.W n) 1), ModelSphere K) :=
  ⟨fun q => (f q.2.2).val (q.1, q.2.1), continuous_eval.comp
    ((continuous_subtype_val.comp (f.continuous.comp continuous_snd.snd)).prodMk
      (continuous_fst.prodMk continuous_snd.fst))⟩

theorem hasOddFamily_const (n K : ℕ) :
    HasOddFamily n K (ContinuousMap.const FixedCircle circlePt) :=
  hasOddFamily_of_map (ContinuousMap.const _ (inclusion circlePt)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => (reflect_inclusion _).symm)

theorem HasOddFamily.arcSum {b₁ b₂ : C(FixedCircle, FixedCircle)} (H₁ : HasOddFamily n K b₁)
    (H₂ : HasOddFamily n K b₂) (h₁ : b₁ circlePt = circlePt) (h₂ : b₂ circlePt = circlePt) :
    HasOddFamily n K (arcSum b₁ b₂ h₁ h₂) := by
  obtain ⟨f₁, hf₁⟩ := H₁
  obtain ⟨f₂, hf₂⟩ := H₂
  have hp : ∀ y, familyEval f₁ (circlePt, y) = familyEval f₂ (circlePt, y) := fun y =>
    ((f₁ y.2).2.2.2 y.1).trans ((f₂ y.2).2.2.2 y.1).symm
  have hv : ∀ x y, arcGlue (familyEval f₁) (familyEval f₂) hp (x, y) =
      if 0 ≤ x.val 1 then (f₁ y.2).val (circleSquare x, y.1)
        else (f₂ y.2).val (circleSquare x, y.1) := fun _ _ => rfl
  refine hasOddFamily_of_map (arcGlue (familyEval f₁) (familyEval f₂) hp) (fun x z => ?_)
    (fun x z => ?_) (fun t z => ?_) (fun x t z => ?_)
  · rw [hv, (f₁ z).2.1, (f₂ z).2.1, arcSum_apply, apply_ite inclusion]
  · rw [hv, (f₁ z).2.2.1, (f₂ z).2.2.1, ite_self]
  · rw [hv, circleSquare_fixed, (f₁ z).2.2.2, (f₂ z).2.2.2, ite_self]
  · rw [hv, hv, hf₁, hf₂, apply_ite reflect]
    rfl

theorem HasOddFamily.precompose {b : C(FixedCircle, FixedCircle)} (H : HasOddFamily n K b)
    (u : C(FixedCircle, FixedCircle)) (hu : u circlePt = circlePt) :
    HasOddFamily n K (b.comp u) := by
  obtain ⟨f, hf⟩ := H
  exact ⟨⟨fun z => precomposeNull circlePt u b hu (f z),
    (precomposeNull_continuous circlePt u b hu).comp f.continuous⟩, fun z =>
      congrArg (precomposeNull circlePt u b hu) (hf z)⟩

/-- The existence of an odd family depends only on the degree of the based self-map. -/
theorem HasOddFamily.of_degree_eq {b b' : C(FixedCircle, FixedCircle)} (H : HasOddFamily n K b)
    (hb : b circlePt = circlePt) (hb' : b' circlePt = circlePt)
    (hd : fixedCircleDegree b' = fixedCircleDegree b) : HasOddFamily n K b' := by
  obtain ⟨f, hf⟩ := H
  obtain ⟨γ⟩ : Joined (toCircleMap b') (toCircleMap b) := Circle.joined_iff_circleDegree_eq.mpr hd
  let h : C(FixedCircle × I, FixedCircle) :=
    ⟨fun q => sphereHomeomorphCircle.symm (γ q.2 (sphereHomeomorphCircle q.1) * (γ q.2 1)⁻¹), by
      have hγ : Continuous fun q : FixedCircle × I => γ q.2 := γ.continuous.comp continuous_snd
      exact sphereHomeomorphCircle.symm.continuous.comp ((continuous_eval.comp (hγ.prodMk
        (sphereHomeomorphCircle.continuous.comp continuous_fst))).mul
          (continuous_eval.comp (hγ.prodMk continuous_const)).inv)⟩
  have hbase : ∀ (g : C(FixedCircle, FixedCircle)), g circlePt = circlePt → ∀ x,
      sphereHomeomorphCircle.symm (toCircleMap g (sphereHomeomorphCircle x) *
        (toCircleMap g 1)⁻¹) = g x := by
    intro g hg x
    change sphereHomeomorphCircle.symm (sphereHomeomorphCircle (g (sphereHomeomorphCircle.symm
      (sphereHomeomorphCircle x))) * (sphereHomeomorphCircle (g circlePt))⁻¹) = g x
    rw [Homeomorph.symm_apply_apply, hg, sphereHomeomorphCircle_circlePt, inv_one, mul_one,
      Homeomorph.symm_apply_apply]
  have h0 : ∀ x, h (x, 0) = b' x := fun x => by
    change sphereHomeomorphCircle.symm (γ 0 _ * (γ 0 1)⁻¹) = _
    rw [γ.source, hbase b' hb']
  have h1 : ∀ x, h (x, 1) = b x := fun x => by
    change sphereHomeomorphCircle.symm (γ 1 _ * (γ 1 1)⁻¹) = _
    rw [γ.target, hbase b hb]
  have hp : ∀ t, h (circlePt, t) = circlePt := fun t => by
    change sphereHomeomorphCircle.symm (γ t (sphereHomeomorphCircle circlePt) * (γ t 1)⁻¹) = _
    rw [sphereHomeomorphCircle_circlePt, mul_inv_cancel]
    rfl
  let P : ℝ → I := projIcc 0 1 zero_le_one
  have hP : Continuous P := continuous_projIcc
  have hP0 : ∀ s : ℝ, s ≤ 0 → P s = 0 := fun s hs => projIcc_of_le_left _ hs
  have hP1 : ∀ s : ℝ, 1 ≤ s → P s = 1 := fun s hs => projIcc_of_right_le _ hs
  let G : C(FixedCircle × (I × Metric.sphere (0 : Height.W n) 1), ModelSphere K) :=
    ⟨fun q => if (q.2.1 : ℝ) ≤ 1 / 2 then inclusion (h (q.1, P (2 * q.2.1)))
      else (f q.2.2).val (q.1, P (2 * q.2.1 - 1)), by
      have ht : Continuous fun q : FixedCircle × (I × Metric.sphere (0 : Height.W n) 1) =>
          (q.2.1 : ℝ) := continuous_subtype_val.comp continuous_snd.fst
      have hi : Continuous (inclusion (k := K)) :=
        (continuous_subtype_val.prodMk continuous_const).subtype_mk _
      refine Continuous.if_le (hi.comp (h.continuous.comp (continuous_fst.prodMk
        (hP.comp (continuous_const.mul ht)))))
        ((familyEval f).continuous.comp (continuous_fst.prodMk ((hP.comp
          ((continuous_const.mul ht).sub continuous_const)).prodMk continuous_snd.snd)))
        ht continuous_const ?_
      intro q hq
      rw [hq, hP1 _ (by norm_num), hP0 _ (by norm_num), h1, (f _).2.1]⟩
  have hG : ∀ x t z, G (x, (t, z)) = if (t : ℝ) ≤ 1 / 2 then inclusion (h (x, P (2 * t)))
      else (f z).val (x, P (2 * t - 1)) := fun _ _ _ => rfl
  refine hasOddFamily_of_map G (fun x z => ?_) (fun x z => ?_) (fun t z => ?_) (fun x t z => ?_)
  · rw [hG, ite_eq_left (by norm_num), hP0 _ (by norm_num), h0]
  · rw [hG, ite_eq_right (by norm_num), hP1 _ (by norm_num), (f z).2.2.1]
  · rw [hG, hp, (f z).2.2.2, ite_self]
  · rw [hG, hG, hf]
    split_ifs
    · rw [reflect_inclusion]
    · rfl

/-- The degrees of the based self-maps of the fixed circle with an odd family of nullhomotopies over
the unit sphere of `ℝⁿ` in sign dimension `K`. -/
def nullDegrees (n K : ℕ) : AddSubgroup ℤ where
  carrier := {d | ∃ b : C(FixedCircle, FixedCircle), b circlePt = circlePt ∧
    fixedCircleDegree b = d ∧ HasOddFamily n K b}
  zero_mem' := ⟨_, rfl, fixedCircleDegree_const _, hasOddFamily_const n K⟩
  add_mem' := by
    rintro _ _ ⟨b₁, h₁, rfl, H₁⟩ ⟨b₂, h₂, rfl, H₂⟩
    exact ⟨_, arcSum_circlePt h₁ h₂, fixedCircleDegree_arcSum h₁ h₂, H₁.arcSum H₂ h₁ h₂⟩
  neg_mem' := by
    rintro _ ⟨b, hb, rfl, H⟩
    let u := ofCircleMap ⟨(· ^ (-1 : ℤ)), continuous_zpow (-1)⟩
    have hu : u circlePt = circlePt := by
      change sphereHomeomorphCircle.symm (sphereHomeomorphCircle circlePt ^ (-1 : ℤ)) = _
      rw [sphereHomeomorphCircle_circlePt, one_zpow]
      rfl
    refine ⟨b.comp u, by rw [ContinuousMap.comp_apply, hu, hb], ?_, H.precompose u hu⟩
    rw [fixedCircleDegree_comp, fixedCircleDegree_ofCircleMap, ContinuousMap.circleDegree_zpow,
      mul_neg_one]

theorem mem_nullDegrees {d : ℤ} : d ∈ nullDegrees n K ↔ ∃ b : C(FixedCircle, FixedCircle),
    b circlePt = circlePt ∧ fixedCircleDegree b = d ∧ HasOddFamily n K b := Iff.rfl

/-- Every based self-map with a degree in `nullDegrees n K` has an odd family of nullhomotopies. -/
theorem exists_family_of_mem_nullDegrees {b : C(FixedCircle, FixedCircle)}
    (hb : b circlePt = circlePt) (h : fixedCircleDegree b ∈ nullDegrees n K) :
    HasOddFamily n K b := by
  obtain ⟨b', hb', hd, H⟩ := h
  exact H.of_degree_eq hb' hb hd.symm

end Families

end TopComb.Hedetniemi.NullFamily
