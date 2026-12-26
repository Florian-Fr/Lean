module

public import TopComb.Arrangement.Deligne.CoxeterGalleries
public import TopComb.Arrangement.Deligne.SimplicialArrangement

/-!
# Coxeter groups with their reflection arrangements

Let a finite Coxeter group `W` act linearly on a real vector space `V`, and let the linear forms
`l i` define the hyperplanes of the reflections in `W`. The module collects in a structure what is
needed of this situation: the group permutes the hyperplanes, it is simply transitive on the
regions, the number of the hyperplanes that separate two regions `u C` and `v C` is the length of
`u⁻¹ v`, and a simple reflection fixes the points of the hyperplanes that separate `C` from its
image. The finite reflection groups with their root systems, and the symmetric group `S_n` with its
permutation action on `ℝ ^ n` are examples.

The main result is that an element of `W` that maps a point of the closure of a region into this
closure fixes the point. As a consequence, the group acts freely on the pairs of faces `(A, B)` of
the arrangement such that no hyperplane contains both, and the pairs that lie above a given one have
different orbits. These pairs stratify the complement of the complexified arrangement: `x + i y`
belongs to the pair of the faces of `x` and `y`.

## Main definitions

* `CoxeterArrangement cs l`: a linear action of the Coxeter group with its arrangement;
* `CoxeterArrangement.regionEquiv`: the elements of the group are the regions;
* `CoxeterArrangement.FacePair h`: the pairs of faces that lie on no common hyperplane, with the
  action of `W`.

## Main results

* `CoxeterArrangement.act_eq_of_le`: the closure of a region meets every orbit in at most
  one point;
* `CoxeterArrangement.eq_one_of_le_of_le`: if a pair of faces is above a pair `t` and above `g t`,
  then `g = 1`.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitres 4 à 6, Hermann, 1968.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics 29, 1990.
-/

@[expose] public section

open Set
open scoped TopComb.SignVector

namespace TopComb.ArtinGroups

open Gallery AffineArrangement

variable {ι B W V : Type*} [Group W] {M : CoxeterMatrix B} [AddCommGroup V] [Module ℝ V]

/-- **A Coxeter group with its reflection arrangement**: a linear action of `W` on `V` that permutes
the hyperplanes `l i = 0` and is simply transitive on the regions, such that the length counts the
separating hyperplanes. The point `base` lies in the region that corresponds to `1`. -/
structure CoxeterArrangement (cs : CoxeterSystem M W) (l : ι → V →ₗ[ℝ] ℝ) where
  /-- The linear action. -/
  act : W →* (V ≃ₗ[ℝ] V)
  /-- A point in the region that corresponds to `1`. -/
  base : V
  base_ne : ∀ i, l i base ≠ 0
  /-- The hyperplanes are permuted. -/
  exists_form : ∀ w i, ∃ j, ∃ c : ℝ, c ≠ 0 ∧ ∀ v, l i (act w v) = c * l j v
  /-- The length counts the hyperplanes that separate two regions. -/
  ncard_ne : ∀ u v, {i | SignType.sign (l i (act u base)) ≠
    SignType.sign (l i (act v base))}.ncard = cs.length (u⁻¹ * v)
  /-- Every region contains a point of the orbit of the base point. -/
  exists_act_base : ∀ y, (∀ i, l i y ≠ 0) →
    ∃ w, ∀ i, SignType.sign (l i (act w base)) = SignType.sign (l i y)
  /-- The simple reflections fix the hyperplanes that they cross. -/
  simple_act : ∀ s i, SignType.sign (l i base) ≠ SignType.sign (l i (act (cs.simple s) base)) →
    ∀ a, l i a = 0 → act (cs.simple s) a = a

namespace CoxeterArrangement

variable {cs : CoxeterSystem M W} {l : ι → V →ₗ[ℝ] ℝ} (h : CoxeterArrangement cs l)
include h

/-! ### The action on the faces -/

theorem act_mul_apply (u v : W) (x : V) : h.act (u * v) x = h.act u (h.act v x) := by
  rw [map_mul]
  rfl

theorem act_one_apply (x : V) : h.act 1 x = x := by
  rw [map_one]
  rfl

theorem sign_act (w : W) (i : ι) : ∃ j, ∃ c : SignType, c ≠ 0 ∧
    ∀ v, SignType.sign (l i (h.act w v)) = c * SignType.sign (l j v) := by
  obtain ⟨j, c, hc, h1⟩ := h.exists_form w i
  exact ⟨j, SignType.sign c, sign_ne_zero.2 hc, fun v => by rw [h1, sign_mul]⟩

/-- The image of a face. -/
noncomputable def smulFace (w : W) (A : Face (centralForms l)) : Face (centralForms l) :=
  faceOf _ (h.act w (exists_faceOf_eq A).choose)

theorem smulFace_faceOf (w : W) (x : V) :
    h.smulFace w (faceOf (centralForms l) x) = faceOf _ (h.act w x) := by
  refine Face.ext (funext fun i => ?_)
  obtain ⟨j, c, -, h1⟩ := h.sign_act w i
  have h2 := congrFun (congrArg Face.signs
    (exists_faceOf_eq (faceOf (centralForms l) x)).choose_spec) j
  change SignType.sign (l j _) = SignType.sign (l j x) at h2
  exact (h1 _).trans ((congrArg (c * ·) h2).trans (h1 x).symm)

/-- The group acts on the poset of the faces. -/
@[instance_reducible] noncomputable def faceAction : MulAction W (Face (centralForms l)) where
  smul := h.smulFace
  one_smul A := by
    obtain ⟨x, rfl⟩ := exists_faceOf_eq A
    exact (h.smulFace_faceOf 1 x).trans (by rw [map_one]; rfl)
  mul_smul u v A := by
    obtain ⟨x, rfl⟩ := exists_faceOf_eq A
    refine (h.smulFace_faceOf (u * v) x).trans ?_
    change _ = h.smulFace u (h.smulFace v _)
    rw [h.smulFace_faceOf, h.smulFace_faceOf, map_mul]
    rfl

/-- The signs of the image of a face. -/
theorem signs_smulFace (w : W) (i : ι) : ∃ j, ∃ c : SignType, c ≠ 0 ∧
    ∀ A, (h.smulFace w A).signs i = c * A.signs j := by
  obtain ⟨j, c, hc, h1⟩ := h.sign_act w i
  refine ⟨j, c, hc, fun A => ?_⟩
  obtain ⟨x, rfl⟩ := exists_faceOf_eq A
  rw [h.smulFace_faceOf]
  exact h1 x

theorem smulFace_mono (w : W) {A A' : Face (centralForms l)} (hA : A ≤ A') :
    h.smulFace w A ≤ h.smulFace w A' := by
  intro i hi
  obtain ⟨j, c, hc, h1⟩ := h.signs_smulFace w i
  rw [h1] at hi
  rw [h1, h1, hA j (right_ne_zero_of_mul hi)]

/-! ### The regions -/

omit h in
private theorem mul_sign_aux : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide

theorem act_base_ne (w : W) (i : ι) : l i (h.act w h.base) ≠ 0 := by
  obtain ⟨j, c, hc, h1⟩ := h.exists_form w i
  rw [h1]
  exact mul_ne_zero hc (h.base_ne j)

/-- The region that corresponds to an element of the group. -/
noncomputable def region (w : Chambers cs) : Region l where
  face := faceOf _ (h.act w.elt h.base)
  ne_zero i := sign_ne_zero.2 (h.act_base_ne w.elt i)

theorem signs_region (w : Chambers cs) (i : ι) :
    (h.region w).signs i = SignType.sign (l i (h.act w.elt h.base)) := rfl

theorem smulFace_region (g : W) (w : Chambers cs) :
    h.smulFace g (h.region w).face = (h.region ⟨g * w.elt⟩).face := by
  refine (h.smulFace_faceOf _ _).trans ?_
  change _ = faceOf _ (h.act (g * w.elt) h.base)
  rw [map_mul]
  rfl

variable [Finite ι]

/-- **The correspondence of elements and regions is an isometry.** -/
theorem d_region (u v : Chambers cs) : d (h.region u) (h.region v) = d u v := h.ncard_ne _ _

theorem region_injective : Function.Injective h.region := fun u v huv =>
  eq_of_d_eq_zero (by rw [← h.d_region, huv, d_self])

/-- **The elements of the group are the regions of the arrangement.** -/
noncomputable def regionEquiv : Chambers cs ≃ Region l :=
  Equiv.ofBijective h.region ⟨h.region_injective, fun C => by
    obtain ⟨⟨s, y, hs⟩, hC⟩ := C
    subst hs
    obtain ⟨w, hw⟩ := h.exists_act_base y fun i => sign_ne_zero.1 (hC i)
    exact ⟨⟨w⟩, Region.ext hw⟩⟩

theorem finite_group : Finite W :=
  .of_injective (fun g => h.regionEquiv ⟨g⟩) fun _ _ h1 =>
    Chambers.mk.inj (h.regionEquiv.injective h1)

/-! ### The closure of a region is a fundamental domain -/

/-- If all hyperplanes that separate `u C` and `w C` contain the point `a`, then `w u⁻¹` fixes
`a`. -/
theorem act_mul_inv_of_forall (u w : W) {a : V} (ha : ∀ i, (h.region ⟨u⟩).signs i ≠
    (h.region ⟨w⟩).signs i → l i a = 0) : h.act (w * u⁻¹) a = a := by
  induction hn : cs.length (u⁻¹ * w) generalizing u with
  | zero =>
    rw [inv_mul_eq_one.1 (cs.length_eq_zero_iff.1 hn), mul_inv_cancel, map_one]
    rfl
  | succ n ih =>
    obtain ⟨s, hs⟩ := cs.exists_leftDescent_of_ne_one (w := u⁻¹ * w) fun h0 => by simp [h0] at hn
    have hb : Btw (h.region ⟨u⟩) (h.region ⟨u * cs.simple s⟩) (h.region ⟨w⟩) := by
      have h1 := Chambers.btw_mul_simple.2 hs
      rwa [Gallery.Btw, ← h.d_region, ← h.d_region, ← h.d_region] at h1
    rw [Region.btw_iff] at hb
    have h1 := ih (u * cs.simple s)
      (fun i hi => ha i fun h0 => hi ((hb i).elim (·.trans h0) id)) (by
      have h2 := cs.isLeftDescent_iff.1 hs
      rw [mul_inv_rev, cs.inv_simple, mul_assoc]
      omega)
    -- a hyperplane that separates `u C` and `u s C`
    obtain ⟨i, hi⟩ : ∃ i, (h.region ⟨u⟩).signs i ≠ (h.region ⟨u * cs.simple s⟩).signs i := by
      by_contra! h0
      have h2 := Chambers.d_mul_simple (cs := cs) u s
      rw [← h.d_region, Region.ext h0, d_self] at h2
      exact zero_ne_one h2
    have h2 : l i a = 0 := ha i ((hb i).resolve_left hi.symm ▸ hi)
    obtain ⟨j, c, hc, h3⟩ := h.exists_form u i
    have h7 := fun v => congrArg SignType.sign (h3 v)
    simp only [sign_mul] at h7
    have h4 : h.act (cs.simple s) (h.act u⁻¹ a) = h.act u⁻¹ a := by
      refine h.simple_act s j (fun h0 => hi ?_) _ ?_
      · rw [signs_region, signs_region, h.act_mul_apply, h7, h7, h0]
      · have h5 := h3 (h.act u⁻¹ a)
        rw [← h.act_mul_apply, mul_inv_cancel, h.act_one_apply] at h5
        exact (mul_eq_zero.1 (h5.symm.trans h2)).resolve_left hc
    have h6 : w * u⁻¹ = w * (u * cs.simple s)⁻¹ * (u * (cs.simple s * u⁻¹)) := by group
    rwa [h6, h.act_mul_apply, h.act_mul_apply u, h.act_mul_apply (cs.simple s), h4,
      ← h.act_mul_apply u, mul_inv_cancel, h.act_one_apply]

/-- Every face is in the closure of a region. -/
theorem exists_le_region (A : Face (centralForms l)) : ∃ w, A ≤ (h.region w).face := by
  obtain ⟨w, hw⟩ := h.regionEquiv.surjective (Region.ofFace A (h.region ⟨1⟩))
  refine ⟨w, ?_⟩
  have h1 : h.region w = _ := hw
  rw [h1]
  exact Region.le_ofFace A _

/-- **The closure of a region meets every orbit in at most one point**: if the faces `A` and `g A`
are in the closure of the same region, then `g` fixes the points of `A`. -/
theorem act_eq_of_le {g : W} {A D : Face (centralForms l)} (hA : A ≤ D) (hA' : h.smulFace g A ≤ D)
    {a : V} (ha : faceOf (centralForms l) a = A) : h.act g a = a := by
  obtain ⟨⟨w⟩, hw⟩ := h.exists_le_region D
  have h1 := h.smulFace_mono g⁻¹ (hA'.trans hw)
  have h2 : h.smulFace g⁻¹ (h.smulFace g A) = A := by
    let _ := h.faceAction
    exact inv_smul_smul g A
  rw [h2, h.smulFace_region] at h1
  have h3 := h.act_mul_inv_of_forall (g⁻¹ * w) w (a := a) fun i hi => by
    by_contra h0
    have h4 : A.signs i ≠ 0 := by
      rw [← ha]
      exact sign_ne_zero.2 h0
    exact hi ((h1 i h4).symm.trans ((hA.trans hw) i h4))
  rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h3

/-! ### Pairs of faces -/

omit [Finite ι] in
/-- **The pairs of faces** `(A, B)` that lie on no common hyperplane. The pair stands for the set of
the points `x + i y` with `x ∈ A` and `y ∈ B`, and these sets stratify the complement of the
complexified arrangement. -/
def FacePair (_ : CoxeterArrangement cs l) : Type _ :=
  {t : Face (centralForms l) × Face (centralForms l) // ∀ i, t.1.signs i ≠ 0 ∨ t.2.signs i ≠ 0}

omit h [Finite ι] in
instance {h : CoxeterArrangement cs l} : PartialOrder h.FacePair :=
  inferInstanceAs (PartialOrder {t : Face (centralForms l) × Face (centralForms l) //
    ∀ i, t.1.signs i ≠ 0 ∨ t.2.signs i ≠ 0})

omit h in
instance {h : CoxeterArrangement cs l} : Finite h.FacePair :=
  inferInstanceAs (Finite {t : Face (centralForms l) × Face (centralForms l) //
    ∀ i, t.1.signs i ≠ 0 ∨ t.2.signs i ≠ 0})

omit h [Finite ι] in
noncomputable instance {h : CoxeterArrangement cs l} : MulAction W h.FacePair where
  smul w t := ⟨(h.smulFace w t.1.1, h.smulFace w t.1.2), fun i => by
    have key : ∀ A : Face (centralForms l), ∀ j, ∀ c : SignType, c ≠ 0 →
        (h.smulFace w A).signs i = c * A.signs j → A.signs j ≠ 0 →
          (h.smulFace w A).signs i ≠ 0 := fun A j c hc h1 h2 => by
      rw [h1]
      exact mul_sign_aux _ _ hc h2
    obtain ⟨j, c, hc, h1⟩ := h.signs_smulFace w i
    exact (t.2 j).imp (key _ j c hc (h1 _)) (key _ j c hc (h1 _))⟩
  one_smul t := Subtype.ext (Prod.ext (h.faceAction.one_smul _) (h.faceAction.one_smul _))
  mul_smul u v t :=
    Subtype.ext (Prod.ext (h.faceAction.mul_smul u v _) (h.faceAction.mul_smul u v _))

omit h [Finite ι] in
theorem facePair_smul_def {h : CoxeterArrangement cs l} (w : W) (t : h.FacePair) :
    (w • t).1 = (h.smulFace w t.1.1, h.smulFace w t.1.2) := rfl

omit h [Finite ι] in
theorem facePair_smul_mono {h : CoxeterArrangement cs l} (w : W) (t t' : h.FacePair)
    (ht : t ≤ t') : w • t ≤ w • t' :=
  ⟨h.smulFace_mono w ht.1, h.smulFace_mono w ht.2⟩

omit h [Finite ι] in
instance {h : CoxeterArrangement cs l} : CovariantClass W h.FacePair (· • ·) (· ≤ ·) :=
  ⟨fun w _ _ => facePair_smul_mono w _ _⟩

omit h in
/-- The region that one reaches from `A` by a small step in the direction of `B`. -/
def reg {h : CoxeterArrangement cs l} (t : h.FacePair) : Region l where
  face := ⟨t.1.1.signs ∘ₛ t.1.2.signs, comp_mem_faces t.1.1.mem t.1.2.mem⟩
  ne_zero i h0 := (t.2 i).elim (· (SignVector.comp_eq_zero_iff.1 h0).1)
    (· (SignVector.comp_eq_zero_iff.1 h0).2)

omit h in
theorem signs_reg {h : CoxeterArrangement cs l} (t : h.FacePair) (i : ι) :
    (reg t).signs i = if t.1.1.signs i = 0 then t.1.2.signs i else t.1.1.signs i := rfl

omit h in
private theorem comp_aux : ∀ c a b : SignType, c ≠ 0 →
    (if c * a = 0 then c * b else c * a) = c * if a = 0 then b else a := by decide

omit h in
theorem face_reg_smul {h : CoxeterArrangement cs l} (w : W) (t : h.FacePair) :
    (reg (w • t)).face = h.smulFace w (reg t).face := by
  refine Face.ext (funext fun i => ?_)
  obtain ⟨j, c, hc, h1⟩ := h.signs_smulFace w i
  rw [h1]
  refine (signs_reg _ _).trans (Eq.trans ?_ (congrArg (c * ·) (signs_reg t j)).symm)
  rw [facePair_smul_def, h1, h1]
  exact comp_aux _ _ _ hc

omit h in
/-- **The action on the pairs of faces is free and regular**: if a pair of faces is above `t` and
above `g t`, then `g = 1`. -/
theorem eq_one_of_le_of_le {h : CoxeterArrangement cs l} {g : W} {t s : h.FacePair} (ht : t ≤ s)
    (ht' : g • t ≤ s) : g = 1 := by
  obtain ⟨a, ha⟩ := exists_faceOf_eq t.1.1
  obtain ⟨b, hb⟩ := exists_faceOf_eq t.1.2
  have h1 : g • t = t := Subtype.ext (Prod.ext
    (by rw [facePair_smul_def, ← ha, smulFace_faceOf, h.act_eq_of_le ht.1 ht'.1 ha])
    (by rw [facePair_smul_def, ← hb, smulFace_faceOf, h.act_eq_of_le ht.2 ht'.2 hb]))
  obtain ⟨⟨w⟩, hw⟩ := h.regionEquiv.surjective (reg t)
  have h2 : h.region ⟨w⟩ = reg t := hw
  have h3 := face_reg_smul g t
  rw [h1, ← h2, h.smulFace_region] at h3
  have h4 := Chambers.mk.inj (h.region_injective (Region.ext fun i => congrFun
    (congrArg Face.signs h3) i))
  exact mul_eq_right.1 h4.symm

end CoxeterArrangement

end TopComb.ArtinGroups
