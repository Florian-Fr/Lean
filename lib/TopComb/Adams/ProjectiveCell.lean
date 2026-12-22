module

public import TopComb.Adams.ProjectiveRestriction
public import TopComb.Index.SphereDegree
import TopComb.CW.Hemispheres

/-!
# Relative K-theory of the last projective cell

A quotient identifying points only within a closed subspace induces an
injection in relative K-theory. Applying this to the quotient from a
hemisphere to real projective space and then using excision detects
the kernel of projective restriction in the reduced K-group of the sphere.
-/

@[expose] public section

noncomputable section

namespace TopComb.KTheory

open Examples Matrix Topology Set

section Quotient

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y} (f : C(Y, X)) (hf : IsQuotientMap f)
  (hB : ∀ y, y ∈ B ↔ f y ∈ A)
  (hident : ∀ y z, f y = f z → y = z ∨ y ∈ B)

include hf hident in
private theorem descend_trivial {ι κ : Type} [Fintype ι] [Fintype κ]
    (L : Triple X A ι κ) (h : (L.pull f fun y => (hB y).mp).IsTrivial) :
    L.IsTrivial := by
  obtain ⟨w, hw, hl, hr, he⟩ := h
  have hw' (y : Y) (hy : y ∈ B) : w y = L.v ⟨f y, (hB y).mp hy⟩ := he ⟨y, hy⟩
  let g : C(Y, Matrix κ ι ℂ) := ⟨w, hw⟩
  have hg : Function.FactorsThrough g f := by
    intro y z hyz
    rcases hident y z hyz with rfl | hy
    · rfl
    have hz := (hB z).mpr (hyz ▸ (hB y).mp hy)
    exact (hw' y hy).trans ((congrArg L.v (Subtype.ext hyz)).trans (hw' z hz).symm)
  let W := hf.lift g hg
  have hW (y : Y) : W (f y) = w y := DFunLike.congr_fun (hf.lift_comp g hg) y
  refine ⟨W, W.continuous, fun x => ?_, fun x => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := hf.surjective x
    rw [hW]
    exact hl y
  · obtain ⟨y, rfl⟩ := hf.surjective x
    rw [hW]
    exact hr y
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hf.surjective x
    exact (hW y).trans (hw' y ((hB y).mpr hx))

include hf hident in
/-- If all nontrivial fibers of a quotient lie in the relative subspace,
relative pullback is injective. -/
theorem KRel.pull_injective_of_quotient [NormalSpace X] [NormalSpace Y] (hA : IsClosed A) :
    Function.Injective (KRel.pull f fun y => (hB y).mp) := by
  have hc : IsClosed B := (show B = f ⁻¹' A from Set.ext hB).symm ▸ hA.preimage f.continuous
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, m, L, rfl⟩ := KRel.exists_eq_cls hA x
  rw [KRel.pull_cls, Triple.cls_eq_zero_iff hc] at hx
  obtain ⟨⟨⟨k, l⟩, E⟩, hE, hLE⟩ := hx
  have h1 : (L.sum (Triple.one X A (Fin k))).IsTrivial := by
    apply descend_trivial f hf hB hident
    refine (hLE.sum (Triple.isTrivial_complP E)).of_iso ?_
    exact (Triple.iso_sum_assoc _ _ _).trans
      ((Triple.Iso.refl _).sum (Triple.IsTrivial.iso_sum_complP hE))
  have h2 := Triple.cls_eq_zero_of_isTrivial h1
  rwa [Triple.cls_sum, Triple.cls_eq_zero_of_isTrivial Triple.isTrivial_one, add_zero] at h2

end Quotient

open TauCeti SphereDegree Hemispheres Metric

variable (n : ℕ)

theorem equator_odd (u : Sphere n) : equator n (-u) = -equator n u := by
  apply Subtype.ext
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [equatorVec_apply_last]
  · simp [equatorVec_apply_castSucc]

/-- The standard projective hyperplane inclusion. -/
def rpHyperplane : C(RP n, RP (n + 1)) :=
  oddProjectivization (equator n) (equator_odd n)

private theorem equator_inj : Function.Injective (equator n) := by
  intro u v h
  apply Subtype.ext
  ext i
  have := congrArg (fun x : Sphere (n + 1) => x.val i.castSucc) h
  simpa only [coe_equator, equatorVec_apply_castSucc] using this

theorem rpHyperplane_injective : Function.Injective (rpHyperplane n) := by
  intro x y
  obtain ⟨u, rfl⟩ := RealProjectiveSpace.mk_surjective n x
  obtain ⟨v, rfl⟩ := RealProjectiveSpace.mk_surjective n y
  rw [rpHyperplane, oddProjectivization_mk, oddProjectivization_mk,
    RealProjectiveSpace.mk_eq_mk_iff, RealProjectiveSpace.mk_eq_mk_iff,
    ← equator_odd]
  exact Or.imp (fun e => equator_inj n e) (fun e => equator_inj n e)

private theorem mem_hyperplane (u : Sphere (n + 1)) :
    RealProjectiveSpace.mk (n + 1) u ∈ range (rpHyperplane n) ↔
      u.val (Fin.last (n + 1)) = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨v, rfl⟩ := RealProjectiveSpace.mk_surjective n x
    rw [rpHyperplane, oddProjectivization_mk] at hx
    rcases (RealProjectiveSpace.mk_eq_mk_iff _ _ _).mp hx.symm with rfl | rfl <;>
      simp [equatorVec_apply_last]
  · intro hu
    let v : EuclideanSpace ℝ (Fin (n+1)) := WithLp.toLp 2 fun i => u.val i.castSucc
    have he : equatorVec v = u.val := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [equatorVec_apply_last, hu]
      · rw [equatorVec_apply_castSucc]
    have hv : v ∈ sphere 0 1 := by
      rw [mem_sphere_zero_iff_norm, ← norm_equatorVec, he, norm_eq_of_mem_sphere]
    refine ⟨RealProjectiveSpace.mk n ⟨v, hv⟩, ?_⟩
    rw [rpHyperplane, oddProjectivization_mk]
    exact congrArg (RealProjectiveSpace.mk _) (Subtype.ext he)

private theorem cap_contractible {j : ℕ} (i : Fin (j+1)) (b : Bool) :
    ContractibleSpace (cap i b) := by
  let D := closedBall (0 : Fin i → ℝ) 1
  let : ContractibleSpace D :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have hmem (x : D) : param i b x ∈ cap i b := by
    rw [← image_closed]
    exact ⟨x, x.property, rfl⟩
  let e : D ≃ₜ cap i b :=
    { toFun := fun x => ⟨param i b x, hmem x⟩
      invFun := fun y => ⟨Hemispheres.inv i b y, inv_mem i b y.property.2⟩
      left_inv := fun x => Subtype.ext (left i b x x.property)
      right_inv := fun y => Subtype.ext (right i b y.property)
      continuous_toFun := (param_cont i b).domRestrict.subtype_mk _
      continuous_invFun := ((inv_cont i b).comp continuous_subtype_val).subtype_mk _ }
  exact e.symm.contractibleSpace

private theorem last_hi {j : ℕ} (u : Sphere j) : hi (Fin.last j) u :=
  fun i h => False.elim ((Fin.le_last i).not_gt h)

private theorem cap_closed {j : ℕ} (b : Bool) : IsClosed (cap (Fin.last j) b) := by
  have hc : Continuous fun u : Sphere j => (flip b u).val (Fin.last j) :=
    (PiLp.continuous_apply _ _ _).comp (continuous_subtype_val.comp (flip_cont b))
  have he : cap (Fin.last j) b =
      {u : Sphere j | 0 ≤ (flip b u).val (Fin.last j)} :=
    Set.ext fun u => ⟨fun h => h.1, fun h => ⟨h, last_hi u⟩⟩
  rw [he]
  exact isClosed_le continuous_const hc

/-- A nonzero class disappearing on the projective hyperplane gives a
nonzero sphere class of rank zero at a point of the lower hemisphere. -/
theorem exists_reduced_sphere_class_of_rp_kernel
    {x : K (RP (n + 1))} (hne : x ≠ 0) (hx : pull (rpHyperplane n) x = 0) :
    ∃ (y : K (Sphere (n + 1))) (p : Sphere (n + 1)), y ≠ 0 ∧ K.rankAt p y = 0 := by
  let A := range (rpHyperplane n)
  have he := (rpHyperplane n).continuous.isClosedEmbedding (rpHyperplane_injective n)
  have hA : IsClosed A := he.isClosed_range
  let e : RP n ≃ₜ A := he.isEmbedding.toHomeomorph
  let t : C(A, RP n) := ⟨e.symm, e.symm.continuous⟩
  have ht : KRel.incl A = (rpHyperplane n).comp t :=
    ContinuousMap.ext fun z => (congrArg Subtype.val (e.apply_symm_apply z)).symm
  have hz : pull (KRel.incl A) x = 0 := by
    rw [ht, pull_comp, RingHom.comp_apply, hx, map_zero]
  obtain ⟨u, hu⟩ := KRel.exists_toK_eq hz
  have hu0 : u ≠ 0 := fun h => hne (hu.symm.trans (by rw [h, map_zero]))
  let i := Fin.last (n + 1)
  let B := cap i false
  let C' := cap i true
  have hB : IsClosed B := cap_closed false
  have hC : IsClosed C' := cap_closed true
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  let : CompactSpace C' := isCompact_iff_compactSpace.mp hC.isCompact
  let : ContractibleSpace C' := cap_contractible i true
  have hBC : B ∪ C' = univ := by
    apply eq_univ_of_forall
    intro z
    rcases le_total 0 (z.val i) with h | h
    · exact Or.inl ⟨h, last_hi z⟩
    · exact Or.inr ⟨neg_nonneg.mpr h, last_hi z⟩
  let q : C(B, RP (n + 1)) := ⟨fun z => RealProjectiveSpace.mk (n+1) z.val,
    (RealProjectiveSpace.isQuotientMap_mk _).continuous.comp continuous_subtype_val⟩
  have hq : IsQuotientMap q := by
    apply q.continuous.isClosedMap.isQuotientMap q.continuous
    intro z
    obtain ⟨v, rfl⟩ := RealProjectiveSpace.mk_surjective _ z
    rcases le_total 0 (v.val i) with h | h
    · exact ⟨⟨v, h, last_hi v⟩, rfl⟩
    · exact ⟨⟨-v, neg_nonneg.mpr h, last_hi (-v)⟩, RealProjectiveSpace.mk_neg _ v⟩
  have hb (z : B) : z ∈ (Subtype.val ⁻¹' C' : Set B) ↔ q z ∈ A := by
    change z.val ∈ C' ↔ RealProjectiveSpace.mk (n+1) z.val ∈ range (rpHyperplane n)
    rw [mem_hyperplane]
    have hl : 0 ≤ z.val.val i := z.property.1
    exact ⟨fun h => le_antisymm (neg_nonneg.mp h.1) hl,
      fun h => ⟨neg_nonneg.mpr (le_of_eq h), last_hi _⟩⟩
  have hi' (y z : B) (h : q y = q z) :
      y = z ∨ y ∈ (Subtype.val ⁻¹' C' : Set B) := by
    rcases (RealProjectiveSpace.mk_eq_mk_iff _ _ _).mp h with h | h
    · exact Or.inl (Subtype.ext h)
    · right
      change y.val ∈ C'
      rw [h]
      exact ⟨by simpa [Hemispheres.flip] using (show 0 ≤ z.val.val i from z.property.1), last_hi _⟩
  let r := KRel.pull q fun z => (hb z).mp
  have hr : r u ≠ 0 := fun h => hu0
    (KRel.pull_injective_of_quotient q hq hb hi' hA (h.trans (map_zero r).symm))
  let a := KRel.excision hB hC hBC
  let v := a.symm (r u)
  have hv : v ≠ 0 := by
    intro h
    exact hr ((a.apply_symm_apply _).symm.trans ((congrArg a h).trans (map_zero a)))
  let z : C' := ⟨Hemispheres.pole i true, pole_mem i true⟩
  refine ⟨KRel.toK v, KRel.incl C' z, fun h => hv
    (KRel.toK_injective_of_contractible hC (h.trans (map_zero _).symm)), ?_⟩
  rw [← K.rankAt_pull, KRel.pull_incl_toK, map_zero]

end TopComb.KTheory

namespace TopComb.Adams

open Examples KTheory

/-- The even-sphere divisibility obstruction is reduced to the existence
of nonzero reduced complex K-theory on the next odd sphere. -/
theorem OddGL.dvd_or_reduced_sphere_class {k a : ℕ} (M : OddGL ℂ (2 * k) a) :
    2 ^ k ∣ a ∨
    ∃ (y : K (Sphere (2 * k + 1))) (p : Sphere (2 * k + 1)), y ≠ 0 ∧ K.rankAt p y = 0 := by
  by_cases ha : 2 ^ k ∣ a
  · exact Or.inl ha
  obtain ⟨x, hx, hf⟩ := M.nonzero_class_killed_by_restriction ha
  exact Or.inr (exists_reduced_sphere_class_of_rp_kernel _ hx
    (hf (SphereDegree.equator _) (equator_odd _)))

end TopComb.Adams
