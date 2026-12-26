module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TopComb.Arrangement.Deligne.Groupoid
public import TopComb.Arrangement.Salvetti.Complex
public import TopComb.Arrangement.Salvetti.Sphere

/-!
# Simplicial arrangements of hyperplanes

Let `l i` be a finite family of linear forms on a vector space over an ordered field. The
arrangement of the hyperplanes `ker (l i)` is *simplicial* if every region is a simplicial cone,
that is, if every region is the set of the points at which some linearly independent forms of the
family have given signs. It is not required that the hyperplanes meet only in the origin.

## Main definitions

* `AffineArrangement.IsSimplicial l`: the arrangement is simplicial;
* `AffineArrangement.Region l`: the regions of the arrangement, with the metric `d C D` given by the
  number of forms that separate `C` and `D`.

## Main results

* `AffineArrangement.IsSimplicial.exists_walls`: the faces of a region `C` of a simplicial
  arrangement correspond to the sets of walls of `C`;
* `AffineArrangement.IsSimplicial.hasLocalJoins`: the regions of a simplicial arrangement have local
  joins in the sense of `Gallery.HasLocalJoins`. So the results on the category of positive
  galleries apply.
* `AffineArrangement.IsSimplicial.exists_isLeast_face`: for regions `C` and `G` there is a least
  face `A` of `C` such that the region opposite to `C` at `A` lies between `G` and `C`.

## References

* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
* A. Björner, P. Edelman, G. M. Ziegler, *Hyperplane arrangements with a lattice of regions*,
  Discrete Comput. Geom. 5 (1990), 263–288.
-/

@[expose] public section

open Module Set
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {l : ι → V →ₗ[K] K}

/-- **Simplicial arrangements.** The arrangement of the kernels of the linear forms `l i` is
simplicial if every region is a simplicial cone: for every point `x` on no hyperplane there is a
linearly independent subfamily `J` such that the region of `x` consists of all points at which the
forms `l j` for `j ∈ J` have the same signs as at `x`. For simplicial polytopes see
`TopComb.Polytope.IsSimplicial`. -/
def IsSimplicial (l : ι → V →ₗ[K] K) : Prop :=
  ∀ x : V, (∀ i, l i x ≠ 0) → ∃ J : Set ι, LinearIndepOn K l J ∧
    ∀ y, (∀ j ∈ J, SignType.sign (l j y) = SignType.sign (l j x)) →
      ∀ i, SignType.sign (l i y) = SignType.sign (l i x)

omit [LinearOrder K] in
/-- Linearly independent forms have dual vectors. -/
theorem exists_dual_vectors {J : Type*} [Finite J] {b : J → V →ₗ[K] K}
    (hb : LinearIndependent K b) (c : J → K) : ∃ v, ∀ j, b j v = c j := by
  classical
  have := Fintype.ofFinite J
  suffices h : LinearMap.range (LinearMap.pi b) = ⊤ by
    obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 h c
    exact ⟨v, fun j => congrFun hv j⟩
  by_contra h
  obtain ⟨g, hg, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  refine hg ?_
  have h1 : ∑ j, g (Pi.single j 1) • b j = 0 := by
    ext v
    have h2 : g (LinearMap.pi b v) = 0 := hle ⟨v, rfl⟩
    have h3 : LinearMap.pi b v = ∑ j, b j v • Pi.single (M := fun _ => K) j 1 := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h3, map_sum] at h2
    simpa [mul_comm] using h2
  have h3 := Fintype.linearIndependent_iff.1 hb _ h1
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
  simpa using h3 j

/-- A region of a simplicial arrangement and the linear forms: every form is, up to signs, a
combination of the walls with nonnegative coefficients. -/
theorem exists_nonneg_combination [IsStrictOrderedRing K] {J : Type*} [Fintype J]
    {b : J → V →ₗ[K] K} (hb : LinearIndependent K b) {f : V →ₗ[K] K}
    (hf : ∀ y, (∀ j, 0 < b j y) → 0 < f y) :
    ∃ c : J → K, (∀ j, 0 ≤ c j) ∧ ∀ y, f y = ∑ j, c j * b j y := by
  classical
  obtain ⟨x, hx⟩ := exists_dual_vectors hb fun _ => 1
  choose e he using fun j => exists_dual_vectors hb (Pi.single j 1)
  have hx0 : 0 < f x := hf x fun j => by simp [hx]
  -- `f` vanishes where all the walls vanish
  have hker : ∀ v, (∀ j, b j v = 0) → f v = 0 := by
    intro v hv
    by_contra h
    have h1 := hf (x - (f x / f v) • v) fun j => by simp [hx, hv]
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h, sub_self] at h1
    exact h1.false
  refine ⟨fun j => f (e j), fun j => ?_, fun y => ?_⟩
  · by_contra! h
    have h1 := hf (x + (f x / -f (e j)) • e j) fun k => by
      have h2 : 0 < f x / -f (e j) := div_pos hx0 (neg_pos.2 h)
      rw [map_add, map_smul, hx, he, smul_eq_mul]
      by_cases hk : k = j
      · subst hk
        simp only [Pi.single_eq_same, mul_one]
        linarith
      · simp [hk]
    rw [map_add, map_smul, smul_eq_mul, div_neg, neg_mul, div_mul_cancel₀ _ h.ne,
      add_neg_cancel] at h1
    exact h1.false
  · have h1 := hker (y - ∑ j, b j y • e j) fun k => by
      simp [he, Pi.single_apply]
    rw [map_sub, map_sum, sub_eq_zero] at h1
    simpa [mul_comm] using h1

/-! ### Regions -/

/-- The regions of a central arrangement: the faces on no hyperplane. -/
structure Region (l : ι → V →ₗ[K] K) where
  /-- The region as a face. -/
  face : Face (centralForms l)
  /-- No form vanishes on the region. -/
  ne_zero : ∀ i, face.signs i ≠ 0

namespace Region

variable {B C D E F G : Region l}

/-- The signs of the forms on a region. -/
abbrev signs (C : Region l) : ι → SignType := C.face.signs

@[ext] theorem ext (h : ∀ i, C.signs i = D.signs i) : C = D := by
  cases C
  cases D
  congr
  exact Face.ext (funext h)

instance [Finite ι] : Finite (Region l) :=
  Finite.of_injective Region.face fun C D h => ext fun i => by rw [signs, h]

private theorem sign_aux : ∀ a b c : SignType, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → b ≠ c → a = c := by
  rintro (_ | _ | _) (_ | _ | _) (_ | _ | _) <;> decide

theorem neg_signType_ne_zero : ∀ a : SignType, a ≠ 0 → -a ≠ 0 := by decide

private theorem or_neg_aux : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → b = a ∨ b = -a := by
  rintro (_ | _ | _) (_ | _ | _) <;> decide

/-- The number of the forms that separate two regions. -/
noncomputable instance [Finite ι] : Gallery.GalleryMetric (Region l) where
  d C D := {i | C.signs i ≠ D.signs i}.ncard
  d_self C := by simp
  eq_of_d_eq_zero {C D} h := by
    rw [Set.ncard_eq_zero (Set.toFinite _)] at h
    exact ext fun i => by_contra fun hi => (h.subset hi : i ∈ (∅ : Set ι))
  d_comm C D := by simp only [ne_comm]
  d_triangle C D E := by
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    intro i hi
    by_contra h
    rw [mem_union, not_or] at h
    exact hi ((not_not.1 h.1).trans (not_not.1 h.2))

theorem d_def [Finite ι] : Gallery.d C D = {i | C.signs i ≠ D.signs i}.ncard := rfl

/-- A region `E` lies between `C` and `D` if and only if no form separates it from both. -/
theorem btw_iff [Finite ι] :
    Gallery.Btw C E D ↔ ∀ i, E.signs i = C.signs i ∨ E.signs i = D.signs i := by
  have h1 := Set.ncard_union_add_ncard_inter {i | C.signs i ≠ E.signs i} {i | E.signs i ≠ D.signs i}
    (Set.toFinite _) (Set.toFinite _)
  have h2 : {i | C.signs i ≠ D.signs i} =
      ({i | C.signs i ≠ E.signs i} ∪ {i | E.signs i ≠ D.signs i}) \
        ({i | C.signs i ≠ E.signs i} ∩ {i | E.signs i ≠ D.signs i}) := by
    ext i
    have h3 := sign_aux _ _ _ (C.ne_zero i) (E.ne_zero i) (D.ne_zero i)
    simp only [mem_ofPred_eq, mem_sdiff, mem_union, mem_inter_iff]
    by_cases a1 : C.signs i = E.signs i <;> by_cases a2 : E.signs i = D.signs i <;> simp_all
  have h4 := Set.ncard_sdiff_add_ncard_of_subset (s := {i | C.signs i ≠ E.signs i} ∩
    {i | E.signs i ≠ D.signs i}) (inter_subset_left.trans subset_union_left) (Set.toFinite
      ({i | C.signs i ≠ E.signs i} ∪ {i | E.signs i ≠ D.signs i}))
  rw [← h2] at h4
  rw [Gallery.Btw, d_def, d_def, d_def]
  constructor
  · intro h i
    have h5 : ({i | C.signs i ≠ E.signs i} ∩ {i | E.signs i ≠ D.signs i}).ncard = 0 := by omega
    rw [Set.ncard_eq_zero (Set.toFinite _)] at h5
    by_contra! h6
    exact (h5.subset ⟨h6.1.symm, h6.2⟩ : i ∈ (∅ : Set ι))
  · intro h
    have h5 : ({i | C.signs i ≠ E.signs i} ∩ {i | E.signs i ≠ D.signs i}) = ∅ := by
      ext i
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun h6 => (h i).resolve_left (Ne.symm h6)
    rw [h5, Set.ncard_empty] at h1 h4
    omega

variable [IsStrictOrderedRing K]

/-- The opposite face. -/
def _root_.TopComb.AffineArrangement.Face.opp (A : Face (centralForms l)) :
    Face (centralForms l) where
  signs := -A.signs
  mem := by
    obtain ⟨x, hx⟩ := A.mem
    refine ⟨-x, funext fun i => ?_⟩
    have h := congrFun hx i
    simp only [signVector, LinearMap.coe_toAffineMap, map_neg, Pi.neg_apply] at h ⊢
    rw [Left.sign_neg, h]

/-- The opposite region. -/
protected def opp (C : Region l) : Region l :=
  ⟨C.face.opp, fun i => neg_signType_ne_zero _ (C.ne_zero i)⟩

@[simp] theorem signs_opp (C : Region l) (i : ι) : C.opp.signs i = -C.signs i := rfl

noncomputable instance [Finite ι] : Gallery.HasAntipode (Region l) where
  opp := Region.opp
  d_opp C D := by simp [d_def, neg_inj]
  btw_opp C D := by
    rw [btw_iff]
    intro i
    exact or_neg_aux _ _ (C.ne_zero i) (D.ne_zero i)

theorem opp_eq [Finite ι] (C : Region l) : Gallery.opp C = C.opp := rfl

/-- The region that one reaches from the face `A` by a small step in the direction of `C`. -/
def ofFace [Finite ι] (A : Face (centralForms l)) (C : Region l) : Region l where
  face := ⟨A.signs ∘ₛ C.signs, comp_mem_faces A.mem C.face.mem⟩
  ne_zero i h := C.ne_zero i (SignVector.comp_eq_zero_iff.1 h).2

theorem signs_ofFace [Finite ι] (A : Face (centralForms l)) (C : Region l) (i : ι) :
    (ofFace A C).signs i = if A.signs i = 0 then C.signs i else A.signs i := rfl

theorem le_ofFace [Finite ι] (A : Face (centralForms l)) (C : Region l) :
    A ≤ (ofFace A C).face := SignVector.conforms_comp _ _

end Region

/-! ### The walls of a region -/

variable [IsStrictOrderedRing K] [Finite ι]

omit [LinearOrder K] [IsStrictOrderedRing K] [Finite ι] in
/-- The forms that vanish on the intersection of the hyperplanes of the set `T`. -/
def vanishSet (l : ι → V →ₗ[K] K) (T : Set ι) : Set ι :=
  {i | ∀ y, (∀ j ∈ T, l j y = 0) → l i y = 0}

omit [LinearOrder K] [IsStrictOrderedRing K] [Finite ι] in
theorem vanishSet_mono {S T : Set ι} (h : S ⊆ T) : vanishSet l S ⊆ vanishSet l T :=
  fun _ hi y hy => hi y fun j hj => hy j (h hj)

omit [LinearOrder K] [IsStrictOrderedRing K] [Finite ι] in
theorem subset_vanishSet (T : Set ι) : T ⊆ vanishSet l T := fun _ hi _ hy => hy _ hi

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem coe_sign_mul_self {a : SignType} (h : a ≠ 0) : (a : K) * (a : K) = 1 := by
  rcases SignType.trichotomy a with rfl | rfl | rfl
  · simp
  · exact absurd rfl h
  · simp

/-- **The faces of a region of a simplicial arrangement.** Every region `C` has a set `J` of walls
such that: for each `T ⊆ J` some face of `C` is contained in exactly the hyperplanes that contain
the intersection of the walls in `T`; if a point lies on the same side of the walls in `T` as `C`,
then it lies on the same side of all these hyperplanes; every face of `C` is given by the set of the
walls that contain it; and all forms vanish on the intersection of the walls. -/
theorem IsSimplicial.exists_walls (h : IsSimplicial l) (C : Region l) : ∃ J : Set ι,
    (∀ T ⊆ J, ∃ A : Face (centralForms l), A ≤ C.face ∧
      ∀ i, A.signs i = 0 ↔ i ∈ vanishSet l T) ∧
    (∀ T ⊆ J, ∀ i ∈ vanishSet l T, ∀ y, (∀ j ∈ T, SignType.sign (l j y) = C.signs j) →
      SignType.sign (l i y) = C.signs i) ∧
    (∀ A : Face (centralForms l), A ≤ C.face → ∀ i,
      A.signs i = 0 ↔ i ∈ vanishSet l {j | j ∈ J ∧ A.signs j = 0}) ∧
    ∀ i, i ∈ vanishSet l J := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨x, hx⟩ := C.face.mem
  have hx' : ∀ i, SignType.sign (l i x) = C.signs i := fun i => congrFun hx i
  obtain ⟨J, hJ, hJ'⟩ := h x fun i h0 => C.ne_zero i ((hx' i).symm.trans (by rw [h0, sign_zero]))
  let s : ι → K := fun i => (C.signs i : K)
  have hs : ∀ i, s i * s i = 1 := fun i => coe_sign_mul_self (C.ne_zero i)
  have hs0 : ∀ i, s i ≠ 0 := fun i h0 => by simpa [h0] using hs i
  have hpos : ∀ i y, SignType.sign (l i y) = C.signs i ↔ 0 < s i * l i y := fun i y =>
    sign_eq_iff_pos_mul (C.ne_zero i)
  have hb : LinearIndependent K fun j : J => s j • l j :=
    hJ.units_smul fun j => Units.mk0 (s j) (hs0 j)
  have hc : ∀ i, ∃ c : J → K, (∀ j, 0 ≤ c j) ∧ ∀ y, s i * l i y = ∑ j, c j * (s j * l j y) := by
    intro i
    refine exists_nonneg_combination hb (f := s i • l i) fun y hy => (hpos i y).1 ?_
    rw [← hx']
    exact hJ' y (fun j hj => by rw [hx', hpos]; exact hy ⟨j, hj⟩) i
  choose c hc0 hc using hc
  have hzero : ∀ i y, l i y = 0 ↔ s i * l i y = 0 := fun i y => by simp [hs0]
  -- the forms that vanish on the intersection of some walls
  have hvan : ∀ T ⊆ J, ∀ i, i ∈ vanishSet l T ↔ ∀ j : J, (j : ι) ∉ T → c i j = 0 := by
    intro T hT i
    constructor
    · intro hi j hj
      obtain ⟨e, he⟩ := exists_dual_vectors hb (Pi.single j 1)
      have h1 := (hzero i e).1 (hi e fun k hk => (hzero k e).2 (by
        have h2 := he ⟨k, hT hk⟩
        rw [Pi.single_eq_of_ne (by rintro rfl; exact hj hk)] at h2
        exact h2))
      rw [hc, Finset.sum_eq_single j (fun k _ hk => by
        have h2 := he k
        rw [Pi.single_eq_of_ne hk] at h2
        change s k * l k e = 0 at h2
        rw [h2, mul_zero]) (by simp)] at h1
      have h2 := he j
      rw [Pi.single_eq_same] at h2
      change s j * l j e = 1 at h2
      rwa [h2, mul_one] at h1
    · intro hi y hy
      rw [hzero, hc]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : (j : ι) ∈ T
      · rw [hy j hj, mul_zero, mul_zero]
      · rw [hi j hj, zero_mul]
  have hex : ∀ i, ∃ j, c i j ≠ 0 := by
    intro i
    by_contra! h0
    have h1 := (hpos i x).1 (hx' i)
    rw [hc] at h1
    simp [h0] at h1
  refine ⟨J, fun T hT => ?_, fun T hT i hi y hy => ?_, fun A hA i => ?_, fun i => ?_⟩
  · obtain ⟨y, hy⟩ := exists_dual_vectors hb fun j => if (j : ι) ∈ T then 0 else 1
    have hy1 : ∀ i, s i * l i y = ∑ j : J, if (j : ι) ∈ T then 0 else c i j := fun i => by
      rw [hc]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : s j * l j y = if (j : ι) ∈ T then 0 else 1 := hy j
      rw [h2]
      split_ifs <;> simp
    have hnn : ∀ i, ∀ j ∈ (Finset.univ : Finset J), 0 ≤ if (j : ι) ∈ T then 0 else c i j := by
      intro i j _
      split_ifs
      exacts [le_rfl, hc0 i j]
    have h3 : ∀ i, l i y = 0 ↔ i ∈ vanishSet l T := by
      intro i
      rw [hzero, hy1, Finset.sum_eq_zero_iff_of_nonneg (hnn i), hvan T hT]
      refine forall_congr' fun j => ?_
      by_cases hj : (j : ι) ∈ T <;> simp [hj]
    refine ⟨faceOf (centralForms l) y, fun i hi => ?_, fun i => ?_⟩
    · have h4 : l i y ≠ 0 := fun h0 => hi (by simp [signVector, h0])
      refine (hpos i y).2 (lt_of_le_of_ne ?_ (Ne.symm fun h5 => h4 ((hzero i y).2 h5)))
      rw [hy1]
      exact Finset.sum_nonneg (hnn i)
    · rw [← h3, signs_faceOf]
      exact sign_eq_zero_iff
  · rw [hpos, hc]
    have h1 := (hvan T hT i).1 hi
    obtain ⟨j, hj⟩ := hex i
    refine Finset.sum_pos' (fun k _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · by_cases hk : (k : ι) ∈ T
      · exact mul_nonneg (hc0 i k) ((hpos k y).1 (hy k hk)).le
      · rw [h1 k hk, zero_mul]
    · have hjT : (j : ι) ∈ T := by_contra fun h2 => hj (h1 j h2)
      exact mul_pos (lt_of_le_of_ne (hc0 i j) hj.symm) ((hpos j y).1 (hy j hjT))
  · obtain ⟨y, hy⟩ := A.mem
    have hy' : ∀ i, SignType.sign (l i y) = A.signs i := fun i => congrFun hy i
    have h0 : ∀ i, A.signs i = 0 ↔ l i y = 0 := fun i => by rw [← hy', sign_eq_zero_iff]
    have hnn : ∀ i, 0 ≤ s i * l i y := by
      intro i
      by_cases hi : A.signs i = 0
      · rw [(h0 i).1 hi, mul_zero]
      · exact ((hpos i y).1 ((hy' i).trans (hA i hi))).le
    rw [hvan _ (Set.sep_subset _ _), h0, hzero, hc, Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => mul_nonneg (hc0 i j) (hnn j)]
    refine forall_congr' fun j => ?_
    simp only [Finset.mem_univ, true_imp_iff, mul_eq_zero, mem_ofPred_eq, not_and, j.2, h0]
    constructor
    · rintro (h1 | h1) h2
      · exact h1
      · exact absurd ((hzero _ _).2 (mul_eq_zero.2 h1)) h2
    · intro h1
      by_cases h2 : l j y = 0
      · exact .inr (.inr h2)
      · exact .inl (h1 h2)
  · rw [hvan J subset_rfl]
    exact fun j hj => absurd j.2 hj

namespace Region

variable {C D E F G : Region l}

/-- The region opposite to `C` at the face `A` of `C`: the form `l i` has the sign of `C` if it does
not vanish on `A`, and the opposite sign if it vanishes on `A`. -/
noncomputable def oppAt (A : Face (centralForms l)) (C : Region l) : Region l := ofFace A C.opp

theorem signs_oppAt (A : Face (centralForms l)) (C : Region l) (i : ι) :
    (oppAt A C).signs i = if A.signs i = 0 then -C.signs i else A.signs i := rfl

theorem signs_oppAt_eq_iff {A : Face (centralForms l)} (hA : A ≤ C.face) (i : ι) :
    (oppAt A C).signs i = C.signs i ↔ A.signs i ≠ 0 := by
  have h : ∀ a : SignType, a ≠ 0 → -a ≠ a := by decide
  rw [signs_oppAt]
  split_ifs with hi
  · simp [hi, h _ (C.ne_zero i)]
  · simp only [hA i hi, ne_eq, true_iff]
    exact C.ne_zero i

/-- The region opposite to `C` at the face `A` lies between `G` and `C` if and only if all forms
that vanish on `A` separate `G` and `C`. -/
theorem btw_oppAt_iff {A : Face (centralForms l)} (hA : A ≤ C.face) :
    Gallery.Btw G (oppAt A C) C ↔ ∀ i, A.signs i = 0 → G.signs i ≠ C.signs i := by
  rw [btw_iff]
  refine forall_congr' fun i => ?_
  have h := signs_oppAt_eq_iff hA i
  by_cases hi : A.signs i = 0
  · have h1 : (oppAt A C).signs i ≠ C.signs i := fun h2 => h.1 h2 hi
    have h2 : (oppAt A C).signs i = -C.signs i := by rw [signs_oppAt, ite_eq_left hi]
    simp only [h1, or_false, hi, true_imp_iff]
    rcases or_neg_aux _ _ (C.ne_zero i) (G.ne_zero i) with h3 | h3
    · exact ⟨fun h4 => absurd (h4.trans h3) h1, fun h4 => absurd h3 h4⟩
    · exact ⟨fun h4 h5 => h1 (h4.trans h5), fun _ => h2.trans h3.symm⟩
  · simp [hi, h.2 hi]

end Region

open Region

/-- The walls of a region, in terms of regions: every region `C` has a set `J` of walls such that
each `T ⊆ J` gives a face of `C`, every face of `C` arises in this way, and a region that lies on
the same side, or on the other side, of the walls in `T` lies on the same side, or on the other
side, of all hyperplanes that contain the intersection of these walls. -/
theorem IsSimplicial.exists_walls_region (h : IsSimplicial l) (C : Region l) : ∃ J : Set ι,
    (∀ T ⊆ J, ∃ A : Face (centralForms l), A ≤ C.face ∧
      ∀ i, A.signs i = 0 ↔ i ∈ vanishSet l T) ∧
    (∀ T ⊆ J, ∀ i ∈ vanishSet l T, ∀ G : Region l, (∀ j ∈ T, G.signs j = C.signs j) →
      G.signs i = C.signs i) ∧
    (∀ T ⊆ J, ∀ i ∈ vanishSet l T, ∀ G : Region l, (∀ j ∈ T, G.signs j ≠ C.signs j) →
      G.signs i ≠ C.signs i) ∧
    (∀ A : Face (centralForms l), A ≤ C.face → ∀ i,
      A.signs i = 0 ↔ i ∈ vanishSet l {j | j ∈ J ∧ A.signs j = 0}) ∧
    ∀ G : Region l, G ≠ C → ∃ j ∈ J, G.signs j ≠ C.signs j := by
  obtain ⟨J, h1, h2, h3, h4⟩ := h.exists_walls C
  have h5 : ∀ T ⊆ J, ∀ i ∈ vanishSet l T, ∀ G : Region l, (∀ j ∈ T, G.signs j = C.signs j) →
      G.signs i = C.signs i := by
    intro T hT i hi G hG
    obtain ⟨y, hy⟩ := G.face.mem
    have hy' : ∀ i, SignType.sign (l i y) = G.signs i := fun i => congrFun hy i
    exact (hy' i).symm.trans (h2 T hT i hi y fun j hj => (hy' j).trans (hG j hj))
  refine ⟨J, h1, h5, fun T hT i hi G hG h6 => ?_, h3, fun G hG => ?_⟩
  · have h7 := h5 T hT i hi G.opp fun j hj => by
      rw [signs_opp]
      rcases or_neg_aux _ _ (G.ne_zero j) (C.ne_zero j) with h8 | h8
      · exact absurd h8.symm (hG j hj)
      · exact h8.symm
    have h8 : ∀ a : SignType, a ≠ 0 → -a ≠ a := by decide
    exact h8 _ (G.ne_zero i) (h7.trans h6.symm)
  · by_contra! h6
    exact hG (Region.ext fun i => h5 J subset_rfl i (h4 i) G h6)

/-- **Least faces.** For regions `C` and `G` of a simplicial arrangement there is a least face `A`
of `C` among the faces such that the region opposite to `C` at `A` lies between `G` and `C`. If
`G ≠ C`, then `A` is a proper face. -/
theorem IsSimplicial.exists_isLeast_face (h : IsSimplicial l) (C G : Region l) :
    ∃ A₀ : Face (centralForms l), IsLeast {A | A ≤ C.face ∧ Gallery.Btw G (oppAt A C) C} A₀ ∧
      (G ≠ C → A₀ ≠ C.face) := by
  obtain ⟨J, h1, h2, h2', h3, h4⟩ := h.exists_walls_region C
  let T := {j | j ∈ J ∧ G.signs j ≠ C.signs j}
  have hT : T ⊆ J := Set.sep_subset _ _
  obtain ⟨A₀, hA, hA₀⟩ := h1 T hT
  refine ⟨A₀, ⟨⟨hA, (btw_oppAt_iff hA).2 fun i hi => ?_⟩, fun A hA' i hi => ?_⟩, fun hne he => ?_⟩
  · exact h2' T hT i ((hA₀ i).1 hi) G fun j hj => hj.2
  · have h5 : A.signs i ≠ 0 := by
      refine fun h6 => hi ((hA₀ i).2 (vanishSet_mono ?_ ((h3 A hA'.1 i).1 h6)))
      exact fun j hj => ⟨hj.1, (btw_oppAt_iff hA'.1).1 hA'.2 j hj.2⟩
    rw [hA i hi, hA'.1 i h5]
  · obtain ⟨j, hj, hj'⟩ := h4 G hne
    exact C.ne_zero j (he ▸ (hA₀ j).2 (subset_vanishSet T ⟨hj, hj'⟩))

/-- **The regions of a simplicial arrangement have local joins.** If `X` and `Y` are adjacent to
`F`, then the region opposite to `F` at the intersection of `F` with the hyperplanes between `F` and
`X` and between `F` and `Y` is a local join. This is the local part of the theorem of A. Björner,
P. Edelman and G. M. Ziegler that the regions of a simplicial arrangement form a lattice. -/
theorem IsSimplicial.hasLocalJoins (h : IsSimplicial l) : Gallery.HasLocalJoins (Region l) where
  exists_join {F Z X Y} hX hY hZX hZY := by
    obtain ⟨J, h1, h2, h2', h3, h4⟩ := h.exists_walls_region F
    -- the walls between `F` and an adjacent region `X` determine the forms that separate them
    have key : ∀ {X : Region l}, Gallery.Adj X F → ∀ i, X.signs i ≠ F.signs i →
        i ∈ vanishSet l {j | j ∈ J ∧ X.signs j ≠ F.signs j} := by
      intro X hX i hi
      let T := {j | j ∈ J ∧ X.signs j ≠ F.signs j}
      have hT : T ⊆ J := Set.sep_subset _ _
      obtain ⟨A, hA, hA'⟩ := h1 T hT
      have h5 := hX.2 _ ((btw_oppAt_iff (G := X) hA).2 fun i hi =>
        h2' T hT i ((hA' i).1 hi) X fun j hj => hj.2)
      obtain ⟨j, hj, hj'⟩ := h4 X hX.1
      have h6 : oppAt A F ≠ F := fun h6 => (signs_oppAt_eq_iff hA j).1 (by rw [h6])
        ((hA' j).2 (subset_vanishSet T ⟨hj, hj'⟩))
      rw [← h5.resolve_right h6, ne_eq, signs_oppAt_eq_iff hA, not_not] at hi
      exact (hA' i).1 hi
    let T := {j | j ∈ J ∧ (X.signs j ≠ F.signs j ∨ Y.signs j ≠ F.signs j)}
    have hT : T ⊆ J := Set.sep_subset _ _
    obtain ⟨A, hA, hA'⟩ := h1 T hT
    have hside : ∀ {X : Region l}, (∀ i, X.signs i ≠ F.signs i → i ∈ vanishSet l T) →
        Gallery.Btw (oppAt A F) X F := by
      intro X hX
      refine btw_iff.2 fun i => or_iff_not_imp_right.2 fun hi => ?_
      rw [signs_oppAt, ite_eq_left ((hA' i).2 (hX i hi))]
      exact (or_neg_aux _ _ (F.ne_zero i) (X.ne_zero i)).resolve_left hi
    refine ⟨oppAt A F, (btw_oppAt_iff hA).2 fun i hi => ?_, hside fun i hi => ?_,
      hside fun i hi => ?_, fun W hW hW' => btw_iff.2 fun i => ?_⟩
    · refine h2' T hT i ((hA' i).1 hi) Z fun j hj => ?_
      rcases hj.2 with h5 | h5
      · rw [← (btw_iff.1 hZX j).resolve_right h5]
        exact h5
      · rw [← (btw_iff.1 hZY j).resolve_right h5]
        exact h5
    · refine vanishSet_mono (T := T) ?_ (key hX i hi)
      exact fun j hj => ⟨hj.1, .inl hj.2⟩
    · refine vanishSet_mono (T := T) ?_ (key hY i hi)
      exact fun j hj => ⟨hj.1, .inr hj.2⟩
    · by_cases hi : A.signs i = 0
      · refine .inr (h2 T hT i ((hA' i).1 hi) W fun j hj => ?_).symm
        rcases hj.2 with h5 | h5
        · exact ((btw_iff.1 hW j).resolve_left (Ne.symm h5)).symm
        · exact ((btw_iff.1 hW' j).resolve_left (Ne.symm h5)).symm
      · exact .inl ((signs_oppAt_eq_iff hA i).2 hi).symm

end TopComb.AffineArrangement
