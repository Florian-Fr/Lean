module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Squarefree Koszul strands of a restriction diagram

Work over a field of characteristic two, so that the alternating signs are all equal to one.
For a given exponent vector, let S be its support and R the set of coordinates with exponent at
least two. The exterior slots are subsets I of S. After reindexing by their complements
T = S \ I, the coefficients are V(T ∪ R). The ordinary restriction differential removes
one coordinate from T on input. Repeated coordinates yield a contracting homotopy.

We use full products of coefficients and submodules supported on individual subset cardinalities.
This also describes the finite Čech cochain groups of a restriction diagram.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Leray.ShatterKoszul

universe u v w

/-- A covariant diagram on the inclusion poset of finite subsets, with linear maps. -/
structure RestrictionDiagram (ι : Type u) (K : Type v) [Field K] where
  /-- The vector space at an index set. -/
  V : Finset ι → ModuleCat.{w} K
  /-- The map for an inclusion of index sets. -/
  res : ∀ {A B : Finset ι}, A ⊆ B → V A →ₗ[K] V B
  res_id : ∀ A, res (Subset.refl A) = LinearMap.id
  res_comp : ∀ {A B C : Finset ι} (h : A ⊆ B) (h' : B ⊆ C),
    (res h').comp (res h) = res (h.trans h')

namespace RestrictionDiagram

variable {ι : Type u} [DecidableEq ι] {K : Type v} [Field K]
  (V : RestrictionDiagram.{u,v,w} ι K)

omit [DecidableEq ι] in
theorem res_refl_apply (A : Finset ι) (x : V.V A) :
    V.res (Subset.refl A) x = x := by rw [V.res_id]; rfl

omit [DecidableEq ι] in
theorem res_comp_apply {A B C : Finset ι} (h : A ⊆ B) (h' : B ⊆ C) (x : V.V A) :
    V.res h' (V.res h x) = V.res (h.trans h') x :=
  DFunLike.congr_fun (V.res_comp h h') x

/-- Full cochain coordinates with fixed repeated-variable set R. -/
def Cube (R : Finset ι) := ∀ T : Finset ι, V.V (T ∪ R)

instance (R : Finset ι) : AddCommGroup (V.Cube R) :=
  inferInstanceAs (AddCommGroup (∀ T : Finset ι, V.V (T ∪ R)))

instance (R : Finset ι) : Module K (V.Cube R) :=
  inferInstanceAs (Module K (∀ T : Finset ι, V.V (T ∪ R)))

theorem union_subset_of_subset {R A B : Finset ι} (h : A ⊆ B) :
    A ∪ R ⊆ B ∪ R := union_subset_union h (Subset.refl R)

/-- The evaluation at one source subset, followed by restriction to a fixed target. -/
def component {R : Finset ι} (x : V.Cube R) (A B : Finset ι) (h : A ∪ R ⊆ B ∪ R) :
    V.V (B ∪ R) := V.res h (x A)

theorem component_congr {R : Finset ι} (x : V.Cube R) {A A' B : Finset ι}
    (h : A ∪ R ⊆ B ∪ R) (h' : A' ∪ R ⊆ B ∪ R) (e : A = A') :
    V.component x A B h = V.component x A' B h' := by
  subst A'
  rfl

theorem component_self {R : Finset ι} (x : V.Cube R) (A : Finset ι) :
    V.component x A A (Subset.refl _) = x A := V.res_refl_apply _ _

/-- The usual Čech restriction differential, equivalently the coordinate Koszul differential
after reindexing by complements of exterior slots in characteristic two. -/
def cubeD (R : Finset ι) : V.Cube R →ₗ[K] V.Cube R where
  toFun x T := ∑ i ∈ T, V.res (union_subset_of_subset (erase_subset i T)) (x (T.erase i))
  map_add' x y := by
    funext T
    change (∑ i ∈ T, V.res _ (x (T.erase i) + y (T.erase i))) =
      (∑ i ∈ T, V.res _ (x (T.erase i))) + ∑ i ∈ T, V.res _ (y (T.erase i))
    simp_rw [map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext T
    change (∑ i ∈ T, V.res _ (c • x (T.erase i))) = c • ∑ i ∈ T, V.res _ (x (T.erase i))
    simp_rw [map_smul, Finset.smul_sum]

theorem cubeD_apply {R : Finset ι} (x : V.Cube R) (T : Finset ι) :
    V.cubeD R x T = ∑ i ∈ T, V.res (union_subset_of_subset (erase_subset i T)) (x (T.erase i)) :=
  rfl

section CharTwo

variable [CharP K 2]

private theorem add_self_zero {M : Type*} [AddCommGroup M] [Module K M] (x : M) :
    x + x = 0 := by
  rw [← two_smul K x, show (2 : K) = 0 from CharP.cast_eq_zero K 2, zero_smul]

/-- The square of the strand differential is zero: the ordered pairs of distinct deletions
are paired by their transposition. -/
theorem cubeD_cubeD {R : Finset ι} (x : V.Cube R) : V.cubeD R (V.cubeD R x) = 0 := by
  funext T
  rw [V.cubeD_apply]
  simp_rw [V.cubeD_apply, map_sum, V.res_comp_apply]
  change ∑ i ∈ T, ∑ j ∈ T.erase i,
    V.component x ((T.erase i).erase j) T _ = 0
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun z _ => ⟨z.2, z.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    let hdel (i j : ι) : (T.erase i).erase j ∪ R ⊆ T ∪ R :=
      union_subset_of_subset ((erase_subset j (T.erase i)).trans (erase_subset i T))
    have he : V.component x ((T.erase i).erase j) T (hdel i j) =
        V.component x ((T.erase j).erase i) T (hdel j i) :=
      V.component_congr x _ _ (by ext a; simp [Finset.mem_erase]; tauto)
    dsimp only
    rw [he, add_self_zero (K := K)]
  · rintro ⟨i,j⟩ hij _
    have hne : j ≠ i := (mem_erase.mp (mem_sigma.mp hij).2).1
    exact fun h => hne (congrArg Sigma.fst h)
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_sigma.mp hij
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact mem_sigma.mpr ⟨hj, mem_erase.mpr ⟨hne.symm, hi⟩⟩
  · rintro ⟨i,j⟩ hij
    rfl


/-- Insertion of a coordinate already in R does not change the coefficient set. -/
theorem insert_union_subset {R T : Finset ι} {r : ι} (hr : r ∈ R) :
    insert r T ∪ R ⊆ T ∪ R := by
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · rcases mem_insert.mp ha with rfl | ha
    · exact mem_union_right _ hr
    · exact mem_union_left _ ha
  · exact mem_union_right _ ha

/-- The contraction along a repeated coordinate. Its nonzero map is the restriction
along an equality of coefficient sets. -/
def cubeH (R : Finset ι) {r : ι} (hr : r ∈ R) : V.Cube R →ₗ[K] V.Cube R where
  toFun x T := if r ∈ T then 0 else V.res (insert_union_subset hr) (x (insert r T))
  map_add' x y := by
    funext T
    change (if r ∈ T then 0 else V.res _ (x (insert r T) + y (insert r T))) =
      (if r ∈ T then 0 else V.res _ (x (insert r T))) +
        (if r ∈ T then 0 else V.res _ (y (insert r T)))
    split_ifs <;> simp [map_add]
  map_smul' c x := by
    funext T
    change (if r ∈ T then 0 else V.res _ (c • x (insert r T))) =
      c • (if r ∈ T then 0 else V.res _ (x (insert r T)))
    split_ifs <;> simp

omit [CharP K 2] in
theorem cubeH_apply {R : Finset ι} {r : ι} (hr : r ∈ R) (x : V.Cube R) (T : Finset ι) :
    V.cubeH R hr x T = if r ∈ T then 0 else V.res (insert_union_subset hr) (x (insert r T)) :=
  rfl

/-- The coordinate contraction gives the cochain homotopy to zero. -/
theorem cubeD_cubeH_add_cubeH_cubeD {R : Finset ι} {r : ι} (hr : r ∈ R)
    (x : V.Cube R) : V.cubeD R (V.cubeH R hr x) + V.cubeH R hr (V.cubeD R x) = x := by
  funext T
  change V.cubeD R (V.cubeH R hr x) T + V.cubeH R hr (V.cubeD R x) T = x T
  rw [V.cubeH_apply, V.cubeD_apply]
  by_cases hT : r ∈ T
  · rw [ite_eq_left hT, add_zero, Finset.sum_eq_single r]
    · rw [V.cubeH_apply, ite_eq_right (notMem_erase _ _), V.res_comp_apply]
      change V.component x (insert r (T.erase r)) T _ = x T
      exact (V.component_congr x _ (Subset.refl _) (insert_erase hT)).trans (V.component_self x T)
    · intro i hi hir
      rw [V.cubeH_apply, ite_eq_left (mem_erase.mpr ⟨hir.symm, hT⟩), map_zero]
    · exact fun h => (h hT).elim
  · rw [ite_eq_right hT, V.cubeD_apply, map_sum, Finset.sum_insert hT, ← add_assoc]
    have h0 : V.res (insert_union_subset hr)
        (V.res (union_subset_of_subset (erase_subset r (insert r T)))
          (x ((insert r T).erase r))) = x T := by
      rw [V.res_comp_apply]
      change V.component x ((insert r T).erase r) T _ = x T
      exact (V.component_congr x _ (Subset.refl _) (erase_insert hT)).trans (V.component_self x T)
    rw [h0, add_assoc, add_comm (x T), ← add_assoc]
    -- The two sums now have identical summands.
    have heq : (∑ i ∈ T, V.res (union_subset_of_subset (erase_subset i T))
      (V.cubeH R hr x (T.erase i))) =
      ∑ i ∈ T, V.res (insert_union_subset hr)
        (V.res (union_subset_of_subset (erase_subset i (insert r T)))
          (x ((insert r T).erase i))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : r ≠ i := fun h => hT (h ▸ hi)
      rw [V.cubeH_apply, ite_eq_right (fun h => hT (mem_of_mem_erase h)), V.res_comp_apply,
        V.res_comp_apply]
      change V.component x (insert r (T.erase i)) T _ =
        V.component x ((insert r T).erase i) T _
      apply V.component_congr
      ext a
      by_cases ha : a = r
      · subst a; simp [mem_erase, mem_insert, hi']
      · simp [mem_erase, mem_insert, ha]
    rw [heq, add_self_zero (K := K), zero_add]

end CharTwo

/-! ### Homogeneous strands -/

/-- Coordinates on the subsets of S of cardinality k. -/
def cubeGrade (S R : Finset ι) (k : ℕ) : Submodule K (V.Cube R) where
  carrier := {x | ∀ T : Finset ι, ¬ (T ⊆ S ∧ T.card = k) → x T = 0}
  zero_mem' := by intro T _; rfl
  add_mem' := by
    intro x y hx hy T h
    change x T + y T = 0
    rw [hx T h, hy T h, add_zero]
  smul_mem' := by
    intro c x hx T h
    change c • x T = 0
    rw [hx T h, smul_zero]


/-- Projection onto coordinates indexed by subsets of S. -/
def cubeRestrict (S R : Finset ι) : V.Cube R →ₗ[K] V.Cube R where
  toFun x T := if T ⊆ S then x T else 0
  map_add' x y := by
    funext T
    change (if T ⊆ S then x T + y T else 0) =
      (if T ⊆ S then x T else 0) + (if T ⊆ S then y T else 0)
    split_ifs <;> simp
  map_smul' c x := by
    funext T
    change (if T ⊆ S then c • x T else 0) = c • (if T ⊆ S then x T else 0)
    split_ifs <;> simp

/-- The differential of the coordinate strand on subsets of S. -/
def strandD (S R : Finset ι) : V.Cube R →ₗ[K] V.Cube R :=
  (V.cubeRestrict S R).comp (V.cubeD R)

theorem strandD_apply (S R : Finset ι) (x : V.Cube R) (T : Finset ι) :
    V.strandD S R x T = if T ⊆ S then V.cubeD R x T else 0 := rfl

theorem strandD_mem_cubeGrade {S R : Finset ι} {k : ℕ} {x : V.Cube R}
    (hx : x ∈ V.cubeGrade S R k) : V.strandD S R x ∈ V.cubeGrade S R (k + 1) := by
  intro T hT
  rw [V.strandD_apply]
  split_ifs with hS
  · rw [V.cubeD_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hx _ (fun h => hT ⟨hS, by rw [← card_erase_add_one hi, h.2]⟩), map_zero]
  · rfl

section CharTwoStrand

variable [CharP K 2]

/-- The masked differential has square zero at all coordinates, even outside S. -/
theorem strandD_strandD (S R : Finset ι) (x : V.Cube R) :
    V.strandD S R (V.strandD S R x) = 0 := by
  funext T
  rw [V.strandD_apply]
  change (if T ⊆ S then V.cubeD R (V.strandD S R x) T else 0) = 0
  split_ifs with hS
  · have he : V.cubeD R (V.strandD S R x) T = V.cubeD R (V.cubeD R x) T := by
      simp only [V.cubeD_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [V.strandD_apply, ite_eq_left ((erase_subset i T).trans hS)]
      rfl
    rw [he, V.cubeD_cubeD]
    rfl
  · rfl

/-- The contraction of a strand in one of its repeated coordinates. -/
def strandH (S R : Finset ι) {r : ι} (hr : r ∈ R) : V.Cube R →ₗ[K] V.Cube R :=
  (V.cubeRestrict S R).comp (V.cubeH R hr)

omit [CharP K 2] in
theorem strandH_apply (S R : Finset ι) {r : ι} (hr : r ∈ R) (x : V.Cube R)
    (T : Finset ι) : V.strandH S R hr x T = if T ⊆ S then V.cubeH R hr x T else 0 := rfl

omit [CharP K 2] in
/-- The contraction preserves the strand and has cochain degree minus one. -/
theorem strandH_mem_cubeGrade {S R : Finset ι} {r : ι} (hr : r ∈ R)
    {k : ℕ} {x : V.Cube R} (hx : x ∈ V.cubeGrade S R (k+1)) :
    V.strandH S R hr x ∈ V.cubeGrade S R k := by
  intro T hT
  rw [V.strandH_apply]
  split_ifs with hS
  · rw [V.cubeH_apply]
    split_ifs with hmem
    · rfl
    · rw [hx _ (fun h => hT ⟨hS, by rw [card_insert_of_notMem hmem] at h; omega⟩), map_zero]
  · rfl

omit [CharP K 2] in
theorem strandH_grade_zero {S R : Finset ι} {r : ι} (hr : r ∈ R)
    {x : V.Cube R} (hx : x ∈ V.cubeGrade S R 0) : V.strandH S R hr x = 0 := by
  funext T
  rw [V.strandH_apply]
  split_ifs with hS
  · rw [V.cubeH_apply]
    split_ifs with hmem
    · rfl
    · rw [hx _ (fun h => by rw [card_insert_of_notMem hmem] at h; omega), map_zero]
      rfl
  · rfl

/-- At every homogeneous degree the strand contraction identity holds on supported
cochains. -/
theorem strandD_strandH_add_strandH_strandD {S R : Finset ι} {r : ι}
    (hr : r ∈ R) (hrs : r ∈ S) {k : ℕ} {x : V.Cube R} (hx : x ∈ V.cubeGrade S R k) :
    V.strandD S R (V.strandH S R hr x) + V.strandH S R hr (V.strandD S R x) = x := by
  funext T
  change V.strandD S R (V.strandH S R hr x) T + V.strandH S R hr (V.strandD S R x) T = x T
  rw [V.strandD_apply, V.strandH_apply]
  split_ifs with hS
  · have hd : V.cubeD R (V.strandH S R hr x) T = V.cubeD R (V.cubeH R hr x) T := by
      simp only [V.cubeD_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [V.strandH_apply, ite_eq_left ((erase_subset i T).trans hS)]
    have hh : V.cubeH R hr (V.strandD S R x) T = V.cubeH R hr (V.cubeD R x) T := by
      simp only [V.cubeH_apply]
      split_ifs with hmem
      · rfl
      · rw [V.strandD_apply, ite_eq_left (insert_subset hrs hS)]
    rw [hd, hh]
    exact congrFun (V.cubeD_cubeH_add_cubeH_cubeD hr x) T
  · rw [zero_add, hx _ (fun h => hS h.1)]

/-- Every positive-degree cocycle in a strand containing a repeated coordinate is a
coboundary, with the explicit contraction as primitive. -/
theorem strand_exact_succ_of_repeated {S R : Finset ι} {r : ι} (hr : r ∈ R)
    (hrs : r ∈ S) {k : ℕ} {x : V.Cube R} (hx : x ∈ V.cubeGrade S R (k+1))
    (hc : V.strandD S R x = 0) :
    ∃ y ∈ V.cubeGrade S R k, V.strandD S R y = x := by
  refine ⟨V.strandH S R hr x, V.strandH_mem_cubeGrade hr hx, ?_⟩
  simpa [hc] using V.strandD_strandH_add_strandH_strandD hr hrs hx

/-- Exactness at the initial degree: a cocycle in grade zero is zero. -/
theorem strand_exact_zero_of_repeated {S R : Finset ι} {r : ι} (hr : r ∈ R)
    (hrs : r ∈ S) {x : V.Cube R} (hx : x ∈ V.cubeGrade S R 0)
    (hc : V.strandD S R x = 0) : x = 0 := by
  simpa [hc, V.strandH_grade_zero hr hx] using
    (V.strandD_strandH_add_strandH_strandD hr hrs hx).symm

end CharTwoStrand


/-! ### Exponent vectors and complementary exterior slots -/

/-- The coordinates whose exponent is at least two. -/
def repeatedSupport (a : ι →₀ ℕ) : Finset ι :=
  a.support.filter fun i => 2 ≤ a i

/-- The coefficient multidegree of the exterior slot I. -/
def exteriorDegree (a : ι →₀ ℕ) (I : Finset ι) : ι →₀ ℕ :=
  a - Finsupp.indicator I (fun _ _ => 1)

omit [DecidableEq ι] in
theorem repeatedSupport_subset (a : ι →₀ ℕ) : repeatedSupport a ⊆ a.support :=
  filter_subset _ _

/-- Subtracting one occurrence of each exterior variable leaves the complementary
support together with all repeated coordinates. -/
theorem exteriorDegree_support (a : ι →₀ ℕ) (I : Finset ι) :
    (exteriorDegree a I).support = (a.support \ I) ∪ repeatedSupport a := by
  ext i
  simp only [exteriorDegree, repeatedSupport, Finsupp.mem_support_iff, Finsupp.tsub_apply,
    mem_union, mem_sdiff, mem_filter]
  by_cases hi : i ∈ I
  · simp [Finsupp.indicator, hi]
    omega
  · simp [Finsupp.indicator, hi]
    tauto

/-- The exact complementary-slot coefficient support. -/
theorem exteriorDegree_support_complement (a : ι →₀ ℕ) {T : Finset ι}
    (hT : T ⊆ a.support) :
    (exteriorDegree a (a.support \ T)).support = T ∪ repeatedSupport a := by
  rw [exteriorDegree_support]
  congr 1
  ext i
  simp only [mem_sdiff]
  constructor
  · tauto
  · exact fun hi => ⟨hT hi, by tauto⟩

theorem exteriorDegree_support_insert_subset (a : ι →₀ ℕ) (I : Finset ι) (i : ι) :
    (exteriorDegree a (insert i I)).support ⊆ (exteriorDegree a I).support := by
  rw [exteriorDegree_support, exteriorDegree_support]
  refine union_subset_union ?_ (Subset.refl _)
  intro j hj
  simp only [mem_sdiff, mem_insert] at hj ⊢
  tauto

/-- Before taking the exterior-slot grade, a Koszul strand is the collection of all
coordinates of the support-wise vector spaces in its coefficient multidegrees. -/
def KoszulArray (a : ι →₀ ℕ) := ∀ I : Finset ι, V.V (exteriorDegree a I).support

instance (a : ι →₀ ℕ) : AddCommGroup (V.KoszulArray a) :=
  inferInstanceAs (AddCommGroup (∀ I : Finset ι, V.V (exteriorDegree a I).support))

instance (a : ι →₀ ℕ) : Module K (V.KoszulArray a) :=
  inferInstanceAs (Module K (∀ I : Finset ι, V.V (exteriorDegree a I).support))

/-- The homogeneous chain group for exterior degree p. -/
def koszulGrade (a : ι →₀ ℕ) (p : ℕ) : Submodule K (V.KoszulArray a) where
  carrier := {x | ∀ I : Finset ι, ¬ (I ⊆ a.support ∧ I.card = p) → x I = 0}
  zero_mem' := by intro I _; rfl
  add_mem' := by
    intro x y hx hy I h
    change x I + y I = 0
    rw [hx I h, hy I h, add_zero]
  smul_mem' := by
    intro c x hx I h
    change c • x I = 0
    rw [hx I h, smul_zero]

/-- The differential of the multidegree-a coordinate Koszul chain strand. A term removes
an exterior variable (from insert i I to I), multiplying by the variable on the squarefree
coefficient diagram, i.e. applying the corresponding restriction map. -/
def koszulBoundary (a : ι →₀ ℕ) : V.KoszulArray a →ₗ[K] V.KoszulArray a where
  toFun x I := if I ⊆ a.support then
    ∑ i ∈ a.support \ I, V.res (exteriorDegree_support_insert_subset a I i) (x (insert i I))
    else 0
  map_add' x y := by
    funext I
    change (if I ⊆ a.support then ∑ i ∈ a.support \ I,
      V.res _ (x (insert i I) + y (insert i I)) else 0) =
      (if I ⊆ a.support then ∑ i ∈ a.support \ I, V.res _ (x (insert i I)) else 0) +
      (if I ⊆ a.support then ∑ i ∈ a.support \ I, V.res _ (y (insert i I)) else 0)
    split_ifs
    · simp_rw [map_add, Finset.sum_add_distrib]
    · simp
  map_smul' c x := by
    funext I
    change (if I ⊆ a.support then ∑ i ∈ a.support \ I,
      V.res _ (c • x (insert i I)) else 0) =
      c • (if I ⊆ a.support then ∑ i ∈ a.support \ I, V.res _ (x (insert i I)) else 0)
    split_ifs
    · simp_rw [map_smul, Finset.smul_sum]
    · simp

theorem koszulBoundary_apply (a : ι →₀ ℕ) (x : V.KoszulArray a) (I : Finset ι) :
    V.koszulBoundary a x I = if I ⊆ a.support then
      ∑ i ∈ a.support \ I, V.res (exteriorDegree_support_insert_subset a I i) (x (insert i I))
      else 0 := rfl

theorem koszulBoundary_mem_koszulGrade {a : ι →₀ ℕ} {p : ℕ} {x : V.KoszulArray a}
    (hx : x ∈ V.koszulGrade a (p+1)) : V.koszulBoundary a x ∈ V.koszulGrade a p := by
  intro I hI
  rw [V.koszulBoundary_apply]
  split_ifs with hS
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ∉ I := (mem_sdiff.mp hi).2
    rw [hx _ (fun h => hI ⟨hS, by rw [card_insert_of_notMem hi'] at h; omega⟩), map_zero]
  · rfl

/-- Complementary-slot reindexing from the Koszul strand to the shifted cube. Nonzero
coordinates are exactly those inside the support of a. -/
def koszulToCube (a : ι →₀ ℕ) : V.KoszulArray a →ₗ[K] V.Cube (repeatedSupport a) where
  toFun x T := if hT : T ⊆ a.support then
    V.res (show (exteriorDegree a (a.support \ T)).support ⊆ T ∪ repeatedSupport a by
      rw [exteriorDegree_support_complement a hT]) (x (a.support \ T)) else 0
  map_add' x y := by
    funext T
    change (if hT : T ⊆ a.support then V.res (show (exteriorDegree a (a.support \ T)).support ⊆ T ∪ repeatedSupport a by rw [exteriorDegree_support_complement a hT]) (x (a.support \ T) + y (a.support \ T)) else 0) =
      (if hT : T ⊆ a.support then V.res (show (exteriorDegree a (a.support \ T)).support ⊆ T ∪ repeatedSupport a by rw [exteriorDegree_support_complement a hT]) (x (a.support \ T)) else 0) +
      (if hT : T ⊆ a.support then V.res (show (exteriorDegree a (a.support \ T)).support ⊆ T ∪ repeatedSupport a by rw [exteriorDegree_support_complement a hT]) (y (a.support \ T)) else 0)
    split <;> simp [*]
  map_smul' c x := by
    funext T
    change (if hT : T ⊆ a.support then V.res (show (exteriorDegree a (a.support \ T)).support ⊆ T ∪ repeatedSupport a by rw [exteriorDegree_support_complement a hT]) (c • x (a.support \ T)) else 0) =
      c • (if hT : T ⊆ a.support then V.res (show (exteriorDegree a (a.support \ T)).support ⊆ T ∪ repeatedSupport a by rw [exteriorDegree_support_complement a hT]) (x (a.support \ T)) else 0)
    split <;> simp [*]

theorem koszulToCube_apply (a : ι →₀ ℕ) (x : V.KoszulArray a) (T : Finset ι) :
    V.koszulToCube a x T = if hT : T ⊆ a.support then
      V.res (show (exteriorDegree a (a.support \ T)).support ⊆ T ∪ repeatedSupport a by
      rw [exteriorDegree_support_complement a hT]) (x (a.support \ T)) else 0 :=
  rfl

/-- Reindexing in the reverse direction, again along the exact coefficient-support equality. -/
def cubeToKoszul (a : ι →₀ ℕ) : V.Cube (repeatedSupport a) →ₗ[K] V.KoszulArray a where
  toFun x I := if I ⊆ a.support then
    V.res (show (a.support \ I) ∪ repeatedSupport a ⊆ (exteriorDegree a I).support by
      rw [exteriorDegree_support a I]) (x (a.support \ I)) else 0
  map_add' x y := by
    funext I
    change (if I ⊆ a.support then V.res _ (x (a.support \ I) + y (a.support \ I)) else 0) =
      (if I ⊆ a.support then V.res _ (x (a.support \ I)) else 0) +
      (if I ⊆ a.support then V.res _ (y (a.support \ I)) else 0)
    split_ifs <;> simp [map_add]
  map_smul' c x := by
    funext I
    change (if I ⊆ a.support then V.res _ (c • x (a.support \ I)) else 0) =
      c • (if I ⊆ a.support then V.res _ (x (a.support \ I)) else 0)
    split_ifs <;> simp

theorem cubeToKoszul_apply (a : ι →₀ ℕ) (x : V.Cube (repeatedSupport a)) (I : Finset ι) :
    V.cubeToKoszul a x I = if I ⊆ a.support then
      V.res (show (a.support \ I) ∪ repeatedSupport a ⊆ (exteriorDegree a I).support by
      rw [exteriorDegree_support a I]) (x (a.support \ I)) else 0 :=
  rfl


theorem koszulToCube_mem_cubeGrade {a : ι →₀ ℕ} {p k : ℕ}
    (hpk : p + k = a.support.card) {x : V.KoszulArray a}
    (hx : x ∈ V.koszulGrade a p) :
    V.koszulToCube a x ∈ V.cubeGrade a.support (repeatedSupport a) k := by
  intro T hT
  rw [V.koszulToCube_apply]
  split_ifs with hS
  · rw [hx _ (fun h => hT ⟨hS, by have := card_sdiff_add_card_eq_card hS; omega⟩), map_zero]
  · rfl

theorem cubeToKoszul_mem_koszulGrade {a : ι →₀ ℕ} {p k : ℕ}
    (hpk : p + k = a.support.card) {x : V.Cube (repeatedSupport a)}
    (hx : x ∈ V.cubeGrade a.support (repeatedSupport a) k) :
    V.cubeToKoszul a x ∈ V.koszulGrade a p := by
  intro I hI
  rw [V.cubeToKoszul_apply]
  split_ifs with hS
  · rw [hx _ (fun h => hI ⟨hS, by have := card_sdiff_add_card_eq_card hS; omega⟩), map_zero]
  · rfl

omit [DecidableEq ι] in
/-- Equality of source slots permits a common comparison in a fixed target coefficient. -/
theorem koszul_res_congr {a : ι →₀ ℕ} (x : V.KoszulArray a) {I J U : Finset ι}
    (hI : (exteriorDegree a I).support ⊆ U)
    (hJ : (exteriorDegree a J).support ⊆ U) (e : I = J) :
    V.res hI (x I) = V.res hJ (x J) := by
  subst J
  rfl

theorem cubeToKoszul_koszulToCube {a : ι →₀ ℕ} {p : ℕ} {x : V.KoszulArray a}
    (hx : x ∈ V.koszulGrade a p) : V.cubeToKoszul a (V.koszulToCube a x) = x := by
  funext I
  rw [V.cubeToKoszul_apply]
  split_ifs with hS
  · rw [V.koszulToCube_apply, dite_eq_left sdiff_subset, V.res_comp_apply]
    exact (V.koszul_res_congr x _ (Subset.refl _) (Finset.sdiff_sdiff_eq_self hS)).trans
      (V.res_refl_apply _ _)
  · exact (hx _ (fun h => hS h.1)).symm

theorem koszulToCube_cubeToKoszul {a : ι →₀ ℕ} {k : ℕ} {x : V.Cube (repeatedSupport a)}
    (hx : x ∈ V.cubeGrade a.support (repeatedSupport a) k) :
    V.koszulToCube a (V.cubeToKoszul a x) = x := by
  funext T
  rw [V.koszulToCube_apply]
  split_ifs with hS
  · rw [V.cubeToKoszul_apply, ite_eq_left sdiff_subset, V.res_comp_apply]
    change V.component x (a.support \ (a.support \ T)) T _ = x T
    exact (V.component_congr x _ (Subset.refl _) (Finset.sdiff_sdiff_eq_self hS)).trans
      (V.component_self x T)
  · exact (hx _ (fun h => hS h.1)).symm

/-- The chain groups are linearly isomorphic after complementing the exterior
slot; its cardinality changes from p to |supp(a)|-p. -/
def koszulGradeEquivCubeGrade {a : ι →₀ ℕ} {p k : ℕ}
    (hpk : p + k = a.support.card) :
    V.koszulGrade a p ≃ₗ[K] V.cubeGrade a.support (repeatedSupport a) k where
  toLinearMap := (V.koszulToCube a).restrict (fun _ hx => V.koszulToCube_mem_cubeGrade hpk hx)
  invFun x := ⟨V.cubeToKoszul a x, V.cubeToKoszul_mem_koszulGrade hpk x.property⟩
  left_inv x := Subtype.ext (V.cubeToKoszul_koszulToCube x.property)
  right_inv x := Subtype.ext (V.koszulToCube_cubeToKoszul x.property)

/-- Complement reindexing intertwines the two differentials. -/
theorem koszulToCube_boundary (a : ι →₀ ℕ) (x : V.KoszulArray a) :
    V.koszulToCube a (V.koszulBoundary a x) =
      V.strandD a.support (repeatedSupport a) (V.koszulToCube a x) := by
  funext T
  rw [V.koszulToCube_apply, V.strandD_apply]
  split_ifs with hS
  · rw [V.koszulBoundary_apply, ite_eq_left sdiff_subset, map_sum, V.cubeD_apply]
    -- Restricting to complementary exterior slots is equivalent to removing one
    -- coordinate from T.
    have he : a.support \ (a.support \ T) = T := Finset.sdiff_sdiff_eq_self hS
    rw [he]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [V.koszulToCube_apply, dite_eq_left ((erase_subset i T).trans hS), V.res_comp_apply, V.res_comp_apply]
    apply V.koszul_res_congr
    ext j
    simp only [mem_insert, mem_sdiff, mem_erase, not_and]
    by_cases hji : j = i
    · subst j; simp [hS hi]
    · simp [hji]
  · rfl


section KoszulExactness

variable [CharP K 2]

/-- The graded Koszul differential squares to zero. -/
theorem koszulBoundary_koszulBoundary {a : ι →₀ ℕ} {p : ℕ} {x : V.KoszulArray a}
    (hx : x ∈ V.koszulGrade a (p+2)) :
    V.koszulBoundary a (V.koszulBoundary a x) = 0 := by
  have hz := V.koszulBoundary_mem_koszulGrade
    (V.koszulBoundary_mem_koszulGrade hx)
  have he := V.koszulToCube_boundary a (V.koszulBoundary a x)
  rw [V.koszulToCube_boundary a x, V.strandD_strandD] at he
  have h := congrArg (V.cubeToKoszul a) he
  rw [V.cubeToKoszul_koszulToCube hz, map_zero] at h
  exact h

omit [CharP K 2] [DecidableEq ι] in
/-- Exterior grades greater than the support size are zero. -/
theorem koszulGrade_zero_of_card_lt {a : ι →₀ ℕ} {p : ℕ} {x : V.KoszulArray a}
    (hp : a.support.card < p) (hx : x ∈ V.koszulGrade a p) : x = 0 := by
  funext I
  exact hx I (fun h => by have := card_mono h.1; omega)

/-- Every multidegree having a repeated variable is exact in every exterior degree.
This is the coordinate-strand vanishing, derived by the contraction. -/
theorem koszul_exact_of_repeated {a : ι →₀ ℕ} (hrep : (repeatedSupport a).Nonempty)
    {p : ℕ} {x : V.KoszulArray a} (hx : x ∈ V.koszulGrade a p)
    (hc : V.koszulBoundary a x = 0) :
    ∃ y ∈ V.koszulGrade a (p+1), V.koszulBoundary a y = x := by
  obtain ⟨r, hr⟩ := hrep
  have hrs := repeatedSupport_subset a hr
  by_cases hp : a.support.card < p
  · refine ⟨0, (V.koszulGrade a (p+1)).zero_mem, ?_⟩
    rw [map_zero, V.koszulGrade_zero_of_card_lt hp hx]
  let k := a.support.card - p
  have hpk : p + k = a.support.card := by dsimp [k]; omega
  have hgrade := V.koszulToCube_mem_cubeGrade hpk hx
  have hcycle : V.strandD a.support (repeatedSupport a) (V.koszulToCube a x) = 0 := by
    rw [← V.koszulToCube_boundary, hc, map_zero]
  by_cases hk : k = 0
  · rw [hk] at hgrade
    have hz := V.strand_exact_zero_of_repeated hr hrs hgrade hcycle
    have h := congrArg (V.cubeToKoszul a) hz
    rw [V.cubeToKoszul_koszulToCube hx, map_zero] at h
    exact ⟨0, (V.koszulGrade a (p+1)).zero_mem, by rw [h, map_zero]⟩
  · obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k = k'+1 := by exact ⟨k-1, by omega⟩
    rw [hk'] at hgrade
    obtain ⟨z, hz, hdz⟩ := V.strand_exact_succ_of_repeated hr hrs hgrade hcycle
    let y := V.cubeToKoszul a z
    have hy : y ∈ V.koszulGrade a (p+1) :=
      V.cubeToKoszul_mem_koszulGrade (by omega) hz
    refine ⟨y, hy, ?_⟩
    have he := V.koszulToCube_boundary a y
    rw [show V.koszulToCube a y = z from V.koszulToCube_cubeToKoszul hz, hdz] at he
    have h := congrArg (V.cubeToKoszul a) he
    rw [V.cubeToKoszul_koszulToCube (V.koszulBoundary_mem_koszulGrade hy),
      V.cubeToKoszul_koszulToCube hx] at h
    exact h

end KoszulExactness

/-! ### Squarefree multidegrees and the Čech grading -/

omit [DecidableEq ι] in
/-- A squarefree multidegree has no repeated coordinate. -/
theorem repeatedSupport_eq_empty_iff (a : ι →₀ ℕ) :
    repeatedSupport a = ∅ ↔ ∀ i, a i ≤ 1 := by
  constructor
  · intro h i
    by_contra! hi
    have hm : i ∈ repeatedSupport a := mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega),
      by omega⟩
    rw [h] at hm
    exact notMem_empty _ hm
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h2 := (mem_filter.mp hi).2
    have h1 := h i
    omega

omit [DecidableEq ι] in
/-- In a squarefree multidegree, the total polynomial degree equals the number of variables
in its support. -/
theorem degree_eq_card_support_of_squarefree {a : ι →₀ ℕ} (ha : repeatedSupport a = ∅) :
    a.degree = a.support.card := by
  rw [Finsupp.degree_apply]
  calc
    ∑ i ∈ a.support, a i = ∑ i ∈ a.support, 1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 := (repeatedSupport_eq_empty_iff a).mp ha i
      have h2 := Finsupp.mem_support_iff.mp hi
      omega
    _ = a.support.card := by simp

/-- Čech cochain coordinates: in degree q, use the subsets of size q+1. The
coefficient at T is V(T ∪ ∅), canonically V(T). -/
abbrev cechGrade (S : Finset ι) (q : ℕ) := V.cubeGrade S ∅ (q+1)

/-- The Čech differential in these coordinates is the ordinary unsigned restriction
differential (characteristic two). -/
abbrev cechDifferential (S : Finset ι) := V.strandD S ∅

/-- Evaluation in the original coefficient V(T), removing the empty union. -/
def cechValue (x : V.Cube ∅) (T : Finset ι) : V.V T :=
  V.res (show T ∪ ∅ ⊆ T by simp) (x T)

theorem cechValue_differential {S : Finset ι} (x : V.Cube ∅) (T : Finset ι)
    (hT : T ⊆ S) :
    V.cechValue (V.cechDifferential S x) T =
      ∑ i ∈ T, V.res (erase_subset i T) (V.cechValue x (T.erase i)) := by
  unfold cechValue
  rw [V.strandD_apply, ite_eq_left hT, V.cubeD_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [V.res_comp_apply, V.res_comp_apply]

/-- All original Čech coefficient arrays occur in Cube ∅ notation. -/
def cechValuesEquiv : V.Cube ∅ ≃ₗ[K] (∀ T : Finset ι, V.V T) where
  toFun x := V.cechValue x
  map_add' x y := by
    funext T
    exact map_add _ _ _
  map_smul' c x := by
    funext T
    exact map_smul _ _ _
  invFun x T := V.res (show T ⊆ T ∪ ∅ by simp) (x T)
  left_inv x := by
    funext T
    change V.res _ (V.res _ (x T)) = x T
    rw [V.res_comp_apply]
    exact V.res_refl_apply _ _
  right_inv x := by
    funext T
    change V.res _ (V.res _ (x T)) = x T
    rw [V.res_comp_apply]
    exact V.res_refl_apply _ _

/-- The degree-zero slot in the augmented subset convention is absent when the coefficient
of the empty intersection is zero, as in the squarefree cochain diagram. -/
theorem cubeGrade_zero_eq_bot_of_empty [Subsingleton (V.V ∅)] (S : Finset ι) :
    V.cubeGrade S ∅ 0 = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  funext T
  by_cases hT : T = ∅
  · subst T
    have h : Subsingleton (V.V (∅ ∪ ∅)) := by simpa only [union_empty] using
      (inferInstance : Subsingleton (V.V ∅))
    exact Subsingleton.elim _ _
  · exact hx _ (fun h => hT (card_eq_zero.mp h.2))

/-- The degree reindexing of a squarefree Koszul strand to Čech cochains.
Exterior degree p corresponds to Čech degree q=|supp(a)|-p-1, which is precisely
the cardinality identity p+q+1=deg(a). The differential comparison is
koszulToCube_boundary after using ha. -/
def squarefreeKoszulGradeEquivCechGrade {a : ι →₀ ℕ} (ha : repeatedSupport a = ∅)
    {p q : ℕ} (hpq : p + (q+1) = a.degree) :
    V.koszulGrade a p ≃ₗ[K] V.cechGrade a.support q := by
  have hpk := hpq.trans (degree_eq_card_support_of_squarefree ha)
  exact Eq.mp (congrArg
    (fun R : Finset ι => V.koszulGrade a p ≃ₗ[K] V.cubeGrade a.support R (q+1)) ha)
    (V.koszulGradeEquivCubeGrade hpk)

end RestrictionDiagram
end TopComb.Leray.ShatterKoszul
