module

public import TopComb.CoxeterComplex.Parabolic
public import TopComb.SubwordComplexes.BruhatPoset
public import TopComb.Nerve.RelationFibers
public import TopComb.Nerve.RetractionCollapse
public import TopComb.Examples.OrderComplexSpheres
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Grade

/-!
# The weak order of a Coxeter group and its open intervals

The *(right) weak order* of a Coxeter group `W`: `u ≤ w` if `ℓ u + ℓ (u⁻¹ w) = ℓ w`, that is, if `u`
is given by a prefix of a reduced word for `w`. Unlike the Bruhat order, its open intervals are not
spheres of the dimension given by the lengths. For `u ≤ w` let `J` be the set of the simple
reflections that are left descents of `u⁻¹ w`; it is finite.

* If `u⁻¹ w` is the longest element `w₀(J)` of the standard parabolic subgroup `W_J`, the order
  complex of the open interval between `u` and `w` is homotopy equivalent to the sphere of dimension
  `|J| - 2` (`WeakOrder.nonempty_homotopyEquiv_sphere_Ioo`).
* Otherwise it is contractible (`WeakOrder.contractibleSpace_Ioo`).
* The Möbius function is `(-1)^|J|` in the first case and `0` in the second one
  (`WeakOrder.mu_eq_neg_one_pow`, `WeakOrder.mu_eq_zero`).

The groups may be infinite, and the set of simple reflections too. The proof uses that `W_J` is
finite with `w₀(J) ≤ x` for every element `x` whose left descents contain `J`
(`exists_isLongestIn`). So the poset of the elements between `1` and `w` retracts to the poset of
the nonempty sets `I` of left descents of `w`, without `J` in the first case, by the maps that send
`x` to its left descents and `I` to `w₀(I)`.

## References

* A. Björner, *Orderings of Coxeter groups*, in: Combinatorics and Algebra (Boulder, 1983), Contemp.
  Math. 34 (1984), 175–195.
* A. Björner, F. Brenti, *Combinatorics of Coxeter Groups*, Springer, 2005.
-/

@[expose] public section

open TauCeti.AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike
open scoped ContinuousMap

namespace TopComb

open Coxeter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- **The Coxeter group `W` as a poset with the right weak order.** -/
def WeakOrder (_ : CoxeterSystem M W) : Type _ := W

namespace WeakOrder

variable {cs : CoxeterSystem M W} {u v w x : WeakOrder cs}

variable (cs) in
/-- The element of the weak order given by a group element. -/
def of : W ≃ WeakOrder cs := Equiv.refl W

/-- The group element given by an element of the weak order. -/
def val : WeakOrder cs ≃ W := Equiv.refl W

@[simp] theorem val_of (w : W) : val (of cs w) = w := rfl

@[simp] theorem of_val (u : WeakOrder cs) : of cs (val u) = u := rfl

theorem length_le_add_inv_mul (u v : W) : cs.length v ≤ cs.length u + cs.length (u⁻¹ * v) := by
  simpa using cs.length_mul_le u (u⁻¹ * v)

instance : PartialOrder (WeakOrder cs) where
  le u v := cs.length (val u) + cs.length ((val u)⁻¹ * val v) = cs.length (val v)
  le_refl u := by simp
  le_trans u v w h h' := by
    have h₁ := length_le_add_inv_mul (cs := cs) (val u) (val w)
    have h₂ := cs.length_mul_le ((val u)⁻¹ * val v) ((val v)⁻¹ * val w)
    rw [mul_assoc, mul_inv_cancel_left] at h₂
    omega
  le_antisymm u v h h' := by
    refine val.injective (inv_mul_eq_one.mp (cs.length_eq_zero_iff.mp ?_))
    omega

/-- **The weak order**: `u ≤ v` if and only if the lengths of `u` and `u⁻¹ v` add up. -/
theorem le_iff : u ≤ v ↔ cs.length (val u) + cs.length ((val u)⁻¹ * val v) = cs.length (val v) :=
  Iff.rfl

theorem of_le_of_mul_iff {a b : W} :
    of cs a ≤ of cs (a * b) ↔ cs.length (a * b) = cs.length a + cs.length b := by
  rw [le_iff, val_of, val_of, inv_mul_cancel_left, eq_comm]

instance : OrderBot (WeakOrder cs) where
  bot := of cs 1
  bot_le u := by simp [le_iff]

@[simp] theorem val_bot : val (⊥ : WeakOrder cs) = 1 := rfl

theorem length_mono (h : u ≤ v) : cs.length (val u) ≤ cs.length (val v) := by
  rw [le_iff] at h
  omega

theorem length_strictMono (h : u < v) : cs.length (val u) < cs.length (val v) := by
  refine lt_of_le_of_ne (length_mono h.le) fun e => h.ne ?_
  have h' := le_iff.mp h.le
  exact val.injective (inv_mul_eq_one.mp (cs.length_eq_zero_iff.mp (by omega)))

/-- The elements above `u` and below `w` correspond to the elements below `u⁻¹ w`. -/
theorem inv_mul_le_inv_mul_iff (h : u ≤ w) :
    of cs ((val u)⁻¹ * val x) ≤ of cs ((val u)⁻¹ * val w) ↔ u ≤ x ∧ x ≤ w := by
  have e : ((val u)⁻¹ * val x)⁻¹ * ((val u)⁻¹ * val w) = (val x)⁻¹ * val w := by group
  have h₁ := length_le_add_inv_mul (cs := cs) (val u) (val x)
  have h₂ := length_le_add_inv_mul (cs := cs) (val x) (val w)
  have h₃ := cs.length_mul_le ((val u)⁻¹ * val x) ((val x)⁻¹ * val w)
  rw [mul_assoc, mul_inv_cancel_left] at h₃
  rw [le_iff] at h
  rw [le_iff, le_iff, le_iff, val_of, val_of, e]
  omega

/-- The elements above `u` as a poset of quotients `u⁻¹ x`. -/
theorem inv_mul_le_inv_mul_iff_of_le (h : u ≤ w) (h' : u ≤ x) :
    of cs ((val u)⁻¹ * val x) ≤ of cs ((val u)⁻¹ * val w) ↔ x ≤ w :=
  (inv_mul_le_inv_mul_iff h).trans (and_iff_right h')

/-- **The open interval between `u` and `w`** is isomorphic to the open interval between `1` and
`u⁻¹ w`. -/
def iooOrderIso (h : u ≤ w) :
    Set.Ioo u w ≃o Set.Ioo (⊥ : WeakOrder cs) (of cs ((val u)⁻¹ * val w)) where
  toFun x := ⟨of cs ((val u)⁻¹ * val x.1), bot_lt_iff_ne_bot.mpr fun e =>
      x.2.1.ne (val.injective (inv_mul_eq_one.mp (congrArg val e))),
    lt_of_le_of_ne ((inv_mul_le_inv_mul_iff h).mpr ⟨x.2.1.le, x.2.2.le⟩) fun e =>
      x.2.2.ne (val.injective (mul_left_cancel (congrArg val e)))⟩
  invFun x := by
    have key : of cs ((val u)⁻¹ * val (of cs (val u * val x.1))) = x.1 := by simp
    have h' := (inv_mul_le_inv_mul_iff (x := of cs (val u * val x.1)) h).mp (by
      rw [key]
      exact x.2.2.le)
    exact ⟨of cs (val u * val x.1), lt_of_le_of_ne h'.1 fun e => x.2.1.ne' (by
        rw [← key, ← e]
        simp [Bot.bot]), lt_of_le_of_ne h'.2 fun e => x.2.2.ne (by rw [← key, e])⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_rel_iff' {x y} := inv_mul_le_inv_mul_iff_of_le y.2.1.le x.2.1.le

/-- The weak order is contained in the Bruhat order. -/
theorem bruhatLE_of_le (h : u ≤ w) : cs.BruhatLE (val u) (val w) := by
  obtain ⟨α, hα, eα⟩ := cs.exists_isReduced (val u)
  obtain ⟨β, hβ, eβ⟩ := cs.exists_isReduced ((val u)⁻¹ * val w)
  have e : cs.wordProd (α ++ β) = val w := by
    rw [cs.wordProd_append, ← eα, ← eβ, mul_inv_cancel_left]
  have hred : cs.IsReduced (α ++ β) := by
    have h₁ := hα.eq
    have h₂ := hβ.eq
    rw [← eα] at h₁
    rw [← eβ] at h₂
    rw [CoxeterSystem.IsReduced, e, List.length_append, ← h₁, ← h₂, le_iff.mp h]
  rw [← e, eα]
  exact cs.bruhatLE_wordProd_of_sublist hred (List.sublist_append_left α β)

theorem finite_Iic (w : WeakOrder cs) : (Set.Iic w).Finite :=
  (BruhatPoset.finite_Iic (cs := cs) (BruhatPoset.of cs (val w))).subset fun _ h =>
    bruhatLE_of_le (cs := cs) h

noncomputable instance instLocallyFiniteOrder : LocallyFiniteOrder (WeakOrder cs) :=
  LocallyFiniteOrder.ofFiniteIcc fun _ v => (finite_Iic v).subset fun _ h => h.2

/-- **The covering relations of the weak order**: `w = u s` for a simple reflection `s` that is not
a descent of `u`. -/
theorem covBy_iff : u ⋖ w ↔ ∃ i, ¬ cs.IsRightDescent (val u) i ∧ val w = val u * cs.simple i := by
  have step : ∀ (u : WeakOrder cs) i, ¬ cs.IsRightDescent (val u) i →
      u ≤ of cs (val u * cs.simple i) ∧
        cs.length (val u * cs.simple i) = cs.length (val u) + 1 := fun u i hi => by
    have h := cs.not_isRightDescent_iff.mp hi
    exact ⟨(of_le_of_mul_iff (a := val u)).mpr (by rw [h, cs.length_simple]), h⟩
  constructor
  · intro h
    have hne : (val u)⁻¹ * val w ≠ 1 := fun e => h.ne (val.injective (inv_mul_eq_one.mp e))
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne
    have hle := le_iff.mp h.le
    have hi' := cs.isLeftDescent_iff.mp hi
    have hui : ¬ cs.IsRightDescent (val u) i := fun hd => by
      have h₁ := cs.length_mul_le (val u * cs.simple i) (cs.simple i * ((val u)⁻¹ * val w))
      rw [mul_assoc, cs.simple_mul_simple_cancel_left, mul_inv_cancel_left] at h₁
      have h₂ := cs.isRightDescent_iff.mp hd
      omega
    obtain ⟨h₁, h₂⟩ := step u i hui
    refine ⟨i, hui, ?_⟩
    have h₃ : of cs (val u * cs.simple i) ≤ w := by
      rw [le_iff, val_of, h₂, mul_inv_rev, cs.inv_simple, mul_assoc]
      omega
    refine congrArg val ((h.eq_or_eq h₁ h₃).resolve_left fun e => ?_).symm
    have := congrArg (fun x => cs.length (val x)) e
    simp only [val_of] at this
    omega
  · rintro ⟨i, hi, e⟩
    obtain ⟨h₁, h₂⟩ := step u i hi
    rw [← e, of_val] at h₁
    rw [← e] at h₂
    refine ⟨lt_of_le_of_ne h₁ (by rintro rfl; omega), fun x h₃ h₄ => ?_⟩
    have h₅ := length_strictMono h₃
    have h₆ := length_strictMono h₄
    omega

/-- **The weak order is graded** by the length. -/
noncomputable instance instGradeOrder : GradeOrder ℕ (WeakOrder cs) where
  grade u := cs.length (val u)
  grade_strictMono _ _ h := length_strictMono h
  covBy_grade u w h := by
    obtain ⟨i, hi, e⟩ := covBy_iff.mp h
    exact Order.covBy_iff_add_one_eq.2 (e ▸ (cs.not_isRightDescent_iff.mp hi).symm)

/-! ### Left descents and longest elements of parabolic subgroups -/

/-- The set of left descents of an element is finite. -/
theorem finite_leftDescents (cs : CoxeterSystem M W) (w : W) :
    {i | cs.IsLeftDescent w i}.Finite := by
  obtain ⟨ω, -, h⟩ := cs.exists_isReduced w
  refine (List.finite_toSet ω).subset fun i hi => ?_
  exact cs.simple_mem_parabolic_iff.mp (cs.simple_mem_parabolic_of_isLeftDescent
    (h ▸ cs.wordProd_mem_parabolic (J := {i | i ∈ ω}) fun _ hi => hi) hi)

/-- The finite set of the left descents. -/
noncomputable def leftDescents (w : WeakOrder cs) : Finset B :=
  (finite_leftDescents cs (val w)).toFinset

theorem mem_leftDescents {i : B} : i ∈ leftDescents w ↔ cs.IsLeftDescent (val w) i := by
  simp [leftDescents]

theorem leftDescents_mono (h : u ≤ w) : leftDescents u ⊆ leftDescents w := fun i hi => by
  rw [mem_leftDescents, CoxeterSystem.IsLeftDescent] at hi ⊢
  have h₁ := cs.length_mul_le (cs.simple i * val u) ((val u)⁻¹ * val w)
  rw [mul_assoc, mul_inv_cancel_left] at h₁
  have h₂ := le_iff.mp h
  omega

theorem leftDescents_eq_empty_iff : leftDescents w = ∅ ↔ w = ⊥ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one (w := val w) fun e => hne (val.injective e)
    exact Finset.notMem_empty i (h ▸ mem_leftDescents.mpr hi)
  · rintro rfl
    exact Finset.eq_empty_of_forall_notMem fun i hi => cs.not_isLeftDescent_one i
      (mem_leftDescents.mp hi)

/-- The element `v` is the longest element of the standard parabolic subgroup `W_J`: it lies in this
subgroup, and all elements of `J` are left descents. See `isLongestIn_iff`. -/
def IsLongestIn (cs : CoxeterSystem M W) (J : Set B) (v : W) : Prop :=
  v ∈ cs.parabolic J ∧ ∀ i ∈ J, cs.IsLeftDescent v i

/-- The definition agrees with the notion of the longest element of the Coxeter group `W_J`. -/
theorem isLongestIn_iff {J : Set B} {v : W} :
    IsLongestIn cs J v ↔ ∃ hv : v ∈ cs.parabolic J, (parabolicSystem cs J).IsLongest ⟨v, hv⟩ := by
  have hdesc : ∀ (hv : v ∈ cs.parabolic J) (i : J),
      (parabolicSystem cs J).IsLeftDescent ⟨v, hv⟩ i ↔ cs.IsLeftDescent v i := fun hv i => by
    rw [CoxeterSystem.IsLeftDescent, CoxeterSystem.IsLeftDescent, length_parabolicSystem,
      length_parabolicSystem, Subgroup.coe_mul, coe_parabolicSystem_simple]
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    have h' : (parabolicSystem cs J).IsLongest (⟨v, hv⟩ : cs.parabolic J)⁻¹ :=
      (descentSet_eq_univ_iff _).mp (Set.eq_univ_of_forall fun i =>
        (parabolicSystem cs J).isRightDescent_inv_iff.mpr ((hdesc hv i).mpr (h i i.2)))
    have h'' := h'.inv_eq
    rw [inv_inv] at h''
    exact h'' ▸ h'
  · rintro ⟨hv, h⟩
    exact ⟨hv, fun i hi => (hdesc hv ⟨i, hi⟩).mp (h.isLeftDescent ⟨i, hi⟩)⟩

theorem IsLongestIn.unique {J : Set B} {v v' : W} (h : IsLongestIn cs J v)
    (h' : IsLongestIn cs J v') : v = v' := by
  obtain ⟨hv, h⟩ := isLongestIn_iff.mp h
  obtain ⟨hv', h'⟩ := isLongestIn_iff.mp h'
  exact congrArg (Subtype.val : cs.parabolic J → W) (h.unique h')

/-- The left descents of the longest element of `W_J` are the elements of `J`. -/
theorem IsLongestIn.isLeftDescent_iff {J : Set B} {v : W} (h : IsLongestIn cs J v) {i : B} :
    cs.IsLeftDescent v i ↔ i ∈ J :=
  ⟨fun hi => cs.simple_mem_parabolic_iff.mp (cs.simple_mem_parabolic_of_isLeftDescent h.1 hi),
    h.2 i⟩

/-- **Longest elements below a given element.** If all elements of `J` are left descents of `w`,
then `W_J` has a longest element `v`, and `v ≤ w` in the weak order. -/
theorem exists_isLongestIn {J : Set B} (h : ∀ i ∈ J, cs.IsLeftDescent (val w) i) :
    ∃ v, IsLongestIn cs J v ∧ of cs v ≤ w := by
  obtain ⟨⟨p, q⟩, ⟨hp, hq, e⟩, -⟩ := cs.existsUnique_mem_parabolic_mul J (val w)
  simp only at hp hq e
  refine ⟨p, ⟨hp, fun i hi => ?_⟩, ?_⟩
  · have h₁ := h i hi
    rw [CoxeterSystem.IsLeftDescent, e, ← mul_assoc, cs.length_mul_of_forall_not_isLeftDescent
      (mul_mem (cs.simple_mem_parabolic hi) hp) hq,
      cs.length_mul_of_forall_not_isLeftDescent hp hq] at h₁
    rw [CoxeterSystem.IsLeftDescent]
    omega
  · have h₂ := of_le_of_mul_iff.mpr (cs.length_mul_of_forall_not_isLeftDescent hp hq)
    rwa [← e, of_val] at h₂

/-- The longest element of `W_J` lies below every element whose left descents contain `J`. -/
theorem IsLongestIn.le {J : Set B} {v : W} (hv : IsLongestIn cs J v)
    (h : ∀ i ∈ J, cs.IsLeftDescent (val w) i) : of cs v ≤ w := by
  obtain ⟨v', hv', hle⟩ := exists_isLongestIn h
  exact hv.unique hv' ▸ hle

open Classical in
/-- The longest element of `W_J` if there is one, and `1` otherwise. -/
noncomputable def longestIn (cs : CoxeterSystem M W) (J : Set B) : WeakOrder cs :=
  if h : ∃ v, IsLongestIn cs J v then of cs h.choose else ⊥

theorem isLongestIn_longestIn {J : Set B} (h : ∀ i ∈ J, i ∈ leftDescents w) :
    IsLongestIn cs J (val (longestIn cs J)) := by
  obtain ⟨v, hv, -⟩ := exists_isLongestIn fun i hi => mem_leftDescents.mp (h i hi)
  have h' : ∃ v, IsLongestIn cs J v := ⟨v, hv⟩
  rw [longestIn, dite_eq_left h']
  exact h'.choose_spec

theorem longestIn_le {J : Set B} (h : ∀ i ∈ J, i ∈ leftDescents w) : longestIn cs J ≤ w :=
  (isLongestIn_longestIn h).le fun i hi => mem_leftDescents.mp (h i hi)

theorem leftDescents_longestIn {J : Finset B} (h : J ⊆ leftDescents w) :
    leftDescents (longestIn cs (J : Set B)) = J := by
  ext i
  rw [mem_leftDescents, (isLongestIn_longestIn (J := (J : Set B)) h).isLeftDescent_iff,
    Finset.mem_coe]

theorem longestIn_le_longestIn_iff {I J : Finset B} (hI : I ⊆ leftDescents w)
    (hJ : J ⊆ leftDescents w) :
    longestIn cs (I : Set B) ≤ longestIn cs (J : Set B) ↔ I ⊆ J := by
  constructor
  · intro h
    have := leftDescents_mono h
    rwa [leftDescents_longestIn hI, leftDescents_longestIn hJ] at this
  · intro h
    refine longestIn_le fun i hi => ?_
    rw [leftDescents_longestIn hJ]
    exact h hi

/-- The longest element of `W_J` is `w` if and only if `w` is the longest element of the subgroup
given by its left descents and `J` is the set of these. -/
theorem longestIn_leftDescents_eq_iff :
    longestIn cs (leftDescents w : Set B) = w ↔ IsLongestIn cs (leftDescents w) (val w) :=
  ⟨fun h => by
    have h' := isLongestIn_longestIn (cs := cs) (w := w) (J := (leftDescents w : Set B))
      fun _ hi => hi
    rwa [h] at h', fun h => val.injective ((isLongestIn_longestIn fun _ hi => hi).unique h)⟩

/-! ### The homotopy type of the open intervals -/

theorem longestIn_mem_Ioo {I : Finset B} (hI : I ⊆ leftDescents w) (hne : I.Nonempty)
    (h : longestIn cs (I : Set B) ≠ w) : longestIn cs (I : Set B) ∈ Set.Ioo ⊥ w := by
  refine ⟨bot_lt_iff_ne_bot.mpr fun e => ?_, lt_of_le_of_ne (longestIn_le hI) h⟩
  have := leftDescents_longestIn hI
  rw [e, leftDescents_eq_empty_iff.mpr rfl] at this
  exact hne.ne_empty this.symm

theorem leftDescents_nonempty (h : ⊥ < w) : (leftDescents w).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun e => h.ne' (leftDescents_eq_empty_iff.mp e)

/-- **Contractible intervals above `1`**: if `w ≠ 1` is not the longest element of a standard
parabolic subgroup, the order complex of the elements strictly between `1` and `w` is
contractible. -/
theorem contractibleSpace_Ioo_bot (hw : w ≠ ⊥) (h : ¬ IsLongestIn cs (leftDescents w) (val w)) :
    ContractibleSpace (orderComplex (Set.Ioo (⊥ : WeakOrder cs) w)).Realization := by
  let A := {I : Finset B // I.Nonempty ∧ I ⊆ leftDescents w}
  have hne : ∀ I : A, longestIn cs (I.1 : Set B) ≠ w := fun I e => by
    have h₁ := leftDescents_longestIn I.2.2
    rw [e] at h₁
    have h₂ : longestIn cs (leftDescents w : Set B) = w := by rw [h₁, e]
    exact h (longestIn_leftDescents_eq_iff.mp h₂)
  have : ContractibleSpace (orderComplex A).Realization :=
    Nerve.contractibleSpace_realization_orderComplex_of_forall_le
      ⟨leftDescents w, leftDescents_nonempty (bot_lt_iff_ne_bot.mpr hw), subset_rfl⟩
      fun I => I.2.2
  let f : A →o Set.Ioo (⊥ : WeakOrder cs) w :=
    ⟨fun I => ⟨longestIn cs (I.1 : Set B), longestIn_mem_Ioo I.2.2 I.2.1 (hne I)⟩,
      fun I J hIJ => (longestIn_le_longestIn_iff I.2.2 J.2.2).mpr hIJ⟩
  let g : Set.Ioo (⊥ : WeakOrder cs) w →o A :=
    ⟨fun x => ⟨leftDescents x.1, leftDescents_nonempty x.2.1, leftDescents_mono x.2.2.le⟩,
      fun x y hxy => leftDescents_mono hxy⟩
  exact Nerve.contractibleSpace_orderComplex_of_ge f g fun x => longestIn_le fun _ hi => hi

/-- If `w` is the longest element of a standard parabolic subgroup with the set `J` of simple
reflections, the poset of the elements strictly between `1` and `w` has the homotopy type of the
poset of the nonempty proper subsets of `J`. -/
theorem nonempty_homotopyEquiv_face_simplexBoundary
    (h : IsLongestIn cs (leftDescents w) (val w)) :
    Nonempty ((orderComplex (Set.Ioo (⊥ : WeakOrder cs) w)).Realization ≃ₕ
      (orderComplex (Face (simplexBoundary (leftDescents w)))).Realization) := by
  classical
  have hF : ∀ I : Face (simplexBoundary (leftDescents w)), I.1.Nonempty ∧ I.1 ⊂ leftDescents w :=
    fun I => mem_simplexBoundary.mp I.2
  have hw := longestIn_leftDescents_eq_iff.mpr h
  let e : Face (simplexBoundary (leftDescents w)) ↪o Set.Ioo (⊥ : WeakOrder cs) w :=
    OrderEmbedding.ofMapLEIff (fun I => ⟨longestIn cs (I.1 : Set B),
        longestIn_mem_Ioo (hF I).2.1 (hF I).1 fun e => (hF I).2.ne (by
          rw [← leftDescents_longestIn (hF I).2.1, e])⟩)
      fun I J => longestIn_le_longestIn_iff (hF I).2.1 (hF J).2.1
  let ρ : Set.Ioo (⊥ : WeakOrder cs) w →o Face (simplexBoundary (leftDescents w)) :=
    ⟨fun x => ⟨leftDescents x.1, mem_simplexBoundary.mpr ⟨leftDescents_nonempty x.2.1,
        (leftDescents_mono x.2.2.le).ssubset_of_ne fun e => x.2.2.not_ge
          (hw.ge.trans (longestIn_le fun _ hi => e.symm ▸ hi))⟩⟩,
      fun x y hxy => leftDescents_mono hxy⟩
  have hret : Nerve.ClosureRetraction e ρ := ⟨fun I =>
    Subtype.ext (leftDescents_longestIn (hF I).2.1), OrderHom.id, fun _ => le_rfl, fun _ => rfl,
    fun x => longestIn_le fun _ hi => hi, fun _ => rfl⟩
  exact ⟨hret.homotopyRetraction.homotopyEquiv⟩

/-- **Spherical intervals above `1`**: if `w` is the longest element of a standard parabolic
subgroup with `n + 2` simple reflections, the order complex of the elements strictly between `1` and
`w` is homotopy equivalent to the sphere of dimension `n`. -/
theorem nonempty_homotopyEquiv_sphere_Ioo_bot {J : Finset B} {n : ℕ} (hJ : J.card = n + 2)
    (h : IsLongestIn cs J (val w)) :
    Nonempty ((orderComplex (Set.Ioo (⊥ : WeakOrder cs) w)).Realization ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  classical
  have hJ' : leftDescents w = J := by
    ext i
    rw [mem_leftDescents, h.isLeftDescent_iff, Finset.mem_coe]
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_face_simplexBoundary (w := w) (hJ' ▸ h)
  obtain ⟨e₂⟩ := (isCombinatorialSphere_simplexBoundary (n := n)
    (V := leftDescents w) (hJ' ▸ hJ)).nonempty_homeomorph_sphere (le_top _)
  exact ⟨e₁.trans ((Nerve.orderComplexFaceHomeomorph _).trans e₂).toHomotopyEquiv⟩

/-- **Contractible intervals of the weak order** (Björner). Let `u < w`. If `u⁻¹ w` is not the
longest element of a standard parabolic subgroup, the order complex of the open interval between `u`
and `w` is contractible. -/
theorem contractibleSpace_Ioo (h : u < w)
    (hw : ∀ J : Finset B, ¬ IsLongestIn cs J ((val u)⁻¹ * val w)) :
    ContractibleSpace (orderComplex (Set.Ioo u w)).Realization := by
  classical
  have := contractibleSpace_Ioo_bot (w := of cs ((val u)⁻¹ * val w))
    (fun e => h.ne (val.injective (inv_mul_eq_one.mp (congrArg val e)))) (hw _)
  exact (Nerve.orderComplexHomeomorphOfOrderIso (iooOrderIso h.le)).contractibleSpace

/-- **Spherical intervals of the weak order** (Björner). Let `u ≤ w`. If `u⁻¹ w` is the longest
element of a standard parabolic subgroup `W_J` with `|J| = n + 2`, the order complex of the open
interval between `u` and `w` is homotopy equivalent to the sphere of dimension `n`. -/
theorem nonempty_homotopyEquiv_sphere_Ioo (h : u ≤ w) {J : Finset B} {n : ℕ} (hJ : J.card = n + 2)
    (hw : IsLongestIn cs J ((val u)⁻¹ * val w)) :
    Nonempty ((orderComplex (Set.Ioo u w)).Realization ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  classical
  obtain ⟨e⟩ := nonempty_homotopyEquiv_sphere_Ioo_bot (w := of cs ((val u)⁻¹ * val w)) hJ hw
  exact ⟨(Nerve.orderComplexHomeomorphOfOrderIso (iooOrderIso h)).toHomotopyEquiv.trans e⟩

/-- The longest element of a finite Coxeter group is the greatest element of the weak order. -/
theorem le_of_isLongest {w₀ : W} (hw : cs.IsLongest w₀) (x : WeakOrder cs) : x ≤ of cs w₀ := by
  have h := hw.length_mul_add_length (val x)⁻¹
  rw [cs.length_inv] at h
  rw [le_iff, val_of]
  omega

/-- **The weak order of a finite Coxeter group** with `n + 2` simple reflections: the order complex
of the elements different from `1` and the longest element `w₀` is homotopy equivalent to the sphere
of dimension `n`. -/
theorem nonempty_homotopyEquiv_sphere_of_isLongest [Fintype B] {w₀ : W} (hw : cs.IsLongest w₀)
    {n : ℕ} (hn : Fintype.card B = n + 2) :
    Nonempty ((orderComplex {x : WeakOrder cs // val x ≠ 1 ∧ val x ≠ w₀}).Realization ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have hlong : IsLongestIn cs ((Finset.univ : Finset B) : Set B) (val (of cs w₀)) :=
    ⟨by rw [Finset.coe_univ, cs.parabolic_univ]; trivial, fun i _ => hw.isLeftDescent i⟩
  have h : Set.Ioo (⊥ : WeakOrder cs) (of cs w₀) = {x | val x ≠ 1 ∧ val x ≠ w₀} := by
    ext x
    refine and_congr (bot_lt_iff_ne_bot.trans (val.injective.ne_iff (y := ⊥)).symm) ?_
    exact ⟨fun h e => h.ne (val.injective e), fun h => lt_of_le_of_ne
      (le_of_isLongest hw x) fun e => h (congrArg val e)⟩
  have h' := nonempty_homotopyEquiv_sphere_Ioo_bot (w := of cs w₀)
    (Finset.card_univ.trans hn) hlong
  rw [h] at h'
  exact h'

/-! ### The Möbius function -/

section Moebius

variable [DecidableEq (WeakOrder cs)]

open Finset in
/-- The sum of `(-1)^|J|` over the longest elements `w₀(J)` below `y` is zero for `y ≠ 1`. -/
theorem sum_neg_one_pow_leftDescents (y : WeakOrder cs) [DecidablePred fun x : WeakOrder cs =>
    IsLongestIn cs (leftDescents x) (val x)] :
    ∑ x ∈ Icc ⊥ y, (if IsLongestIn cs (leftDescents x) (val x) then
      (-1 : ℤ) ^ (leftDescents x).card else 0) = if ⊥ = y then 1 else 0 := by
  classical
  rw [← sum_filter]
  have h : ∑ x ∈ Icc ⊥ y with IsLongestIn cs (leftDescents x) (val x),
      (-1 : ℤ) ^ (leftDescents x).card = ∑ I ∈ (leftDescents y).powerset, (-1 : ℤ) ^ I.card := by
    refine sum_nbij' leftDescents (fun I => longestIn cs (I : Set B)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      exact mem_powerset.mpr (leftDescents_mono (mem_Icc.mp (mem_filter.mp hx).1).2)
    · intro I hI
      rw [mem_powerset] at hI
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨bot_le, longestIn_le hI⟩, ?_⟩
      rw [leftDescents_longestIn hI]
      exact isLongestIn_longestIn hI
    · intro x hx
      exact longestIn_leftDescents_eq_iff.mpr (mem_filter.mp hx).2
    · intro I hI
      exact leftDescents_longestIn (mem_powerset.mp hI)
    · intro x hx
      rfl
  rw [h, sum_powerset_neg_one_pow_card]
  refine if_congr ?_ rfl rfl
  rw [leftDescents_eq_empty_iff, eq_comm]

open Finset Classical in
/-- **The Möbius function of the weak order.** -/
theorem mu_eq_ite (h : u ≤ w) : IncidenceAlgebra.mu ℤ u w =
    if IsLongestIn cs (leftDescents (of cs ((val u)⁻¹ * val w))) ((val u)⁻¹ * val w) then
      (-1) ^ (leftDescents (of cs ((val u)⁻¹ * val w))).card else 0 := by
  induction hn : cs.length (val w) using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    let g : WeakOrder cs → ℤ := fun x => if IsLongestIn cs (leftDescents x) (val x) then
      (-1 : ℤ) ^ (leftDescents x).card else 0
    -- the sums over the closed interval and the translated interval agree
    have hsum : ∑ x ∈ Icc u w, g (of cs ((val u)⁻¹ * val x)) =
        ∑ x ∈ Icc ⊥ (of cs ((val u)⁻¹ * val w)), g x := by
      refine sum_nbij' (fun x => of cs ((val u)⁻¹ * val x)) (fun x => of cs (val u * val x))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        exact mem_Icc.mpr ⟨bot_le, (inv_mul_le_inv_mul_iff h).mpr (mem_Icc.mp hx)⟩
      · intro x hx
        refine mem_Icc.mpr ((inv_mul_le_inv_mul_iff h).mp ?_)
        simpa using (mem_Icc.mp hx).2
      · intro x _
        simp
      · intro x _
        simp
      · intro x _
        rfl
    have h₁ := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) u w
    have h₂ := hsum.trans (sum_neg_one_pow_leftDescents (of cs ((val u)⁻¹ * val w)))
    have h₃ : (⊥ = of cs ((val u)⁻¹ * val w)) ↔ u = w :=
      ⟨fun e => val.injective (inv_mul_eq_one.mp (congrArg val e).symm), fun e => by
        subst e
        exact val.injective (inv_mul_cancel (val u)).symm⟩
    rw [if_congr h₃ rfl rfl] at h₂
    have h₄ := h₁.trans h₂.symm
    rw [← insert_right_Ico h, sum_insert right_notMem_Ico, sum_insert right_notMem_Ico] at h₄
    have h₅ : ∑ x ∈ Ico u w, IncidenceAlgebra.mu ℤ u x =
        ∑ x ∈ Ico u w, g (of cs ((val u)⁻¹ * val x)) := sum_congr rfl fun x hx =>
      ih _ (length_strictMono (mem_Ico.mp hx).2) (mem_Ico.mp hx).1 rfl
    rw [h₅] at h₄
    exact add_right_cancel h₄

/-- **The Möbius function of the weak order** (Björner): the value is `(-1)^|J|` if `u⁻¹ w` is the
longest element of `W_J`. -/
theorem mu_eq_neg_one_pow (h : u ≤ w) {J : Finset B}
    (hw : IsLongestIn cs J ((val u)⁻¹ * val w)) : IncidenceAlgebra.mu ℤ u w = (-1) ^ J.card := by
  classical
  have hJ : leftDescents (of cs ((val u)⁻¹ * val w)) = J := by
    ext i
    rw [mem_leftDescents, val_of, hw.isLeftDescent_iff, Finset.mem_coe]
  rw [mu_eq_ite h, hJ, ite_eq_left hw]

/-- **The Möbius function of the weak order** (Björner): the value is `0` if `u⁻¹ w` is not the
longest element of a standard parabolic subgroup. -/
theorem mu_eq_zero (h : u ≤ w) (hw : ∀ J : Finset B, ¬ IsLongestIn cs J ((val u)⁻¹ * val w)) :
    IncidenceAlgebra.mu ℤ u w = 0 := by
  classical
  rw [mu_eq_ite h, ite_eq_right (hw _)]

end Moebius

end WeakOrder

end TopComb
