module

public import TopComb.Mackey.Localization

/-!
# Exactness of the Mackey functor Amitsur complexes

T. tom Dieck, *Transformation Groups*, IV (10.4)–(10.6), finite groups.
We include the augmentation as degree zero. Restriction (resp. transfer) along the
first projection contracts the transfer (resp. restriction) complex up to multiplication
by the class of the finite G-set. Inverting that class gives exactness in all degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace TopComb.MackeyFunctor.Amitsur

open BurnsideRing

universe u

variable {G : Type u} [Group G] (T : Action FintypeCat.{u} G)

/-- The product S × T as a fibre square over the point. -/
abbrev times (S : Action FintypeCat.{u} G) := pullback (terminal.from S) (terminal.from T)

abbrev drop (S : Action FintypeCat.{u} G) : times T S ⟶ S :=
  pullback.fst (terminal.from S) (terminal.from T)

abbrev head (S : Action FintypeCat.{u} G) : times T S ⟶ T :=
  pullback.snd (terminal.from S) (terminal.from T)

variable {S U V : Action FintypeCat.{u} G}

/-- Product of a map with the identity on T. -/
def timesMap (f : S ⟶ U) : times T S ⟶ times T U :=
  pullback.lift (drop T S ≫ f) (head T S) (terminal.hom_ext _ _)

lemma timesMap_drop (f : S ⟶ U) : timesMap T f ≫ drop T U = drop T S ≫ f :=
  pullback.lift_fst _ _ _

lemma timesMap_head (f : S ⟶ U) : timesMap T f ≫ head T U = head T S :=
  pullback.lift_snd _ _ _

lemma timesMap_comp (f : S ⟶ U) (g : U ⟶ V) :
    timesMap T (f ≫ g) = timesMap T f ≫ timesMap T g := by
  apply pullback.hom_ext
  · change _ ≫ drop T V = _ ≫ drop T V
    rw [timesMap_drop, Category.assoc, timesMap_drop, ← Category.assoc (timesMap T f), timesMap_drop,
      Category.assoc]
  · change _ ≫ head T V = _ ≫ head T V
    rw [timesMap_head, Category.assoc, timesMap_head, timesMap_head]

lemma isPullback_drop (f : S ⟶ U) : IsPullback (timesMap T f) (drop T S) (drop T U) f := by
  apply IsPullback.of_right _ (timesMap_drop T f)
    (IsPullback.of_hasPullback (terminal.from U) (terminal.from T)).flip
  rw [show timesMap T f ≫ pullback.snd (terminal.from U) (terminal.from T) =
    head T S from timesMap_head T f, terminal.comp_from]
  exact (IsPullback.of_hasPullback (terminal.from S) (terminal.from T)).flip

variable [Finite G]

/-- The powers Tⁿ, starting with the point. -/
def power : ℕ → Action FintypeCat.{u} G
  | 0 => point G
  | n + 1 => times T (power n)

/-- The i-th face deletes coordinate i. -/
def face : ∀ {n : ℕ}, Fin (n + 1) → (power T (n + 1) ⟶ power T n)
  | 0, _ => drop T (power T 0)
  | n + 1, i => Fin.cases (drop T (power T (n + 1))) (fun j => timesMap T (face j)) i

lemma face_zero (n : ℕ) : face T (0 : Fin (n + 1)) = drop T (power T n) := by
  cases n <;> rfl

lemma face_succ {n : ℕ} (i : Fin (n + 1)) :
    face T i.succ = timesMap T (face T i) := rfl

lemma face_comp {n : ℕ} (i j : Fin (n + 1)) (h : j ≤ i) :
    face T j.castSucc ≫ face T i = face T i.succ ≫ face T j := by
  induction n with
  | zero =>
    exact terminal.hom_ext _ _
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, face_zero, face_zero, face_succ]
      exact (timesMap_drop T (face T i)).symm
    | succ j =>
      cases i using Fin.cases with
      | zero => exact False.elim (Nat.not_succ_le_zero j.val h)
      | succ i =>
        rw [Fin.castSucc_succ, face_succ, face_succ, face_succ, face_succ]
        exact (timesMap_comp T _ _).symm.trans ((congrArg (timesMap T)
          (ih i j (Fin.succ_le_succ_iff.mp h))).trans (timesMap_comp T _ _))

lemma isPullback_face {n : ℕ} (i : Fin (n + 1)) :
    IsPullback (face T i.succ) (face T 0) (face T 0) (face T i) := by
  rw [face_succ, face_zero, face_zero]
  exact isPullback_drop T _

/-- Cancellation of the two orders of deleting distinct coordinates, using the index
bijection in Mathlib’s alternating face map complex. -/
lemma alternating_sum_eq_zero (R : Type*) [CommRing R] {A : Type*} [AddCommGroup A] [Module R A] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 2) → A)
    (hf : ∀ (i j : Fin (n + 1)), j ≤ i → f i j.castSucc = f j i.succ) :
    ∑ i, ∑ j, ((-1 : R) ^ i.val * (-1) ^ j.val) • f i j = 0 := by
  let S : Finset (Fin (n + 1) × Fin (n + 2)) := {ij | ij.2.val ≤ ij.1.val}
  rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_add_sum_compl S,
    ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let σ : ∀ ij, ij ∈ S → Fin (n + 1) × Fin (n + 2) :=
    fun ij h => (ij.2.castLT (lt_of_le_of_lt (Finset.mem_filter.mp h).2 ij.1.isLt), ij.1.succ)
  apply Finset.sum_bij σ
  · intro ij hij
    simpa [S, σ] using hij
  · rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl h
    rw [Prod.mk_inj]
    exact ⟨by simpa [σ] using congrArg Prod.snd h, by
      simpa [σ] using congrArg (fun ij => ij.1.castSucc) h⟩
  · rintro ⟨i, j⟩ hij
    simp [S] at hij
    refine ⟨(j.pred (by rintro rfl; exact Nat.not_lt_zero _ hij), i.castSucc), ?_, ?_⟩
    · simpa [S] using Nat.le_sub_one_of_lt hij
    · simp [σ]
  · rintro ⟨i, j⟩ hij
    let k := j.castLT (lt_of_le_of_lt (Finset.mem_filter.mp hij).2 i.isLt)
    have hk : k ≤ i := (Finset.mem_filter.mp hij).2
    change _ • f i k.castSucc = -(_ • f k i.succ)
    rw [hf i k hk]
    simp only [σ, Fin.val_succ, Fin.val_castLT, pow_succ, mul_one, mul_neg,
      neg_smul, neg_neg]
    rw [mul_comm]

variable (M : MackeyFunctor.{u, u, u} G) (D : Submonoid (BurnsideRing G))

/-- IV (10.4), the transfer differential. -/
def boundary (n : ℕ) :
    M.locValue D (power T (n + 1)) →ₗ[Localization D] M.locValue D (power T n) :=
  ∑ i : Fin (n + 1), (-1 : Localization D) ^ i.val • M.locPush D (face T i)

/-- IV (10.4), the restriction differential. -/
def coboundary (n : ℕ) :
    M.locValue D (power T n) →ₗ[Localization D] M.locValue D (power T (n + 1)) :=
  ∑ i : Fin (n + 1), (-1 : Localization D) ^ i.val • M.locPull D (face T i)

lemma boundary_apply (n : ℕ) (x : M.locValue D (power T (n + 1))) :
    boundary T M D n x =
      ∑ i : Fin (n + 1), (-1 : Localization D) ^ i.val • M.locPush D (face T i) x := by
  simp only [boundary, LinearMap.sum_apply, LinearMap.smul_apply]

lemma coboundary_apply (n : ℕ) (x : M.locValue D (power T n)) :
    coboundary T M D n x =
      ∑ i : Fin (n + 1), (-1 : Localization D) ^ i.val • M.locPull D (face T i) x := by
  simp only [coboundary, LinearMap.sum_apply, LinearMap.smul_apply]

lemma locPush_face_comp {n : ℕ} (i j : Fin (n + 1)) (h : j ≤ i)
    (x : M.locValue D (power T (n + 2))) :
    M.locPush D (face T i) (M.locPush D (face T j.castSucc) x) =
      M.locPush D (face T j) (M.locPush D (face T i.succ) x) := by
  induction x using LocalizedModule.induction_on with
  | h x d =>
    simp only [locPush, LocalizedModule.map_mk]
    apply congrArg (fun y => LocalizedModule.mk y d)
    change M.push (face T i) (M.push (face T j.castSucc) x) =
      M.push (face T j) (M.push (face T i.succ) x)
    rw [← push_comp_apply, ← push_comp_apply, face_comp T i j h]

lemma locPull_face_comp {n : ℕ} (i j : Fin (n + 1)) (h : j ≤ i)
    (x : M.locValue D (power T n)) :
    M.locPull D (face T j.castSucc) (M.locPull D (face T i) x) =
      M.locPull D (face T i.succ) (M.locPull D (face T j) x) := by
  induction x using LocalizedModule.induction_on with
  | h x d =>
    simp only [locPull, LocalizedModule.map_mk]
    apply congrArg (fun y => LocalizedModule.mk y d)
    change M.pull (face T j.castSucc) (M.pull (face T i) x) =
      M.pull (face T i.succ) (M.pull (face T j) x)
    rw [← pull_comp_apply, ← pull_comp_apply, face_comp T i j h]

theorem boundary_squared (n : ℕ) (x : M.locValue D (power T (n + 2))) :
    boundary T M D n (boundary T M D (n + 1) x) = 0 := by
  simp only [boundary_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hm (i : Fin (n + 1)) (j : Fin (n + 2)) : (-1 : Localization D) ^ j.val * (-1) ^ i.val =
      (-1 : Localization D) ^ i.val * (-1) ^ j.val := mul_comm _ _
  simp_rw [hm]
  exact alternating_sum_eq_zero (Localization D)
    (fun i j => M.locPush D (face T i) (M.locPush D (face T j) x))
    (fun i j h => locPush_face_comp T M D i j h x)

theorem coboundary_squared (n : ℕ) (x : M.locValue D (power T n)) :
    coboundary T M D (n + 1) (coboundary T M D n x) = 0 := by
  simp only [coboundary_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  exact alternating_sum_eq_zero (Localization D)
    (fun i j => M.locPull D (face T j) (M.locPull D (face T i) x))
    (fun i j h => locPull_face_comp T M D i j h x)

open BurnsideOver BurnsideCat

lemma scalarsAt_face_zero (n : ℕ) :
    scalarsAt (power T n) (classOf T.V) =
      classOver (power T (n + 1)).V (toHom (face T 0)) := by
  rw [← pull_scalarsAt (terminal.from (power T n)), scalarsAt_point_classOf,
    pull_classOver_pullback, face_zero]
  rfl

lemma scalarsAt_face {n : ℕ} (i : Fin (n + 1)) :
    scalarsAt (power T n) (classOf T.V) =
      classOver (power T (n + 1)).V (toHom (face T i)) := by
  induction n with
  | zero =>
    rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))]
    exact scalarsAt_face_zero T 0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact scalarsAt_face_zero T (n + 1)
    | succ i =>
      rw [← pull_scalarsAt (face T (0 : Fin (n + 1))), ih i, pull_classOver]
      exact classOver_congr (pullbackEquiv (isPullback_face T i)) fun _ => rfl

/-- IV (10.5) for every coordinate projection in the complexes. -/
theorem push_pull_face {n : ℕ} (i : Fin (n + 1)) (x : M.obj (power T n)) :
    M.push (face T i) (M.pull (face T i) x) = classOf (G := G) T.V • x := by
  change _ = M.burnsideAct _ (scalarsAt (power T n) (classOf T.V)) x
  rw [scalarsAt_face T i, burnsideAct_classOver]
  rfl

/-- IV (10.5) for the first face in every degree. -/
theorem push_pull_zero (n : ℕ) (x : M.locValue D (power T n)) :
    M.locPush D (face T (0 : Fin (n + 1))) (M.locPull D (face T 0) x) =
      algebraMap (BurnsideRing G) (Localization D) (classOf T.V) • x := by
  rw [face_zero]
  exact M.locPush_locPull_fst D T x

/-- The restriction along the first face contracts the transfer complex up to [T]. -/
theorem boundary_homotopy (n : ℕ) (x : M.locValue D (power T (n + 1))) :
    boundary T M D (n + 1) (M.locPull D (face T 0) x) +
      M.locPull D (face T 0) (boundary T M D n x) =
      algebraMap (BurnsideRing G) (Localization D) (classOf T.V) • x := by
  rw [boundary_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, push_pull_zero,
    boundary_apply, map_sum, add_assoc]
  rw [add_eq_left]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, locMackey M D (isPullback_face T i), Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, neg_add_cancel]

/-- The transfer along the first face contracts the restriction complex up to [T]. -/
theorem coboundary_homotopy (n : ℕ) (x : M.locValue D (power T (n + 1))) :
    M.locPush D (face T 0) (coboundary T M D (n + 1) x) +
      coboundary T M D n (M.locPush D (face T 0) x) =
      algebraMap (BurnsideRing G) (Localization D) (classOf T.V) • x := by
  rw [coboundary_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, map_add,
    push_pull_zero, coboundary_apply, map_sum, add_assoc]
  rw [add_eq_left]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, locMackey M D (isPullback_face T i).flip, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, neg_add_cancel]

variable (hT : classOf (G := G) T.V ∈ D)
include hT

/-- IV (10.6), transfer complex, at every positive power of T. -/
theorem exact_boundary (n : ℕ) :
    Function.Exact (boundary T M D (n + 1)) (boundary T M D n) := by
  intro x
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := (IsLocalization.map_units (Localization D) (⟨_, hT⟩ : D)).exists_left_inv
    change w * algebraMap (BurnsideRing G) (Localization D) (classOf T.V) = 1 at hw
    have h := boundary_homotopy T M D n x
    rw [hx, map_zero, add_zero] at h
    refine ⟨w • M.locPull D (face T 0) x, ?_⟩
    rw [map_smul, h, ← mul_smul, hw, one_smul]
  · rintro ⟨z, rfl⟩
    exact boundary_squared T M D n z

/-- IV (10.6), restriction complex, at every positive power of T. -/
theorem exact_coboundary (n : ℕ) :
    Function.Exact (coboundary T M D n) (coboundary T M D (n + 1)) := by
  intro x
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := (IsLocalization.map_units (Localization D) (⟨_, hT⟩ : D)).exists_left_inv
    change w * algebraMap (BurnsideRing G) (Localization D) (classOf T.V) = 1 at hw
    have h := coboundary_homotopy T M D n x
    rw [hx, map_zero, zero_add] at h
    refine ⟨w • M.locPush D (face T 0) x, ?_⟩
    rw [map_smul, h, ← mul_smul, hw, one_smul]
  · rintro ⟨z, rfl⟩
    exact coboundary_squared T M D n z

/-- IV (10.6) at the augmentation terms. -/
theorem exact_augmentation :
    Function.Surjective (boundary T M D 0) ∧ Function.Injective (coboundary T M D 0) := by
  have h (x : M.locValue D (power T 0)) :
      boundary T M D 0 (coboundary T M D 0 x) =
        algebraMap (BurnsideRing G) (Localization D) (classOf T.V) • x := by
    rw [boundary_apply, coboundary_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, pow_zero, one_smul,
      push_pull_zero]
  have hu : Function.Bijective (fun x : M.locValue D (power T 0) =>
      algebraMap (BurnsideRing G) (Localization D) (classOf T.V) • x) :=
    (IsLocalization.map_units (Localization D) (⟨_, hT⟩ : D)).smul_bijective
  constructor
  · intro x
    obtain ⟨y, hy⟩ := hu.2 x
    exact ⟨coboundary T M D 0 y, (h y).trans hy⟩
  · intro x y hxy
    apply hu.1
    exact (h x).symm.trans ((congrArg (boundary T M D 0) hxy).trans (h y))

end TopComb.MackeyFunctor.Amitsur
