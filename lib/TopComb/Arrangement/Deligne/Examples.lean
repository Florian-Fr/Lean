module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TopComb.Arrangement.Zaslavsky.Graphic
public import TopComb.Arrangement.Deligne.SimplicialArrangement

/-!
# Examples of simplicial arrangements

## Main results

* `AffineArrangement.isSimplicial_of_linearIndependent`: linearly independent forms give a
  simplicial arrangement; this is the Boolean arrangement for the coordinate forms;
* `AffineArrangement.isSimplicial_of_finrank_le_two`: every arrangement in a vector space of
  dimension at most `2` is simplicial;
* `AffineArrangement.isSimplicial_pairForm_braidPairs`: the braid arrangement is simplicial;
* `AffineArrangement.IsSimplicial.localization`: the hyperplanes of a simplicial arrangement through
  a point form a simplicial arrangement;
* `AffineArrangement.IsSimplicial.restrict`: a simplicial arrangement induces a simplicial
  arrangement on every intersection of its hyperplanes.

## References

* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
* P. Orlik, H. Terao, *Arrangements of Hyperplanes*, Springer, 1992.
-/

@[expose] public section

open Set
open scoped TopComb.SignVector

namespace TopComb.AffineArrangement

variable {ι K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {l : ι → V →ₗ[K] K}

/-- **The Boolean arrangement.** Linearly independent forms give a simplicial arrangement. -/
theorem isSimplicial_of_linearIndependent (h : LinearIndependent K l) : IsSimplicial l :=
  fun _ _ => ⟨univ, linearIndepOn_univ_iff.2 h, fun _ hy i => hy i (mem_univ i)⟩

omit [LinearOrder K] in
/-- Forms with a dual family of vectors are linearly independent. -/
theorem linearIndepOn_of_dual_vectors {J : Set ι} (v : ι → V) (h : ∀ j ∈ J, l j (v j) ≠ 0)
    (h' : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → l i (v j) = 0) : LinearIndepOn K l J := by
  rw [LinearIndepOn, linearIndependent_iff']
  intro s g hg j hj
  have h1 := LinearMap.congr_fun hg (v j)
  rw [LinearMap.sum_apply, Finset.sum_eq_single j] at h1
  · exact (mul_eq_zero.1 h1).resolve_right (h j j.2)
  · intro i _ hij
    rw [LinearMap.smul_apply, h' i i.2 j j.2 fun h2 => hij (Subtype.ext h2), smul_zero]
  · exact fun h2 => absurd hj h2

variable [IsStrictOrderedRing K]

theorem sign_eq_iff_mul_pos {a b : K} (h : b ≠ 0) :
    SignType.sign a = SignType.sign b ↔ 0 < a * b := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [sign_neg h1, sign_eq_neg_one_iff]
    exact ⟨fun h2 => mul_pos_of_neg_of_neg h2 h1, fun h2 => neg_of_mul_pos_left h2 h1.le⟩
  · rw [sign_pos h1, sign_eq_one_iff, mul_pos_iff_of_pos_right h1]

/-- **Every arrangement in a vector space of dimension at most two is simplicial.** -/
theorem isSimplicial_of_finrank_le_two [Finite ι] [FiniteDimensional K V]
    (h : Module.finrank K V ≤ 2) : IsSimplicial l := by
  classical
  have := Fintype.ofFinite ι
  intro x hx
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨∅, linearIndepOn_empty _ _, fun _ _ i => isEmptyElim i⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx i₀ (map_zero _)
  -- a vector `w` that spans the space together with `x`
  obtain ⟨w, hw⟩ : ∃ w : V, ∀ y, ∃ a b : K, y = a • x + b • w := by
    have h1 := (Submodule.span K {x}).finrank_quotient_add_finrank
    rw [finrank_span_singleton hx0] at h1
    obtain ⟨w', hw'⟩ := finrank_le_one_iff.1
      (show Module.finrank K (V ⧸ Submodule.span K {x}) ≤ 1 by omega)
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w'
    refine ⟨w, fun y => ?_⟩
    obtain ⟨b, hb⟩ := hw' (Submodule.mkQ _ y)
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, eq_comm, Submodule.Quotient.eq,
      Submodule.mem_span_singleton] at hb
    obtain ⟨a, ha⟩ := hb
    exact ⟨a, b, by rw [ha, sub_add_cancel]⟩
  let r : ι → K := fun i => l i w / l i x
  have hl : ∀ i a b, l i (a • x + b • w) = l i x * (a + b * r i) := fun i a b => by
    simp only [r, map_add, map_smul, smul_eq_mul]
    field_simp [hx i]
  have hsign : ∀ i a b, SignType.sign (l i (a • x + b • w)) = SignType.sign (l i x) ↔
      0 < a + b * r i := fun i a b => by
    rw [sign_eq_iff_mul_pos (hx i), hl,
      show l i x * (a + b * r i) * l i x = (l i x * l i x) * (a + b * r i) by ring]
    exact mul_pos_iff_of_pos_left (mul_self_pos.2 (hx i))
  obtain ⟨p, -, hp⟩ := Finset.univ.exists_min_image r ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨q, -, hq⟩ := Finset.univ.exists_max_image r ⟨i₀, Finset.mem_univ _⟩
  have hdet : ∀ y, (∀ j ∈ ({p, q} : Set ι), SignType.sign (l j y) = SignType.sign (l j x)) →
      ∀ i, SignType.sign (l i y) = SignType.sign (l i x) := by
    intro y hy i
    obtain ⟨a, b, rfl⟩ := hw y
    have h1 := (hsign _ _ _).1 (hy p (by simp))
    have h2 := (hsign _ _ _).1 (hy q (by simp))
    refine (hsign _ _ _).2 ?_
    have h3 := hp i (Finset.mem_univ _)
    have h4 := hq i (Finset.mem_univ _)
    rcases le_total 0 b with hb | hb
    · nlinarith [mul_le_mul_of_nonneg_left h3 hb]
    · nlinarith [mul_le_mul_of_nonpos_left h4 hb]
  rcases eq_or_ne (r p) (r q) with h0 | h0
  · refine ⟨{p}, ?_, fun y hy => hdet y ?_⟩
    · refine linearIndepOn_of_dual_vectors (fun _ => x) (fun j _ => hx j) ?_
      rintro i rfl j rfl h
      exact absurd rfl h
    · have h1 : ∀ i, r i = r p := fun i =>
        le_antisymm (h0 ▸ hq i (Finset.mem_univ _)) (hp i (Finset.mem_univ _))
      rintro j -
      obtain ⟨a, b, rfl⟩ := hw y
      have h2 := (hsign _ _ _).1 (hy p rfl)
      exact (hsign _ _ _).2 (by rwa [h1])
  · refine ⟨{p, q}, ?_, hdet⟩
    refine linearIndepOn_of_dual_vectors
      (fun j => if j = p then (-r q) • x + (1 : K) • w else (-r p) • x + (1 : K) • w) ?_ ?_
    · rintro j (rfl | rfl)
      · rw [ite_eq_left rfl, hl]
        exact mul_ne_zero (hx _) (by intro h2; exact h0 (by linarith))
      · rw [ite_eq_right (fun h2 => h0 (by rw [h2])), hl]
        exact mul_ne_zero (hx _) (by intro h2; exact h0 (by linarith))
    · rintro i (rfl | rfl) j (rfl | rfl) hij
      · exact absurd rfl hij
      · rw [ite_eq_right hij.symm, hl]
        simp
      · rw [ite_eq_left rfl, hl]
        simp
      · exact absurd rfl hij

/-! ### The braid arrangement -/

omit [Field K] [IsStrictOrderedRing K] in
private theorem le_iff_of_consecutive {W : Type*} {x : W → K} (hinj : Function.Injective x)
    {a b c d : W} (hab : x a < x b) (hcd : x c < x d) (h : ∀ e, ¬ (x a < x e ∧ x e < x b))
    (h' : ∀ e, ¬ (x c < x e ∧ x e < x d)) (hne : ¬ (a = c ∧ b = d)) : x d ≤ x a ↔ x d ≤ x b := by
  refine ⟨fun h1 => h1.trans hab.le, fun h1 => ?_⟩
  by_contra! h2
  have h3 : x b ≤ x d := le_of_not_gt fun h3 => h d ⟨h2, h3⟩
  have h4 : b = d := hinj (le_antisymm h3 h1)
  subst h4
  have h5 : x c ≤ x a := le_of_not_gt fun h5 => h c ⟨h5, hcd⟩
  have h6 : x a ≤ x c := le_of_not_gt fun h6 => h' a ⟨h6, hab⟩
  exact hne ⟨hinj (le_antisymm h6 h5), rfl⟩

/-- **The braid arrangement is simplicial.** The region of a point `x` with different coordinates is
bounded by the hyperplanes of the pairs whose coordinates are consecutive in the order of the
coordinates of `x`. -/
theorem isSimplicial_pairForm_braidPairs {W : Type*} [Finite W] [LinearOrder W] :
    IsSimplicial fun i => (pairForm K (braidPairs W) i).linear := by
  classical
  have := Fintype.ofFinite W
  intro x hx
  have hinj : Function.Injective x := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hx ⟨(a, b), h⟩ (sub_eq_zero.2 hab)
    · exact hx ⟨(b, a), h⟩ (sub_eq_zero.2 hab.symm)
  let J : Set {p : W × W // p.1 < p.2} := {p | ∀ c, ¬ (x p.1.1 < x c ∧ x c < x p.1.2) ∧
    ¬ (x p.1.2 < x c ∧ x c < x p.1.1)}
  refine ⟨J, ?_, ?_⟩
  · refine linearIndepOn_of_dual_vectors
      (fun p c => if max (x p.1.1) (x p.1.2) ≤ x c then 1 else 0) ?_ ?_
    · rintro ⟨⟨a, b⟩, h⟩ -
      change (if max (x a) (x b) ≤ x a then (1 : K) else 0) -
        (if max (x a) (x b) ≤ x b then 1 else 0) ≠ 0
      rcases lt_or_gt_of_ne (hinj.ne h.ne) with h1 | h1
      · rw [max_eq_right h1.le, ite_eq_right h1.not_ge, ite_eq_left le_rfl]
        simp
      · rw [max_eq_left h1.le, ite_eq_right h1.not_ge, ite_eq_left le_rfl]
        simp
    · rintro ⟨⟨a, b⟩, h⟩ hJ ⟨⟨c, d⟩, h'⟩ hJ' hne
      replace hne : ¬ (a = c ∧ b = d) := by
        rintro ⟨rfl, rfl⟩
        exact hne rfl
      change (if max (x c) (x d) ≤ x a then (1 : K) else 0) -
        (if max (x c) (x d) ≤ x b then 1 else 0) = 0
      suffices h0 : max (x c) (x d) ≤ x a ↔ max (x c) (x d) ≤ x b by simp only [h0, sub_self]
      replace h : a < b := h
      replace h' : c < d := h'
      rcases lt_or_gt_of_ne (hinj.ne h.ne) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (hinj.ne h'.ne) with h2 | h2
      · rw [max_eq_right h2.le]
        exact le_iff_of_consecutive hinj h1 h2 (fun e => (hJ e).1) (fun e => (hJ' e).1) hne
      · rw [max_eq_left h2.le]
        refine le_iff_of_consecutive hinj h1 h2 (fun e => (hJ e).1) (fun e => (hJ' e).2) ?_
        rintro ⟨rfl, rfl⟩
        exact lt_asymm h h'
      · rw [max_eq_right h2.le]
        refine (le_iff_of_consecutive hinj h1 h2 (fun e => (hJ e).2) (fun e => (hJ' e).1) ?_).symm
        rintro ⟨rfl, rfl⟩
        exact lt_asymm h h'
      · rw [max_eq_left h2.le]
        refine (le_iff_of_consecutive hinj h1 h2 (fun e => (hJ e).2) (fun e => (hJ' e).2) ?_).symm
        rintro ⟨rfl, rfl⟩
        exact hne ⟨rfl, rfl⟩
  · intro y hy
    have key : ∀ n, ∀ a b, x a < x b →
        (Finset.univ.filter fun c => x a < x c ∧ x c < x b).card = n → y a < y b := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro a b hab hn
        by_cases hc : ∃ c, x a < x c ∧ x c < x b
        · obtain ⟨c, h1, h2⟩ := hc
          refine (ih _ ?_ a c h1 rfl).trans (ih _ ?_ c b h2 rfl)
          · rw [← hn]
            refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2
              ⟨c, by simp [h1, h2], by simp⟩)
            intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact ⟨he.1, he.2.trans h2⟩
          · rw [← hn]
            refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2
              ⟨c, by simp [h1, h2], by simp⟩)
            intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact ⟨h1.trans he.1, he.2⟩
        · push Not at hc
          have hne : a ≠ b := by
            rintro rfl
            exact lt_irrefl _ hab
          rcases lt_or_gt_of_ne hne with h | h
          · have h1 := hy ⟨(a, b), h⟩ fun c => ⟨fun h2 => (hc c h2.1).not_gt h2.2,
              fun h2 => lt_asymm hab (h2.1.trans h2.2)⟩
            change SignType.sign (y a - y b) = SignType.sign (x a - x b) at h1
            rw [sign_neg (sub_neg.2 hab), sign_eq_neg_one_iff] at h1
            exact sub_neg.1 h1
          · have h1 := hy ⟨(b, a), h⟩ fun c => ⟨fun h2 => lt_asymm hab (h2.1.trans h2.2),
              fun h2 => (hc c h2.1).not_gt h2.2⟩
            change SignType.sign (y b - y a) = SignType.sign (x b - x a) at h1
            rw [sign_pos (sub_pos.2 hab), sign_eq_one_iff] at h1
            exact sub_pos.1 h1
    rintro ⟨⟨a, b⟩, h⟩
    change SignType.sign (y a - y b) = SignType.sign (x a - x b)
    rcases lt_or_gt_of_ne (hinj.ne h.ne) with h1 | h1
    · rw [sign_neg (sub_neg.2 h1), sign_neg (sub_neg.2 (key _ _ _ h1 rfl))]
    · rw [sign_pos (sub_pos.2 h1), sign_pos (sub_pos.2 (key _ _ _ h1 rfl))]

/-! ### Localization and restriction -/

/-- From `x`, a small step in the direction `v` leads to a point at which the linear forms have the
signs at `x`, or the signs at `v` if they vanish at `x`. -/
theorem exists_sign_eq_ite [Finite ι] (l : ι → V →ₗ[K] K) (x v : V) :
    ∃ y, ∀ i, SignType.sign (l i y) = if SignType.sign (l i x) = 0 then SignType.sign (l i v) else
      SignType.sign (l i x) :=
  let ⟨y, hy⟩ := exists_signVector_eq_comp (centralForms l) x v
  ⟨y, fun i => congrFun hy i⟩

/-- Finitely many linear forms, none of which is zero, have a common point at which they do not
vanish. -/
theorem exists_forall_apply_ne_zero [Finite ι] (h0 : ∀ i, l i ≠ 0) : ∃ v, ∀ i, l i v ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ v, ∀ i ∈ s, l i v ≠ 0 by
    obtain ⟨v, hv⟩ := h Finset.univ
    exact ⟨v, fun i => hv i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨w, hw⟩ : ∃ w, l i w ≠ 0 := by
      by_contra! h
      exact h0 i (LinearMap.ext h)
    obtain ⟨y, hy⟩ := exists_sign_eq_ite l v w
    refine ⟨y, fun j hj => ?_⟩
    rw [← sign_ne_zero, hy j]
    split_ifs with h
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact sign_ne_zero.2 hw
      · exact absurd (sign_eq_zero_iff.1 h) (hv j hj)
    · exact h

/-- **Localization.** The hyperplanes of a simplicial arrangement that contain a given point form a
simplicial arrangement. -/
theorem IsSimplicial.localization [Finite ι] (h : IsSimplicial l) (x₀ : V) :
    IsSimplicial fun i : {i // l i x₀ = 0} => l i := by
  intro y hy
  -- a point near `x₀` on the same side of the hyperplanes through `x₀` as `y`
  obtain ⟨y', hy'⟩ := exists_sign_eq_ite l x₀ y
  obtain ⟨J, hJ, hdet⟩ := h y' fun i => by
    rw [← sign_ne_zero, hy' i]
    split_ifs with hi
    · exact sign_ne_zero.2 (hy ⟨i, sign_eq_zero_iff.1 hi⟩)
    · exact hi
  refine ⟨Subtype.val ⁻¹' J, ?_, fun z hz i => ?_⟩
  · exact (LinearIndepOn.mono hJ (image_preimage_subset _ _)).comp_of_image
      (injOn_of_injective Subtype.val_injective)
  · obtain ⟨z', hz'⟩ := exists_sign_eq_ite l x₀ z
    have h1 := hdet z' (fun j hj => by
      rw [hy', hz']
      split_ifs with hi
      · exact hz ⟨j, sign_eq_zero_iff.1 hi⟩ hj
      · rfl) i
    have h2 : SignType.sign (l i x₀) = 0 := sign_eq_zero_iff.2 i.2
    rwa [hy', hz', ite_eq_left h2, ite_eq_left h2] at h1

/-- **Restriction to a flat.** Let `E` be the intersection of the hyperplanes of a simplicial
arrangement with the indices in `T`. The other hyperplanes induce a simplicial arrangement
on `E`. -/
theorem IsSimplicial.restrict [Finite ι] (h : IsSimplicial l) (h0 : ∀ i, l i ≠ 0)
    {E : Submodule K V}
    {T : Set ι} (hE : ∀ v, v ∈ E ↔ ∀ i ∈ T, l i v = 0) :
    IsSimplicial fun i : {i // (l i).domRestrict E ≠ 0} => (l i).domRestrict E := by
  classical
  rintro ⟨x, hxE⟩ hx
  replace hx : ∀ i, (l i).domRestrict E ≠ 0 → l i x ≠ 0 := fun i hi => hx ⟨i, hi⟩
  have hE0 : ∀ i, l i x = 0 → ∀ v ∈ E, l i v = 0 := fun i hi v hv => by
    by_contra h1
    exact hx i (fun h2 => h1 (LinearMap.congr_fun h2 ⟨v, hv⟩)) hi
  -- a region `c` whose closure contains `x`
  obtain ⟨v₀, hv₀⟩ := exists_forall_apply_ne_zero h0
  obtain ⟨c, hc⟩ := exists_sign_eq_ite l x v₀
  have hcx : ∀ i, l i x ≠ 0 → SignType.sign (l i c) = SignType.sign (l i x) := fun i hi => by
    rw [hc, ite_eq_right (sign_ne_zero.2 hi)]
  have hc0 : ∀ i, l i c ≠ 0 := fun i => by
    rw [← sign_ne_zero, hc]
    split_ifs with hi
    · exact sign_ne_zero.2 (hv₀ i)
    · exact hi
  obtain ⟨J, hJ, hdet⟩ := h c hc0
  -- near points `y` and directions `v` the region `c` is determined by the walls
  have key : ∀ y v, (∀ j ∈ J, l j x ≠ 0 → SignType.sign (l j y) = SignType.sign (l j x)) →
      (∀ j ∈ J, l j x = 0 → l j y = 0 ∧ l j v = 0) → ∀ i, l i y = 0 → l i v ≠ 0 →
        SignType.sign (l i v) = SignType.sign (l i c) := by
    intro y v h1 h2 i hi hi'
    obtain ⟨z, hz⟩ := exists_sign_eq_ite l y v
    obtain ⟨z', hz'⟩ := exists_sign_eq_ite l z c
    have h3 := hdet z' (fun j hj => by
      rw [hz', hz]
      by_cases hjx : l j x = 0
      · simp [(h2 j hj hjx).1, (h2 j hj hjx).2]
      · have h4 : SignType.sign (l j y) ≠ 0 := by
          rw [h1 j hj hjx]
          exact sign_ne_zero.2 hjx
        rw [ite_eq_right h4, ite_eq_right h4, h1 j hj hjx, hcx j hjx]) i
    rw [← h3, hz', hz, hi, sign_zero, ite_eq_left rfl, ite_eq_right (sign_ne_zero.2 hi')]
  -- the forms that vanish on `E` vanish on the intersection of the walls that contain `x`
  have hflat : ∀ v, (∀ j ∈ J, l j x = 0 → l j v = 0) → v ∈ E := by
    intro v hv
    refine (hE v).2 fun i hi => ?_
    have hix : l i x = 0 := (hE x).1 hxE i hi
    by_contra hiv
    have h1 := key x v (fun _ _ _ => rfl) (fun j hj hjx => ⟨hjx, hv j hj hjx⟩) i hix hiv
    have h2 := key x (-v) (fun _ _ _ => rfl) (fun j hj hjx => ⟨hjx, by simp [hv j hj hjx]⟩) i hix
      (by simpa using hiv)
    rw [← h1, map_neg, Left.sign_neg] at h2
    exact (by decide : ∀ a : SignType, a ≠ 0 → -a ≠ a) _ (sign_ne_zero.2 hiv) h2
  refine ⟨Subtype.val ⁻¹' J, ?_, ?_⟩
  · have hdual : ∀ j : {i // (l i).domRestrict E ≠ 0}, ∃ v : E, j.1 ∈ J →
        l j v = 1 ∧ ∀ i ∈ J, i ≠ j.1 → l i v = 0 := by
      intro j
      by_cases hj : j.1 ∈ J
      · obtain ⟨v, hv⟩ := exists_dual_vectors hJ fun i : J => if i.1 = j.1 then 1 else 0
        have hv' : ∀ i ∈ J, l i v = if i = j.1 then 1 else 0 := fun i hi => hv ⟨i, hi⟩
        refine ⟨⟨v, hflat v fun i hi hix => ?_⟩, fun _ => ⟨by simp [hv' _ hj], fun i hi hij => ?_⟩⟩
        · rw [hv' i hi, ite_eq_right]
          rintro rfl
          exact hx _ j.2 hix
        · simp [hv' i hi, hij]
      · exact ⟨0, fun h => absurd h hj⟩
    choose v hv using hdual
    refine linearIndepOn_of_dual_vectors v (fun j hj => ?_) fun i hi j hj hij => ?_
    · change l j (v j) ≠ 0
      rw [(hv j hj).1]
      exact one_ne_zero
    · exact (hv j hj).2 i hi fun h => hij (Subtype.ext h)
  · rintro ⟨y, hyE⟩ hy ⟨i, hi⟩
    change SignType.sign (l i y) = SignType.sign (l i x)
    replace hy : ∀ j ∈ J, l j x ≠ 0 → SignType.sign (l j y) = SignType.sign (l j x) :=
      fun j hj hjx => hy ⟨j, fun h1 => hjx (LinearMap.congr_fun h1 ⟨x, hxE⟩)⟩ hj
    have hix := hx i hi
    have hy0 : ∀ j ∈ J, l j x = 0 → l j y = 0 := fun j _ hjx => hE0 j hjx y hyE
    by_cases hiy : l i y = 0
    · have h1 := key y (-x) hy (fun j hj hjx => ⟨hy0 j hj hjx, by simp [hjx]⟩) i hiy
        (by simpa using hix)
      rw [hcx i hix, map_neg, Left.sign_neg] at h1
      exact absurd h1 ((by decide : ∀ a : SignType, a ≠ 0 → -a ≠ a) _ (sign_ne_zero.2 hix))
    · obtain ⟨z, hz⟩ := exists_sign_eq_ite l y c
      have h1 := hdet z (fun j hj => by
        rw [hz]
        by_cases hjx : l j x = 0
        · simp [hy0 j hj hjx]
        · rw [ite_eq_right (by rw [hy j hj hjx]; exact sign_ne_zero.2 hjx), hy j hj hjx,
            hcx j hjx]) i
      rwa [hz, ite_eq_right (sign_ne_zero.2 hiy), hcx i hix] at h1

end TopComb.AffineArrangement
