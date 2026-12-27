module

public import TopComb.PartitionLatticeRepresentation.Comparison

/-!
# Signs of permutations of blocks

A permutation `σ` of a finite set that preserves a partition `π` permutes the blocks of `π`. This
module contains the signs that occur when the blocks are put in the original order again: `σ`
changes the product of the signs of words in the blocks by the sign of `σ` and the sign of the
permutation of the blocks with an odd number of elements, and the product of homogeneous elements
changes by the sign of the permutation of the elements of odd degree.

## Main results

* `sign_sigmaCongrRight`: the sign of a permutation of a disjoint union that preserves the parts.
* `sign_sigma_eq`: the sign of a permutation of `Σ q, Fin (n q)` that permutes the parts.
* `prod_numberingSign_eq`: the signs of the words in the blocks of a partition.
* `ordSign_filter_smul_prod_eq`, `ordSign_filter_map`: products of elements that commute up to
  signs.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.PartitionRep

/-! ### Permutations of disjoint unions -/

section Sigma

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The sign of a permutation of a disjoint union that preserves the parts is the product of the
signs of the permutations of the parts. -/
theorem sign_sigmaCongrRight {F : Q → Type*} [∀ q, Fintype (F q)] [∀ q, DecidableEq (F q)]
    (τ : ∀ q, Equiv.Perm (F q)) :
    Equiv.Perm.sign (Equiv.sigmaCongrRight τ : Equiv.Perm (Σ q, F q)) =
      ∏ q, Equiv.Perm.sign (τ q) := by
  let F₁ : (∀ q, Equiv.Perm (F q)) →* ℤˣ :=
    Equiv.Perm.sign.comp (Equiv.Perm.sigmaCongrRightHom F)
  let F₂ : (∀ q, Equiv.Perm (F q)) →* ℤˣ :=
    { toFun := fun τ => ∏ q, Equiv.Perm.sign (τ q)
      map_one' := by simp
      map_mul' := fun τ τ' => by simp [prod_mul_distrib] }
  suffices h : F₁ = F₂ from DFunLike.congr_fun h τ
  refine MonoidHom.pi_ext fun q ρ => ?_
  have h₂ : F₂ (Pi.mulSingle q ρ) = Equiv.Perm.sign ρ := by
    change ∏ q', Equiv.Perm.sign ((Pi.mulSingle q ρ : ∀ q, Equiv.Perm (F q)) q') = _
    rw [prod_eq_single q (fun q' _ hq => by rw [Pi.mulSingle_eq_of_ne hq, map_one])
      (fun h => absurd (mem_univ q) h), Pi.mulSingle_eq_same]
  rw [h₂]
  refine (Equiv.Perm.sign_bij (fun x _ => ⟨q, x⟩) (fun x _ _ => ?_) (fun x y _ _ h => ?_)
    fun y hy => ?_).symm
  · change _ = (⟨q, (Pi.mulSingle q ρ : ∀ q, Equiv.Perm (F q)) q x⟩ : Σ q, F q)
    rw [Pi.mulSingle_eq_same]
  · exact eq_of_heq (Sigma.mk.inj h).2
  · obtain ⟨q', x⟩ := y
    have hq : q' = q := by
      by_contra hq
      refine hy ?_
      change (⟨q', (Pi.mulSingle q ρ : ∀ q, Equiv.Perm (F q)) q' x⟩ : Σ q, F q) = _
      rw [Pi.mulSingle_eq_of_ne hq]
      rfl
    subst hq
    refine ⟨x, fun h => hy ?_, rfl⟩
    change (⟨q', (Pi.mulSingle q' ρ : ∀ q, Equiv.Perm (F q)) q' x⟩ : Σ q, F q) = _
    rw [Pi.mulSingle_eq_same, h]

variable (n : Q → ℕ) {γ : Equiv.Perm Q}

/-- A permutation that preserves the function `n` restricts to the sets on which `n` is constant. -/
def fiberPerm (hγ : ∀ q, n (γ q) = n q) (k : ℕ) : Equiv.Perm {q // n q = k} :=
  γ.subtypePerm fun q => by rw [hγ]

/-- The sign of a permutation that preserves the function `n`. -/
theorem sign_eq_prod_fiberPerm (hγ : ∀ q, n (γ q) = n q) : Equiv.Perm.sign γ =
    ∏ k : (univ.image n : Finset ℕ), Equiv.Perm.sign (fiberPerm n hγ k) := by
  let e : (Σ k : (univ.image n : Finset ℕ), {q // n q = k}) ≃ Q :=
    { toFun := fun x => x.2.1
      invFun := fun q => ⟨⟨n q, mem_image_of_mem n (mem_univ q)⟩, q, rfl⟩
      left_inv := by
        rintro ⟨⟨k, hk⟩, q, hq⟩
        change n q = k at hq
        subst hq
        rfl
      right_inv := fun _ => rfl }
  rw [← sign_sigmaCongrRight]
  exact (Equiv.Perm.sign_eq_sign_of_equiv _ _ e fun _ => rfl).symm

/-- **The sign of a permutation of `Σ q, Fin (n q)` that permutes the parts** and preserves the
order in the parts is the sign of the permutation of the parts with an odd number of elements. -/
theorem sign_sigma_eq (hγ : ∀ q, n (γ q) = n q) (Γ : Equiv.Perm (Σ q, Fin (n q)))
    (hΓ : ∀ q i, Γ ⟨q, i⟩ = ⟨γ q, Fin.cast (hγ q).symm i⟩) :
    Equiv.Perm.sign Γ = Equiv.Perm.sign (γ.subtypePerm (p := fun q => Odd (n q))
      fun q => by rw [hγ]) := by
  let P : Q → Prop := fun q => Odd (n q)
  let δ : Equiv.Perm Q := Equiv.Perm.ofSubtype (γ.subtypePerm (p := P) fun q => by
    change Odd (n (γ q)) ↔ Odd (n q)
    rw [hγ])
  have hδ₁ (q) (hq : P q) : δ q = γ q := by
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hq]
    rfl
  have hδ₂ (q) (hq : ¬ P q) : δ q = q := Equiv.Perm.ofSubtype_apply_of_not_mem _ hq
  have hδ (q) : n (δ q) = n q := by
    by_cases hq : P q
    · rw [hδ₁ q hq, hγ]
    · rw [hδ₂ q hq]
  let e : (Σ k : (univ.image n : Finset ℕ), {q // n q = k} × Fin k) ≃ Σ q, Fin (n q) :=
    { toFun := fun x => ⟨x.2.1.1, Fin.cast x.2.1.2.symm x.2.2⟩
      invFun := fun x => ⟨⟨n x.1, mem_image_of_mem n (mem_univ x.1)⟩, ⟨x.1, rfl⟩, x.2⟩
      left_inv := by
        rintro ⟨⟨k, hk⟩, ⟨q, hq⟩, i⟩
        change n q = k at hq
        subst hq
        rfl
      right_inv := fun _ => rfl }
  have h₁ : Equiv.Perm.sign Γ = Equiv.Perm.sign (Equiv.sigmaCongrRight
      fun k : (univ.image n : Finset ℕ) =>
        (Equiv.prodCongrLeft fun _ : Fin k => fiberPerm n hγ k)) := by
    refine (Equiv.Perm.sign_eq_sign_of_equiv _ _ e ?_).symm
    rintro ⟨⟨k, hk⟩, ⟨q, hq⟩, i⟩
    change n q = k at hq
    subst hq
    exact (hΓ q i).symm
  rw [h₁, sign_sigmaCongrRight]
  refine Eq.trans ?_ (Equiv.Perm.sign_ofSubtype _)
  refine Eq.trans ?_ (sign_eq_prod_fiberPerm n hδ).symm
  refine prod_congr rfl fun k _ => ?_
  rw [Equiv.Perm.sign_prodCongrLeft, prod_const, card_univ, Fintype.card_fin]
  by_cases hk : Odd (k : ℕ)
  · have h₂ : fiberPerm n hδ k = fiberPerm n hγ k := Equiv.ext fun q =>
      Subtype.ext (hδ₁ q.1 (by change Odd (n q.1); rwa [q.2]))
    rw [h₂]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (fiberPerm n hγ k)) with h | h
    · rw [h, one_pow]
    · rw [h, hk.neg_one_pow]
  · have h₂ : fiberPerm n hδ k = 1 := Equiv.ext fun q =>
      Subtype.ext (hδ₂ q.1 (by change ¬ Odd (n q.1); rwa [q.2]))
    rw [h₂, map_one]
    exact (Int.units_pow_eq_pow_mod_two _ _).trans
      (by rw [Nat.even_iff.1 (Nat.not_odd_iff_even.1 hk), pow_zero])

omit n in
variable (γ) in
/-- The sign of a permutation that preserves a property is the product of the signs of the
restrictions to the elements with the property and to the elements without it. -/
theorem sign_eq_mul_sign_subtypePerm {P P' : Q → Prop} [DecidablePred P] [DecidablePred P']
    (hP : ∀ q, P (γ q) ↔ P q) (hP' : ∀ q, P' (γ q) ↔ P' q) (h : ∀ q, P' q ↔ ¬ P q) :
    Equiv.Perm.sign γ =
      Equiv.Perm.sign (γ.subtypePerm hP) * Equiv.Perm.sign (γ.subtypePerm hP') := by
  obtain rfl : P' = fun q => ¬ P q := funext fun q => propext (h q)
  have h₁ : (γ.subtypePerm hP).subtypeCongr (γ.subtypePerm hP') = γ := by
    refine Equiv.ext fun q => ?_
    by_cases hq : P q
    · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hq]
      rfl
    · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hq]
      rfl
  conv_lhs => rw [← h₁]
  rw [Equiv.Perm.sign_subtypeCongr]
  congr!

end Sigma

/-! ### Words in the blocks of a partition -/

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {π : Setoid ι} [Fintype (Quotient π)]
  [DecidableEq (Quotient π)] {n : Quotient π → ℕ}

/-- The numbering of a set by the numberings of the blocks of a partition. -/
def sigmaNumbering (u : ∀ q, Fin (n q) ≃ {i // Quotient.mk π i = q}) : (Σ q, Fin (n q)) ≃ ι :=
  (Equiv.sigmaCongrRight u).trans (Equiv.sigmaFiberEquiv (Quotient.mk π))

omit [Fintype ι] [DecidableEq ι] in
theorem sign_sigmaNumbering (w₀ u : ∀ q, Fin (n q) ≃ {i // Quotient.mk π i = q}) :
    Equiv.Perm.sign ((sigmaNumbering u).trans (sigmaNumbering w₀).symm) =
      ∏ q, numberingSign (w₀ q) (u q) := by
  refine Eq.trans ?_ (sign_sigmaCongrRight fun q => (u q).trans (w₀ q).symm)
  congr 1
  refine Equiv.ext fun x => ?_
  rw [Equiv.trans_apply, Equiv.symm_apply_eq]
  obtain ⟨q, i⟩ := x
  change ((u q i : {i // Quotient.mk π i = q}) : ι) = (w₀ q ((w₀ q).symm (u q i)) : _)
  rw [Equiv.apply_symm_apply]

/-- **The signs of the words in the blocks.** Let `σ` be a permutation that maps the blocks of `π`
to blocks by `γ`, and let the words `u' (γ q)` be the images of the words `u q`. The product of the
signs of the words `u' q` is the product of the signs of the words `u q`, the sign of `σ` and the
sign of the permutation of the blocks with an odd number of elements. -/
theorem prod_numberingSign_eq (w₀ u u' : ∀ q, Fin (n q) ≃ {i // Quotient.mk π i = q})
    (σ : Equiv.Perm ι) {γ : Equiv.Perm (Quotient π)} (hγ : ∀ q, n (γ q) = n q)
    (h : ∀ q i, (u' (γ q) (Fin.cast (hγ q).symm i)).1 = σ (u q i).1) :
    ∏ q, numberingSign (w₀ q) (u' q) = Equiv.Perm.sign σ *
      Equiv.Perm.sign (γ.subtypePerm (p := fun q => Odd (n q)) fun q => by rw [hγ]) *
        ∏ q, numberingSign (w₀ q) (u q) := by
  let Γ : Equiv.Perm (Σ q, Fin (n q)) := ((sigmaNumbering u).trans σ).trans (sigmaNumbering u').symm
  have hΓ (q i) : Γ ⟨q, i⟩ = ⟨γ q, Fin.cast (hγ q).symm i⟩ :=
    (Equiv.symm_apply_eq (sigmaNumbering u')).2 (h q i).symm
  rw [← sign_sigma_eq n hγ Γ hΓ, ← sign_sigmaNumbering, ← sign_sigmaNumbering]
  have h₁ : ((sigmaNumbering w₀).trans (σ.trans (sigmaNumbering w₀).symm)) *
      ((sigmaNumbering u).trans (sigmaNumbering w₀).symm) =
        ((sigmaNumbering u').trans (sigmaNumbering w₀).symm) * Γ := Equiv.ext fun x => by
    simp [Γ]
  have h₂ := congrArg Equiv.Perm.sign h₁
  have h₃ : Equiv.Perm.sign ((sigmaNumbering w₀).trans (σ.trans (sigmaNumbering w₀).symm)) =
      Equiv.Perm.sign σ := Equiv.Perm.sign_symm_trans_trans σ (sigmaNumbering w₀).symm
  rw [map_mul, map_mul, h₃] at h₂
  rw [mul_right_comm, h₂, mul_assoc, Int.units_mul_self, mul_one]

end Blocks

/-! ### Products of elements that commute up to signs -/

section Products

variable {Q A : Type*} [Ring A] {ε : ℤˣ} {k : Q → ℕ}

theorem ordSign_eq_one {l : List Q} (h : l.Pairwise fun a b => k a < k b) : ordSign ε k l = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [ordSign, ih h.2, List.countP_eq_zero.2 (fun b hb => by simpa using (h.1 b hb).le), pow_zero,
      one_mul]

theorem ordSign_congr {Q' : Type*} {k' : Q' → ℕ} (g : Q' → Q)
    (h : ∀ a b, k (g a) < k (g b) ↔ k' a < k' b) (l : List Q') :
    ordSign ε k (l.map g) = ordSign ε k' l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ordSign, ordSign, ih, List.countP_map]
    congr 3
    exact funext fun b => by simp [h]

/-- **Products of elements that commute up to signs.** If two of the elements `x q` anticommute, for
the sign `ε`, when both `q` satisfy `P`, and commute otherwise, then the product along a list
multiplied with the sign of the order of the elements with the property `P` does not depend on the
order of the list. -/
theorem ordSign_filter_smul_prod_eq (hk : Function.Injective k) (P : Q → Prop) [DecidablePred P]
    {x : Q → A} (hx : ∀ a b, x a * x b = (if P a ∧ P b then ε else 1) • (x b * x a)) {l l' : List Q}
    (h : l.Perm l') (hl : l.Nodup) :
    ordSign ε k (l.filter P) • (l.map x).prod = ordSign ε k (l'.filter P) • (l'.map x).prod := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    have ih := ih (List.nodup_cons.1 hl).2
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    by_cases ha : P a
    · rw [List.filter_cons_of_pos (by simpa using ha), List.filter_cons_of_pos (by simpa using ha),
        ordSign, ordSign, mul_smul, mul_smul, ← mul_smul_comm, ih, mul_smul_comm,
        (h.filter _).countP_eq]
    · rw [List.filter_cons_of_neg (by simpa using ha), List.filter_cons_of_neg (by simpa using ha),
        ← mul_smul_comm, ih, mul_smul_comm]
  | swap a b l =>
    have hab : b ≠ a := by
      rintro rfl
      simp at hl
    have hkab := hk.ne hab
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      List.prod_cons, List.prod_cons, ← mul_assoc, ← mul_assoc, hx b a, smul_mul_assoc, smul_smul]
    congr 1
    by_cases ha : P a <;> by_cases hb : P b
    · have h₁ (c d : Q) (l : List Q) (hc : P c) (hd : P d) :
          (c :: d :: l).filter P = c :: d :: l.filter P := by
        rw [List.filter_cons_of_pos (by simpa using hc),
          List.filter_cons_of_pos (by simpa using hd)]
      rw [h₁ _ _ _ hb ha, h₁ _ _ _ ha hb, ite_eq_left ⟨hb, ha⟩]
      simp only [ordSign, List.countP_cons, pow_add]
      rcases lt_or_gt_of_ne hkab with h | h
      · simp only [h, h.not_gt, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
        rcases Int.units_eq_one_or ε with rfl | rfl <;>
          simp [mul_comm, mul_left_comm, mul_assoc]
      · simp only [h, h.not_gt, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
        rcases Int.units_eq_one_or ε with rfl | rfl <;>
          simp [mul_comm, mul_left_comm, mul_assoc]
    all_goals simp [ha, hb]
  | trans h h' ih ih' => exact (ih hl).trans (ih' (h.nodup_iff.1 hl))

/-- The sign of the order of the images of the elements with the property `P`, for a permutation `γ`
that preserves `P`, is the sign of the restriction of `γ`. -/
theorem ordSign_filter_map [Fintype Q] [DecidableEq Q] (P : Q → Prop) [DecidablePred P]
    {γ : Equiv.Perm Q} (hγ : ∀ q, P (γ q) ↔ P q) {l : List Q}
    (hl : l.Pairwise fun a b => k a < k b) (hl' : ∀ q, q ∈ l) :
    ordSign (-1) k ((l.map γ).filter P) = Equiv.Perm.sign (γ.subtypePerm hγ) := by
  obtain ⟨l₀, h₀⟩ : ∃ l₀ : List {q // P q}, l₀.map Subtype.val = l.filter P :=
    CanLift.prf (β := List {q // P q}) _ fun q hq => by simpa using (List.mem_filter.1 hq).2
  have hsort : (l₀.map Subtype.val).Pairwise fun a b => k a < k b := h₀ ▸ hl.filter _
  rw [List.pairwise_map] at hsort
  obtain ⟨r, hr⟩ : ∃ r, l₀.length = r := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := exists_ofFn_eq (l := l₀) (hsort.imp fun h e => (e ▸ h).false) (fun q => by
    have h : q.1 ∈ l₀.map Subtype.val := h₀ ▸ List.mem_filter.2 ⟨hl' q.1, by simpa using q.2⟩
    obtain ⟨q', hq', e⟩ := List.mem_map.1 h
    exact Subtype.ext e ▸ hq') hr
  have hmono : StrictMono fun i => k (c i).1 := by
    rw [← hc, List.pairwise_ofFn] at hsort
    exact fun i j hij => hsort hij
  have h₁ : (l.map γ).filter P = (l₀.map (γ.subtypePerm hγ)).map Subtype.val := by
    rw [List.map_map, List.filter_map]
    refine Eq.trans ?_ ((congrArg (List.map γ) h₀.symm).trans List.map_map)
    congr 2
    exact funext fun q => by simp [hγ]
  rw [h₁, ordSign_congr (k' := fun x => (c.symm x : ℕ)) Subtype.val fun a b => ?_, ← hc,
    List.map_ofFn]
  · refine (ordSign_ofFn_equiv c (c.trans (γ.subtypePerm hγ))).trans ?_
    rw [numberingSign_trans, numberingSign_self, mul_one]
  · have h := hmono.lt_iff_lt (a := c.symm a) (b := c.symm b)
    simpa using h

end Products

end TopComb.PartitionRep
