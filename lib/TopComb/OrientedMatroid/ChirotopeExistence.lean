module

public import TopComb.OrientedMatroid.Chirotope
public import TopComb.OrientedMatroid.FacePoset
import Mathlib.GroupTheory.Perm.Fin

/-!
# Every oriented matroid has a chirotope

Every oriented matroid of rank `r` on a finite set is the oriented matroid of a chirotope of rank
`r` (`OrientedMatroid.exists_chirotope`), and this chirotope is unique up to sign
(`Chirotope.eq_or_eq_neg`). With `Chirotope.toOrientedMatroid` this gives the equivalence of the
axioms for chirotopes with those for covectors.

## Implementation notes

An `r`-tuple `x` is a *basis* if for every `i` some covector `D i` vanishes at the entries except
`x i`, and only the covector `0` vanishes at all entries. The covector `D i` is unique up to sign.
The chirotope is characterized by the property that `χ x' / χ x = D j e / D j (x j)` if `x'` is
obtained from the basis `x` by writing `e` at the place `j`.

The existence is proved by induction on `r`. Let `p` be an element that is not a loop, and let `χ'`
be the chirotope of the contraction of `p`. For a basis `x` there is an `i` such that `D i p ≠ 0`,
and one defines `χ x` by `χ'` for the tuple with `p` at the place `i` and the factor
`D i p * D i (x i)`. Elimination of `p` between `D i` and `D l` shows that the result does not
depend on `i`.

## References

* J. Lawrence, *Oriented matroids and multiply ordered sets*, Linear Algebra Appl. 48 (1982), 1–12.
* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

namespace TopComb

open SignVector Function

variable {E : Type*} {r : ℕ}

namespace OrientedMatroid

variable {M : OrientedMatroid E} {D D' : E → SignType} {e p : E}

/-! ### Elimination of an element -/

private theorem elim_aux₁ : ∀ a b d d' : SignType, a ≠ 0 → b ≠ 0 → d' = 0 →
    ¬(d ≠ 0 ∧ d = -(-(a * b) * d')) ∧ (if d = 0 then -(a * b) * d' else d) = d := by decide

private theorem elim_aux₂ : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → a = -(-(a * b) * b) := by decide

private theorem elim_aux₃ : ∀ a : SignType, a ≠ 0 → a = 1 ∨ a = -1 := by decide

theorem smul_mem_covectors (hD : D ∈ M.covectors) {s : SignType} (hs : s ≠ 0) :
    (fun a => s * D a) ∈ M.covectors := by
  rcases elim_aux₃ s hs with rfl | rfl
  · simpa using hD
  · have h := M.neg_mem hD
    simpa [Pi.neg_def] using h

/-- Elimination of `p` between two covectors. The values are known where one of them vanishes. -/
theorem exists_eliminate (hD : D ∈ M.covectors) (hD' : D' ∈ M.covectors) (h' : D' p ≠ 0) :
    ∃ Z ∈ M.covectors, Z p = 0 ∧ (∀ a, D' a = 0 → Z a = D a) ∧
      (∀ a, D a = 0 → Z a = -(D p * D' p) * D' a) ∧
      (∀ a, Z a = 0 → D a = (D p * D' p) * D' a) ∧
      ∀ a, D a ≠ 0 → D a ≠ (D p * D' p) * D' a → Z a = D a := by
  by_cases h : D p = 0
  · exact ⟨D, hD, h, fun _ _ => rfl, fun a ha => by rw [ha, h, zero_mul]; exact zero_aux _,
      fun a ha => by rw [ha, h, zero_mul, zero_mul], fun _ _ _ => rfl⟩
  · have hs : -(D p * D' p) ≠ 0 := aux _ _ h h'
    obtain ⟨Z, hZ, h1, h2⟩ := M.elim hD (smul_mem_covectors hD' hs) (e := p)
      ⟨h, elim_aux₂ _ _ h h'⟩
    refine ⟨Z, hZ, h1, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_,
      fun a ha hne => ?_⟩
    · obtain ⟨h3, h4⟩ := elim_aux₁ (D p) (D' p) (D a) (D' a) h h' ha
      exact (h2 a h3).trans h4
    · exact (h2 a fun h => h.1 ha).trans (comp_of_eq_zero ha)
    · by_cases ha' : a ∈ sep D fun a => -(D p * D' p) * D' a
      · exact ha'.2.trans (aux' _ _)
      · obtain ⟨h3, h4⟩ := comp_eq_zero_iff.mp ((h2 a ha').symm.trans ha)
        rw [h3]
        exact (aux'' _ _ hs h4).symm
    · exact (h2 a fun h => hne (h.2.trans (aux' _ _))).trans (comp_of_ne_zero ha)
where
  zero_aux : ∀ a : SignType, 0 = -0 * a := by decide
  aux : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → -(a * b) ≠ 0 := by decide
  aux' : ∀ a b : SignType, -(-a * b) = a * b := by decide
  aux'' : ∀ a b : SignType, -a ≠ 0 → -a * b = 0 → a * b = 0 := by decide

/-! ### Bases as tuples -/

/-- The tuple `x` is a basis: for every `i` some covector vanishes at the entries except `x i`, and
only `0` vanishes at all entries. -/
structure IsBasisTuple (M : OrientedMatroid E) (x : Fin r → E) : Prop where
  exists_dual : ∀ i, ∃ D ∈ M.covectors, D (x i) ≠ 0 ∧ ∀ l, l ≠ i → D (x l) = 0
  eq_zero : ∀ D ∈ M.covectors, (∀ l, D (x l) = 0) → D = 0

namespace IsBasisTuple

variable {x : Fin r → E} {i j : Fin r}

private theorem cross_aux : ∀ a b d : SignType, b ≠ 0 → a * b * d * b = a * d := by decide

/-- A covector that vanishes at all entries except `x j` and is zero at `x j` is zero. -/
theorem eq_zero_of_apply (h : M.IsBasisTuple x) (hD : D ∈ M.covectors)
    (h1 : ∀ l, l ≠ j → D (x l) = 0) (h0 : D (x j) = 0) : D = 0 :=
  h.eq_zero _ hD fun l => by
    by_cases hl : l = j
    · exact hl ▸ h0
    · exact h1 l hl

/-- Two covectors that vanish at the entries except `x j` are proportional. -/
theorem mul_eq_mul (h : M.IsBasisTuple x) (hD : D ∈ M.covectors) (hD' : D' ∈ M.covectors)
    (h1 : ∀ l, l ≠ j → D (x l) = 0) (h2 : ∀ l, l ≠ j → D' (x l) = 0) (a : E) :
    D a * D' (x j) = D (x j) * D' a := by
  by_cases h4 : D' (x j) = 0
  · rw [h.eq_zero_of_apply hD' h2 h4, Pi.zero_apply, Pi.zero_apply, mul_zero, mul_zero]
  obtain ⟨Z, hZ, hZj, h5, -, h6, -⟩ := exists_eliminate hD hD' h4
  have hZ0 : Z = 0 := h.eq_zero_of_apply hZ (fun l hl => (h5 _ (h2 l hl)).trans (h1 l hl)) hZj
  rw [h6 a (congrFun hZ0 a)]
  exact cross_aux _ _ _ h4

theorem injective (h : M.IsBasisTuple x) : Injective x := fun i j hij => by
  by_contra hne
  obtain ⟨D, -, h1, h2⟩ := h.exists_dual i
  exact h1 (hij ▸ h2 j (Ne.symm hne))

/-- Exchange of an entry of a basis. -/
theorem update (h : M.IsBasisTuple x) (hD : D ∈ M.covectors) (h1 : ∀ l, l ≠ j → D (x l) = 0)
    (he : D e ≠ 0) : M.IsBasisTuple (update x j e) where
  exists_dual i := by
    by_cases hij : i = j
    · subst hij
      exact ⟨D, hD, by rwa [update_self], fun l hl => by rw [update_of_ne hl, h1 l hl]⟩
    · obtain ⟨D', hD', h3, h4⟩ := h.exists_dual i
      obtain ⟨Z, hZ, hZe, h5, -⟩ := exists_eliminate hD' hD he
      refine ⟨Z, hZ, by rwa [update_of_ne hij, h5 _ (h1 i hij)], fun l hl => ?_⟩
      by_cases hlj : l = j
      · rw [hlj, update_self, hZe]
      · rw [update_of_ne hlj, h5 _ (h1 l hlj), h4 l hl]
  eq_zero D' hD' h3 := by
    have h4 : ∀ l, l ≠ j → D' (x l) = 0 := fun l hl => by simpa [update_of_ne hl] using h3 l
    have h5 : D' e = 0 := by simpa using h3 j
    refine h.eq_zero_of_apply hD' h4 ?_
    have h6 := h.mul_eq_mul hD hD' h1 h4 e
    rw [h5, mul_zero] at h6
    exact (aux _ _ h6).resolve_left he
  where
    aux : ∀ a b : SignType, a * b = 0 → a = 0 ∨ b = 0 := by decide

theorem apply_ne_zero_of_update (hD : D ∈ M.covectors) (h1 : ∀ l, l ≠ j → D (x l) = 0)
    (hj : D (x j) ≠ 0) (h' : M.IsBasisTuple (Function.update x j e)) : D e ≠ 0 := fun he => by
  refine hj (congrFun (h'.eq_zero D hD fun l => ?_) _)
  by_cases hl : l = j
  · rw [hl, update_self, he]
  · rw [update_of_ne hl, h1 l hl]

theorem comp_perm (h : M.IsBasisTuple x) (σ : Equiv.Perm (Fin r)) : M.IsBasisTuple (x ∘ σ) where
  exists_dual i := by
    obtain ⟨D, hD, h1, h2⟩ := h.exists_dual (σ i)
    exact ⟨D, hD, h1, fun l hl => h2 _ fun h => hl (σ.injective h)⟩
  eq_zero D hD h1 := h.eq_zero D hD fun l => by simpa using h1 (σ.symm l)

/-- Every value of a covector at one element can be kept while the values at the entries of a tuple
are made zero, if there are dual covectors that vanish at this element. -/
theorem exists_clear {x : Fin r → E} (h : ∀ i, ∃ D ∈ M.covectors, D (x i) ≠ 0 ∧
    (∀ l, l ≠ i → D (x l) = 0) ∧ D p = 0) (hD : D ∈ M.covectors) :
    ∃ Z ∈ M.covectors, Z p = D p ∧ ∀ l, Z (x l) = 0 := by
  suffices H : ∀ S : Finset (Fin r), ∃ Z ∈ M.covectors, Z p = D p ∧ ∀ l ∈ S, Z (x l) = 0 by
    obtain ⟨Z, hZ, h1, h2⟩ := H Finset.univ
    exact ⟨Z, hZ, h1, fun l => h2 l (Finset.mem_univ l)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨D, hD, rfl, by simp⟩
  | insert i S hi ih =>
    obtain ⟨Z, hZ, h1, h2⟩ := ih
    obtain ⟨D', hD', h3, h4, h5⟩ := h i
    obtain ⟨W, hW, hWi, h6, -⟩ := exists_eliminate hZ hD' h3
    refine ⟨W, hW, (h6 p h5).trans h1, fun l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact hWi
    · exact (h6 _ (h4 l fun h => hi (h ▸ hl))).trans (h2 l hl)

/-- If `p` is not a loop, then some dual covector of a basis is not zero at `p`. -/
theorem exists_dual_apply_ne_zero (h : M.IsBasisTuple x) (hD : D ∈ M.covectors) (hp : D p ≠ 0) :
    ∃ i, ∃ D ∈ M.covectors, D (x i) ≠ 0 ∧ (∀ l, l ≠ i → D (x l) = 0) ∧ D p ≠ 0 := by
  by_contra! hcon
  obtain ⟨Z, hZ, h1, h2⟩ := exists_clear (x := x) (fun i => by
    obtain ⟨D, hD, h1, h2⟩ := h.exists_dual i
    exact ⟨D, hD, h1, h2, hcon i D hD h1 h2⟩) hD
  exact hp (h1 ▸ congrFun (h.eq_zero Z hZ h2) p)

/-- The bases of the contraction of `p` are the bases that begin with `p`, without this entry. -/
theorem loopContract_iff (hD : D ∈ M.covectors) (hp : D p ≠ 0) {y : Fin r → E} :
    (M.loopContract {p}).IsBasisTuple y ↔ M.IsBasisTuple (Fin.cons p y : Fin (r + 1) → E) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun D' hD' h1 => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · obtain ⟨Z, hZ, h1, h2⟩ := exists_clear (x := y) (fun i => by
          obtain ⟨D, hD, h1, h2⟩ := h.exists_dual i
          exact ⟨D, hD.1, h1, h2, hD.2 p rfl⟩) hD
        refine ⟨Z, hZ, by rwa [Fin.cons_zero, h1], fun l => ?_⟩
        refine Fin.cases (fun h => absurd rfl h) (fun l _ => ?_) l
        rw [Fin.cons_succ, h2]
      · obtain ⟨D, hD, h1, h2⟩ := h.exists_dual i
        refine ⟨D, hD.1, by rwa [Fin.cons_succ], fun l => ?_⟩
        refine Fin.cases (fun _ => ?_) (fun l hl => ?_) l
        · rw [Fin.cons_zero, hD.2 p rfl]
        · rw [Fin.cons_succ, h2 l fun h => hl (h ▸ rfl)]
    · refine h.eq_zero D' ⟨hD', fun a ha => ?_⟩ fun l => by simpa using h1 l.succ
      rw [Set.mem_singleton_iff.mp ha]
      simpa using h1 0
  · intro h
    refine ⟨fun i => ?_, fun D' hD' h1 => h.eq_zero D' hD'.1 fun l => ?_⟩
    · obtain ⟨D, hD, h1, h2⟩ := h.exists_dual i.succ
      refine ⟨D, ⟨hD, fun a ha => ?_⟩, by simpa using h1, fun l hl => ?_⟩
      · rw [Set.mem_singleton_iff.mp ha]
        simpa using h2 0 (Fin.succ_ne_zero i).symm
      · simpa using h2 l.succ fun h => hl (Fin.succ_injective _ h)
    · refine Fin.cases ?_ (fun l => ?_) l
      · rw [Fin.cons_zero, hD'.2 p rfl]
      · rw [Fin.cons_succ, h1]

end IsBasisTuple

/-! ### Signs of permutations -/

/-- The sign of a permutation as an element of `SignType`. -/
def permSign (σ : Equiv.Perm (Fin r)) : SignType := SignType.sign ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

theorem permSign_mul (σ τ : Equiv.Perm (Fin r)) : permSign (σ * τ) = permSign σ * permSign τ := by
  rw [permSign, Equiv.Perm.sign_mul, Units.val_mul, sign_mul, permSign, permSign]

theorem permSign_swap {i j : Fin r} (h : i ≠ j) : permSign (Equiv.swap i j) = -1 := by
  rw [permSign, Equiv.Perm.sign_swap h]
  rfl

theorem permSign_one : permSign (1 : Equiv.Perm (Fin r)) = 1 := by
  rw [permSign, Equiv.Perm.sign_one]
  rfl

theorem permSign_mul_self (σ : Equiv.Perm (Fin r)) : permSign σ * permSign σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [permSign, h] <;> rfl

/-- A permutation that fixes `0` is given by a permutation of the other elements. -/
theorem exists_perm_succ (π : Equiv.Perm (Fin (r + 1))) (h : π 0 = 0) :
    ∃ π' : Equiv.Perm (Fin r), permSign π = permSign π' ∧ ∀ l, π l.succ = (π' l).succ := by
  obtain ⟨⟨q, π'⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective π
  rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h
  subst h
  refine ⟨π', ?_, fun l => ?_⟩
  · rw [permSign, Equiv.Perm.decomposeFin.symm_sign, permSign]
    simp
  · rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]

/-! ### Existence -/

/-- The property that characterizes the chirotopes of an oriented matroid. -/
structure IsCompatible (M : OrientedMatroid E) (χ : (Fin r → E) → SignType) : Prop where
  ne_zero_iff : ∀ x, χ x ≠ 0 ↔ M.IsBasisTuple x
  comp_perm : ∀ (x : Fin r → E) (σ : Equiv.Perm (Fin r)), χ (x ∘ σ) = permSign σ * χ x
  mul_eq_mul : ∀ {x j D}, M.IsBasisTuple x → D ∈ M.covectors → (∀ l, l ≠ j → D (x l) = 0) →
    ∀ e, χ (Function.update x j e) * D (x j) = χ x * D e

section Step

variable {χ : (Fin r → E) → SignType} {x : Fin (r + 1) → E} {i l : Fin (r + 1)}

/-- The orientation of the tuple with `p` at the place `i` in terms of a chirotope of the
contraction of `p`. -/
private def pivot (χ : (Fin r → E) → SignType) (i : Fin (r + 1)) (x : Fin (r + 1) → E) : SignType :=
  permSign (Equiv.swap 0 i) * χ (Fin.tail (x ∘ Equiv.swap 0 i))

private theorem pivot_aux : ∀ a b c : SignType, b * b = 1 → a * b * (b * c) = a * c := by decide

private theorem pivot_eq (h : (M.loopContract {p}).IsCompatible χ) (x : Fin (r + 1) → E)
    (σ : Equiv.Perm (Fin (r + 1))) (hσ : σ 0 = i) :
    pivot χ i x = permSign σ * χ (Fin.tail (x ∘ σ)) := by
  obtain ⟨π, hπ, h1⟩ := exists_perm_succ (σ⁻¹ * Equiv.swap 0 i) (by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, ← hσ]
    exact σ.symm_apply_apply 0)
  have h2 : Equiv.swap 0 i = σ * (σ⁻¹ * Equiv.swap 0 i) := by rw [mul_inv_cancel_left]
  have h3 : Fin.tail (x ∘ Equiv.swap 0 i) = Fin.tail (x ∘ σ) ∘ π := funext fun l => by
    change x (Equiv.swap 0 i l.succ) = x (σ (π l).succ)
    rw [← h1 l, Equiv.Perm.mul_apply]
    exact congrArg x (σ.apply_symm_apply _).symm
  rw [pivot, h3, h.comp_perm, h2, permSign_mul, hπ]
  exact pivot_aux _ _ _ (permSign_mul_self π)

private theorem pivot_update (x : Fin (r + 1) → E) (e : E) :
    pivot χ i (Function.update x i e) = pivot χ i x := by
  rw [pivot, pivot]
  congr 2
  funext l
  refine update_of_ne (fun h => ?_) _ _
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
  exact Fin.succ_ne_zero l h

private theorem neg_mul_aux : ∀ a b : SignType, -1 * a * b = -(a * b) := by decide

/-- The exchange of the place of `p`. -/
private theorem pivot_swap (h : (M.loopContract {p}).IsCompatible χ) (hil : i ≠ l) :
    pivot χ l x = -pivot χ i (Function.update x l (x i)) := by
  rw [pivot_eq h x (Equiv.swap i l * Equiv.swap 0 i) (by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_left]), permSign_mul,
    permSign_swap hil, neg_mul_aux, pivot]
  congr 3
  funext m
  change x (Equiv.swap i l (Equiv.swap 0 i m.succ)) =
    Function.update x l (x i) (Equiv.swap 0 i m.succ)
  have hm : Equiv.swap 0 i m.succ ≠ i := fun h => by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
    exact Fin.succ_ne_zero m h
  by_cases hml : Equiv.swap 0 i m.succ = l
  · rw [hml, Equiv.swap_apply_right, update_self]
  · rw [Equiv.swap_apply_of_ne_of_ne hm hml, update_of_ne hml]

private theorem cons_tail_eq (x : Fin (r + 1) → E) :
    (Fin.cons p (Fin.tail (x ∘ Equiv.swap 0 i)) : Fin (r + 1) → E) =
      Function.update x i p ∘ Equiv.swap 0 i := by
  funext m
  refine Fin.cases ?_ (fun m => ?_) m
  · rw [Fin.cons_zero, Function.comp_apply, Equiv.swap_apply_left, update_self]
  · rw [Fin.cons_succ, Function.comp_apply, update_of_ne fun h => ?_]
    · rfl
    · rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
      exact Fin.succ_ne_zero m h

/-- The tuple with `p` at the place `i` is a basis if and only if the rest is a basis of the
contraction. -/
private theorem isBasisTuple_tail_iff (hD : D ∈ M.covectors) (hp : D p ≠ 0) :
    (M.loopContract {p}).IsBasisTuple (Fin.tail (x ∘ Equiv.swap 0 i)) ↔
      M.IsBasisTuple (Function.update x i p) := by
  rw [IsBasisTuple.loopContract_iff hD hp, cons_tail_eq]
  refine ⟨fun h => ?_, fun h => h.comp_perm _⟩
  have h1 := h.comp_perm (Equiv.swap 0 i)
  rwa [Function.comp_assoc, ← Equiv.Perm.coe_mul, Equiv.swap_mul_self, Equiv.Perm.coe_one,
    Function.comp_id] at h1

private theorem pivot_ne_zero_iff (h : (M.loopContract {p}).IsCompatible χ) (hD : D ∈ M.covectors)
    (hp : D p ≠ 0) : pivot χ i x ≠ 0 ↔ M.IsBasisTuple (Function.update x i p) := by
  rw [← isBasisTuple_tail_iff hD hp, ← h.ne_zero_iff, pivot]
  exact aux _ _ (permSign_mul_self _)
where
  aux : ∀ a b : SignType, a * a = 1 → (a * b ≠ 0 ↔ b ≠ 0) := by decide

/-- The exchange of another entry. -/
private theorem pivot_mul_eq_mul (h : (M.loopContract {p}).IsCompatible χ)
    (hx : M.IsBasisTuple (Function.update x i p)) (hil : i ≠ l) (hD : D ∈ M.covectors)
    (hp : D p = 0) (h0 : ∀ m, m ≠ i → m ≠ l → D (x m) = 0) (e : E) :
    pivot χ i (Function.update x l e) * D (x l) = pivot χ i x * D e := by
  obtain ⟨D₀, hD₀, h1, -⟩ := hx.exists_dual i
  rw [update_self] at h1
  obtain ⟨m, hm⟩ : ∃ m : Fin r, Equiv.swap 0 i m.succ = l := by
    refine ⟨(Equiv.swap 0 i l).pred fun h => ?_, ?_⟩
    · rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
      exact hil h.symm
    · rw [Fin.succ_pred, Equiv.swap_apply_self]
  have h2 : Fin.tail (Function.update x l e ∘ Equiv.swap 0 i) =
      Function.update (Fin.tail (x ∘ Equiv.swap 0 i)) m e := by
    funext a
    change Function.update x l e (Equiv.swap 0 i a.succ) = _
    by_cases ham : a = m
    · rw [ham, hm, update_self, update_self]
    · rw [update_of_ne ham, update_of_ne fun h => ham ?_]
      · rfl
      · exact Fin.succ_injective _ ((Equiv.swap 0 i).injective (h.trans hm.symm))
  have h3 := h.mul_eq_mul (j := m) (D := D) ((isBasisTuple_tail_iff hD₀ h1).mpr hx)
    ⟨hD, fun a ha => (Set.mem_singleton_iff.mp ha) ▸ hp⟩ (fun a ha => h0 _ (fun h => ?_)
      fun h => ha ?_) e
  · have h4 : D (Fin.tail (x ∘ Equiv.swap 0 i) m) = D (x l) := by
      change D (x (Equiv.swap 0 i m.succ)) = _
      rw [hm]
    rw [h4] at h3
    rw [pivot, pivot, h2, mul_assoc, h3, mul_assoc]
  · rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
    exact Fin.succ_ne_zero a h
  · exact Fin.succ_injective _ ((Equiv.swap 0 i).injective (h.trans hm.symm))

/-- The value of the chirotope at a basis `x`, computed with the place `i`. -/
private def value (χ : (Fin r → E) → SignType) (p : E) (x : Fin (r + 1) → E) (i : Fin (r + 1))
    (D : E → SignType) : SignType := D p * D (x i) * pivot χ i x

private theorem value_aux₁ {a b c d f : SignType} (h : a * d = b * c) (h1 : a ≠ 0) (h2 : b ≠ 0)
    (h3 : c ≠ 0) (h4 : d ≠ 0) : a * b * f = c * d * f := by
  rcases elim_aux₃ a h1 with rfl | rfl <;> rcases elim_aux₃ b h2 with rfl | rfl <;>
    rcases elim_aux₃ c h3 with rfl | rfl <;> rcases elim_aux₃ d h4 with rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

private theorem value_aux₂ {a b c d f g : SignType} (h1 : a ≠ 0) (h2 : b ≠ 0)
    (h3 : c ≠ 0) (h4 : d ≠ 0) (h : -g * (-(a * c) * d) = f * b) : a * b * f = c * d * g := by
  rcases elim_aux₃ a h1 with rfl | rfl <;> rcases elim_aux₃ b h2 with rfl | rfl <;>
    rcases elim_aux₃ c h3 with rfl | rfl <;> rcases elim_aux₃ d h4 with rfl | rfl <;>
    revert f g <;> decide

/-- The value does not depend on the place `i`. -/
private theorem value_eq (h : (M.loopContract {p}).IsCompatible χ) (hx : M.IsBasisTuple x)
    (hD : D ∈ M.covectors) (h0 : ∀ m, m ≠ i → D (x m) = 0) (hi : D (x i) ≠ 0) (hp : D p ≠ 0)
    (hD' : D' ∈ M.covectors) (h0' : ∀ m, m ≠ l → D' (x m) = 0) (hl : D' (x l) ≠ 0)
    (hp' : D' p ≠ 0) : value χ p x i D = value χ p x l D' := by
  by_cases hil : i = l
  · subst hil
    exact value_aux₁ (hx.mul_eq_mul hD hD' h0 h0' p) hp hi hp' hl
  · obtain ⟨Z, hZ, h1, h2, h3, -⟩ := exists_eliminate hD hD' hp'
    have h4 := pivot_mul_eq_mul h (hx.update hD h0 hp) hil hZ h1
      (fun m hmi hml => (h2 _ (h0' m hml)).trans (h0 m hmi)) (x i)
    rw [h2 _ (h0' i hil), h3 _ (h0 l fun h => hil h.symm)] at h4
    refine value_aux₂ hp hi hp' hl ?_
    rw [pivot_swap h hil, neg_neg]
    exact h4

/-- The step of the induction. -/
private theorem exists_isCompatible_succ (hD : D ∈ M.covectors) (hp : D p ≠ 0)
    (h : (M.loopContract {p}).IsCompatible χ) :
    ∃ χ' : (Fin (r + 1) → E) → SignType, M.IsCompatible χ' := by
  classical
  have hex : ∀ x : Fin (r + 1) → E, ∃ s, (¬M.IsBasisTuple x → s = 0) ∧
      ∀ i, ∀ D ∈ M.covectors, M.IsBasisTuple x → D (x i) ≠ 0 → (∀ l, l ≠ i → D (x l) = 0) →
        D p ≠ 0 → s = value χ p x i D := fun x => by
    by_cases hx : M.IsBasisTuple x
    · obtain ⟨i, D', hD', h1, h2, h3⟩ := hx.exists_dual_apply_ne_zero hD hp
      exact ⟨value χ p x i D', fun h => absurd hx h, fun l D hD _ h4 h5 h6 =>
        value_eq h hx hD' h2 h1 h3 hD h5 h4 h6⟩
    · exact ⟨0, fun _ => rfl, fun _ _ _ h => absurd h hx⟩
  choose χ' h0 hval using hex
  have hne : ∀ x, χ' x ≠ 0 ↔ M.IsBasisTuple x := fun x => by
    refine ⟨fun h => not_not.mp (mt (h0 x) h), fun hx => ?_⟩
    obtain ⟨i, D', hD', h1, h2, h3⟩ := hx.exists_dual_apply_ne_zero hD hp
    rw [hval x i D' hD' hx h1 h2 h3]
    exact mul_ne_zero (mul_ne_zero h3 h1)
      ((pivot_ne_zero_iff h hD hp).mpr (hx.update hD' h2 h3))
  refine ⟨χ', hne, fun x σ => ?_, fun {x j D'} hx hD' h1 e => ?_⟩
  · by_cases hx : M.IsBasisTuple x
    · obtain ⟨i, D', hD', h1, h2, h3⟩ := hx.exists_dual_apply_ne_zero hD hp
      rw [hval x i D' hD' hx h1 h2 h3, hval (x ∘ σ) (σ.symm i) D' hD' (hx.comp_perm σ)
        (by simpa using h1) (fun l hl => h2 _ fun h => hl (by rw [← h, Equiv.symm_apply_apply])) h3,
        value, value, pivot, pivot_eq h x (σ * Equiv.swap 0 (σ.symm i)) (by simp), permSign_mul,
        Function.comp_apply, Equiv.apply_symm_apply, Equiv.Perm.coe_mul, Function.comp_assoc]
      exact aux₁ _ _ _ _ (permSign_mul_self σ)
    · have hx' : ¬M.IsBasisTuple (x ∘ σ) := fun h => hx (by
        have h1 := h.comp_perm σ⁻¹
        rwa [Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one,
          Function.comp_id] at h1)
      rw [h0 x hx, h0 _ hx', mul_zero]
  · by_cases hj : D' (x j) = 0
    · rw [hx.eq_zero_of_apply hD' h1 hj, Pi.zero_apply, Pi.zero_apply, mul_zero, mul_zero]
    by_cases he : D' e = 0
    · rw [he, mul_zero, h0 _ fun h' => IsBasisTuple.apply_ne_zero_of_update hD' h1 hj h' he,
        zero_mul]
    have hx' := hx.update hD' h1 he
    have h1' : ∀ l, l ≠ j → D' (Function.update x j e l) = 0 := fun l hl => by
      rw [update_of_ne hl, h1 l hl]
    by_cases hp' : D' p = 0
    · -- another dual covector is not zero at `p`
      obtain ⟨i, D₁, hD₁, h2, h3, h4⟩ := hx.exists_dual_apply_ne_zero hD hp
      have hij : i ≠ j := fun hij => by
        subst hij
        have h5 := hx.mul_eq_mul hD₁ hD' h3 h1 p
        rw [hp', mul_zero] at h5
        exact mul_ne_zero h4 hj h5
      obtain ⟨Z, hZ, hZe, h5, -⟩ := exists_eliminate hD₁ hD' he
      have h6 := h5 _ (h1 i hij)
      have h7 : ∀ l, l ≠ i → Z (Function.update x j e l) = 0 := fun l hl => by
        by_cases hlj : l = j
        · rw [hlj, update_self, hZe]
        · rw [update_of_ne hlj, h5 _ (h1 l hlj), h3 l hl]
      rw [hval x i D₁ hD₁ hx h2 h3 h4, hval _ i Z hZ hx' (by rwa [update_of_ne hij, h6])
        h7 (by rwa [h5 p hp']), value, value, update_of_ne hij, h5 p hp', h6,
        mul_assoc, pivot_mul_eq_mul h (hx.update hD₁ h3 h4) hij hD' hp'
          (fun m _ hm => h1 m hm) e, mul_assoc, mul_assoc, mul_assoc]
    · rw [hval x j D' hD' hx hj h1 hp', hval _ j D' hD' hx' (by rwa [update_self]) h1' hp', value,
        value, pivot_update, update_self]
      exact aux₂ _ _ _ _
where
  aux₁ : ∀ a b c d : SignType, a * a = 1 → b * (c * d) = a * (b * (a * c * d)) := by decide
  aux₂ : ∀ a b c d : SignType, a * b * c * d = a * d * c * b := by decide

end Step

/-! ### The chirotope -/

/-- If a covector is not zero at `f`, then for some `i` its value at `f` is its value at `x i`,
transported by the dual covector for `x i`. -/
theorem IsBasisTuple.exists_apply_eq {x : Fin r → E} (h : M.IsBasisTuple x)
    {δ : Fin r → E → SignType} (hδ : ∀ i, δ i ∈ M.covectors) (h1 : ∀ i, δ i (x i) ≠ 0)
    (h2 : ∀ i l, l ≠ i → δ i (x l) = 0) {f : E} (hD : D ∈ M.covectors) (hf : D f ≠ 0) :
    ∃ i, D f = D (x i) * δ i (x i) * δ i f := by
  by_contra! hcon
  suffices H : ∀ S : Finset (Fin r), ∃ Z ∈ M.covectors, Z f = D f ∧ (∀ l ∈ S, Z (x l) = 0) ∧
      ∀ l ∉ S, Z (x l) = D (x l) by
    obtain ⟨Z, hZ, h3, h4, -⟩ := H Finset.univ
    rw [h.eq_zero Z hZ fun l => h4 l (Finset.mem_univ l)] at h3
    exact hf h3.symm
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨D, hD, rfl, by simp, fun _ _ => rfl⟩
  | insert i S hi ih =>
    obtain ⟨Z, hZ, h3, h4, h5⟩ := ih
    obtain ⟨W, hW, hWi, h6, -, -, h7⟩ := exists_eliminate hZ (hδ i) (h1 i)
    refine ⟨W, hW, (h7 f (h3 ▸ hf) ?_).trans h3, fun l hl => ?_, fun l hl => ?_⟩
    · rw [h3, h5 i hi]
      exact hcon i
    · rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hWi
      · exact (h6 _ (h2 i l fun h => hi (h ▸ hl))).trans (h4 l hl)
    · rw [Finset.mem_insert, not_or] at hl
      exact (h6 _ (h2 i l hl.1)).trans (h5 l hl.2)

namespace IsCompatible

variable {χ χ' : (Fin r → E) → SignType} {x y : Fin r → E}

theorem map_swap (h : M.IsCompatible χ) (x : Fin r → E) {i j : Fin r} (hij : i ≠ j) :
    χ (x ∘ Equiv.swap i j) = -χ x := by
  rw [h.comp_perm, permSign_swap hij, neg_one_mul]

theorem update_eq (h : M.IsCompatible χ) (hx : M.IsBasisTuple x) {j : Fin r}
    (hD : D ∈ M.covectors) (h1 : ∀ l, l ≠ j → D (x l) = 0) (hj : D (x j) ≠ 0) (e : E) :
    χ (Function.update x j e) = χ x * D e * D (x j) := by
  rw [← h.mul_eq_mul hx hD h1 e]
  exact aux _ _ hj
where
  aux : ∀ a b : SignType, b ≠ 0 → a = a * b * b := by decide

theorem exchange (h : M.IsCompatible χ) (hxy : χ x * χ y ≠ 0) (j : Fin r) :
    ∃ i, χ (Function.update x j (y i)) * χ (Function.update y i (x j)) = χ x * χ y := by
  have hx := (h.ne_zero_iff x).mp (left_ne_zero_of_mul hxy)
  have hy := (h.ne_zero_iff y).mp (right_ne_zero_of_mul hxy)
  obtain ⟨D, hD, h1, h2⟩ := hx.exists_dual j
  choose δ hδ h3 h4 using hy.exists_dual
  obtain ⟨i, hi⟩ := hy.exists_apply_eq hδ h3 h4 hD h1
  refine ⟨i, ?_⟩
  rw [h.update_eq hx hD h2 h1, h.update_eq hy (hδ i) (h4 i) (h3 i)]
  exact aux h1 hi
where
  aux {a b c d s t : SignType} (h : a ≠ 0) (h1 : a = b * c * d) :
      s * b * a * (t * d * c) = s * t := by
    subst h1
    revert b c d s t
    intro b c d s t h
    have h2 : b * (b * c * d) * (d * c) = 1 := by revert b c d; decide
    calc s * b * (b * c * d) * (t * d * c) = s * t * (b * (b * c * d) * (d * c)) := by ac_rfl
      _ = s * t := by rw [h2, mul_one]

/-- The chirotope given by a compatible function. -/
def toChirotope (h : M.IsCompatible χ) (hx : ∃ x : Fin r → E, M.IsBasisTuple x) :
    Chirotope E r where
  toFun := χ
  exists_ne_zero := hx.imp fun x => (h.ne_zero_iff x).mpr
  map_swap x _ _ hij := h.map_swap x hij
  exchange hxy j := h.exchange hxy j

theorem cocircuitVector_mem (h : M.IsCompatible χ) (hx : ∃ x : Fin r → E, M.IsBasisTuple x)
    (x : Fin r → E) (j : Fin r) : (h.toChirotope hx).cocircuitVector x j ∈ M.covectors := by
  by_cases h0 : (h.toChirotope hx).cocircuitVector x j = 0
  · rw [h0]
    exact M.zero_mem
  obtain ⟨e, he⟩ := Function.ne_iff.mp h0
  have hb := (h.ne_zero_iff _).mp he
  obtain ⟨D, hD, h1, h2⟩ := hb.exists_dual j
  have h3 : (h.toChirotope hx).cocircuitVector x j =
      fun a => χ (Function.update x j e) * D (Function.update x j e j) * D a := funext fun a => by
    have h4 := h.update_eq hb hD h2 h1 a
    rw [update_idem] at h4
    exact h4.trans (mul_right_comm _ _ _)
  rw [h3]
  exact smul_mem_covectors hD (mul_ne_zero he h1)

private theorem opp_aux₁ {a b c d s : SignType} (h : a = b * c * d) :
    -(s * d * c) * b = -(s * a) := by
  subst h
  revert b c d s
  decide

private theorem opp_aux₂ {a b c d u v s : SignType} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : a = b * c * (-(d * u) * v)) : -(s * d * c) * b = -(-(s * u * v) * a) := by
  subst h
  rcases elim_aux₃ u hu with rfl | rfl <;> rcases elim_aux₃ v hv with rfl | rfl <;>
    revert b c d s <;> decide

private theorem opp_aux₃ : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → a = b ∨ a = -b := by decide

/-- **The chirotope of an oriented matroid** defines the oriented matroid. -/
theorem toOrientedMatroid_toChirotope [Finite E] (h : M.IsCompatible χ)
    (hx : ∃ x : Fin r → E, M.IsBasisTuple x) : (h.toChirotope hx).toOrientedMatroid = M := by
  set X := h.toChirotope hx
  have h2 : X.cocircuitSet ⊆ M.covectors := by
    rintro _ ⟨-, x, j, rfl | rfl⟩
    exacts [h.cocircuitVector_mem hx x j, M.neg_mem (h.cocircuitVector_mem hx x j)]
  refine OrientedMatroid.ext (Set.Subset.antisymm ?_ ?_)
  · rw [← orthogonal_vectors M, ← orthogonal_vectors X.toOrientedMatroid]
    refine orthogonal_anti ?_
    rw [show X.toOrientedMatroid.vectors = orthogonal X.cocircuitSet from
      X.isDualPair.vectors_toOrientedMatroid]
    exact orthogonal_anti h2
  · rintro Y hY C ⟨x, f, hx0, hf, hC⟩
    suffices H : X.circuitVector x f ⟂ₛ Y by
      rcases hC with rfl | rfl
      exacts [H, H.symm.neg_right.symm]
    have hb := (h.ne_zero_iff x).mp hx0
    choose δ hδ h3 h4 using hb.exists_dual
    have hval : ∀ i, X.circuitVector x f (x i) = -(χ x * δ i f * δ i (x i)) := fun i => by
      rw [X.circuitVector_apply hx0 hf]
      exact congrArg _ (h.update_eq hb (hδ i) (h4 i) (h3 i) f)
    refine Chirotope.orth_of_forall fun g hg => ?_
    by_cases hgf : g = f
    · subst hgf
      obtain ⟨i, hi⟩ := hb.exists_apply_eq hδ h3 h4 hY (right_ne_zero_of_mul hg)
      refine ⟨x i, ?_⟩
      rw [hval, X.circuitVector_apply_self]
      exact opp_aux₁ hi
    by_cases hgx : g ∈ Set.range x
    swap
    · rw [X.circuitVector_apply_of_notMem hgf hgx, zero_mul] at hg
      exact absurd rfl hg
    obtain ⟨i, rfl⟩ := hgx
    by_cases hYf : Y f = 0
    · -- the basis with `f` at the place `i`
      have hif : δ i f ≠ 0 := fun h0 => by
        rw [hval, h0, mul_zero, zero_mul, neg_zero, zero_mul] at hg
        exact hg rfl
      have hb' := hb.update (hδ i) (h4 i) hif
      have hex : ∀ k, ∃ Z ∈ M.covectors, Z (Function.update x i f k) ≠ 0 ∧
          (∀ l, l ≠ k → Z (Function.update x i f l) = 0) ∧
          (k ≠ i → Z (x k) = δ k (x k) ∧ Z (x i) = -(δ k f * δ i f) * δ i (x i)) := fun k => by
        by_cases hki : k = i
        · subst hki
          exact ⟨δ k, hδ k, by rwa [update_self], fun l hl => by rw [update_of_ne hl, h4 k l hl],
            fun h => absurd rfl h⟩
        · obtain ⟨Z, hZ, hZf, h5, h6, -⟩ := exists_eliminate (hδ k) (hδ i) hif
          refine ⟨Z, hZ, ?_, fun l hl => ?_, fun _ => ⟨h5 _ (h4 i k hki), h6 _ (h4 k i ?_)⟩⟩
          · rw [update_of_ne hki, h5 _ (h4 i k hki)]
            exact h3 k
          · by_cases hli : l = i
            · rw [hli, update_self, hZf]
            · rw [update_of_ne hli, h5 _ (h4 i l hli), h4 k l hl]
          · exact fun h => hki h.symm
      choose δ' hδ' h5 h6 h7 using hex
      obtain ⟨k, hk⟩ := hb'.exists_apply_eq hδ' h5 h6 hY (right_ne_zero_of_mul hg)
      have hki : k ≠ i := fun hki => by
        rw [hki, update_self, hYf, zero_mul, zero_mul] at hk
        exact right_ne_zero_of_mul hg hk
      rw [update_of_ne hki, (h7 k hki).1, (h7 k hki).2] at hk
      refine ⟨x k, ?_⟩
      rw [hval, hval]
      exact opp_aux₂ hif (h3 i) hk
    · obtain ⟨k, hk⟩ := hb.exists_apply_eq hδ h3 h4 hY hYf
      have h5 : X.circuitVector x f (x k) * Y (x k) = -(X.circuitVector x f f * Y f) := by
        rw [hval, X.circuitVector_apply_self]
        exact opp_aux₁ hk
      have h7 : X.circuitVector x f f * Y f ≠ 0 :=
        mul_ne_zero (by rwa [X.circuitVector_apply_self]) hYf
      rcases opp_aux₃ _ _ hg h7 with h6 | h6
      · exact ⟨x k, h5.trans (by rw [h6])⟩
      · exact ⟨f, by rw [h6, neg_neg]⟩

/-- **Uniqueness of the chirotope** up to sign. -/
theorem eq_or_eq_neg (h : M.IsCompatible χ) (h' : M.IsCompatible χ') :
    (∀ x, χ x = χ' x) ∨ ∀ x, χ x = -χ' x := by
  classical
  by_cases hx₀ : ∃ x : Fin r → E, M.IsBasisTuple x
  swap
  · refine Or.inl fun x => ?_
    have h1 : ¬M.IsBasisTuple x := fun h => hx₀ ⟨x, h⟩
    rw [not_not.mp (mt (h.ne_zero_iff x).mp h1), not_not.mp (mt (h'.ne_zero_iff x).mp h1)]
  obtain ⟨x₀, hx₀⟩ := hx₀
  -- the quotient is constant on bases
  have key : ∀ y, M.IsBasisTuple y → ∀ n, ∀ x, M.IsBasisTuple x →
      (Finset.univ.filter fun i => x i ∉ Set.range y).card = n → χ x * χ' x = χ y * χ' y := by
    intro y hy n
    induction n with
    | zero =>
      intro x hx hn
      have h1 : ∀ i, ∃ j, y j = x i := fun i => by
        by_contra hi
        have := Finset.card_eq_zero.mp hn
        exact Finset.notMem_empty i (this ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      choose σ hσ using h1
      have hinj : Injective σ := fun i j hij => hx.injective (by rw [← hσ i, ← hσ j, hij])
      have h2 : x = y ∘ Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj) :=
        funext fun i => (hσ i).symm
      rw [h2, h.comp_perm, h'.comp_perm]
      exact aux₁ _ _ _ (permSign_mul_self _)
    | succ n ih =>
      intro x hx hn
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (hn.symm ▸ Nat.succ_pos n :
        0 < (Finset.univ.filter fun i => x i ∉ Set.range y).card)
      have hj' := (Finset.mem_filter.mp hj).2
      obtain ⟨D, hD, h1, h2⟩ := hx.exists_dual j
      obtain ⟨i, hi⟩ : ∃ i, D (y i) ≠ 0 := by
        by_contra! hcon
        exact h1 (congrFun (hy.eq_zero D hD hcon) _)
      rw [← ih _ (hx.update hD h2 hi) ?_, h.update_eq hx hD h2 h1, h'.update_eq hx hD h2 h1]
      · exact aux₂ _ _ _ _ hi h1
      · have h3 : (Finset.univ.filter fun l => Function.update x j (y i) l ∉ Set.range y) =
            (Finset.univ.filter fun l => x l ∉ Set.range y).erase j := by
          ext l
          rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
          by_cases hl : l = j
          · subst hl
            simp
          · simp [hl]
        rw [h3, Finset.card_erase_of_mem hj, hn, Nat.add_sub_cancel]
  have h1 : ∀ x, ¬M.IsBasisTuple x → χ x = 0 ∧ χ' x = 0 := fun x hx =>
    ⟨not_not.mp (mt (h.ne_zero_iff x).mp hx), not_not.mp (mt (h'.ne_zero_iff x).mp hx)⟩
  rcases elim_aux₃ _ (mul_ne_zero ((h.ne_zero_iff x₀).mpr hx₀) ((h'.ne_zero_iff x₀).mpr hx₀))
    with h2 | h2
  · refine Or.inl fun x => ?_
    by_cases hx : M.IsBasisTuple x
    · exact aux₃ _ _ ((key x₀ hx₀ _ x hx rfl).trans h2)
    · rw [(h1 x hx).1, (h1 x hx).2]
  · refine Or.inr fun x => ?_
    by_cases hx : M.IsBasisTuple x
    · exact aux₄ _ _ ((key x₀ hx₀ _ x hx rfl).trans h2)
    · rw [(h1 x hx).1, (h1 x hx).2, neg_zero]
where
  aux₁ : ∀ a b c : SignType, a * a = 1 → a * b * (a * c) = b * c := by decide
  aux₂ : ∀ a b c d : SignType, c ≠ 0 → d ≠ 0 → a * b = a * c * d * (b * c * d) := by decide
  aux₃ : ∀ a b : SignType, a * b = 1 → a = b := by decide
  aux₄ : ∀ a b : SignType, a * b = -1 → a = -b := by decide

end IsCompatible

/-- Every oriented matroid with a basis of `r` elements has a compatible function. -/
theorem exists_isCompatible {r : ℕ} (M : OrientedMatroid E) (x : Fin r → E)
    (hx : M.IsBasisTuple x) : ∃ χ : (Fin r → E) → SignType, M.IsCompatible χ := by
  induction r generalizing M with
  | zero =>
    refine ⟨fun _ => 1, fun y => ?_, fun y σ => ?_, fun {_ j} => j.elim0⟩
    · rw [Subsingleton.elim y x]
      exact ⟨fun _ => hx, fun _ => one_ne_zero⟩
    · rw [Subsingleton.elim σ 1, permSign_one, mul_one]
  | succ r ih =>
    obtain ⟨D, hD, hp, -⟩ := hx.exists_dual 0
    obtain ⟨χ, hχ⟩ := ih (M.loopContract {x 0}) (Fin.tail x)
      ((IsBasisTuple.loopContract_iff hD hp).mpr (by rwa [Fin.cons_self_tail]))
    exact exists_isCompatible_succ hD hp hχ

section Finite

variable [Finite E]

/-- The tuples of distinct elements of a base are bases. -/
theorem isBasisTuple_of_isBase {x : Fin r → E} (hx : Injective x)
    (h : M.toMatroid.IsBase (Set.range x)) : M.IsBasisTuple x where
  exists_dual i := by
    obtain ⟨X, hX, h1, h2⟩ := indep_toMatroid.mp h.indep (x i) ⟨i, rfl⟩
    exact ⟨X, hX, h1, fun l hl => h2 _ ⟨l, rfl⟩ fun h => hl (hx h)⟩
  eq_zero D hD h1 := funext fun e => by
    have h2 : e ∈ M.toMatroid.closure (Set.range x) := by
      rw [h.closure_eq]
      exact Set.mem_univ e
    refine mem_closure_toMatroid.mp h2 D hD ?_
    rintro _ ⟨l, rfl⟩
    exact h1 l

theorem exists_isBasisTuple (M : OrientedMatroid E) :
    ∃ x : Fin M.rank → E, M.IsBasisTuple x := by
  obtain ⟨B, hB⟩ := M.toMatroid.exists_isBase
  have h1 : Nat.card B = M.rank := by
    have h2 := hB.encard_eq_eRank
    rw [← coe_rank, ← (Set.toFinite B).cast_ncard_eq] at h2
    rw [Nat.card_coe_set_eq]
    exact_mod_cast h2
  let e := (Finite.equivFinOfCardEq h1).symm
  refine ⟨fun i => e i, isBasisTuple_of_isBase (Subtype.val_injective.comp e.injective) ?_⟩
  rwa [show Set.range (fun i => (e i : E)) = B by
    rw [show (fun i => (e i : E)) = Subtype.val ∘ e from rfl, e.surjective.range_comp,
      Subtype.range_coe]]

/-- **Every oriented matroid has a chirotope** (Lawrence, *Oriented matroids and multiply ordered
sets*, 1982): an oriented matroid of rank `r` on a finite set is the oriented matroid of a chirotope
of rank `r`. -/
theorem exists_chirotope (M : OrientedMatroid E) :
    ∃ χ : Chirotope E M.rank, χ.toOrientedMatroid = M := by
  obtain ⟨x, hx⟩ := M.exists_isBasisTuple
  obtain ⟨χ, hχ⟩ := M.exists_isCompatible x hx
  exact ⟨hχ.toChirotope ⟨x, hx⟩, hχ.toOrientedMatroid_toChirotope ⟨x, hx⟩⟩

end Finite

end OrientedMatroid

namespace Chirotope

open OrientedMatroid

/-- A permutation of the entries changes the orientation by the sign of the permutation. -/
theorem comp_perm (χ : Chirotope E r) (x : Fin r → E) (σ : Equiv.Perm (Fin r)) :
    χ (x ∘ σ) = permSign σ * χ x := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => rw [permSign_one, one_mul, Equiv.Perm.coe_one, Function.comp_id]
  | mul_swap σ i j hij ih =>
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]
    exact (χ.map_swap _ hij).trans (by
      rw [permSign_mul, permSign_swap hij, mul_neg_one, neg_mul]
      exact congrArg _ ih)

variable [Finite E] (χ χ' : Chirotope E r)

theorem isBasisTuple_iff (x : Fin r → E) : χ.toOrientedMatroid.IsBasisTuple x ↔ χ x ≠ 0 := by
  refine ⟨fun h => ?_, fun h => isBasisTuple_of_isBase (χ.injective h) (χ.isBase_range h)⟩
  have h1 : χ.toOrientedMatroid.toMatroid.IsBase (Set.range x) := by
    rw [Matroid.isBase_iff_indep_closure_eq, ground_toMatroid]
    refine ⟨?_, Set.eq_univ_of_forall fun f => mem_closure_toMatroid.mpr fun X hX h1 => ?_⟩
    · rw [indep_toMatroid]
      rintro _ ⟨i, rfl⟩
      obtain ⟨D, hD, h1, h2⟩ := h.exists_dual i
      refine ⟨D, hD, h1, ?_⟩
      rintro _ ⟨l, rfl⟩ hl
      exact h2 l fun h => hl (h ▸ rfl)
    · rw [h.eq_zero X hX fun l => h1 _ ⟨l, rfl⟩, Pi.zero_apply]
  obtain ⟨y, hy, hxy⟩ := χ.isBase_toMatroid_iff.mp h1
  -- the tuples `x` and `y` differ by a permutation
  have h2 : ∀ i, ∃ j, x j = y i := fun i => by
    have : y i ∈ Set.range x := hxy ▸ ⟨i, rfl⟩
    exact this
  choose σ hσ using h2
  have hinj : Injective σ := fun i j hij => χ.injective hy (by rw [← hσ i, ← hσ j, hij])
  have h3 : y = x ∘ Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj) :=
    funext fun i => (hσ i).symm
  intro h0
  rw [h3, χ.comp_perm, h0, mul_zero] at hy
  exact hy rfl

/-- A chirotope is compatible with its oriented matroid. -/
theorem isCompatible : χ.toOrientedMatroid.IsCompatible χ where
  ne_zero_iff x := (χ.isBasisTuple_iff x).symm
  comp_perm := χ.comp_perm
  mul_eq_mul {x j D} hx hD h1 e := by
    have h := hx.mul_eq_mul (χ.cocircuitVector_mem_covectors x j) hD
      (fun l hl => χ.cocircuitVector_apply_of_ne hl) h1 e
    rwa [cocircuitVector_apply_self] at h

/-- **The chirotope of an oriented matroid is unique up to sign.** -/
theorem toOrientedMatroid_eq_iff :
    χ.toOrientedMatroid = χ'.toOrientedMatroid ↔ (∀ x, χ x = χ' x) ∨ ∀ x, χ x = -χ' x := by
  refine ⟨fun h => χ.isCompatible.eq_or_eq_neg (h ▸ χ'.isCompatible), fun h => ?_⟩
  refine ext_cocircuits ?_
  rw [cocircuits_toOrientedMatroid, cocircuits_toOrientedMatroid]
  rcases h with h | h
  · rw [show χ = χ' from Chirotope.ext (funext h)]
  · have h1 : ∀ x j, χ.cocircuitVector x j = -χ'.cocircuitVector x j := fun x j =>
      funext fun e => h _
    ext D
    refine and_congr_right fun _ => exists₂_congr fun x j => ?_
    rw [h1, neg_neg, or_comm]

end Chirotope

end TopComb
