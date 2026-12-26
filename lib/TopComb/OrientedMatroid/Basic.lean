module

public import TopComb.OrientedMatroid.SignVector
public import TopComb.Arrangement.ChirotopeCovectors
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Oriented matroids by their covectors

An oriented matroid on a set `E` is given by its set of covectors, which are sign vectors
`E → SignType`. The axioms are those of the covectors in the book of Björner, Las Vergnas,
Sturmfels, White and Ziegler: `0` is a covector, and the covectors are closed under `X ↦ -X`, under
composition and under elimination.

## Main definitions

* `OrientedMatroid E`: oriented matroids with ground set `E`.
* `OrientedMatroid.restrict M f`: the covectors `X ∘ f` for a map `f : F → E`. For the inclusion of
  a subset this is the restriction, and `OrientedMatroid.delete M A` is the deletion of `A`.
* `OrientedMatroid.loopContract M A`: the covectors that vanish on `A`, on the same ground set;
  `OrientedMatroid.contract M A` is the contraction of `A`, on the complement of `A`.
* `OrientedMatroid.ofVectors K v`: the oriented matroid of a finite vector configuration over an
  ordered field, with the signs `sign (f (v e))` of the linear functionals `f` as covectors. For
  `K = ℝ` and vectors in `ℝ ^ r` its covectors are those of `TopComb.IsCovector`
  (`OrientedMatroid.mem_covectors_ofVectors_iff_isCovector`).

## Main results

* `OrientedMatroid.exists_conforms_of_mem_sep`: elimination of an unspecified element of the
  separation set of `X` and `Y`, with a result that conforms to `X`. It is the tool for the
  structure of the poset of covectors.

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

namespace TopComb

open SignVector

/-- An oriented matroid with ground set `E`, given by its covectors. -/
@[ext]
structure OrientedMatroid (E : Type*) where
  /-- The set of the covectors. -/
  covectors : Set (E → SignType)
  /-- The zero vector is a covector. -/
  zero_mem : 0 ∈ covectors
  /-- The covectors are symmetric. -/
  neg_mem : ∀ {X}, X ∈ covectors → -X ∈ covectors
  /-- The covectors are closed under composition. -/
  comp_mem : ∀ {X Y}, X ∈ covectors → Y ∈ covectors → X ∘ₛ Y ∈ covectors
  /-- Elimination: if `X` and `Y` have opposite signs at `e`, then there is a covector that is zero
  at `e` and equal to `X ∘ₛ Y` outside the separation set of `X` and `Y`. -/
  elim : ∀ {X Y}, X ∈ covectors → Y ∈ covectors → ∀ {e}, e ∈ sep X Y →
    ∃ Z ∈ covectors, Z e = 0 ∧ ∀ f ∉ sep X Y, Z f = (X ∘ₛ Y) f

namespace OrientedMatroid

variable {E F : Type*} {M : OrientedMatroid E} {X Y Z W : E → SignType} {e : E}

@[simp]
theorem neg_mem_iff : -X ∈ M.covectors ↔ X ∈ M.covectors :=
  ⟨fun h => by simpa using M.neg_mem h, M.neg_mem⟩

/-! ### Elimination with a result that conforms to the first covector -/

private theorem elim_aux [Finite E] (n : ℕ) : ∀ {X Y : E → SignType}, X ∈ M.covectors →
    Y ∈ M.covectors → (sep X Y).ncard = n → (sep X Y).Nonempty →
    ∃ Z ∈ M.covectors, (∃ e ∈ sep X Y, Z e = 0) ∧ (∀ f ∈ sep X Y, Z f = 0 ∨ Z f = X f) ∧
      ∀ f ∉ sep X Y, Z f = (X ∘ₛ Y) f := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro X Y hX hY rfl ⟨e, he⟩
    obtain ⟨Z, hZ, hZe, hZf⟩ := M.elim hX hY he
    have hsub : sep X Z ⊆ sep X Y := fun f hf => by
      by_contra h
      have h1 := hZf f h
      rw [comp_of_ne_zero hf.1] at h1
      exact (sep_self X ▸ Set.notMem_empty f) ⟨hf.1, hf.2.trans (by rw [h1])⟩
    have heZ : e ∉ sep X Z := fun h => h.1 (by rw [h.2, hZe, neg_zero])
    by_cases h0 : (sep X Z).Nonempty
    · obtain ⟨W, hW, ⟨a, ha, hWa⟩, hW1, hW2⟩ := ih _
        (Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hsub).mpr ⟨e, he, heZ⟩)) hX hZ rfl h0
      refine ⟨W, hW, ⟨a, hsub ha, hWa⟩, fun f hf => ?_, fun f hf => ?_⟩
      · by_cases hfZ : f ∈ sep X Z
        · exact hW1 f hfZ
        · exact Or.inr ((hW2 f hfZ).trans (comp_of_ne_zero hf.1))
      · rw [hW2 f fun h => hf (hsub h)]
        by_cases hXf : X f = 0
        · rw [comp_of_eq_zero hXf, hZf f hf]
        · rw [comp_of_ne_zero hXf, comp_of_ne_zero hXf]
    · refine ⟨Z, hZ, ⟨e, he, hZe⟩, fun f hf => ?_, hZf⟩
      by_contra! h
      exact h.2 (eq_of_notMem_sep (fun h' => h0 ⟨f, h'⟩) hf.1 h.1).symm

/-- **Conformal elimination.** Let `X` and `Y` be covectors with opposite signs at some element, and
let `Y` vanish where `X` does. Then there is a covector `Z` that conforms to `X`, is zero at some
element of the separation set of `X` and `Y`, and is not zero at the elements outside this set where
`X` is not zero. Every sign vector that conforms to `X` and `Y` conforms to `Z`. -/
theorem exists_conforms_of_mem_sep [Finite E] (hX : X ∈ M.covectors) (hY : Y ∈ M.covectors)
    (h0 : zeros X ⊆ zeros Y) (he : e ∈ sep X Y) :
    ∃ Z ∈ M.covectors, Z ≤ₛ X ∧ (∃ f ∈ sep X Y, Z f = 0) ∧ zeros Z ⊆ zeros X ∪ sep X Y ∧
      ∀ W, W ≤ₛ X → W ≤ₛ Y → W ≤ₛ Z := by
  obtain ⟨Z, hZ, hZ0, hZ1, hZ2⟩ := elim_aux _ hX hY rfl ⟨e, he⟩
  have h2 : ∀ f ∉ sep X Y, Z f = X f := fun f hf => by
    rw [hZ2 f hf]
    by_cases hXf : X f = 0
    · rw [comp_of_eq_zero hXf, hXf, h0 hXf]
    · exact comp_of_ne_zero hXf
  refine ⟨Z, hZ, fun f hf => ?_, hZ0, fun f hf => ?_, fun W hWX hWY f hf => ?_⟩
  · by_cases hfs : f ∈ sep X Y
    · exact (hZ1 f hfs).resolve_left hf
    · exact h2 f hfs
  · by_cases hfs : f ∈ sep X Y
    · exact Or.inr hfs
    · exact Or.inl ((h2 f hfs).symm.trans hf)
  · rw [h2 f, hWX f hf]
    intro hfs
    have h3 := hfs.2
    rw [← hWX f hf, ← hWY f hf] at h3
    exact (sep_self W ▸ Set.notMem_empty f) ⟨hf, h3⟩

/-! ### Restriction and contraction -/

/-- The oriented matroid with covectors `X ∘ f`. For an injective map `f` this is the restriction to
the image of `f`; elements of `F` with the same image are parallel. -/
def restrict (M : OrientedMatroid E) (f : F → E) : OrientedMatroid F where
  covectors := (· ∘ f) '' M.covectors
  zero_mem := ⟨0, M.zero_mem, rfl⟩
  neg_mem := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨-X, M.neg_mem hX, rfl⟩
  comp_mem := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨X ∘ₛ Y, M.comp_mem hX hY, rfl⟩
  elim := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩ e he
    obtain ⟨Z, hZ, h1, h2⟩ := M.elim (e := f e) hX hY he
    exact ⟨Z ∘ f, ⟨Z, hZ, rfl⟩, h1, fun a ha => h2 (f a) ha⟩

theorem mem_covectors_restrict {f : F → E} {X : F → SignType} :
    X ∈ (M.restrict f).covectors ↔ ∃ Y ∈ M.covectors, Y ∘ f = X := Iff.rfl

/-- The covectors that vanish on `A`, as an oriented matroid with the same ground set. The elements
of `A` are loops. -/
def loopContract (M : OrientedMatroid E) (A : Set E) : OrientedMatroid E where
  covectors := {X | X ∈ M.covectors ∧ ∀ e ∈ A, X e = 0}
  zero_mem := ⟨M.zero_mem, fun _ _ => rfl⟩
  neg_mem := fun h => ⟨M.neg_mem h.1, fun e he => by rw [Pi.neg_apply, h.2 e he, neg_zero]⟩
  comp_mem := fun h h' => ⟨M.comp_mem h.1 h'.1, fun e he => comp_eq_zero_iff.mpr
    ⟨h.2 e he, h'.2 e he⟩⟩
  elim := by
    intro X Y hX hY e he
    obtain ⟨Z, hZ, h1, h2⟩ := M.elim hX.1 hY.1 he
    refine ⟨Z, ⟨hZ, fun a ha => ?_⟩, h1, h2⟩
    rw [h2 a fun h => h.1 (hX.2 a ha), comp_eq_zero_iff]
    exact ⟨hX.2 a ha, hY.2 a ha⟩

theorem mem_covectors_loopContract {A : Set E} :
    X ∈ (M.loopContract A).covectors ↔ X ∈ M.covectors ∧ ∀ e ∈ A, X e = 0 := Iff.rfl

/-- The deletion of a set `A`: the restriction to the complement of `A`. -/
def delete (M : OrientedMatroid E) (A : Set E) : OrientedMatroid ↥Aᶜ :=
  M.restrict ((↑) : ↥Aᶜ → E)

/-- The contraction of a set `A`: the covectors that vanish on `A`, restricted to the complement of
`A`. -/
def contract (M : OrientedMatroid E) (A : Set E) : OrientedMatroid ↥Aᶜ :=
  (M.loopContract A).delete A

theorem mem_covectors_delete {A : Set E} {X : ↥Aᶜ → SignType} :
    X ∈ (M.delete A).covectors ↔ ∃ Y ∈ M.covectors, Y ∘ (↑) = X := Iff.rfl

theorem mem_covectors_contract {A : Set E} {X : ↥Aᶜ → SignType} :
    X ∈ (M.contract A).covectors ↔ ∃ Y ∈ M.covectors, (∀ e ∈ A, Y e = 0) ∧ Y ∘ (↑) = X := by
  simp only [contract, delete, mem_covectors_restrict, mem_covectors_loopContract, and_assoc]

theorem restrict_restrict {G : Type*} (f : F → E) (g : G → F) :
    (M.restrict f).restrict g = M.restrict (f ∘ g) := by
  ext X
  simp only [mem_covectors_restrict]
  constructor
  · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
    exact ⟨Y, hY, rfl⟩
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨_, ⟨Y, hY, rfl⟩, rfl⟩

@[simp]
theorem restrict_id : M.restrict id = M := by
  ext X
  simp [mem_covectors_restrict]

theorem loopContract_loopContract (A B : Set E) :
    (M.loopContract A).loopContract B = M.loopContract (A ∪ B) := by
  ext X
  simp only [mem_covectors_loopContract, Set.mem_union, and_assoc, or_imp, forall_and]

@[simp]
theorem loopContract_empty : M.loopContract ∅ = M := by
  ext X
  simp [mem_covectors_loopContract]

/-! ### Vector configurations -/

section Vectors

variable (K : Type*) {V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

variable {K} in
private theorem exists_pos_forall_lt [Finite E] {φ : E → K} (h : ∀ e, 0 < φ e) :
    ∃ c, 0 < c ∧ ∀ e, c < φ e := by
  cases isEmpty_or_nonempty E
  · exact ⟨1, one_pos, isEmptyElim⟩
  · obtain ⟨a, ha⟩ := Finite.exists_min φ
    obtain ⟨c, hc, hc'⟩ := exists_between (h a)
    exact ⟨c, hc, fun e => hc'.trans_le (ha e)⟩

variable {K} in
private theorem sign_add_eq {a b p q : K} (ha : 0 < a) (hb : 0 < b)
    (h : ¬(SignType.sign p ≠ 0 ∧ SignType.sign p = -SignType.sign q)) :
    SignType.sign (a * p + b * q) =
      if SignType.sign p = 0 then SignType.sign q else SignType.sign p := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · have hq : q ≤ 0 := not_lt.mp fun hq => h (by simp [sign_neg hp, sign_pos hq])
    have : a * p + b * q < 0 := by nlinarith [mul_pos_of_neg_of_neg (neg_neg_of_pos ha) hp]
    simp [sign_neg hp, sign_neg this]
  · simp [sign_mul, sign_pos hb]
  · have hq : 0 ≤ q := not_lt.mp fun hq => h (by simp [sign_pos hp, sign_neg hq])
    have : 0 < a * p + b * q := by positivity
    simp [sign_pos hp, sign_pos this]

variable {K} in
private theorem sign_add_small {c p q : K} (hc : 0 < c) (h : p ≠ 0 → c * |q| < |p|) :
    SignType.sign (p + c * q) =
      if SignType.sign p = 0 then SignType.sign q else SignType.sign p := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · have h1 := h hp.ne
    rw [abs_of_neg hp] at h1
    have : p + c * q < 0 := by nlinarith [le_abs_self q]
    simp [sign_neg hp, sign_neg this]
  · simp [sign_mul, sign_pos hc]
  · have h1 := h hp.ne'
    rw [abs_of_pos hp] at h1
    have : 0 < p + c * q := by nlinarith [neg_abs_le q]
    simp [sign_pos hp, sign_pos this]

/-- The oriented matroid of a finite configuration of vectors `v e` over an ordered field: the
covectors are the families of the signs of the values `f (v e)` of the linear functionals `f`. -/
def ofVectors [Finite E] (v : E → V) : OrientedMatroid E where
  covectors := {X | ∃ f : V →ₗ[K] K, ∀ e, SignType.sign (f (v e)) = X e}
  zero_mem := ⟨0, fun _ => sign_zero⟩
  neg_mem := by
    rintro X ⟨f, hf⟩
    exact ⟨-f, fun e => by rw [LinearMap.neg_apply, Left.sign_neg, hf, Pi.neg_apply]⟩
  comp_mem := by
    rintro X Y ⟨f, hf⟩ ⟨g, hg⟩
    obtain ⟨c, hc, hc'⟩ := exists_pos_forall_lt (E := E)
      (φ := fun e => if f (v e) = 0 then 1 else |f (v e)| / (|g (v e)| + 1)) fun e => by
        split_ifs with h
        · exact one_pos
        · have := abs_pos.mpr h
          positivity
    refine ⟨f + c • g, fun e => ?_⟩
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, sign_add_small hc, hf, hg]
    · rfl
    · intro h
      have h1 := hc' e
      rw [ite_eq_right h, lt_div_iff₀ (by positivity)] at h1
      linarith
  elim := by
    rintro X Y ⟨f, hf⟩ ⟨g, hg⟩ e he
    have hfe : f (v e) ≠ 0 := fun h => he.1 (by rw [← hf, h, sign_zero])
    have hge : g (v e) ≠ 0 := fun h => he.1 (by rw [he.2, ← hg, h, sign_zero, neg_zero])
    refine ⟨fun a => SignType.sign ((|g (v e)| • f + |f (v e)| • g) (v a)), ⟨_, fun _ => rfl⟩,
      ?_, fun a ha => ?_⟩
    · have h1 := he.2
      rw [← hf, ← hg] at h1
      dsimp only
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul, sign_eq_zero_iff]
      rcases hfe.lt_or_gt with h | h
      · have h2 : 0 < g (v e) := by
          rw [sign_neg h, neg_inj, eq_comm, sign_eq_one_iff] at h1
          exact h1
        rw [abs_of_neg h, abs_of_pos h2]
        ring
      · have h2 : g (v e) < 0 := by
          rw [sign_pos h, eq_comm, neg_eq_iff_eq_neg, sign_eq_neg_one_iff] at h1
          exact h1
        rw [abs_of_pos h, abs_of_neg h2]
        ring
    · dsimp only
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul, sign_add_eq (abs_pos.mpr hge) (abs_pos.mpr hfe) (by rwa [hf, hg]), hf, hg]
      rfl

variable {K}

theorem mem_covectors_ofVectors [Finite E] {v : E → V} :
    X ∈ (ofVectors K v).covectors ↔ ∃ f : V →ₗ[K] K, ∀ e, SignType.sign (f (v e)) = X e := Iff.rfl

/-- For vectors in `ℝ ^ r` the covectors of `OrientedMatroid.ofVectors` are those of
`TopComb.IsCovector`. -/
theorem mem_covectors_ofVectors_iff_isCovector [Finite E] {r : ℕ} {v : E → Fin r → ℝ} :
    X ∈ (ofVectors ℝ v).covectors ↔ IsCovector v X := Iff.rfl

/-- The restriction of the oriented matroid of a vector configuration is that of a part of the
configuration. -/
theorem restrict_ofVectors [Finite E] [Finite F] (v : E → V) (f : F → E) :
    (ofVectors K v).restrict f = ofVectors K (v ∘ f) := by
  ext X
  simp only [mem_covectors_restrict, mem_covectors_ofVectors]
  constructor
  · rintro ⟨Y, ⟨g, hg⟩, rfl⟩
    exact ⟨g, fun e => hg (f e)⟩
  · rintro ⟨g, hg⟩
    exact ⟨fun e => SignType.sign (g (v e)), ⟨g, fun _ => rfl⟩, funext hg⟩

end Vectors

end OrientedMatroid

end TopComb
