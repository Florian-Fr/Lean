module

public import TopComb.OrientedMatroid.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Atoms.Finite

/-!
# Duality of oriented matroids

The dual of an oriented matroid `M` on a finite set has as covectors the sign vectors that are
orthogonal to all covectors of `M`; they are called the vectors of `M`. The circuits of `M` are the
minimal vectors, and the cocircuits are the minimal covectors. This file proves the theorems on
orthogonality, for all symmetric sets of sign vectors with strong elimination (this includes sets of
covectors and sets of signed circuits).

## Main definitions

* `SignVector.StrongElim 𝒞`: `𝒞` is symmetric and has the strong elimination property.
* `SignVector.orthogonal 𝒞`: the sign vectors that are orthogonal to all elements of `𝒞`.
* `OrientedMatroid.ofStrongElim`: the oriented matroid with covectors `orthogonal 𝒞`.
* `OrientedMatroid.dual`, `OrientedMatroid.vectors`, `OrientedMatroid.circuits`,
  `OrientedMatroid.cocircuits`.

## Main results

* `SignVector.StrongElim.exists_or_exists`: **the painting lemma**, a combinatorial form of the
  lemma of Farkas. For prescribed signs `σ`, an element `e` and sets `P` and `Z` there is an element
  of `𝒞` that is `σ e` at `e`, conforms to `σ` on `P` and vanishes on `Z`, or a sign vector
  orthogonal to `𝒞` that is `σ e` at `e`, conforms to `σ` on `P` and vanishes outside `P ∪ Z ∪ {e}`.
* `OrientedMatroid.dual_dual`: `M.dual.dual = M`.
* `OrientedMatroid.dual_delete`, `OrientedMatroid.dual_contract`: deletion and contraction are dual.
* `OrientedMatroid.exists_cocircuit_conforms`: every covector is a composition of cocircuits that
  conform to it.
* `OrientedMatroid.mem_covectors_iff_forall_circuits`: the covectors are the sign vectors that are
  orthogonal to all circuits.

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
* R. G. Bland, M. Las Vergnas, *Orientability of matroids*, J. Combin. Theory Ser. B 24 (1978),
  94–123.
-/

@[expose] public section

namespace TopComb

namespace SignVector

variable {E : Type*} {X Y Z : E → SignType} {e : E} {𝒞 : Set (E → SignType)}

/-- A symmetric set of sign vectors with strong elimination: if `X` and `Y` are opposite at `e`, and
`X f` is not zero and not opposite to `Y f`, then there is an element `Z` that is zero at `e`, equal
to `X` at `f`, and has everywhere the value `0` or the value of `X` or of `Y`. -/
structure StrongElim (𝒞 : Set (E → SignType)) : Prop where
  neg_mem : ∀ {X}, X ∈ 𝒞 → -X ∈ 𝒞
  elim : ∀ {X Y}, X ∈ 𝒞 → Y ∈ 𝒞 → ∀ {e f}, e ∈ sep X Y → f ∉ sep X Y → X f ≠ 0 →
    ∃ Z ∈ 𝒞, Z e = 0 ∧ Z f = X f ∧ ∀ g, Z g = 0 ∨ Z g = X g ∨ Z g = Y g

/-- The sign vectors that are orthogonal to all elements of `𝒞`. -/
def orthogonal (𝒞 : Set (E → SignType)) : Set (E → SignType) := {Y | ∀ X ∈ 𝒞, X ⟂ₛ Y}

theorem mem_orthogonal : Y ∈ orthogonal 𝒞 ↔ ∀ X ∈ 𝒞, X ⟂ₛ Y := Iff.rfl

theorem orthogonal_anti {𝒟 : Set (E → SignType)} (h : 𝒞 ⊆ 𝒟) : orthogonal 𝒟 ⊆ orthogonal 𝒞 :=
  fun _ hY X hX => hY X (h hX)

theorem subset_orthogonal_orthogonal : 𝒞 ⊆ orthogonal (orthogonal 𝒞) :=
  fun _ hX _ hY => (hY _ hX).symm

theorem comp_mem_orthogonal (hX : X ∈ orthogonal 𝒞) (hY : Y ∈ orthogonal 𝒞) :
    X ∘ₛ Y ∈ orthogonal 𝒞 := fun Z hZ => ((hX Z hZ).symm.comp (hY Z hZ).symm).symm

namespace StrongElim

theorem vanishing (h : StrongElim 𝒞) (A : Set E) : StrongElim {X | X ∈ 𝒞 ∧ ∀ e ∈ A, X e = 0} where
  neg_mem hX := ⟨h.neg_mem hX.1, fun e he => by rw [Pi.neg_apply, hX.2 e he, neg_zero]⟩
  elim := by
    intro X Y hX hY e f he hf hf0
    obtain ⟨Z, hZ, h1, h2, h3⟩ := h.elim hX.1 hY.1 he hf hf0
    refine ⟨Z, ⟨hZ, fun a ha => ?_⟩, h1, h2, h3⟩
    rcases h3 a with h4 | h4 | h4
    · exact h4
    · rw [h4, hX.2 a ha]
    · rw [h4, hY.2 a ha]

private theorem lift_aux₁ : ∀ a b c : SignType, 0 ≤ a * c → 0 ≤ b * c → a * c = 1 →
    ¬(a ≠ 0 ∧ a = -b) := by decide

private theorem lift_aux₂ : ∀ a b c z : SignType, 0 ≤ a * c → 0 ≤ b * c →
    (z = 0 ∨ z = a ∨ z = b) → 0 ≤ z * c := by decide

private theorem lift_aux₃ : ∀ a b : SignType, a ≠ 0 → 0 ≤ b * -a → b ≠ 0 → a = -b := by decide

private theorem ne_zero_of_mul {a b : SignType} (h : a * b = 1) : a ≠ 0 := by
  rintro rfl
  simp at h

private theorem nonneg_ne : ∀ a : SignType, 0 ≤ a → a ≠ -1 := by decide

open Classical in
/-- If `Y` is orthogonal to the elements of `𝒞` that vanish at `g`, then the value of `Y` at `g` can
be changed such that `Y` is orthogonal to `𝒞`. -/
private theorem exists_update (h : StrongElim 𝒞) {g : E} (hY : ∀ X ∈ 𝒞, X g = 0 → X ⟂ₛ Y) :
    ∃ s, Function.update Y g s ∈ orthogonal 𝒞 := by
  by_contra! hcon
  -- signs `a` and `-a` fail for some `X₁` and `X₂`, with opposite signs at `g`
  have key : ∀ s, ∃ X ∈ 𝒞, X g ≠ 0 ∧ (∀ e, 0 ≤ X e * Function.update Y g s e) ∧
      ∃ e, X e * Function.update Y g s e = 1 := by
    intro s
    have h1 := hcon s
    simp only [orthogonal, Set.mem_ofPred_eq, not_forall] at h1
    obtain ⟨X, hX, hXY⟩ := h1
    have h2 : X g ≠ 0 := fun h0 => hXY <| by
      have h3 : ∀ e, X e * Function.update Y g s e = X e * Y e := fun e => by
        by_cases he : e = g
        · subst he; rw [h0, zero_mul, zero_mul]
        · rw [Function.update_of_ne he]
      simpa only [Orth, h3] using hY X hX h0
    rcases exists_nonneg_of_not_orth hXY with h3 | h3
    · exact ⟨X, hX, h2, h3⟩
    · exact ⟨-X, h.neg_mem hX, fun h4 => h2 (by simpa using h4), h3⟩
  obtain ⟨X₁, hX₁, h1, h1', e, he⟩ := key 0
  obtain ⟨X₂, hX₂, h2, h2', -⟩ := key (-X₁ g)
  have heg : e ≠ g := by
    rintro rfl
    simp at he
  have h3 : g ∈ sep X₁ X₂ := ⟨h1, by
    have h4 := h2' g
    rw [Function.update_self] at h4
    exact lift_aux₃ _ _ h1 h4 h2⟩
  have h5 : ∀ a, a ≠ g → 0 ≤ X₁ a * Y a := fun a ha => by
    simpa only [Function.update_of_ne ha] using h1' a
  have h6 : ∀ a, a ≠ g → 0 ≤ X₂ a * Y a := fun a ha => by
    simpa only [Function.update_of_ne ha] using h2' a
  rw [Function.update_of_ne heg] at he
  obtain ⟨Z, hZ, hZg, hZe, hZa⟩ := h.elim hX₁ hX₂ h3
    (lift_aux₁ _ _ _ (h5 e heg) (h6 e heg) he) (ne_zero_of_mul he)
  obtain ⟨a, ha⟩ := (hY Z hZ hZg).mp ⟨e, by rw [hZe, he]⟩
  by_cases hag : a = g
  · subst hag
    rw [hZg, zero_mul] at ha
    exact absurd ha (by decide)
  · exact nonneg_ne _ (lift_aux₂ _ _ _ _ (h5 a hag) (h6 a hag) (hZa a)) ha

/-- **Extension of orthogonal sign vectors**: if `Y` is orthogonal to the elements of `𝒞` that
vanish on the finite set `A`, then `Y` is equal outside `A` to a sign vector orthogonal to `𝒞`. -/
theorem exists_orthogonal_extension (h : StrongElim 𝒞) {A : Set E} (hA : A.Finite)
    (hY : ∀ X ∈ 𝒞, (∀ e ∈ A, X e = 0) → X ⟂ₛ Y) :
    ∃ Y' ∈ orthogonal 𝒞, ∀ e ∉ A, Y' e = Y e := by
  classical
  induction A, hA using Set.Finite.induction_on generalizing Y with
  | empty => exact ⟨Y, fun X hX => hY X hX fun _ h => h.elim, fun _ _ => rfl⟩
  | @insert g A _ _ ih =>
    obtain ⟨s, hs⟩ := (h.vanishing A).exists_update (Y := Y) (g := g) fun X hX hg =>
      hY X hX.1 fun e he => he.elim (fun h => h ▸ hg) (hX.2 e)
    obtain ⟨Y', hY', h1⟩ := ih (Y := Function.update Y g s) fun X hX hXA => hs X ⟨hX, hXA⟩
    refine ⟨Y', hY', fun e he => ?_⟩
    rw [h1 e fun h => he (Or.inr h), Function.update_of_ne fun h => he (Or.inl h)]

private theorem paint_aux₁ : ∀ a b : SignType, b ≠ 0 → ¬(a = 0 ∨ a = b) → a = -b := by decide

private theorem paint_aux₂ : ∀ a b c : SignType, (a = 0 ∨ a = c) → (b = 0 ∨ b = c) →
    a * b ≠ -1 := by decide

private theorem sq_aux : ∀ a : SignType, a ≠ 0 → a * a = 1 := by decide

private theorem sq_aux' : ∀ a : SignType, -a * -a ≠ -1 := by decide

/-- **The painting lemma.** Let `𝒞` be a symmetric set of sign vectors with strong elimination on a
finite set. Let `σ` be a sign vector that is not zero at `e` and on `P`, and let `Z` be a set that
is disjoint from `P` and does not contain `e`. Then there is

* an element `X` of `𝒞` with `X e = σ e` that conforms to `σ` on `P` and vanishes on `Z`, or
* a sign vector `Y` that is orthogonal to `𝒞`, with `Y e = σ e`, that conforms to `σ` on `P` and
  vanishes outside `P`, `Z` and `e`.

(Bland and Las Vergnas; the version for vectors over an ordered field is the lemma of Farkas.) -/
theorem exists_or_exists [Finite E] (h : StrongElim 𝒞) {σ : E → SignType} {e : E} {P Z : Set E}
    (he : σ e ≠ 0) (hP : ∀ g ∈ P, σ g ≠ 0) (hPZ : Disjoint P Z)
    (heZ : e ∉ Z) :
    (∃ X ∈ 𝒞, X e = σ e ∧ (∀ g ∈ P, X g = 0 ∨ X g = σ g) ∧ ∀ g ∈ Z, X g = 0) ∨
      ∃ Y ∈ orthogonal 𝒞, Y e = σ e ∧ (∀ g ∈ P, Y g = 0 ∨ Y g = σ g) ∧
        ∀ g, g ∉ P → g ∉ Z → g ≠ e → Y g = 0 := by
  classical
  induction P, P.toFinite using Set.Finite.induction_on generalizing Z with
  | empty =>
    refine or_iff_not_imp_left.mpr fun hcon => ?_
    push Not at hcon
    obtain ⟨Y, hY, h1⟩ := h.exists_orthogonal_extension (Y := Pi.single e (σ e)) Z.toFinite
      fun X hX hXZ => by
        have h0 : X e = 0 := by
          by_contra h0
          have key : ∀ X ∈ 𝒞, (∀ e ∈ Z, X e = 0) → X e ≠ σ e := fun X hX hXZ h1 => by
            obtain ⟨g, hg, hg'⟩ := hcon X hX h1 fun _ h => h.elim
            exact hg' (hXZ g hg)
          refine key _ (h.neg_mem hX) (fun a ha => by rw [Pi.neg_apply, hXZ a ha, neg_zero]) ?_
          rw [Pi.neg_apply, paint_aux₁ _ _ he (not_or.mpr ⟨h0, key X hX hXZ⟩), neg_neg]
        have h2 : ∀ a, X a * (Pi.single e (σ e) : E → SignType) a = 0 := fun a => by
          by_cases ha : a = e
          · rw [ha, h0, zero_mul]
          · rw [Pi.single_eq_of_ne ha, mul_zero]
        simp [Orth, h2]
    refine ⟨Y, hY, ?_, fun _ h => h.elim, fun g _ hg hge => ?_⟩
    · rw [h1 e heZ, Pi.single_eq_same]
    · rw [h1 g hg, Pi.single_eq_of_ne hge]
  | @insert g P hgP _ ih =>
    obtain ⟨hgZ, hPZ⟩ := Set.disjoint_insert_left.mp hPZ
    have hP' : ∀ a ∈ P, σ a ≠ 0 := fun a ha => hP a (Or.inr ha)
    have hg0 : σ g ≠ 0 := hP g (Or.inl rfl)
    by_cases hge : g = e
    · subst hge
      rcases ih hP' hPZ heZ with ⟨X, hX, h1, h2, h3⟩ | ⟨Y, hY, h1, h2, h3⟩
      · exact Or.inl ⟨X, hX, h1, fun a ha => ha.elim (fun h => h ▸ Or.inr h1) (h2 a), h3⟩
      · exact Or.inr ⟨Y, hY, h1, fun a ha => ha.elim (fun h => h ▸ Or.inr h1) (h2 a),
          fun a ha haZ hag => h3 a (fun h => ha (Or.inr h)) haZ hag⟩
    rcases ih (Z := insert g Z) hP' (Set.disjoint_insert_right.mpr ⟨hgP, hPZ⟩)
        (fun h => h.elim (fun h => hge h.symm) heZ) with
      ⟨X, hX, h1, h2, h3⟩ | ⟨Y, hY, h1, h2, h3⟩
    · exact Or.inl ⟨X, hX, h1, fun a ha => ha.elim (fun h => h ▸ Or.inl (h3 g (Or.inl rfl))) (h2 a),
        fun a ha => h3 a (Or.inr ha)⟩
    by_cases hYg : Y g = 0 ∨ Y g = σ g
    · exact Or.inr ⟨Y, hY, h1, fun a ha => ha.elim (fun h => h ▸ hYg) (h2 a),
        fun a ha haZ => h3 a (fun h => ha (Or.inr h))
          fun h => h.elim (fun h => ha (Or.inl h)) haZ⟩
    rcases ih hP' hPZ heZ with ⟨X, hX, h1', h2', h3'⟩ | ⟨Y', hY', h1', h2', h3'⟩
    · by_cases hXg : X g = 0 ∨ X g = σ g
      · exact Or.inl ⟨X, hX, h1', fun a ha => ha.elim (fun h => h ▸ hXg) (h2' a), h3'⟩
      · obtain ⟨a, ha⟩ := (hY X hX).mp ⟨e, by rw [h1, h1', sq_aux _ he]⟩
        exfalso
        by_cases hae : a = e
        · rw [hae, h1, h1', sq_aux _ he] at ha
          exact absurd ha (by decide)
        by_cases hag : a = g
        · rw [hag, paint_aux₁ _ _ hg0 hYg, paint_aux₁ _ _ hg0 hXg] at ha
          exact sq_aux' _ ha
        by_cases haP : a ∈ P
        · exact paint_aux₂ _ _ _ (h2' a haP) (h2 a haP) ha
        by_cases haZ : a ∈ Z
        · rw [h3' a haZ, zero_mul] at ha
          exact absurd ha (by decide)
        · rw [h3 a haP (fun h => h.elim hag haZ) hae, mul_zero] at ha
          exact absurd ha (by decide)
    · exact Or.inr ⟨Y', hY', h1', fun a ha => ha.elim
        (fun h => h ▸ Or.inl (h3' g hgP hgZ hge)) (h2' a),
        fun a ha haZ => h3' a (fun h => ha (Or.inr h)) haZ⟩

end StrongElim

/-- Let a set of sign vectors contain zero and be closed under composition. If on a finite set `T`
every value of `X` that is not zero is the value of an element that conforms to `X` on `T`, then `X`
is equal on `T` to an element of the set. -/
theorem exists_mem_eqOn {L : Set (E → SignType)} (h0 : 0 ∈ L)
    (hc : ∀ {X Y}, X ∈ L → Y ∈ L → X ∘ₛ Y ∈ L) {T : Set E} (hT : T.Finite)
    (h : ∀ f ∈ T, X f ≠ 0 → ∃ Z ∈ L, Z f = X f ∧ ∀ g ∈ T, Z g = 0 ∨ Z g = X g) :
    ∃ Z ∈ L, ∀ g ∈ T, Z g = X g := by
  suffices H : ∀ S ⊆ T, S.Finite → ∃ Z ∈ L, (∀ g ∈ T, Z g = 0 ∨ Z g = X g) ∧ ∀ g ∈ S, Z g = X g by
    obtain ⟨Z, hZ, -, h2⟩ := H T subset_rfl hT
    exact ⟨Z, hZ, h2⟩
  intro S hS hSf
  induction S, hSf using Set.Finite.induction_on with
  | empty => exact ⟨0, h0, fun _ _ => Or.inl rfl, fun _ h => h.elim⟩
  | @insert a S _ _ ih =>
    obtain ⟨Z, hZ, h1, h2⟩ := ih ((Set.subset_insert _ _).trans hS)
    by_cases ha : X a = 0
    · refine ⟨Z, hZ, h1, fun g hg => hg.elim (fun h => ?_) (h2 g)⟩
      rw [h, ha]
      exact (h1 a (hS (Or.inl rfl))).elim id fun h => h.trans ha
    · obtain ⟨W, hW, hWa, h3⟩ := h a (hS (Or.inl rfl)) ha
      refine ⟨Z ∘ₛ W, hc hZ hW, fun g hg => ?_, fun g hg => ?_⟩
      · by_cases h4 : Z g = 0
        · rw [comp_of_eq_zero h4]
          exact h3 g hg
        · rw [comp_of_ne_zero h4]
          exact h1 g hg
      · by_cases h4 : Z g = 0
        · rw [comp_of_eq_zero h4]
          rcases hg with rfl | hg
          · exact hWa
          · have h5 := h2 g hg
            rw [h4] at h5
            rw [← h5]
            exact (h3 g (hS (Or.inr hg))).elim id fun h => h.trans h5.symm
        · rw [comp_of_ne_zero h4]
          exact (h1 g (hS hg)).resolve_left h4

private theorem elim_aux₁ : ∀ x y₁ y₂ : SignType, ¬(y₁ ≠ 0 ∧ y₁ = -y₂) →
    ((if y₁ = 0 then y₂ else y₁) ≠ 0 → x = 0 ∨ x = if y₁ = 0 then y₂ else y₁) →
    0 ≤ x * y₁ ∧ 0 ≤ x * y₂ := by decide

private theorem elim_aux₂ : ∀ x y₁ y₂ : SignType, y₁ ≠ 0 → y₁ = -y₂ →
    0 ≤ x * y₁ ∨ 0 ≤ x * y₂ := by decide

/-- The sign vectors orthogonal to a symmetric set with strong elimination satisfy the elimination
axiom for covectors. -/
theorem StrongElim.elim_orthogonal [Finite E] (h : StrongElim 𝒞) (hX : X ∈ orthogonal 𝒞)
    (hY : Y ∈ orthogonal 𝒞) (he : e ∈ sep X Y) :
    ∃ Z ∈ orthogonal 𝒞, Z e = 0 ∧ ∀ f ∉ sep X Y, Z f = (X ∘ₛ Y) f := by
  suffices H : ∃ Z ∈ {Z | Z ∈ orthogonal 𝒞 ∧ Z e = 0}, ∀ f ∈ (sep X Y)ᶜ, Z f = (X ∘ₛ Y) f by
    obtain ⟨Z, hZ, h1⟩ := H
    exact ⟨Z, hZ.1, hZ.2, h1⟩
  have hc : ∀ {Z W}, Z ∈ {Z | Z ∈ orthogonal 𝒞 ∧ Z e = 0} → W ∈ {Z | Z ∈ orthogonal 𝒞 ∧ Z e = 0} →
      Z ∘ₛ W ∈ {Z | Z ∈ orthogonal 𝒞 ∧ Z e = 0} := fun hX hY =>
    ⟨comp_mem_orthogonal hX.1 hY.1, comp_eq_zero_iff.mpr ⟨hX.2, hY.2⟩⟩
  have h0 : 0 ∈ {Z | Z ∈ orthogonal 𝒞 ∧ Z e = 0} := ⟨fun Z _ => orth_zero Z, rfl⟩
  refine exists_mem_eqOn h0 hc (Set.toFinite _) fun f hf hf0 => ?_
  -- painting: conform to `X ∘ₛ Y` outside the separation set, no condition on the separation set
  rcases h.exists_or_exists (σ := X ∘ₛ Y) (e := f) (P := {g | g ∉ sep X Y ∧ (X ∘ₛ Y) g ≠ 0})
      (Z := sep X Y \ {e}) hf0 (fun g hg => hg.2)
      (Set.disjoint_left.mpr fun g hg hg' => hg.1 hg'.1) (fun h => hf h.1) with
    ⟨C, hC, h1, h2, h3⟩ | ⟨Z, hZ, h1, h2, h3⟩
  · exfalso
    have h4 : ∀ g, g ≠ e → 0 ≤ C g * X g ∧ 0 ≤ C g * Y g := fun g hg => by
      by_cases hgs : g ∈ sep X Y
      · rw [h3 g ⟨hgs, hg⟩, zero_mul, zero_mul]
        exact ⟨le_rfl, le_rfl⟩
      · exact elim_aux₁ _ _ _ hgs fun h0 => h2 g ⟨hgs, h0⟩
    have h5 : ∀ W, W ∈ orthogonal 𝒞 → (∀ g, g ≠ e → 0 ≤ C g * W g) → 0 ≤ C e * W e →
        ∀ g, C g * W g = 0 := fun W hW h5 h6 =>
      (hW C hC).eq_zero_of_nonneg fun g => by
        by_cases hg : g = e
        · exact hg ▸ h6
        · exact h5 g hg
    -- `C` vanishes at `e`, since one of the products with `X` and `Y` is nonnegative there
    have hCe : C e = 0 := by
      have hYe : Y e ≠ 0 := (mem_sep_comm.mp he).1
      rcases elim_aux₂ (C e) _ _ he.1 he.2 with h0 | h0
      · exact (mul_eq_zero.mp (h5 X hX (fun g hg => (h4 g hg).1) h0 e)).resolve_right he.1
      · exact (mul_eq_zero.mp (h5 Y hY (fun g hg => (h4 g hg).2) h0 e)).resolve_right hYe
    have h6 := h5 X hX (fun g hg => (h4 g hg).1) (by rw [hCe, zero_mul]) f
    have h7 := h5 Y hY (fun g hg => (h4 g hg).2) (by rw [hCe, zero_mul]) f
    rw [h1] at h6 h7
    exact hf0 (comp_eq_zero_iff.mpr
      ⟨(mul_eq_zero.mp h6).resolve_left hf0, (mul_eq_zero.mp h7).resolve_left hf0⟩)
  · refine ⟨Z, ⟨hZ, h3 e (fun h => h.1 he) (fun h => h.2 rfl) (fun h => hf (h ▸ he))⟩, h1,
      fun g hg => ?_⟩
    by_cases hg0 : (X ∘ₛ Y) g = 0
    · by_cases hgf : g = f
      · exact absurd (hgf ▸ hg0) hf0
      · exact Or.inl (h3 g (fun h => h.2 hg0) (fun h => hg h.1) hgf)
    · exact h2 g ⟨hg, hg0⟩

end SignVector

namespace OrientedMatroid

open SignVector

variable {E F : Type*} {M : OrientedMatroid E} {X Y Z C : E → SignType} {e : E}
  {𝒞 : Set (E → SignType)}

/-- The covectors of an oriented matroid have strong elimination. -/
theorem strongElim_covectors (M : OrientedMatroid E) : StrongElim M.covectors where
  neg_mem := M.neg_mem
  elim := by
    intro X Y hX hY e f he hf hf0
    obtain ⟨Z, hZ, h1, h2⟩ := M.elim hX hY he
    refine ⟨Z, hZ, h1, (h2 f hf).trans (comp_of_ne_zero hf0), fun g => ?_⟩
    by_cases hg : g ∈ sep X Y
    · exact sign_aux _ _ _ hg.1 hg.2
    · rw [h2 g hg]
      by_cases h3 : X g = 0
      · exact Or.inr (Or.inr (comp_of_eq_zero h3))
      · exact Or.inr (Or.inl (comp_of_ne_zero h3))
where
  sign_aux : ∀ a b z : SignType, a ≠ 0 → a = -b → z = 0 ∨ z = a ∨ z = b := by decide

/-! ### The dual oriented matroid -/

/-- The oriented matroid whose covectors are the sign vectors orthogonal to a symmetric set of sign
vectors with strong elimination. -/
def ofStrongElim [Finite E] (𝒞 : Set (E → SignType)) (h : StrongElim 𝒞) : OrientedMatroid E where
  covectors := orthogonal 𝒞
  zero_mem := fun Z _ => orth_zero Z
  neg_mem := fun hX Z hZ => (hX Z hZ).neg_right
  comp_mem := comp_mem_orthogonal
  elim := fun hX hY _ he => h.elim_orthogonal hX hY he

@[simp]
theorem covectors_ofStrongElim [Finite E] (h : StrongElim 𝒞) :
    (ofStrongElim 𝒞 h).covectors = orthogonal 𝒞 := rfl

/-- The dual oriented matroid: its covectors are the sign vectors that are orthogonal to all
covectors of `M`. -/
def dual [Finite E] (M : OrientedMatroid E) : OrientedMatroid E :=
  ofStrongElim M.covectors M.strongElim_covectors

/-- The vectors of an oriented matroid: the sign vectors orthogonal to the covectors. -/
def vectors (M : OrientedMatroid E) : Set (E → SignType) := orthogonal M.covectors

theorem mem_vectors : Y ∈ M.vectors ↔ ∀ X ∈ M.covectors, X ⟂ₛ Y := Iff.rfl

@[simp]
theorem covectors_dual [Finite E] (M : OrientedMatroid E) : M.dual.covectors = M.vectors := rfl

/-- If a set of sign vectors has strong elimination, then every sign vector that is orthogonal to
its orthogonal set is a composition of elements that conform to it. -/
theorem _root_.TopComb.SignVector.StrongElim.exists_conforms [Finite E] (h : StrongElim 𝒞)
    (hX : X ∈ orthogonal (orthogonal 𝒞)) (he : X e ≠ 0) : ∃ C ∈ 𝒞, C ≤ₛ X ∧ C e = X e := by
  rcases h.exists_or_exists (σ := X) (e := e) (P := {g | X g ≠ 0}) (Z := zeros X) he
    (fun _ hg => hg) (Set.disjoint_left.mpr fun _ hg hg' => hg hg') he with
    ⟨C, hC, h1, h2, h3⟩ | ⟨Y, hY, h1, h2, -⟩
  · exact ⟨C, hC, fun g hg => (h2 g fun h0 => hg (h3 g h0)).resolve_left hg, h1⟩
  · have h3 := (hX Y hY).eq_zero_of_nonneg (fun g => ?_) e
    · rw [h1] at h3
      exact (he (mul_self_eq_zero.mp h3)).elim
    · by_cases hg : X g = 0
      · rw [hg, mul_zero]
      · rcases h2 g hg with h4 | h4
        · rw [h4, zero_mul]
        · rw [h4]
          exact sq_nonneg' _
where
  sq_nonneg' : ∀ a : SignType, 0 ≤ a * a := by decide

@[simp]
theorem orthogonal_vectors [Finite E] (M : OrientedMatroid E) :
    orthogonal M.vectors = M.covectors := by
  refine Set.Subset.antisymm (fun X hX => ?_) subset_orthogonal_orthogonal
  obtain ⟨Z, hZ, h1⟩ := exists_mem_eqOn M.zero_mem M.comp_mem (X := X) Set.finite_univ
    fun f _ hf => by
      obtain ⟨C, hC, h2, h3⟩ := M.strongElim_covectors.exists_conforms hX hf
      exact ⟨C, hC, h3, fun g _ => or_iff_not_imp_left.mpr (h2 g)⟩
  exact (funext fun g => h1 g (Set.mem_univ g)) ▸ hZ

/-- **Duality of oriented matroids**: the dual of the dual of `M` is `M`. -/
@[simp]
theorem dual_dual [Finite E] (M : OrientedMatroid E) : M.dual.dual = M :=
  OrientedMatroid.ext M.orthogonal_vectors

@[simp]
theorem vectors_dual [Finite E] (M : OrientedMatroid E) : M.dual.vectors = M.covectors :=
  M.orthogonal_vectors

/-! ### Minors -/

/-- The dual of a deletion is the contraction of the dual. -/
theorem dual_delete [Finite E] (M : OrientedMatroid E) (A : Set E) :
    (M.delete A).dual = M.dual.contract A := by
  classical
  -- extension by zero does not change the products that are not zero
  have key : ∀ (X Y : E → SignType), (∀ e ∈ A, Y e = 0) →
      ((X ∘ ((↑) : ↥Aᶜ → E)) ⟂ₛ (Y ∘ ((↑) : ↥Aᶜ → E)) ↔ X ⟂ₛ Y) := by
    intro X Y hY
    have h1 : ∀ s : SignType, s ≠ 0 →
        ((∃ e : ↥Aᶜ, X e * Y e = s) ↔ ∃ e, X e * Y e = s) := fun s hs =>
      ⟨fun ⟨e, he⟩ => ⟨e, he⟩, fun ⟨e, he⟩ => ⟨⟨e, fun h => hs (by
        rw [← he, hY e h, mul_zero])⟩, he⟩⟩
    exact iff_congr (h1 1 (by decide)) (h1 (-1) (by decide))
  ext Y
  rw [mem_covectors_contract]
  constructor
  · intro hY
    let Y' : E → SignType := fun e => if h : e ∈ A then 0 else Y ⟨e, h⟩
    have h1 : Y' ∘ ((↑) : ↥Aᶜ → E) = Y := funext fun e => dite_eq_right e.2
    have h2 : ∀ e ∈ A, Y' e = 0 := fun e he => dite_eq_left he
    exact ⟨Y', fun X hX => (key X Y' h2).mp (h1.symm ▸ hY _ ⟨X, hX, rfl⟩), h2, h1⟩
  · rintro ⟨Y, hY, h2, rfl⟩ _ ⟨X, hX, rfl⟩
    exact (key X Y h2).mpr (hY X hX)

/-- The dual of a contraction is the deletion of the dual. -/
theorem dual_contract [Finite E] (M : OrientedMatroid E) (A : Set E) :
    (M.contract A).dual = M.dual.delete A := by
  rw [← dual_dual (M.dual.delete A), dual_delete, dual_dual]

/-! ### Circuits and cocircuits -/

/-- The cocircuits: the covectors that are minimal among those different from zero, in the conformal
order. -/
def cocircuits (M : OrientedMatroid E) : Set (E → SignType) :=
  {X | X ∈ M.covectors ∧ X ≠ 0 ∧ ∀ Y ∈ M.covectors, Y ≠ 0 → Y ≤ₛ X → Y = X}

/-- The circuits: the vectors that are minimal among those different from zero, in the conformal
order. -/
def circuits (M : OrientedMatroid E) : Set (E → SignType) :=
  {X | X ∈ M.vectors ∧ X ≠ 0 ∧ ∀ Y ∈ M.vectors, Y ≠ 0 → Y ≤ₛ X → Y = X}

@[simp]
theorem cocircuits_dual [Finite E] (M : OrientedMatroid E) : M.dual.cocircuits = M.circuits := rfl

@[simp]
theorem circuits_dual [Finite E] (M : OrientedMatroid E) : M.dual.circuits = M.cocircuits := by
  rw [← cocircuits_dual, dual_dual]

theorem neg_mem_cocircuits (hX : X ∈ M.cocircuits) : -X ∈ M.cocircuits :=
  ⟨M.neg_mem hX.1, mt neg_eq_zero_iff.mp hX.2.1, fun Y hY h0 hYX => neg_eq_iff_eq_neg.mp
    (hX.2.2 (-Y) (M.neg_mem hY) (mt neg_eq_zero_iff.mp h0) (by simpa using hYX.neg))⟩

/-- A covector whose support is contained in that of a cocircuit `X` is `0`, `X` or `-X`. -/
theorem eq_or_eq_neg_of_mem_cocircuits [Finite E] (hX : X ∈ M.cocircuits) (hY : Y ∈ M.covectors)
    (h0 : Y ≠ 0) (h : zeros X ⊆ zeros Y) : Y = X ∨ Y = -X := by
  by_cases hs : (sep X Y).Nonempty
  · obtain ⟨e, he⟩ := hs
    obtain ⟨Z, hZ, hZX, ⟨f, hf, hZf⟩, h1, -⟩ := exists_conforms_of_mem_sep hX.1 hY h he
    have hZ0 : Z = 0 := by
      by_contra h2
      exact hf.1 (hX.2.2 Z hZ h2 hZX ▸ hZf)
    refine Or.inr (funext fun g => ?_)
    by_cases hg : X g = 0
    · rw [Pi.neg_apply, hg, neg_zero]
      exact h hg
    · rcases h1 (hZ0 ▸ rfl : g ∈ zeros Z) with h2 | h2
      · exact absurd h2 hg
      · rw [Pi.neg_apply, h2.2, neg_neg]
  · exact Or.inl (hX.2.2 Y hY h0 (conforms_of_zeros_subset h
      (sep_comm X Y ▸ Set.not_nonempty_iff_eq_empty.mp hs)))

/-- **Conformal decomposition**: for a covector `X` and an element `e` with `X e ≠ 0` there is a
cocircuit that conforms to `X` and is not zero at `e`. -/
theorem exists_cocircuit_conforms [Finite E] (hX : X ∈ M.covectors) (he : X e ≠ 0) :
    ∃ C ∈ M.cocircuits, C ≤ₛ X ∧ C e = X e := by
  classical
  have := Fintype.ofFinite E
  obtain ⟨W, ⟨hW, hWX, hWe⟩, hmin⟩ := (Set.toFinite {W | W ∈ M.covectors ∧ W ≤ₛ X ∧
    W e ≠ 0}).exists_maximalFor zeros _ ⟨X, hX, Conforms.refl X, he⟩
  refine ⟨W, ⟨hW, fun h => hWe (h ▸ rfl), fun V hV hV0 hVW => ?_⟩, hWX, hWX e hWe⟩
  by_contra hne
  have hz : ¬zeros V ⊆ zeros W := fun h => hne (hVW.eq_of_zeros_subset h)
  have hVe : V e = 0 := by
    by_contra h
    exact hz (hmin ⟨hV, hVW.trans hWX, h⟩ hVW.zeros_subset)
  obtain ⟨g, hg⟩ : ∃ g, V g ≠ 0 := by
    by_contra! h
    exact hV0 (funext h)
  have hs : ∀ g, g ∈ sep W (-V) → V g ≠ 0 := fun g hg h => hg.1 (by
    rw [hg.2, Pi.neg_apply, h, neg_zero, neg_zero])
  have hgs : g ∈ sep W (-V) := ⟨hVW g hg ▸ hg, by rw [Pi.neg_apply, neg_neg, hVW g hg]⟩
  obtain ⟨U, hU, hUW, ⟨f, hf, hUf⟩, h1, -⟩ := exists_conforms_of_mem_sep hW (M.neg_mem hV)
    (by rw [zeros_neg]; exact hVW.zeros_subset) hgs
  have hUe : U e ≠ 0 := fun h => (h1 h).elim hWe fun h => hs e h hVe
  exact hf.1 (hmin ⟨hU, hUW.trans hWX, hUe⟩ hUW.zeros_subset hUf)

/-- A set of covectors that contains the cocircuits has the vectors as its orthogonal set. -/
theorem orthogonal_cocircuits [Finite E] (M : OrientedMatroid E) :
    orthogonal M.cocircuits = M.vectors := by
  refine Set.Subset.antisymm (fun Y hY X hX => ?_) (orthogonal_anti fun X hX => hX.1)
  obtain ⟨Z, hZ, h1⟩ := exists_mem_eqOn (L := orthogonal {Y}) (X := X)
    (fun _ _ => orth_zero _) comp_mem_orthogonal Set.finite_univ fun f _ hf => by
      obtain ⟨C, hC, h2, h3⟩ := exists_cocircuit_conforms hX hf
      exact ⟨C, fun _ h => h ▸ (hY C hC).symm, h3, fun g _ => or_iff_not_imp_left.mpr (h2 g)⟩
  exact (funext fun g => h1 g (Set.mem_univ g)) ▸ (hZ Y rfl).symm

/-- **Covectors and circuits**: a sign vector is a covector if and only if it is orthogonal to all
circuits. -/
theorem mem_covectors_iff_forall_circuits [Finite E] :
    X ∈ M.covectors ↔ ∀ C ∈ M.circuits, C ⟂ₛ X := by
  rw [← vectors_dual, ← orthogonal_cocircuits, cocircuits_dual]
  rfl

/-- A sign vector is a vector if and only if it is orthogonal to all cocircuits. -/
theorem mem_vectors_iff_forall_cocircuits [Finite E] :
    X ∈ M.vectors ↔ ∀ C ∈ M.cocircuits, C ⟂ₛ X := by
  rw [← orthogonal_cocircuits]
  rfl

/-- An oriented matroid on a finite set is determined by its circuits. -/
theorem ext_circuits [Finite E] {N : OrientedMatroid E} (h : M.circuits = N.circuits) : M = N :=
  OrientedMatroid.ext (Set.ext fun X => by
    rw [mem_covectors_iff_forall_circuits, mem_covectors_iff_forall_circuits, h])

/-- An oriented matroid on a finite set is determined by its cocircuits. -/
theorem ext_cocircuits [Finite E] {N : OrientedMatroid E} (h : M.cocircuits = N.cocircuits) :
    M = N := by
  rw [← dual_dual M, ← dual_dual N]
  congr 1
  exact ext_circuits (by rw [circuits_dual, circuits_dual, h])

end OrientedMatroid

end TopComb
