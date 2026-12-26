module

public import TopComb.OrientedMatroid.Duality

/-!
# Oriented matroids by signed circuits

A set `𝒞` of sign vectors on a finite set is a *set of signed circuits* if it does not contain `0`,
is closed under `X ↦ -X`, the only elements with support contained in that of `X ∈ 𝒞` are `X` and
`-X`, and the *weak elimination axiom* holds: if `X ≠ -Y` are opposite at `e`, then there is a
`Z ∈ 𝒞` with `Z e = 0`, all of whose nonzero values are values of `X` or of `Y`.

## Main definitions

* `IsSignedCircuitSet 𝒞`: the signed circuit axioms.
* `OrientedMatroid.ofCircuits`: the oriented matroid with a given set of signed circuits.

## Main results

* `IsSignedCircuitSet.strongElim`: **weak elimination implies strong elimination**: for `f` with
  `X f ≠ 0` that does not separate `X` and `Y` one can choose `Z` with `Z f = X f`.
* `OrientedMatroid.isSignedCircuitSet_circuits`, `OrientedMatroid.circuits_ofCircuits`,
  `OrientedMatroid.ofCircuits_circuits`: **the axioms for signed circuits and the axioms for
  covectors are equivalent**: the covectors are the sign vectors orthogonal to all circuits, and the
  circuits are the minimal nonzero sign vectors orthogonal to all covectors.
* `OrientedMatroid.circuitsEquiv`: the bijection between oriented matroids and sets of signed
  circuits.

## Implementation notes

For the strong elimination axiom one uses induction on the size of the union of the supports of `X`
and `Y`. Let `Z₁` be given by the weak axiom, with `Z₁ f = 0`. Then `Z₁` is not zero at some `g`
with `X g = 0`. Strong elimination of `g` from `Y` and `-Z₁` gives an element that can be combined
with `X`, and strong elimination with `Z₁` repairs the signs that come from `-Z₁`.

## References

* R. G. Bland, M. Las Vergnas, *Orientability of matroids*, J. Combin. Theory Ser. B 24 (1978),
  94–123.
* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

namespace TopComb

open SignVector

variable {E : Type*} {X Y Z Z₁ : E → SignType} {e f : E} {𝒞 : Set (E → SignType)}

/-- The axioms for the signed circuits of an oriented matroid. -/
structure IsSignedCircuitSet (𝒞 : Set (E → SignType)) : Prop where
  /-- The zero vector is not a circuit. -/
  zero_notMem : 0 ∉ 𝒞
  /-- The opposite of a circuit is a circuit. -/
  neg_mem : ∀ {X}, X ∈ 𝒞 → -X ∈ 𝒞
  /-- A circuit whose support is contained in the support of `X` is `X` or `-X`. -/
  eq_or_eq_neg : ∀ {X Y}, X ∈ 𝒞 → Y ∈ 𝒞 → zeros X ⊆ zeros Y → Y = X ∨ Y = -X
  /-- The weak elimination axiom. -/
  elim : ∀ {X Y}, X ∈ 𝒞 → Y ∈ 𝒞 → X ≠ -Y → ∀ {e}, e ∈ sep X Y →
    ∃ Z ∈ 𝒞, Z e = 0 ∧ ∀ g, Z g = 0 ∨ Z g = X g ∨ Z g = Y g

/-- Let `L` contain `𝒞` and let every nonzero element of `L` have a face in `𝒞`. If the elements of
`𝒞` with support contained in that of `X ∈ 𝒞` are `X` and `-X`, then `𝒞` consists of the minimal
nonzero elements of `L`. -/
theorem setOf_minimal_conforms_eq {L : Set (E → SignType)} (hL : 𝒞 ⊆ L)
    (h : ∀ Y ∈ L, Y ≠ 0 → ∃ C ∈ 𝒞, C ≤ₛ Y) (h0 : 0 ∉ 𝒞)
    (hinc : ∀ {X Y}, X ∈ 𝒞 → Y ∈ 𝒞 → zeros X ⊆ zeros Y → Y = X ∨ Y = -X) :
    {X | X ∈ L ∧ X ≠ 0 ∧ ∀ Y ∈ L, Y ≠ 0 → Y ≤ₛ X → Y = X} = 𝒞 := by
  have hne : ∀ {C}, C ∈ 𝒞 → C ≠ 0 := fun hC h => h0 (h ▸ hC)
  refine Set.Subset.antisymm (fun Y hY => ?_) fun C hC => ⟨hL hC, hne hC, fun Y hY hY0 hYC => ?_⟩
  · obtain ⟨C, hC, h1⟩ := h Y hY.1 hY.2.1
    exact hY.2.2 C (hL hC) (hne hC) h1 ▸ hC
  · obtain ⟨D, hD, h1⟩ := h Y hY hY0
    rcases hinc hC hD ((h1.trans hYC).zeros_subset) with h2 | h2
    · exact hYC.antisymm (h2 ▸ h1)
    · refine absurd (funext fun g => ?_) (hne hC)
      by_contra hg
      have h3 : D g ≠ 0 := by
        rw [h2]
        exact aux' _ hg
      have h4 := (h1.trans hYC) g h3
      rw [h2] at h4
      exact aux _ hg h4
where
  aux : ∀ a : SignType, a ≠ 0 → -a ≠ a := by decide
  aux' : ∀ a : SignType, a ≠ 0 → -a ≠ 0 := by decide

namespace IsSignedCircuitSet

/-- The strong elimination property for a pair of sign vectors. -/
private def Elim (𝒞 : Set (E → SignType)) (X Y : E → SignType) : Prop :=
  ∀ {e f}, e ∈ sep X Y → f ∉ sep X Y → X f ≠ 0 →
    ∃ Z ∈ 𝒞, Z e = 0 ∧ Z f = X f ∧ ∀ g, Z g = 0 ∨ Z g = X g ∨ Z g = Y g

/-- The size of the union of the supports. -/
private noncomputable def size (X Y : E → SignType) : ℕ := {g | X g ≠ 0 ∨ Y g ≠ 0}.ncard

private theorem size_lt [Finite E] {X Y X' Y' : E → SignType}
    (h : ∀ g, X' g ≠ 0 ∨ Y' g ≠ 0 → X g ≠ 0 ∨ Y g ≠ 0) (g : E) (hg : X g ≠ 0 ∨ Y g ≠ 0)
    (hX : X' g = 0) (hY : Y' g = 0) : size X' Y' < size X Y :=
  Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (show {g | X' g ≠ 0 ∨ Y' g ≠ 0} ⊆
      {g | X g ≠ 0 ∨ Y g ≠ 0} from h)).mpr
    ⟨g, hg, fun h' => h'.elim (fun h => h hX) fun h => h hY⟩)

private theorem aux₁ : ∀ z x y w : SignType, ¬(z = 0 ∨ z = x ∨ z = y) →
    (z = 0 ∨ z = x ∨ z = y ∨ z = -w) → z ≠ 0 ∧ z = -w := by decide

private theorem aux₂ : ∀ a z x y w : SignType, (a = 0 ∨ a = z ∨ a = w) →
    (z = 0 ∨ z = x ∨ z = y ∨ z = -w) → (w = 0 ∨ w = x ∨ w = y) →
    (a = 0 ∨ a = x ∨ a = y ∨ a = -w) ∧ (¬(a = 0 ∨ a = x ∨ a = y) → a = z) := by
  rintro a z x y w (rfl | rfl | rfl) hz hw
  · exact ⟨Or.inl rfl, fun h => (h (Or.inl rfl)).elim⟩
  · exact ⟨hz, fun _ => rfl⟩
  · exact ⟨hw.imp id (·.imp id Or.inl), fun h => (h hw).elim⟩

private theorem neg_aux : ∀ a : SignType, -a = 0 → a = 0 := by decide

private theorem aux₃ : ∀ z x y w : SignType, (z = 0 ∨ z = x ∨ z = y ∨ z = -w) →
    (w = 0 ∨ w = x ∨ w = y) → (z ≠ 0 ∨ w ≠ 0) → (x ≠ 0 ∨ y ≠ 0) := by decide

/-- Repair of the signs that come from `-Z₁`. -/
private theorem repair [Finite E] (h : ∀ X' ∈ 𝒞, ∀ Y' ∈ 𝒞, size X' Y' < size X Y → Elim 𝒞 X' Y')
    (hX : X e ≠ 0) (hf : X f ≠ 0) (hZ₁ : Z₁ ∈ 𝒞) (h1e : Z₁ e = 0) (h1f : Z₁ f = 0)
    (h1 : ∀ g, Z₁ g = 0 ∨ Z₁ g = X g ∨ Z₁ g = Y g) (hZ : Z ∈ 𝒞) (hZe : Z e = 0) (hZf : Z f = X f)
    (hZg : ∀ g, Z g = 0 ∨ Z g = X g ∨ Z g = Y g ∨ Z g = -Z₁ g) :
    ∃ Z ∈ 𝒞, Z e = 0 ∧ Z f = X f ∧ ∀ g, Z g = 0 ∨ Z g = X g ∨ Z g = Y g := by
  induction hn : {g | ¬(Z g = 0 ∨ Z g = X g ∨ Z g = Y g)}.ncard using Nat.strong_induction_on
    generalizing Z with
  | _ n ih =>
    by_cases hbad : ∃ g, ¬(Z g = 0 ∨ Z g = X g ∨ Z g = Y g)
    swap
    · push Not at hbad
      exact ⟨Z, hZ, hZe, hZf, hbad⟩
    obtain ⟨g, hg⟩ := hbad
    obtain ⟨W, hW, hWg, hWf, hWa⟩ := h Z hZ Z₁ hZ₁
      (size_lt (fun a ha => aux₃ _ _ _ _ (hZg a) (h1 a) ha) e (Or.inl hX) hZe h1e)
      (aux₁ _ _ _ _ hg (hZg g) : g ∈ sep Z Z₁) (f := f)
      (fun h' => (mem_sep_comm.mp h').1 h1f) (hZf ▸ hf)
    have hWe : W e = 0 := (hWa e).elim id fun h' => h'.elim (·.trans hZe) (·.trans h1e)
    refine ih _ ?_ hW hWe (hWf.trans hZf) (fun a => (aux₂ _ _ _ _ _ (hWa a) (hZg a) (h1 a)).1) rfl
    rw [← hn]
    refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset fun a ha => ?_).mpr
      ⟨g, hg, fun h' => h' (Or.inl hWg)⟩)
    have := (aux₂ _ _ _ _ _ (hWa a) (hZg a) (h1 a)).2 ha
    exact fun h' => ha (this ▸ h')

private theorem aux₄ : ∀ z x a y w : SignType, (z = 0 ∨ z = x ∨ z = a) →
    (a = 0 ∨ a = y ∨ a = -w) → (z = 0 ∨ z = x ∨ z = y ∨ z = -w) := by decide

private theorem aux₅ : ∀ x a y w : SignType, (a = 0 ∨ a = y ∨ a = -w) →
    (w = 0 ∨ w = x ∨ w = y) → (x ≠ 0 ∨ a ≠ 0) → (x ≠ 0 ∨ y ≠ 0) := by decide

private theorem aux₆ : ∀ x y w : SignType, (w = 0 ∨ w = x ∨ w = y) →
    (y ≠ 0 ∨ -w ≠ 0) → (x ≠ 0 ∨ y ≠ 0) := by decide

private theorem aux₇ : ∀ x y : SignType, ¬(x ≠ 0 ∧ x = -y) → y ≠ 0 → x ≠ 0 → y = x := by decide

/-- The step of the induction. The hypothesis `h'` is the strong elimination property for pairs
of the same size with a zero in the second vector. -/
private theorem step [Finite E] (h𝒞 : IsSignedCircuitSet 𝒞) (hX : X ∈ 𝒞) (hY : Y ∈ 𝒞)
    (h : ∀ X' ∈ 𝒞, ∀ Y' ∈ 𝒞, size X' Y' < size X Y → Elim 𝒞 X' Y')
    (h' : Y f ≠ 0 → ∀ X' ∈ 𝒞, ∀ Y' ∈ 𝒞, size X' Y' ≤ size X Y → ∀ {e}, e ∈ sep X' Y' → Y' f = 0 →
      X' f ≠ 0 → ∃ Z ∈ 𝒞, Z e = 0 ∧ Z f = X' f ∧ ∀ g, Z g = 0 ∨ Z g = X' g ∨ Z g = Y' g)
    (he : e ∈ sep X Y) (hf : f ∉ sep X Y) (hXf : X f ≠ 0) :
    ∃ Z ∈ 𝒞, Z e = 0 ∧ Z f = X f ∧ ∀ g, Z g = 0 ∨ Z g = X g ∨ Z g = Y g := by
  obtain ⟨Z₁, hZ₁, h1e, h1⟩ := h𝒞.elim hX hY (fun h0 => hf ⟨hXf, congrFun h0 f⟩) he
  by_cases h1f : Z₁ f = 0
  swap
  · refine ⟨Z₁, hZ₁, h1e, ((h1 f).resolve_left h1f).elim id fun h2 => ?_, h1⟩
    exact h2.trans (aux₇ _ _ hf (h2 ▸ h1f) hXf)
  have hYe : Y e ≠ 0 := (mem_sep_comm.mp he).1
  -- an element of the support of `Z₁` outside the support of `X`
  obtain ⟨g, hXg, h1g⟩ : ∃ g, X g = 0 ∧ Z₁ g ≠ 0 := by
    by_contra! h2
    rcases h𝒞.eq_or_eq_neg hX hZ₁ h2 with h3 | h3
    · exact he.1 (h3 ▸ h1e)
    · rw [h3] at h1e
      exact he.1 (neg_aux _ h1e)
  have hYg : Z₁ g = Y g := ((h1 g).resolve_left h1g).resolve_left fun h2 => h1g (h2.trans hXg)
  have hgsep : g ∈ sep Y (-Z₁) := ⟨hYg ▸ h1g, by rw [Pi.neg_apply, neg_neg, hYg]⟩
  have hsub : ∀ a, Y a ≠ 0 ∨ (-Z₁) a ≠ 0 → X a ≠ 0 ∨ Y a ≠ 0 := fun a => aux₆ _ _ _ (h1 a)
  -- the last step for a vector that is opposite to `X` at `e`
  have last : ∀ Y₁ ∈ 𝒞, Y₁ g = 0 → Y₁ e = Y e → f ∉ sep X Y₁ →
      (∀ a, Y₁ a = 0 ∨ Y₁ a = Y a ∨ Y₁ a = (-Z₁) a) →
      ∃ Z ∈ 𝒞, Z e = 0 ∧ Z f = X f ∧ ∀ g, Z g = 0 ∨ Z g = X g ∨ Z g = Y g := by
    intro Y₁ hY₁ h2g h2e h2f h2
    obtain ⟨Z, hZ, h3e, h3f, h3⟩ := h X hX Y₁ hY₁
      (size_lt (fun a => aux₅ _ _ _ _ (h2 a) (h1 a)) g (Or.inr (hYg ▸ h1g)) hXg h2g)
      (⟨he.1, h2e ▸ he.2⟩ : e ∈ sep X Y₁) h2f hXf
    exact repair h he.1 hXf hZ₁ h1e h1f h1 hZ h3e h3f fun a => aux₄ _ _ _ _ _ (h3 a) (h2 a)
  by_cases hYf : Y f = 0
  · obtain ⟨Y₁, hY₁, h2g, h2e, h2⟩ := h Y hY (-Z₁) (h𝒞.neg_mem hZ₁)
      (size_lt hsub f (Or.inl hXf) hYf (by rw [Pi.neg_apply, h1f, neg_zero])) hgsep (f := e)
      (fun h' => (mem_sep_comm.mp h').1 (by rw [Pi.neg_apply, h1e, neg_zero])) hYe
    refine last Y₁ hY₁ h2g h2e (fun h' => (mem_sep_comm.mp h').1 ?_) h2
    exact (h2 f).elim id fun h' => h'.elim (·.trans hYf) (·.trans (by
      rw [Pi.neg_apply, h1f, neg_zero]))
  · have hYX : Y f = X f := aux₇ _ _ hf hYf hXf
    obtain ⟨Y₁, hY₁, h2g, h2f, h2⟩ := h' hYf Y hY (-Z₁) (h𝒞.neg_mem hZ₁)
      (Set.ncard_le_ncard hsub) hgsep (by rw [Pi.neg_apply, h1f, neg_zero]) hYf
    by_cases h2e : Y₁ e = 0
    · exact repair h he.1 hXf hZ₁ h1e h1f h1 hY₁ h2e (h2f.trans hYX) fun a =>
        aux₄ _ (X a) (Y₁ a) _ _ (Or.inr (Or.inr rfl)) (h2 a)
    · refine last Y₁ hY₁ h2g (((h2 e).resolve_left h2e).resolve_right fun h' => h2e (h'.trans (by
        rw [Pi.neg_apply, h1e, neg_zero]))) (fun h' => ?_) h2
      have h3 := h'.2
      rw [h2f, hYX] at h3
      exact Set.notMem_empty f (sep_self X ▸ ⟨hXf, h3⟩)

/-- **Weak elimination implies strong elimination** for signed circuits. -/
theorem strongElim [Finite E] (h : IsSignedCircuitSet 𝒞) : StrongElim 𝒞 where
  neg_mem := h.neg_mem
  elim := by
    suffices H : ∀ n, ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, size X Y = n → Elim 𝒞 X Y from
      @fun X Y hX hY _ _ he hf hXf => H _ X hX Y hY rfl he hf hXf
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have ih' : ∀ {X Y : E → SignType}, size X Y ≤ n → ∀ X' ∈ 𝒞, ∀ Y' ∈ 𝒞,
          size X' Y' < size X Y → Elim 𝒞 X' Y' :=
        fun h0 X' hX' Y' hY' h1 => ih _ (h1.trans_le h0) X' hX' Y' hY' rfl
      rintro X hX Y hY hn e f he hf hXf
      refine h.step hX hY (ih' hn.le) (fun _ X' hX' Y' hY' h2 e he h3 h4 => ?_) he hf hXf
      exact h.step hX' hY' (ih' (h2.trans hn.le)) (fun h5 => absurd h3 h5) he
        (fun h5 => (mem_sep_comm.mp h5).1 h3) h4

end IsSignedCircuitSet

namespace OrientedMatroid

variable [Finite E] {M : OrientedMatroid E}

private theorem aux₈ : ∀ z x y : SignType, ¬(x ≠ 0 ∧ x = -y) → (z = if x = 0 then y else x) →
    (z = 0 ∨ z = x ∨ z = y) := by decide

private theorem aux₉ : ∀ z x y : SignType, (x ≠ 0 ∧ x = -y) → (z = 0 ∨ z = x ∨ z = y) := by decide

/-- The cocircuits satisfy the circuit axioms. -/
theorem isSignedCircuitSet_cocircuits (M : OrientedMatroid E) :
    IsSignedCircuitSet M.cocircuits where
  zero_notMem h := h.2.1 rfl
  neg_mem := neg_mem_cocircuits
  eq_or_eq_neg hX hY h := eq_or_eq_neg_of_mem_cocircuits hX hY.1 hY.2.1 h
  elim {X Y} hX hY hne e he := by
    obtain ⟨Z, hZ, hZe, h1⟩ := M.elim hX.1 hY.1 he
    have h2 : Z ≠ 0 := by
      rintro rfl
      refine hne (funext fun g => ?_)
      by_cases hg : g ∈ sep X Y
      · exact hg.2
      · obtain ⟨h3, h4⟩ := comp_eq_zero_iff.mp (h1 g hg).symm
        rw [h3, Pi.neg_apply, h4, neg_zero]
    obtain ⟨a, ha⟩ : ∃ a, Z a ≠ 0 := by
      by_contra! h
      exact h2 (funext h)
    obtain ⟨C, hC, hCZ, -⟩ := exists_cocircuit_conforms hZ ha
    refine ⟨C, hC, hCZ.zeros_subset hZe, fun g => or_iff_not_imp_left.mpr fun hg => ?_⟩
    rw [hCZ g hg]
    have h3 : Z g = 0 ∨ Z g = X g ∨ Z g = Y g := by
      by_cases hgs : g ∈ sep X Y
      · exact aux₉ _ _ _ hgs
      · exact aux₈ _ _ _ hgs (h1 g hgs)
    exact h3.resolve_left fun h => hg (hCZ.zeros_subset h)

/-- **The circuits of an oriented matroid satisfy the circuit axioms.** -/
theorem isSignedCircuitSet_circuits (M : OrientedMatroid E) : IsSignedCircuitSet M.circuits :=
  M.dual.isSignedCircuitSet_cocircuits

/-- The oriented matroid with a given set of signed circuits. Its covectors are the sign vectors
that are orthogonal to all circuits. -/
def ofCircuits (𝒞 : Set (E → SignType)) (h : IsSignedCircuitSet 𝒞) : OrientedMatroid E :=
  ofStrongElim 𝒞 h.strongElim

theorem mem_covectors_ofCircuits (h : IsSignedCircuitSet 𝒞) :
    X ∈ (ofCircuits 𝒞 h).covectors ↔ ∀ C ∈ 𝒞, C ⟂ₛ X := Iff.rfl

/-- **The circuits of the oriented matroid of a set of signed circuits.** -/
@[simp]
theorem circuits_ofCircuits (h : IsSignedCircuitSet 𝒞) : (ofCircuits 𝒞 h).circuits = 𝒞 := by
  refine setOf_minimal_conforms_eq subset_orthogonal_orthogonal (fun Y hY h0 => ?_) h.zero_notMem
    h.eq_or_eq_neg
  obtain ⟨e, he⟩ : ∃ e, Y e ≠ 0 := by
    by_contra! h'
    exact h0 (funext h')
  obtain ⟨C, hC, h1, -⟩ := h.strongElim.exists_conforms hY he
  exact ⟨C, hC, h1⟩

/-- An oriented matroid is the oriented matroid of its circuits. -/
@[simp]
theorem ofCircuits_circuits (M : OrientedMatroid E) :
    ofCircuits M.circuits M.isSignedCircuitSet_circuits = M :=
  ext_circuits (circuits_ofCircuits _)

/-- **The axioms for covectors and the axioms for signed circuits are equivalent.** -/
def circuitsEquiv (E : Type*) [Finite E] :
    OrientedMatroid E ≃ {𝒞 : Set (E → SignType) // IsSignedCircuitSet 𝒞} where
  toFun M := ⟨M.circuits, M.isSignedCircuitSet_circuits⟩
  invFun 𝒞 := ofCircuits 𝒞.1 𝒞.2
  left_inv := ofCircuits_circuits
  right_inv 𝒞 := Subtype.ext (circuits_ofCircuits 𝒞.2)

end OrientedMatroid

end TopComb
