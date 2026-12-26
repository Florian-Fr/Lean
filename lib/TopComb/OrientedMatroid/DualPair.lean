module

public import TopComb.OrientedMatroid.CircuitAxioms

/-!
# Orthogonal pairs of signatures

Let `𝒞` and `𝒟` be symmetric sets of sign vectors on a finite set such that every element of `𝒞` is
orthogonal to every element of `𝒟`, and such that the supports have the painting property of the
circuits and the cocircuits of a matroid: for every element `f` and every set `A` there is an
element of `𝒞` that is not zero at `f` with support in `A ∪ {f}`, or an element of `𝒟` that is not
zero at `f` with support in the complement of `A \ {f}` (`IsDualPair`). Then `𝒞` and `𝒟` have strong
elimination, so they define an oriented matroid, `IsDualPair.toOrientedMatroid`. Its covectors are
the sign vectors orthogonal to `𝒞`, and its vectors are those orthogonal to `𝒟`.

## Main results

* `IsDualPair.exists_or_exists`: the painting property with signs.
* `IsDualPair.strongElim_left`, `IsDualPair.strongElim_right`.
* `IsDualPair.circuits_toOrientedMatroid`, `IsDualPair.cocircuits_toOrientedMatroid`: if the
  supports of the elements of `𝒞`, or of `𝒟`, are incomparable, then these are the circuits, or
  the cocircuits.

## References

* R. G. Bland, M. Las Vergnas, *Orientability of matroids*, J. Combin. Theory Ser. B 24 (1978),
  94–123.
* G. J. Minty, *On the axiomatic foundations of the theories of directed linear graphs, electrical
  networks and network-programming*, J. Math. Mech. 15 (1966), 485–520.
-/

@[expose] public section

namespace TopComb

open SignVector

variable {E : Type*} {X Y Z σ : E → SignType} {e f : E} {𝒞 𝒟 : Set (E → SignType)}

/-- Two symmetric sets of sign vectors that are orthogonal and have the painting property. -/
structure IsDualPair (𝒞 𝒟 : Set (E → SignType)) : Prop where
  neg_mem_left : ∀ {X}, X ∈ 𝒞 → -X ∈ 𝒞
  neg_mem_right : ∀ {X}, X ∈ 𝒟 → -X ∈ 𝒟
  orth : ∀ {X Y}, X ∈ 𝒞 → Y ∈ 𝒟 → X ⟂ₛ Y
  painting : ∀ (f : E) (A : Set E), (∃ C ∈ 𝒞, C f ≠ 0 ∧ ∀ g, g ∉ A → g ≠ f → C g = 0) ∨
    ∃ D ∈ 𝒟, D f ≠ 0 ∧ ∀ g ∈ A, g ≠ f → D g = 0

namespace IsDualPair

theorem symm (h : IsDualPair 𝒞 𝒟) : IsDualPair 𝒟 𝒞 where
  neg_mem_left := h.neg_mem_right
  neg_mem_right := h.neg_mem_left
  orth hX hY := (h.orth hY hX).symm
  painting f A := (h.painting f Aᶜ).symm.imp
    (fun ⟨D, hD, h1, h2⟩ => ⟨D, hD, h1, h2⟩)
    fun ⟨C, hC, h1, h2⟩ => ⟨C, hC, h1, fun g hg => h2 g fun h => h hg⟩

private theorem eq_or_neg_eq : ∀ a s : SignType, a ≠ 0 → s ≠ 0 → a = s ∨ -a = s := by decide

private theorem mul_nonneg_aux : ∀ a b s : SignType, (a = 0 ∨ a = s) → (b = 0 ∨ b = s) →
    0 ≤ a * b := by decide

private theorem mul_nonneg_aux' : ∀ a b s : SignType, ¬(a = 0 ∨ a = s) → ¬(b = 0 ∨ b = s) →
    s ≠ 0 → 0 ≤ a * b := by decide

/-- **The painting property with signs.** Let `σ f ≠ 0` and `σ g ≠ 0` for `g ∈ P`, and let `Z` be
disjoint from `P`. There is an
element of `𝒞` with the value `σ f` at `f` that conforms to `σ` on `P` and vanishes on `Z`, or an
element of `𝒟` with the value `σ f` at `f` that conforms to `σ` on `P` and vanishes outside
`P ∪ Z ∪ {f}`. -/
theorem exists_or_exists [Finite E] (h : IsDualPair 𝒞 𝒟) (hf : σ f ≠ 0) {P Z : Set E}
    (hP : ∀ g ∈ P, σ g ≠ 0) (hfP : f ∉ P) (hPZ : Disjoint P Z) :
    (∃ C ∈ 𝒞, C f = σ f ∧ (∀ g ∈ P, C g = 0 ∨ C g = σ g) ∧ ∀ g ∈ Z, g ≠ f → C g = 0) ∨
      ∃ D ∈ 𝒟, D f = σ f ∧ (∀ g ∈ P, D g = 0 ∨ D g = σ g) ∧
        ∀ g, g ∉ P → g ∉ Z → g ≠ f → D g = 0 := by
  induction P, Set.toFinite P using Set.Finite.induction_on generalizing Z with
  | empty =>
    rcases h.painting f Zᶜ with ⟨C, hC, h1, h2⟩ | ⟨D, hD, h1, h2⟩
    · rcases eq_or_neg_eq _ _ h1 hf with h3 | h3
      · exact Or.inl ⟨C, hC, h3, fun _ h => h.elim, fun g hg => h2 g fun h => h hg⟩
      · exact Or.inl ⟨-C, h.neg_mem_left hC, h3, fun _ h => h.elim, fun g hg hgf => by
          rw [Pi.neg_apply, h2 g (fun h => h hg) hgf, neg_zero]⟩
    · rcases eq_or_neg_eq _ _ h1 hf with h3 | h3
      · exact Or.inr ⟨D, hD, h3, fun _ h => h.elim, fun g _ hg => h2 g hg⟩
      · exact Or.inr ⟨-D, h.neg_mem_right hD, h3, fun _ h => h.elim, fun g _ hg hgf => by
          rw [Pi.neg_apply, h2 g hg hgf, neg_zero]⟩
  | @insert p P hpP _ ih =>
    have hP' : ∀ g ∈ P, σ g ≠ 0 := fun g hg => hP g (Or.inr hg)
    have hfP' : f ∉ P := fun h => hfP (Or.inr h)
    have hpZ : p ∉ Z := Set.disjoint_left.mp hPZ (Or.inl rfl)
    have hPZ' : Disjoint P Z := hPZ.mono_left (Set.subset_insert p P)
    have hpf : p ≠ f := fun h => hfP (Or.inl h.symm)
    rcases ih hP' hfP' (Z := insert p Z)
      (Set.disjoint_insert_right.mpr ⟨hpP, hPZ'⟩) with ⟨C, hC, h1, h2, h3⟩ | ⟨D, hD, h1, h2, h3⟩
    · exact Or.inl ⟨C, hC, h1, fun g hg => hg.elim
        (fun h => h ▸ Or.inl (h3 p (Or.inl rfl) hpf)) (h2 g), fun g hg => h3 g (Or.inr hg)⟩
    rcases ih hP' hfP' hPZ' with ⟨C, hC, h1', h2', h3'⟩ | ⟨D', hD', h1', h2', h3'⟩
    swap
    · exact Or.inr ⟨D', hD', h1', fun g hg => hg.elim
        (fun h => h ▸ Or.inl (h3' p hpP hpZ hpf)) (h2' g),
        fun g hg => h3' g fun h => hg (Or.inr h)⟩
    have hD0 : ∀ g, g ∉ insert p P → g ∉ Z → g ≠ f → D g = 0 := fun g hg hgZ =>
      h3 g (fun h => hg (Or.inr h)) fun h => h.elim (fun h => hg (Or.inl h)) hgZ
    by_cases hDp : D p = 0 ∨ D p = σ p
    · exact Or.inr ⟨D, hD, h1, fun g hg => hg.elim (fun h => h ▸ hDp) (h2 g), hD0⟩
    by_cases hCp : C p = 0 ∨ C p = σ p
    · exact Or.inl ⟨C, hC, h1', fun g hg => hg.elim (fun h => h ▸ hCp) (h2' g), h3'⟩
    -- otherwise all products are nonnegative
    refine absurd ((h.orth hC hD).eq_zero_of_nonneg (fun g => ?_) f) ?_
    · by_cases hgp : g = p
      · exact hgp ▸ mul_nonneg_aux' _ _ _ hCp hDp (hP p (Or.inl rfl))
      by_cases hgf : g = f
      · rw [hgf]
        exact mul_nonneg_aux _ _ _ (Or.inr h1') (Or.inr h1)
      by_cases hgP : g ∈ P
      · exact mul_nonneg_aux _ _ _ (h2' g hgP) (h2 g hgP)
      by_cases hgZ : g ∈ Z
      · rw [h3' g hgZ hgf, zero_mul]
      · rw [hD0 g (fun h => h.elim hgp hgP) hgZ hgf, mul_zero]
    · rw [h1, h1']
      exact mul_ne_zero hf hf

private theorem elim_aux₁ : ∀ x y : SignType, ¬(x ≠ 0 ∧ x = -y) → ¬(x = 0 ∧ y = 0) →
    ((if x = 0 then y else x) = x ∨ x = 0) ∧ ((if x = 0 then y else x) = y ∨ y = 0) ∧
      (if x = 0 then y else x) ≠ 0 := by decide

private theorem elim_aux₂ : ∀ a s x : SignType, (a = 0 ∨ a = s) → (s = x ∨ x = 0) →
    0 ≤ a * x := by decide

private theorem elim_aux₃ : ∀ a x : SignType, x ≠ 0 → a * x ≠ 0 → ¬0 ≤ a * x → 0 ≤ a * -x := by
  decide

private theorem elim_aux₄ : ∀ z x y : SignType, (x ≠ 0 ∧ x = -y) → (z = 0 ∨ z = x ∨ z = y) := by
  decide

/-- The second member of an orthogonal pair with the painting property has strong elimination. -/
theorem strongElim_right [Finite E] (h : IsDualPair 𝒞 𝒟) : StrongElim 𝒟 where
  neg_mem := h.neg_mem_right
  elim := by
    intro X Y hX hY e f he hf hXf
    have hσ : ∀ g, g ∉ sep X Y → ¬(X g = 0 ∧ Y g = 0) → _ := fun g => elim_aux₁ (X g) (Y g)
    have hfe : f ≠ e := fun h => hf (h ▸ he)
    have hσf : (X ∘ₛ Y) f = X f := comp_of_ne_zero hXf
    rcases h.exists_or_exists (σ := X ∘ₛ Y) (f := f)
      (P := {g | g ≠ f ∧ g ∉ sep X Y ∧ ¬(X g = 0 ∧ Y g = 0)}) (Z := sep X Y \ {e})
      (by rwa [hσf]) (fun g hg => (hσ g hg.2.1 hg.2.2).2.2) (fun h => h.1 rfl)
      (Set.disjoint_left.mpr fun g hg hg' => hg.2.1 hg'.1) with
      ⟨C, hC, h1, h2, h3⟩ | ⟨D, hD, h1, h2, h3⟩
    · -- the products of `C` with `X`, or those with `Y`, are nonnegative
      exfalso
      have hCX : ∀ g, g ≠ e → 0 ≤ C g * X g ∧ 0 ≤ C g * Y g := fun g hge => by
        by_cases hgf : g = f
        · subst hgf
          have h4 := hσ g hf fun h => hXf h.1
          exact ⟨elim_aux₂ _ _ _ (Or.inr h1) h4.1, elim_aux₂ _ _ _ (Or.inr h1) h4.2.1⟩
        by_cases hgs : g ∈ sep X Y
        · rw [h3 g ⟨hgs, hge⟩ hgf, zero_mul, zero_mul]
          exact ⟨le_rfl, le_rfl⟩
        by_cases hg0 : X g = 0 ∧ Y g = 0
        · rw [hg0.1, hg0.2, mul_zero]
          exact ⟨le_rfl, le_rfl⟩
        · have h4 := hσ g hgs hg0
          have h5 := h2 g ⟨hgf, hgs, hg0⟩
          exact ⟨elim_aux₂ _ _ _ h5 h4.1, elim_aux₂ _ _ _ h5 h4.2.1⟩
      have hCf : C f * X f ≠ 0 := by
        rw [h1, hσf]
        exact mul_ne_zero hXf hXf
      have hCe : ¬0 ≤ C e * X e := fun h4 => hCf ((h.orth hC hX).eq_zero_of_nonneg (fun g => by
        by_cases hge : g = e
        · exact hge ▸ h4
        · exact (hCX g hge).1) f)
      have hCe0 : C e * X e ≠ 0 := fun h4 => hCe h4.ge
      have hYe : Y e = -X e := (mem_sep_comm.mp he).2
      have hCYe : 0 ≤ C e * Y e := hYe ▸ elim_aux₃ _ _ he.1 hCe0 hCe
      have h5 := (h.orth hC hY).eq_zero_of_nonneg (fun g => by
        by_cases hge : g = e
        · exact hge ▸ hCYe
        · exact (hCX g hge).2) e
      rw [hYe] at h5
      exact aux _ _ hCe0 h5
    · refine ⟨D, hD, h3 e (fun h => h.2.1 he) (fun h => h.2 rfl) hfe.symm, h1.trans hσf,
        fun g => ?_⟩
      by_cases hgf : g = f
      · exact Or.inr (Or.inl (hgf ▸ h1.trans hσf))
      by_cases hgs : g ∈ sep X Y
      · exact elim_aux₄ _ _ _ hgs
      by_cases hg0 : X g = 0 ∧ Y g = 0
      · exact Or.inl (h3 g (fun h => h.2.2 hg0) (fun h => hgs h.1) hgf)
      · refine (h2 g ⟨hgf, hgs, hg0⟩).imp_right fun h4 => ?_
        rw [h4, comp_apply]
        split_ifs
        exacts [Or.inr rfl, Or.inl rfl]
  where
    aux : ∀ a b : SignType, a * b ≠ 0 → a * -b ≠ 0 := by decide

theorem strongElim_left [Finite E] (h : IsDualPair 𝒞 𝒟) : StrongElim 𝒞 := h.symm.strongElim_right

/-- A sign vector that is orthogonal to `𝒞` and not zero at `f` has a face in `𝒟` with the same
value at `f`. -/
theorem exists_conforms_right [Finite E] (h : IsDualPair 𝒞 𝒟) (hY : Y ∈ orthogonal 𝒞)
    (hf : Y f ≠ 0) : ∃ D ∈ 𝒟, D ≤ₛ Y ∧ D f = Y f := by
  rcases h.exists_or_exists (σ := Y) (P := {g | g ≠ f ∧ Y g ≠ 0}) (Z := ∅) hf (fun g hg => hg.2)
    (fun h => h.1 rfl) (Set.disjoint_empty _) with ⟨C, hC, h1, h2, -⟩ | ⟨D, hD, h1, h2, h3⟩
  · have h4 := (hY C hC).eq_zero_of_nonneg (fun g => ?_) f
    · rw [h1] at h4
      exact absurd h4 (mul_ne_zero hf hf)
    · by_cases hg0 : Y g = 0
      · rw [hg0, mul_zero]
      · refine elim_aux₂ _ (Y g) _ ?_ (Or.inl rfl)
        by_cases hgf : g = f
        · exact Or.inr (hgf ▸ h1)
        · exact h2 g ⟨hgf, hg0⟩
  · refine ⟨D, hD, fun g hg => ?_, h1⟩
    by_cases hgf : g = f
    · exact hgf ▸ h1
    by_cases hg0 : Y g = 0
    · exact absurd (h3 g (fun h => h.2 hg0) id hgf) hg
    · exact (h2 g ⟨hgf, hg0⟩).resolve_left hg

theorem exists_conforms_left [Finite E] (h : IsDualPair 𝒞 𝒟) (hY : Y ∈ orthogonal 𝒟)
    (hf : Y f ≠ 0) : ∃ C ∈ 𝒞, C ≤ₛ Y ∧ C f = Y f := h.symm.exists_conforms_right hY hf

/-- The oriented matroid of an orthogonal pair with the painting property. -/
def toOrientedMatroid [Finite E] (h : IsDualPair 𝒞 𝒟) : OrientedMatroid E :=
  .ofStrongElim 𝒞 h.strongElim_left

variable [Finite E] (h : IsDualPair 𝒞 𝒟)
include h

theorem covectors_toOrientedMatroid : h.toOrientedMatroid.covectors = orthogonal 𝒞 := rfl

theorem right_subset_covectors : 𝒟 ⊆ h.toOrientedMatroid.covectors :=
  fun _ hD _ hC => h.orth hC hD

theorem left_subset_vectors : 𝒞 ⊆ h.toOrientedMatroid.vectors := subset_orthogonal_orthogonal

theorem vectors_toOrientedMatroid : h.toOrientedMatroid.vectors = orthogonal 𝒟 := by
  refine Set.Subset.antisymm (orthogonal_anti h.right_subset_covectors) fun Y hY => ?_
  obtain ⟨Z, hZ, h1⟩ := exists_mem_eqOn (L := h.toOrientedMatroid.vectors) (X := Y)
    (fun _ _ => orth_zero _) comp_mem_orthogonal Set.finite_univ fun f _ hf => by
      obtain ⟨C, hC, h2, h3⟩ := h.exists_conforms_left hY hf
      exact ⟨C, h.left_subset_vectors hC, h3, fun g _ => or_iff_not_imp_left.mpr (h2 g)⟩
  exact (funext fun g => h1 g (Set.mem_univ g) : Z = Y) ▸ hZ

/-- If the supports of the elements of `𝒟` are incomparable, then `𝒟` is the set of cocircuits. -/
theorem cocircuits_toOrientedMatroid (h0 : 0 ∉ 𝒟)
    (hinc : ∀ {X Y}, X ∈ 𝒟 → Y ∈ 𝒟 → zeros X ⊆ zeros Y → Y = X ∨ Y = -X) :
    h.toOrientedMatroid.cocircuits = 𝒟 := by
  refine setOf_minimal_conforms_eq h.right_subset_covectors (fun Y hY hY0 => ?_) h0 hinc
  obtain ⟨e, he⟩ : ∃ e, Y e ≠ 0 := by
    by_contra! h'
    exact hY0 (funext h')
  obtain ⟨D, hD, h1, -⟩ := h.exists_conforms_right hY he
  exact ⟨D, hD, h1⟩

/-- If the supports of the elements of `𝒞` are incomparable, then `𝒞` is the set of circuits. -/
theorem circuits_toOrientedMatroid (h0 : 0 ∉ 𝒞)
    (hinc : ∀ {X Y}, X ∈ 𝒞 → Y ∈ 𝒞 → zeros X ⊆ zeros Y → Y = X ∨ Y = -X) :
    h.toOrientedMatroid.circuits = 𝒞 := by
  refine setOf_minimal_conforms_eq h.left_subset_vectors (fun Y hY hY0 => ?_) h0 hinc
  obtain ⟨e, he⟩ : ∃ e, Y e ≠ 0 := by
    by_contra! h'
    exact hY0 (funext h')
  obtain ⟨D, hD, h1, -⟩ := h.exists_conforms_left (h.vectors_toOrientedMatroid ▸ hY) he
  exact ⟨D, hD, h1⟩

end IsDualPair

end TopComb
