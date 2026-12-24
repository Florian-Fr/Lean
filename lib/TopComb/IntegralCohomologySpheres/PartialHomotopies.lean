module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.Additive

/-!
# Chain maps and homotopies in a range of degrees

Let `P` be a chain complex of projective objects of an abelian category with an augmentation
`P₀ → U`, and let `Q` be a chain complex with an augmentation `Q₀ → U` such that the sequence
`Q₁ → Q₀ → U` is exact and `Q` is exact in the degrees `0 < i < n`.

* `TopComb.PartialHomotopies.exists_lift`: if `Q₀ → U` is an epimorphism, there is a chain map
  `P → Q` over `U` up to degree `n`;
* `TopComb.PartialHomotopies.exists_homotopy`: two chain maps `P → Q` over `U` below degree `n` are
  homotopic below degree `n`.
-/

@[expose] public section

open CategoryTheory Limits

namespace TopComb.PartialHomotopies

variable {C : Type*} [Category C] [Abelian C] {P Q : ChainComplex C ℕ} {U : C} {n : ℕ}

/-- The complex `Q` with the augmentation `ε : Q₀ → U` is exact in the degrees below `n`, except
possibly at `U`. -/
structure ExactBelow (Q : ChainComplex C ℕ) (ε : Q.X 0 ⟶ U) (n : ℕ) : Prop where
  zero : Q.d 1 0 ≫ ε = 0
  exact_zero : 0 < n → (ShortComplex.mk _ _ zero).Exact
  exact_succ : ∀ i, i + 1 < n → (ShortComplex.mk _ _ (Q.d_comp_d (i + 2) (i + 1) i)).Exact

variable {ε : Q.X 0 ⟶ U}

/-- One step: a morphism from a projective object to `Qᵢ₊₁` with zero boundary is a boundary. -/
theorem ExactBelow.exists_boundary (h : ExactBelow Q ε n) (i : ℕ) (hi : i + 1 < n) {A : C}
    [Projective A] (u : A ⟶ Q.X (i + 1)) (hu : u ≫ Q.d (i + 1) i = 0) :
    ∃ t : A ⟶ Q.X (i + 2), t ≫ Q.d (i + 2) (i + 1) = u :=
  ⟨(h.exact_succ i hi).liftFromProjective u hu, (h.exact_succ i hi).liftFromProjective_comp u hu⟩

theorem ExactBelow.exists_boundary_zero (h : ExactBelow Q ε n) (hn : 0 < n) {A : C}
    [Projective A] (u : A ⟶ Q.X 0) (hu : u ≫ ε = 0) : ∃ t : A ⟶ Q.X 1, t ≫ Q.d 1 0 = u :=
  ⟨(h.exact_zero hn).liftFromProjective u hu, (h.exact_zero hn).liftFromProjective_comp u hu⟩

/-- A chain map over `U` up to degree `n` from a complex of projective objects to a complex which
is exact below degree `n`. -/
theorem exists_lift [∀ i, Projective (P.X i)] (η : P.X 0 ⟶ U) (hη : P.d 1 0 ≫ η = 0) [Epi ε]
    (h : ExactBelow Q ε n) :
    ∃ f : ∀ i, P.X i ⟶ Q.X i, f 0 ≫ ε = η ∧
      ∀ i < n, f (i + 1) ≫ Q.d (i + 1) i = P.d (i + 1) i ≫ f i := by
  suffices H : ∀ m ≤ n, ∃ f : ∀ i, P.X i ⟶ Q.X i, f 0 ≫ ε = η ∧
      ∀ i < m, f (i + 1) ≫ Q.d (i + 1) i = P.d (i + 1) i ≫ f i from H n le_rfl
  intro m
  induction m with
  | zero =>
    exact fun _ ↦ ⟨fun i ↦ match i with
      | 0 => Projective.factorThru η ε
      | _ + 1 => 0, Projective.factorThru_comp η ε, fun i hi ↦ absurd hi i.not_lt_zero⟩
  | succ m ih =>
    intro hm
    obtain ⟨f, h₀, hf⟩ := ih (by lia)
    obtain ⟨g, hg⟩ : ∃ g : P.X (m + 1) ⟶ Q.X (m + 1),
        g ≫ Q.d (m + 1) m = P.d (m + 1) m ≫ f m := by
      cases m with
      | zero => exact h.exists_boundary_zero hm _ (by rw [Category.assoc, h₀, hη])
      | succ m =>
        exact h.exists_boundary m hm _ (by
          rw [Category.assoc, hf m (by lia), P.d_comp_d_assoc, zero_comp])
    refine ⟨Function.update f (m + 1) g, ?_, fun i hi ↦ ?_⟩
    · rw [Function.update_of_ne (by lia)]
      exact h₀
    · rw [Function.update_of_ne (a := i) (by lia)]
      by_cases him : i = m
      · subst him
        rw [Function.update_self, hg]
      · rw [Function.update_of_ne (by lia), hf i (by lia)]

/-- Two chain maps over `U` below degree `n` from a complex of projective objects to a complex
which is exact below degree `n` are homotopic below degree `n`. -/
theorem exists_homotopy [∀ i, Projective (P.X i)] (h : ExactBelow Q ε n)
    (f g : ∀ i, P.X i ⟶ Q.X i) (h₀ : f 0 ≫ ε = g 0 ≫ ε)
    (hf : ∀ i, i + 1 < n → f (i + 1) ≫ Q.d (i + 1) i = P.d (i + 1) i ≫ f i)
    (hg : ∀ i, i + 1 < n → g (i + 1) ≫ Q.d (i + 1) i = P.d (i + 1) i ≫ g i) :
    ∃ s : ∀ i, P.X i ⟶ Q.X (i + 1), (0 < n → s 0 ≫ Q.d 1 0 = f 0 - g 0) ∧
      ∀ i, i + 1 < n →
        s (i + 1) ≫ Q.d (i + 2) (i + 1) = f (i + 1) - g (i + 1) - P.d (i + 1) i ≫ s i := by
  suffices H : ∀ m, m + 1 ≤ n → ∃ s : ∀ i, P.X i ⟶ Q.X (i + 1), s 0 ≫ Q.d 1 0 = f 0 - g 0 ∧
      ∀ i < m, s (i + 1) ≫ Q.d (i + 2) (i + 1) = f (i + 1) - g (i + 1) - P.d (i + 1) i ≫ s i by
    obtain _ | n := n
    · exact ⟨fun _ ↦ 0, fun hn ↦ absurd hn (lt_irrefl 0), fun i hi ↦ absurd hi (by lia)⟩
    · obtain ⟨s, h₁, h₂⟩ := H n le_rfl
      exact ⟨s, fun _ ↦ h₁, fun i hi ↦ h₂ i (by lia)⟩
  intro m
  induction m with
  | zero =>
    intro hm
    obtain ⟨t, ht⟩ := h.exists_boundary_zero hm (f 0 - g 0) (by
      rw [Preadditive.sub_comp, h₀, sub_self])
    exact ⟨fun i ↦ match i with
      | 0 => t
      | _ + 1 => 0, ht, fun i hi ↦ absurd hi i.not_lt_zero⟩
  | succ m ih =>
    intro hm
    obtain ⟨s, h₁, h₂⟩ := ih (by lia)
    have hz : P.d (m + 1) m ≫ s m ≫ Q.d (m + 1) m = P.d (m + 1) m ≫ (f m - g m) := by
      cases m with
      | zero => rw [h₁]
      | succ m =>
        rw [h₂ m (by lia), Preadditive.comp_sub _ _ (P.d _ _ ≫ _), P.d_comp_d_assoc, zero_comp,
          sub_zero]
    obtain ⟨t, ht⟩ := h.exists_boundary m hm (f (m + 1) - g (m + 1) - P.d (m + 1) m ≫ s m) (by
      rw [Preadditive.sub_comp, Preadditive.sub_comp, hf m (by lia), hg m (by lia),
        Category.assoc, hz, Preadditive.comp_sub, sub_self])
    refine ⟨Function.update s (m + 1) t, ?_, fun i hi ↦ ?_⟩
    · rw [Function.update_of_ne (by lia)]
      exact h₁
    · rw [Function.update_of_ne (a := i) (by lia)]
      by_cases him : i = m
      · subst him
        rw [Function.update_self, ht]
      · rw [Function.update_of_ne (by lia), h₂ i (by lia)]

end TopComb.PartialHomotopies
