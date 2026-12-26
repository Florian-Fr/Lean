module

public import TopComb.SimpleHomotopyTypes.Orientations

/-!
# Sequences of attached cells

`TopComb.SimpleHomotopy.Built Z K q l` says that the class `q : |K| → |Z|` arises, up to simple
classes, by attaching cells of the dimensions in the list `l`, in this order.

* `TopComb.SimpleHomotopy.exists_built_of_le`: the inclusion of a subcomplex;
* `TopComb.SimpleHomotopy.Built.toHead`: a cell can be moved in front of cells whose dimension is
  not smaller;
* `TopComb.SimpleHomotopy.Built.slide`: a cell attached to `K` and to `Z` along the same class;
* `TopComb.SimpleHomotopy.Built.exists_rearrangement`: if all cells have dimension at least `m`,
  then a class of maps `Sᵐ⁻¹ → |K|` that becomes null in `|Z|` is null or a multiple of the
  attaching class of the first cell in a suitable sequence of the same length.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike

namespace TopComb.SimpleHomotopy

/-- The class `q : |K| → |Z|` arises, up to simple classes, by attaching cells of the dimensions in
the list `l`. -/
inductive Built {γ : Type} (Z : PreAbstractSimplicialComplex γ) :
    {α : Type} → (K : PreAbstractSimplicialComplex α) → Cls (Poly K) (Poly Z) → List ℕ → Prop
  | nil {α : Type} {K : PreAbstractSimplicialComplex α} {q : Cls (Poly K) (Poly Z)}
      (h : IsSimple K Z q) : Built Z K q []
  | cons {α β : Type} {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
      {m : ℕ} {l : List ℕ} {ψ : Cls (SphPoly m) (Poly K)} {j : Cls (Poly K) (Poly L)}
      {q : Cls (Poly L) (Poly Z)} {q' : Cls (Poly K) (Poly Z)} (a : Att (Sph m) K ψ L j)
      (b : Built Z L q l) (h : q ⊚ j = q') : Built Z K q' (m :: l)

variable {α β γ δ : Type} {Z : PreAbstractSimplicialComplex γ}
  {Z' : PreAbstractSimplicialComplex δ} {K : PreAbstractSimplicialComplex α}
  {K' : PreAbstractSimplicialComplex β} {q : Cls (Poly K) (Poly Z)} {l : List ℕ} {m : ℕ}

namespace Built

theorem finite_right (h : Built Z K q l) : Z.faces.Finite := by
  induction h with
  | nil h => exact h.finite.2
  | cons _ _ _ ih => exact ih

theorem comp_right (h : Built Z K q l) {s : Cls (Poly K') (Poly K)} (hs : IsSimple K' K s) :
    Built Z K' (q ⊚ s) l := by
  cases h with
  | nil h => exact .nil (h.comp hs)
  | cons a b h =>
    obtain ⟨s', -, -, h₂⟩ := hs.exists_inv
    exact .cons (a.left hs (comp_comp_eq h₂ _ |>.trans (one_comp _))) b
      (by rw [← h, comp_assoc])

theorem comp_left (h : Built Z K q l) {s : Cls (Poly Z) (Poly Z')} (hs : IsSimple Z Z' s) :
    Built Z' K (s ⊚ q) l := by
  induction h with
  | nil h => exact .nil (hs.comp h)
  | cons a _ h ih => exact .cons a ih (by rw [← h, comp_assoc])

/-- A further cell. -/
theorem append (h : Built Z K q l) {ψ : Cls (SphPoly m) (Poly Z)} {i : Cls (Poly Z) (Poly Z')}
    (h' : Att (Sph m) Z ψ Z' i) : Built Z' K (i ⊚ q) (l ++ [m]) := by
  induction h with
  | nil h =>
    obtain ⟨s', -, -, h₂⟩ := h.exists_inv
    exact .cons (h'.left h (comp_comp_eq h₂ _ |>.trans (one_comp _)))
      (.nil (.refl h'.finite_right)) (one_comp _)
  | cons a _ h ih => exact .cons a ih (by rw [← h, comp_assoc])

theorem swap {k : ℕ} (h : Built Z K q (m :: k :: l)) (hkm : k ≤ m) :
    Built Z K q (k :: m :: l) := by
  cases h with
  | cons a b h =>
  cases b with
  | @cons _ _ _ _ _ _ ψ' _ _ _ a' b h' =>
  classical
  obtain ⟨ψ, hψ⟩ := a.exists_lift (fun _ hs => (card_le_of_mem_sph hs).trans hkm) ψ'
  subst hψ
  obtain ⟨_, M, i, i', h₁, h₂, h₃⟩ := a.comm a'
  exact .cons h₁ (.cons h₂ b rfl) (by rw [comp_assoc, h₃, ← comp_assoc, h', h])

/-- Cells of small dimension can be attached first. -/
theorem toHead {k : ℕ} {l₁ l₂ : List ℕ} (h : Built Z K q (l₁ ++ k :: l₂)) (hk : ∀ m ∈ l₁, k ≤ m) :
    Built Z K q (k :: (l₁ ++ l₂)) := by
  induction l₁ generalizing α K q with
  | nil => exact h
  | cons m l₁ ih =>
    cases h with
    | cons a b h =>
    exact (Built.cons a (ih b fun m hm => hk m (List.mem_cons_of_mem _ hm)) h).swap
      (hk m List.mem_cons_self)

/-- **Attaching a cell to the source and to the target.** -/
theorem slide (h : Built Z K q l) {χ : Cls (SphPoly m) (Poly K)} {i : Cls (Poly K) (Poly K')}
    (h₁ : Att (Sph m) K χ K' i) {i' : Cls (Poly Z) (Poly Z')}
    (h₂ : Att (Sph m) Z (q ⊚ χ) Z' i') :
    ∃ q' : Cls (Poly K') (Poly Z'), Built Z' K' q' l ∧ q' ⊚ i = i' ⊚ q := by
  classical
  induction h generalizing β K' with
  | nil h =>
    obtain ⟨q', h₃, h₄⟩ := h₁.simpleUnder h h₂
    exact ⟨q', .nil h₃, h₄⟩
  | @cons _ _ K L _ _ ψ j q₁ _ a _ h ih =>
    subst h
    obtain ⟨_, L', i₂, h₃⟩ := exists_att (T := Sph m) a.finite_right (j ⊚ χ)
    rw [comp_assoc] at h₂
    obtain ⟨q'', h₄, h₅⟩ := ih h₃ h₂
    obtain ⟨_, M, i₃, i₄, h₆, h₇, h₈⟩ := a.comm h₃
    obtain ⟨s, hs, h₉⟩ := h₆.simpleUnder_same h₁
    obtain ⟨s', hs', h₁₀, h₁₁⟩ := hs.exists_inv
    refine ⟨q'' ⊚ i₄ ⊚ s', .cons (ψ := i ⊚ ψ) (h₇.left hs' ?_) h₄ rfl, ?_⟩
    · rw [← h₉, comp_assoc, comp_comp_eq h₁₀, one_comp]
    · rw [comp_assoc, comp_assoc, ← h₉, comp_comp_eq h₁₀, one_comp, h₈, ← comp_assoc, h₅,
        comp_assoc]

end Built

/-- **The inclusion of a subcomplex** is given by attaching cells. -/
theorem exists_built_of_le [DecidableEq α] {A M : PreAbstractSimplicialComplex α} (hAM : A ≤ M)
    (hM : M.faces.Finite) : ∃ l, Built M A (cls (polyIncl hAM)) l := by
  refine face_induction hAM hM (P := fun N => ∀ h : A ≤ N, ∃ l, Built N A (cls (polyIncl h)) l)
    (fun h => ⟨[], .nil (.refl (hM.subset hAM))⟩) ?_ hAM
  intro N σ hAN hNM hσ hσN hbd ih h
  obtain ⟨l, hl⟩ := ih hAN
  obtain ⟨m, hm⟩ : ∃ m, σ.card = m + 1 :=
    ⟨σ.card - 1, (Nat.sub_add_cancel (Finset.card_pos.2 (nonempty_of_mem hσ))).symm⟩
  obtain ⟨e, he, he'⟩ := exists_enumeration hm
  have a := att_simplex (hM.subset hNM) (nonempty_of_mem hσ) hσN hbd
    (he.comp Subtype.val_injective) ((map_sph he).trans (congrArg _ he'))
  exact ⟨l ++ [m], hl.append a⟩

/-! ### The first cell -/

attribute [local instance] sphGroup

variable {n : ℕ}

/-- The Euclidean algorithm for two cells of the same dimension. -/
theorem exists_euclid [SimplyConnectedSpace (Poly K)] {β γ : Type}
    {L : PreAbstractSimplicialComplex β} {Z : PreAbstractSimplicialComplex γ}
    {j : Cls (Poly K) (Poly L)} {j₂ : Cls (Poly L) (Poly Z)}
    {ψ₁ ψ₂ x : Cls (SphPoly (n + 3)) (Poly K)} (a₁ : Att (Sph (n + 3)) K ψ₁ L j)
    (a₂ : Att (Sph (n + 3)) L (j ⊚ ψ₂) Z j₂) {c d : ℤ} (hx : x = c • ψ₁ + d • ψ₂) :
    ∃ (e : ℤ) (ψ : Cls (SphPoly (n + 3)) (Poly K)) (β' : Type)
      (M : PreAbstractSimplicialComplex β') (i : Cls (Poly K) (Poly M))
      (ψ' : Cls (SphPoly (n + 3)) (Poly M)) (i' : Cls (Poly M) (Poly Z)),
      Att (Sph (n + 3)) K ψ M i ∧ Att (Sph (n + 3)) M ψ' Z i' ∧ i' ⊚ i = j₂ ⊚ j ∧
        x = e • ψ := by
  classical
  induction hk : d.natAbs using Nat.strong_induction_on generalizing β L j j₂ ψ₁ ψ₂ c d with
  | _ k ih =>
  subst hk
  rcases eq_or_ne d 0 with rfl | hd
  · exact ⟨c, ψ₁, β, L, j, _, j₂, a₁, a₂, rfl, by rw [hx, zero_smul, add_zero]⟩
  · have : SimplyConnectedSpace (Poly L) := a₁.simplyConnectedSpace (by omega)
    have h₁ : j ⊚ (ψ₂ + (c / d) • ψ₁) = j ⊚ ψ₂ := by
      rw [comp_add, comp_zsmul, eq_zero_iff_isNull.2 a₁.isNull_comp, smul_zero, add_zero]
    rw [← h₁] at a₂
    obtain ⟨_, M, i, i', h₂, h₃, h₄⟩ := a₁.comm a₂
    obtain ⟨e, ψ, _, M', i₂, ψ', i₃, h₅, h₆, h₇, h₈⟩ := ih (c % d).natAbs
      (by have := Int.emod_nonneg c hd; have := Int.emod_lt c hd; omega) h₂ h₃ (c := d)
      (d := c % d) (by
        nth_rewrite 1 [hx, ← Int.mul_ediv_add_emod c d]
        rw [smul_add, smul_smul, add_smul]
        abel) rfl
    exact ⟨e, ψ, _, M', i₂, ψ', i₃, h₅, h₆, h₇.trans h₄, h₈⟩

/-- **The first cell.** Suppose that all cells have dimension at least `n + 3`. A class of maps
of the `(n + 2)`-sphere that becomes null in `|Z|` is null, or it is a multiple of the attaching
class of the first cell in a sequence of the same length. -/
theorem Built.exists_rearrangement (h : Built Z K q l) : ∀ [SimplyConnectedSpace (Poly K)]
    (_ : ∀ m ∈ l, n + 3 ≤ m) {x : Cls (SphPoly (n + 3)) (Poly K)} (_ : IsNull (q ⊚ x)),
    IsNull x ∨ ∃ (d : ℤ) (ψ : Cls (SphPoly (n + 3)) (Poly K)) (β : Type)
      (L : PreAbstractSimplicialComplex β) (j : Cls (Poly K) (Poly L))
      (q' : Cls (Poly L) (Poly Z)) (l' : List ℕ), Att (Sph (n + 3)) K ψ L j ∧ Built Z L q' l' ∧
      q' ⊚ j = q ∧ x = d • ψ ∧ l'.length + 1 = l.length ∧ ∀ m ∈ l', n + 3 ≤ m := by
  induction h with
  | nil h =>
    intro _ hl x hx
    obtain ⟨s, -, h₁, -⟩ := h.exists_inv
    have := hx.comp_left s
    rw [comp_comp_eq h₁, one_comp] at this
    exact .inl this
  | @cons _ β K L m l ψ j q₁ _ a b h ih =>
    intro _ hl x hx
    classical
    subst h
    have hm : n + 3 ≤ m := hl m List.mem_cons_self
    have hl' : ∀ k ∈ l, n + 3 ≤ k := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    have : SimplyConnectedSpace (Poly L) := a.simplyConnectedSpace (by omega)
    rw [comp_assoc] at hx
    rcases ih hl' hx with h₁ | ⟨d, ψ₂, _, L₂, j₂, q₂, l₂, h₂, h₃, h₄, h₅, h₆, h₇⟩
    · rcases hm.lt_or_eq with hm | rfl
      · exact .inl (a.isNull_of_isNull (by omega) (fun _ hs =>
          (card_le_of_mem_sph hs).trans_lt hm) h₁)
      · obtain ⟨c, hc⟩ := a.exists_eq_zsmul h₁
        exact .inr ⟨c, ψ, β, L, j, q₁, l, a, b, rfl, hc, rfl, hl'⟩
    · obtain ⟨ψ₂, rfl⟩ := a.exists_lift (fun _ hs => (card_le_of_mem_sph hs).trans hm) ψ₂
      have h₈ : IsNull (j ⊚ (x - d • ψ₂)) := eq_zero_iff_isNull.1 (by
        rw [sub_eq_add_neg, comp_add, comp_neg, comp_zsmul, h₅, add_neg_cancel])
      rcases hm.lt_or_eq with hm | rfl
      · have h₉ := eq_zero_iff_isNull.2 (a.isNull_of_isNull (by omega) (fun _ hs =>
          (card_le_of_mem_sph hs).trans_lt hm) h₈)
        obtain ⟨_, M, i, i', e₁, e₂, e₃⟩ := a.comm h₂
        refine .inr ⟨d, ψ₂, _, M, i, q₂ ⊚ i', m :: l₂, e₁, .cons e₂ h₃ rfl, ?_,
          sub_eq_zero.1 h₉, by simp [h₆], ?_⟩
        · rw [comp_assoc, e₃, ← comp_assoc, h₄]
        · rintro k (_ | ⟨_, hk⟩)
          · exact hm.le
          · exact h₇ k hk
      · obtain ⟨c, hc⟩ := a.exists_eq_zsmul h₈
        obtain ⟨e, ψ', _, M, i, ψ'', i', e₁, e₂, e₃, e₄⟩ := exists_euclid a h₂
          (sub_eq_iff_eq_add.1 hc)
        refine .inr ⟨e, ψ', _, M, i, q₂ ⊚ i', (n + 3) :: l₂, e₁, .cons e₂ h₃ rfl, ?_, e₄,
          by simp [h₆], ?_⟩
        · rw [comp_assoc, e₃, ← comp_assoc, h₄]
        · rintro k (_ | ⟨_, hk⟩)
          · exact le_rfl
          · exact h₇ k hk

end TopComb.SimpleHomotopy
