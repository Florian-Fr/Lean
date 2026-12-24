module

public import TopComb.HomPlus.DiagonalPairs
public import TopComb.HomPlus.InDegree
public import TopComb.HomPlus.PairSequence
public import TopComb.HomPlus.SecondPageTable

/-!
# The cohomology of the cells of `Hom₊(C_m, K_n)` with proper support

Let `X` be the complex of the cells of `Hom₊(C_m, K_n)` whose support is not the set of all vertices
of the cycle, with `m, n ≥ 4`, and let `R` be a principal ideal domain. The second page of the
spectral sequence of the filtration by the support is known, and for `n ≥ 4` there is no nonzero
differential between its entries. On a diagonal `p + q = j` with `j > m - 2` there are at most two
nonzero entries, and the one in the smaller column is free, so that `Hʲ(X; R)` is the product of the
entries.

* `JoinComplex.IsTableEntry m n a b`: the positions of the nonzero entries, and
  `JoinComplex.subsingleton_page_two`: the other entries are zero.
* `JoinComplex.IsTableEntry.not_of_two_le`: there are no two positions between which there could be
  a differential `d_r`, `r ≥ 2`.
* `JoinComplex.nonempty_homology_cycleProper_bottom_equiv`: `H^{m-2}(X; R) ≅ R`.
* `JoinComplex.nonempty_homology_cycleProper_equiv`: for `i ≥ 1` the module `H^{i+m-2}(X; R)` is the
  part of degree `i` of the product of the modules `ker δ_t` in degree `t (n - 3)` and `coker δ_t`
  in degree `t (n - 3) + 1`, for `t ≥ 1` with `3 t < m`, and, if `3` divides `m`, of `R³` in degree
  `(m / 3) (n - 3) + 1`. Here `δ_t` is the multiplication by `1 - (-1)^{(m+t+1)(n+1)}`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Proposition 20.21 and
  Subsection 20.6.2, pp. 367–376.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb.JoinComplex

/-! ### The positions of the nonzero entries -/

/-- The positions `(a, b)` of the nonzero entries of the second page: `(0, 0)` and `(m - 2, 0)`, and
in the row `t (n - 2)` with `t ≥ 1` the columns `m - t - 2` for `3 t < m` and `m - t - 1` for
`3 t ≤ m`. -/
def IsTableEntry (m n : ℕ) (a b : ℤ) : Prop :=
  b = 0 ∧ (a = 0 ∨ a + 2 = m) ∨
    ∃ t : ℕ, 0 < t ∧ b = t * (n - 2) ∧ (3 * t < m ∧ a + t + 2 = m ∨ 3 * t ≤ m ∧ a + t + 1 = m)

/-- **There is no place for a differential** `d_r` with `r ≥ 2` between two nonzero entries of the
second page, for `m, n ≥ 4`. -/
theorem IsTableEntry.not_of_two_le {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) {a b a' b' : ℤ}
    (h : IsTableEntry m n a b) (h' : IsTableEntry m n a' b') (ha : a + 2 ≤ a')
    (hd : a' + b' = a + b + 1) : False := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases h with ⟨rfl, h⟩ | ⟨t, ht, rfl, h⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨t', ht', rfl, h'⟩
  · lia
  · have h₁ : (0 : ℤ) ≤ t' * n := by positivity
    rw [show (t' : ℤ) * ((n + 4 : ℕ) - 2) = t' * n + 2 * t' by push_cast; ring] at hd
    lia
  · have h₁ : (0 : ℤ) ≤ t * n := by positivity
    rw [show (t : ℤ) * ((n + 4 : ℕ) - 2) = t * n + 2 * t by push_cast; ring] at hd
    lia
  · rw [show (t' : ℤ) * ((n + 4 : ℕ) - 2) = t' * n + 2 * t' by push_cast; ring,
      show (t : ℤ) * ((n + 4 : ℕ) - 2) = t * n + 2 * t by push_cast; ring] at hd
    have h₁ : (t' : ℤ) + 1 ≤ t := by lia
    have h₂ : ((t' : ℤ) + 1) * n ≤ t * n := mul_le_mul_of_nonneg_right h₁ (by positivity)
    rw [add_one_mul] at h₂
    lia

variable {m n : ℕ} [NeZero m] {R : Type} [CommRing R] {M : ModuleCat.{0} R}

/-- The entries of the second page for the complex `X` at the other positions are zero. -/
theorem subsingleton_page_two (hm : 4 ≤ m) (hn : 4 ≤ n) {a b : ℤ} (h : ¬ IsTableEntry m n a b) :
    Subsingleton (((suppSS R (cycleProper m n) M).spectralSequence.page 2 zero_le_two).X
      (a, b)) := by
  rcases lt_or_ge a 0 with ha | ha
  · exact subsingleton_page_suppSS zero_le_two (Or.inl ha)
  rcases lt_or_ge b 0 with hb | hb
  · exact subsingleton_page_suppSS zero_le_two (Or.inr (Or.inr hb))
  lift a to ℕ using ha with p
  lift b to ℕ using hb with q
  change Subsingleton (secondEntry m n R M p q)
  by_cases hq : n - 2 ∣ q
  swap
  · exact subsingleton_secondEntry_of_not_dvd (by omega) (by omega) hq
  obtain ⟨t, rfl⟩ := hq
  rw [mul_comm]
  have hb : ((t * (n - 2) : ℕ) : ℤ) = t * (n - 2) := by
    push_cast [show 2 ≤ n by omega]
    ring
  rw [mul_comm, hb] at h
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [zero_mul]
    refine subsingleton_secondEntry_zero (by omega) (by omega) (fun hp => h ?_) fun hp => h ?_
    · exact Or.inl ⟨by simp, Or.inl (by exact_mod_cast hp)⟩
    · exact Or.inl ⟨by simp, Or.inr (by exact_mod_cast hp)⟩
  · refine subsingleton_secondEntry_of_row (by omega) (by omega) ht (fun h₁ h₂ => h ?_)
      fun h₁ h₂ => h ?_
    · exact Or.inr ⟨t, ht, rfl, Or.inr ⟨h₁, by exact_mod_cast h₂⟩⟩
    · exact Or.inr ⟨t, ht, rfl, Or.inl ⟨h₁, by exact_mod_cast h₂⟩⟩

omit [NeZero m] in
/-- The entries of the second page for integers and for natural numbers. -/
theorem nonempty_page_two_equiv {a b : ℤ} {p q : ℕ} (ha : a = p) (hb : b = q) :
    Nonempty (((suppSS R (cycleProper m n) M).spectralSequence.page 2 zero_le_two).X (a, b) ≃ₗ[R]
      secondEntry m n R M p q) := by
  subst ha hb
  exact ⟨.refl R _⟩

/-- The spectral sequence has no differentials from the second page on: an entry of the second page
is zero, or the entries that are sources or targets of differentials to it or from it are zero. -/
theorem subsingleton_page_two_or (hm : 4 ≤ m) (hn : 4 ≤ n) (j p : ℤ) :
    Subsingleton (((suppSS R (cycleProper m n) M).spectralSequence.page 2 zero_le_two).X
      (p, j - p)) ∨ ∀ s : ℤ, 2 ≤ s →
        Subsingleton (((suppSS R (cycleProper m n) M).spectralSequence.page 2 zero_le_two).X
          (p - s, j - p + s - 1)) ∧
        Subsingleton (((suppSS R (cycleProper m n) M).spectralSequence.page 2 zero_le_two).X
          (p + s, j - p - s + 1)) := by
  by_cases h : IsTableEntry m n p (j - p)
  · refine Or.inr fun s hs => ⟨subsingleton_page_two hm hn fun h' => ?_,
      subsingleton_page_two hm hn fun h' => ?_⟩
    · exact h'.not_of_two_le hm hn h (by lia) (by ring)
    · exact h.not_of_two_le hm hn h' (by lia) (by ring)
  · exact Or.inl (subsingleton_page_two hm hn h)

omit [NeZero m] in
/-- The filtration by the support of the complex `X`. -/
theorem isFiniteBetween_cycleProper :
    (suppSS R (cycleProper m n) M).IsFiniteBetween 0 (m - 2) := by
  have := isFiniteBetween_suppSS_properCells (R := R) (L := cyclePlus m (Fin n)) (M := M)
  rwa [Fintype.card_fin] at this

/-- The cohomology of the cochain complex of `X` and of its extension by zero. -/
def homologyCycleProperEquiv (j : ℕ) :
    ((cochainComplex R (cycleProper m n) M).extend ComplexShape.embeddingUpNat).homology (j : ℤ)
      ≃ₗ[R] (cochainComplex R (cycleProper m n) M).homology j :=
  homologyExtendEquiv ComplexShape.embeddingUpNat _ rfl

/-- **The cohomology of `X` from two entries of the second page**: if the positions of all nonzero
entries on the diagonal `p + q = j` are in the columns `p₁ < p₂`, and the entry in the column `p₁`
is projective. -/
theorem nonempty_homology_cycleProper_equiv_prod (hm : 4 ≤ m) (hn : 4 ≤ n) {j : ℕ} {p₁ p₂ : ℤ}
    (hp : p₁ < p₂) (h : ∀ x : ℤ, IsTableEntry m n x (j - x) → x = p₁ ∨ x = p₂) {A B : Type}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Module.Projective R A]
    (e₁ : Nonempty (((suppSS R (cycleProper m n) M).spectralSequence.page 2 zero_le_two).X
      (p₁, j - p₁) ≃ₗ[R] A))
    (e₂ : Nonempty (((suppSS R (cycleProper m n) M).spectralSequence.page 2 zero_le_two).X
      (p₂, j - p₂) ≃ₗ[R] B)) :
    Nonempty ((cochainComplex R (cycleProper m n) M).homology j ≃ₗ[R] A × B) := by
  obtain ⟨e₁⟩ := e₁
  obtain ⟨e₂⟩ := e₂
  have := Module.Projective.of_equiv e₁.symm
  obtain ⟨e⟩ := (isFiniteBetween_cycleProper (R := R) (M := M)).nonempty_homology_equiv_prod hp
    (fun x hx hx' => subsingleton_page_two hm hn fun h' => (h x h').elim hx hx')
    (fun p _ => subsingleton_page_two_or hm hn j p)
  exact ⟨(homologyCycleProperEquiv j).symm ≪≫ₗ e ≪≫ₗ e₁.prodCongr e₂⟩

/-! ### The cohomology -/

/-- **The lowest degree**: `H^{m-2}(X; M) ≅ M` for `m, n ≥ 4`. -/
theorem nonempty_homology_cycleProper_bottom_equiv (hm : 4 ≤ m) (hn : 4 ≤ n) :
    Nonempty ((cochainComplex R (cycleProper m n) M).homology (m - 2) ≃ₗ[R] M) := by
  have h : ∀ x : ℤ, IsTableEntry m n x ((m - 2 : ℕ) - x) → x = m - 2 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rintro x (⟨h, h'⟩ | ⟨t, ht, h, h'⟩)
    · lia
    · have h₁ : (0 : ℤ) ≤ t * n := by positivity
      rw [show (t : ℤ) * ((n + 4 : ℕ) - 2) = t * n + 2 * t by push_cast; ring] at h
      lia
  have e₁ : Nonempty (((suppSS R (cycleProper m n) M).spectralSequence.page 2 zero_le_two).X
      ((m : ℤ) - 3, (m - 2 : ℕ) - ((m : ℤ) - 3)) ≃ₗ[R] PUnit) := by
    have := subsingleton_page_two (R := R) (M := M) hm hn (a := (m : ℤ) - 3)
      (b := (m - 2 : ℕ) - ((m : ℤ) - 3)) fun h' => by have := h _ h'; lia
    exact nonempty_equiv_of_subsingleton R _ _
  have e₂ : Nonempty (((suppSS R (cycleProper m n) M).spectralSequence.page 2 zero_le_two).X
      ((m : ℤ) - 2, (m - 2 : ℕ) - ((m : ℤ) - 2)) ≃ₗ[R] M) := by
    obtain ⟨e⟩ := nonempty_page_two_equiv (m := m) (n := n) (R := R) (M := M) (p := m - 2) (q := 0)
      (a := (m : ℤ) - 2) (b := (m - 2 : ℕ) - ((m : ℤ) - 2)) (by lia) (by lia)
    obtain ⟨f⟩ := nonempty_secondEntry_last_zero (R := R) (M := M) (n := n) hm (by omega)
      (show m - 2 + 2 = m by omega)
    exact ⟨e ≪≫ₗ f⟩
  obtain ⟨e⟩ := nonempty_homology_cycleProper_equiv_prod (M := M) hm hn
    (j := m - 2) (by lia) (fun x hx => Or.inr (h x hx)) e₁ e₂
  exact ⟨e ≪≫ₗ LinearEquiv.uniqueProd⟩

variable (m n R) in
/-- The kernels of the maps `δ_t`, for `t = s + 1 ≤ K`, placed in the degrees `t (n - 3)`: the part
of degree `i` of their product. -/
abbrev BelowPart (K i : ℕ) : Type :=
  ∀ s : Fin K, InDegree (LinearMap.ker (signDefect m n R (ModuleCat.of R R) (s + 1)))
    ((s + 1) * (n - 3)) i

variable (m n R) in
/-- The cokernels of the maps `δ_t`, for `t = s + 1 ≤ K`, placed in the degrees
`t (n - 3) + 1`: the part of degree `i` of their product. -/
abbrev TopPart (K i : ℕ) : Type :=
  ∀ s : Fin K, InDegree
    (ModuleCat.of R R ⧸ LinearMap.range (signDefect m n R (ModuleCat.of R R) (s + 1)))
    ((s + 1) * (n - 3) + 1) i

variable (m n R) in
/-- The module `R³` in the degree `(m / 3) (n - 3) + 1`, if `3` divides `m`. -/
abbrev ResiduePart (i : ℕ) : Type :=
  PLift (3 ∣ m) → InDegree (Fin 3 → ModuleCat.of R R) (m / 3 * (n - 3) + 1) i

/-- The degrees `t (n - 3)` are different for different `t`. -/
theorem mul_sub_three_inj (hn : 4 ≤ n) {t t' : ℕ} : t * (n - 3) = t' * (n - 3) ↔ t = t' :=
  Nat.mul_left_inj (by omega)

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- **The cohomology of `X`** in the degrees `i + m - 2` for `i ≥ 1`, for a principal ideal domain
`R` and `m, n ≥ 4`. -/
theorem nonempty_homology_cycleProper_equiv (hm : 4 ≤ m) (hn : 4 ≤ n) {i j : ℕ} (hi : 1 ≤ i)
    (hj : j + 2 = i + m) :
    Nonempty ((cochainComplex R (cycleProper m n) (ModuleCat.of R R)).homology j ≃ₗ[R]
      BelowPart m n R ((m - 1) / 3) i × TopPart m n R ((m - 1) / 3) i × ResiduePart m n R i) := by
  set M := ModuleCat.of R R
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 4 := ⟨n - 4, by omega⟩
  have hq : ∀ t : ℕ, t * (n - 2) = t * n' + 2 * t := fun t => by
    rw [hn', show n' + 4 - 2 = n' + 2 by omega]; ring
  have hd : ∀ t : ℕ, t * (n - 3) = t * n' + t := fun t => by
    rw [hn', show n' + 4 - 3 = n' + 1 by omega]; ring
  have hq' : ∀ t : ℕ, (t : ℤ) * ((n : ℤ) - 2) = t * n' + 2 * t := fun t => by
    rw [hn']; push_cast; ring
  have hmono : ∀ {t t' : ℕ}, t < t' → t * n' + n' ≤ t' * n' := fun {t t'} h => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  -- the positions on the diagonal
  have hpos : ∀ x : ℤ, IsTableEntry m n x (j - x) → ∃ t : ℕ, 0 < t ∧
      (3 * t < m ∧ x + t + 2 = m ∧ i = t * (n - 3) ∨
        3 * t ≤ m ∧ x + t + 1 = m ∧ i = t * (n - 3) + 1) := by
    rintro x (⟨h, h'⟩ | ⟨t, ht, h, h'⟩)
    · lia
    · refine ⟨t, ht, h'.imp (fun h' => ⟨h'.1, h'.2, ?_⟩) fun h' => ⟨h'.1, h'.2, ?_⟩⟩ <;>
      · rw [hq'] at h
        rw [hd]
        have := h'.2
        zify
        lia
  -- the first factor
  have hB : (∃ t : ℕ, 0 < t ∧ 3 * t < m ∧ i = t * (n - 3) ∧
      Nonempty (((suppSS R (cycleProper m n) M).spectralSequence.page 2 zero_le_two).X
        ((m : ℤ) - t - 2, j - ((m : ℤ) - t - 2)) ≃ₗ[R] BelowPart m n R ((m - 1) / 3) i)) ∨
      (∀ t : ℕ, 0 < t → 3 * t < m → i ≠ t * (n - 3)) ∧
        Subsingleton (BelowPart m n R ((m - 1) / 3) i) := by
    by_cases h : ∃ t : ℕ, 0 < t ∧ 3 * t < m ∧ i = t * (n - 3)
    · obtain ⟨t, h0, ht, h⟩ := h
      refine Or.inl ⟨t, h0, ht, h, ?_⟩
      obtain ⟨e₁⟩ := nonempty_page_two_equiv (m := m) (n := n) (R := R) (M := M)
        (a := (m : ℤ) - t - 2) (b := j - ((m : ℤ) - t - 2)) (p := m - t - 2) (q := t * (n - 2))
        (by lia) (by rw [hq]; rw [hd] at h; push_cast; zify at h; lia)
      obtain ⟨e₂⟩ := nonempty_secondEntry_below (R := R) (M := M) (n := n) (m := m) (by omega)
        (by omega) h0 ht (show m - t - 2 + t + 2 = m by omega)
      obtain ⟨e₃⟩ := InDegree.nonempty_pi_equiv (i := i) R
        (G := fun s : Fin ((m - 1) / 3) => LinearMap.ker (signDefect m n R M (s + 1)))
        (D := fun s => (s + 1) * (n - 3)) ⟨t - 1, by omega⟩ (fun s => by
          refine (Eq.congr_left h).trans ?_
          rw [mul_sub_three_inj hn, Fin.ext_iff]
          dsimp only
          omega)
      have e₄ : t - 1 + 1 = t := by omega
      dsimp only at e₃
      rw [e₄] at e₃
      exact ⟨e₁ ≪≫ₗ e₂ ≪≫ₗ e₃.symm⟩
    · push Not at h
      exact Or.inr ⟨h, InDegree.subsingleton_pi fun s => h _ (by omega) (by omega)⟩
  -- the second factor
  have hT : (∃ t : ℕ, 0 < t ∧ 3 * t ≤ m ∧ i = t * (n - 3) + 1 ∧
      Nonempty (((suppSS R (cycleProper m n) M).spectralSequence.page 2 zero_le_two).X
        ((m : ℤ) - t - 1, j - ((m : ℤ) - t - 1)) ≃ₗ[R]
          TopPart m n R ((m - 1) / 3) i × ResiduePart m n R i)) ∨
      (∀ t : ℕ, 0 < t → 3 * t ≤ m → i ≠ t * (n - 3) + 1) ∧
        Subsingleton (TopPart m n R ((m - 1) / 3) i × ResiduePart m n R i) := by
    by_cases h : ∃ t : ℕ, 0 < t ∧ 3 * t ≤ m ∧ i = t * (n - 3) + 1
    · obtain ⟨t, h0, ht, h⟩ := h
      refine Or.inl ⟨t, h0, ht, h, ?_⟩
      obtain ⟨e₁⟩ := nonempty_page_two_equiv (m := m) (n := n) (R := R) (M := M)
        (a := (m : ℤ) - t - 1) (b := j - ((m : ℤ) - t - 1)) (p := m - t - 1) (q := t * (n - 2))
        (by lia) (by rw [hq]; rw [hd] at h; push_cast; zify at h; lia)
      rcases ht.lt_or_eq with ht | ht
      · obtain ⟨e₂⟩ := nonempty_secondEntry_top (R := R) (M := M) (n := n) (m := m) (by omega)
          (by omega) h0 ht (show m - t - 1 + t + 1 = m by omega)
        obtain ⟨e₃⟩ := InDegree.nonempty_pi_equiv (i := i) R
          (G := fun s : Fin ((m - 1) / 3) => M ⧸ LinearMap.range (signDefect m n R M (s + 1)))
          (D := fun s => (s + 1) * (n - 3) + 1) ⟨t - 1, by omega⟩ (fun s => by
            refine (Eq.congr_left h).trans ?_
            rw [Nat.add_right_cancel_iff, mul_sub_three_inj hn, Fin.ext_iff]
            dsimp only
            omega)
        have e₄ : t - 1 + 1 = t := by omega
        dsimp only at e₃
        rw [e₄] at e₃
        have : Subsingleton (ResiduePart m n R i) := ⟨fun x y => funext fun h' => by
          have := InDegree.subsingleton (Γ := Fin 3 → ModuleCat.of R R) (i := i)
            (d := m / 3 * (n - 3) + 1) (by
              rw [h, ne_eq, Nat.add_right_cancel_iff, mul_sub_three_inj hn]
              have := h'.down
              omega)
          exact Subsingleton.elim _ _⟩
        exact ⟨e₁ ≪≫ₗ e₂ ≪≫ₗ e₃.symm ≪≫ₗ equivProdOfSubsingleton R _ _⟩
      · obtain ⟨e₂⟩ := nonempty_secondEntry_residue (R := R) (M := M) (n := n) (m := m) (by omega)
          (by omega) ht (show m - t - 1 + 1 = 2 * t by omega)
        have : Subsingleton (TopPart m n R ((m - 1) / 3) i) := InDegree.subsingleton_pi fun s => by
          rw [h, ne_eq, Nat.add_right_cancel_iff, mul_sub_three_inj hn]
          omega
        have : Unique (PLift (3 ∣ m)) := ⟨⟨⟨⟨t, ht.symm⟩⟩⟩, fun _ => rfl⟩
        have e₃ : ResiduePart m n R i ≃ₗ[R] (Fin 3 → M) :=
          LinearEquiv.funUnique (PLift (3 ∣ m)) R _ ≪≫ₗ
            InDegree.equiv R (by rw [h, show m / 3 = t by omega])
        exact ⟨e₁ ≪≫ₗ e₂ ≪≫ₗ e₃.symm ≪≫ₗ equivProdOfSubsingleton R _ _ ≪≫ₗ
          LinearEquiv.prodComm R _ _⟩
    · push Not at h
      have : Subsingleton (TopPart m n R ((m - 1) / 3) i) :=
        InDegree.subsingleton_pi fun s => h _ (by omega) (by omega)
      have : Subsingleton (ResiduePart m n R i) := ⟨fun x y => funext fun h' => by
        have := InDegree.subsingleton (Γ := Fin 3 → ModuleCat.of R R) (i := i)
          (d := m / 3 * (n - 3) + 1) (h _ (by omega) (by omega))
        exact Subsingleton.elim _ _⟩
      exact Or.inr ⟨h, inferInstance⟩
  have hproj : Module.Projective R (BelowPart m n R ((m - 1) / 3) i) := by
    have : ∀ s : Fin ((m - 1) / 3), Module.Free R (InDegree
        (LinearMap.ker (signDefect m n R (ModuleCat.of R R) (s + 1))) ((s + 1) * (n - 3)) i) :=
      fun s => by
        have : Module.Free R (LinearMap.ker (signDefect m n R (ModuleCat.of R R) (s + 1))) :=
          inferInstance
        have : Finite (PLift (i = (s + 1) * (n - 3))) := inferInstance
        infer_instance
    infer_instance
  -- a zero entry
  have hzero : ∀ x : ℤ, (∀ t : ℕ, 0 < t → ¬ (3 * t < m ∧ x + t + 2 = m ∧ i = t * (n - 3) ∨
      3 * t ≤ m ∧ x + t + 1 = m ∧ i = t * (n - 3) + 1)) →
      Subsingleton (((suppSS R (cycleProper m n) M).spectralSequence.page 2 zero_le_two).X
        (x, j - x)) := fun x hx => subsingleton_page_two hm hn fun h => by
    obtain ⟨t, h0, h⟩ := hpos x h
    exact hx t h0 h
  rcases hB with ⟨t, h0, ht, h, e⟩ | ⟨h, hs⟩ <;> rcases hT with ⟨t', h0', ht', h', e'⟩ | ⟨h', hs'⟩
  · refine nonempty_homology_cycleProper_equiv_prod hm hn ?_ (fun x hx => ?_) e e'
    · have : t' < t := by
        by_contra hlt
        have := Nat.mul_le_mul_right (n - 3) (not_lt.1 hlt)
        omega
      lia
    · obtain ⟨u, hu, ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩⟩ := hpos x hx
      · have := (mul_sub_three_inj hn).1 (h.symm.trans h₂)
        lia
      · have := (mul_sub_three_inj hn).1 (Nat.add_right_cancel (h'.symm.trans h₂))
        lia
  · refine nonempty_homology_cycleProper_equiv_prod hm hn (p₂ := (m : ℤ) - t - 2 + 1) (by lia)
      (fun x hx => ?_) e ?_
    · obtain ⟨u, hu, ⟨-, h₁, h₂⟩ | ⟨h₃, h₁, h₂⟩⟩ := hpos x hx
      · have := (mul_sub_three_inj hn).1 (h.symm.trans h₂)
        lia
      · exact (h' u hu h₃ h₂).elim
    · have := hzero ((m : ℤ) - t - 2 + 1) fun u hu => by
        rintro (⟨-, h₁, h₂⟩ | ⟨h₃, h₁, h₂⟩)
        · have := (mul_sub_three_inj hn).1 (h.symm.trans h₂)
          lia
        · exact h' u hu h₃ h₂
      exact nonempty_equiv_of_subsingleton R _ _
  · refine nonempty_homology_cycleProper_equiv_prod hm hn (p₁ := (m : ℤ) - t' - 1 - 1) (by lia)
      (fun x hx => ?_) ?_ e'
    · obtain ⟨u, hu, ⟨h₃, h₁, h₂⟩ | ⟨-, h₁, h₂⟩⟩ := hpos x hx
      · exact (h u hu h₃ h₂).elim
      · have := (mul_sub_three_inj hn).1 (Nat.add_right_cancel (h'.symm.trans h₂))
        lia
    · have := hzero ((m : ℤ) - t' - 1 - 1) fun u hu => by
        rintro (⟨h₃, h₁, h₂⟩ | ⟨-, h₁, h₂⟩)
        · exact h u hu h₃ h₂
        · have := (mul_sub_three_inj hn).1 (Nat.add_right_cancel (h'.symm.trans h₂))
          lia
      exact nonempty_equiv_of_subsingleton R _ _
  · have h₀ : ∀ x : ℤ, ¬ IsTableEntry m n x (j - x) := fun x hx => by
      obtain ⟨u, hu, ⟨h₃, h₁, h₂⟩ | ⟨h₃, h₁, h₂⟩⟩ := hpos x hx
      · exact h u hu h₃ h₂
      · exact h' u hu h₃ h₂
    have h₁ := subsingleton_page_two (R := R) (M := M) hm hn (h₀ 0)
    have h₂ := subsingleton_page_two (R := R) (M := M) hm hn (h₀ 1)
    exact nonempty_homology_cycleProper_equiv_prod hm hn (p₁ := 0) (p₂ := 1) zero_lt_one
      (fun x hx => (h₀ x hx).elim) (nonempty_equiv_of_subsingleton R _ _)
      (nonempty_equiv_of_subsingleton R _ _)

end TopComb.JoinComplex
