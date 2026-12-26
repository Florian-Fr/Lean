module

public import TopComb.TutteHomotopy.Ranks

/-!
# Indecomposable flats of a geometric lattice

Let `L` be the lattice of flats of a matroid `M`. A flat `F` is *indecomposable* if the contraction
`M / F` is connected. In terms of `L`: there are no elements `X, Y > F` such that every atom lies
below `X` or `Y` and `rk X + rk Y ≤ rk ⊤ + rk F`.

* `TopComb.TutteHomotopy.Indecomposable.inf`: if `F` and `G` are indecomposable and do not cover
  the lattice, then `F ⊓ G` is indecomposable.
* `TopComb.TutteHomotopy.indecomposable_inf_iff`: flats of corank two.
* `TopComb.TutteHomotopy.exists_indecomposable_covBy`,
  `TopComb.TutteHomotopy.exists_two_indecomposable`,
  `TopComb.TutteHomotopy.exists_indecomposable_complement`: chains, diamonds and complements that
  consist of indecomposable flats.
* `TopComb.TutteHomotopy.exists_indecomposable_corank_three`: below a decomposable flat of corank
  two there is an indecomposable flat of corank three above a given indecomposable flat.
* `TopComb.TutteHomotopy.indecomposable_of_corank_three`: a flat of corank two above an
  indecomposable flat of corank three is indecomposable, with at most one exception.

## References

* W. T. Tutte, *A homotopy theorem for matroids. I*, Trans. Amer. Math. Soc. 88 (1958), 144–160.
* M. Baker, T. Jin, O. Lorscheid, *A modern perspective on Tutte's homotopy theorem*,
  arXiv:2601.02582, Appendices A and B.
-/

@[expose] public section

namespace TopComb.TutteHomotopy

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- A flat `F` is **decomposable** if there are `X, Y > F` such that every atom lies below `X` or
`Y` and `rk X + rk Y ≤ rk ⊤ + rk F`: the contraction by `F` is a direct sum of two matroids of
positive rank. -/
def Decomposable (F : L) : Prop :=
  ∃ X Y, F < X ∧ F < Y ∧ Covering X Y ∧ rk X + rk Y ≤ rk (⊤ : L) + rk F

/-- A flat `F` is **indecomposable** if the contraction by `F` is connected. -/
def Indecomposable (F : L) : Prop := ¬ Decomposable F

variable [Finite L] [IsUpperModularLattice L] [IsAtomistic L] {F G X Y Z H K S T U V W P D : L}

/-! ### Separations -/

/-- The rank is additive along a separation. -/
theorem rk_add_rk_le_of_separation (hc : Covering X Y) (hr : rk X + rk Y ≤ rk (⊤ : L) + rk F)
    (hSX : S ≤ X) (hTY : T ≤ Y) : rk S + rk T ≤ rk (S ⊔ T) + rk F := by
  have h₁ := rk_sup_le hSX (le_sup_left : S ≤ S ⊔ T)
  have h₂ := rk_sup_le (le_sup_right : T ≤ X ⊔ T) hTY
  have h₃ : rk (X ⊔ T) ≤ rk (X ⊔ (S ⊔ T)) := rk_le (sup_le_sup_left le_sup_right X)
  have h₄ : X ⊔ T ⊔ Y = ⊤ := by
    rw [sup_assoc, sup_eq_right.2 hTY, hc.sup_eq_top]
  rw [h₄] at h₂
  omega

/-- A separation of `F` gives a separation of every flat above `F`. -/
theorem rk_sup_add_rk_sup_le_of_separation (hFX : F ≤ X) (hFY : F ≤ Y) (hc : Covering X Y)
    (hr : rk X + rk Y ≤ rk (⊤ : L) + rk F) (hFG : F ≤ G) :
    rk (G ⊔ X) + rk (G ⊔ Y) ≤ rk (⊤ : L) + rk G := by
  have hG := hc.eq_sup_inf G
  have h₁ : F ≤ G ⊓ X := le_inf hFG hFX
  have h₂ : F ≤ G ⊓ Y := le_inf hFG hFY
  have h := rk_add_rk_le_of_separation hc hr (inf_le_right : G ⊓ X ≤ X) (inf_le_right : G ⊓ Y ≤ Y)
  rw [← hG] at h
  have e₁ : G ⊔ X = X ⊔ (G ⊓ Y) := by
    conv_lhs => rw [hG]
    rw [sup_right_comm, sup_eq_right.2 (inf_le_right : G ⊓ X ≤ X)]
  have e₂ : G ⊔ Y = Y ⊔ (G ⊓ X) := by
    conv_lhs => rw [hG]
    rw [sup_assoc, sup_eq_right.2 (inf_le_right : G ⊓ Y ≤ Y), sup_comm]
  have h₃ := rk_sup_le hFX h₂
  have h₄ := rk_sup_le hFY h₁
  rw [e₁, e₂]
  omega

/-- An indecomposable flat above `F` contains one of the two parts of a separation of `F`. -/
theorem Indecomposable.le_or_le (hG : Indecomposable G) (hFX : F ≤ X) (hFY : F ≤ Y)
    (hc : Covering X Y) (hr : rk X + rk Y ≤ rk (⊤ : L) + rk F) (hFG : F ≤ G) : X ≤ G ∨ Y ≤ G := by
  by_contra! h
  exact hG ⟨G ⊔ X, G ⊔ Y, le_sup_left.lt_of_ne fun h' => h.1 (h' ▸ le_sup_right),
    le_sup_left.lt_of_ne fun h' => h.2 (h' ▸ le_sup_right),
    hc.mono le_sup_right le_sup_right, rk_sup_add_rk_sup_le_of_separation hFX hFY hc hr hFG⟩

theorem inf_eq_of_separation (hFX : F ≤ X) (hFY : F ≤ Y) (hc : Covering X Y)
    (hr : rk X + rk Y ≤ rk (⊤ : L) + rk F) : X ⊓ Y = F := by
  refine (eq_of_rk_le (le_inf hFX hFY) ?_).symm
  have := rk_sup_add_rk_inf_le X Y
  rw [hc.sup_eq_top] at this
  omega

omit [Finite L] [IsUpperModularLattice L] [IsAtomistic L] in
theorem indecomposable_top : Indecomposable (⊤ : L) := fun ⟨_, _, h, _⟩ => not_top_lt h

omit [IsAtomistic L] in
theorem indecomposable_of_isCoatom (h : IsCoatom H) : Indecomposable H := by
  rintro ⟨X, Y, hX, hY, -, hr⟩
  rw [h.2 X hX, h.2 Y hY] at hr
  have := rk_lt h.lt_top
  omega

/-- **The intersection of two indecomposable flats** that do not cover the lattice is
indecomposable. -/
theorem Indecomposable.inf (hF : Indecomposable F) (hG : Indecomposable G)
    (h : ¬ Covering F G) : Indecomposable (F ⊓ G) := by
  rintro ⟨X, Y, hX, hY, hc, hr⟩
  have hXY : X ⊓ Y = F ⊓ G := inf_eq_of_separation hX.le hY.le hc hr
  rcases hF.le_or_le hX.le hY.le hc hr inf_le_left with h₁ | h₁ <;>
    rcases hG.le_or_le hX.le hY.le hc hr inf_le_right with h₂ | h₂
  · exact hX.not_ge (le_inf h₁ h₂)
  · exact h (hc.mono h₁ h₂)
  · exact h (hc.symm.mono h₁ h₂)
  · exact hY.not_ge (le_inf h₁ h₂)

/-! ### Flats of corank two -/

/-- A decomposable flat of corank two lies below exactly two coatoms, and these cover the
lattice. -/
theorem Decomposable.exists_coatoms (h : Decomposable F) (hF : rk F + 2 = rk (⊤ : L)) :
    ∃ X Y, IsCoatom X ∧ IsCoatom Y ∧ X ≠ Y ∧ X ⊓ Y = F ∧ Covering X Y ∧
      ∀ H, IsCoatom H → F ≤ H → H = X ∨ H = Y := by
  obtain ⟨X, Y, hX, hY, hc, hr⟩ := h
  have h₁ := rk_lt hX
  have h₂ := rk_lt hY
  have hX' : IsCoatom X := isCoatom_iff_rk.2 (by omega)
  have hY' : IsCoatom Y := isCoatom_iff_rk.2 (by omega)
  refine ⟨X, Y, hX', hY', ?_, inf_eq_of_separation hX.le hY.le hc hr, hc, fun H hH hFH => ?_⟩
  · rintro rfl
    exact hX'.1 (by simpa using hc.sup_eq_top)
  · exact ((indecomposable_of_isCoatom hH).le_or_le hX.le hY.le hc hr hFH).imp
      (fun h => (hX'.le_iff.1 h).resolve_left hH.1) fun h => (hY'.le_iff.1 h).resolve_left hH.1

/-- **Flats of corank two**: the intersection of the coatoms `X` and `Y` is indecomposable if and
only if there is an atom that lies neither below `X` nor below `Y`. -/
theorem indecomposable_inf_iff (hX : IsCoatom X) (hY : IsCoatom Y) (hne : X ≠ Y)
    (hr : rk (X ⊓ Y) + 2 = rk (⊤ : L)) : Indecomposable (X ⊓ Y) ↔ ¬ Covering X Y := by
  refine ⟨fun h hc => h ⟨X, Y, ?_, ?_, hc, ?_⟩, fun h => ?_⟩
  · exact inf_lt_left.2 fun h => hne ((hX.le_iff.1 h).resolve_left hY.1).symm
  · exact inf_lt_right.2 fun h => hne ((hY.le_iff.1 h).resolve_left hX.1)
  · have := isCoatom_iff_rk.1 hX
    have := isCoatom_iff_rk.1 hY
    omega
  · exact (indecomposable_of_isCoatom hX).inf (indecomposable_of_isCoatom hY) h

omit [IsAtomistic L] in
/-- The join of a flat of corank two and an atom outside it is a coatom. -/
theorem isCoatom_sup_atom {p : L} (hp : IsAtom p) (hK : rk K + 2 = rk (⊤ : L)) (h : ¬ p ≤ K) :
    IsCoatom (K ⊔ p) := isCoatom_iff_rk.2 (by rw [rk_sup_atom hp h]; omega)

omit [Finite L] [IsUpperModularLattice L] [IsAtomistic L] in
theorem coatom_eq_of_le (hX : IsCoatom X) (hY : IsCoatom Y) (h : X ≤ Y) : X = Y :=
  ((hX.le_iff.1 h).resolve_left hY.1).symm

omit [IsAtomistic L] in
/-- Two different coatoms above a flat of corank two intersect in this flat. -/
theorem inf_eq_of_corank_two (hK : rk K + 2 = rk (⊤ : L)) (hX : IsCoatom X) (hY : IsCoatom Y)
    (hne : X ≠ Y) (hKX : K ≤ X) (hKY : K ≤ Y) : X ⊓ Y = K :=
  inf_eq_of_not_le hKX (by have := isCoatom_iff_rk.1 hX; omega) hKY
    fun h => hne (coatom_eq_of_le hX hY h)

/-- An indecomposable flat of corank two lies below a third coatom. -/
theorem Indecomposable.exists_third (hK : Indecomposable K) (hr : rk K + 2 = rk (⊤ : L))
    (hX : IsCoatom X) (hY : IsCoatom Y) (hKX : K ≤ X) (hKY : K ≤ Y) :
    ∃ Z, IsCoatom Z ∧ K ≤ Z ∧ Z ≠ X ∧ Z ≠ Y := by
  have h : ∃ p, IsAtom p ∧ ¬ p ≤ X ∧ ¬ p ≤ Y := by
    by_cases hne : X = Y
    · obtain ⟨p, hp, -, h⟩ := exists_atom_of_lt hX.lt_top
      exact ⟨p, hp, h, hne ▸ h⟩
    · have := inf_eq_of_corank_two hr hX hY hne hKX hKY
      rw [← not_covering_iff, ← indecomposable_inf_iff hX hY hne (this ▸ hr), this]
      exact hK
  obtain ⟨p, hp, hpX, hpY⟩ := h
  exact ⟨K ⊔ p, isCoatom_sup_atom hp hr fun h => hpX (h.trans hKX), le_sup_left,
    fun h => hpX (h ▸ le_sup_right), fun h => hpY (h ▸ le_sup_right)⟩

/-- A flat of corank two below three different coatoms is indecomposable. -/
theorem indecomposable_of_three (hr : rk K + 2 = rk (⊤ : L)) (hX : IsCoatom X) (hY : IsCoatom Y)
    (hZ : IsCoatom Z) (hKX : K ≤ X) (hKY : K ≤ Y) (hKZ : K ≤ Z) (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) : Indecomposable K := by
  intro h
  obtain ⟨A, B, -, -, -, -, -, h'⟩ := h.exists_coatoms hr
  rcases h' X hX hKX with rfl | rfl <;> rcases h' Y hY hKY with rfl | rfl <;>
    rcases h' Z hZ hKZ with rfl | rfl <;> simp_all

/-- Two coatoms above the two parts of a separation intersect in a flat of corank two. -/
theorem corank_two_of_separation {A B : L} (hA : F ≤ A) (hB : F ≤ B) (hc : Covering A B)
    (hr : rk A + rk B ≤ rk (⊤ : L) + rk F) (hX : IsCoatom X) (hY : IsCoatom Y) (hne : X ≠ Y)
    (hFX : F ≤ X) (hFY : F ≤ Y) (hAX : A ≤ X) (hBY : B ≤ Y) :
    rk (X ⊓ Y) + 2 = rk (⊤ : L) := by
  have eX : A ⊔ X ⊓ B = X := by
    conv_rhs => rw [hc.eq_sup_inf X, inf_eq_right.2 hAX]
  have eY : B ⊔ Y ⊓ A = Y := by
    conv_rhs => rw [hc.symm.eq_sup_inf Y, inf_eq_right.2 hBY]
  have h₁ := rk_sup_le hA (le_inf hFX hB : F ≤ X ⊓ B)
  have h₂ := rk_sup_le hB (le_inf hFY hA : F ≤ Y ⊓ A)
  have h₃ := rk_add_rk_le_of_separation hc hr (inf_le_right : Y ⊓ A ≤ A)
    (inf_le_right : X ⊓ B ≤ B)
  have h₄ : rk (Y ⊓ A ⊔ X ⊓ B) ≤ rk (X ⊓ Y) :=
    rk_le (sup_le (le_inf (inf_le_right.trans hAX) inf_le_left)
      (le_inf inf_le_left (inf_le_right.trans hBY)))
  rw [eX] at h₁
  rw [eY] at h₂
  have h₅ := rk_lt (inf_lt_left.2 fun h => hne (coatom_eq_of_le hX hY h))
  have := isCoatom_iff_rk.1 hX
  have := isCoatom_iff_rk.1 hY
  omega

/-- If the intersection of two different coatoms is decomposable, it has corank two and the
coatoms cover the lattice. -/
theorem corank_two_of_decomposable (hX : IsCoatom X) (hY : IsCoatom Y) (hne : X ≠ Y)
    (h : Decomposable (X ⊓ Y)) : rk (X ⊓ Y) + 2 = rk (⊤ : L) ∧ Covering X Y := by
  have hcov : Covering X Y := by
    by_contra hc
    exact (indecomposable_of_isCoatom hX).inf (indecomposable_of_isCoatom hY) hc h
  refine ⟨?_, hcov⟩
  obtain ⟨A, B, hA, hB, hc, hr⟩ := h
  wlog hAX : A ≤ X generalizing A B
  · exact this B A hB hA hc.symm (by omega) (((indecomposable_of_isCoatom hX).le_or_le hA.le hB.le
      hc hr inf_le_left).resolve_left hAX)
  have hBY : B ≤ Y := ((indecomposable_of_isCoatom hY).le_or_le hA.le hB.le hc hr
    inf_le_right).resolve_left fun h => hA.not_ge (le_inf hAX h)
  exact corank_two_of_separation hA.le hB.le hc hr hX hY hne inf_le_left inf_le_right hAX hBY

/-! ### Chains, diamonds and complements -/

/-- **The chain property**: between two indecomposable flats `T < S` there is an indecomposable
flat that is covered by `S`. -/
theorem exists_indecomposable_covBy (hS : Indecomposable S) (hT : Indecomposable T) (h : T < S) :
    ∃ U, T ≤ U ∧ U ⋖ S ∧ Indecomposable U := by
  by_cases hS' : S = ⊤
  · subst hS'
    obtain ⟨H, hH, hTH⟩ := exists_coatom_ge h.ne
    exact ⟨H, hTH, covBy_top_iff.2 hH, indecomposable_of_isCoatom hH⟩
  have hne : ({H : L | IsCoatom H ∧ T ≤ H ∧ ¬ S ≤ H ∧ ¬ Covering S H}).Nonempty := by
    obtain ⟨C, hTC, hC, -, hr⟩ := exists_modular_complement h.le
    have hTC' : T < C := hTC.lt_of_ne fun h' => by
      rw [← h', sup_eq_right.2 h.le] at hC
      exact hS' hC
    have hc : ¬ Covering S C := fun hc => hT ⟨S, C, h, hTC', hc, by omega⟩
    obtain ⟨p, hp, hpS, hpC⟩ := not_covering_iff.1 hc
    obtain ⟨H, hH, hCH, hpH⟩ := exists_coatom_not_le hp hpC
    exact ⟨H, hH, hTC.trans hCH, fun h' => hH.1 (top_unique (hC ▸ sup_le hCH h')),
      not_covering_iff.2 ⟨p, hp, hpS, hpH⟩⟩
  obtain ⟨H, ⟨hH, hTH, hSH, hcH⟩, hmax⟩ :=
    Set.exists_max_image _ (fun H => rk (S ⊓ H)) (Set.toFinite _) hne
  refine ⟨S ⊓ H, le_inf h.le hTH, ?_, hS.inf (indecomposable_of_isCoatom hH) hcH⟩
  have hlt : S ⊓ H < S := inf_lt_left.2 hSH
  refine covBy_of_rk_le hlt ?_
  by_contra! hr
  obtain ⟨p, hp, hpS, hpH⟩ := exists_atom_of_lt hlt
  have hrp := rk_sup_atom hp hpH
  obtain ⟨H', hH', hUH, hSH'⟩ := exists_coatom_not_le_of_not_le (y := S) (x := S ⊓ H ⊔ p)
    fun h' => by have := rk_le h'; omega
  have hcH' : ¬ Covering S H' := fun hc => by
    have hHH : H ≤ H' := by
      by_contra h'
      obtain ⟨q, hq, hqH, hqH'⟩ := exists_isAtom_le_not_le h'
      exact hqH' ((le_inf ((hc q hq).resolve_right hqH') hqH).trans (le_sup_left.trans hUH))
    have := coatom_eq_of_le hH hH' hHH
    subst this
    exact hpH (le_inf hpS (le_sup_right.trans hUH))
  have := hmax H' ⟨hH', (le_inf h.le hTH).trans (le_sup_left.trans hUH), hSH', hcH'⟩
  have := rk_le (le_inf (sup_le hlt.le hpS) hUH : S ⊓ H ⊔ p ≤ S ⊓ H')
  omega

/-- Let `C` be a modular complement of `S` above `T`. If `T ≤ U ⋖ S`, then `U ⊔ C` is a coatom that
intersects `S` in `U`. -/
theorem isCoatom_sup_complement {C : L} (hTC : T ≤ C) (hC : C ⊔ S = ⊤)
    (hr : rk C + rk S = rk (⊤ : L) + rk T) (hTU : T ≤ U) (hU : U ⋖ S) :
    IsCoatom (U ⊔ C) ∧ S ⊓ (U ⊔ C) = U := by
  have h₁ := rk_sup_le hTU hTC
  have h₂ := rk_of_covBy hU
  have h₃ : ¬ S ≤ U ⊔ C := fun h => by
    have : U ⊔ C = ⊤ := top_unique (hC ▸ sup_le le_sup_right h)
    rw [this] at h₁
    omega
  have h₄ := rk_sup_of_covBy_left hU (le_sup_left : U ≤ U ⊔ C) h₃
  have h₅ : S ⊔ (U ⊔ C) = ⊤ := top_unique (hC ▸ sup_le (le_sup_right.trans le_sup_right)
    le_sup_left)
  rw [h₅] at h₄
  exact ⟨isCoatom_iff_rk.2 h₄.symm, inf_eq_of_not_le hU.le h₂.le le_sup_left h₃⟩

/-- **The diamond property**: between two indecomposable flats whose ranks differ by two there are
two different indecomposable flats. -/
theorem exists_two_indecomposable (hS : Indecomposable S) (hT : Indecomposable T) (h : T ≤ S)
    (hr : rk S = rk T + 2) : ∃ U V, T ⋖ U ∧ U ⋖ S ∧ T ⋖ V ∧ V ⋖ S ∧ U ≠ V ∧
      Indecomposable U ∧ Indecomposable V := by
  have hTS : T < S := h.lt_of_ne fun h' => by rw [h'] at hr; omega
  have key : ∀ {W}, T ≤ W → rk W = rk T + 1 → W ≤ S → T ⋖ W ∧ W ⋖ S := fun h₁ h₂ h₃ =>
    ⟨covBy_iff_rk.2 ⟨h₁, h₂⟩, covBy_iff_rk.2 ⟨h₃, by omega⟩⟩
  obtain ⟨U, hTU, hUS, hU⟩ := exists_indecomposable_covBy hS hT hTS
  have hrU := rk_of_covBy hUS
  have hTU' := (key hTU (by omega) hUS.le).1
  by_cases hS' : S = ⊤
  · subst hS'
    obtain ⟨V, hV, hTV, hVU, -⟩ := hT.exists_third hr.symm (covBy_top_iff.1 hUS)
      (covBy_top_iff.1 hUS) hTU hTU
    have := isCoatom_iff_rk.1 hV
    have := key hTV (by omega) le_top
    exact ⟨U, V, hTU', hUS, this.1, this.2, hVU.symm, hU, indecomposable_of_isCoatom hV⟩
  obtain ⟨p, hp, hpS, hpU⟩ := exists_atom_of_lt hUS.lt
  have hWS : T ⊔ p ≤ S := sup_le h hpS
  have hrW := rk_sup_atom hp fun h' => hpU (h'.trans hTU)
  obtain ⟨hTW, hWS'⟩ := key le_sup_left hrW hWS
  by_cases hW : Indecomposable (T ⊔ p)
  · exact ⟨U, T ⊔ p, hTU', hUS, hTW, hWS', fun h' => hpU (h' ▸ le_sup_right), hU, hW⟩
  obtain ⟨C, hTC, hC, -, hrC⟩ := exists_modular_complement h
  obtain ⟨hH₁, hSH₁⟩ := isCoatom_sup_complement hTC hC hrC hTU hUS
  obtain ⟨hH₂, hSH₂⟩ := isCoatom_sup_complement hTC hC hrC hTW.le hWS'
  have hc₂ : Covering S (T ⊔ p ⊔ C) := by
    by_contra hc
    exact hW (hSH₂ ▸ hS.inf (indecomposable_of_isCoatom hH₂) hc)
  have r₁ := isCoatom_iff_rk.1 hH₁
  have r₂ := isCoatom_iff_rk.1 hH₂
  have rS := rk_lt_top hS'
  have hc₃ : ¬ Covering U (T ⊔ p ⊔ C) := fun hc => hT ⟨U, _, hTU'.lt,
    hTW.lt.trans_le le_sup_left, hc, by have := rk_of_covBy hTU'; omega⟩
  have hc₁ : ¬ Covering S (U ⊔ C) := fun hc => hU ⟨S, _, hUS.lt,
    le_sup_left.lt_of_ne fun h' => by rw [← h'] at r₁; omega, hc.symm.symm, by omega⟩
  obtain ⟨b, hb, hbU, hbH⟩ := not_covering_iff.1 hc₃
  obtain ⟨c, hc, hcS, hcH⟩ := not_covering_iff.1 hc₁
  have hbS := (hc₂ b hb).resolve_right hbH
  have hrV := rk_sup_atom hb fun h' => hbU (h'.trans hTU)
  obtain ⟨hTV, hVS⟩ := key le_sup_left hrV (sup_le h hbS)
  obtain ⟨hH, hSH⟩ := isCoatom_sup_complement hTC hC hrC hTV.le hVS
  have hne : T ⊔ b ⊔ C ≠ T ⊔ p ⊔ C := fun h' => hbH (h' ▸ le_sup_right.trans le_sup_left)
  have hinf := inf_eq_of_corank_two (K := C) (by omega) hH hH₂ hne le_sup_right le_sup_right
  refine ⟨U, T ⊔ b, hTU', hUS, hTV, hVS, fun h' => hbU (h' ▸ le_sup_right), hU, ?_⟩
  rw [← hSH]
  refine hS.inf (indecomposable_of_isCoatom hH) (not_covering_iff.2 ⟨c, hc, hcS, fun h' => ?_⟩)
  exact hcH ((le_inf h' ((hc₂ c hc).resolve_left hcS)).trans (hinf.le.trans le_sup_right))

/-- Let `T ≤ S` be indecomposable. If `S` is not below `U ≥ T`, there is an indecomposable flat
below `S` that covers `T` and is not below `U`. -/
theorem exists_indecomposable_covBy_not_le (hS : Indecomposable S) (hT : Indecomposable T)
    (h : T ≤ S) (hTU : T ≤ U) (hSU : ¬ S ≤ U) :
    ∃ W, T ⋖ W ∧ W ≤ S ∧ Indecomposable W ∧ ¬ W ≤ U := by
  induction S using (wellFounded_lt (α := L)).induction with
  | _ S ih =>
    have hTS : T < S := h.lt_of_ne fun h' => hSU (h' ▸ hTU)
    obtain ⟨S₁, hTS₁, hS₁, hi₁⟩ := exists_indecomposable_covBy hS hT hTS
    by_cases hU₁ : S₁ ≤ U
    · rcases hTS₁.eq_or_lt with rfl | hTS₁
      · exact ⟨S, hS₁, le_rfl, hS, hSU⟩
      obtain ⟨S₂, hTS₂, hS₂, hi₂⟩ := exists_indecomposable_covBy hi₁ hT hTS₁
      obtain ⟨A, B, hA, hAS, hB, hBS, hne, hiA, hiB⟩ := exists_two_indecomposable hS hi₂
        (hS₂.le.trans hS₁.le) (by rw [rk_of_covBy hS₁, rk_of_covBy hS₂])
      by_cases hAU : A ≤ U
      · have hBU : ¬ B ≤ U := fun hBU => hSU <| by
          have : A ⊔ B = S := (hAS.eq_or_eq le_sup_left (sup_le hAS.le hBS.le)).resolve_left
            fun h' => hne (hA.eq_or_eq hB.le (le_sup_right.trans_eq h') |>.resolve_left hB.ne').symm
          exact this ▸ sup_le hAU hBU
        obtain ⟨W, h₁, h₂, h₃⟩ := ih B hBS.lt hiB (hTS₂.trans hB.le) hBU
        exact ⟨W, h₁, h₂.trans hBS.le, h₃⟩
      · obtain ⟨W, h₁, h₂, h₃⟩ := ih A hAS.lt hiA (hTS₂.trans hA.le) hAU
        exact ⟨W, h₁, h₂.trans hAS.le, h₃⟩
    · obtain ⟨W, h₁, h₂, h₃⟩ := ih S₁ hS₁.lt hi₁ hTS₁ hU₁
      exact ⟨W, h₁, h₂.trans hS₁.le, h₃⟩

/-- **The complement property**: let `T ≤ S` be indecomposable, and let `U ≥ T` be a flat with
`S ⊔ U = ⊤`. Then there is an indecomposable flat `R` between `T` and `S` with `R ⊔ U = ⊤` and
`rk R + rk U = rk ⊤ + rk T`. -/
theorem exists_indecomposable_complement (hS : Indecomposable S) (hT : Indecomposable T)
    (h : T ≤ S) (hTU : T ≤ U) (hSU : S ⊔ U = ⊤) :
    ∃ R, Indecomposable R ∧ T ≤ R ∧ R ≤ S ∧ R ⊔ U = ⊤ ∧ rk R + rk U = rk (⊤ : L) + rk T := by
  induction U using (wellFounded_gt (α := L)).induction generalizing T with
  | _ U ih =>
    by_cases hU : U = ⊤
    · subst hU
      exact ⟨T, hT, le_rfl, h, by simp, by omega⟩
    obtain ⟨W, hTW, hWS, hW, hWU⟩ := exists_indecomposable_covBy_not_le hS hT h hTU
      fun h' => hU (by rwa [sup_eq_right.2 h'] at hSU)
    have h₁ := rk_sup_of_covBy_left hTW hTU hWU
    have h₂ := rk_of_covBy hTW
    obtain ⟨R, hR, hWR, hRS, hRU, hr⟩ := ih (W ⊔ U) (right_lt_sup.2 hWU) hW hWS le_sup_left
      (top_unique (hSU ▸ sup_le_sup_left le_sup_right S))
    refine ⟨R, hR, hTW.le.trans hWR, hRS, ?_, by omega⟩
    rwa [← sup_assoc, sup_eq_left.2 hWR] at hRU

/-! ### Indecomposable flats of corank three -/

section CorankThree

variable (hP : Indecomposable P) (hrP : rk P + 3 = rk (⊤ : L)) (hD : Decomposable D)
  (hrD : rk D + 2 = rk (⊤ : L)) (hPD : P ≤ D) (hX : IsCoatom X) (hY : IsCoatom Y) (hne : X ≠ Y)
  (hDX : D ≤ X) (hDY : D ≤ Y)

include hrD hD hX hY hne hDX hDY in
/-- The coatoms above a decomposable flat of corank two. -/
theorem Decomposable.eq_or_eq (hZ : IsCoatom Z) (hDZ : D ≤ Z) : Z = X ∨ Z = Y := by
  by_contra! h
  exact indecomposable_of_three hrD hX hY hZ hDX hDY hDZ hne h.1.symm h.2.symm hD

include hrP hrD hD hX hY hne hDX hDY hPD in
/-- Every flat of corank two above `P` lies below one of the two coatoms above `D`. -/
theorem le_or_le_of_corank_three (hPK : P ≤ K) (hrK : rk K + 2 = rk (⊤ : L)) :
    K ≤ X ∨ K ≤ Y := by
  by_cases h : K = D
  · exact .inl (h ▸ hDX)
  have := rk_sup_of_covBy (covBy_iff_rk.2 ⟨hPK, by omega⟩ : P ⋖ K)
    (covBy_iff_rk.2 ⟨hPD, by omega⟩ : P ⋖ D) h
  rcases hD.eq_or_eq hrD hX hY hne hDX hDY (isCoatom_iff_rk.2 (by omega : rk (K ⊔ D) + 1 = _))
    le_sup_right with h' | h'
  exacts [.inl (h' ▸ le_sup_left), .inr (h' ▸ le_sup_left)]

include hP hrP hrD hD hX hY hne hDX hDY hPD in
/-- Let `P` be an indecomposable flat of corank three below a decomposable flat of corank two. A
third coatom above `P` intersects the two coatoms above `D` in indecomposable flats of corank
two, and these are the only flats of corank two between them. -/
theorem corank_three_inf (hZ : IsCoatom Z) (hPZ : P ≤ Z) (hZX : Z ≠ X) (hZY : Z ≠ Y) :
    (Indecomposable (Z ⊓ X) ∧ rk (Z ⊓ X) + 2 = rk (⊤ : L)) ∧
      (Indecomposable (Z ⊓ Y) ∧ rk (Z ⊓ Y) + 2 = rk (⊤ : L)) ∧
      ∀ K, P ≤ K → rk K + 2 = rk (⊤ : L) → K ≤ Z → K = Z ⊓ X ∨ K = Z ⊓ Y := by
  have rZ := isCoatom_iff_rk.1 hZ
  have key : ∀ K, P ≤ K → rk K + 2 = rk (⊤ : L) → K ≤ Z → K = Z ⊓ X ∨ K = Z ⊓ Y := by
    intro K hPK hrK hKZ
    refine (le_or_le_of_corank_three hrP hD hrD hPD hX hY hne hDX hDY hPK hrK).imp
      (fun h => ?_) fun h => ?_
    exacts [(inf_eq_of_corank_two hrK hZ hX hZX hKZ h).symm,
      (inf_eq_of_corank_two hrK hZ hY hZY hKZ h).symm]
  obtain ⟨U, V, hPU, hUZ, hPV, hVZ, hUV, hU, hV⟩ := exists_two_indecomposable
    (indecomposable_of_isCoatom hZ) hP hPZ (by omega)
  have r₁ := rk_of_covBy hUZ
  have r₂ := rk_of_covBy hVZ
  have h₁ : rk U + 2 = rk (⊤ : L) := by omega
  have h₂ : rk V + 2 = rk (⊤ : L) := by omega
  have k₁ := key U hPU.le h₁ hUZ.le
  have k₂ := key V hPV.le h₂ hVZ.le
  rcases k₁ with rfl | rfl <;> rcases k₂ with rfl | rfl
  · exact absurd rfl hUV
  · exact ⟨⟨hU, h₁⟩, ⟨hV, h₂⟩, key⟩
  · exact ⟨⟨hV, h₂⟩, ⟨hU, h₁⟩, key⟩
  · exact absurd rfl hUV

include hP hrP hrD hD hPD in
/-- **Uniqueness of the decomposable flat**: a flat of corank two above an indecomposable flat `P`
of corank three is indecomposable, if it is different from one decomposable flat of corank two
above `P`. -/
theorem indecomposable_of_corank_three (hPK : P ≤ K) (hrK : rk K + 2 = rk (⊤ : L))
    (h : K ≠ D) : Indecomposable K := by
  intro hK
  obtain ⟨X, Y, hX, hY, hne, hXY, -, -⟩ := hD.exists_coatoms hrD
  obtain ⟨A, B, hA, hB, hAB, hABK, -, -⟩ := hK.exists_coatoms hrK
  have hDX : D ≤ X := hXY ▸ inf_le_left
  have hDY : D ≤ Y := hXY ▸ inf_le_right
  have key : ∀ Z, IsCoatom Z → K ≤ Z → Z = X ∨ Z = Y := by
    intro Z hZ hKZ
    by_contra! h'
    obtain ⟨h₁, h₂, h₃⟩ := corank_three_inf hP hrP hD hrD hPD hX hY hne hDX hDY hZ
      (hPK.trans hKZ) h'.1 h'.2
    rcases h₃ K hPK hrK hKZ with h₄ | h₄
    · exact h₁.1 (h₄ ▸ hK)
    · exact h₂.1 (h₄ ▸ hK)
  rcases key A hA (hABK ▸ inf_le_left) with rfl | rfl <;>
    rcases key B hB (hABK ▸ inf_le_right) with rfl | rfl
  · exact hAB rfl
  · exact h (hABK.symm.trans hXY)
  · exact h (hABK.symm.trans (inf_comm _ _ |>.trans hXY))
  · exact hAB rfl

end CorankThree

/-- **Flats of corank three below a decomposable flat of corank two**: if `S < D` is
indecomposable, there is an indecomposable flat of corank three between `S` and `D`. -/
theorem exists_indecomposable_corank_three (hD : Decomposable D) (hrD : rk D + 2 = rk (⊤ : L))
    (hS : Indecomposable S) (hSD : S < D) :
    ∃ P, Indecomposable P ∧ S ≤ P ∧ P < D ∧ rk P + 3 = rk (⊤ : L) := by
  obtain ⟨P, ⟨hP, hSP, hPD⟩, hmax⟩ := Set.exists_max_image
    {P : L | Indecomposable P ∧ S ≤ P ∧ P < D} rk (Set.toFinite _) ⟨S, hS, le_rfl, hSD⟩
  have hrPD := rk_lt hPD
  refine ⟨P, hP, hSP, hPD, ?_⟩
  by_contra hr
  replace hr : rk P + 4 ≤ rk (⊤ : L) := by omega
  obtain ⟨X, Y, hX, hY, hne, hXY, hcXY, hall⟩ := hD.exists_coatoms hrD
  have rX := isCoatom_iff_rk.1 hX
  have rY := isCoatom_iff_rk.1 hY
  -- `D` is the only decomposable flat of corank two between `P` and one of the coatoms
  have step : ∀ {X Y : L}, IsCoatom X → IsCoatom Y → X ≠ Y → X ⊓ Y = D → ∀ K, Decomposable K →
      rk K + 2 = rk (⊤ : L) → P ≤ K → K ≤ X → K = D := by
    intro X Y hX hY hne hXY K hK hrK hPK hKX
    by_contra hKD
    have hKY : ¬ K ≤ Y := fun h => hKD (eq_of_rk_le (hXY ▸ le_inf hKX h) (by omega))
    have hYK : Y ⊔ K = ⊤ := hY.2 _ (left_lt_sup.2 hKY)
    obtain ⟨U, hU, hPU, hUY, hUK, hrU⟩ := exists_indecomposable_complement
      (indecomposable_of_isCoatom hY) hP (hPD.le.trans (hXY ▸ inf_le_right)) hPK hYK
    obtain ⟨V, W, hPV, hVU, hPW, hWU, hVW, hV, hW⟩ := exists_two_indecomposable hU hP hPU
      (by omega)
    have hcoat : ∀ {V}, P ⋖ V → V ⋖ U → IsCoatom (V ⊔ K) := by
      intro V hPV hVU
      have hVK : ¬ V ≤ K := fun h => by
        have := rk_sup_le hVU.le h
        rw [hUK] at this
        have := rk_of_covBy hVU
        omega
      have := rk_sup_of_covBy_left hPV hPK hVK
      exact isCoatom_iff_rk.2 (by omega)
    have hVX : ∀ {V}, P ⋖ V → V ⋖ U → Indecomposable V → V ⊔ K ≠ X := by
      intro V hPV hVU hV h
      have hVD : V ≤ D := hXY ▸ le_inf (h ▸ le_sup_left) (hVU.le.trans hUY)
      have r₁ := rk_of_covBy hPV
      have := hmax V ⟨hV, hSP.trans hPV.le, hVD.lt_of_ne fun h => by rw [h] at r₁; omega⟩
      omega
    refine indecomposable_of_three hrK hX (hcoat hPV hVU) (hcoat hPW hWU) hKX le_sup_right
      le_sup_right (hVX hPV hVU hV).symm (hVX hPW hWU hW).symm (fun h => ?_) hK
    have : U ≤ V ⊔ K := by
      have h' : V ⊔ W = U := (hVU.eq_or_eq le_sup_left (sup_le hVU.le hWU.le)).resolve_left
        fun h' => hVW (hPV.eq_or_eq hPW.le (le_sup_right.trans_eq h') |>.resolve_left hPW.ne').symm
      exact h' ▸ sup_le le_sup_left (le_sup_left.trans h.ge)
    exact (hcoat hPV hVU).1 (top_unique (hUK ▸ sup_le this le_sup_right))
  obtain ⟨p, hp, hpD, hpP⟩ := exists_atom_of_lt hPD
  have rp := rk_sup_atom hp hpP
  have hpD' : P ⊔ p < D := (sup_le hPD.le hpD).lt_of_ne fun h => by rw [h] at rp; omega
  have hPp : Decomposable (P ⊔ p) := by
    by_contra h
    have := hmax (P ⊔ p) ⟨h, hSP.trans le_sup_left, hpD'⟩
    omega
  obtain ⟨A, B, hA, hB, hc, hAB⟩ := hPp
  -- a coatom above one part of the separation contains the other coatom above `D`
  have step₂ : ∀ {X Y A B : L}, IsCoatom X → IsCoatom Y → X ≠ Y → X ⊓ Y = D →
      (∀ H, IsCoatom H → D ≤ H → H = X ∨ H = Y) → P ⊔ p < A → P ⊔ p < B → Covering A B →
      rk A + rk B ≤ rk (⊤ : L) + rk (P ⊔ p) → A ≤ X → Y ≤ B := by
    intro X Y A B hX hY hne hXY hall hA hB hc hAB hAX
    by_contra hYB
    obtain ⟨H, hH, hBH, hYH⟩ := exists_coatom_not_le_of_not_le hYB
    have hXH : X ≠ H := fun h => hX.1 (top_unique (hc.sup_eq_top ▸ sup_le hAX (h ▸ hBH)))
    have hr₂ := corank_two_of_separation hA.le hB.le hc hAB hX hH hXH (hA.le.trans hAX)
      (hB.le.trans hBH) hAX hBH
    have hdec : Decomposable (X ⊓ H) := by
      by_contra h
      exact (indecomposable_inf_iff hX hH hXH hr₂).1 h (hc.mono hAX hBH)
    have := step hX hY hne hXY _ hdec hr₂ (le_sup_left.trans (le_inf (hA.le.trans hAX)
      (hB.le.trans hBH))) inf_le_left
    rcases hall H hH (this ▸ inf_le_right) with rfl | rfl
    exacts [hXH rfl, hYH le_rfl]
  have hDX : D ≤ X := hXY ▸ inf_le_left
  have hall' := fun H hH h => (hall H hH h).symm
  have hYX : Y ⊓ X = D := inf_comm Y X |>.trans hXY
  have fin : ∀ {A B : L}, P ⊔ p < A → P ⊔ p < B → Covering A B →
      rk A + rk B ≤ rk (⊤ : L) + rk (P ⊔ p) → A ≤ X → False := by
    intro A B hA hB hc hAB hAX
    have h₁ := step₂ hX hY hne hXY hall hA hB hc hAB hAX
    have hB' : B ≤ Y := by
      have : B ≠ ⊤ := fun h => by
        rw [h] at hAB
        have := rk_lt hA
        omega
      exact (hY.le_iff.1 h₁).resolve_left this |>.le
    have h₂ := step₂ hY hX hne.symm hYX hall' hB hA hc.symm (by omega) hB'
    have := rk_le h₁
    have := rk_le h₂
    omega
  rcases (indecomposable_of_isCoatom hX).le_or_le hA.le hB.le hc hAB (hpD'.le.trans hDX) with h | h
  · exact fin hA hB hc hAB h
  · exact fin hB hA hc.symm (by omega) h

end TopComb.TutteHomotopy
