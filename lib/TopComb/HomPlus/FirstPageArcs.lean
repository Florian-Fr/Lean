module

public import TopComb.HomPlus.ArcReduction

/-!
# The first page of the spectral sequence of `Hom₊(C_m, K_n)` and arc pictures

Let `X` be the complex of the cells of `Hom₊(C_m, K_n)` with proper support. The rows of the first
page of the spectral sequence of the filtration of `X` by the support are the complexes of functions
on the arc pictures.

* `JoinComplex.arcFirstClass`: the class in `E₁^{p,q}` of the cochain `∑ σ_V^S(c(S, V))` for a
  function `c` on the arc pictures of degree `(p, q)`.
* `JoinComplex.arcFirstPageEquiv`: this is an isomorphism from the functions on the arc pictures
  with `p + 1` vertices and `t` arcs, `t (n - 2) = q`, onto `E₁^{p,q}`.
* `JoinComplex.d_arcFirstClass`: the differential `d₁` corresponds to the coboundary `arcD`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.3.2, pp. 356–357,
  and Subsection 20.6.2, pp. 370–371.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb.JoinComplex

universe u

section General

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {R : Type u} [CommRing R]
  {L : JoinComplex V W} {M : ModuleCat.{u} R} {p q N : ℕ}

omit [LinearOrder V] [LinearOrder W] in
theorem valueAt_sub (x y : L.Cell N → M) : valueAt (x - y) = valueAt x - valueAt y := by
  funext η
  rw [Pi.sub_apply]
  unfold valueAt
  split_ifs
  · rfl
  · rw [sub_zero]

/-- The condition for a cochain to represent an element of `E₁^{p,q}`. -/
theorem mem_natZ_one_iff {x : L.Cell N → M} :
    x ∈ CochainFiltration.natZ (suppFiltration R L M) 1 p N ↔
      (∀ η, #(supp η) ≤ p → valueAt x η = 0) ∧
        ∀ η, #(supp η) ≤ p + 1 → cellCob L (valueAt x) η = 0 := by
  refine CochainFiltration.mem_natZ.trans ?_
  rw [cochainComplex_d_apply]
  refine and_congr (mem_suppFiltration_iff.trans ?_) (mem_suppFiltration_iff.trans ?_)
  · simp only [Nat.cast_le]
  · rw [valueAt_coboundary]
    refine forall_congr' fun η => imp_congr_left ?_
    norm_cast

variable (R L M) in
/-- The class in `E₁^{p,q}` of a cochain `x ∈ F^p` with `d x ∈ F^{p+1}`. -/
abbrev firstClass (hN : (p : ℤ) + q = N) :
    CochainFiltration.natZ (suppFiltration R L M) 1 p N →ₗ[R]
      ((suppSS R L M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)) :=
  CochainFiltration.natClass suppFiltration_anti d_mem_suppFiltration zero_le_one hN

/-- A cochain represents zero in `E₁^{p,q}` if and only if its lowest part is a coboundary. -/
theorem firstClass_eq_zero_iff (hN : (p : ℤ) + q = N) (x : L.Cell N → M)
    (hx : x ∈ CochainFiltration.natZ (suppFiltration R L M) 1 p N) :
    firstClass R L M hN ⟨x, hx⟩ = 0 ↔
      LevelCohomologous L (p + 1) (level (p + 1) (valueAt x)) 0 := by
  have hx' := mem_natZ_one_iff.1 hx
  have hsub : ∀ y : L.Cell N → M, ((x - y : L.Cell N → M) ∈
      suppFiltration R L M ((p : ℤ) + 1) N ↔
        ∀ η, #(supp η) ≤ p + 1 → valueAt x η = valueAt y η) := by
    intro y
    refine mem_suppFiltration_iff.trans (forall_congr' fun η => imp_congr (by norm_cast) ?_)
    rw [← sub_eq_zero (a := valueAt x η)]
    refine Eq.congr_left ?_
    unfold valueAt
    split_ifs
    · rfl
    · rw [sub_zero]
  refine (CochainFiltration.natClass_eq_zero_iff _ _ _ _ _).trans ?_
  rcases N with _ | k
  · have h₀ : ∀ w, (cochainComplex R L M).d ((ComplexShape.up ℕ).prev 0) 0 w = 0 := fun w => by
      rw [(cochainComplex R L M).shape _ _ (by simp)]
      rfl
    constructor
    · rintro ⟨w, -, hw⟩
      rw [h₀] at hw
      refine ⟨0, hasLevel_zero, ?_⟩
      rw [map_zero, map_zero, add_zero]
      funext η
      by_cases h : #(supp η) = p + 1
      · rw [level_of_eq h, (hsub 0).1 hw η h.le]
        exact congrFun valueAt_zero η
      · exact level_of_ne h _
    · intro h
      obtain ⟨l, hl, hls, h₁⟩ := h.exists_sizePart (s := 0) (fun η hη => by
        by_cases h' : #(supp η) = p + 1
        · rw [level_of_eq h']
          exact valueAt_of_not _ fun h => hη h.2
        · exact level_of_ne h' _) fun _ _ => rfl
      have hl0 : l = 0 := by
        funext η
        by_cases hη : size η = 0
        · refine hl η fun h' => ?_
          have := card_supp_le_size η
          omega
        · exact hls η hη
      rw [hl0, map_zero, map_zero, add_zero] at h₁
      refine ⟨0, zero_mem _, ?_⟩
      rw [h₀]
      refine (hsub 0).2 fun η hη => ?_
      rw [show valueAt (0 : L.Cell 0 → M) η = 0 from congrFun valueAt_zero η]
      by_cases h : #(supp η) = p + 1
      · rw [← level_of_eq h (valueAt x), h₁]
        rfl
      · exact hx'.1 η (by omega)
  · rw [CochainComplex.prev_nat_succ]
    have hd : ∀ (w : L.Cell k → M) (y : L.Cell (k + 1) → M), y = coboundary R L M k w →
        ((x - y : L.Cell (k + 1) → M) ∈ suppFiltration R L M ((p : ℤ) + 1) (k + 1) ↔
          ∀ η, #(supp η) ≤ p + 1 → valueAt x η = cellCob L (valueAt w) η) := by
      rintro w _ rfl
      rw [← valueAt_coboundary]
      exact hsub _
    constructor
    · rintro ⟨w, hw, h⟩
      have hw' : ∀ η, #(supp η) ≤ p → valueAt w η = 0 := fun η hη =>
        mem_suppFiltration_iff.1 hw η (by omega)
      refine ⟨level (p + 1) (valueAt w), hasLevel_level_valueAt w, ?_⟩
      rw [zero_add, ← level_cellCob_of_lt fun η hη => hw' η (by omega)]
      funext η
      by_cases h' : #(supp η) = p + 1
      · rw [level_of_eq h', level_of_eq h']
        exact (hd w _ (cochainComplex_d_apply w)).1 h η h'.le
      · rw [level_of_ne h', level_of_ne h']
    · intro h
      obtain ⟨l, hl, hls, h₁⟩ := h.exists_sizePart (s := k + 1) (fun η hη => by
        by_cases h' : #(supp η) = p + 1
        · rw [level_of_eq h']
          exact valueAt_of_not _ fun h => hη h.2
        · exact level_of_ne h' _) fun _ _ => rfl
      have hv : valueAt (fun η : L.Cell k => l η.1) = l := valueAt_comp_val fun η hη => by
        by_cases h' : size η = k + 1
        · exact hl η fun h => hη ⟨h.1, h'⟩
        · exact hls η h'
      refine ⟨fun η : L.Cell k => l η.1, mem_suppFiltration_iff.2 fun η hη => ?_,
        (hd _ _ (cochainComplex_d_apply _)).2 fun η hη => ?_⟩
      · rw [hv]
        exact hl η fun h => by omega
      · rw [hv]
        by_cases h' : #(supp η) = p + 1
        · rw [← level_of_eq h' (valueAt x), h₁, zero_add, level_of_eq h']
        · rw [hx'.1 η (by omega)]
          by_cases hηL : η ∈ L
          · rw [cellCob_of_mem hηL, totalCob_apply]
            symm
            refine sum_eq_zero fun v _ => sum_eq_zero fun y _ => ?_
            rw [hl _ fun h => ?_, smul_zero]
            have := card_le_card (supp_eraseAt_subset η v y)
            omega
          · exact (cellCob_of_notMem hηL l).symm

end General

section Cycle

variable {m : ℕ} [NeZero m] {n : ℕ} {R : Type} [CommRing R] {M : ModuleCat.{0} R} {p q N : ℕ}
  {ω : Fin n}

variable (R M p q N ω) in
/-- The cochain `∑ σ_V^S(c(S, V))` for a function `c` on the arc pictures of degree `(p, q)`. -/
def arcCells : arcCochains n R M (fun _ : ArcPicture m => True) p q →ₗ[R]
    ((cycleProper m n).Cell N → M) where
  toFun c η := picSum M ω c.1 η.1
  map_add' c c' := funext fun η => congrFun (map_add (picSum M ω) c.1 c'.1) η.1
  map_smul' r c := funext fun η => congrFun (picSum_smul r c.1) η.1

theorem valueAt_arcCells (hn : 3 ≤ n) (hN : p + q = N)
    (c : arcCochains n R M (fun _ : ArcPicture m => True) p q) :
    valueAt (arcCells R M p q N ω c) = picSum M ω c.1 := by
  refine valueAt_comp_val fun η hη => ?_
  by_cases h : size η = N + 1
  · exact c.2.1.hasLevel η fun h' => hη ⟨h'.1, h⟩
  · exact c.2.1.size_eq (by omega) (by omega)

theorem arcCells_mem_natZ (hm : 3 ≤ m) (hn : 3 ≤ n) (hN : p + q = N)
    (c : arcCochains n R M (fun _ : ArcPicture m => True) p q) :
    arcCells R M p q N ω c ∈ CochainFiltration.natZ (suppFiltration R (cycleProper m n) M) 1 p
        N := by
  refine mem_natZ_one_iff.2 ?_
  rw [valueAt_arcCells hn hN]
  refine ⟨fun η hη => c.2.1.hasLevel η fun h => by omega, fun η hη => ?_⟩
  rw [cellCob_eq_level_add_level c.2.1.hasLevel, level_picSum_eq_zero (by omega) c.2.1, zero_add]
  exact level_of_ne (by omega) _

variable (R M p q N ω) in
/-- The class in `E₁^{p,q}` of the cochain `∑ σ_V^S(c(S, V))`. -/
def arcFirstClass (hm : 3 ≤ m) (hn : 3 ≤ n) (hN : p + q = N) :
    arcCochains n R M (fun _ : ArcPicture m => True) p q →ₗ[R]
      ((suppSS R (cycleProper m n) M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)) :=
  firstClass R (cycleProper m n) M (by exact_mod_cast hN) ∘ₗ
    (arcCells R M p q N ω).codRestrict _ (arcCells_mem_natZ hm hn hN)

theorem bijective_arcFirstClass (hm : 3 ≤ m) (hn : 3 ≤ n) (hN : p + q = N) :
    Function.Bijective (arcFirstClass (m := m) R M p q N ω hm hn hN) := by
  have hN' : (p : ℤ) + q = N := by exact_mod_cast hN
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    have h := (firstClass_eq_zero_iff hN' _ (arcCells_mem_natZ hm hn hN c)).1 hc
    rw [valueAt_arcCells hn hN, c.2.1.hasLevel.level_eq] at h
    exact Subtype.ext (eq_zero_of_levelCohomologous_picSum hm hn c.2.1 h)
  · intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := CochainFiltration.surjective_natClass suppFiltration_anti
      d_mem_suppFiltration zero_le_one hN' y
    change (cycleProper m n).Cell N → M at x
    have hx' := mem_natZ_one_iff.1 hx
    obtain ⟨c, hc, h⟩ := exists_levelCohomologous_picSum (q := q) hm hn ω (hasLevel_level_valueAt x)
      (fun η hη => by
        by_cases h' : #(supp η) = p + 1
        · rw [level_of_eq h']
          exact valueAt_of_not x fun h => hη (by omega)
        · exact level_of_ne h' _) (by
        rw [← level_cellCob_of_lt fun η hη => hx'.1 η (by omega)]
        funext η
        by_cases hη : #(supp η) = p + 1
        · rw [level_of_eq hη]
          exact hx'.2 η hη.le
        · exact level_of_ne hη _)
    let c' : arcCochains n R M (fun _ : ArcPicture m => True) p q :=
      ⟨c, hc, fun _ h => (h trivial).elim⟩
    refine ⟨c', Eq.symm (sub_eq_zero.1 ?_)⟩
    refine ((firstClass R (cycleProper m n) M hN').map_sub ⟨x, hx⟩
      ⟨_, arcCells_mem_natZ (ω := ω) hm hn hN c'⟩).symm.trans ?_
    refine (firstClass_eq_zero_iff hN' (x - arcCells R M p q N ω c') _).2 ?_
    have hsub : valueAt (x - arcCells R M p q N ω c') = valueAt x - picSum M ω c := by
      rw [← valueAt_arcCells (ω := ω) hn hN c', valueAt_sub]
    rw [hsub, map_sub, hc.hasLevel.level_eq]
    obtain ⟨l, hl, h⟩ := h
    exact ⟨l, hl, by rw [h, add_sub_cancel_left, zero_add]⟩

variable (R M p q N ω) in
/-- **The first page and arc pictures**: the functions on the arc pictures with `p + 1` vertices and
`t` arcs, where `t (n - 2) = q`, are the elements of `E₁^{p,q}`, for the complex of the cells of
`Hom₊(C_m, K_n)` with proper support. -/
def arcFirstPageEquiv (hm : 3 ≤ m) (hn : 3 ≤ n) (hN : p + q = N) :
    arcCochains n R M (fun _ : ArcPicture m => True) p q ≃ₗ[R]
      ((suppSS R (cycleProper m n) M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)) :=
  LinearEquiv.ofBijective _ (bijective_arcFirstClass (ω := ω) hm hn hN)

theorem arcFirstPageEquiv_apply (hm : 3 ≤ m) (hn : 3 ≤ n) (hN : p + q = N)
    (c : arcCochains n R M (fun _ : ArcPicture m => True) p q) :
    arcFirstPageEquiv R M p q N ω hm hn hN c = firstClass R (cycleProper m n) M
      (by exact_mod_cast hN) ⟨_, arcCells_mem_natZ (ω := ω) hm hn hN c⟩ := rfl

/-- **The first differential and arc pictures**: `d₁` corresponds to the coboundary on the functions
on the arc pictures. -/
theorem d_arcFirstPageEquiv (hm : 3 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n) (hN : p + q = N)
    (hN' : p + 1 + q = N + 1) (c : arcCochains n R M (fun _ : ArcPicture m => True) p q) :
    ((suppSS R (cycleProper m n) M).spectralSequence.page 1).d ((p : ℤ), (q : ℤ))
        (((p + 1 : ℕ) : ℤ), (q : ℤ)) (arcFirstPageEquiv R M p q N ω hm hn hN c) =
      arcFirstPageEquiv R M (p + 1) q (N + 1) ω hm hn hN'
        (arcCochainsD R M p q isUpClosed_true c) := by
  have h₀ : (p : ℤ) + q = N := by exact_mod_cast hN
  have h₁ : (p : ℤ) + 1 + q = (N + 1 : ℕ) := by exact_mod_cast hN'
  have h₂ : ((p + 1 : ℕ) : ℤ) + q = (N + 1 : ℕ) := by exact_mod_cast hN'
  refine (CochainFiltration.page_d_natClass suppFiltration_anti d_mem_suppFiltration zero_le_one
    h₀ h₁ ⟨_, arcCells_mem_natZ (ω := ω) hm hn hN c⟩).trans (sub_eq_zero.1 ?_)
  set c' := arcCochainsD R M p q isUpClosed_true c with hc'
  have hd := CochainFiltration.d_mem_natZ (arcCells_mem_natZ (ω := ω) hm hn hN c)
  refine ((firstClass R (cycleProper m n) M h₂).map_sub ⟨_, hd⟩
    ⟨_, arcCells_mem_natZ (ω := ω) hm hn hN' c'⟩).symm.trans ?_
  have key : ∀ (y : (cycleProper m n).Cell (N + 1) → M)
      (hy : y - arcCells R M (p + 1) q (N + 1) ω c' ∈
        CochainFiltration.natZ (suppFiltration R (cycleProper m n) M) 1 ((p + 1 : ℕ) : ℤ) (N + 1)),
      y = coboundary R (cycleProper m n) M N (arcCells R M p q N ω c) →
        firstClass R (cycleProper m n) M h₂ ⟨_, hy⟩ = 0 := by
    rintro _ hy rfl
    refine (firstClass_eq_zero_iff h₂ _ hy).2 ?_
    rw [valueAt_sub, valueAt_coboundary, valueAt_arcCells hn hN, valueAt_arcCells hn hN', map_sub,
      c'.2.1.hasLevel.level_eq]
    obtain ⟨l, hl, h⟩ := levelCohomologous_picSum_arcD (by omega) hn hω c.2.1
    exact ⟨l, hl, by rw [h, zero_add]; exact add_sub_cancel_left _ _⟩
  exact key _ _ (cochainComplex_d_apply _)

end Cycle

end TopComb.JoinComplex
