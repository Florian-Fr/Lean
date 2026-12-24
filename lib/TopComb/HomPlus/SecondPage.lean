module

public import TopComb.HomPlus.ArcComplex

/-!
# The second page of the spectral sequence of `Hom₊(C_m, K_n)`

Let `X` be the complex of the cells of `Hom₊(C_m, K_n)` with proper support. The entries `E₂^{p,q}`
of the spectral sequence of the filtration of `X` by the support are the cohomology groups of the
complex of arc pictures.

* `JoinComplex.secondEntry m n R M p q`: the entry `E₂^{p,q}` with coefficients in the `R`-module
  `M`.
* `JoinComplex.suppEntry R L M p q`: the entry `E₂^{p,q}` for a complex `L` of joins of simplices.
* `JoinComplex.secondClass`: the class of a cochain `x ∈ F^p` with `d x ∈ F^{p + 2}`.
* `JoinComplex.Represents`: the relation between classes and functions on the arc pictures.
* `JoinComplex.exists_arcCocycles_secondEntry`: there is a surjective linear map from the cocycles
  of degree `(p, q)` of the complex of arc pictures to `E₂^{p,q}`, and its kernel consists of the
  coboundaries.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsections 20.3.3 and 20.6.2,
  pp. 357 and 370–371.
-/

@[expose] public section

noncomputable section

open Finset ComplexShape

namespace TopComb.JoinComplex

universe u

/-! ### Cochains as functions on all cells -/

section Extend

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {R : Type u} [CommRing R]
  {M : ModuleCat.{u} R} {L : JoinComplex V W} {k n : ℕ} {f g : (V → Finset W) → M}

/-- The extension by zero of the coboundary of a cochain. -/
theorem valueAt_coboundary (x : L.Cell n → M) :
    valueAt (coboundary R L M n x) = cellCob L (valueAt x) := by
  funext η
  by_cases hη : η ∈ L
  · rw [cellCob_of_mem hη, totalCob_apply]
    by_cases h : size η = n + 1 + 1
    · rw [valueAt, dite_eq_left ⟨hη, h⟩, coboundary_apply]
    · rw [valueAt, dite_eq_right fun h' => h h'.2]
      symm
      refine sum_eq_zero fun v _ => sum_eq_zero fun w hw => ?_
      have := size_eraseAt hw
      rw [valueAt, dite_eq_right fun h' => h (by rw [← this, h'.2]), smul_zero]
  · rw [cellCob_of_notMem hη, valueAt, dite_eq_right fun h' => hη h'.1]

omit [LinearOrder V] [LinearOrder W] in
theorem valueAt_comp_val (hf : ∀ η, ¬ (η ∈ L ∧ size η = n + 1) → f η = 0) :
    valueAt (fun η : L.Cell n => f η.1) = f := by
  funext η
  by_cases h : η ∈ L ∧ size η = n + 1
  · exact dite_eq_left h
  · exact (dite_eq_right h).trans (hf η h).symm

omit [LinearOrder V] [LinearOrder W] in
theorem hasLevel_level_valueAt (x : L.Cell n → M) : HasLevel L k (level k (valueAt x)) :=
  hasLevel_level fun _ h => valueAt_of_not x fun h' => h h'.1

omit [LinearOrder V] [LinearOrder W] in
theorem valueAt_zero : valueAt (0 : L.Cell n → M) = 0 := by
  funext η
  rw [valueAt]
  split_ifs <;> rfl

/-- The lowest part of the coboundary. -/
theorem level_cellCob_of_lt (hf : ∀ η, #(supp η) < k → f η = 0) :
    level k (cellCob L f) = level k (cellCob L (level k f)) := by
  funext η
  by_cases h : #(supp η) = k
  swap
  · rw [level_of_ne h, level_of_ne h]
  rw [level_of_eq h, level_of_eq h]
  by_cases hη : η ∈ L
  swap
  · rw [cellCob_of_notMem hη, cellCob_of_notMem hη]
  rw [cellCob_of_mem hη, cellCob_of_mem hη, totalCob_apply, totalCob_apply]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  have := card_le_card (supp_eraseAt_subset η v w)
  by_cases h' : #(supp (eraseAt η v w)) = k
  · rw [level_of_eq h']
  · rw [level_of_ne h', hf _ (by omega)]

/-- The second part of the coboundary. -/
theorem level_succ_cellCob_of_lt (hf : ∀ η, #(supp η) < k → f η = 0) :
    level (k + 1) (cellCob L f) =
      level (k + 1) (cellCob L (level k f)) + level (k + 1) (cellCob L (level (k + 1) f)) := by
  rw [← map_add, ← map_add]
  funext η
  by_cases h : #(supp η) = k + 1
  swap
  · rw [level_of_ne h, level_of_ne h]
  rw [level_of_eq h, level_of_eq h]
  by_cases hη : η ∈ L
  swap
  · rw [cellCob_of_notMem hη, cellCob_of_notMem hη]
  rw [cellCob_of_mem hη, cellCob_of_mem hη, totalCob_apply, totalCob_apply]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  have := card_le_card (supp_eraseAt_subset η v w)
  rw [Pi.add_apply]
  by_cases h₁ : #(supp (eraseAt η v w)) = k
  · rw [level_of_eq h₁, level_of_ne (by omega), add_zero]
  by_cases h₂ : #(supp (eraseAt η v w)) = k + 1
  · rw [level_of_ne h₁, level_of_eq h₂, zero_add]
  · rw [level_of_ne h₁, level_of_ne h₂, hf _ (by omega), zero_add]

theorem cellCob_smul (r : R) (f : (V → Finset W) → M) : cellCob L (r • f) = r • cellCob L f := by
  funext η
  rw [Pi.smul_apply]
  by_cases hη : η ∈ L
  · rw [cellCob_of_mem hη, cellCob_of_mem hη, totalCob_apply, totalCob_apply, smul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [smul_sum]
    exact sum_congr rfl fun w _ => smul_comm _ _ _
  · rw [cellCob_of_notMem hη, cellCob_of_notMem hη, smul_zero]

omit [LinearOrder V] [LinearOrder W] in
theorem level_smul (r : R) (f : (V → Finset W) → M) : level k (r • f) = r • level k f := by
  funext η
  rw [Pi.smul_apply]
  by_cases h : #(supp η) = k
  · rw [level_of_eq h, level_of_eq h, Pi.smul_apply]
  · rw [level_of_ne h, level_of_ne h, smul_zero]

theorem LevelCohomologous.smul (r : R) (h : LevelCohomologous L k f g) :
    LevelCohomologous L k (r • f) (r • g) := by
  obtain ⟨l, hl, h⟩ := h
  refine ⟨r • l, fun η hη => by rw [Pi.smul_apply, hl η hη, smul_zero], ?_⟩
  rw [h, smul_add, cellCob_smul, level_smul]

/-- A relation of functions of one size, with a function of the size below. -/
theorem LevelCohomologous.exists_sizePart {s : ℕ} (h : LevelCohomologous L k f g)
    (hf : ∀ η, size η ≠ s + 1 → f η = 0) (hg : ∀ η, size η ≠ s + 1 → g η = 0) :
    ∃ l, HasLevel L k l ∧ (∀ η, size η ≠ s → l η = 0) ∧ f = g + level k (cellCob L l) := by
  obtain ⟨l, hl, h⟩ := h
  refine ⟨sizePart s l, hl.sizePart s, fun η hη => sizePart_of_ne hη l, ?_⟩
  rw [← sizePart_cellCob, ← sizePart_level, ← sizePart_eq_self hf, h, map_add, sizePart_eq_self hg]

theorem mem_suppFiltration_iff {p : ℤ} {x : L.Cell n → M} :
    x ∈ suppFiltration R L M p n ↔ ∀ η, (#(supp η) : ℤ) ≤ p → valueAt x η = 0 := by
  rw [mem_suppFiltration]
  constructor
  · intro h η hη
    by_cases h' : η ∈ L ∧ size η = n + 1
    · exact (dite_eq_left h').trans (h ⟨η, h'⟩ hη)
    · exact valueAt_of_not x h'
  · intro h η hη
    rw [← h η.1 hη]
    exact (valueAt_coe x η).symm

end Extend

/-! ### Representatives of the elements of the second page -/

section Classes

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {R : Type u} [CommRing R]
  {L : JoinComplex V W} {M : ModuleCat.{u} R} {p q N : ℕ}

variable (R L M) in
/-- The entry `E₂^{p,q}` of the spectral sequence of the filtration by the support, with
coefficients in `M`. -/
abbrev suppEntry (p q : ℕ) : ModuleCat.{u} R :=
  ((suppSS R L M).spectralSequence.page 2 zero_le_two).X ((p : ℤ), (q : ℤ))

variable (R L M) in
/-- The class in `E₂^{p,q}` of a cochain `x ∈ F^p` with `d x ∈ F^{p+2}`. -/
abbrev secondClass (hN : (p : ℤ) + q = N) :
    CochainFiltration.natZ (suppFiltration R L M) 2 p N →ₗ[R] suppEntry R L M p q :=
  CochainFiltration.natClass suppFiltration_anti d_mem_suppFiltration zero_le_two hN

/-- The condition for a cochain to represent an element of `E₂^{p,q}`. -/
theorem mem_natZ_two_iff {x : L.Cell N → M} :
    x ∈ CochainFiltration.natZ (suppFiltration R L M) 2 p N ↔
      (∀ η, #(supp η) ≤ p → valueAt x η = 0) ∧
        ∀ η, #(supp η) ≤ p + 2 → cellCob L (valueAt x) η = 0 := by
  refine CochainFiltration.mem_natZ.trans ?_
  rw [cochainComplex_d_apply]
  refine and_congr (mem_suppFiltration_iff.trans ?_) (mem_suppFiltration_iff.trans ?_)
  · simp only [Nat.cast_le]
  · rw [valueAt_coboundary]
    refine forall_congr' fun η => imp_congr_left ?_
    norm_cast

/-- A cochain represents zero in `E₂^{p,q}` for `p + q = k + 1`. -/
theorem secondClass_eq_zero_iff {k : ℕ} (hN : (p : ℤ) + q = (k + 1 : ℕ))
    (x : L.Cell (k + 1) → M)
    (hx : x ∈ CochainFiltration.natZ (suppFiltration R L M) 2 p (k + 1)) :
    secondClass R L M hN ⟨x, hx⟩ = 0 ↔ ∃ w : L.Cell k → M,
      (∀ η, #(supp η) < p → valueAt w η = 0) ∧
        ∀ η, #(supp η) ≤ p + 1 → valueAt x η = cellCob L (valueAt w) η := by
  refine (CochainFiltration.natClass_eq_zero_iff _ _ _ _ _).trans ?_
  rw [CochainComplex.prev_nat_succ]
  refine exists_congr fun w => and_congr (mem_suppFiltration_iff.trans ?_) ?_
  · refine forall_congr' fun η => imp_congr_left ?_
    omega
  · have h : ∀ (w : L.Cell k → M) (y : L.Cell (k + 1) → M),
        y = coboundary R L M k w →
        ((x - y : L.Cell (k + 1) → M) ∈
          suppFiltration R L M ((p : ℤ) + 1) (k + 1) ↔
            ∀ η, #(supp η) ≤ p + 1 → valueAt x η = cellCob L (valueAt w) η) := by
      rintro w _ rfl
      refine mem_suppFiltration_iff.trans (forall_congr' fun η => imp_congr (by norm_cast) ?_)
      rw [← valueAt_coboundary, ← sub_eq_zero (a := valueAt x η)]
      refine Eq.congr_left ?_
      unfold valueAt
      split_ifs
      · rfl
      · rw [sub_zero]
    exact h w _ (cochainComplex_d_apply w)

/-- A cochain represents zero in `E₂^{0,0}`. -/
theorem secondClass_eq_zero_iff_of_zero (hN : (p : ℤ) + q = (0 : ℕ))
    (x : L.Cell 0 → M)
    (hx : x ∈ CochainFiltration.natZ (suppFiltration R L M) 2 p 0) :
    secondClass R L M hN ⟨x, hx⟩ = 0 ↔ ∀ η, #(supp η) ≤ p + 1 → valueAt x η = 0 := by
  refine (CochainFiltration.natClass_eq_zero_iff _ _ _ _ _).trans ?_
  have h₀ : ∀ w, (cochainComplex R L M).d ((up ℕ).prev 0) 0 w = 0 := fun w => by
    rw [(cochainComplex R L M).shape _ _ (by simp)]
    rfl
  have h : x ∈ suppFiltration R L M ((p : ℤ) + 1) 0 ↔
      ∀ η, #(supp η) ≤ p + 1 → valueAt x η = 0 :=
    mem_suppFiltration_iff.trans (forall_congr' fun η => imp_congr_left (by norm_cast))
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨w, -, hw⟩
    rw [h₀, sub_zero] at hw
    exact hw
  · intro hx'
    refine ⟨0, zero_mem _, ?_⟩
    rw [h₀, sub_zero]
    exact hx'

end Classes

/-! ### The entries of the second page and arc pictures -/

section Page

variable {m : ℕ} [NeZero m] {n : ℕ} {R : Type} [CommRing R] {M : ModuleCat.{0} R} {p q N : ℕ}
  {ω : Fin n}

variable (R M m n) in
/-- The entry `E₂^{p,q}` of the spectral sequence of the filtration by the support, for the complex
of the cells of `Hom₊(C_m, K_n)` with proper support, with coefficients in `M`. -/
abbrev secondEntry (p q : ℕ) : ModuleCat.{0} R := suppEntry R (cycleProper m n) M p q

/-! #### Representation of classes by arc pictures -/

/-- The representation of cocycles of level `k` by arc pictures, and the second part of their
coboundary. -/
theorem exists_picSum_arcD (hm : 3 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n) {k : ℕ} (hkq : 0 < k + q)
    {f : (Fin m → Finset (Fin n)) → M} (hf : HasLevel (cycleProper m n) k f)
    (hs : ∀ η, size η ≠ k + q → f η = 0) (hd : level k (cellCob (cycleProper m n) f) = 0) :
    ∃ b : ArcPicture m → M, HasArcSupport m n M k q b ∧
      LevelCohomologous (cycleProper m n) (k + 1) (level (k + 1) (cellCob (cycleProper m n) f))
        (picSum M ω (arcD m n M b)) := by
  rcases k with _ | k
  · have : f = 0 := by
      funext η
      by_cases h : #(supp η) = 0
      · refine hs η ?_
        rw [size_eq_sum_supp, card_eq_zero.1 h, sum_empty]
        omega
      · exact hf η fun h' => h h'.2
    refine ⟨0, fun _ _ => rfl, 0, hasLevel_zero, ?_⟩
    rw [this]
    simp only [map_zero, add_zero]
  · obtain ⟨b, hb, h⟩ := exists_levelCohomologous_picSum (q := q) hm hn ω hf
      (fun η h => hs η (by omega)) hd
    exact ⟨b, hb, h.level_cellCob.trans (levelCohomologous_picSum_arcD (by omega) hn hω hb)⟩

variable (ω) in
/-- The class `y ∈ E₂^{p,q}` is represented by the function `c` on the arc pictures: it has a
representative whose lowest part is cohomologous to `∑ σ_V^S(c(S,V))`. -/
def Represents (p q : ℕ) (c : ArcPicture m → M) (y : secondEntry m n R M p q) : Prop :=
  ∃ (x : (cycleProper m n).Cell (p + q) → M)
    (hx : x ∈ CochainFiltration.natZ (suppFiltration R (cycleProper m n) M) 2 p (p + q)),
    secondClass R (cycleProper m n) M (Nat.cast_add p q).symm ⟨x, hx⟩ = y ∧
      LevelCohomologous (cycleProper m n) (p + 1) (level (p + 1) (valueAt x)) (picSum M ω c)

theorem Represents.add {c c' : ArcPicture m → M} {y y' : secondEntry m n R M p q}
    (h : Represents ω p q c y) (h' : Represents ω p q c' y') :
    Represents ω p q (c + c') (y + y') := by
  obtain ⟨x, hx, rfl, h⟩ := h
  obtain ⟨x', hx', rfl, h'⟩ := h'
  refine ⟨x + x', add_mem hx hx',
    LinearMap.map_add (secondClass R (cycleProper m n) M (Nat.cast_add p q).symm)
      ⟨x, hx⟩ ⟨x', hx'⟩, ?_⟩
  have : valueAt (x + x') = valueAt x + valueAt x' := funext (valueAt_add x x')
  rw [this, map_add, map_add]
  exact h.add h'

theorem picSum_smul (r : R) (c : ArcPicture m → M) : picSum M ω (r • c) = r • picSum M ω c := by
  rw [picSum_apply, picSum_apply, smul_sum]
  refine sum_congr rfl fun i _ => funext fun η => ?_
  rw [Pi.smul_apply, Pi.smul_apply]
  by_cases h : η ∈ cycleProper m n ∧ supp η = i.verts
  · by_cases hP : IsPattern i.verts i.reps (fun _ => univ.erase ω) η
    · exact (patternCochain_of_pattern _ h.1 h.2 hP).trans
        (congrArg _ (patternCochain_of_pattern _ h.1 h.2 hP).symm)
    · exact (patternCochain_of_not _ hP).trans
        ((smul_zero r).symm.trans (congrArg _ (patternCochain_of_not _ hP).symm))
  · rw [supported_picCochain ω i _ η h, supported_picCochain ω i _ η h, smul_zero]

theorem Represents.smul (r : R) {c : ArcPicture m → M} {y : secondEntry m n R M p q}
    (h : Represents ω p q c y) : Represents ω p q (r • c) (r • y) := by
  obtain ⟨x, hx, rfl, h⟩ := h
  refine ⟨r • x, Submodule.smul_mem _ r hx,
    LinearMap.map_smul (secondClass R (cycleProper m n) M (Nat.cast_add p q).symm) r ⟨x, hx⟩, ?_⟩
  have : valueAt (r • x) = r • valueAt x := funext (valueAt_smul r x)
  rw [this, level_smul, picSum_smul]
  exact h.smul r

/-- The lowest part of a cochain `x ∈ F^p` with `d x ∈ F^{p+2}` is cohomologous to a sum over arc
pictures that belongs to a cocycle. -/
theorem exists_levelCohomologous_of_mem_natZ (hm : 3 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n)
    {x : (cycleProper m n).Cell (p + q) → M}
    (hx : x ∈ CochainFiltration.natZ (suppFiltration R (cycleProper m n) M) 2 p (p + q)) :
    ∃ c : ArcPicture m → M, HasArcDegree m n M p q c ∧ arcD m n M c = 0 ∧
      LevelCohomologous (cycleProper m n) (p + 1) (level (p + 1) (valueAt x)) (picSum M ω c) := by
  have h := mem_natZ_two_iff.1 hx
  have hlt : ∀ η, #(supp η) < p + 1 → valueAt x η = 0 := fun η hη => h.1 η (by omega)
  have h₁ : level (p + 1) (cellCob (cycleProper m n) (level (p + 1) (valueAt x))) = 0 := by
    rw [← level_cellCob_of_lt hlt]
    funext η
    by_cases hη : #(supp η) = p + 1
    · rw [level_of_eq hη]
      exact h.2 η (by omega)
    · exact level_of_ne hη _
  have hs : ∀ η, size η ≠ p + q + 1 → level (p + 1) (valueAt x) η = 0 := by
    intro η hη
    by_cases h' : #(supp η) = p + 1
    · rw [level_of_eq h']
      exact valueAt_of_not x fun h => hη h.2
    · exact level_of_ne h' _
  obtain ⟨c, hc, hxc⟩ := exists_levelCohomologous_picSum (q := q) hm hn ω
    (hasLevel_level_valueAt x) hs h₁
  refine ⟨c, hc, ?_, hxc⟩
  refine eq_zero_of_levelCohomologous_picSum (ω := ω) hm hn hc.arcD ?_
  refine (levelCohomologous_picSum_arcD (by omega) hn hω hc).symm.trans ?_
  refine hxc.symm.level_cellCob.trans ?_
  have h₂ := level_succ_cellCob_of_lt (L := cycleProper m n) hlt
  have h₃ : level (p + 1 + 1) (cellCob (cycleProper m n) (valueAt x)) = 0 := by
    funext η
    by_cases hη : #(supp η) = p + 1 + 1
    · rw [level_of_eq hη]
      exact h.2 η (by omega)
    · exact level_of_ne hη _
  rw [h₃] at h₂
  refine ⟨-level (p + 1 + 1) (valueAt x), (hasLevel_level_valueAt x).neg, ?_⟩
  rw [map_neg, map_neg, zero_add]
  exact eq_neg_of_add_eq_zero_left h₂.symm

/-- Every class is represented by a cocycle of the complex of arc pictures. -/
theorem exists_represents (hm : 3 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n)
    (y : secondEntry m n R M p q) :
    ∃ c : ArcPicture m → M, HasArcDegree m n M p q c ∧ arcD m n M c = 0 ∧ Represents ω p q c y := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := CochainFiltration.surjective_natClass suppFiltration_anti
    d_mem_suppFiltration zero_le_two (Nat.cast_add p q).symm y
  obtain ⟨c, hc, hd, h⟩ := exists_levelCohomologous_of_mem_natZ (ω := ω) hm hn hω hx
  exact ⟨c, hc, hd, x, hx, rfl, h⟩

/-- Every cocycle of the complex of arc pictures represents a class. -/
theorem exists_represents_of_arcD_eq_zero (hm : 3 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n)
    {c : ArcPicture m → M} (hc : HasArcDegree m n M p q c) (hd : arcD m n M c = 0) :
    ∃ y : secondEntry m n R M p q, Represents ω p q c y := by
  have h₁ := levelCohomologous_picSum_arcD (by omega) hn hω hc
  rw [hd, map_zero] at h₁
  have hs : ∀ η, size η ≠ p + q + 1 → picSum M ω c η = 0 := fun η h => hc.size_eq (by omega) h
  have hs' : ∀ η, size η ≠ p + q + 1 + 1 →
      level (p + 1 + 1) (cellCob (cycleProper m n) (picSum M ω c)) η = 0 := by
    rw [← sizePart_eq_self hs, ← sizePart_cellCob, ← sizePart_level]
    exact fun η hη => sizePart_of_ne hη _
  obtain ⟨l, hl, hls, h₂⟩ := h₁.exists_sizePart hs' fun _ _ => rfl
  rw [zero_add] at h₂
  let f := picSum M ω c - l
  have hf : ∀ η, ¬ (η ∈ cycleProper m n ∧ size η = p + q + 1) → f η = 0 := by
    intro η hη
    change picSum M ω c η - l η = 0
    by_cases h : η ∈ cycleProper m n
    · have h' : size η ≠ p + q + 1 := fun h' => hη ⟨h, h'⟩
      rw [hs η h', hls η h', sub_zero]
    · rw [hc.hasLevel η fun h' => h h'.1, hl η fun h' => h h'.1, sub_zero]
  have hv := valueAt_comp_val hf
  have hx : (fun η : (cycleProper m n).Cell (p + q) => f η.1) ∈
      CochainFiltration.natZ (suppFiltration R (cycleProper m n) M) 2 p (p + q) := by
    refine mem_natZ_two_iff.2 ?_
    rw [hv]
    refine ⟨fun η hη => ?_, fun η hη => ?_⟩
    · change picSum M ω c η - l η = 0
      rw [hc.hasLevel η fun h' => ?_, hl η fun h' => ?_, sub_zero] <;> omega
    · have h₃ := cellCob_eq_level_add_level (hc.hasLevel (ω := ω))
      rw [level_picSum_eq_zero (by omega) hc, zero_add, h₂] at h₃
      have h₄ := congrFun (cellCob_eq_level_add_level hl) η
      rw [Pi.add_apply, level_of_ne (p := p + 1 + 1 + 1) (by omega), add_zero] at h₄
      rw [map_sub, h₃, Pi.sub_apply, ← h₄, sub_self]
  refine ⟨_, _, hx, rfl, 0, hasLevel_zero, ?_⟩
  have hl0 : level (p + 1) l = 0 := by
    funext η
    by_cases h : #(supp η) = p + 1
    · rw [level_of_eq h, hl η fun h' => ?_]
      · rfl
      · omega
    · exact level_of_ne h _
  rw [hv, map_sub, hl0, hc.hasLevel.level_eq, sub_zero, map_zero, map_zero, add_zero]

/-- A cochain represents zero if and only if its lowest part is cohomologous to a sum over arc
pictures that belongs to a coboundary. -/
theorem secondClass_eq_zero_iff_arcD (hm : 3 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n)
    {c : ArcPicture m → M} (hc : HasArcDegree m n M p q c) (hN : (p : ℤ) + q = N)
    (x : (cycleProper m n).Cell N → M)
    (hx : x ∈ CochainFiltration.natZ (suppFiltration R (cycleProper m n) M) 2 p N)
    (h : LevelCohomologous (cycleProper m n) (p + 1) (level (p + 1) (valueAt x)) (picSum M ω c)) :
    secondClass R (cycleProper m n) M hN ⟨x, hx⟩ = 0 ↔
      ∃ b : ArcPicture m → M, HasArcSupport m n M p q b ∧ arcD m n M b = c := by
  have hx' := mem_natZ_two_iff.1 hx
  have hsize : ∀ {s : ℕ} {f : (Fin m → Finset (Fin n)) → M} (k : ℕ), (∀ η, size η ≠ s → f η = 0) →
      ∀ η, size η ≠ s → level k f η = 0 := fun k hf η hη => by
    by_cases h' : #(supp η) = k
    · rw [level_of_eq h', hf η hη]
    · exact level_of_ne h' _
  have hsx : ∀ η, size η ≠ N + 1 → valueAt x η = 0 := fun η hη => valueAt_of_not x fun h => hη h.2
  have hsc : ∀ η, size η ≠ N + 1 → picSum M ω c η = 0 := fun η hη =>
    hc.size_eq (by omega) (by omega)
  obtain ⟨l, hl, hls, h₁⟩ := h.exists_sizePart (hsize _ hsx) hsc
  rcases N with _ | k
  · -- degree zero
    have hp : p = 0 := by omega
    subst hp
    have hl0 : l = 0 := by
      funext η
      by_cases hη : size η = 0
      · refine hl η fun h' => ?_
        have := card_supp_le_size η
        omega
      · exact hls η hη
    rw [hl0, map_zero, map_zero, add_zero] at h₁
    refine (secondClass_eq_zero_iff_of_zero hN x hx).trans ?_
    constructor
    · intro h₀
      refine ⟨0, fun _ _ => rfl, ?_⟩
      rw [map_zero]
      refine (eq_zero_of_levelCohomologous_picSum (ω := ω) hm hn hc ⟨0, hasLevel_zero, ?_⟩).symm
      rw [← h₁, map_zero, map_zero, add_zero]
      funext η
      by_cases hη : #(supp η) = 0 + 1
      · rw [level_of_eq hη]
        exact h₀ η hη.le
      · exact level_of_ne hη _
    · rintro ⟨b, hb, rfl⟩ η hη
      rw [hb.eq_zero, map_zero, map_zero] at h₁
      by_cases hη : #(supp η) = 0 + 1
      · rw [← level_of_eq hη (valueAt x), h₁]
        rfl
      · exact hx'.1 η (by omega)
  · refine (secondClass_eq_zero_iff hN x hx).trans ?_
    constructor
    · rintro ⟨w, hw, hxw⟩
      have hsw : ∀ η, size η ≠ p + q → level p (valueAt w) η = 0 := hsize _ fun η hη =>
        valueAt_of_not w fun h => hη (by omega)
      have hd : level p (cellCob (cycleProper m n) (level p (valueAt w))) = 0 := by
        rw [← level_cellCob_of_lt hw]
        funext η
        by_cases hη : #(supp η) = p
        · rw [level_of_eq hη, ← hxw η (by omega), hx'.1 η (by omega)]
          rfl
        · exact level_of_ne hη _
      obtain ⟨b, hb, hb'⟩ := exists_picSum_arcD (q := q) hm hn hω (by omega)
        (hasLevel_level_valueAt w) hsw hd
      refine ⟨b, hb, ?_⟩
      have h₂ : LevelCohomologous (cycleProper m n) (p + 1) (level (p + 1) (valueAt x))
          (level (p + 1) (cellCob (cycleProper m n) (level p (valueAt w)))) := by
        refine ⟨level (p + 1) (valueAt w), hasLevel_level_valueAt w, ?_⟩
        rw [← level_succ_cellCob_of_lt hw]
        funext η
        by_cases hη : #(supp η) = p + 1
        · rw [level_of_eq hη, level_of_eq hη, hxw η (by omega)]
        · rw [level_of_ne hη, level_of_ne hη]
      obtain ⟨g, hg, h₃⟩ := (hb'.symm.trans h₂.symm).trans h
      have hbc : HasArcDegree m n M p q (arcD m n M b - c) := by
        rcases p with _ | p
        · rw [hb.eq_zero, map_zero, zero_sub]
          exact fun i hi => by rw [Pi.neg_apply, hc i hi, neg_zero]
        · have h₄ : HasArcDegree m n M (p + 1) q (arcD m n M b) :=
            HasArcDegree.arcD (p := p) hb
          exact fun i hi => by rw [Pi.sub_apply, h₄ i hi, hc i hi, sub_zero]
      refine sub_eq_zero.1 (eq_zero_of_levelCohomologous_picSum (ω := ω) hm hn hbc ⟨g, hg, ?_⟩)
      rw [map_sub, h₃, add_sub_cancel_left, zero_add]
    · rintro ⟨b, hb, rfl⟩
      -- the sum over arc pictures for `b`
      have hb₁ : HasLevel (cycleProper m n) p (picSum M ω b) := hasLevel_picSum fun i hi =>
        hb i fun h => hi h.1
      have hb₂ : level p (cellCob (cycleProper m n) (picSum M ω b)) = 0 := by
        rcases p with _ | p
        · rw [hb.eq_zero]
          simp only [map_zero]
        · exact level_picSum_eq_zero (p := p) (by omega) hb
      have hb₃ : LevelCohomologous (cycleProper m n) (p + 1)
          (level (p + 1) (cellCob (cycleProper m n) (picSum M ω b)))
          (picSum M ω (arcD m n M b)) := by
        rcases p with _ | p
        · rw [hb.eq_zero]
          simp only [map_zero]
          exact ⟨0, hasLevel_zero, by simp only [map_zero, add_zero]⟩
        · exact levelCohomologous_picSum_arcD (p := p) (by omega) hn hω hb
      have hb₄ : ∀ η, size η ≠ k + 1 → picSum M ω b η = 0 := by
        rcases p with _ | p
        · rw [hb.eq_zero, map_zero]
          exact fun _ _ => rfl
        · exact fun η hη => HasArcDegree.size_eq (p := p) (q := q) (by omega) hb (by omega)
      have hb₅ : ∀ η, size η ≠ k + 1 + 1 →
          level (p + 1) (cellCob (cycleProper m n) (picSum M ω b)) η = 0 := by
        rw [← sizePart_eq_self hb₄, ← sizePart_cellCob, ← sizePart_level]
        exact fun η hη => sizePart_of_ne hη _
      obtain ⟨l', hl', hls', h₂⟩ := hb₃.exists_sizePart hb₅ hsc
      let f := picSum M ω b + (l - l')
      have hf : ∀ η, ¬ (η ∈ cycleProper m n ∧ size η = k + 1) → f η = 0 := by
        intro η hη
        change picSum M ω b η + (l η - l' η) = 0
        by_cases h : η ∈ cycleProper m n
        · have h' : size η ≠ k + 1 := fun h' => hη ⟨h, h'⟩
          rw [hb₄ η h', hls η h', hls' η h', sub_zero, add_zero]
        · rw [hb₁ η fun h' => h h'.1, hl η fun h' => h h'.1, hl' η fun h' => h h'.1, sub_zero,
            add_zero]
      have hv := valueAt_comp_val hf
      have hlow : ∀ η, #(supp η) < p → f η = 0 := fun η hη => by
        change picSum M ω b η + (l η - l' η) = 0
        rw [hb₁ η fun h' => ?_, hl η fun h' => ?_, hl' η fun h' => ?_, sub_zero, add_zero] <;> omega
      have hfp : level p f = picSum M ω b := by
        have h₃ : ∀ {g : (Fin m → Finset (Fin n)) → M}, HasLevel (cycleProper m n) (p + 1) g →
            level p g = 0 := fun hg => by
          funext η
          by_cases h : #(supp η) = p
          · rw [level_of_eq h, hg η fun h' => ?_]
            · rfl
            · omega
          · exact level_of_ne h _
        rw [map_add, h₃ (hl.sub hl'), hb₁.level_eq, add_zero]
      have hfp' : level (p + 1) f = l - l' := by
        have h₃ : level (p + 1) (picSum M ω b) = 0 := by
          funext η
          by_cases h : #(supp η) = p + 1
          · rw [level_of_eq h, hb₁ η fun h' => ?_]
            · rfl
            · omega
          · exact level_of_ne h _
        rw [map_add, h₃, (hl.sub hl').level_eq, zero_add]
      refine ⟨fun η => f η.1, ?_, ?_⟩
      · rw [hv]
        exact hlow
      · rw [hv]
        intro η hη
        by_cases h₃ : #(supp η) < p
        · rw [hx'.1 η (by omega)]
          by_cases hηL : η ∈ cycleProper m n
          · rw [cellCob_of_mem hηL, totalCob_apply]
            symm
            refine sum_eq_zero fun v _ => sum_eq_zero fun y _ => ?_
            rw [hlow _ (lt_of_le_of_lt (card_le_card (supp_eraseAt_subset η v y)) h₃), smul_zero]
          · exact (cellCob_of_notMem hηL f).symm
        by_cases h₄ : #(supp η) = p
        · rw [hx'.1 η (by omega), ← level_of_eq h₄ (cellCob (cycleProper m n) f),
            level_cellCob_of_lt hlow, hfp, hb₂]
          rfl
        · have h₅ : #(supp η) = p + 1 := by omega
          rw [← level_of_eq h₅ (cellCob (cycleProper m n) f), level_succ_cellCob_of_lt hlow, hfp,
            hfp', ← level_of_eq h₅ (valueAt x), h₁, h₂, map_sub, map_sub]
          exact congrFun (by abel) η

/-- A function on the arc pictures represents zero if and only if it is a coboundary. -/
theorem represents_zero_iff (hm : 3 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n) {c : ArcPicture m → M}
    (hc : HasArcDegree m n M p q c) {y : secondEntry m n R M p q} (hy : Represents ω p q c y) :
    y = 0 ↔ ∃ b : ArcPicture m → M, HasArcSupport m n M p q b ∧ arcD m n M b = c := by
  obtain ⟨x, hx, rfl, h⟩ := hy
  exact secondClass_eq_zero_iff_arcD hm hn hω hc _ x hx h

theorem arcD_smul (r : R) (c : ArcPicture m → M) : arcD m n M (r • c) = r • arcD m n M c := by
  funext j
  rw [Pi.smul_apply, arcD_apply, arcD_apply, smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

variable (m n R M) in
/-- The cocycles of degree `(p, q)` of the complex of arc pictures, with coefficients in `M`. -/
def arcCocycles (p q : ℕ) : Submodule R (ArcPicture m → M) where
  carrier := {c | HasArcDegree m n M p q c ∧ arcD m n M c = 0}
  zero_mem' := ⟨fun _ _ => rfl, map_zero _⟩
  add_mem' h h' := ⟨fun i hi => by rw [Pi.add_apply, h.1 i hi, h'.1 i hi, add_zero], by
    rw [map_add, h.2, h'.2, add_zero]⟩
  smul_mem' r c h := ⟨fun i hi => by rw [Pi.smul_apply, h.1 i hi, smul_zero], by
    rw [arcD_smul, h.2, smul_zero]⟩

theorem mem_arcCocycles {c : ArcPicture m → M} :
    c ∈ arcCocycles m n R M p q ↔ HasArcDegree m n M p q c ∧ arcD m n M c = 0 := Iff.rfl

variable (m n R M p q) in
/-- **The second page is the cohomology of the complex of arc pictures.** There is a linear map from
the cocycles of degree `(p, q)` of the complex of arc pictures onto `E₂^{p,q}`, and its kernel
consists of the coboundaries. -/
theorem exists_arcCocycles_secondEntry (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ Φ : arcCocycles m n R M p q →ₗ[R] secondEntry m n R M p q, Function.Surjective Φ ∧
      ∀ c, Φ c = 0 ↔ ∃ b : ArcPicture m → M, HasArcSupport m n M p q b ∧ arcD m n M b = c.1 := by
  let ω : Fin n := ⟨n - 1, by omega⟩
  have hω : ω.val + 1 = n := Nat.sub_add_cancel (by omega)
  have hex : ∀ c : arcCocycles m n R M p q, ∃ y : secondEntry m n R M p q, Represents ω p q c.1 y :=
    fun c => exists_represents_of_arcD_eq_zero hm hn hω c.2.1 c.2.2
  choose φ hφ using hex
  have huniq : ∀ {c : ArcPicture m → M} {y y' : secondEntry m n R M p q}, Represents ω p q c y →
      Represents ω p q c y' → y = y' := by
    intro c y y' h h'
    have h₁ := h.add (h'.smul (-1 : R))
    rw [neg_one_smul, neg_one_smul, add_neg_cancel, ← sub_eq_add_neg] at h₁
    exact sub_eq_zero.1 ((represents_zero_iff hm hn hω (fun _ _ => rfl) h₁).2
      ⟨0, fun _ _ => rfl, map_zero _⟩)
  refine ⟨⟨⟨φ, fun c c' => huniq (hφ _) ((hφ c).add (hφ c'))⟩, fun r c =>
    huniq (hφ _) ((hφ c).smul r)⟩, fun y => ?_, fun c => represents_zero_iff hm hn hω c.2.1 (hφ c)⟩
  obtain ⟨c, hc, hd, h⟩ := exists_represents hm hn hω y
  exact ⟨⟨c, hc, hd⟩, huniq (hφ _) h⟩

end Page

end TopComb.JoinComplex
