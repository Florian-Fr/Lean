module

public import TopComb.HomPlus.SecondPageTable

/-!
# The second page for the complex of all cells

The complex `Hom₊(C_m, K_n)` and the complex `X` of its cells with proper support have the same
cells with at most `m - 1` vertices in the support. This file compares the second pages of the
spectral sequences of the filtrations by the support.

* `JoinComplex.exists_suppEntry_map`: if two complexes `L` and `L'` have the same cells `η` with
  `#(supp η) ≤ p + 1` and every cell `η` of `L'` with `#(supp η) = p + 2` belongs to `L`, then the
  restriction of cochains gives an injective linear map from `E₂^{p,q}` of `L` to `E₂^{p,q}` of
  `L'`.
* `JoinComplex.nonempty_suppEntry_equiv`: if `L` and `L'` have the same cells `η` with
  `#(supp η) ≤ p + 2`, then the entries `E₂^{p,q}` are isomorphic.
* `JoinComplex.nonempty_fullEntry_equiv`: for `p + 2 < m` the entries `E₂^{p,q}` for `Hom₊(C_m,
  K_n)` and for `X` are isomorphic.
* `JoinComplex.exists_fullEntry_map`: for `p + 2 = m` there is an injective linear map from the
  entry for `Hom₊(C_m, K_n)` to the entry for `X`.
* `JoinComplex.subsingleton_fullEntry_last_zero`: the entry `E₂^{m-2,0}` for `Hom₊(C_m, K_n)` is
  zero.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Proposition 20.21, p. 367.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

universe u

/-! ### Comparison of two complexes -/

section Compare

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {R : Type u} [CommRing R]
  {L L' : JoinComplex V W} {M : ModuleCat.{u} R} {p q N k : ℕ}

omit [LinearOrder V] [LinearOrder W] in
variable (R L L' M N) in
/-- The cochain on the cells of `L'` with the values of a cochain on the cells of `L`, and the value
`0` on the cells that do not belong to `L`. -/
def transferCochain : (L.Cell N → M) →ₗ[R] (L'.Cell N → M) where
  toFun x η := valueAt x η.1
  map_add' x y := funext fun η => valueAt_add x y η.1
  map_smul' r x := funext fun η => valueAt_smul r x η.1

omit [LinearOrder V] [LinearOrder W] in
theorem valueAt_transferCochain (x : L.Cell N → M) {η : V → Finset W} (h : η ∈ L → η ∈ L') :
    valueAt (transferCochain R L L' M N x) η = valueAt x η := by
  by_cases hη : η ∈ L' ∧ size η = N + 1
  · exact dite_eq_left hη
  · rw [valueAt_of_not _ hη, valueAt_of_not x fun h' => hη ⟨h h'.1, h'.2⟩]

theorem mem_natZ_transferCochain (h : ∀ η, #(supp η) ≤ p + 1 → (η ∈ L ↔ η ∈ L'))
    (h' : ∀ η, #(supp η) ≤ p + 2 → η ∈ L' → η ∈ L) {x : L.Cell N → M}
    (hx : x ∈ CochainFiltration.natZ (suppFiltration R L M) 2 p N) :
    transferCochain R L L' M N x ∈ CochainFiltration.natZ (suppFiltration R L' M) 2 p N := by
  obtain ⟨h₁, h₂⟩ := mem_natZ_two_iff.1 hx
  refine mem_natZ_two_iff.2 ⟨fun η hη => ?_, fun η hη => ?_⟩
  · rw [valueAt_transferCochain x (h η (by omega)).1, h₁ η hη]
  · by_cases hL' : η ∈ L'
    swap
    · exact cellCob_of_notMem hL' _
    have hL := h' η hη hL'
    rw [← h₂ η hη, cellCob_of_mem hL', cellCob_of_mem hL, totalCob_apply, totalCob_apply]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => congrArg _ ?_
    exact valueAt_transferCochain x fun _ => L'.lower (eraseAt_le η v w) hL'

theorem secondClass_eq_zero_iff_transferCochain (h : ∀ η, #(supp η) ≤ p + 1 → (η ∈ L ↔ η ∈ L'))
    (hN : (p : ℤ) + q = N) (x : L.Cell N → M)
    (hx : x ∈ CochainFiltration.natZ (suppFiltration R L M) 2 p N)
    (hx' : transferCochain R L L' M N x ∈ CochainFiltration.natZ (suppFiltration R L' M) 2 p N) :
    secondClass R L' M hN ⟨_, hx'⟩ = 0 ↔ secondClass R L M hN ⟨x, hx⟩ = 0 := by
  have hval : ∀ η, #(supp η) ≤ p + 1 → valueAt (transferCochain R L L' M N x) η = valueAt x η :=
    fun η hη => valueAt_transferCochain x (h η hη).1
  have hcob : ∀ {f g : (V → Finset W) → M}, (∀ η, #(supp η) ≤ p + 1 → f η = g η) →
      ∀ η, #(supp η) ≤ p + 1 → cellCob L f η = cellCob L' g η := by
    intro f g hfg η hη
    by_cases hL : η ∈ L
    · rw [cellCob_of_mem hL, cellCob_of_mem ((h η hη).1 hL), totalCob_apply, totalCob_apply]
      exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => congrArg _
        (hfg _ ((card_le_card (supp_eraseAt_subset η v w)).trans hη))
    · rw [cellCob_of_notMem hL, cellCob_of_notMem fun hL' => hL ((h η hη).2 hL')]
  rcases N with _ | k
  · rw [secondClass_eq_zero_iff_of_zero, secondClass_eq_zero_iff_of_zero]
    exact forall_congr' fun η => forall_congr' fun hη => by rw [hval η hη]
  · rw [secondClass_eq_zero_iff, secondClass_eq_zero_iff]
    constructor
    · rintro ⟨w, h₁, h₂⟩
      have hw : ∀ η, #(supp η) ≤ p + 1 → valueAt (transferCochain R L' L M k w) η = valueAt w η :=
        fun η hη => valueAt_transferCochain w (h η hη).2
      refine ⟨transferCochain R L' L M k w, fun η hη => ?_, fun η hη => ?_⟩
      · rw [hw η (by omega), h₁ η hη]
      · rw [← hval η hη, h₂ η hη, hcob hw η hη]
    · rintro ⟨w, h₁, h₂⟩
      have hw : ∀ η, #(supp η) ≤ p + 1 → valueAt w η = valueAt (transferCochain R L L' M k w) η :=
        fun η hη => (valueAt_transferCochain w (h η hη).1).symm
      refine ⟨transferCochain R L L' M k w, fun η hη => ?_, fun η hη => ?_⟩
      · rw [← hw η (by omega), h₁ η hη]
      · rw [hval η hη, h₂ η hη, hcob hw η hη]

/-- Two cochains with the same values on the cells with small support have the same class. -/
theorem secondClass_congr (hN : (p : ℤ) + q = N) {x y : L.Cell N → M}
    (hx : x ∈ CochainFiltration.natZ (suppFiltration R L M) 2 p N)
    (hy : y ∈ CochainFiltration.natZ (suppFiltration R L M) 2 p N)
    (h : ∀ η, #(supp η) ≤ p + 1 → valueAt x η = valueAt y η) :
    secondClass R L M hN ⟨x, hx⟩ = secondClass R L M hN ⟨y, hy⟩ := by
  have h₀ : ∀ η, #(supp η) ≤ p + 1 → valueAt (x - y) η = 0 := fun η hη => by
    have : valueAt (x - y) η = valueAt x η - valueAt y η := by
      unfold valueAt
      split_ifs
      · rfl
      · rw [sub_zero]
    rw [this, h η hη, sub_self]
  rw [← sub_eq_zero, ← LinearMap.map_sub]
  change secondClass R L M hN ⟨x - y, _⟩ = 0
  rcases N with _ | k
  · exact (secondClass_eq_zero_iff_of_zero hN _ _).2 h₀
  · refine (secondClass_eq_zero_iff hN _ _).2 ⟨0, fun η _ => ?_, fun η hη => ?_⟩
    · exact congrFun valueAt_zero η
    · rw [h₀ η hη, valueAt_zero, map_zero]
      rfl

/-- **The restriction of cochains on the second page.** -/
theorem exists_suppEntry_map (h : ∀ η, #(supp η) ≤ p + 1 → (η ∈ L ↔ η ∈ L'))
    (h' : ∀ η, #(supp η) ≤ p + 2 → η ∈ L' → η ∈ L) :
    ∃ ρ : suppEntry R L M p q →ₗ[R] suppEntry R L' M p q, Function.Injective ρ ∧
      ∀ (x : L.Cell (p + q) → M)
        (hx : x ∈ CochainFiltration.natZ (suppFiltration R L M) 2 p (p + q)),
        ρ (secondClass R L M (Nat.cast_add p q).symm ⟨x, hx⟩) =
          secondClass R L' M (Nat.cast_add p q).symm ⟨_, mem_natZ_transferCochain h h' hx⟩ := by
  let hN := (Nat.cast_add (R := ℤ) p q).symm
  let g : CochainFiltration.natZ (suppFiltration R L M) 2 p (p + q) →ₗ[R] suppEntry R L' M p q :=
    secondClass R L' M hN ∘ₗ (transferCochain R L L' M (p + q)).restrict
      fun _ hx => mem_natZ_transferCochain h h' hx
  have hsurj : Function.Surjective (secondClass R L M hN) :=
    CochainFiltration.surjective_natClass suppFiltration_anti d_mem_suppFiltration zero_le_two hN
  have hker : ∀ x, g x = 0 ↔ secondClass R L M hN x = 0 := fun x =>
    secondClass_eq_zero_iff_transferCochain h hN x.1 x.2 _
  have hex : ∀ x, (secondClass R L M hN).quotKerEquivOfSurjective hsurj (Submodule.Quotient.mk x) =
      secondClass R L M hN x := fun x => rfl
  refine ⟨((LinearMap.ker (secondClass R L M hN)).liftQ g fun x hx => (hker x).2 hx) ∘ₗ
    ((secondClass R L M hN).quotKerEquivOfSurjective hsurj).symm.toLinearMap, ?_, fun x hx => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨x, rfl⟩ := hsurj y
    rw [← hex, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hy
    exact (hker x).1 hy
  · rw [← hex, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl

/-- **The entries `E₂^{p,q}` depend only on the cells whose support has at most `p + 2` elements.**
-/
theorem nonempty_suppEntry_equiv (h : ∀ η, #(supp η) ≤ p + 2 → (η ∈ L ↔ η ∈ L')) :
    Nonempty (suppEntry R L M p q ≃ₗ[R] suppEntry R L' M p q) := by
  have h₁ : ∀ η, #(supp η) ≤ p + 1 → (η ∈ L ↔ η ∈ L') := fun η hη => h η (by omega)
  obtain ⟨ρ, hρ, hρ'⟩ := exists_suppEntry_map (R := R) (M := M) (q := q) h₁ fun η hη => (h η hη).2
  refine ⟨LinearEquiv.ofBijective ρ ⟨hρ, fun y => ?_⟩⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := CochainFiltration.surjective_natClass suppFiltration_anti
    d_mem_suppFiltration zero_le_two (Nat.cast_add p q).symm y
  change L'.Cell (p + q) → M at x
  have hx₁ := mem_natZ_transferCochain (L := L') (L' := L) (fun η hη => (h₁ η hη).symm)
    (fun η hη => (h η hη).1) hx
  refine ⟨secondClass R L M (Nat.cast_add p q).symm ⟨_, hx₁⟩, (hρ' _ hx₁).trans ?_⟩
  refine secondClass_congr _ _ _ fun η hη => ?_
  rw [valueAt_transferCochain _ (h₁ η hη).1, valueAt_transferCochain _ (h₁ η hη).2]

end Compare

/-! ### The complex `Hom₊(C_m, K_n)` -/

section Full

variable {m : ℕ} [NeZero m] {n : ℕ} {R : Type} [CommRing R] {M : ModuleCat.{0} R} {p q t : ℕ}

variable (m n R M) in
/-- The entry `E₂^{p,q}` of the spectral sequence of the filtration by the support, for the complex
`Hom₊(C_m, K_n)`, with coefficients in `M`. -/
abbrev fullEntry (p q : ℕ) : ModuleCat.{0} R := suppEntry R (cyclePlus m (Fin n)) M p q

omit [NeZero m] in
theorem mem_cyclePlus_iff_of_card {η : Fin m → Finset (Fin n)} (h : #(supp η) < m) :
    η ∈ cyclePlus m (Fin n) ↔ η ∈ cycleProper m n := by
  refine (and_iff_left fun h' => ?_).symm
  rw [h', card_univ, Fintype.card_fin] at h
  exact h.false

omit [NeZero m] in
/-- For `p + 2 < m` the entries `E₂^{p,q}` for `Hom₊(C_m, K_n)` and for the cells with proper
support are isomorphic. -/
theorem nonempty_fullEntry_equiv (hp : p + 2 < m) :
    Nonempty (fullEntry m n R M p q ≃ₗ[R] secondEntry m n R M p q) :=
  nonempty_suppEntry_equiv fun _ hη => mem_cyclePlus_iff_of_card (hη.trans_lt hp)

omit [NeZero m] in
/-- For `p + 2 = m` there is an injective linear map from the entry `E₂^{p,q}` for `Hom₊(C_m, K_n)`
to the entry for the cells with proper support. -/
theorem exists_fullEntry_map (hp : p + 2 = m) :
    ∃ ρ : fullEntry m n R M p q →ₗ[R] secondEntry m n R M p q, Function.Injective ρ := by
  obtain ⟨ρ, hρ, -⟩ := exists_suppEntry_map (R := R) (M := M) (q := q) (p := p)
    (L := cyclePlus m (Fin n)) (L' := cycleProper m n)
    (fun _ hη => mem_cyclePlus_iff_of_card (by omega)) fun _ _ h => h.1
  exact ⟨ρ, hρ⟩

omit [NeZero m] in
/-- For `p + 2 ≤ m` an entry `E₂^{p,q}` for `Hom₊(C_m, K_n)` is zero if the entry for the cells with
proper support is zero. -/
theorem subsingleton_fullEntry (hp : p + 2 ≤ m) (h : Subsingleton (secondEntry m n R M p q)) :
    Subsingleton (fullEntry m n R M p q) := by
  rcases hp.lt_or_eq with hp | hp
  · obtain ⟨e⟩ := nonempty_fullEntry_equiv (n := n) (R := R) (M := M) (q := q) hp
    exact e.injective.subsingleton
  · obtain ⟨ρ, hρ⟩ := exists_fullEntry_map (n := n) (R := R) (M := M) (q := q) hp
    exact hρ.subsingleton

/-! #### The entry `E₂^{m-2,0}` -/

/-- A coloring of the cycle with three colors. -/
theorem exists_vertex_cyclePlus (hm : 2 ≤ m) (hn : 3 ≤ n) :
    ∃ η : Fin m → Finset (Fin n), η ∈ cyclePlus m (Fin n) ∧ ∀ v, #(η v) = 1 := by
  let c : Fin m → Fin n := fun v =>
    if v.val + 1 = m then ⟨2, by omega⟩ else ⟨v.val % 2, by omega⟩
  refine ⟨fun v => {c v}, (mem_cyclePlus hm).2 fun v => ?_, fun v => card_singleton _⟩
  rw [disjoint_singleton]
  intro h
  have h₁ := congrArg Fin.val h
  have h₂ := val_add_one' hm v
  simp only [c] at h₁
  split_ifs at h₁ h₂ with h₃ h₄ h₅ <;> simp only at h₁ <;> omega

/-- **The entry `E₂^{m-2,0}` for `Hom₊(C_m, K_n)` is zero**, since `Hom(C_m, K_n)` has a vertex. -/
theorem subsingleton_fullEntry_last_zero (hm : 4 ≤ m) (hn : 3 ≤ n) (hp : p + 2 = m) :
    Subsingleton (fullEntry m n R M p 0) := by
  classical
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  let ω : Fin n := ⟨n - 1, by omega⟩
  have hω : ω.val + 1 = n := Nat.sub_add_cancel (by omega)
  obtain ⟨ρ, hρ, hρ'⟩ := exists_suppEntry_map (R := R) (M := M) (q := 0) (p := p + 1)
    (L := cyclePlus m (Fin n)) (L' := cycleProper m n)
    (fun _ hη => mem_cyclePlus_iff_of_card (by omega)) fun _ _ h => h.1
  refine subsingleton_of_forall_eq 0 fun y => hρ ?_
  rw [map_zero]
  obtain ⟨⟨x, hx⟩, rfl⟩ := CochainFiltration.surjective_natClass suppFiltration_anti
    d_mem_suppFiltration zero_le_two (Nat.cast_add (p + 1) 0).symm y
  rw [show ρ _ = _ from hρ' x hx]
  change (cyclePlus m (Fin n)).Cell (p + 1 + 0) → M at x
  have hx' := mem_natZ_transferCochain (L := cyclePlus m (Fin n)) (L' := cycleProper m n)
    (fun _ hη => mem_cyclePlus_iff_of_card (by omega)) (fun _ _ h => h.1) hx
  obtain ⟨c, hc, hd, h⟩ := exists_levelCohomologous_of_mem_natZ (ω := ω) hm3 hn hω hx'
  -- relations of functions of the smallest size are equalities
  have heq : ∀ {f g : (Fin m → Finset (Fin n)) → M},
      LevelCohomologous (cycleProper m n) (p + 1 + 1) f g →
      (∀ η, size η ≠ p + 1 + 0 + 1 → f η = 0) → (∀ η, size η ≠ p + 1 + 0 + 1 → g η = 0) →
      f = g := by
    intro f g h hf hg
    obtain ⟨l, hl, hls, h₁⟩ := h.exists_sizePart (s := p + 1 + 0) hf hg
    have hl0 : l = 0 := by
      funext η
      by_cases hη : size η = p + 1 + 0
      · refine hl η fun h' => ?_
        have := card_supp_le_size η
        omega
      · exact hls η hη
    rw [h₁, hl0, map_zero, map_zero, add_zero]
  have hlevel : ∀ {f : (Fin m → Finset (Fin n)) → M}, (∀ η, size η ≠ p + 1 + 0 + 1 → f η = 0) →
      ∀ η, size η ≠ p + 1 + 0 + 1 → level (p + 1 + 1) f η = 0 := fun hf η hη => by
    by_cases h' : #(supp η) = p + 1 + 1
    · rw [level_of_eq h', hf η hη]
    · exact level_of_ne h' _
  have hc₁ := heq h (hlevel fun η hη => valueAt_of_not _ fun h => hη h.2) fun η hη =>
    hc.size_eq (by omega) hη
  -- the reduced cocycle
  obtain ⟨b, z, hb, hz, hz', hdz, h₂⟩ := exists_isReduced hm3 hn hc hd
  have hcard := card_copointPicture hm2
  set e := copointPicture m hm2 with he
  have hcrit : ∀ i : ArcPicture m, i.IsCritical → i ≠ e → z i = 0 := fun i hi hie =>
    hz i fun h => by
      rcases (isCritical_and_reps_iff hm2 hn i).1 ⟨hi, h.2⟩ with h' | h'
      · have h₃ := h.1
        have h₄ := card_pointPicture hm2
        rw [h'] at h₃
        omega
      · exact hie h'
  have hzi : ∀ i : ArcPicture m, i ≠ e → z i = 0 := fun i hie => by
    by_cases hi' : #i.verts = p + 1 + 1 ∧ #i.reps * (n - 2) = 0
    swap
    · exact hz i hi'
    by_cases hi : i.IsCritical
    · exact hcrit i hi hie
    have hil : ¬ i.IsLow := fun h => i.up.ne_univ ((card_eq_iff_eq_univ _).1 (by
      rw [h.isEnlargement.card_verts, Fintype.card_fin]
      omega))
    have : ∃ a : ArcPicture m, a.IsLow ∧ a.up = i := by
      by_contra h'
      exact hi ⟨hil, fun a ha h'' => h' ⟨a, ha, h''⟩⟩
    obtain ⟨a, ha, rfl⟩ := this
    exact hz' a ha
  -- it suffices to prove that its value on the critical picture is zero
  suffices h0 : z e = 0 by
    refine (secondClass_eq_zero_iff_arcD hm3 hn hω hc _ _ hx' h).2 ⟨b, hb, ?_⟩
    have hz0 : z = 0 := funext fun i => by
      by_cases hie : i = e
      · rw [hie, h0]
        rfl
      · exact hzi i hie
    rw [← h₂, hz0, sub_zero]
  -- the evaluation of the coboundary on a vertex of `Hom(C_m, K_n)`
  obtain ⟨θ, hθ, hθ₁⟩ := exists_vertex_cyclePlus (n := n) hm2 hn
  have hsupp : ∀ v, ∀ w ∈ θ v, supp (eraseAt θ v w) = {v}ᶜ := fun v w hw => by
    ext u
    rw [mem_supp, mem_compl, mem_singleton]
    by_cases huv : u = v
    · subst huv
      rw [eraseAt_self, ← card_pos, card_erase_of_mem hw, hθ₁]
      simp
    · rw [eraseAt_of_ne huv, ← card_pos, hθ₁]
      simp [huv]
  have hproper : ∀ v, ∀ w ∈ θ v, eraseAt θ v w ∈ cycleProper m n := fun v w hw =>
    ⟨(cyclePlus m (Fin n)).lower (eraseAt_le θ v w) hθ, by
      change supp _ ≠ univ
      rw [hsupp v w hw]
      simp⟩
  have hcard' : ∀ v, ∀ w ∈ θ v, #(supp (eraseAt θ v w)) = p + 1 + 1 := fun v w hw => by
    rw [hsupp v w hw, card_compl, card_singleton, Fintype.card_fin]
    omega
  have e₁ : totalCob (Fin m) (Fin n) M (picSum M ω c) θ = 0 := by
    have h₃ := (mem_natZ_two_iff.1 hx).2 θ ((card_le_univ _).trans (by
      rw [Fintype.card_fin]
      omega))
    rw [cellCob_of_mem hθ, totalCob_apply] at h₃
    rw [← h₃, totalCob_apply]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w hw => congrArg _ ?_
    rw [← hc₁, level_of_eq (hcard' v w hw)]
    exact valueAt_transferCochain x fun _ => hproper v w hw
  have e₂ : totalCob (Fin m) (Fin n) M (picSum M ω (arcD m n M b)) θ = 0 := by
    have h₃ : cellCob (cycleProper m n) (picSum M ω b) = picSum M ω (arcD m n M b) := by
      have hb' : HasArcDegree m n M p 0 b := hb
      have h₄ := heq (levelCohomologous_picSum_arcD hm2 hn hω hb') (by
        have h₅ : ∀ η, size η ≠ p + 1 → picSum M ω b η = 0 := fun η hη =>
          hb'.size_eq (by omega) hη
        rw [← sizePart_eq_self h₅, ← sizePart_cellCob, ← sizePart_level]
        exact fun η hη => sizePart_of_ne hη _) fun η hη => hb'.arcD.size_eq (by omega) hη
      rw [cellCob_eq_level_add_level hb'.hasLevel, level_picSum_eq_zero hm2 hb', zero_add, h₄]
    refine Eq.trans ?_ (congrFun (totalCob_totalCob (picSum M ω b)) θ)
    rw [totalCob_apply, totalCob_apply]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w hw => congrArg _ ?_
    rw [← h₃, cellCob_of_mem (hproper v w hw)]
  have e₃ : totalCob (Fin m) (Fin n) M (picSum M ω z) θ = 0 := by
    rw [show z = c - arcD m n M b by rw [← h₂, sub_sub_cancel], map_sub, map_sub, Pi.sub_apply, e₁,
      e₂, sub_zero]
  have h₆ : picSum M ω z = picCochain ω e (z e) := by
    rw [picSum_apply]
    exact sum_eq_single e (fun i _ hi => by rw [hzi i hi, map_zero]) fun h => (h (mem_univ _)).elim
  obtain ⟨w, hw⟩ := card_eq_one.1 (hθ₁ 0)
  have hw0 : w ∈ θ 0 := hw ▸ mem_singleton_self w
  have h₇ : totalCob (Fin m) (Fin n) M (picSum M ω z) θ = joinSign θ 0 w • z e := by
    rw [h₆, totalCob_apply]
    refine (sum_eq_single 0 (fun v _ hv => sum_eq_zero fun w hw => ?_) fun h =>
      (h (mem_univ _)).elim).trans ?_
    · refine (congrArg _ (supported_picCochain ω e _ _ fun h' => ?_)).trans (smul_zero _)
      have h₈ : ({v}ᶜ : Finset (Fin m)) = {0}ᶜ := (hsupp v w hw).symm.trans h'.2
      exact hv (singleton_inj.1 (compl_inj_iff.1 h₈))
    · rw [hw, sum_singleton]
      refine congrArg _ (patternCochain_of_pattern _ (hproper 0 w hw0) (hsupp 0 w hw0)
        ⟨fun u hu => (notMem_empty u hu).elim, fun u hu _ => ?_⟩)
      have hu0 : u ≠ 0 := fun h => mem_compl.1 hu (mem_singleton.2 h)
      rw [eraseAt_of_ne hu0, hθ₁]
  rw [e₃] at h₇
  rw [← one_smul ℤ (z e), ← joinSign_mul_self θ 0 w, mul_smul, ← h₇, smul_zero]

end Full

end TopComb.JoinComplex
