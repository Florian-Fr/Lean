module

public import TopComb.HomPlus.CycleConnectivity
public import TopComb.HomPlus.CyclePointClass
public import TopComb.HomPlus.SecondPageFull

/-!
# The entry `E₂^{m-2,n-2}` for `Hom₊(C_m, K_n)`

For the complex of the cells of `Hom₊(C_m, K_n)` with proper support the entry `E₂^{m-2,n-2}` is
`M / (1 - (-1)^{m (n + 1)}) M`. For the complex of all cells it is zero for all `m ≥ 4` and `n ≥ 3`.

* `JoinComplex.subsingleton_suppEntry_of_homology`: an entry `E₂^{p,q}` in the last column but one
  is zero if the cohomology of the complex is zero in the degree `p + q` and the entries `E₂^{a,b}`
  with `a + b + 1 = p + q` and `a + 2 ≤ p` are zero.
* `JoinComplex.subsingleton_fullEntry_of_forall`,
  `JoinComplex.mem_range_signDefect_of_subsingleton`: the entry `E₂^{m-2,n-2}` is zero if and only
  if the cochain `σ_{0}^S(x)` for `S = V(C_m)` is a coboundary only for the multiples `x` of
  `1 - (-1)^{m (n + 1)}`.
* `JoinComplex.subsingleton_fullEntry_edge`: the entry is zero. For `m = 5` this follows from the
  connectivity of `Hom₊(C_5, K_n)`; for odd `m > 5` it follows from the case `m = 5` with a
  homomorphism `C_m → C_5`, and for even `m` from the retraction of `C_m` onto an edge.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Proposition 20.21, p. 367, and
  Table 20.1, p. 373.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb.JoinComplex

/-! ### Vanishing of an entry from the cohomology of the complex -/

section General

variable {V W : Type} [Fintype V] [LinearOrder V] [LinearOrder W] {R : Type} [CommRing R]
  {L : JoinComplex V W} {M : ModuleCat.{0} R} {p q : ℕ}

/-- **Entries in the last column but one.** Let `|V| ≤ p + 2`. The entry `E₂^{p,q}` is zero if the
cohomology of the complex is zero in the degree `p + q > 0`, and if the entries `E₂^{a,b}` with
`a + 2 ≤ p` and `a + b + 1 = p + q` are zero. -/
theorem subsingleton_suppEntry_of_homology (hV : Fintype.card V ≤ p + 2) (hpq : 0 < p + q)
    (h : Subsingleton ((cochainComplex R L M).homology (p + q)))
    (h' : ∀ a b, a + 2 ≤ p → a + b + 1 = p + q → Subsingleton (suppEntry R L M a b)) :
    Subsingleton (suppEntry R L M p q) := by
  obtain ⟨k, hk⟩ : ∃ k, p + q = k + 1 := ⟨p + q - 1, by omega⟩
  have hN : (p : ℤ) + q = (k + 1 : ℕ) := by exact_mod_cast hk
  rw [hk] at h
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := CochainFiltration.surjective_natClass suppFiltration_anti
    d_mem_suppFiltration zero_le_two hN y
  -- `x` is a cocycle, hence a coboundary
  have hd : (cochainComplex R L M).d (k + 1) (k + 1 + 1) x = 0 :=
    (Submodule.mem_bot R).1 ((suppFiltration_eq_bot (by exact_mod_cast hV) _).le hx.2)
  have h₁ := (cocycleClass_eq_zero_iff (K := cochainComplex R L M) x hd).1 (Subsingleton.elim _ _)
  rw [IsCob, CochainComplex.prev_nat_succ] at h₁
  -- the cochain with the coboundary `x` is moved into smaller terms of the filtration
  have key : ∀ a : ℕ, a + 1 ≤ p → ∃ w ∈ suppFiltration R L M a k,
      (cochainComplex R L M).d k (k + 1) w = x := by
    intro a
    induction a with
    | zero =>
      intro _
      obtain ⟨w, hw⟩ := h₁
      refine ⟨w, mem_suppFiltration_iff.2 fun η hη => valueAt_of_not _ fun hη' => ?_, hw⟩
      have h₂ : #(supp η) = 0 := by exact_mod_cast le_antisymm hη (by positivity)
      have h₃ := hη'.2
      rw [size_eq_sum_supp, card_eq_zero.1 h₂, sum_empty] at h₃
      omega
    | succ a ih =>
      intro ha
      obtain ⟨w, hw, hwx⟩ := ih (by omega)
      have hwZ : w ∈ CochainFiltration.natZ (suppFiltration R L M) 2 a k :=
        ⟨hw, by
          change (cochainComplex R L M).d k (k + 1) w ∈ suppFiltration R L M ((a : ℤ) + 2) (k + 1)
          rw [hwx]
          exact suppFiltration_anti (by omega) _ hx.1⟩
      have := h' a (k - a) (by omega) (by omega)
      have hN' : (a : ℤ) + (k - a : ℕ) = k := by omega
      obtain ⟨u, -, hu⟩ := (CochainFiltration.natClass_eq_zero_iff suppFiltration_anti
        d_mem_suppFiltration zero_le_two hN' ⟨w, hwZ⟩).1
          (Subsingleton.elim (α := suppEntry R L M a (k - a)) _ _)
      refine ⟨_, by exact_mod_cast hu, ?_⟩
      rw [map_sub, hwx]
      refine sub_eq_self.2 ?_
      exact ConcreteCategory.congr_hom ((cochainComplex R L M).d_comp_d _ k (k + 1)) u
  obtain ⟨w, hw, hwx⟩ : ∃ w ∈ suppFiltration R L M ((p : ℤ) - 2 + 1) k,
      (cochainComplex R L M).d k (k + 1) w = x := by
    rcases p with _ | p
    · obtain ⟨w, hw⟩ := h₁
      exact ⟨w, mem_suppFiltration_iff.2 fun η hη => by
        push_cast at hη
        omega, hw⟩
    · obtain ⟨w, hw, hwx⟩ := key p le_rfl
      exact ⟨w, by
        rw [show ((p + 1 : ℕ) : ℤ) - 2 + 1 = p by push_cast; ring]
        exact hw, hwx⟩
  refine (CochainFiltration.natClass_eq_zero_iff _ _ _ _ _).2 ?_
  rw [CochainComplex.prev_nat_succ]
  refine ⟨w, hw, ?_⟩
  change x - (cochainComplex R L M).d k (k + 1) w ∈ suppFiltration R L M ((p : ℤ) + 1) (k + 1)
  rw [hwx, sub_self]
  exact zero_mem _

end General

/-! ### The comparison of the levels for two complexes -/

section Levels

variable {V W : Type} [Fintype V] [LinearOrder V] [LinearOrder W] {M : Type*} [AddCommGroup M]
  {L L' : JoinComplex V W} {f g : (V → Finset W) → M} {k : ℕ}

theorem level_cellCob_congr (hL : ∀ η, #(supp η) = k → (η ∈ L ↔ η ∈ L')) :
    level k (cellCob L f) = level k (cellCob L' f) := by
  funext η
  by_cases h : #(supp η) = k
  · rw [level_of_eq h, level_of_eq h]
    by_cases hη : η ∈ L
    · rw [cellCob_of_mem hη, cellCob_of_mem ((hL η h).1 hη)]
    · rw [cellCob_of_notMem hη, cellCob_of_notMem fun h' => hη ((hL η h).2 h')]
  · rw [level_of_ne h, level_of_ne h]

omit [LinearOrder V] [LinearOrder W] in
theorem HasLevel.congr (hL : ∀ η, #(supp η) = k → (η ∈ L ↔ η ∈ L')) (h : HasLevel L k f) :
    HasLevel L' k f := fun η hη => h η fun h' => hη ⟨(hL η h'.2).1 h'.1, h'.2⟩

theorem LevelCohomologous.congr (hL : ∀ η, #(supp η) = k → (η ∈ L ↔ η ∈ L'))
    (h : LevelCohomologous L k f g) : LevelCohomologous L' k f g := by
  obtain ⟨l, hl, h⟩ := h
  exact ⟨l, hl.congr hL, by rw [h, level_cellCob_congr hL]⟩

omit [LinearOrder V] [LinearOrder W] in
theorem HasLevel.zsmul (a : ℤ) (h : HasLevel L k f) : HasLevel L k (a • f) := fun η hη => by
  rw [Pi.smul_apply, h η hη, smul_zero]

/-- The coboundary maps cohomologous functions of level `k` to cohomologous functions of level
`k + 1`. -/
theorem LevelCohomologous.cellCob_succ (h : LevelCohomologous L k f g) :
    LevelCohomologous L (k + 1) (level (k + 1) (cellCob L f)) (level (k + 1) (cellCob L g)) := by
  obtain ⟨l, hl, h⟩ := h
  refine ⟨-level (k + 1) (cellCob L l), (hasLevel_level_cellCob l).neg, ?_⟩
  rw [h, map_add, map_add, level_cellCob_level_cellCob hl, map_neg, map_neg]

end Levels

/-! ### The entry `E₂^{m-2,n-2}` -/

section Edge

variable {m : ℕ} [NeZero m] {n : ℕ} {R : Type} [CommRing R] {M : ModuleCat.{0} R} {ω : Fin n}
  {p : ℕ}

theorem topPicture_one_verts (hm : 3 ≤ m) (ht : 3 * 1 < m) :
    (topPicture hm one_pos ht).verts = univ.erase (0 - 1) := by
  ext v
  refine mem_criticalTop.trans ?_
  rw [mem_erase, and_iff_left (mem_univ v), Ne, Fin.ext_iff, val_zero_sub_one (by omega)]
  constructor
  · intro h h'
    exact h 0 one_pos (by omega)
  · intro h j hj h'
    exact h (by omega)

theorem topPicture_one_reps (hm : 3 ≤ m) (ht : 3 * 1 < m) :
    (topPicture hm one_pos ht).reps = {0} := by
  have h : (0 : Fin m) ∈ (topPicture hm one_pos ht).reps := by
    have hv := topPicture_one_verts hm ht
    refine mem_leftEnds.2 ?_
    change 0 ∈ (topPicture hm one_pos ht).verts ∧ 0 - 1 ∉ (topPicture hm one_pos ht).verts ∧
      0 + 1 ∈ (topPicture hm one_pos ht).verts
    have h₀ := val_zero_sub_one (m := m) (by omega)
    rw [hv, zero_add]
    refine ⟨mem_erase.2 ⟨fun h => ?_, mem_univ _⟩, notMem_erase _ _,
      mem_erase.2 ⟨fun h => ?_, mem_univ _⟩⟩
    · rw [← h] at h₀
      simp at h₀
      omega
    · rw [← h, val_one_of_two_le (by omega)] at h₀
      omega
  obtain ⟨a, ha⟩ := card_eq_one.1 (card_topPicture hm one_pos ht).2
  rw [ha] at h ⊢
  rw [mem_singleton.1 h]

/-- The coboundary of the cochain of the picture with the vertices `0, …, m - 2`, on the cells with
full support. -/
theorem level_cellCob_topPicture (hm : 3 ≤ m) (ht : 3 * 1 < m) (hn : 2 ≤ n) (x : M) :
    ∃ e : ℕ, level m (cellCob (cyclePlus m (Fin n)) (picCochain ω (topPicture hm one_pos ht) x)) =
      (-1 : ℤ) ^ e • arcCochain (cyclePlus m (Fin n)) univ ω {0} x := by
  have h₁ := cut_totalCob_arcCochain (L := cyclePlus m (Fin n)) (ω := ω) (M := M)
    (w := (0 - 1 : Fin m)) (S := (topPicture hm one_pos ht).verts)
    (Q := (topPicture hm one_pos ht).reps) hn
    (by rw [topPicture_one_verts]; exact notMem_erase _ _)
    ((topPicture hm one_pos ht).reps_subset.trans fun v hv => (mem_leftEnds.1 hv).1) x
  have h₂ : insert (0 - 1) (topPicture hm one_pos ht).verts = univ := by
    rw [topPicture_one_verts, insert_erase (mem_univ _)]
  rw [h₂, ← picCochain_eq] at h₁
  refine ⟨_, Eq.trans ?_ (h₁.trans (by rw [topPicture_one_reps]))⟩
  funext η
  by_cases hη : η ∈ cyclePlus m (Fin n) ∧ supp η = univ
  · rw [level_of_eq (by rw [hη.2, card_univ, Fintype.card_fin]), cellCob_of_mem hη.1,
      cut_of_mem hη.1 hη.2]
  · rw [cut_of_not hη]
    by_cases hc : #(supp η) = m
    · rw [level_of_eq hc]
      refine cellCob_of_notMem (fun h => hη ⟨h, ?_⟩) _
      exact (card_eq_iff_eq_univ _).1 (by rw [hc, Fintype.card_fin])
    · exact level_of_ne hc _

omit [NeZero m] in
theorem mem_cyclePlus_iff_of_card_eq {k : ℕ} (hk : k < m) (η : Fin m → Finset (Fin n))
    (h : #(supp η) = k) : η ∈ cyclePlus m (Fin n) ↔ η ∈ cycleProper m n :=
  mem_cyclePlus_iff_of_card (h.trans_lt hk)

/-- If the class of the function with the value `x` at `topPicture` comes from the full complex,
then `σ_{0}^S(x)` for `S = V(C_m)` is a coboundary. -/
theorem subsingleton_fullEntry_of_forall (hm : 4 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n)
    (hp : p + 2 = m)
    (h : ∀ x : M, Cohomologous (cyclePlus m (Fin n)) univ
        (arcCochain (cyclePlus m (Fin n)) univ ω {0} x) 0 →
      x ∈ LinearMap.range (signDefect m n R M 1)) :
    Subsingleton (fullEntry m n R M p (n - 2)) := by
  classical
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have ht : 3 * 1 < m := by omega
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  set L := cyclePlus m (Fin n) with hL
  set L' := cycleProper m n with hL'
  obtain ⟨ρ, hρ, hρ'⟩ := exists_suppEntry_map (R := R) (M := M) (q := n - 2) (p := p + 1)
    (L := L) (L' := L')
    (fun _ hη => mem_cyclePlus_iff_of_card (by omega)) fun _ _ h => h.1
  refine subsingleton_of_forall_eq 0 fun y => hρ ?_
  rw [map_zero]
  obtain ⟨⟨z, hz⟩, rfl⟩ := CochainFiltration.surjective_natClass suppFiltration_anti
    d_mem_suppFiltration zero_le_two (Nat.cast_add (p + 1) (n - 2)).symm y
  rw [show ρ _ = _ from hρ' z hz]
  change L.Cell (p + 1 + (n - 2)) → M at z
  have hz' := mem_natZ_transferCochain (L := L) (L' := L')
    (fun _ hη => mem_cyclePlus_iff_of_card (by omega)) (fun _ _ h => h.1) hz
  obtain ⟨c, hc, hd, h₀⟩ := exists_levelCohomologous_of_mem_natZ (ω := ω) hm3 hn hω hz'
  refine (secondClass_eq_zero_iff_arcD hm3 hn hω hc _ _ hz' h₀).2 ?_
  replace hc : HasArcDegree m n M (p + 1) (1 * (n - 2)) c := by rwa [one_mul]
  obtain ⟨b, x, hb, hbx⟩ := exists_sub_arcD_eq_single hm3 hn one_pos ht (by omega) hc
  -- it suffices that the value `x` gives a coboundary
  suffices hx : Cohomologous L univ (arcCochain L univ ω {0} x) 0 by
    obtain ⟨b', hb', hbx'⟩ :=
      (exists_arcD_eq_single_iff (R := R) hm3 hn one_pos ht (by omega) x).2 (h x hx)
    rw [one_mul] at hb hb'
    refine ⟨b + b', fun i hi => ?_, ?_⟩
    · rw [Pi.add_apply, hb i hi, hb' i hi, add_zero]
    · rw [map_add, hbx', ← hbx, add_sub_cancel]
  have hiff₁ := mem_cyclePlus_iff_of_card_eq (m := m) (n := n) (k := p + 1 + 1) (by omega)
  have hiff₀ := mem_cyclePlus_iff_of_card_eq (m := m) (n := n) (k := p + 1) (by omega)
  set g := valueAt z with hg
  obtain ⟨hz₁, hz₂⟩ := mem_natZ_two_iff.1 hz
  -- the cochain and its parts of the levels `m - 1` and `m`
  have hglevel : level (p + 1 + 1) (valueAt (transferCochain R L L' M _ z)) =
      level (p + 1 + 1) g := by
    funext η
    by_cases hη : #(supp η) = p + 1 + 1
    · rw [level_of_eq hη, level_of_eq hη]
      exact valueAt_transferCochain z (hiff₁ η hη).1
    · rw [level_of_ne hη, level_of_ne hη]
  rw [hglevel] at h₀
  have hgL : ∀ η, η ∉ L → g η = 0 := fun η hη => valueAt_of_not _ fun h => hη h.1
  have hgsum : g = level (p + 1 + 1) g + level (p + 1 + 1 + 1) g := by
    funext η
    rw [Pi.add_apply]
    have hle : #(supp η) ≤ m := (card_le_univ _).trans (Fintype.card_fin m).le
    by_cases hη : #(supp η) = p + 1 + 1
    · rw [level_of_eq hη, level_of_ne (by omega), add_zero]
    by_cases hη' : #(supp η) = p + 1 + 1 + 1
    · rw [level_of_ne hη, level_of_eq hη', zero_add]
    · rw [level_of_ne hη, level_of_ne hη', add_zero]
      exact hz₁ η (by omega)
  have hcob : cellCob L g = 0 := funext fun η => hz₂ η
    (((card_le_univ _).trans (Fintype.card_fin m).le).trans hp.symm.le)
  have h₃ : LevelCohomologous L (p + 1 + 1 + 1)
      (level (p + 1 + 1 + 1) (cellCob L (level (p + 1 + 1) g))) 0 := by
    refine ⟨-level (p + 1 + 1 + 1) g, (hasLevel_level hgL).neg, ?_⟩
    rw [zero_add, map_neg, map_neg, eq_neg_iff_add_eq_zero, ← map_add, ← map_add, ← hgsum, hcob,
      map_zero]
  have h₄ := (h₀.congr fun η hη => (hiff₁ η hη).symm).cellCob_succ.symm.trans h₃
  -- the coboundary of the function `b`
  have hb' : HasArcDegree m n M p (1 * (n - 2)) b := hb
  have h₅ : LevelCohomologous L (p + 1 + 1 + 1)
      (level (p + 1 + 1 + 1) (cellCob L (picSum M ω (arcD m n M b)))) 0 := by
    have h₆ := (levelCohomologous_picSum_arcD (ω := ω) hm2 hn hω hb').congr
      fun η hη => (hiff₁ η hη).symm
    rw [← level_cellCob_congr hiff₁] at h₆
    replace h₆ := h₆.cellCob_succ
    have hbl : HasLevel L (p + 1) (picSum M ω b) :=
      hb'.hasLevel.congr fun η hη => (hiff₀ η hη).symm
    have h₇ : cellCob L (level (p + 1 + 1) (cellCob L (picSum M ω b))) = 0 := by
      have h := cellCob_eq_level_add_level hbl
      rw [level_cellCob_congr hiff₀, level_picSum_eq_zero hm2 hb', zero_add] at h
      rw [← h, cellCob_cellCob]
    rw [h₇, map_zero] at h₆
    exact h₆.symm
  -- the difference is the coboundary of the cochain of the picture `topPicture`
  have h₈ : picSum M ω c = picSum M ω (arcD m n M b) +
      picCochain ω (topPicture hm3 one_pos ht) x := by
    rw [← sub_eq_iff_eq_add', ← map_sub, hbx, picSum_apply, sum_eq_single_of_mem _ (mem_univ _)
      fun i _ hi => by rw [Pi.single_eq_of_ne hi, map_zero], Pi.single_eq_same]
  obtain ⟨e, he⟩ := level_cellCob_topPicture (ω := ω) hm3 ht (by omega) x
  have he' : level (p + 1 + 1 + 1) (cellCob L (picCochain ω (topPicture hm3 one_pos ht) x)) =
      (-1 : ℤ) ^ e • arcCochain L univ ω {0} x := by
    rw [show p + 1 + 1 + 1 = m from hp]
    exact he
  have h₉ : LevelCohomologous L (p + 1 + 1 + 1)
      ((-1 : ℤ) ^ e • arcCochain L univ ω {0} x) 0 := by
    rw [h₈, map_add, map_add] at h₄
    obtain ⟨l, hl, h₁⟩ := h₄
    obtain ⟨l', hl', h₂⟩ := h₅
    refine ⟨l - l', hl.sub hl', ?_⟩
    rw [← he']
    rw [h₂, zero_add] at h₁
    rw [zero_add] at h₁ ⊢
    rw [map_sub, map_sub, eq_sub_iff_add_eq', h₁]
  have hs : Supported L univ (arcCochain L univ ω {0} x) := supported_arcCochain _ _
  have hu : #(univ : Finset (Fin m)) = p + 1 + 1 + 1 := by
    rw [card_univ, Fintype.card_fin]
    exact hp.symm
  have hl : HasLevel L (p + 1 + 1 + 1) (arcCochain L univ ω {0} x) := fun η hη =>
    hs η fun h' => hη ⟨h'.1, by rw [h'.2, hu]⟩
  have h₁₀ := (levelCohomologous_iff (hl.zsmul _) hasLevel_zero).1 h₉ univ hu
  rw [map_zsmul, cut_eq_self hs, map_zero] at h₁₀
  have h₁₁ := h₁₀.zsmul ((-1 : ℤ) ^ e)
  rwa [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, smul_zero] at h₁₁

/-- **The converse**: if the entry `E₂^{m-2,n-2}` is zero, then the cochain `σ_{0}^S(x)` for `S =
V(C_m)` is a coboundary only for the multiples `x` of `1 - (-1)^{m (n + 1)}`. -/
theorem mem_range_signDefect_of_subsingleton (hm : 4 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n)
    (hp : p + 2 = m) (hE : Subsingleton (fullEntry m n R M p (n - 2))) (x : M)
    (h : Cohomologous (cyclePlus m (Fin n)) univ
      (arcCochain (cyclePlus m (Fin n)) univ ω {0} x) 0) :
    x ∈ LinearMap.range (signDefect m n R M 1) := by
  classical
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have ht : 3 * 1 < m := by omega
  set L := cyclePlus m (Fin n) with hL
  set L' := cycleProper m n with hL'
  obtain ⟨ρ, hρ, hρ'⟩ := exists_suppEntry_map (R := R) (M := M) (q := n - 2) (p := p)
    (L := L) (L' := L')
    (fun _ hη => mem_cyclePlus_iff_of_card (by omega)) fun _ _ h => h.1
  have hiff₁ := mem_cyclePlus_iff_of_card_eq (m := m) (n := n) (k := p + 1) (by omega)
  set f := topPicture hm3 one_pos ht with hf
  have hc : HasArcDegree m n M p (n - 2) (Pi.single f x) := by
    have := hasArcDegree_single_topPicture (n := n) (M := M) hm3 one_pos ht (by omega : p + 1 + 1 =
        m)
      x
    rwa [one_mul] at this
  have hsum : picSum M ω (Pi.single f x) = picCochain ω f x := by
    rw [picSum_apply, sum_eq_single_of_mem _ (mem_univ _)
      fun i _ hi => by rw [Pi.single_eq_of_ne hi, map_zero], Pi.single_eq_same]
  have hsize : ∀ η, size η ≠ p + (n - 2) + 1 → picCochain ω f x η = 0 := fun η hη => by
    rw [← hsum]
    exact hc.size_eq (by omega) hη
  have hfl : HasLevel L (p + 1) (picCochain ω f x) := by
    rw [← hsum]
    exact hc.hasLevel.congr fun η hη => (hiff₁ η hη).symm
  -- the coboundary of the cochain of `topPicture` is a coboundary on the cells with full support
  obtain ⟨e, he⟩ := level_cellCob_topPicture (ω := ω) hm3 ht (by omega) x
  have he' : level (p + 1 + 1) (cellCob L (picCochain ω f x)) =
      (-1 : ℤ) ^ e • arcCochain L univ ω {0} x := by
    rw [show p + 1 + 1 = m from hp]
    exact he
  have hu : #(univ : Finset (Fin m)) = p + 1 + 1 := by
    rw [card_univ, Fintype.card_fin]
    exact hp.symm
  have hs : Supported L univ (arcCochain L univ ω {0} x) := supported_arcCochain _ _
  have hl : HasLevel L (p + 1 + 1) (arcCochain L univ ω {0} x) := fun η hη =>
    hs η fun h' => hη ⟨h'.1, by rw [h'.2, hu]⟩
  have h₁ : LevelCohomologous L (p + 1 + 1) (level (p + 1 + 1) (cellCob L (picCochain ω f x)))
      0 := by
    rw [he']
    refine (levelCohomologous_iff (hl.zsmul _) hasLevel_zero).2 fun S hS => ?_
    obtain rfl : S = univ := (card_eq_iff_eq_univ _).1 (by
      rw [hS, Fintype.card_fin]
      exact hp)
    rw [map_zsmul, cut_eq_self hs, map_zero]
    have h' := h.zsmul ((-1 : ℤ) ^ e)
    rwa [smul_zero] at h'
  have hsize' : ∀ η, size η ≠ p + (n - 2) + 1 + 1 →
      level (p + 1 + 1) (cellCob L (picCochain ω f x)) η = 0 := by
    rw [← sizePart_eq_self hsize, ← sizePart_cellCob, ← sizePart_level]
    exact fun η hη => sizePart_of_ne hη _
  obtain ⟨l, hl, hls, h₂⟩ := h₁.exists_sizePart hsize' fun _ _ => rfl
  rw [zero_add] at h₂
  -- the cocycle
  set g := picCochain ω f x - l with hg
  have hgl : ∀ η, ¬ (η ∈ L ∧ size η = p + (n - 2) + 1) → g η = 0 := by
    intro η hη
    change picCochain ω f x η - l η = 0
    by_cases h' : size η = p + (n - 2) + 1
    · have hη' : η ∉ L := fun h'' => hη ⟨h'', h'⟩
      rw [hfl η fun h => hη' h.1, hl η fun h => hη' h.1, sub_zero]
    · rw [hsize η h', hls η h', sub_zero]
  have hval : valueAt (fun η : L.Cell (p + (n - 2)) => g η.1) = g := valueAt_comp_val hgl
  have hfcob : level (p + 1) (cellCob L (picCochain ω f x)) = 0 := by
    rw [level_cellCob_congr hiff₁, ← hsum]
    exact level_picSum_eq_zero hm2 hc
  have hlcob : level (p + 1 + 1 + 1) (cellCob L l) = 0 := by
    funext η
    refine level_of_ne (fun h' => ?_) _
    have : #(supp η) ≤ m := (card_le_univ _).trans (Fintype.card_fin m).le
    omega
  have hgcob : cellCob L g = 0 := by
    rw [hg, map_sub, cellCob_eq_level_add_level hfl, hfcob, zero_add, cellCob_eq_level_add_level hl,
      hlcob, add_zero, h₂, sub_self]
  have hz : (fun η : L.Cell (p + (n - 2)) => g η.1) ∈
      CochainFiltration.natZ (suppFiltration R L M) 2 p (p + (n - 2)) := by
    refine mem_natZ_two_iff.2 ⟨fun η hη => ?_, fun η _ => ?_⟩
    · rw [hval]
      change picCochain ω f x η - l η = 0
      rw [hfl η fun h => by omega, hl η fun h => by omega, sub_zero]
    · rw [hval, hgcob]
      rfl
  have hz' := mem_natZ_transferCochain (L := L) (L' := L')
    (fun _ hη => mem_cyclePlus_iff_of_card (by omega)) (fun _ _ h => h.1) hz
  have h₃ : secondClass R L' M (Nat.cast_add p (n - 2)).symm ⟨_, hz'⟩ = 0 := by
    rw [← hρ' _ hz, ← map_zero ρ]
    exact congrArg ρ (Subsingleton.elim (α := fullEntry m n R M p (n - 2)) _ _)
  have h₄ : level (p + 1) (valueAt (transferCochain R L L' M _ fun η : L.Cell (p + (n - 2)) =>
      g η.1)) = picSum M ω (Pi.single f x) := by
    rw [hsum]
    funext η
    by_cases hη : #(supp η) = p + 1
    · rw [level_of_eq hη, valueAt_transferCochain _ (hiff₁ η hη).1, hval]
      change picCochain ω f x η - l η = _
      rw [hl η fun h => by omega, sub_zero]
    · rw [level_of_ne hη, hfl η fun h => hη h.2]
  have h₅ := (secondClass_eq_zero_iff_arcD hm3 hn hω hc _ _ hz' (h₄ ▸ ⟨0, hasLevel_zero, by
    rw [map_zero, map_zero, add_zero]⟩)).1 h₃
  refine (exists_arcD_eq_single_iff hm3 hn one_pos ht (p := p) (by omega) x).1 ?_
  rwa [one_mul]

/-- The entry `E₂^{3,n-2}` for `Hom₊(C_5, K_n)` is zero. -/
theorem subsingleton_fullEntry_five (hn : 3 ≤ n) : Subsingleton (fullEntry 5 n R M 3 (n - 2)) := by
  refine subsingleton_suppEntry_of_homology (by rw [Fintype.card_fin]) (by omega)
    (subsingleton_homology_cyclePlus (k := 1) (Or.inl rfl) (by omega) (by omega) M) fun a b ha
        hab => ?_
  refine subsingleton_fullEntry (by omega) ?_
  by_cases hd : n - 2 ∣ b
  · obtain ⟨t, rfl⟩ := hd
    rw [mul_comm]
    have ht0 : t ≠ 0 := by
      rintro rfl
      omega
    have ht1 : t ≠ 1 := by
      rintro rfl
      omega
    exact subsingleton_secondEntry_of_row (by omega) hn (by omega) (by omega) (by omega)
  · exact subsingleton_secondEntry_of_not_dvd (by omega) hn hd

/-- **The entry `E₂^{m-2,n-2}`** of the spectral sequence for the full complex `Hom₊(C_m, K_n)` is
zero for all `m ≥ 4` and `n ≥ 3`. -/
theorem subsingleton_fullEntry_edge (hm : 4 ≤ m) (hn : 3 ≤ n) (hp : p + 2 = m) :
    Subsingleton (fullEntry m n R M p (n - 2)) := by
  let ω : Fin n := ⟨n - 1, by omega⟩
  have hω : ω.val + 1 = n := Nat.sub_add_cancel (by omega)
  refine subsingleton_fullEntry_of_forall (ω := ω) hm hn hω hp fun x hx => ?_
  rcases Nat.even_or_odd m with hme | hmo
  · rw [eq_zero_of_cohomologous_of_even (by omega) hme hn x hx]
    exact zero_mem _
  · have hm5 : 5 ≤ m := by
      obtain ⟨k, hk⟩ := hmo
      omega
    have h₁ := cohomologous_zero_of_hom (by omega) (by omega) (by omega) (foldCycle hm5 hmo)
      (foldCycle_zero hm5 hmo) (foldCycle_one hm5 hmo) x hx
    have h₂ := mem_range_signDefect_of_subsingleton (R := R) (p := 3) (by omega) hn hω rfl
      (subsingleton_fullEntry_five hn) x h₁
    rcases Nat.even_or_odd n with hne | hno
    · rw [signDefect_of_odd (by
        obtain ⟨k, hk⟩ := hmo
        obtain ⟨j, hj⟩ := hne
        exact Odd.mul ⟨k + 1, by omega⟩ ⟨j, by omega⟩)]
      rwa [signDefect_of_odd (by
        obtain ⟨j, hj⟩ := hne
        exact Odd.mul ⟨3, by omega⟩ ⟨j, by omega⟩)] at h₂
    · have hn1 : Even (n + 1) := hno.add_one
      rw [signDefect_of_even (hn1.mul_left _)] at h₂ ⊢
      exact h₂

end Edge

end TopComb.JoinComplex
