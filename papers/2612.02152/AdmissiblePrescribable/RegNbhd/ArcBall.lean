module

public import AdmissiblePrescribable.RegNbhd.Arc
public import AdmissiblePrescribable.RegNbhd.ConeNbhd

@[expose] public section

/-!
# Small sublevel sets around a point or an arc are balls (C3(b))

Let `ψ ≥ 0` be PL on the cube `I^m` and vanish exactly on `A ⊆ int I^m`, a point or a PL arc.
Then the small sublevel sets `{u ∈ I^m | ψ u ≤ ε}` are PL `m`-balls in the interior of the cube,
with interior `{ψ < ε}` (`sublevelBalls_of_isPLBallIn`). By the comparison lemma
(`SublevelBalls.of_zero_iff`) it suffices to exhibit one such function with zero set `A`:
* a point: the sup distance to it, a box function;
* a straight segment: a box function in a frame along the segment (`sublevelBalls_segment`);
* an arc in `ℝ^(n+2)`: straighten it by a supported PL move `Θ` (`exists_straighten`) and pull
  the segment's box function back along `Θ` (`SublevelBalls.comp_move`);
* an arc in `ℝ¹`: it is an interval.
-/

noncomputable section

open Set Filter Topology Metric

namespace AdmissiblePrescribable.RegNbhd

theorem isConvexPolyhedron_unitCube (m : ℕ) : TauCeti.IsConvexPolyhedron (unitCube m) := by
  rw [unitCube, ← pi_univ_Icc]
  exact TauCeti.isConvexPolyhedron_pi_Icc 0 1

/-- **Sublevel balls along a supported move.** -/
theorem SublevelBalls.comp_move {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    {Θ Θ' : (Fin m → ℝ) → Fin m → ℝ} (hΘ : IsSuppMove (interior (unitCube m)) Θ Θ')
    (hB : SublevelBalls (unitCube m) ψ) (hψ : TauCeti.IsPiecewiseAffineOn (ψ ∘ Θ) (unitCube m))
    (hn : ∀ x ∈ unitCube m, 0 ≤ ψ (Θ x))
    (hZ : ∀ x ∈ unitCube m, ψ (Θ x) = 0 → x ∈ interior (unitCube m)) :
    SublevelBalls (unitCube m) (ψ ∘ Θ) := by
  have hcube : MapsTo Θ (unitCube m) (unitCube m) := hΘ.mapsTo_of_subset interior_subset
  have hcube' : MapsTo Θ' (unitCube m) (unitCube m) := hΘ.symm.mapsTo_of_subset interior_subset
  filter_upwards [hB, eventually_interior_sublevel (isCompact_unitCube m)
    (isConvexPolyhedron_unitCube m) hψ hn hZ] with ε hε hI
  obtain ⟨⟨φ, hφ, hφinj, hφim, hφint⟩, -, hint⟩ := hε
  refine ⟨?_, hI⟩
  have himg : ∀ {p : ℝ → Prop}, Θ' '' {y | y ∈ unitCube m ∧ p (ψ y)} =
      {x | x ∈ unitCube m ∧ p ((ψ ∘ Θ) x)} := by
    intro p
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hpy⟩, rfl⟩
      exact ⟨hcube' hy, by simpa [Function.comp_apply, hΘ.right] using hpy⟩
    · rintro ⟨hx, hpx⟩
      exact ⟨Θ x, ⟨hcube hx, hpx⟩, hΘ.left x⟩
  have hφP : MapsTo φ (unitCube m) (unitCube m) := fun u hu =>
    (hφim ▸ mem_image_of_mem φ hu).1
  refine ⟨Θ' ∘ φ, (hΘ.pl'.mono (subset_univ _)).comp hφ hφP,
    (Function.LeftInverse.injective hΘ.right).comp_injOn hφinj, ?_, ?_⟩
  · rw [image_comp, hφim]
    exact himg (p := (· ≤ ε))
  · rw [image_comp, hφint, hint, hI.2]
    exact himg (p := (· < ε))

section Segment

variable {n : ℕ}

/-- **A straight segment in the interior of the cube.** -/
theorem sublevelBalls_segment {p q : Fin (n + 2) → ℝ} (hpq : p ≠ q)
    (hseg : segment ℝ p q ⊆ interior (unitCube (n + 2))) :
    ∃ ψ : (Fin (n + 2) → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn ψ univ ∧ (∀ x, 0 ≤ ψ x) ∧
      (∀ x, ψ x = 0 ↔ x ∈ segment ℝ p q) ∧ SublevelBalls (unitCube (n + 2)) ψ := by
  obtain ⟨B, hB⟩ := exists_linearEquiv_castLE (v := ![q - p]) (by omega)
    (by rw [linearIndependent_unique_iff]; simpa [sub_eq_zero] using hpq.symm)
  have hBe0 : B e0 = q - p := by simpa [e0] using hB 0
  set T : (Fin (n + 2) → ℝ) ≃ᴬ[ℝ] (Fin (n + 2) → ℝ) := AffineEquiv.toContinuousAffineEquiv
    (((AffineEquiv.constVAdd ℝ _ (-p)).trans B.symm.toAffineEquiv).trans
      (AffineEquiv.constVAdd ℝ _ (-((1 / 2 : ℝ) • e0))))
  have hT : ∀ x, T x = -((1 / 2 : ℝ) • e0) + B.symm (-p + x) := fun x => by simp [T]
  set c : Fin (n + 2) → ℝ := (1 / 2 : ℝ) • e0
  have hc : ∀ i, 0 ≤ c i := fun i => by
    by_cases hi : i = 0
    · subst hi; simp [c, e0]
    · simp [c, e0_apply_ne hi]
  have hzero : ∀ x, T x ∈ Icc (-c) c ↔ x ∈ segment ℝ p q := by
    intro x
    rw [segment_eq_image_lineMap]
    constructor
    · intro hx
      set y := T x
      have hy0 : ∀ i, i ≠ 0 → y i = 0 := fun i hi =>
        le_antisymm (by simpa [c, e0_apply_ne hi] using hx.2 i)
          (by simpa [c, e0_apply_ne hi] using hx.1 i)
      have h1 : B.symm (x - p) = y + c := by
        have := hT x
        rw [show x - p = -p + x by abel]
        change B.symm (-p + x) = T x + c
        rw [this]
        abel
      have hyB : B.symm (x - p) = (y 0 + 1 / 2) • e0 := by
        rw [h1]
        funext i
        by_cases hi : i = 0
        · subst hi
          simp [c, e0]
        · simp [c, e0_apply_ne hi, hy0 i hi]
      have hy0' : -(1 / 2) ≤ y 0 ∧ y 0 ≤ 1 / 2 := by
        constructor
        · simpa [c, e0] using hx.1 0
        · simpa [c, e0] using hx.2 0
      refine ⟨y 0 + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have := congrArg B hyB
      rw [B.apply_symm_apply, map_smul, hBe0] at this
      rw [AffineMap.lineMap_apply_module', ← this]
      abel
    · rintro ⟨s, hs, rfl⟩
      have hxs : T (AffineMap.lineMap p q s) = (s - 1 / 2) • e0 := by
        rw [hT, AffineMap.lineMap_apply_module', show -p + (s • (q - p) + p) = s • (q - p) by
          abel, map_smul, ← hBe0, B.symm_apply_apply, sub_smul]
        abel
      rw [hxs]
      constructor
      · intro i
        by_cases hi : i = 0
        · subst hi
          simp [c, e0]
          linarith [hs.1]
        · simp [c, e0_apply_ne hi]
      · intro i
        by_cases hi : i = 0
        · subst hi
          simp [c, e0]
          linarith [hs.2]
        · simp [c, e0_apply_ne hi]
  refine ⟨boxFn T c, isPiecewiseAffineOn_boxFn T c univ, boxFn_nonneg T c, fun x => ?_,
    sublevelBalls_boxFn T c hc fun x hx => hseg ((hzero x).1 hx)⟩
  rw [boxFn_eq_zero_iff, hzero]

/-- **A PL arc is a simple polygonal arc.** -/
theorem exists_arcList {A : Set (Fin (n + 2) → ℝ)} (hA : IsPLBallIn 1 A) :
    ∃ l : List (Fin (n + 2) → ℝ), 2 ≤ l.length ∧ SimpleArc l ∧ arcSet l = A := by
  classical
  obtain ⟨φ, hφ, hinj, rfl⟩ := hA
  set γ : ℝ → Fin (n + 2) → ℝ := fun t => φ (fun _ => t)
  have hemb : MapsTo (fun t : ℝ => (fun _ : Fin 1 => t)) (Icc 0 1) (unitCube 1) :=
    fun t ht => ⟨fun _ => ht.1, fun _ => ht.2⟩
  have hγ : TauCeti.IsPiecewiseAffineOn γ (Icc 0 1) :=
    hφ.comp (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
      _) hemb
  have hγinj : InjOn γ (Icc 0 1) := fun s hs t ht h =>
    congrFun (hinj (hemb hs) (hemb ht) h) 0
  have himage : φ '' unitCube 1 = γ '' Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u 0, ⟨hu.1 0, hu.2 0⟩, ?_⟩
      simp only [γ]
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, hemb ht, rfl⟩
  obtain ⟨B, h0, -, -, -, h1, hBI, hBaff⟩ := ConeDisk.exists_breakpoints hγ
  have key : ∀ k, ∀ b ∈ B, (B.filter (· < b)).card = k →
      ∃ rest, SimpleArc (γ b :: rest) ∧ arcSet (γ b :: rest) = γ '' Icc 0 b ∧
        (0 < b → rest ≠ []) := by
    intro k
    induction k with
    | zero =>
      intro b hb hcard
      have hb0 : b = 0 := by
        by_contra hne
        have hpos : 0 < b := lt_of_le_of_ne (hBI b hb).1 (Ne.symm hne)
        have : (0 : ℝ) ∈ B.filter (· < b) := Finset.mem_filter.2 ⟨h0, hpos⟩
        rw [Finset.card_eq_zero.1 hcard] at this
        simp at this
      subst hb0
      exact ⟨[], trivial, by simp [arcSet], fun h => absurd h (lt_irrefl _)⟩
    | succ k ih =>
      intro b hb hcard
      have hne : (B.filter (· < b)).Nonempty := Finset.card_pos.1 (by omega)
      set a := (B.filter (· < b)).max' hne
      have ha := Finset.mem_filter.1 ((B.filter (· < b)).max'_mem hne)
      have hcons : ∀ r ∈ B, r ≤ a ∨ b ≤ r := fun r hr => by
        rcases lt_or_ge r b with hrb | hrb
        · exact Or.inl ((B.filter (· < b)).le_max' r (Finset.mem_filter.2 ⟨hr, hrb⟩))
        · exact Or.inr hrb
      have hcard' : (B.filter (· < a)).card = k := by
        have : B.filter (· < a) = (B.filter (· < b)).erase a := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hr, hra⟩
            exact ⟨hra.ne, hr, hra.trans ha.2⟩
          · rintro ⟨hra, hr, hrb⟩
            exact ⟨hr, lt_of_le_of_ne ((B.filter (· < b)).le_max' r
              (Finset.mem_filter.2 ⟨hr, hrb⟩)) hra⟩
        rw [this, Finset.card_erase_of_mem ((B.filter (· < b)).max'_mem hne), hcard]
        rfl
      obtain ⟨rest, hsr, harc, -⟩ := ih a ha.1 hcard'
      obtain ⟨Aff, hAff⟩ := hBaff a ha.1 b hb ha.2 hcons
      have hseg : segment ℝ (γ b) (γ a) = γ '' Icc a b := by
        rw [hAff.image_eq, ← segment_eq_Icc ha.2.le]
        have := image_segment ℝ Aff.toAffineMap a b
        refine Eq.trans ?_ this.symm
        rw [segment_symm]
        show segment ℝ (γ a) (γ b) = segment ℝ (Aff a) (Aff b)
        rw [hAff ⟨le_rfl, ha.2.le⟩, hAff ⟨ha.2.le, le_rfl⟩]
      have ha0 : 0 ≤ a := (hBI a ha.1).1
      have hb1 : b ≤ 1 := (hBI b hb).2
      refine ⟨γ a :: rest, ⟨fun h => ha.2.ne' (hγinj ⟨ha0.trans ha.2.le, hb1⟩
        ⟨ha0, ha.2.le.trans hb1⟩ h), hsr, fun x hx hxa => ?_⟩, ?_, fun _ => List.cons_ne_nil _ _⟩
      · rw [hseg] at hx
        rw [harc] at hxa
        obtain ⟨s, hs, rfl⟩ := hx
        obtain ⟨s', hs', hss'⟩ := hxa
        have := hγinj ⟨hs'.1, hs'.2.trans (ha.2.le.trans hb1)⟩ ⟨ha0.trans hs.1, hs.2.trans hb1⟩
          hss'
        have hsa : s = a := le_antisymm (this ▸ hs'.2) hs.1
        rw [hsa]
      · rw [arcSet_cons_cons, hseg, harc, union_comm, ← image_union, Icc_union_Icc_eq_Icc ha0
          ha.2.le]
  obtain ⟨rest, hsr, harc, hne⟩ := key _ 1 h1 rfl
  refine ⟨γ 1 :: rest, ?_, hsr, by rw [harc, himage]⟩
  obtain ⟨r, rest', rfl⟩ := List.exists_cons_of_ne_nil (hne one_pos)
  simp

end Segment

/-- **Small sublevel sets around a point or an arc are balls.** -/
theorem sublevelBalls_of_isPLBallIn {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ : TauCeti.IsPiecewiseAffineOn ψ (unitCube m)) (hn : ∀ x ∈ unitCube m, 0 ≤ ψ x)
    {A : Set (Fin m → ℝ)} (hZ : ∀ x ∈ unitCube m, ψ x = 0 ↔ x ∈ A)
    (hA : ∃ j ≤ 1, IsPLBallIn j A) (hAi : A ⊆ interior (unitCube m)) :
    SublevelBalls (unitCube m) ψ := by
  suffices h : ∃ ψ₂ : (Fin m → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn ψ₂ (unitCube m) ∧
      (∀ x ∈ unitCube m, 0 ≤ ψ₂ x) ∧ (∀ x ∈ unitCube m, ψ₂ x = 0 ↔ x ∈ A) ∧
      SublevelBalls (unitCube m) ψ₂ by
    obtain ⟨ψ₂, h₂, hn₂, hZ₂, hB₂⟩ := h
    exact SublevelBalls.of_zero_iff (isCompact_unitCube m) (isConvexPolyhedron_unitCube m) hψ
      h₂ hn hn₂ (fun x hx => (hZ x hx).trans (hZ₂ x hx).symm)
      (fun x hx h => hAi ((hZ x hx).1 h)) hB₂
  obtain ⟨j, hj, hAj⟩ := hA
  interval_cases j
  · -- a point: the sup distance to it
    obtain ⟨φ, -, -, rfl⟩ := hAj
    set z := φ 0
    have hA : φ '' unitCube 0 = {z} := by
      ext x
      constructor
      · rintro ⟨u, -, rfl⟩
        rw [Subsingleton.elim u 0]
        rfl
      · rintro rfl
        exact ⟨0, ⟨fun i => i.elim0, fun i => i.elim0⟩, rfl⟩
    rw [hA] at hAi ⊢
    set T := scaleShift 1 one_ne_zero (-z)
    have hTz : ∀ x, T x ∈ Icc (-0) 0 ↔ x = z := fun x => by
      rw [scaleShift_apply, one_smul, neg_zero, Icc_self, mem_singleton_iff, add_neg_eq_zero]
    refine ⟨boxFn T 0, isPiecewiseAffineOn_boxFn T 0 _, fun x _ => boxFn_nonneg T 0 x,
      fun x _ => by rw [boxFn_eq_zero_iff, hTz]; rfl,
      sublevelBalls_boxFn T 0 (fun _ => le_rfl) fun x hx => hAi ((hTz x).1 hx)⟩
  · cases m with
    | zero =>
      exfalso
      obtain ⟨φ, -, hinj, -⟩ := hAj
      have := hinj (show (fun _ => 0 : Fin 1 → ℝ) ∈ unitCube 1 from ⟨fun _ => le_rfl,
        fun _ => zero_le_one⟩) (show (fun _ => 1 : Fin 1 → ℝ) ∈ unitCube 1 from
        ⟨fun _ => zero_le_one, fun _ => le_rfl⟩) (Subsingleton.elim _ _)
      have := congrFun this 0
      norm_num at this
    | succ m =>
      cases m with
      | zero =>
        -- an arc in `ℝ¹` is an interval
        obtain ⟨φ, hφ, hinj, rfl⟩ := hAj
        set g : ℝ → ℝ := fun t => φ (fun _ => t) 0
        have hemb : MapsTo (fun t : ℝ => (fun _ : Fin 1 => t)) (Icc 0 1) (unitCube 1) :=
          fun t ht => ⟨fun _ => ht.1, fun _ => ht.2⟩
        have hgc : ContinuousOn g (Icc 0 1) :=
          ((continuous_apply 0).comp_continuousOn hφ.continuousOn).comp
            (Continuous.continuousOn (by fun_prop)) hemb
        have himg := ContinuousOn.image_Icc zero_le_one hgc
        set α := sInf (g '' Icc 0 1)
        set β := sSup (g '' Icc 0 1)
        have hgi : ∀ x : Fin 1 → ℝ, x = fun _ => x 0 := fun x => funext fun i => by
          rw [Subsingleton.elim i 0]
        have hA : ∀ x : Fin 1 → ℝ, x ∈ φ '' unitCube 1 ↔ x 0 ∈ Icc α β := by
          intro x
          rw [← himg]
          constructor
          · rintro ⟨u, hu, rfl⟩
            refine ⟨u 0, ⟨hu.1 0, hu.2 0⟩, ?_⟩
            simp only [g]
            rw [← hgi u]
          · rintro ⟨t, ht, htx⟩
            refine ⟨_, hemb ht, ?_⟩
            rw [hgi (φ _), hgi x]
            funext i
            exact htx
        set T := scaleShift 1 one_ne_zero (-(fun _ => (α + β) / 2))
        set c : Fin 1 → ℝ := fun _ => (β - α) / 2
        have hαβ : α ≤ β := by
          have := himg ▸ mem_image_of_mem g (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
          exact this.1.trans this.2
        have hTA : ∀ x, T x ∈ Icc (-c) c ↔ x ∈ φ '' unitCube 1 := fun x => by
          rw [hA, scaleShift_apply, one_smul]
          simp only [Set.mem_Icc, Pi.le_def, Pi.add_apply, Pi.neg_apply, c]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨by linarith [h1 0], by linarith [h2 0]⟩
          · rintro ⟨h1, h2⟩
            exact ⟨fun i => by rw [Subsingleton.elim i 0]; linarith, fun i => by
              rw [Subsingleton.elim i 0]; linarith⟩
        refine ⟨boxFn T c, isPiecewiseAffineOn_boxFn T c _, fun x _ => boxFn_nonneg T c x,
          fun x _ => by rw [boxFn_eq_zero_iff, hTA],
          sublevelBalls_boxFn T c (fun _ => by simp only [c]; linarith) fun x hx =>
            hAi ((hTA x).1 hx)⟩
      | succ n =>
        -- straighten the arc, then use the box function of the segment
        obtain ⟨l, hl, hsl, rfl⟩ := exists_arcList hAj
        obtain ⟨k, hk⟩ : ∃ k, l.length = k + 2 := ⟨l.length - 2, by omega⟩
        obtain ⟨Θ, Θ', hΘ, p, q, hpq, himg⟩ :=
          exists_straighten isOpen_interior k l hk hsl hAi
        have hseg : segment ℝ p q ⊆ interior (unitCube (n + 2)) := by
          rw [← himg]
          rintro _ ⟨x, hx, rfl⟩
          exact hΘ.mapsTo (hAi hx)
        obtain ⟨ψs, hψs, hns, hZs, hBs⟩ := sublevelBalls_segment hpq hseg
        have hZΘ : ∀ x, ψs (Θ x) = 0 ↔ x ∈ arcSet l := fun x => by
          rw [hZs, ← himg]
          exact ⟨fun ⟨y, hy, hyx⟩ => hΘ.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
        refine ⟨ψs ∘ Θ, (hψs.comp hΘ.pl (mapsTo_univ _ _)).mono (subset_univ _),
          fun x _ => hns _, fun x _ => hZΘ x, SublevelBalls.comp_move hΘ hBs
            ((hψs.comp hΘ.pl (mapsTo_univ _ _)).mono (subset_univ _)) (fun x _ => hns _)
            fun x _ h => hAi ((hZΘ x).1 h)⟩

end AdmissiblePrescribable.RegNbhd
