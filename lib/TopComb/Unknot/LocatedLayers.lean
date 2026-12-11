module

public import TopComb.Unknot.BallCollapse

@[expose] public section

/-!
# Layers of a prism region over an adapted base (located collapses)

The prism version of `exists_sweep_layers` (BallCollapse.lean): the box `Q × [lo, hi]` is
replaced by the region `{(y, t) | y ∈ Q, g glo y ≤ t ≤ g ghi y}` between two of the graphs.

`exists_prism_layers`: let `Q` be a cell, `g` and `a` finite families of affine functions on `F`,
and `glo`, `ghi` two of the `g` with `g glo ≤ g ghi` on `Q`. Then the region is the union of its
bottom graph and finitely many prism cells `cell (β i) (γ i) (s i)`, ranked by `rk`, such that
* each kept part lies in the bottom graph and in cells of lower rank;
* each free part misses the cells of no larger rank, and lies strictly above the bottom;
* each cell lies on one side of every graph `t = g φ y`, witnessed strictly at a point;
* over each simplex `s i`, each `a k` is `≤ 0` on `conv (s i)` or `> 0` on its open face.

The proof follows `exists_sweep_layers` (same base triangulation, same sorted layers). Over a
face where the two bounding graphs agree there are no layers; points over it lie on the bottom.
-/

noncomputable section

open Set Finset

namespace TopComb

universe u

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The region between the graphs of `lo` and `hi` over `Q`. -/
def prismRegion (Q : Set F) (lo hi : F →ᵃ[ℝ] ℝ) : Set (F × ℝ) :=
  {q | q.1 ∈ Q ∧ lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1}

/-- **Layers of a prism region over an adapted base.** -/
theorem exists_prism_layers {Q : Set F} (hQ : IsConvexCell Q)
    {Γ Λ : Type*} [Finite Γ] [Finite Λ] (g : Γ → F →ᵃ[ℝ] ℝ) (a : Λ → F →ᵃ[ℝ] ℝ)
    (glo ghi : Γ) (hgle : ∀ y ∈ Q, g glo y ≤ g ghi y) :
    ∃ (ι : Type u) (_ : Finite ι) (s : ι → Finset F) (β γ : ι → F →ᵃ[ℝ] ℝ) (rk : ι → ℕ),
      (∀ i, AffineIndependent ℝ ((↑) : s i → F)) ∧ (∀ i, (s i).Nonempty) ∧
      (∀ i, ∀ y ∈ convexHull ℝ (s i : Set F), β i y ≤ γ i y) ∧
      (∀ i, ∀ y ∈ openHull (s i), β i y < γ i y) ∧
      (∀ i, cell (β i) (γ i) (s i) ⊆ prismRegion Q (g glo) (g ghi)) ∧
      (prismRegion Q (g glo) (g ghi) ⊆
        {q | q.2 = g glo q.1} ∪ ⋃ i, cell (β i) (γ i) (s i)) ∧
      (∀ i, cellKept (β i) (γ i) (s i) ⊆
        {q | q.2 = g glo q.1} ∪ ⋃ (j) (_ : rk j < rk i), cell (β j) (γ j) (s j)) ∧
      (∀ i j, j ≠ i → rk j ≤ rk i →
        (cell (β i) (γ i) (s i) \ cellKept (β i) (γ i) (s i)) ∩ cell (β j) (γ j) (s j) = ∅) ∧
      (∀ i, ∀ q ∈ cell (β i) (γ i) (s i) \ cellKept (β i) (γ i) (s i), g glo q.1 < q.2) ∧
      (∀ i, ∃ q₀ ∈ cell (β i) (γ i) (s i), q₀.1 ∈ openHull (s i) ∧
        ∀ φ, ((∀ q ∈ cell (β i) (γ i) (s i), q.2 ≤ g φ q.1) ∧ q₀.2 < g φ q₀.1) ∨
          ((∀ q ∈ cell (β i) (γ i) (s i), g φ q.1 ≤ q.2) ∧ g φ q₀.1 < q₀.2)) ∧
      ∀ i k, (∀ y ∈ convexHull ℝ (s i : Set F), a k y ≤ 0) ∨
        ∀ y ∈ openHull (s i), 0 < a k y := by
  classical
  have := Fintype.ofFinite Γ
  -- the adapted base triangulation
  let H : (Γ × Γ) ⊕ (Λ ⊕ Λ) → Set F := Sum.elim (fun p => {y | g p.1 y ≤ g p.2 y})
    (Sum.elim (fun k => {y | a k y ≤ 0}) (fun k => {y | 0 ≤ a k y}))
  have hH : ∀ j, TauCeti.IsConvexPolyhedron (H j) := by
    rintro ((⟨φ, ψ⟩) | (k | k))
    · convert isConvexPolyhedron_le_zero (g φ - g ψ) using 1
      ext y
      simp [H]
    · exact isConvexPolyhedron_le_zero (a k)
    · convert isConvexPolyhedron_le_zero (-a k) using 1
      ext y
      simp [H]
  obtain ⟨L, hLf, hLQ, hLad⟩ := exists_triangulation_adapted hQ hH
  have : Finite L.faces := hLf.to_subtype
  have hy0 : ∀ s : L.faces, ∃ y, y ∈ openHull (s : Finset F) := fun s =>
    nonempty_openFace (L.indep s.2) (L.nonempty_of_mem_faces s.2)
  choose ys hys using hy0
  have hysc : ∀ s : L.faces, ys s ∈ convexHull ℝ ((s : Finset F) : Set F) := fun s =>
    openFace_subset _ (hys s)
  have hysQ : ∀ s : L.faces, ys s ∈ Q := fun s =>
    hLQ ▸ Geometry.SimplicialComplex.convexHull_subset_space s.2 (hysc s)
  have O1 : ∀ (s : L.faces) φ ψ, g φ (ys s) ≤ g ψ (ys s) →
      ∀ y ∈ convexHull ℝ ((s : Finset F) : Set F), g φ y ≤ g ψ y := fun s φ ψ h =>
    hLad s s.2 (Sum.inl (φ, ψ)) ⟨ys s, hys s, h⟩
  have O2 : ∀ (s : L.faces) φ ψ, g φ (ys s) < g ψ (ys s) →
      ∀ y ∈ openHull (s : Finset F), g φ y < g ψ y := fun s φ ψ h y hy => by
    by_contra hc
    have h' := hLad s s.2 (Sum.inl (ψ, φ)) ⟨y, hy, not_lt.1 hc⟩ (hysc s)
    exact absurd h' (not_le.2 h)
  -- the sorted values of the graphs between `glo` and `ghi` at `ys s`
  let lo : L.faces → ℝ := fun s => g glo (ys s)
  let hi : L.faces → ℝ := fun s => g ghi (ys s)
  have hlh : ∀ s, lo s ≤ hi s := fun s => hgle _ (hysQ s)
  let V : L.faces → Finset ℝ := fun s =>
    (Finset.univ.filter fun φ => lo s ≤ g φ (ys s) ∧ g φ (ys s) ≤ hi s).image
      fun φ => g φ (ys s)
  have hVmem : ∀ s v, v ∈ V s ↔ ∃ φ, (lo s ≤ g φ (ys s) ∧ g φ (ys s) ≤ hi s) ∧
      g φ (ys s) = v := fun s v => by simp [V]
  have hloV : ∀ s, lo s ∈ V s := fun s => (hVmem s _).2 ⟨glo, ⟨le_rfl, hlh s⟩, rfl⟩
  have hhiV : ∀ s, hi s ∈ V s := fun s => (hVmem s _).2 ⟨ghi, ⟨hlh s, le_rfl⟩, rfl⟩
  set n : L.faces → ℕ := fun s => (V s).card with hn
  have hn1 : ∀ s, 1 ≤ n s := fun s => Finset.card_pos.2 ⟨_, hloV s⟩
  have hnΓ : ∀ s, n s ≤ Fintype.card Γ := fun s =>
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)
  have hfn : ∀ s (j : Fin (n s)), ∃ φ, (lo s ≤ g φ (ys s) ∧ g φ (ys s) ≤ hi s) ∧
      g φ (ys s) = (V s).orderEmbOfFin rfl j := fun s j =>
    (hVmem s _).1 (Finset.orderEmbOfFin_mem _ _ _)
  choose fn hfnv hfne using hfn
  let fN : L.faces → ℕ → Γ := fun s j => if h : j < n s then fn s ⟨j, h⟩ else ghi
  have hfN : ∀ s j (h : j < n s), g (fN s j) (ys s) = (V s).orderEmbOfFin rfl ⟨j, h⟩ :=
    fun s j h => by simp only [fN, h, ↓reduceDIte]; exact hfne s _
  have hmono : ∀ s j j', j < j' → j' < n s → g (fN s j) (ys s) < g (fN s j') (ys s) :=
    fun s j j' hjj' hj' => by
      rw [hfN s j (hjj'.trans hj'), hfN s j' hj']
      exact ((V s).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hjj')
  have hzero : ∀ s, g (fN s 0) (ys s) = lo s := fun s => by
    rw [hfN s 0 (hn1 s), Finset.orderEmbOfFin_zero rfl (hn1 s)]
    exact le_antisymm (Finset.min'_le _ _ (hloV s)) (Finset.le_min' _ _ _ fun v hv => by
      obtain ⟨φ, hφ, rfl⟩ := (hVmem s v).1 hv; exact hφ.1)
  have htop : ∀ s, g (fN s (n s - 1)) (ys s) = hi s := fun s => by
    rw [hfN s _ (Nat.sub_lt (hn1 s) one_pos), Finset.orderEmbOfFin_last rfl (hn1 s)]
    exact le_antisymm (Finset.max'_le _ _ _ fun v hv => by
      obtain ⟨φ, hφ, rfl⟩ := (hVmem s v).1 hv; exact hφ.2) (Finset.le_max' _ _ (hhiV s))
  have hgap : ∀ s j, j + 1 < n s → ∀ φ, ¬ (g (fN s j) (ys s) < g φ (ys s) ∧
      g φ (ys s) < g (fN s (j + 1)) (ys s)) := by
    rintro s j hj φ ⟨h1, h2⟩
    have hlo : lo s ≤ g φ (ys s) := by
      have := hzero s
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · linarith
      · linarith [hmono s 0 j hj0 (by omega)]
    have hhi : g φ (ys s) ≤ hi s := by
      rcases Nat.lt_or_ge (j + 1) (n s - 1) with hj1 | hj1
      · linarith [hmono s (j + 1) (n s - 1) hj1 (by omega), htop s]
      · have : j + 1 = n s - 1 := by omega
        rw [this, htop s] at h2; exact h2.le
    have hv : g φ (ys s) ∈ V s := (hVmem s _).2 ⟨φ, ⟨hlo, hhi⟩, rfl⟩
    have hv' : g φ (ys s) ∈ ((V s : Finset ℝ) : Set ℝ) := hv
    rw [← Finset.range_orderEmbOfFin (V s) rfl] at hv'
    obtain ⟨m, hm⟩ := hv'
    rw [hfN s j (by omega), ← hm] at h1
    rw [hfN s (j + 1) hj, ← hm] at h2
    have h1' := ((V s).orderEmbOfFin rfl).lt_iff_lt.1 h1
    have h2' := ((V s).orderEmbOfFin rfl).lt_iff_lt.1 h2
    rw [Fin.lt_def] at h1' h2'
    simp only at h1' h2'
    omega
  have hle_conv : ∀ (s : L.faces) j j', j ≤ j' → j' < n s →
      ∀ y ∈ convexHull ℝ ((s : Finset F) : Set F), g (fN s j) y ≤ g (fN s j') y :=
    fun s j j' hjj' hj' => O1 s _ _ (by
      rcases hjj'.lt_or_eq with h | rfl
      · exact (hmono s j j' h hj').le
      · exact le_rfl)
  have hlt_open : ∀ (s : L.faces) j j', j < j' → j' < n s →
      ∀ y ∈ openHull (s : Finset F), g (fN s j) y < g (fN s j') y :=
    fun s j j' hjj' hj' => O2 s _ _ (hmono s j j' hjj' hj')
  have hzero_conv : ∀ s : L.faces, ∀ y ∈ convexHull ℝ ((s : Finset F) : Set F),
      g (fN s 0) y = g glo y := fun s y hy =>
    le_antisymm (O1 s _ _ (by rw [hzero]) y hy) (O1 s _ _ (by rw [hzero]) y hy)
  have htop_conv : ∀ s : L.faces, ∀ y ∈ convexHull ℝ ((s : Finset F) : Set F),
      g (fN s (n s - 1)) y = g ghi y := fun s y hy =>
    le_antisymm (O1 s _ _ (by rw [htop]) y hy) (O1 s _ _ (by rw [htop]) y hy)
  -- over an open face where the bounding graphs differ, there are at least two values
  have hn2 : ∀ (s : L.faces) y, y ∈ openHull (s : Finset F) → g glo y < g ghi y → 2 ≤ n s := by
    intro s y hy hlt
    by_contra h
    have h1 : n s - 1 = 0 := by have := hn1 s; omega
    have := htop_conv s y (openFace_subset _ hy)
    rw [h1, hzero_conv s y (openFace_subset _ hy)] at this
    linarith
  have hcovs : ∀ (s : L.faces), ∀ y ∈ openHull (s : Finset F), ∀ t, g glo y ≤ t →
      t ≤ g ghi y → g glo y < g ghi y →
      ∃ l, l + 1 < n s ∧ g (fN s l) y ≤ t ∧ t ≤ g (fN s (l + 1)) y := by
    intro s y hy t hlo hhi hlt
    have h2 := hn2 s y hy hlt
    have hex : ∃ j, j + 1 < n s ∧ t ≤ g (fN s (j + 1)) y :=
      ⟨n s - 2, by omega, by
        rw [show n s - 2 + 1 = n s - 1 by omega, htop_conv s y (openFace_subset _ hy)]
        exact hhi⟩
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, hzero_conv s y (openFace_subset _ hy)]; exact hlo
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin
      have : Nat.find hex - 1 + 1 < n s := by have := (Nat.find_spec hex).1; omega
      push Not at hmin
      exact (hmin (by omega)).le
  -- the layers
  set BIG := Fintype.card Γ + 1 with hBIG
  have hrank : ∀ c c' l l' : ℕ, c < c' → l < BIG → c * BIG + l < c' * BIG + l' := by
    intro c c' l l' hc hl
    have : (c + 1) * BIG ≤ c' * BIG := Nat.mul_le_mul_right _ hc
    nlinarith
  have hlBIG : ∀ (s : L.faces) (l : ℕ), l + 1 < n s → l < BIG := fun s l hl => by
    have := hnΓ s; omega
  have hlt1 : ∀ (s : L.faces) (l : Fin (n s - 1)), (l : ℕ) + 1 < n s := fun s l => by
    have := l.isLt; have := hn1 s; omega
  have hbox : ∀ i : (Σ s : L.faces, Fin (n s - 1)),
      cell (g (fN i.1 i.2)) (g (fN i.1 (i.2 + 1))) (i.1 : Finset F) ⊆
        prismRegion Q (g glo) (g ghi) := by
    rintro ⟨s, l⟩ ⟨y, t⟩ ⟨hy, h1, h2⟩
    refine ⟨hLQ ▸ Geometry.SimplicialComplex.convexHull_subset_space s.2 hy, ?_, ?_⟩
    · have := hle_conv s 0 l (Nat.zero_le _) (by have := hlt1 s l; omega) y hy
      rw [hzero_conv s y hy] at this
      simp only at h1 ⊢
      linarith
    · have := hle_conv s (l + 1) (n s - 1) (by have := hlt1 s l; omega)
        (by have := hn1 s; omega) y hy
      rw [htop_conv s y hy] at this
      simp only at h2 ⊢
      linarith
  refine ⟨Σ s : L.faces, Fin (n s - 1), inferInstance, fun i => (i.1 : Finset F),
    fun i => g (fN i.1 i.2), fun i => g (fN i.1 (i.2 + 1)),
    fun i => (i.1 : Finset F).card * BIG + i.2, fun i => L.indep i.1.2,
    fun i => L.nonempty_of_mem_faces i.1.2,
    fun i y hy => hle_conv i.1 _ _ (Nat.le_succ _) (hlt1 i.1 i.2) y hy,
    fun i y hy => hlt_open i.1 _ _ (Nat.lt_succ_self _) (hlt1 i.1 i.2) y hy, hbox, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- covering
    rintro ⟨y, t⟩ ⟨hyQ, hlo, hhi⟩
    simp only at hlo hhi
    rcases eq_or_lt_of_le (hlo.trans hhi) with heq | hlt
    · left
      show t = g glo y
      linarith
    rw [← hLQ] at hyQ
    obtain ⟨s, hs, hys'⟩ := exists_mem_openFace_of_space hyQ
    obtain ⟨l, hl, h1, h2⟩ := hcovs ⟨s, hs⟩ y hys' t hlo hhi hlt
    exact Or.inr (mem_iUnion.2 ⟨⟨⟨s, hs⟩, ⟨l, by omega⟩⟩, openFace_subset _ hys', h1, h2⟩)
  · -- the kept part lies in the bottom and in lower layers
    rintro ⟨s, l⟩ ⟨y, t⟩ ⟨⟨hy, h1, h2⟩, hk⟩
    have hbx := hbox ⟨s, l⟩ ⟨hy, h1, h2⟩
    by_cases hyo : y ∈ openHull (s : Finset F)
    · have hbot : t = g (fN s l) y := hk.resolve_right (not_not.2 hyo)
      rcases Nat.eq_zero_or_pos (l : ℕ) with h0 | hpos
      · left
        show t = g glo y
        rw [hbot, h0]
        exact hzero_conv s y hy
      · right
        refine mem_iUnion₂.2 ⟨⟨s, ⟨l - 1, by have := hlt1 s l; omega⟩⟩, by
          show (s : Finset F).card * BIG + (l - 1) < (s : Finset F).card * BIG + l; omega, ?_⟩
        refine ⟨hy, ?_, ?_⟩
        · simp only at hbot ⊢
          rw [hbot]
          exact hle_conv s _ _ (by omega) (hlt1 s l |>.trans' (by omega)) y hy
        · simp only at hbot ⊢
          rw [hbot, show (l : ℕ) - 1 + 1 = l by omega]
    · obtain ⟨t', hts, hyt⟩ := (not_mem_openFace_iff hy).1 hyo
      obtain ⟨t'', ht''t, hne, hy''⟩ := exists_mem_openFace hyt
      have ht'' : t'' ∈ L.faces := L.down_closed s.2 (ht''t.trans hts.1) hne
      have hcard : t''.card < (s : Finset F).card :=
        Finset.card_lt_card (lt_of_le_of_lt ht''t hts)
      obtain ⟨-, hlo, hhi⟩ := hbx
      simp only at hlo hhi
      rcases eq_or_lt_of_le (hlo.trans hhi) with heq | hlt
      · left
        show t = g glo y
        linarith
      right
      obtain ⟨l', hl', h1', h2'⟩ := hcovs ⟨t'', ht''⟩ y hy'' t hlo hhi hlt
      exact mem_iUnion₂.2 ⟨⟨⟨t'', ht''⟩, ⟨l', by omega⟩⟩,
        hrank _ _ _ _ hcard (hlBIG _ _ hl'), openFace_subset _ hy'', h1', h2'⟩
  · -- free parts miss the lower layers
    rintro ⟨s, l⟩ ⟨s', l'⟩ hji hrk
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro ⟨y, t⟩ ⟨⟨⟨hy, h1, h2⟩, hnk⟩, ⟨hy', h1', h2'⟩⟩
    have hyo : y ∈ openHull (s : Finset F) := by
      by_contra h
      exact hnk ⟨⟨hy, h1, h2⟩, Or.inr h⟩
    have htb : g (fN s l) y < t :=
      lt_of_le_of_ne h1 fun h => hnk ⟨⟨hy, h1, h2⟩, Or.inl h.symm⟩
    have hsub := subset_of_openFace_inter s.2 s'.2 hyo hy'
    by_cases hseq : (s : Finset F) = s'
    · obtain rfl : s = s' := Subtype.ext hseq
      have hll : (l' : ℕ) ≠ l := fun h => hji (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
      have hlt : (l' : ℕ) < l := by
        have : (s : Finset F).card * BIG + l' ≤ (s : Finset F).card * BIG + l := hrk
        omega
      have := hle_conv s (l' + 1) l (by omega) (hlt1 s l |>.trans' (by omega)) y hy
      simp only at h2'
      linarith
    · have hcard : (s : Finset F).card < (s' : Finset F).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hseq⟩)
      have := hrank _ _ _ (l' : ℕ) hcard (hlBIG s l (hlt1 s l))
      have : (s' : Finset F).card * BIG + l' ≤ (s : Finset F).card * BIG + l := hrk
      omega
  · -- free parts are strictly above the bottom
    rintro ⟨s, l⟩ ⟨y, t⟩ ⟨⟨hy, h1, h2⟩, hnk⟩
    have htb : g (fN s l) y < t :=
      lt_of_le_of_ne h1 fun h => hnk ⟨⟨hy, h1, h2⟩, Or.inl h.symm⟩
    have := hle_conv s 0 l (Nat.zero_le _) (hlt1 s l |>.trans' (by omega)) y hy
    rw [hzero_conv s y hy] at this
    simp only at htb ⊢
    linarith
  · -- the sign certificate at the midpoint of the layer over `ys s`
    rintro ⟨s, l⟩
    have hb01 := hmono s l (l + 1) (Nat.lt_succ_self _) (hlt1 s l)
    set b0 := g (fN s l) (ys s)
    set b1 := g (fN s (l + 1)) (ys s)
    refine ⟨(ys s, (b0 + b1) / 2), ⟨hysc s, by simp only; linarith, by simp only; linarith⟩,
      hys s, fun φ => ?_⟩
    by_cases h : b1 ≤ g φ (ys s)
    · refine Or.inl ⟨fun q hq => hq.2.2.trans (O1 s _ φ h q.1 hq.1), ?_⟩
      simp only
      linarith
    · by_cases h' : g φ (ys s) ≤ b0
      · refine Or.inr ⟨fun q hq => (O1 s φ _ h' q.1 hq.1).trans hq.2.1, ?_⟩
        simp only
        linarith
      · exact absurd ⟨not_le.1 h', not_le.1 h⟩ (hgap s l (hlt1 s l) φ)
  · -- vertical functionals
    rintro ⟨s, l⟩ k
    by_cases h : ∃ y ∈ openHull (s : Finset F), a k y ≤ 0
    · obtain ⟨y, hy, hyk⟩ := h
      exact Or.inl (hLad s s.2 (Sum.inr (Sum.inl k)) ⟨y, hy, hyk⟩)
    · push Not at h
      exact Or.inr h

end TopComb
