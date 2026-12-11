module

public import TopComb.Unknot.BallCollapse

@[expose] public section

/-!
# Collapses are invariant under injective PL maps

**Main theorem** (`TopComb.Collapses.image_of_isPLOn`). If `X ↘ Y` (polyhedral collapse by
model prisms, `TopComb.Collapses`), `Y` is compact, and `G` is PL and injective on `X`, then
`G X ↘ G Y`. The piecewise-affine form is `TopComb.Collapses.image`.

**Proof.** By induction along the collapse it suffices to treat one elementary collapse
`X = Y ∪ φ(prism a b)`. Put `H = G ∘ φ`, piecewise affine and injective on the model prism.
`TopComb.CollapseImage.collapses_image_prism` collapses `G Y ∪ H(prism) ↘ G Y`:
* `TopComb.CollapseImage.exists_prism_layers` triangulates the base simplex adapted to the graphs
  of the pieces of `H`, to the vertical walls of the pieces, to the bottom `a`, the top `b`, and
  to the coordinate half-spaces. Over every simplex `s` whose open face lies in the **open**
  simplex, the prism is cut into layers between consecutive graphs, ranked by `(#s, l)`.
  This is `TopComb.exists_sweep_layers` (the box sweep of `BallCollapse.lean`) with the constant
  floor and ceiling replaced by the graphs `a ≤ b`, and with the cells over the boundary of the
  base simplex left out: they lie in the walls, which are kept.
* Every layer lies in one piece of `H`, so its image is an affine image of a prism cell, hence a
  collapse cell (`TopComb.isCollapseCell_image_cell`). The layers are removed from the top
  (`TopComb.collapses_iUnion_cells`), entirely in the image, using injectivity.

The box sweep (`TopComb.collapses_image_sweep_of_isPLOn`) needs the box to meet the rest only in
its floor; a prism step keeps its walls, so this variant is needed to re-sweep prism steps.

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHES (1963), Ch. III.
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), Ch. 3.
-/

noncomputable section

open Set Finset

namespace TopComb

namespace CollapseImage

variable {k : ℕ}

/-- A continuous affine functional from an affine one, in finite dimension. -/
def toCA {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : F →ᵃ[ℝ] ℝ) : F →ᴬ[ℝ] ℝ :=
  ⟨f, f.continuous_of_finiteDimensional⟩

/-- The coordinate `x ↦ x i` as an affine functional. -/
def coordA (i : Fin (k + 1)) : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) i).toAffineMap

theorem coordA_apply (i : Fin (k + 1)) (y : Fin (k + 1) → ℝ) : coordA i y = y i := rfl

/-- The sum of the coordinates as an affine functional. -/
def sumA : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ :=
  (∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) i).toAffineMap

theorem sumA_apply (y : Fin (k + 1) → ℝ) : sumA y = ∑ i, y i := by
  simp [sumA]

/-- The model simplex is a cell. -/
theorem isCell_modelSimplex (k : ℕ) : IsConvexCell (modelSimplex k) := by
  refine ⟨?_, isCompact_modelSimplex k⟩
  let h : Fin (k + 1) ⊕ Bool → (Fin (k + 1) → ℝ) →ᴬ[ℝ] ℝ := Sum.elim
    (fun i => toCA (-coordA i))
    (fun bb => toCA (if bb then sumA - AffineMap.const ℝ _ 1 else AffineMap.const ℝ _ 1 - sumA))
  have hneg : ∀ i (x : Fin (k + 1) → ℝ), h (Sum.inl i) x = -x i := fun i x => by
    simp [h, toCA, coordA_apply]
  have hT : ∀ (x : Fin (k + 1) → ℝ), h (Sum.inr true) x = (∑ i, x i) - 1 := fun x => by
    simp [h, toCA, sumA_apply]
  have hF : ∀ (x : Fin (k + 1) → ℝ), h (Sum.inr false) x = 1 - ∑ i, x i := fun x => by
    simp [h, toCA, sumA_apply]
  convert TauCeti.isConvexPolyhedron_setOf_forall h using 1
  ext x
  constructor
  · rintro ⟨h0, h1⟩ j
    rcases j with i | (_ | _)
    · rw [hneg]; linarith [h0 i]
    · rw [hF]; linarith
    · rw [hT]; linarith
  · intro hx
    have h1 := hx (Sum.inr true)
    have h2 := hx (Sum.inr false)
    rw [hT] at h1
    rw [hF] at h2
    exact ⟨fun i => by have := hx (Sum.inl i); rw [hneg] at this; linarith, by linarith⟩

/-- **Layers of a model prism over an adapted base.** Let `a ≤ b` be an admissible pair over the
model simplex, and let `g` (containing `a` and `b`) and `av` be finite families of affine
functions. Then the prism is, up to its kept part, a finite union of prism cells over simplices
lying in the open simplex, ranked by `rk`, that can be removed from the top in order of
decreasing rank onto the kept part (`collapses_iUnion_cells`). Each cell lies on one side of every
graph `t = g φ y` and of every vertical hyperplane `av l = 0`, witnessed strictly at a point `q₀`
of the cell. (The variant of `TopComb.exists_sweep_layers` with variable floor and ceiling and kept
walls.) -/
theorem exists_prism_layers {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ} (had : PrismAdmissible a b)
    {Γ Λ : Type*} [Finite Γ] [Finite Λ] (g : Γ → (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ)
    (av : Λ → (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) (ga gb : Γ) (hga : ∀ y, g ga y = a y)
    (hgb : ∀ y, g gb y = b y) :
    ∃ (ι : Type) (_ : Finite ι) (s : ι → Finset (Fin (k + 1) → ℝ))
      (β γ : ι → (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) (rk : ι → ℕ),
      (∀ i, AffineIndependent ℝ ((↑) : s i → (Fin (k + 1) → ℝ))) ∧ (∀ i, (s i).Nonempty) ∧
      (∀ i, ∀ y ∈ convexHull ℝ (s i : Set (Fin (k + 1) → ℝ)), β i y ≤ γ i y) ∧
      (∀ i, ∀ y ∈ openHull (s i), β i y < γ i y) ∧
      (∀ i, cell (β i) (γ i) (s i) ⊆ prism a b) ∧
      (prism a b ⊆ prismKept a b ∪ ⋃ i, cell (β i) (γ i) (s i)) ∧
      (∀ i, cellKept (β i) (γ i) (s i) ⊆
        prismKept a b ∪ ⋃ (j) (_ : rk j < rk i), cell (β j) (γ j) (s j)) ∧
      (∀ i j, j ≠ i → rk j ≤ rk i →
        (cell (β i) (γ i) (s i) \ cellKept (β i) (γ i) (s i)) ∩ cell (β j) (γ j) (s j) = ∅) ∧
      (∀ i, (cell (β i) (γ i) (s i) \ cellKept (β i) (γ i) (s i)) ∩ prismKept a b = ∅) ∧
      ∀ i, ∃ q₀ ∈ cell (β i) (γ i) (s i),
        (∀ φ, ((∀ q ∈ cell (β i) (γ i) (s i), q.2 ≤ g φ q.1) ∧ q₀.2 < g φ q₀.1) ∨
          ((∀ q ∈ cell (β i) (γ i) (s i), g φ q.1 ≤ q.2) ∧ g φ q₀.1 < q₀.2)) ∧
        ∀ l, (∀ q ∈ cell (β i) (γ i) (s i), av l q.1 ≤ 0) ∨ 0 < av l q₀.1 := by
  classical
  have := Fintype.ofFinite Γ
  -- the adapted base triangulation
  let H : (Γ × Γ) ⊕ ((Λ ⊕ Λ) ⊕ Fin (k + 1)) → Set (Fin (k + 1) → ℝ) :=
    Sum.elim (fun p => {y | g p.1 y ≤ g p.2 y})
      (Sum.elim (Sum.elim (fun l => {y | av l y ≤ 0}) (fun l => {y | 0 ≤ av l y}))
        (fun i => {y | coordA i y ≤ 0}))
  have hH : ∀ j, TauCeti.IsConvexPolyhedron (H j) := by
    rintro ((⟨φ, ψ⟩) | ((l | l) | i))
    · convert isConvexPolyhedron_le_zero (g φ - g ψ) using 1
      ext y
      simp [H]
    · exact isConvexPolyhedron_le_zero (av l)
    · convert isConvexPolyhedron_le_zero (-av l) using 1
      ext y
      simp [H]
    · exact isConvexPolyhedron_le_zero (coordA i)
  obtain ⟨L, hLf, hLQ, hLad⟩ := exists_triangulation_adapted (isCell_modelSimplex k) hH
  have : Finite L.faces := hLf.to_subtype
  -- a point of each open face
  have hy0 : ∀ s : L.faces, ∃ y, y ∈ openHull (s : Finset (Fin (k + 1) → ℝ)) := fun s =>
    nonempty_openFace (L.indep s.2) (L.nonempty_of_mem_faces s.2)
  choose ys hys using hy0
  have hysc : ∀ s : L.faces, ys s ∈ convexHull ℝ ((s : Finset (Fin (k + 1) → ℝ)) : Set (Fin (k + 1) → ℝ)) :=
    fun s => openFace_subset _ (hys s)
  have hconvQ : ∀ s : L.faces, ∀ y ∈ convexHull ℝ ((s : Finset (Fin (k + 1) → ℝ)) : Set (Fin (k + 1) → ℝ)),
      y ∈ modelSimplex k := fun s y hy =>
    hLQ ▸ Geometry.SimplicialComplex.convexHull_subset_space s.2 hy
  -- the order of the graphs is the same on the whole open face
  have O1 : ∀ (s : L.faces) φ ψ, g φ (ys s) ≤ g ψ (ys s) →
      ∀ y ∈ convexHull ℝ ((s : Finset (Fin (k + 1) → ℝ)) : Set (Fin (k + 1) → ℝ)), g φ y ≤ g ψ y :=
    fun s φ ψ h => hLad s s.2 (Sum.inl (φ, ψ)) ⟨ys s, hys s, h⟩
  have O2 : ∀ (s : L.faces) φ ψ, g φ (ys s) < g ψ (ys s) →
      ∀ y ∈ openHull (s : Finset (Fin (k + 1) → ℝ)), g φ y < g ψ y := fun s φ ψ h y hy => by
    by_contra hc
    have h' := hLad s s.2 (Sum.inl (ψ, φ)) ⟨y, hy, not_lt.1 hc⟩ (hysc s)
    exact absurd h' (not_le.2 h)
  have O3 : ∀ (s : L.faces) l, av l (ys s) ≤ 0 →
      ∀ y ∈ convexHull ℝ ((s : Finset (Fin (k + 1) → ℝ)) : Set (Fin (k + 1) → ℝ)), av l y ≤ 0 := fun s l h =>
    hLad s s.2 (Sum.inr (Sum.inl (Sum.inl l))) ⟨ys s, hys s, h⟩
  have O4 : ∀ (s : L.faces) i, ys s i ≤ 0 →
      ∀ y ∈ convexHull ℝ ((s : Finset (Fin (k + 1) → ℝ)) : Set (Fin (k + 1) → ℝ)), y i ≤ 0 := fun s i h =>
    hLad s s.2 (Sum.inr (Sum.inr i)) ⟨ys s, hys s, h⟩
  have O4' : ∀ (s : L.faces) i, ∀ y ∈ openHull (s : Finset (Fin (k + 1) → ℝ)), y i ≤ 0 →
      ys s i ≤ 0 := fun s i y hy h =>
    hLad s s.2 (Sum.inr (Sum.inr i)) ⟨y, hy, h⟩ (hysc s)
  -- interior faces: those whose open face lies in the open simplex
  let Int : L.faces → Prop := fun s => ∀ i, 0 < ys s i
  have hIntOpen : ∀ s, Int s → ∀ y ∈ openHull (s : Finset (Fin (k + 1) → ℝ)), ∀ i, 0 < y i :=
    fun s hs y hy i => by
      by_contra h
      exact absurd (O4' s i y hy (not_lt.1 h)) (not_le.2 (hs i))
  have hnotInt : ∀ s, ¬ Int s →
      ∀ y ∈ convexHull ℝ ((s : Finset (Fin (k + 1) → ℝ)) : Set (Fin (k + 1) → ℝ)), ∃ i, y i = 0 := by
    intro s hs y hy
    simp only [Int, not_forall, not_lt] at hs
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, le_antisymm (O4 s i hi y hy) ((hconvQ s y hy).1 i)⟩
  have hab : ∀ s, a (ys s) ≤ b (ys s) := fun s => had.1 _ (hconvQ s _ (hysc s))
  have habI : ∀ s, Int s → a (ys s) < b (ys s) := fun s hs =>
    had.2 _ (hconvQ s _ (hysc s)) hs
  -- the sorted values of the graphs between `a` and `b` at `ys s`
  let V : L.faces → Finset ℝ := fun s =>
    (Finset.univ.filter fun φ => a (ys s) ≤ g φ (ys s) ∧ g φ (ys s) ≤ b (ys s)).image
      fun φ => g φ (ys s)
  have hVmem : ∀ s v, v ∈ V s ↔
      ∃ φ, (a (ys s) ≤ g φ (ys s) ∧ g φ (ys s) ≤ b (ys s)) ∧ g φ (ys s) = v :=
    fun s v => by simp [V]
  have haV : ∀ s, a (ys s) ∈ V s := fun s =>
    (hVmem s _).2 ⟨ga, by rw [hga]; exact ⟨le_rfl, hab s⟩, hga _⟩
  have hbV : ∀ s, b (ys s) ∈ V s := fun s =>
    (hVmem s _).2 ⟨gb, by rw [hgb]; exact ⟨hab s, le_rfl⟩, hgb _⟩
  set n : L.faces → ℕ := fun s => (V s).card with hn
  have hn1 : ∀ s, 0 < n s := fun s => Finset.card_pos.2 ⟨_, haV s⟩
  have hn2 : ∀ s, Int s → 2 ≤ n s := fun s hs => by
    have := Finset.card_le_card (Finset.insert_subset (haV s) (Finset.singleton_subset_iff.2
      (hbV s)))
    rwa [Finset.card_pair (habI s hs).ne] at this
  have hnΓ : ∀ s, n s ≤ Fintype.card Γ := fun s =>
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)
  have hfn : ∀ s (j : Fin (n s)), ∃ φ, (a (ys s) ≤ g φ (ys s) ∧ g φ (ys s) ≤ b (ys s)) ∧
      g φ (ys s) = (V s).orderEmbOfFin rfl j := fun s j =>
    (hVmem s _).1 (Finset.orderEmbOfFin_mem _ _ _)
  choose fn hfnv hfne using hfn
  let fN : L.faces → ℕ → Γ := fun s j => if h : j < n s then fn s ⟨j, h⟩ else gb
  have hfN : ∀ s j (h : j < n s), g (fN s j) (ys s) = (V s).orderEmbOfFin rfl ⟨j, h⟩ :=
    fun s j h => by simp only [fN, h, ↓reduceDIte]; exact hfne s _
  have hmono : ∀ s j j', j < j' → j' < n s → g (fN s j) (ys s) < g (fN s j') (ys s) :=
    fun s j j' hjj' hj' => by
      rw [hfN s j (hjj'.trans hj'), hfN s j' hj']
      exact ((V s).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hjj')
  have hzero : ∀ s, g (fN s 0) (ys s) = a (ys s) := fun s => by
    rw [hfN s 0 (hn1 s), Finset.orderEmbOfFin_zero rfl (hn1 s)]
    exact le_antisymm (Finset.min'_le _ _ (haV s)) (Finset.le_min' _ _ _ fun v hv => by
      obtain ⟨φ, hφ, rfl⟩ := (hVmem s v).1 hv; exact hφ.1)
  have htop : ∀ s, g (fN s (n s - 1)) (ys s) = b (ys s) := fun s => by
    rw [hfN s _ (Nat.sub_lt (hn1 s) one_pos), Finset.orderEmbOfFin_last rfl (hn1 s)]
    exact le_antisymm (Finset.max'_le _ _ _ fun v hv => by
      obtain ⟨φ, hφ, rfl⟩ := (hVmem s v).1 hv; exact hφ.2) (Finset.le_max' _ _ (hbV s))
  have hgap : ∀ s j, j + 1 < n s → ∀ φ, ¬ (g (fN s j) (ys s) < g φ (ys s) ∧
      g φ (ys s) < g (fN s (j + 1)) (ys s)) := by
    rintro s j hj φ ⟨h1, h2⟩
    have hlo : a (ys s) ≤ g φ (ys s) := by
      have := hzero s
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · linarith
      · linarith [hmono s 0 j hj0 (by omega)]
    have hhi : g φ (ys s) ≤ b (ys s) := by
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
  -- comparisons on the whole simplex
  have hle_conv : ∀ (s : L.faces) j j', j ≤ j' → j' < n s →
      ∀ y ∈ convexHull ℝ ((s : Finset (Fin (k + 1) → ℝ)) : Set (Fin (k + 1) → ℝ)),
        g (fN s j) y ≤ g (fN s j') y :=
    fun s j j' hjj' hj' => O1 s _ _ (by
      rcases hjj'.lt_or_eq with h | rfl
      · exact (hmono s j j' h hj').le
      · exact le_rfl)
  have hlt_open : ∀ (s : L.faces) j j', j < j' → j' < n s →
      ∀ y ∈ openHull (s : Finset (Fin (k + 1) → ℝ)), g (fN s j) y < g (fN s j') y :=
    fun s j j' hjj' hj' => O2 s _ _ (hmono s j j' hjj' hj')
  have hzero_conv : ∀ s : L.faces, ∀ y ∈ convexHull ℝ ((s : Finset (Fin (k + 1) → ℝ)) : Set (Fin (k + 1) → ℝ)),
      g (fN s 0) y = a y := fun s y hy => by
    rw [← hga y]
    exact le_antisymm (O1 s _ _ (by rw [hzero, hga]) y hy) (O1 s _ _ (by rw [hzero, hga]) y hy)
  have htop_conv : ∀ s : L.faces, ∀ y ∈ convexHull ℝ ((s : Finset (Fin (k + 1) → ℝ)) : Set (Fin (k + 1) → ℝ)),
      g (fN s (n s - 1)) y = b y := fun s y hy => by
    rw [← hgb y]
    exact le_antisymm (O1 s _ _ (by rw [htop, hgb]) y hy) (O1 s _ _ (by rw [htop, hgb]) y hy)
  -- every point of the prism over an interior open face lies in a layer
  have hcovs : ∀ (s : L.faces), Int s → ∀ y ∈ openHull (s : Finset (Fin (k + 1) → ℝ)), ∀ t,
      a y ≤ t → t ≤ b y → ∃ l, l + 1 < n s ∧ g (fN s l) y ≤ t ∧ t ≤ g (fN s (l + 1)) y := by
    intro s hs y hy t hlo hhi
    have hex : ∃ j, j + 1 < n s ∧ t ≤ g (fN s (j + 1)) y :=
      ⟨n s - 2, by have := hn2 s hs; omega, by
        rw [show n s - 2 + 1 = n s - 1 by have := hn2 s hs; omega,
          htop_conv s y (openFace_subset _ hy)]; exact hhi⟩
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
  let S := {s : L.faces // Int s}
  have hlt1 : ∀ (s : S) (l : Fin (n s.1 - 1)), (l : ℕ) + 1 < n s.1 := fun s l => by
    have := l.isLt; omega
  have hprism : ∀ i : (Σ s : S, Fin (n s.1 - 1)),
      cell (g (fN i.1.1 i.2)) (g (fN i.1.1 (i.2 + 1))) (i.1.1 : Finset (Fin (k + 1) → ℝ)) ⊆
        prism a b := by
    rintro ⟨s, l⟩ ⟨y, t⟩ ⟨hy, h1, h2⟩
    refine ⟨hconvQ s.1 y hy, ?_, ?_⟩
    · have := hle_conv s.1 0 l (Nat.zero_le _) (by have := hlt1 s l; omega) y hy
      rw [hzero_conv s.1 y hy] at this
      simp only at h1 ⊢
      linarith
    · have := hle_conv s.1 (l + 1) (n s.1 - 1) (by have := hlt1 s l; omega)
        (by have := hn1 s.1; omega) y hy
      rw [htop_conv s.1 y hy] at this
      simp only at h2 ⊢
      linarith
  refine ⟨Σ s : S, Fin (n s.1 - 1), inferInstance, fun i => (i.1.1 : Finset (Fin (k + 1) → ℝ)),
    fun i => g (fN i.1.1 i.2), fun i => g (fN i.1.1 (i.2 + 1)),
    fun i => (i.1.1 : Finset (Fin (k + 1) → ℝ)).card * BIG + i.2, fun i => L.indep i.1.1.2,
    fun i => L.nonempty_of_mem_faces i.1.1.2,
    fun i y hy => hle_conv i.1.1 _ _ (Nat.le_succ _) (hlt1 i.1 i.2) y hy,
    fun i y hy => hlt_open i.1.1 _ _ (Nat.lt_succ_self _) (hlt1 i.1 i.2) y hy, hprism, ?_, ?_,
    ?_, ?_, ?_⟩
  · -- covering, up to the walls
    rintro ⟨y, t⟩ hp
    obtain ⟨hyQ, hlo, hhi⟩ := hp
    have hyL : y ∈ L.space := hLQ.symm ▸ hyQ
    obtain ⟨s, hs, hys'⟩ := exists_mem_openFace_of_space hyL
    by_cases hI : Int ⟨s, hs⟩
    · obtain ⟨l, hl, h1, h2⟩ := hcovs ⟨s, hs⟩ hI y hys' t hlo hhi
      exact Or.inr (mem_iUnion.2 ⟨⟨⟨⟨s, hs⟩, hI⟩, ⟨l, show l < n ⟨s, hs⟩ - 1 by omega⟩⟩, openFace_subset _ hys', h1, h2⟩)
    · exact Or.inl ⟨⟨hyQ, hlo, hhi⟩, Or.inr (hnotInt ⟨s, hs⟩ hI y (openFace_subset _ hys'))⟩
  · -- the kept part lies in the kept part of the prism and in lower layers
    rintro ⟨s, l⟩ ⟨y, t⟩ ⟨⟨hy, h1, h2⟩, hk⟩
    have hbx := hprism ⟨s, l⟩ ⟨hy, h1, h2⟩
    by_cases hyo : y ∈ openHull (s.1 : Finset (Fin (k + 1) → ℝ))
    · have hbot : t = g (fN s.1 l) y := hk.resolve_right (not_not.2 hyo)
      rcases Nat.eq_zero_or_pos (l : ℕ) with h0 | hpos
      · left
        refine ⟨hbx, Or.inl ?_⟩
        simp only at hbot ⊢
        rw [hbot, h0]
        exact hzero_conv s.1 y hy
      · right
        refine mem_iUnion₂.2 ⟨⟨s, ⟨l - 1, by have := hlt1 s l; omega⟩⟩, by
          show (s.1 : Finset (Fin (k + 1) → ℝ)).card * BIG + (l - 1) < (s.1 : Finset (Fin (k + 1) → ℝ)).card * BIG + l; omega, ?_⟩
        refine ⟨hy, ?_, ?_⟩
        · simp only at hbot ⊢
          rw [hbot]
          exact hle_conv s.1 _ _ (by omega) (hlt1 s l |>.trans' (by omega)) y hy
        · simp only at hbot ⊢
          rw [hbot, show (l : ℕ) - 1 + 1 = l by omega]
    · obtain ⟨t', hts, hyt⟩ := (not_mem_openFace_iff hy).1 hyo
      obtain ⟨t'', ht''t, hne, hy''⟩ := exists_mem_openFace hyt
      have ht'' : t'' ∈ L.faces := L.down_closed s.1.2 (ht''t.trans hts.1) hne
      have hcard : t''.card < (s.1 : Finset (Fin (k + 1) → ℝ)).card :=
        Finset.card_lt_card (lt_of_le_of_lt ht''t hts)
      by_cases hI : Int ⟨t'', ht''⟩
      · right
        obtain ⟨l', hl', h1', h2'⟩ := hcovs ⟨t'', ht''⟩ hI y hy'' t hbx.2.1 hbx.2.2
        exact mem_iUnion₂.2 ⟨⟨⟨⟨t'', ht''⟩, hI⟩, ⟨l', show l' < n ⟨t'', ht''⟩ - 1 by omega⟩⟩,
          hrank _ _ _ _ hcard (hlBIG _ _ hl'), openFace_subset _ hy'', h1', h2'⟩
      · exact Or.inl ⟨hbx, Or.inr (hnotInt ⟨t'', ht''⟩ hI y (openFace_subset _ hy''))⟩
  · -- free parts miss the lower layers
    rintro ⟨s, l⟩ ⟨s', l'⟩ hji hrk
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro ⟨y, t⟩ ⟨⟨⟨hy, h1, h2⟩, hnk⟩, ⟨hy', h1', h2'⟩⟩
    have hyo : y ∈ openHull (s.1 : Finset (Fin (k + 1) → ℝ)) := by
      by_contra h
      exact hnk ⟨⟨hy, h1, h2⟩, Or.inr h⟩
    have htb : g (fN s.1 l) y < t :=
      lt_of_le_of_ne h1 fun h => hnk ⟨⟨hy, h1, h2⟩, Or.inl h.symm⟩
    have hsub := subset_of_openFace_inter s.1.2 s'.1.2 hyo hy'
    by_cases hseq : (s.1 : Finset (Fin (k + 1) → ℝ)) = s'.1
    · obtain rfl : s = s' := Subtype.ext (Subtype.ext hseq)
      have hll : (l' : ℕ) ≠ l := fun h => hji (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
      have hlt : (l' : ℕ) < l := by
        have : (s.1 : Finset (Fin (k + 1) → ℝ)).card * BIG + l' ≤ (s.1 : Finset (Fin (k + 1) → ℝ)).card * BIG + l := hrk
        omega
      have := hle_conv s.1 (l' + 1) l (by omega) (hlt1 s l |>.trans' (by omega)) y hy
      simp only at h2'
      linarith
    · have hcard : (s.1 : Finset (Fin (k + 1) → ℝ)).card < (s'.1 : Finset (Fin (k + 1) → ℝ)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hseq⟩)
      have := hrank _ _ _ (l' : ℕ) hcard (hlBIG s.1 l (hlt1 s l))
      have : (s'.1 : Finset (Fin (k + 1) → ℝ)).card * BIG + l' ≤ (s.1 : Finset (Fin (k + 1) → ℝ)).card * BIG + l := hrk
      omega
  · -- free parts miss the kept part of the prism
    rintro ⟨s, l⟩
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro ⟨y, t⟩ ⟨⟨⟨hy, h1, h2⟩, hnk⟩, ⟨-, hkept⟩⟩
    have hyo : y ∈ openHull (s.1 : Finset (Fin (k + 1) → ℝ)) := by
      by_contra h
      exact hnk ⟨⟨hy, h1, h2⟩, Or.inr h⟩
    have htb : g (fN s.1 l) y < t :=
      lt_of_le_of_ne h1 fun h => hnk ⟨⟨hy, h1, h2⟩, Or.inl h.symm⟩
    have := hle_conv s.1 0 l (Nat.zero_le _) (hlt1 s l |>.trans' (by omega)) y hy
    rw [hzero_conv s.1 y hy] at this
    rcases hkept with h | ⟨i, hi⟩
    · simp only at h htb
      linarith
    · exact (hIntOpen s.1 s.2 y hyo i).ne' hi
  · -- the sign certificate at the midpoint of the layer over `ys s`
    rintro ⟨s, l⟩
    have hb01 := hmono s.1 l (l + 1) (Nat.lt_succ_self _) (hlt1 s l)
    set b0 := g (fN s.1 l) (ys s.1)
    set b1 := g (fN s.1 (l + 1)) (ys s.1)
    refine ⟨(ys s.1, (b0 + b1) / 2), ⟨hysc s.1, by simp only; linarith, by simp only; linarith⟩,
      fun φ => ?_, fun l' => ?_⟩
    · by_cases h : b1 ≤ g φ (ys s.1)
      · refine Or.inl ⟨fun q hq => hq.2.2.trans (O1 s.1 _ φ h q.1 hq.1), ?_⟩
        simp only
        linarith
      · by_cases h' : g φ (ys s.1) ≤ b0
        · refine Or.inr ⟨fun q hq => (O1 s.1 φ _ h' q.1 hq.1).trans hq.2.1, ?_⟩
          simp only
          linarith
        · exact absurd ⟨not_le.1 h', not_le.1 h⟩ (hgap s.1 l (hlt1 s l) φ)
    · by_cases h : av l' (ys s.1) ≤ 0
      · exact Or.inl fun q hq => O3 s.1 l' h q.1 hq.1
      · exact Or.inr (not_le.1 h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The prism sweep, in the image.** Let `H` be piecewise affine and injective on an admissible
model prism, and let `W` be closed, meeting the image of the prism exactly in the image of its
kept part. Then `W ∪ H (prism) ↘ W`. -/
theorem collapses_image_prism {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ} (had : PrismAdmissible a b)
    {H : (Fin (k + 1) → ℝ) × ℝ → E} (hH : TauCeti.IsPiecewiseAffineOn H (prism a b))
    (hinj : InjOn H (prism a b)) {W : Set E} (hW : IsClosed W)
    (hWP : H '' prism a b ∩ W = H '' prismKept a b) :
    Collapses (W ∪ H '' prism a b) W := by
  classical
  obtain ⟨N, C, A, hC, hcovC, hEq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hH
  choose nn gg hgg using fun i => TauCeti.isConvexPolyhedron_iff.1 (hC i)
  let κ := Σ i, Fin (nn i)
  let w : κ → (Fin (k + 1) → ℝ) × ℝ →ᵃ[ℝ] ℝ := fun p => (gg p.1 p.2).toAffineMap
  have hcov : ∀ q ∈ prism a b, ∃ m, ∀ p : κ, p.1 = m → w p q ≤ 0 := by
    intro q hq
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcovC hq)
    refine ⟨i, ?_⟩
    rintro ⟨i', j⟩ (rfl : i' = i)
    rw [hgg i'] at hi
    exact hi j
  have hGA : ∀ m, ∀ q ∈ prism a b, (∀ p : κ, p.1 = m → w p q ≤ 0) → H q = A m q := by
    intro i q hq h
    refine hEq i ⟨hq, ?_⟩
    rw [hgg i]
    exact fun j => h ⟨i, j⟩ rfl
  -- graphs and vertical parts of the inequalities
  let av : κ → (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ := fun p => (w p).comp (LinearMap.inl ℝ _ ℝ).toAffineMap
  let cc : κ → ℝ := fun p => w p (0, 1) - w p (0, 0)
  have hwac : ∀ p q, w p q = av p q.1 + cc p * q.2 := fun p q => by
    rw [show q = (q.1, q.2) from rfl, affine_prod_apply]
    simp [av, cc]
  let g : Bool ⊕ {p // cc p ≠ 0} → (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ :=
    Sum.elim (fun bb => if bb then b else a) fun p => (-(cc p)⁻¹) • av p
  obtain ⟨ι, _, s, β, γ, rk, hind, hne, hle, hlt, hprism, hcovP, h1, h2, hfreeK, hsign⟩ :=
    exists_prism_layers had g av (Sum.inl false) (Sum.inl true) (fun y => by simp [g])
      (fun y => by simp [g])
  let Cc : ι → Set ((Fin (k + 1) → ℝ) × ℝ) := fun i => cell (β i) (γ i) (s i)
  let K : ι → Set ((Fin (k + 1) → ℝ) × ℝ) := fun i => cellKept (β i) (γ i) (s i)
  -- every cell lies in a piece
  have hpiece : ∀ i, ∃ m, ∀ q ∈ Cc i, ∀ p : κ, p.1 = m → w p q ≤ 0 := by
    intro i
    obtain ⟨q₀, hq₀, hg, ha⟩ := hsign i
    obtain ⟨m, hm⟩ := hcov q₀ (hprism i hq₀)
    refine ⟨m, fun q hq p hp => ?_⟩
    have h0 := hm p hp
    rw [hwac] at h0 ⊢
    by_cases hc : cc p = 0
    · rw [hc, zero_mul, add_zero] at h0 ⊢
      rcases ha p with h | h
      · exact h q hq
      · linarith
    · have hgk : ∀ y, g (Sum.inr ⟨p, hc⟩) y = -(cc p)⁻¹ * av p y := fun y => by simp [g]
      have hcy : ∀ y t, av p y + cc p * t = cc p * (t - g (Sum.inr ⟨p, hc⟩) y) := fun y t => by
        rw [hgk]; field_simp; ring
      rw [hcy] at h0 ⊢
      rcases hg (Sum.inr ⟨p, hc⟩) with ⟨hup, hq0⟩ | ⟨hdn, hq0⟩
      · rcases lt_or_gt_of_ne hc with hneg | hpos
        · nlinarith [hup q hq]
        · nlinarith [hup q hq]
      · rcases lt_or_gt_of_ne hc with hneg | hpos
        · nlinarith [hdn q hq]
        · nlinarith [hdn q hq]
  choose m hm using hpiece
  have hGAi : ∀ i, EqOn H (A (m i)) (Cc i) := fun i q hq =>
    hGA (m i) q (hprism i hq) (hm i q hq)
  have hKW : H '' prismKept a b ⊆ W := by
    rw [← hWP]; exact inter_subset_right
  have hmain := collapses_iUnion_cells (fun i => H '' Cc i) (fun i => H '' K i) rk
    (fun i => by
      have hinjA : InjOn (A (m i)) (Cc i) := fun x hx y hy hxy =>
        hinj (hprism i hx) (hprism i hy) (by rw [hGAi i hx, hGAi i hy]; exact hxy)
      have hKC : K i ⊆ Cc i := fun q hq => hq.1
      rw [show H '' Cc i = A (m i) '' Cc i from (hGAi i).image_eq,
        show H '' K i = A (m i) '' K i from ((hGAi i).mono hKC).image_eq]
      exact isCollapseCell_image_cell (hind i) (hne i) (hle i) (hlt i) (A (m i)).toAffineMap
        hinjA)
    hW
    (fun i => by
      refine (image_mono (h1 i)).trans ?_
      rw [image_union, image_iUnion₂]
      exact union_subset_union_left _ hKW)
    (fun i j hji hrk => by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro z ⟨⟨⟨x, hx, rfl⟩, hxK⟩, ⟨x', hx', hxx'⟩⟩
      have hxK' : x ∉ K i := fun h => hxK ⟨x, h, rfl⟩
      have := hinj (hprism j hx') (hprism i hx) hxx'
      subst this
      exact (Set.eq_empty_iff_forall_notMem.1 (h2 i j hji hrk)) x' ⟨⟨hx, hxK'⟩, hx'⟩)
    (fun i => by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro z ⟨⟨⟨x, hx, rfl⟩, hxK⟩, hzW⟩
      have hxK' : x ∉ K i := fun h => hxK ⟨x, h, rfl⟩
      have hzP : H x ∈ H '' prismKept a b := hWP ▸ ⟨mem_image_of_mem H (hprism i hx), hzW⟩
      obtain ⟨p, hp, hpx⟩ := hzP
      have := hinj (prismKept_subset_prism a b hp) (hprism i hx) hpx
      subst this
      exact (Set.eq_empty_iff_forall_notMem.1 (hfreeK i)) p ⟨⟨hx, hxK'⟩, hp⟩)
  have hU : W ∪ H '' prism a b = W ∪ ⋃ i, H '' Cc i := by
    refine subset_antisymm (union_subset subset_union_left ?_)
      (union_subset_union_right _ (iUnion_subset fun i => image_mono (hprism i)))
    rintro z ⟨q, hq, rfl⟩
    rcases hcovP hq with hk | hc
    · exact Or.inl (hKW ⟨q, hk, rfl⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hc
      exact Or.inr (mem_iUnion.2 ⟨i, q, hi, rfl⟩)
  rw [hU]
  exact hmain

end CollapseImage

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

omit [FiniteDimensional ℝ E'] in
/-- The larger set of an elementary collapse onto a compact set is compact. -/
theorem ElemCollapse.isCompact {X Y : Set E'} (h : ElemCollapse X Y) (hY : IsCompact Y) :
    IsCompact X := by
  obtain ⟨k, φ, a, b, -, -, -, rfl, -⟩ := h
  exact hY.union ((isCompact_prism a b).image φ.continuous_of_finiteDimensional)

omit [FiniteDimensional ℝ E'] in
/-- The larger set of a collapse onto a compact set is compact. -/
theorem Collapses.isCompact {X Y : Set E'} (h : Collapses X Y) (hY : IsCompact Y) :
    IsCompact X := by
  induction h with
  | refl => exact hY
  | tail _ hZY ih => exact ih (hZY.isCompact hY)

omit [FiniteDimensional ℝ E'] in
/-- **An elementary collapse maps to a collapse** under a map piecewise affine and injective on
the larger set. -/
theorem ElemCollapse.image {X Y : Set E'} (h : ElemCollapse X Y) (hY : IsCompact Y) {G : E' → E}
    (hG : TauCeti.IsPiecewiseAffineOn G X) (hinj : InjOn G X) :
    Collapses (G '' X) (G '' Y) := by
  obtain ⟨k, φ, a, b, had, hφinj, -, rfl, hPY⟩ := h
  have hPX : φ '' prism a b ⊆ Y ∪ φ '' prism a b := subset_union_right
  have hH : TauCeti.IsPiecewiseAffineOn (G ∘ φ) (prism a b) :=
    (hG.mono hPX).comp (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      ⟨φ, φ.continuous_of_finiteDimensional⟩ _) fun q hq => mem_image_of_mem φ hq
  have hinjH : InjOn (G ∘ φ) (prism a b) := fun q hq q' hq' hqq' =>
    hφinj hq hq' (hinj (hPX (mem_image_of_mem φ hq)) (hPX (mem_image_of_mem φ hq')) hqq')
  have hW : IsClosed (G '' Y) :=
    (hY.image_of_continuousOn (hG.continuousOn.mono subset_union_left)).isClosed
  have hWP : (G ∘ φ) '' prism a b ∩ G '' Y = (G ∘ φ) '' prismKept a b := by
    rw [image_comp, image_comp]
    refine subset_antisymm ?_ fun z hz => ⟨image_mono (image_mono
      (prismKept_subset_prism a b)) hz, ?_⟩
    · rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
      have := hinj (subset_union_left hy) (hPX hx) hyx
      subst this
      have : y ∈ φ '' prism a b ∩ Y := ⟨hx, hy⟩
      rw [hPY] at this
      exact mem_image_of_mem G this
    · obtain ⟨x, hx, rfl⟩ := hz
      have : x ∈ φ '' prism a b ∩ Y := by
        rw [hPY]; exact hx
      exact mem_image_of_mem G this.2
  have := CollapseImage.collapses_image_prism had hH hinjH hW hWP
  rw [image_union, ← image_comp]
  exact this

omit [FiniteDimensional ℝ E'] in
/-- **Collapses are invariant under injective piecewise-affine maps.** If `X ↘ Y`, `Y` is
compact, and `G` is piecewise affine and injective on `X`, then `G X ↘ G Y`. -/
theorem Collapses.image {X Y : Set E'} (h : Collapses X Y) (hY : IsCompact Y) {G : E' → E}
    (hG : TauCeti.IsPiecewiseAffineOn G X) (hinj : InjOn G X) :
    Collapses (G '' X) (G '' Y) := by
  induction h with
  | refl => exact Collapses.refl _
  | @tail Z Y' hXZ hZY ih =>
    have hZX : Z ⊆ X := Collapses.subset hXZ
    exact (ih (hZY.isCompact hY)).trans (hZY.image hY (hG.mono hZX) (hinj.mono hZX))

/-- **Collapses are invariant under injective PL maps.** If `X ↘ Y`, `Y` is compact, and `G` is
PL and injective on `X`, then `G X ↘ G Y`. -/
theorem Collapses.image_of_isPLOn {X Y : Set E'} (h : Collapses X Y) (hY : IsCompact Y)
    {G : E' → E} (hG : TauCeti.IsPLOn G X) (hinj : InjOn G X) :
    Collapses (G '' X) (G '' Y) :=
  h.image hY (hG.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional (h.isCompact hY)) hinj

end TopComb
