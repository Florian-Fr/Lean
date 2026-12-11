module

public import TopComb.Unknot.PrismComplex
public import TopComb.Unknot.VerticalCollapse
public import TopComb.Unknot.Cells
public import TopComb.Homotopy.Cube
public import TauCeti.Topology.PL.Compact
public import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic

@[expose] public section

/-!
# A PL ball collapses onto an interior point

**Main theorem** (`TopComb.collapses_image_cube`). If `φ : ℝⁿ → E` is PL and injective on the cube
`[-1,1]^n` and `x₀` lies in the open cube, then `φ [-1,1]^n ↘ {φ x₀}`. The collapse is in the
polyhedral sense (`TopComb.Collapses`): every step is an affine image of a model prism.

**Proof.** By induction on `n`, writing `[-1,1]^{n+1} = Q × [-1, 1]` with `Q = [-1,1]^n` and
`x₀ = (y₀, c)`:
1. the top half is swept down: `φ(Q × [-1,1]) ↘ φ(Q × [-1,c])`;
2. the bottom half, reflected, is swept up: `φ(Q × [-1,c]) ↘ φ(Q × {c})`;
3. the slice `Q × {c}` is an `n`-cube, by induction.

**The sweep** (`TopComb.collapses_image_sweep`, and `TopComb.collapses_image_sweep_of_isPLOn`).
Suppose `G` is injective and affine on each of finitely many convex polyhedra
`{w k ≤ 0, k ∈ T m}` covering the box `Q × [lo, hi]`. Then `G(Y ∪ box) ↘ G Y`.
* Each inequality is `w k (y, t) = a k y + c k t`. For `c k ≠ 0`, `w k ≤ 0` is a half-space above
  or below the graph `t = -a k y / c k`.
* `TopComb.exists_sweep_layers` triangulates `Q` adapted to every vertical half-space `a k ≤ 0` and
  to every comparison `g φ ≤ g ψ` between these graphs and the constants `lo`, `hi`
  (`exists_triangulation_adapted`). Over each simplex, the graphs are then totally ordered.
* The box is cut into prism cells `cell (g φ_l) (g φ_{l+1}) s` between consecutive graphs. They
  are ranked by `(#s, l)` and removed from the top by `collapses_iUnion_cells`.
  * Walls over `∂s` lie in lower-rank cells over smaller faces.
  * A cell lies on one side of every graph, witnessed strictly at a midpoint. So it lies in one
    piece, `G` is affine and injective on it, and its image is an affine image of a model prism
    (`TopComb.isCollapseCell_image_cell`).
  * The whole collapse is run in the image, using the injectivity of `G`.

No triangulation of the image and no simplicial projection (CYL) is needed. The base
triangulations need no compatibility between simplices: the walls of a cell are covered by
cells over smaller faces.

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHES (1963), Ch. III (a ball collapses to a
  point).
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), 3.27.
-/

noncomputable section

open Set Finset

namespace TopComb

/-! ### Images of prism cells -/

section ImageCell

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Images of prism cells are collapse cells.** The image of a prism cell `cell β γ s`
(`s` affinely independent, `β ≤ γ` on `conv s`, `β < γ` on the open face) under an affine map
injective on it is a collapse cell, with kept part the image of `cellKept β γ s`. (The cell is
`geomPrism` over an enumeration of `s`; the argument follows `isCollapseCell_cell`.) -/
theorem isCollapseCell_image_cell {s : Finset F} (hs : AffineIndependent ℝ ((↑) : s → F))
    (hne : s.Nonempty) {β γ : F →ᵃ[ℝ] ℝ}
    (hle : ∀ y ∈ convexHull ℝ (s : Set F), β y ≤ γ y) (hlt : ∀ y ∈ openHull s, β y < γ y)
    (A : F × ℝ →ᵃ[ℝ] E) (hA : InjOn A (cell β γ s)) :
    IsCollapseCell (A '' cell β γ s) (A '' cellKept β γ s) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by have := hne.card_pos; omega⟩
  set p := enum hk
  have hp : AffineIndependent ℝ p := affineIndependent_enum hk hs
  have hrange : convexHull ℝ (range p) = convexHull ℝ (s : Set F) := by rw [range_enum hk]
  have hcell : geomPrism p β γ = cell β γ s := by
    ext q
    rw [mem_geomPrism, hrange]
    rfl
  have hopen : ∀ x ∈ modelSimplex k, (∀ i, 0 < x i) → simplexBaryMap p x ∈ openHull s := by
    intro x hx hpos
    refine ⟨hrange ▸ (simplexBaryMap_image_modelSimplex p ▸ mem_image_of_mem _ hx), ?_⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro t hts hyt
    obtain ⟨v, hvs, hvt⟩ := Finset.exists_of_ssubset hts
    obtain ⟨i, rfl⟩ := exists_enum_eq hk hvs
    have hsub : (t : Set F) ⊆ ↑(s.erase (p i)) := by
      intro y hy
      exact Finset.mem_erase.2
        ⟨fun h => hvt (by have h' : enum hk i = y := h.symm; rw [h']; exact hy), hts.1 hy⟩
    have := convexHull_mono hsub hyt
    rw [← image_enum_erase hk i] at this
    refine not_mem_convexHull_image_of_pos hp hx hpos ?_ this
    intro h
    have hi := Finset.mem_univ i
    rw [← h] at hi
    exact Finset.notMem_erase i _ hi
  have hkept : geomKept p β γ = cellKept β γ s := by
    ext q
    rw [mem_geomKept hp]
    constructor
    · rintro ⟨hq, h | ⟨i, hi⟩⟩
      · exact ⟨hcell ▸ hq, Or.inl h⟩
      · refine ⟨hcell ▸ hq, Or.inr ?_⟩
        rw [not_mem_openFace_iff (hcell ▸ hq).1]
        refine ⟨s.erase (p i), Finset.erase_ssubset (enum_mem hk i), ?_⟩
        rw [← image_enum_erase hk i, convexHull_image_eq]
        obtain ⟨x, ⟨hx, hxi⟩, hxq⟩ := hi
        refine ⟨x, ⟨hx, fun j hj => ?_⟩, hxq⟩
        have hji : j = i := by
          by_contra hji
          exact hj (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
        rw [hji]
        exact hxi
    · rintro ⟨hq, h | h⟩
      · exact ⟨hcell.symm ▸ hq, Or.inl h⟩
      · refine ⟨hcell.symm ▸ hq, Or.inr ?_⟩
        rw [not_mem_openFace_iff hq.1] at h
        obtain ⟨t, hts, hyt⟩ := h
        obtain ⟨v, hvs, hvt⟩ := Finset.exists_of_ssubset hts
        obtain ⟨i, rfl⟩ := exists_enum_eq hk hvs
        have hsub : (t : Set F) ⊆ ↑(s.erase (p i)) := fun y hy =>
          Finset.mem_erase.2
            ⟨fun h => hvt (by have h' : enum hk i = y := h.symm; rw [h']; exact hy), hts.1 hy⟩
        have := convexHull_mono hsub hyt
        rw [← image_enum_erase hk i, convexHull_image_eq] at this
        obtain ⟨x, ⟨hx, hxS⟩, hxq⟩ := this
        exact ⟨i, x, ⟨hx, hxS i (Finset.notMem_erase i _)⟩, hxq⟩
  rw [← hcell, ← hkept, geomPrism, geomKept, image_image, image_image]
  have hinj : InjOn (A.comp (prismMap p)) (prism (β.comp (simplexBaryMap p))
      (γ.comp (simplexBaryMap p))) := by
    intro q hq q' hq' h
    have h1 : prismMap p q ∈ cell β γ s := hcell ▸ mem_image_of_mem _ hq
    have h2 : prismMap p q' ∈ cell β γ s := hcell ▸ mem_image_of_mem _ hq'
    have h3 := hA h1 h2 h
    rw [prismMap_apply, prismMap_apply, Prod.mk.injEq] at h3
    exact Prod.ext (injOn_simplexBaryMap hp hq.1 hq'.1 h3.1) h3.2
  exact isCollapseCell_image_prism (A.comp (prismMap p))
    ⟨fun x hx => hle _ (hrange ▸ simplexBaryMap_image_modelSimplex p ▸ mem_image_of_mem _ hx),
      fun x hx hpos => hlt _ (hopen x hx hpos)⟩ hinj

end ImageCell

/-! ### Layers over an adapted base -/

section Layers

universe u

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The box `Q × [lo, hi]`. -/
def sweepBox (Q : Set F) (lo hi : ℝ) : Set (F × ℝ) := {q | q.1 ∈ Q ∧ lo ≤ q.2 ∧ q.2 ≤ hi}

/-- Its floor `Q × {lo}`. -/
def sweepFloor (Q : Set F) (lo : ℝ) : Set (F × ℝ) := {q | q.1 ∈ Q ∧ q.2 = lo}

theorem isConvexPolyhedron_le_zero (h : F →ᵃ[ℝ] ℝ) :
    TauCeti.IsConvexPolyhedron {y : F | h y ≤ 0} :=
  TauCeti.isConvexPolyhedron_iff.2
    ⟨1, fun _ => ⟨h, h.continuous_of_finiteDimensional⟩, by ext y; simp⟩

omit [FiniteDimensional ℝ F] in
/-- In a complex, a face whose open face meets the simplex of `t` is a face of `t`. -/
theorem subset_of_openFace_inter {L : Geometry.SimplicialComplex ℝ F} {s t : Finset F}
    (hs : s ∈ L.faces) (ht : t ∈ L.faces) {y : F} (hys : y ∈ openHull s)
    (hyt : y ∈ convexHull ℝ (t : Set F)) : s ⊆ t := by
  classical
  by_contra hst
  have hy := L.inter_subset_convexHull hs ht ⟨openFace_subset s hys, hyt⟩
  refine hys.2 (mem_iUnion₂.2 ⟨s ∩ t, ?_, by rw [Finset.coe_inter]; exact hy⟩)
  exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun h => hst (h ▸
    Finset.inter_subset_right)⟩

/-- **Layers over an adapted base.** Let `Q` be a cell and `lo < hi`, and let `g` (containing the
constants `lo`, `hi`) and `a` be finite families of affine functions on `F`. Then the box
`Q × [lo, hi]` is a finite union of prism cells `cell (β i) (γ i) (s i)`, ranked by `rk`, that can
be removed from the top in order of decreasing rank onto the floor `Q × {lo}`
(`collapses_iUnion_cells`), and each of which lies on one side of every graph `t = g φ y` and of
every vertical hyperplane `a k = 0`, witnessed strictly at a point `q₀` of the cell. -/
theorem exists_sweep_layers {Q : Set F} (hQ : IsConvexCell Q) {lo hi : ℝ} (hlh : lo < hi)
    {Γ Λ : Type*} [Finite Γ] [Finite Λ] (g : Γ → F →ᵃ[ℝ] ℝ) (a : Λ → F →ᵃ[ℝ] ℝ)
    (glo ghi : Γ) (hglo : ∀ y, g glo y = lo) (hghi : ∀ y, g ghi y = hi) :
    ∃ (ι : Type u) (_ : Finite ι) (s : ι → Finset F) (β γ : ι → F →ᵃ[ℝ] ℝ) (rk : ι → ℕ),
      (∀ i, AffineIndependent ℝ ((↑) : s i → F)) ∧ (∀ i, (s i).Nonempty) ∧
      (∀ i, ∀ y ∈ convexHull ℝ (s i : Set F), β i y ≤ γ i y) ∧
      (∀ i, ∀ y ∈ openHull (s i), β i y < γ i y) ∧
      (∀ i, cell (β i) (γ i) (s i) ⊆ sweepBox Q lo hi) ∧
      (sweepBox Q lo hi ⊆ ⋃ i, cell (β i) (γ i) (s i)) ∧
      (∀ i, cellKept (β i) (γ i) (s i) ⊆
        sweepFloor Q lo ∪ ⋃ (j) (_ : rk j < rk i), cell (β j) (γ j) (s j)) ∧
      (∀ i j, j ≠ i → rk j ≤ rk i →
        (cell (β i) (γ i) (s i) \ cellKept (β i) (γ i) (s i)) ∩ cell (β j) (γ j) (s j) = ∅) ∧
      (∀ i, ∀ q ∈ cell (β i) (γ i) (s i) \ cellKept (β i) (γ i) (s i), lo < q.2) ∧
      ∀ i, ∃ q₀ ∈ cell (β i) (γ i) (s i),
        (∀ φ, ((∀ q ∈ cell (β i) (γ i) (s i), q.2 ≤ g φ q.1) ∧ q₀.2 < g φ q₀.1) ∨
          ((∀ q ∈ cell (β i) (γ i) (s i), g φ q.1 ≤ q.2) ∧ g φ q₀.1 < q₀.2)) ∧
        ∀ k, (∀ q ∈ cell (β i) (γ i) (s i), a k q.1 ≤ 0) ∨ 0 < a k q₀.1 := by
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
  -- a point of each open face
  have hy0 : ∀ s : L.faces, ∃ y, y ∈ openHull (s : Finset F) := fun s =>
    nonempty_openFace (L.indep s.2) (L.nonempty_of_mem_faces s.2)
  choose ys hys using hy0
  have hysc : ∀ s : L.faces, ys s ∈ convexHull ℝ ((s : Finset F) : Set F) := fun s =>
    openFace_subset _ (hys s)
  -- the order of the graphs is the same on the whole open face
  have O1 : ∀ (s : L.faces) φ ψ, g φ (ys s) ≤ g ψ (ys s) →
      ∀ y ∈ convexHull ℝ ((s : Finset F) : Set F), g φ y ≤ g ψ y := fun s φ ψ h =>
    hLad s s.2 (Sum.inl (φ, ψ)) ⟨ys s, hys s, h⟩
  have O2 : ∀ (s : L.faces) φ ψ, g φ (ys s) < g ψ (ys s) →
      ∀ y ∈ openHull (s : Finset F), g φ y < g ψ y := fun s φ ψ h y hy => by
    by_contra hc
    have h' := hLad s s.2 (Sum.inl (ψ, φ)) ⟨y, hy, not_lt.1 hc⟩ (hysc s)
    exact absurd h' (not_le.2 h)
  have O3 : ∀ (s : L.faces) k, a k (ys s) ≤ 0 →
      ∀ y ∈ convexHull ℝ ((s : Finset F) : Set F), a k y ≤ 0 := fun s k h =>
    hLad s s.2 (Sum.inr (Sum.inl k)) ⟨ys s, hys s, h⟩
  -- the sorted values of the graphs between `lo` and `hi` at `ys s`
  let V : L.faces → Finset ℝ := fun s =>
    (Finset.univ.filter fun φ => lo ≤ g φ (ys s) ∧ g φ (ys s) ≤ hi).image fun φ => g φ (ys s)
  have hVmem : ∀ s v, v ∈ V s ↔ ∃ φ, (lo ≤ g φ (ys s) ∧ g φ (ys s) ≤ hi) ∧ g φ (ys s) = v :=
    fun s v => by simp [V]
  have hloV : ∀ s, lo ∈ V s := fun s =>
    (hVmem s lo).2 ⟨glo, by simp [hglo, hlh.le], hglo _⟩
  have hhiV : ∀ s, hi ∈ V s := fun s =>
    (hVmem s hi).2 ⟨ghi, by simp [hghi, hlh.le], hghi _⟩
  set n : L.faces → ℕ := fun s => (V s).card with hn
  have hn2 : ∀ s, 2 ≤ n s := fun s => by
    have := Finset.card_le_card (Finset.insert_subset (hloV s) (Finset.singleton_subset_iff.2
      (hhiV s)))
    rwa [Finset.card_pair hlh.ne] at this
  have hnΓ : ∀ s, n s ≤ Fintype.card Γ := fun s =>
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)
  have hfn : ∀ s (j : Fin (n s)), ∃ φ, (lo ≤ g φ (ys s) ∧ g φ (ys s) ≤ hi) ∧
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
  have hzero : ∀ s, g (fN s 0) (ys s) = lo := fun s => by
    rw [hfN s 0 (Nat.lt_of_lt_of_le (by norm_num) (hn2 s)), Finset.orderEmbOfFin_zero rfl
      (Nat.lt_of_lt_of_le (by norm_num) (hn2 s))]
    exact le_antisymm (Finset.min'_le _ _ (hloV s)) (Finset.le_min' _ _ _ fun v hv => by
      obtain ⟨φ, hφ, rfl⟩ := (hVmem s v).1 hv; exact hφ.1)
  have htop : ∀ s, g (fN s (n s - 1)) (ys s) = hi := fun s => by
    rw [hfN s _ (Nat.sub_lt (Nat.lt_of_lt_of_le (by norm_num) (hn2 s)) one_pos),
      Finset.orderEmbOfFin_last rfl (Nat.lt_of_lt_of_le (by norm_num) (hn2 s))]
    exact le_antisymm (Finset.max'_le _ _ _ fun v hv => by
      obtain ⟨φ, hφ, rfl⟩ := (hVmem s v).1 hv; exact hφ.2) (Finset.le_max' _ _ (hhiV s))
  have hgap : ∀ s j, j + 1 < n s → ∀ φ, ¬ (g (fN s j) (ys s) < g φ (ys s) ∧
      g φ (ys s) < g (fN s (j + 1)) (ys s)) := by
    rintro s j hj φ ⟨h1, h2⟩
    have hlo : lo ≤ g φ (ys s) := by
      have := hzero s
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · linarith
      · linarith [hmono s 0 j hj0 (by omega)]
    have hhi : g φ (ys s) ≤ hi := by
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
      ∀ y ∈ convexHull ℝ ((s : Finset F) : Set F), g (fN s j) y ≤ g (fN s j') y :=
    fun s j j' hjj' hj' => O1 s _ _ (by
      rcases hjj'.lt_or_eq with h | rfl
      · exact (hmono s j j' h hj').le
      · exact le_rfl)
  have hlt_open : ∀ (s : L.faces) j j', j < j' → j' < n s →
      ∀ y ∈ openHull (s : Finset F), g (fN s j) y < g (fN s j') y :=
    fun s j j' hjj' hj' => O2 s _ _ (hmono s j j' hjj' hj')
  have hzero_conv : ∀ s : L.faces, ∀ y ∈ convexHull ℝ ((s : Finset F) : Set F), g (fN s 0) y = lo :=
    fun s y hy => by
      rw [← hglo y]
      exact le_antisymm (O1 s _ _ (by rw [hzero, hglo]) y hy) (O1 s _ _ (by rw [hzero, hglo]) y hy)
  have htop_conv : ∀ s : L.faces, ∀ y ∈ convexHull ℝ ((s : Finset F) : Set F),
      g (fN s (n s - 1)) y = hi := fun s y hy => by
    rw [← hghi y]
    exact le_antisymm (O1 s _ _ (by rw [htop, hghi]) y hy) (O1 s _ _ (by rw [htop, hghi]) y hy)
  -- every point of the box over an open face lies in a layer
  have hcovs : ∀ (s : L.faces), ∀ y ∈ openHull (s : Finset F), ∀ t, lo ≤ t → t ≤ hi →
      ∃ l, l + 1 < n s ∧ g (fN s l) y ≤ t ∧ t ≤ g (fN s (l + 1)) y := by
    intro s y hy t hlo hhi
    have hex : ∃ j, j + 1 < n s ∧ t ≤ g (fN s (j + 1)) y :=
      ⟨n s - 2, by have := hn2 s; omega, by
        rw [show n s - 2 + 1 = n s - 1 by have := hn2 s; omega,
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
  have hlt1 : ∀ (s : L.faces) (l : Fin (n s - 1)), (l : ℕ) + 1 < n s := fun s l => by
    have := l.isLt; have := hn2 s; omega
  have hbox : ∀ i : (Σ s : L.faces, Fin (n s - 1)),
      cell (g (fN i.1 i.2)) (g (fN i.1 (i.2 + 1))) (i.1 : Finset F) ⊆ sweepBox Q lo hi := by
    rintro ⟨s, l⟩ ⟨y, t⟩ ⟨hy, h1, h2⟩
    refine ⟨hLQ ▸ Geometry.SimplicialComplex.convexHull_subset_space s.2 hy, ?_, ?_⟩
    · have := hle_conv s 0 l (Nat.zero_le _) (by have := hlt1 s l; omega) y hy
      rw [hzero_conv s y hy] at this
      linarith
    · have := hle_conv s (l + 1) (n s - 1) (by have := hlt1 s l; omega)
        (by have := hn2 s; omega) y hy
      rw [htop_conv s y hy] at this
      linarith
  refine ⟨Σ s : L.faces, Fin (n s - 1), inferInstance, fun i => (i.1 : Finset F),
    fun i => g (fN i.1 i.2), fun i => g (fN i.1 (i.2 + 1)),
    fun i => (i.1 : Finset F).card * BIG + i.2, fun i => L.indep i.1.2,
    fun i => L.nonempty_of_mem_faces i.1.2,
    fun i y hy => hle_conv i.1 _ _ (Nat.le_succ _) (hlt1 i.1 i.2) y hy,
    fun i y hy => hlt_open i.1 _ _ (Nat.lt_succ_self _) (hlt1 i.1 i.2) y hy, hbox, ?_, ?_, ?_, ?_,
    ?_⟩
  · -- covering
    rintro ⟨y, t⟩ ⟨hyQ, hlo, hhi⟩
    rw [← hLQ] at hyQ
    obtain ⟨s, hs, hys'⟩ := exists_mem_openFace_of_space hyQ
    obtain ⟨l, hl, h1, h2⟩ := hcovs ⟨s, hs⟩ y hys' t hlo hhi
    exact mem_iUnion.2 ⟨⟨⟨s, hs⟩, ⟨l, by omega⟩⟩, openFace_subset _ hys', h1, h2⟩
  · -- the kept part lies in the floor and in lower layers
    rintro ⟨s, l⟩ ⟨y, t⟩ ⟨⟨hy, h1, h2⟩, hk⟩
    have hbx := hbox ⟨s, l⟩ ⟨hy, h1, h2⟩
    by_cases hyo : y ∈ openHull (s : Finset F)
    · have hbot : t = g (fN s l) y := hk.resolve_right (not_not.2 hyo)
      rcases Nat.eq_zero_or_pos (l : ℕ) with h0 | hpos
      · left
        refine ⟨hbx.1, ?_⟩
        simp only at hbot ⊢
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
    · right
      obtain ⟨t', hts, hyt⟩ := (not_mem_openFace_iff hy).1 hyo
      obtain ⟨t'', ht''t, hne, hy''⟩ := exists_mem_openFace hyt
      have ht'' : t'' ∈ L.faces := L.down_closed s.2 (ht''t.trans hts.1) hne
      have hcard : t''.card < (s : Finset F).card :=
        Finset.card_lt_card (lt_of_le_of_lt ht''t hts)
      obtain ⟨l', hl', h1', h2'⟩ := hcovs ⟨t'', ht''⟩ y hy'' t hbx.2.1 hbx.2.2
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
  · -- free parts are strictly above the floor
    rintro ⟨s, l⟩ ⟨y, t⟩ ⟨⟨hy, h1, h2⟩, hnk⟩
    have htb : g (fN s l) y < t :=
      lt_of_le_of_ne h1 fun h => hnk ⟨⟨hy, h1, h2⟩, Or.inl h.symm⟩
    have := hle_conv s 0 l (Nat.zero_le _) (hlt1 s l |>.trans' (by omega)) y hy
    rw [hzero_conv s y hy] at this
    simp only
    linarith
  · -- the sign certificate at the midpoint of the layer over `ys s`
    rintro ⟨s, l⟩
    have hb01 := hmono s l (l + 1) (Nat.lt_succ_self _) (hlt1 s l)
    set b0 := g (fN s l) (ys s)
    set b1 := g (fN s (l + 1)) (ys s)
    refine ⟨(ys s, (b0 + b1) / 2), ⟨hysc s, by simp only; linarith, by simp only; linarith⟩,
      fun φ => ?_, fun k => ?_⟩
    · by_cases h : b1 ≤ g φ (ys s)
      · refine Or.inl ⟨fun q hq => hq.2.2.trans (O1 s _ φ h q.1 hq.1), ?_⟩
        simp only
        linarith
      · by_cases h' : g φ (ys s) ≤ b0
        · refine Or.inr ⟨fun q hq => (O1 s φ _ h' q.1 hq.1).trans hq.2.1, ?_⟩
          simp only
          linarith
        · exact absurd ⟨not_le.1 h', not_le.1 h⟩ (hgap s l (hlt1 s l) φ)
    · by_cases h : a k (ys s) ≤ 0
      · exact Or.inl fun q hq => O3 s k h q.1 hq.1
      · exact Or.inr (not_le.1 h)

omit [FiniteDimensional ℝ F] in
/-- An affine function on `F × ℝ` is `a y + c t`. -/
theorem affine_prod_apply (w : F × ℝ →ᵃ[ℝ] ℝ) (y : F) (t : ℝ) :
    w (y, t) = w (y, 0) + (w (0, 1) - w (0, 0)) * t := by
  have h1 : (y, t) = t • ((0 : F), (1 : ℝ)) +ᵥ (y, (0 : ℝ)) := by
    ext <;> simp
  have h2 : w.linear ((0 : F), (1 : ℝ)) = w (0, 1) - w (0, 0) := by
    have := w.linear_apply_vsub ((0 : F), (1 : ℝ)) ((0 : F), (0 : ℝ))
    simpa using this
  rw [h1, AffineMap.map_vadd, map_smul, h2, smul_eq_mul, vadd_eq_add]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The vertical sweep, in the image.** Let `G` be injective on `Y ∪ Q × [lo, hi]` and
continuous on the compact set `Y`, where `Y` contains the floor `Q × {lo}` and meets the box only
there. Suppose the box is covered by finitely many convex polyhedra `{u k ≤ 0, k ∈ T m}` on each
of which `G` is affine. Then `G (Y ∪ Q × [lo, hi]) ↘ G Y`. -/
theorem collapses_image_sweep {Q : Set F} (hQ : IsConvexCell Q) {lo hi : ℝ} (hlh : lo < hi)
    {μ κ : Type*} [Finite μ] [Finite κ] (w : κ → F × ℝ →ᵃ[ℝ] ℝ) (T : μ → Set κ)
    (A : μ → F × ℝ →ᵃ[ℝ] E) {G : F × ℝ → E}
    (hcov : ∀ q ∈ sweepBox Q lo hi, ∃ m, ∀ k ∈ T m, w k q ≤ 0)
    (hGA : ∀ m, ∀ q ∈ sweepBox Q lo hi, (∀ k ∈ T m, w k q ≤ 0) → G q = A m q)
    {Y : Set (F × ℝ)} (hYc : IsCompact Y) (hGc : ContinuousOn G Y)
    (hfloor : sweepFloor Q lo ⊆ Y) (hYbox : ∀ q ∈ Y, q ∈ sweepBox Q lo hi → q.2 = lo)
    (hinj : InjOn G (Y ∪ sweepBox Q lo hi)) :
    Collapses (G '' (Y ∪ sweepBox Q lo hi)) (G '' Y) := by
  classical
  -- graphs and vertical parts of the inequalities
  let a : κ → F →ᵃ[ℝ] ℝ := fun k => (w k).comp (LinearMap.inl ℝ F ℝ).toAffineMap
  let c : κ → ℝ := fun k => w k (0, 1) - w k (0, 0)
  have hwac : ∀ k q, w k q = a k q.1 + c k * q.2 := fun k q => by
    rw [show q = (q.1, q.2) from rfl, affine_prod_apply]
    simp [a, c]
  let g : Bool ⊕ {k // c k ≠ 0} → F →ᵃ[ℝ] ℝ :=
    Sum.elim (fun b => AffineMap.const ℝ F (if b then hi else lo)) fun k => (-(c k)⁻¹) • a k
  obtain ⟨ι, _, s, β, γ, rk, hind, hne, hle, hlt, hbox, hcovbox, h1, h2, hfree, hsign⟩ :=
    exists_sweep_layers hQ hlh g a (Sum.inl false) (Sum.inl true) (fun y => by simp [g])
      (fun y => by simp [g])
  let C : ι → Set (F × ℝ) := fun i => cell (β i) (γ i) (s i)
  let K : ι → Set (F × ℝ) := fun i => cellKept (β i) (γ i) (s i)
  -- every cell lies in a piece
  have hpiece : ∀ i, ∃ m, ∀ q ∈ C i, ∀ k ∈ T m, w k q ≤ 0 := by
    intro i
    obtain ⟨q₀, hq₀, hg, ha⟩ := hsign i
    obtain ⟨m, hm⟩ := hcov q₀ (hbox i hq₀)
    refine ⟨m, fun q hq k hk => ?_⟩
    have h0 := hm k hk
    rw [hwac] at h0 ⊢
    by_cases hc : c k = 0
    · rw [hc, zero_mul, add_zero] at h0 ⊢
      rcases ha k with h | h
      · exact h q hq
      · linarith
    · have hgk : ∀ y, g (Sum.inr ⟨k, hc⟩) y = -(c k)⁻¹ * a k y := fun y => by simp [g]
      have hcy : ∀ y t, a k y + c k * t = c k * (t - g (Sum.inr ⟨k, hc⟩) y) := fun y t => by
        rw [hgk]; field_simp; ring
      rw [hcy] at h0 ⊢
      rcases hg (Sum.inr ⟨k, hc⟩) with ⟨hup, hq0⟩ | ⟨hdn, hq0⟩
      · rcases lt_or_gt_of_ne hc with hneg | hpos
        · nlinarith [hup q hq]
        · nlinarith [hup q hq]
      · rcases lt_or_gt_of_ne hc with hneg | hpos
        · nlinarith [hdn q hq]
        · nlinarith [hdn q hq]
  choose m hm using hpiece
  have hGAi : ∀ i, EqOn G (A (m i)) (C i) := fun i q hq =>
    hGA (m i) q (hbox i hq) (hm i q hq)
  have hCX : ∀ i, C i ⊆ Y ∪ sweepBox Q lo hi := fun i => (hbox i).trans subset_union_right
  have hboxU : sweepBox Q lo hi = ⋃ i, C i :=
    (hcovbox).antisymm (iUnion_subset hbox)
  -- the collapse in the image
  have hmain := collapses_iUnion_cells (fun i => G '' C i) (fun i => G '' K i) rk
    (fun i => by
      have hinjA : InjOn (A (m i)) (C i) := fun x hx y hy hxy =>
        hinj (hCX i hx) (hCX i hy) (by rw [hGAi i hx, hGAi i hy]; exact hxy)
      have hKC : K i ⊆ C i := fun q hq => hq.1
      rw [show G '' C i = A (m i) '' C i from (hGAi i).image_eq,
        show G '' K i = A (m i) '' K i from ((hGAi i).mono hKC).image_eq]
      exact isCollapseCell_image_cell (hind i) (hne i) (hle i) (hlt i) (A (m i)) hinjA)
    (hYc.image_of_continuousOn hGc).isClosed
    (fun i => by
      refine (image_mono (h1 i)).trans ?_
      rw [image_union, image_iUnion₂]
      exact union_subset_union_left _ (image_mono hfloor))
    (fun i j hji hrk => by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro z ⟨⟨⟨x, hx, rfl⟩, hxK⟩, ⟨x', hx', hxx'⟩⟩
      have hxK' : x ∉ K i := fun h => hxK ⟨x, h, rfl⟩
      have := hinj (hCX j hx') (hCX i hx) hxx'
      subst this
      have h := h2 i j hji hrk
      exact (Set.eq_empty_iff_forall_notMem.1 h) x' ⟨⟨hx, hxK'⟩, hx'⟩)
    (fun i => by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro z ⟨⟨⟨x, hx, rfl⟩, hxK⟩, ⟨x', hx', hxx'⟩⟩
      have hxK' : x ∉ K i := fun h => hxK ⟨x, h, rfl⟩
      have := hinj (subset_union_left hx') (hCX i hx) hxx'
      subst this
      have hlo := hfree i x' ⟨hx, hxK'⟩
      have := hYbox x' hx' (hbox i hx)
      linarith)
  rw [image_union, hboxU, image_iUnion]
  exact hmain

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem sweepFloor_eq_sweepBox (Q : Set F) (lo : ℝ) : sweepFloor Q lo = sweepBox Q lo lo := by
  ext q
  simp only [sweepFloor, sweepBox, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.ge, h2.le⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, le_antisymm h3 h2⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem sweepBox_eq (Q : Set F) (lo hi : ℝ) : sweepBox Q lo hi = Q ×ˢ Icc lo hi := by
  ext q
  simp [sweepBox]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem isCompact_sweepBox {Q : Set F} (hQ : IsCompact Q) (lo hi : ℝ) :
    IsCompact (sweepBox Q lo hi) := by
  rw [sweepBox_eq]
  exact hQ.prod isCompact_Icc

/-- **The vertical sweep for a PL map.** `collapses_image_sweep`, with the pieces taken from a
map PL on the box. -/
theorem collapses_image_sweep_of_isPLOn {Q : Set F} (hQ : IsConvexCell Q) {lo hi : ℝ} (hlh : lo < hi)
    {G : F × ℝ → E} (hG : TauCeti.IsPLOn G (sweepBox Q lo hi))
    {Y : Set (F × ℝ)} (hYc : IsCompact Y) (hGc : ContinuousOn G Y)
    (hfloor : sweepFloor Q lo ⊆ Y) (hYbox : ∀ q ∈ Y, q ∈ sweepBox Q lo hi → q.2 = lo)
    (hinj : InjOn G (Y ∪ sweepBox Q lo hi)) :
    Collapses (G '' (Y ∪ sweepBox Q lo hi)) (G '' Y) := by
  obtain ⟨N, C, A, hC, hcovC, hEq⟩ := TauCeti.isPiecewiseAffineOn_iff.1
    (hG.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional (isCompact_sweepBox hQ.2 lo hi))
  choose nn gg hgg using fun i => TauCeti.isConvexPolyhedron_iff.1 (hC i)
  refine collapses_image_sweep hQ hlh (κ := Σ i, Fin (nn i))
    (fun k => (gg k.1 k.2).toAffineMap) (fun i => {k | k.1 = i}) (fun i => (A i).toAffineMap)
    (fun q hq => ?_) (fun i q hq h => ?_) hYc hGc hfloor hYbox hinj
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcovC hq)
    refine ⟨i, ?_⟩
    rintro ⟨i', j⟩ (rfl : i' = i)
    rw [hgg i'] at hi
    exact hi j
  · refine hEq i ⟨hq, ?_⟩
    rw [hgg i]
    exact fun j => h ⟨i, j⟩ rfl

end Layers

/-! ### The cube -/

section Cube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `(y, t) ↦ (y₀, …, y_{n-1}, t)`. -/
def snocL (n : ℕ) : (Fin n → ℝ) × ℝ →ᴬ[ℝ] (Fin (n + 1) → ℝ) :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun q => Fin.snoc q.1 q.2
      map_add' := fun q q' => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun r q => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }).toContinuousAffineMap

theorem snocL_apply {n : ℕ} (q : (Fin n → ℝ) × ℝ) : snocL n q = Fin.snoc q.1 q.2 := rfl

theorem snoc_mem_cube {n : ℕ} {y : Fin n → ℝ} {t : ℝ} :
    (Fin.snoc y t : Fin (n + 1) → ℝ) ∈ Cube (n + 1) ↔ y ∈ Cube n ∧ t ∈ Set.Icc (-1) 1 := by
  simp only [Cube, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one,
    Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, Set.mem_Icc, abs_le]

theorem snoc_mem_ball {n : ℕ} {y : Fin n → ℝ} {t : ℝ} :
    (Fin.snoc y t : Fin (n + 1) → ℝ) ∈ Metric.ball (0 : Fin (n + 1) → ℝ) 1 ↔
      y ∈ Metric.ball (0 : Fin n → ℝ) 1 ∧ |t| < 1 := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_succ',
    Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs]

theorem isCell_cube (n : ℕ) : IsConvexCell (Cube n) :=
  ⟨TauCeti.isConvexPolyhedron_closedBall_pi 0 zero_le_one, isCompact_closedBall _ _⟩

/-- **A PL ball collapses onto an interior point**. If `φ` is PL and injective on
the cube `[-1,1]^n` and `x₀` lies in the open cube, then `φ [-1,1]^n ↘ {φ x₀}`. -/
theorem collapses_image_cube : ∀ (n : ℕ) {φ : (Fin n → ℝ) → E}, TauCeti.IsPLOn φ (Cube n) →
    InjOn φ (Cube n) → ∀ {x₀ : Fin n → ℝ}, x₀ ∈ Metric.ball (0 : Fin n → ℝ) 1 →
      Collapses (φ '' Cube n) {φ x₀}
  | 0, φ, _, _, x₀, _ => by
    have : φ '' Cube 0 = {φ x₀} := by
      ext z
      constructor
      · rintro ⟨x, -, rfl⟩
        rw [Subsingleton.elim x x₀]
        rfl
      · rintro rfl
        refine ⟨x₀, ?_, rfl⟩
        rw [Subsingleton.elim x₀ 0]
        exact Metric.mem_closedBall_self zero_le_one
    rw [this]
  | n + 1, φ, hφ, hinj, x₀, hx₀ => by
    set e := snocL n
    set G : (Fin n → ℝ) × ℝ → E := φ ∘ e with hG
    set Q := Cube n
    have hQ := isCell_cube n
    set y₀ := Fin.init x₀
    set c := x₀ (Fin.last n)
    have hx₀e : x₀ = e (y₀, c) := by rw [snocL_apply]; exact (Fin.snoc_init_self x₀).symm
    have hx₀' := hx₀
    rw [hx₀e, snocL_apply, snoc_mem_ball] at hx₀'
    obtain ⟨hy₀, hc⟩ := hx₀'
    have hc' := abs_lt.1 hc
    have heQ : ∀ q : (Fin n → ℝ) × ℝ, q ∈ sweepBox Q (-1) 1 → e q ∈ Cube (n + 1) :=
      fun q hq => by
        rw [snocL_apply, snoc_mem_cube]
        exact ⟨hq.1, hq.2.1, hq.2.2⟩
    have heinj : Function.Injective e := fun q q' h => by
      rw [snocL_apply, snocL_apply] at h
      have h1 := congrArg Fin.init h
      have h2 := congrFun h (Fin.last n)
      simp only [Fin.init_snoc, Fin.snoc_last] at h1 h2
      exact Prod.ext h1 h2
    have himg : φ '' Cube (n + 1) = G '' sweepBox Q (-1) 1 := by
      rw [hG, Set.image_comp]
      congr 1
      ext x
      constructor
      · intro hx
        refine ⟨(Fin.init x, x (Fin.last n)), ?_, by
          rw [snocL_apply]; exact Fin.snoc_init_self x⟩
        rw [← Fin.snoc_init_self x, snoc_mem_cube] at hx
        exact ⟨hx.1, hx.2.1, hx.2.2⟩
      · rintro ⟨q, hq, rfl⟩
        exact heQ q hq
    have hboxsub : ∀ lo hi : ℝ, -1 ≤ lo → hi ≤ 1 → sweepBox Q lo hi ⊆ sweepBox Q (-1) 1 :=
      fun lo hi h1 h2 q hq => ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩
    have hGPL : TauCeti.IsPLOn G (sweepBox Q (-1) 1) :=
      hφ.comp (TauCeti.isPLOn_continuousAffineMap e _) heQ
    have hGinj : InjOn G (sweepBox Q (-1) 1) := fun q hq q' hq' h =>
      heinj (hinj (heQ q hq) (heQ q' hq') h)
    have hGcont : ContinuousOn G (sweepBox Q (-1) 1) := hGPL.continuousOn
    -- the top half: `Q × [-1, 1] ↘ Q × [-1, c]`
    have hU : Collapses (G '' sweepBox Q (-1) 1) (G '' sweepBox Q (-1) c) := by
      have hunion : sweepBox Q (-1) c ∪ sweepBox Q c 1 = sweepBox Q (-1) 1 := by
        ext q
        simp only [sweepBox, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨h1, by linarith, by linarith⟩
        · rintro ⟨h1, h2, h3⟩
          rcases le_total q.2 c with h | h
          · exact Or.inl ⟨h1, h2, h⟩
          · exact Or.inr ⟨h1, h, h3⟩
      rw [← hunion]
      exact collapses_image_sweep_of_isPLOn hQ hc'.2
        (hGPL.mono (hboxsub _ _ hc'.1.le le_rfl)) (isCompact_sweepBox hQ.2 _ _)
        (hGcont.mono (hboxsub _ _ le_rfl hc'.2.le))
        (fun q hq => ⟨hq.1, by rw [hq.2]; exact hc'.1.le, hq.2.le⟩)
        (fun q hq hq' => le_antisymm hq.2.2 hq'.2.1) (hunion ▸ hGinj)
    -- the bottom half, reflected: `Q × [-1, c] ↘ Q × {c}`
    let r : (Fin n → ℝ) × ℝ →ᴬ[ℝ] (Fin n → ℝ) × ℝ :=
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).prod
        (-(ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ))).toContinuousAffineMap
    have hr : ∀ q, r q = (q.1, -q.2) := fun q => rfl
    have hrbox : r '' sweepBox Q (-c) 1 = sweepBox Q (-1) c := by
      ext q
      constructor
      · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
        rw [hr]
        exact ⟨h1, by simp only; linarith, by simp only; linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨(q.1, -q.2), ⟨h1, by simp only; linarith, by simp only; linarith⟩,
          by rw [hr]; simp⟩
    have hrfloor : r '' sweepFloor Q (-c) = sweepFloor Q c := by
      ext q
      constructor
      · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
        rw [hr]
        exact ⟨h1, by simp only; rw [h2]; ring⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(q.1, -q.2), ⟨h1, by simp only; rw [h2]⟩, by rw [hr]; simp⟩
    have hrmaps : ∀ q ∈ sweepBox Q (-c) 1, r q ∈ sweepBox Q (-1) 1 := fun q hq =>
      hboxsub _ _ le_rfl hc'.2.le (hrbox ▸ mem_image_of_mem r hq)
    have hfloorbox : sweepFloor Q (-c) ⊆ sweepBox Q (-c) 1 := fun q hq =>
      ⟨hq.1, hq.2.ge, by rw [hq.2]; linarith⟩
    have hD : Collapses (G '' sweepBox Q (-1) c) (G '' sweepFloor Q c) := by
      have hfc : IsCompact (sweepFloor Q (-c)) := by
        rw [sweepFloor_eq_sweepBox]
        exact isCompact_sweepBox hQ.2 _ _
      have h := collapses_image_sweep_of_isPLOn hQ (lo := -c) (hi := 1) (by linarith)
        (G := G ∘ r) (hGPL.comp (TauCeti.isPLOn_continuousAffineMap r _) hrmaps)
        (Y := sweepFloor Q (-c)) hfc
        (hGcont.comp r.continuous.continuousOn fun q hq => hrmaps q (hfloorbox hq))
        subset_rfl (fun q hq _ => hq.2)
        (fun q hq q' hq' h => by
          rw [union_eq_right.2 hfloorbox] at hq hq'
          have := hGinj (hrmaps q hq) (hrmaps q' hq') h
          rw [hr, hr, Prod.mk.injEq, neg_inj] at this
          exact Prod.ext this.1 this.2)
      rw [union_eq_right.2 hfloorbox, Set.image_comp G (⇑r), Set.image_comp G (⇑r), hrbox,
        hrfloor] at h
      exact h
    -- the slice: `Q × {c} ↘ {(y₀, c)}`, by induction
    let sl : (Fin n → ℝ) →ᴬ[ℝ] (Fin n → ℝ) × ℝ :=
      (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (Fin n → ℝ) ((0 : Fin n → ℝ), c)
    have hsl : ∀ y, sl y = (y, c) := fun y => by simp [sl]
    have hslbox : ∀ y ∈ Q, sl y ∈ sweepBox Q (-1) 1 := fun y hy => by
      rw [hsl]
      exact ⟨hy, hc'.1.le, hc'.2.le⟩
    have hS : G '' sweepFloor Q c = (G ∘ sl) '' Q := by
      rw [Set.image_comp G (⇑sl)]
      refine congrArg (G '' ·) ?_
      ext q
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨q.1, h1, by rw [hsl, ← h2]⟩
      · rintro ⟨y, hy, rfl⟩
        rw [hsl]
        exact ⟨hy, rfl⟩
    have hIH := collapses_image_cube n (φ := G ∘ sl)
      (hGPL.comp (TauCeti.isPLOn_continuousAffineMap sl _) hslbox)
      (fun y hy y' hy' h => by
        have := hGinj (hslbox y hy) (hslbox y' hy') h
        rw [hsl, hsl, Prod.mk.injEq] at this
        exact this.1) hy₀
    have hval : (G ∘ sl) y₀ = φ x₀ := by
      simp only [Function.comp_apply, hsl, hG]
      rw [hx₀e]
    rw [himg, ← hval]
    exact hU.trans (hD.trans (hS ▸ hIH))

end Cube

end TopComb
