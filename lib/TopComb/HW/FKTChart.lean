module

public import TopComb.HW.FKTLemma4
public import TopComb.HW.FKTCollar

@[expose] public section

/-!
# Step B of Weber's theorem: Lemma 4 in the outer part of a simplex (W4, step 2)

Weber's Lemma 5 ([We67, §6]) applies Lemma 4 to the
outer parts `B₂ᵖ = σᵖ ∩ {G ∘ f ≥ 1}` of a simplex and `τ₂ = τ ∩ {G ∘ f ≥ 1}` of Weber's slice,
where `N = {G ≤ 1}` is the neighbourhood of the common face. These parts are not convex
(`{G ∘ f ≤ 1}` is a convex neighbourhood of the shrunken face), so `exists_trace_with_face` does
not apply directly. Here they get an explicit PL chart onto a product `F × [0,1]`, where `F` is
the union of the facets of the simplex opposite the vertices of the common face `γ`:

* the radial structure from a centre `b` of `γ` (`IsCentre`) is projective in the parameter
  `D ∈ [1, G(y)]`: `x = b + D⁻¹ (y - b)` with `y ∈ F` (`ProjCollar.projR b 1 (y, 1 - D)`), so its
  vertex interpolation is a PL embedding with the same images of subpolyhedra
  (`ProjCollar.exists_projCollar`);
* the fibrewise map `u ↦ D = 1 + max (lo u) (hi (u - 1) + G(y) - 1)` (`vlift`) is PL jointly in
  `(y, u)` and carries `[0,1]` onto `[1, G(y)]`;
* `F × [0,1]` is star-shaped from every point `(a', u₀)` with `a'` in the open face opposite `γ`
  and `0 < u₀ < 1`, and the open segments from such a point avoid the boundary of the product.

Main results:

* `exists_trace_star`: the generic cone in a region that is star-shaped from an affinely
  parametrized open family of apexes.
* `exists_trace_far` (**Lemma 4 for `B₂ᵖ` and `τ₂`**): a nonempty compact polyhedron
  `X ⊆ σ ∩ {G ≥ 1}` of dimension `≤ k`, `2k + 2 ≤ #(σ ∖ γ)`, lies in a collapsible compact
  polyhedron `C ⊆ σ ∩ {G ≥ 1}` of dimension `≤ k + 1` that meets `{G = 1}` and the boundary of the
  simplex only in `X`. The apex is an interior point of the chart, so `C ∩ ∂ = X ∩ ∂`; in Lemma 5
  `X ∩ ∂` lies in the link face, which gives Weber's condition (iv) of Lemma 4.

The supervisor's route (a) for this step (a chart from `BallComplementStmt` and the Alexander
trick rel boundary) needs that `B₂ᵖ` is a PL ball with a known boundary; the explicit chart below
gives this directly, so the Alexander trick is not used.
-/

noncomputable section

open Set Finset Module

namespace TopComb.HW

/-! ### The generic cone in a star-shaped region -/

section Star

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Preimages under injective affine maps** keep the dimension bound (general spaces). -/
theorem DimLE.preimage_affine' {ι : V →ᵃ[ℝ] E} (hι : Function.Injective ι) {S : Set E} {k : ℤ}
    (hS : DimLE S k) : DimLE (ι ⁻¹' S) k := by
  obtain ⟨n, P, hSP, hP⟩ := hS
  refine ⟨n, fun i => (P i).comap ι, fun u hu => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hSP hu)
    exact mem_iUnion.2 ⟨i, hi⟩
  · refine le_trans (Int.ofNat_le.2 ?_) (hP i)
    exact (Submodule.finrank_mono (AffineSubspace.direction_comap_le ι (P i))).trans
      (finrank_comap_le_of_injective ((AffineMap.linear_injective_iff ι).2 hι) _)

/-- **The generic cone in a star-shaped region.** Let `ι : V → E` be affine and injective,
`finrank V = M'`, `O ⊆ V` open and nonempty, and `X` a nonempty compact polyhedron of dimension
`≤ k` with `2k + 2 ≤ M'`. Suppose every segment from an apex in `ι(O)` to a point of `X` lies in
`D`, and misses `Bd` except possibly at its end in `X`. Then for some apex `a ∈ ι(O)` the cone
`coneSet a X` collapses onto `a`, is a compact polyhedron of dimension `≤ k + 1` containing `X`,
lies in `D`, and meets `Bd` only in `X`; it meets each of finitely many sets `Yⱼ` of dimension
`≤ mⱼ`, `k + mⱼ + 2 ≤ M'`, only in `X` (general position of the trace). -/
theorem exists_trace_star {M' : ℕ} (hV : finrank ℝ V = M') {D Bd : Set E} (ι : V →ᵃ[ℝ] E)
    (hι : Function.Injective ι) {O : Set V} (hO : IsOpen O) (hOne : O.Nonempty) {k : ℤ}
    {X : Set E} (hXp : IsCompactPolyhedron X) (hXne : X.Nonempty) (hXk : DimLE X k)
    (hk : 2 * k + 2 ≤ M')
    (hstar : ∀ a ∈ ι '' O, ∀ x ∈ X, ∀ t ∈ Icc (0 : ℝ) 1, t • x + (1 - t) • a ∈ D)
    (hBd : ∀ a ∈ ι '' O, ∀ x ∈ X, ∀ t ∈ Ico (0 : ℝ) 1, t • x + (1 - t) • a ∉ Bd)
    {r : ℕ} (Y : Fin r → Set E) (mY : Fin r → ℤ) (hY : ∀ j, DimLE (Y j) (mY j))
    (hYk : ∀ j, k + mY j + 2 ≤ M') :
    ∃ a ∈ ι '' O, Collapses (coneSet a X) {a} ∧ IsCompactPolyhedron (coneSet a X) ∧
      DimLE (coneSet a X) (k + 1) ∧ X ⊆ coneSet a X ∧ coneSet a X ⊆ D ∧
      coneSet a X ∩ Bd ⊆ X ∧ ∀ j, coneSet a X ∩ Y j ⊆ X := by
  obtain ⟨n, P, hXP, hP⟩ := hXk
  choose nY QY hYQ hQY using hY
  have h1 : ∀ᶠ u in genericFilter V, ∀ i j, ι u ∉ P i ⊔ P j := by
    simp only [Filter.eventually_all]
    intro i j
    have hd : DimLE (ι ⁻¹' ((P i ⊔ P j : AffineSubspace ℝ E) : Set E)) (2 * k + 1) := by
      refine DimLE.preimage_affine' hι (dimLE_of_subset (P := P i ⊔ P j) subset_rfl ?_)
      have := finrank_direction_sup_le (P i) (P j)
      have hi := hP i
      have hj := hP j
      omega
    exact hd.eventually_genericFilter_not_mem (by rw [hV]; omega)
  have h2 : ∀ᶠ u in genericFilter V, ∀ l, ∀ i j, ι u ∉ P i ⊔ QY l j := by
    simp only [Filter.eventually_all]
    intro l i j
    have hd : DimLE (ι ⁻¹' ((P i ⊔ QY l j : AffineSubspace ℝ E) : Set E)) (k + mY l + 1) := by
      refine DimLE.preimage_affine' hι (dimLE_of_subset (P := P i ⊔ QY l j) subset_rfl ?_)
      have := finrank_direction_sup_le (P i) (QY l j)
      have hi := hP i
      have hj := hQY l j
      omega
    exact hd.eventually_genericFilter_not_mem (by rw [hV]; have := hYk l; omega)
  obtain ⟨u, huO, hu1, hu2⟩ := genericFilter.exists_mem hO hOne (h1.and h2)
  have ha : ι u ∈ ι '' O := ⟨u, huO, rfl⟩
  have hinj : IsConeInjective (ι u) X := isConeInjective_of_not_mem_sup hXP hu1
  have hcol : Collapses (coneSet (ι u) X) {ι u} := collapses_coneSet hXp hXne hinj
  refine ⟨ι u, ha, hcol, isCompactPolyhedron_of_collapses_point hcol,
    DimLE.coneSet ⟨n, P, hXP, hP⟩ (ι u), fun x hx => ⟨x, hx, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩,
    ?_, ?_, fun l => coneSet_inter_subset hXP (hYQ l) (hu2 l)⟩
  · rintro _ ⟨y, hy, t, ht, rfl⟩
    exact hstar _ ha y hy t ht
  · rintro _ ⟨⟨y, hy, t, ht, rfl⟩, hB⟩
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst h1; simpa using hy
    · exact absurd hB (hBd _ ha y hy t ⟨ht.1, h1⟩)

/-- **The generic cone through a chart.** Let `h` be PL and injective on a compact polyhedron `M`
(the model), star-shaped from the apexes `ι w`, `w ∈ O` (`ι` affine and injective, `O` open and
nonempty), with the open segments from the apexes missing `MB`, and let `h` map only points of
`MB` into `Bd`. Then a nonempty compact polyhedron `X ⊆ h(M)` of dimension `≤ k`,
`2k + 2 ≤ dim V`, lies in a collapsible compact polyhedron `C ⊆ h(M)` of dimension `≤ k + 1`
with `C ∩ Bd ⊆ X`, meeting each of finitely many sets `Yⱼ` of dimension `≤ mⱼ`,
`k + mⱼ + 2 ≤ dim V`, only in `X`. -/
theorem exists_trace_of_chart_gp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {M MB : Set E'} (hMp : IsCompactPolyhedron M) {h : E' → E}
    (hhpl : TauCeti.IsPiecewiseAffineOn h M) (hhinj : InjOn h M) (ι : V →ᵃ[ℝ] E')
    (hι : Function.Injective ι) {O : Set V} (hO : IsOpen O) (hOne : O.Nonempty)
    (hstar : ∀ w ∈ O, ∀ x ∈ M, ∀ t ∈ Icc (0 : ℝ) 1, t • x + (1 - t) • ι w ∈ M)
    (havoid : ∀ w ∈ O, ∀ x ∈ M, ∀ t ∈ Ico (0 : ℝ) 1, t • x + (1 - t) • ι w ∉ MB)
    {Bd : Set E} (hcorr : ∀ q ∈ M, h q ∈ Bd → q ∈ MB) {k : ℤ} {X : Set E}
    (hXp : IsCompactPolyhedron X) (hXne : X.Nonempty) (hXk : DimLE X k)
    (hk : 2 * k + 2 ≤ finrank ℝ V) (hXM : X ⊆ h '' M) {r : ℕ} (Y : Fin r → Set E)
    (mY : Fin r → ℤ) (hY : ∀ j, DimLE (Y j) (mY j)) (hYk : ∀ j, k + mY j + 2 ≤ finrank ℝ V) :
    ∃ C : Set E, (∃ x₀, Collapses C {x₀}) ∧ IsCompactPolyhedron C ∧ DimLE C (k + 1) ∧
      X ⊆ C ∧ C ⊆ h '' M ∧ C ∩ Bd ⊆ X ∧ ∀ j, C ∩ Y j ⊆ X := by
  -- the PL inverse of the chart
  have hhPL : TauCeti.IsPLOn h M := hhpl.isPLOn
  let Φe := PLEquiv.ofInjOn' hMp hhPL hhinj (rfl : h '' M = h '' M)
  obtain ⟨-, g, -, hg, -, hge⟩ := Φe.exists_maps
  have hgM : ∀ y ∈ h '' M, g y ∈ M ∧ h (g y) = y := fun y hy => by
    have h1 := hge ⟨y, hy⟩
    refine ⟨h1 ▸ (Φe.toHomeomorph.symm ⟨y, hy⟩).2, ?_⟩
    rw [h1]
    have h2 := PLEquiv.ofInjOn'_apply hMp hhPL hhinj rfl (Φe.toHomeomorph.symm ⟨y, hy⟩)
    rw [← h2]
    simp [Φe]
  have hgPA : TauCeti.IsPiecewiseAffineOn g (h '' M) :=
    hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (hMp.isCompact.image_of_continuousOn hhPL.continuousOn)
  set XM := g '' X with hXM_def
  have hXM' : XM ⊆ M := by rintro _ ⟨x, hx, rfl⟩; exact (hgM x (hXM hx)).1
  have hhXM : h '' XM = X := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [(hgM x (hXM hx)).2]
      exact hx
    · intro hz
      exact ⟨g z, ⟨z, hz, rfl⟩, (hgM z (hXM hz)).2⟩
  have hXMp : IsCompactPolyhedron XM := hXp.image (hg.mono hXM)
  have hXMk : DimLE XM k := DimLE.image_of_isPiecewiseAffineOn hgPA hXk hXM
  have hYMk : ∀ j, DimLE (g '' (Y j ∩ h '' M)) (mY j) := fun j =>
    DimLE.image_of_isPiecewiseAffineOn hgPA ((hY j).mono inter_subset_left le_rfl)
      inter_subset_right
  -- the generic cone in the model
  obtain ⟨a, -, hcol, hcp, hcd, hXc, hcM, hcB, hcY⟩ := exists_trace_star rfl (D := M) (Bd := MB)
    ι hι hO hOne hXMp (hXne.image g) hXMk hk
    (fun a ha x hx t ht => by
      obtain ⟨w, hw, rfl⟩ := ha
      exact hstar w hw x (hXM' hx) t ht)
    (fun a ha x hx t ht => by
      obtain ⟨w, hw, rfl⟩ := ha
      exact havoid w hw x (hXM' hx) t ht) (fun j => g '' (Y j ∩ h '' M)) mY hYMk hYk
  refine ⟨h '' coneSet a XM, ⟨h a, ?_⟩, hcp.image (hhPL.mono hcM),
    DimLE.image_of_isPiecewiseAffineOn hhpl hcd hcM, ?_, Set.image_mono hcM, ?_, fun j => ?_⟩
  · have := hcol.image isCompact_singleton (hhpl.mono hcM) (hhinj.mono hcM)
    rwa [Set.image_singleton] at this
  · rw [← hhXM]; exact Set.image_mono hXc
  · rintro _ ⟨⟨q, hq, rfl⟩, hz⟩
    obtain ⟨x, hx, rfl⟩ := hcB ⟨hq, hcorr q (hcM hq) hz⟩
    rw [(hgM x (hXM hx)).2]
    exact hx
  · rintro _ ⟨⟨q, hq, rfl⟩, hz⟩
    have hqM := hcM hq
    have hgq := hgM (h q) ⟨q, hqM, rfl⟩
    have hgq' : g (h q) = q := hhinj hgq.1 hqM hgq.2
    obtain ⟨x, hx, rfl⟩ := hcY j ⟨hq, ⟨h q, ⟨hz, q, hqM, rfl⟩, hgq'⟩⟩
    rw [(hgM x (hXM hx)).2]
    exact hx

/-- **The generic cone through a chart** (`exists_trace_of_chart_gp` without the sets `Yⱼ`). -/
theorem exists_trace_of_chart {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {M MB : Set E'} (hMp : IsCompactPolyhedron M) {h : E' → E}
    (hhpl : TauCeti.IsPiecewiseAffineOn h M) (hhinj : InjOn h M) (ι : V →ᵃ[ℝ] E')
    (hι : Function.Injective ι) {O : Set V} (hO : IsOpen O) (hOne : O.Nonempty)
    (hstar : ∀ w ∈ O, ∀ x ∈ M, ∀ t ∈ Icc (0 : ℝ) 1, t • x + (1 - t) • ι w ∈ M)
    (havoid : ∀ w ∈ O, ∀ x ∈ M, ∀ t ∈ Ico (0 : ℝ) 1, t • x + (1 - t) • ι w ∉ MB)
    {Bd : Set E} (hcorr : ∀ q ∈ M, h q ∈ Bd → q ∈ MB) {k : ℤ} {X : Set E}
    (hXp : IsCompactPolyhedron X) (hXne : X.Nonempty) (hXk : DimLE X k)
    (hk : 2 * k + 2 ≤ finrank ℝ V) (hXM : X ⊆ h '' M) :
    ∃ C : Set E, (∃ x₀, Collapses C {x₀}) ∧ IsCompactPolyhedron C ∧ DimLE C (k + 1) ∧
      X ⊆ C ∧ C ⊆ h '' M ∧ C ∩ Bd ⊆ X := by
  obtain ⟨C, h1, h2, h3, h4, h5, h6, -⟩ := exists_trace_of_chart_gp hMp hhpl hhinj ι hι hO hOne
    hstar havoid hcorr hXp hXne hXk hk hXM (r := 0) ![] ![] (fun j => j.elim0)
    (fun j => j.elim0)
  exact ⟨C, h1, h2, h3, h4, h5, h6⟩

end Star

/-! ### The fibrewise lift `[0,1] → [0, φ]` -/

section Lift

/-- The fibrewise lift `u ↦ max (lo u) (hi (u - 1) + φ)`: for `0 < lo ≤ φ ≤ hi` an increasing PL
bijection of `[0,1]` onto `[0, φ]`, PL jointly in `(φ, u)`. -/
def vlift (lo hi φ u : ℝ) : ℝ := max (lo * u) (hi * (u - 1) + φ)

/-- The inverse of `vlift`. -/
def vdrop (lo hi φ v : ℝ) : ℝ := min (v / lo) ((v - φ) / hi + 1)

variable {lo hi φ : ℝ}

theorem vlift_zero (hφ : φ ≤ hi) : vlift lo hi φ 0 = 0 := by
  unfold vlift; rw [max_eq_left (by linarith)]; ring

theorem vlift_one (hφ : lo ≤ φ) : vlift lo hi φ 1 = φ := by
  unfold vlift; rw [max_eq_right (by linarith)]; ring

theorem vlift_strictMono (hlo : 0 < lo) (hhi : 0 < hi) : StrictMono (vlift lo hi φ) := by
  intro u v huv
  unfold vlift
  exact max_lt (lt_max_of_lt_left (by nlinarith)) (lt_max_of_lt_right (by nlinarith))

theorem vlift_injective (hlo : 0 < lo) (hhi : 0 < hi) : Function.Injective (vlift lo hi φ) :=
  (vlift_strictMono hlo hhi).injective

theorem vlift_nonneg {u : ℝ} (hu : 0 ≤ u) (hlo : 0 < lo) : 0 ≤ vlift lo hi φ u :=
  le_max_of_le_left (by positivity)

theorem vlift_le (hlo0 : 0 < lo) (hhi : 0 < hi) (hφ : lo ≤ φ) {u : ℝ} (hu : u ≤ 1) :
    vlift lo hi φ u ≤ φ := by
  have h := (vlift_strictMono (φ := φ) hlo0 hhi).monotone hu
  rwa [vlift_one hφ] at h

theorem vlift_vdrop (hlo : 0 < lo) (hhi : 0 < hi) (v : ℝ) :
    vlift lo hi φ (vdrop lo hi φ v) = v := by
  unfold vlift vdrop
  rcases le_total (v / lo) ((v - φ) / hi + 1) with h | h
  · rw [min_eq_left h]
    have e1 : lo * (v / lo) = v := by field_simp
    have : hi * (v / lo - 1) + φ ≤ v := by
      have := mul_le_mul_of_nonneg_left h hhi.le
      rw [mul_add, mul_div_cancel₀ _ hhi.ne', mul_one] at this
      nlinarith
    rw [e1, max_eq_left this]
  · rw [min_eq_right h]
    have e2 : hi * ((v - φ) / hi + 1 - 1) + φ = v := by field_simp; ring
    have : lo * ((v - φ) / hi + 1) ≤ v := by
      have := mul_le_mul_of_nonneg_left h hlo.le
      rw [mul_div_cancel₀ _ hlo.ne'] at this
      exact this
    rw [e2, max_eq_right this]

theorem vdrop_mem (hlo : 0 < lo) (hhi : 0 < hi) (hφlo : lo ≤ φ) (hφhi : φ ≤ hi) {v : ℝ}
    (hv : v ∈ Icc 0 φ) : vdrop lo hi φ v ∈ Icc (0 : ℝ) 1 := by
  have hm := vlift_strictMono (φ := φ) hlo hhi
  have h := vlift_vdrop (φ := φ) hlo hhi v
  constructor
  · by_contra hneg
    have := hm (not_le.1 hneg)
    rw [h, vlift_zero hφhi] at this
    linarith [hv.1]
  · by_contra hgt
    have := hm (not_le.1 hgt)
    rw [h, vlift_one hφlo] at this
    linarith [hv.2]

theorem isPiecewiseAffineOn_vlift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {a b : E → ℝ} (ha : TauCeti.IsPiecewiseAffineOn a S)
    (hb : TauCeti.IsPiecewiseAffineOn b S) (lo hi : ℝ) :
    TauCeti.IsPiecewiseAffineOn (fun x => vlift lo hi (a x) (b x)) S := by
  have h1 := hb.clm_comp (lo • ContinuousLinearMap.id ℝ ℝ)
  have h2 := ((hb.sub (TauCeti.isPiecewiseAffineOn_const (1 : ℝ) S)).clm_comp
    (hi • ContinuousLinearMap.id ℝ ℝ)).add ha
  refine (h1.max h2).congr fun x _ => ?_
  simp [vlift, smul_eq_mul]

end Lift

/-! ### The outer part of a simplex -/

section Simplex

variable {n : ℕ} {s γ : Finset (Fin n → ℝ)}

/-- The union of the facets of `conv s` opposite the vertices of `γ` (the far boundary). -/
def farSet (s γ : Finset (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  ⋃ e : γ, convexHull ℝ ((s.erase e.1 : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))

/-- The union of the facets of `conv s` opposite the vertices outside `γ`. -/
def sideSet (s γ : Finset (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  ⋃ a : ↥(s \ γ), convexHull ℝ ((s.erase a.1 : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))

theorem farSet_subset : farSet s γ ⊆ convexHull ℝ (s : Set (Fin n → ℝ)) := by
  refine iUnion_subset fun e => convexHull_mono ?_
  exact_mod_cast Finset.erase_subset _ _

theorem isCompactPolyhedron_farSet : IsCompactPolyhedron (farSet s γ) :=
  IsCompactPolyhedron.iUnion fun _ => isCompactPolyhedron_convexHull_finset _

theorem isCompactPolyhedron_sideSet : IsCompactPolyhedron (sideSet s γ) :=
  IsCompactPolyhedron.iUnion fun _ => isCompactPolyhedron_convexHull_finset _

/-- `b` is a **centre** of `γ` with weights `β`: a combination of the vertices of `γ` with
positive weights of sum `1` (a point of the open face of `γ`). -/
def IsCentre (γ : Finset (Fin n → ℝ)) (b : Fin n → ℝ) (β : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ e ∈ γ, 0 < β e) ∧ ∑ e ∈ γ, β e = 1 ∧ ∑ e ∈ γ, β e • e = b

variable {b : Fin n → ℝ} {β : (Fin n → ℝ) → ℝ}

/-- The barycentre is a centre. -/
theorem isCentre_bary (hγ : γ.Nonempty) : IsCentre γ (bary γ) fun _ => (#γ : ℝ)⁻¹ := by
  have := Finset.card_pos.2 hγ
  exact ⟨fun _ _ => by positivity, sum_inv_card_finset hγ, rfl⟩

/-- The weights of `lineMap b y l` for a centre `b` of `γ ⊆ s`. -/
theorem lineMap_bary_weights (hb : IsCentre γ b β) (hγs : γ ⊆ s) (c : (Fin n → ℝ) → ℝ) (l : ℝ) :
    AffineMap.lineMap b (∑ e ∈ s, c e • e) l =
      ∑ e ∈ s, ((if e ∈ γ then β e else 0) + l * (c e - if e ∈ γ then β e else 0)) • e := by
  have hb' : b = ∑ e ∈ s, (if e ∈ γ then β e else 0) • e := by
    rw [← hb.2.2, ← Finset.sum_subset hγs fun v _ hv => by simp [hv]]
    exact Finset.sum_congr rfl fun v hv => by simp [hv]
  rw [hb', lineMap_sum]

theorem sum_lineMap_bary_weights (hb : IsCentre γ b β) (hγs : γ ⊆ s) {c : (Fin n → ℝ) → ℝ}
    (hc1 : ∑ e ∈ s, c e = 1) (l : ℝ) :
    ∑ e ∈ s, ((if e ∈ γ then β e else 0) + l * (c e - if e ∈ γ then β e else 0)) = 1 := by
  have hb1 : ∑ e ∈ s, (if e ∈ γ then β e else 0) = 1 := by
    rw [← Finset.sum_subset hγs fun v _ hv => by simp [hv], ← hb.2.1]
    exact Finset.sum_congr rfl fun v hv => by simp [hv]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hb1, hc1]
  ring

theorem IsCentre.mem (hb : IsCentre γ b β) : b ∈ convexHull ℝ (γ : Set (Fin n → ℝ)) := by
  rw [← hb.2.2]
  exact Convex.sum_mem (convex_convexHull ℝ _) (fun e he => (hb.1 e he).le) hb.2.1
    fun e he => subset_convexHull ℝ _ he

theorem IsCentre.nonempty (hb : IsCentre γ b β) : γ.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := hb.2.1
  simp [h] at this

/-- A weight of a point of `conv s` that is positive keeps it off the opposite facet; so a point
of a facet has weight `0` at the opposite vertex. -/
theorem weight_eq_zero_of_mem (hs : AffineIndependent ℝ ((↑) : s → Fin n → ℝ))
    {c : (Fin n → ℝ) → ℝ} (hc0 : ∀ e ∈ s, 0 ≤ c e) (hc1 : ∑ e ∈ s, c e = 1) {e₀ : Fin n → ℝ}
    (he₀ : e₀ ∈ s)
    (hmem : ∑ e ∈ s, c e • e ∈ convexHull ℝ ((s.erase e₀ : Finset (Fin n → ℝ)) : Set _)) :
    c e₀ = 0 := by
  by_contra h
  exact not_mem_convexHull_erase hs hc1 he₀ (lt_of_le_of_ne (hc0 e₀ he₀) (Ne.symm h)) hmem

/-- **Beyond the far boundary.** The ray from a centre `b` of `γ` through a point `y` of a
facet opposite a vertex of `γ` leaves `conv s` at `y`. -/
theorem lineMap_not_mem_of_far (hs : AffineIndependent ℝ ((↑) : s → Fin n → ℝ))
    (hb : IsCentre γ b β) (hγs : γ ⊆ s) {e₀ y : Fin n → ℝ} (he₀ : e₀ ∈ γ)
    (hy : y ∈ convexHull ℝ ((s.erase e₀ : Finset (Fin n → ℝ)) : Set _)) {μ : ℝ} (hμ : 1 < μ) :
    AffineMap.lineMap b y μ ∉ convexHull ℝ (s : Set (Fin n → ℝ)) := by
  have hys : y ∈ convexHull ℝ (s : Set (Fin n → ℝ)) :=
    convexHull_mono (by exact_mod_cast Finset.erase_subset _ _) hy
  obtain ⟨c, hc0, -, hc1, rfl⟩ := exists_weights hys
  have hce : c e₀ = 0 := weight_eq_zero_of_mem hs (fun e _ => hc0 e) hc1 (hγs he₀) hy
  intro hz
  obtain ⟨w, hw0, -, hw1, hwz⟩ := exists_weights hz
  rw [lineMap_bary_weights hb hγs] at hwz
  have := hs.eq_of_sum_eq_sum_subtype (by rw [hw1, sum_lineMap_bary_weights hb hγs hc1]) hwz e₀
    (hγs he₀)
  simp only [hce, he₀, ↓reduceIte] at this
  have hpos : 0 < β e₀ := hb.1 e₀ he₀
  nlinarith [hw0 e₀]

/-- On a segment from a centre `b` of `γ` with parameter `l < 1`, points do not lie on a
facet opposite a vertex of `γ`. -/
theorem lineMap_not_mem_far_face (hs : AffineIndependent ℝ ((↑) : s → Fin n → ℝ))
    (hb : IsCentre γ b β) (hγs : γ ⊆ s) {e₀ y : Fin n → ℝ} (he₀ : e₀ ∈ γ)
    (hy : y ∈ convexHull ℝ (s : Set (Fin n → ℝ))) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) :
    AffineMap.lineMap b y l ∉
      convexHull ℝ ((s.erase e₀ : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
  obtain ⟨c, hc0, -, hc1, rfl⟩ := exists_weights hy
  rw [lineMap_bary_weights hb hγs]
  refine not_mem_convexHull_erase hs (sum_lineMap_bary_weights hb hγs hc1 l) (hγs he₀) ?_
  simp only [he₀, ↓reduceIte]
  have hpos : 0 < β e₀ := hb.1 e₀ he₀
  nlinarith [hc0 e₀]

/-- A point of a segment from `b` (positive parameter) on a facet opposite a vertex `a ∉ γ` comes
from a point `y` on that facet. -/
theorem mem_side_of_lineMap (hs : AffineIndependent ℝ ((↑) : s → Fin n → ℝ)) (hb : IsCentre γ b β)
    (hγs : γ ⊆ s) {a y : Fin n → ℝ} (ha : a ∈ s \ γ)
    (hy : y ∈ convexHull ℝ (s : Set (Fin n → ℝ))) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hz : AffineMap.lineMap b y l ∈
      convexHull ℝ ((s.erase a : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))) :
    y ∈ convexHull ℝ ((s.erase a : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
  obtain ⟨c, hc0, -, hc1, rfl⟩ := exists_weights hy
  obtain ⟨has, haγ⟩ := Finset.mem_sdiff.1 ha
  rw [lineMap_bary_weights hb hγs] at hz
  have h0 := weight_eq_zero_of_mem hs (fun e _ => by
      have h1 : (0 : ℝ) ≤ if e ∈ γ then β e else 0 := by
        split_ifs with he
        · exact (hb.1 e he).le
        · exact le_rfl
      nlinarith [hc0 e]) (sum_lineMap_bary_weights hb hγs hc1 l) has hz
  simp only [haγ, ↓reduceIte] at h0
  have hca : c a = 0 := by
    have : l * c a = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hl.ne'
  exact mem_convexHull_erase (fun e _ => hc0 e) hc1 hca

theorem lineMap_eq_add (p q : Fin n → ℝ) (r : ℝ) :
    AffineMap.lineMap p q r = p + r • (q - p) := IsGaugeAt.lineMap_eq p q r

/-- **Rays from a centre meet the far boundary once.** -/
theorem far_ray_inj (hs : AffineIndependent ℝ ((↑) : s → Fin n → ℝ)) (hb : IsCentre γ b β)
    (hγs : γ ⊆ s) {y y' : Fin n → ℝ} (hy : y ∈ farSet s γ) (hy' : y' ∈ farSet s γ)
    {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l')
    (h : AffineMap.lineMap b y l = AffineMap.lineMap b y' l') :
    y = y' ∧ l = l' := by
  wlog hle : l' ≤ l generalizing y y' l l'
  · obtain ⟨h1, h2⟩ := this hy' hy hl' hl h.symm (le_of_not_ge hle)
    exact ⟨h1.symm, h2.symm⟩
  rw [lineMap_eq_add, lineMap_eq_add] at h
  have h' : l • (y - b) = l' • (y' - b) := add_left_cancel h
  have hy'eq : y' = AffineMap.lineMap b y (l / l') := by
    rw [lineMap_eq_add, div_eq_inv_mul, mul_smul, h', smul_smul, inv_mul_cancel₀ hl'.ne',
      one_smul, add_sub_cancel]
  obtain ⟨e, he⟩ := mem_iUnion.1 hy
  have hle' : l / l' ≤ 1 := by
    by_contra hgt
    exact lineMap_not_mem_of_far hs hb hγs e.2 he (not_le.1 hgt)
      (hy'eq ▸ farSet_subset hy')
  have hll : l = l' := le_antisymm ((div_le_one hl').1 hle') hle
  subst hll
  refine ⟨?_, rfl⟩
  rw [hy'eq, div_self hl.ne', AffineMap.lineMap_apply_one]

/-- **The radial decomposition.** A point `x ≠ b` of `conv s` is `lineMap b y l` with `y` in the
far boundary and `0 < l ≤ 1`. -/
theorem exists_far_of_mem (hs : AffineIndependent ℝ ((↑) : s → Fin n → ℝ)) (hb : IsCentre γ b β)
    (hγs : γ ⊆ s) {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ (s : Set (Fin n → ℝ)))
    (hxb : x ≠ b) :
    ∃ y ∈ farSet s γ, ∃ l ∈ Ioc (0 : ℝ) 1, x = AffineMap.lineMap b y l := by
  have hbs : b ∈ convexHull ℝ (s : Set (Fin n → ℝ)) :=
    convexHull_mono (by exact_mod_cast hγs) hb.mem
  obtain ⟨L, hL, e, hes, hmem, hbn⟩ := exists_exit_face hs hbs hx hxb
  have heγ : e ∈ γ := by
    by_contra he
    apply hbn
    refine convexHull_mono ?_ hb.mem
    intro v hv
    exact Finset.mem_erase.2 ⟨fun h => he (h ▸ hv), hγs hv⟩
  have hL0 : 0 < L := by linarith
  refine ⟨_, mem_iUnion.2 ⟨⟨e, heγ⟩, hmem⟩, L⁻¹, ⟨inv_pos.2 hL0, inv_le_one_of_one_le₀ hL⟩, ?_⟩
  rw [lineMap_eq_add, lineMap_eq_add, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hL0.ne',
    one_smul, add_sub_cancel]

/-- An apex for the model `farSet × [0,1]`: second coordinate in `(0,1)`, first coordinate with
barycentric weights vanishing on `γ` and positive on `s ∖ γ`. -/
def GoodApex (s γ : Finset (Fin n → ℝ)) (a : (Fin n → ℝ) × ℝ) : Prop :=
  a.2 ∈ Ioo (0 : ℝ) 1 ∧ ∃ c : (Fin n → ℝ) → ℝ, (∀ e ∈ s, 0 ≤ c e) ∧ ∑ e ∈ s, c e = 1 ∧
    (∀ e ∈ γ, c e = 0) ∧ (∀ e ∈ s \ γ, 0 < c e) ∧ ∑ e ∈ s, c e • e = a.1

/-- The boundary of the model `farSet × [0,1]`: bottom, top, and the side over `sideSet`. -/
def modelBd (s γ : Finset (Fin n → ℝ)) : Set ((Fin n → ℝ) × ℝ) :=
  farSet s γ ×ˢ Set.Icc 0 0 ∪ farSet s γ ×ˢ Set.Icc 1 1 ∪
    (farSet s γ ∩ sideSet s γ) ×ˢ Set.Icc 0 1

/-- The model is star-shaped from a good apex. -/
theorem star_of_goodApex {a x : (Fin n → ℝ) × ℝ} (ha : GoodApex s γ a)
    (hx : x ∈ farSet s γ ×ˢ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • x + (1 - t) • a ∈ farSet s γ ×ˢ Icc (0 : ℝ) 1 := by
  obtain ⟨⟨hu0, hu1⟩, c, hc0, hc1, hcγ, -, hca⟩ := ha
  obtain ⟨hxF, hx0, hx1⟩ := hx
  obtain ⟨e, he⟩ := mem_iUnion.1 hxF
  refine ⟨mem_iUnion.2 ⟨e, ?_⟩, ?_, ?_⟩
  · have ha' : a.1 ∈ convexHull ℝ ((s.erase e.1 : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
      rw [← hca]; exact mem_convexHull_erase hc0 hc1 (hcγ e.1 e.2)
    simp only [Prod.fst_add, Prod.smul_fst]
    exact (convex_convexHull ℝ _) he ha' ht.1 (by linarith [ht.2]) (by ring)
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith [ht.1, ht.2]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith [ht.1, ht.2]

/-- The open segments from a good apex into the model miss its boundary. -/
theorem not_mem_modelBd (hs : AffineIndependent ℝ ((↑) : s → Fin n → ℝ))
    {a x : (Fin n → ℝ) × ℝ} (ha : GoodApex s γ a) (hx : x ∈ farSet s γ ×ˢ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : t • x + (1 - t) • a ∉ modelBd s γ := by
  obtain ⟨⟨hu0, hu1⟩, c, hc0, hc1, -, hcpos, hca⟩ := ha
  obtain ⟨hxF, hx0, hx1⟩ := hx
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hsnd0 : 0 < (t • x + (1 - t) • a).2 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith [ht.1]
  have hsnd1 : (t • x + (1 - t) • a).2 < 1 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith [ht.1]
  rintro ((⟨-, -, h0⟩ | ⟨-, h1, -⟩) | ⟨⟨-, hside⟩, -⟩)
  · linarith
  · linarith
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hside
    obtain ⟨cx, hcx0, -, hcx1, hcxx⟩ :=
      exists_weights (farSet_subset (s := s) (γ := γ) hxF)
    have hw : (t • x + (1 - t) • a).1 = ∑ e ∈ s, (t * cx e + (1 - t) * c e) • e := by
      simp only [Prod.fst_add, Prod.smul_fst, add_smul, Finset.sum_add_distrib, ← smul_smul,
        ← Finset.smul_sum, hcxx, hca]
    rw [hw] at hj
    refine not_mem_convexHull_erase hs ?_ (Finset.mem_sdiff.1 j.2).1 ?_ hj
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcx1, hc1]; ring
    · have := hcpos j.1 j.2
      nlinarith [hcx0 j.1, ht.1]

/-- Extension by zero of a function on `s ∖ γ`. -/
def extW (s γ : Finset (Fin n → ℝ)) (w : ↥(s \ γ) → ℝ) (e : Fin n → ℝ) : ℝ :=
  if h : e ∈ s \ γ then w ⟨e, h⟩ else 0

theorem sum_extW_smul {M : Type*} [AddCommMonoid M] [Module ℝ M] (w : ↥(s \ γ) → ℝ)
    (g : (Fin n → ℝ) → M) : ∑ j : ↥(s \ γ), w j • g j.1 = ∑ e ∈ s, extW s γ w e • g e := by
  have h1 : ∑ e ∈ s, extW s γ w e • g e = ∑ e ∈ s \ γ, extW s γ w e • g e :=
    (Finset.sum_subset Finset.sdiff_subset fun e _ he => by simp [extW, he]).symm
  rw [h1, ← Finset.sum_coe_sort (s \ γ)]
  exact Finset.sum_congr rfl fun j _ => by simp [extW, j.2]

theorem sum_extW (w : ↥(s \ γ) → ℝ) : ∑ j : ↥(s \ γ), w j = ∑ e ∈ s, extW s γ w e := by
  simpa using sum_extW_smul (s := s) (γ := γ) w (fun _ => (1 : ℝ))

/-- **The apex family.** An injective affine map from `ℝ^{s ∖ γ}` and a nonempty open set whose
image consists of good apexes. -/
theorem exists_apex_family (hs : AffineIndependent ℝ ((↑) : s → Fin n → ℝ))
    (hA : (s \ γ).Nonempty) :
    ∃ (ι : (↥(s \ γ) → ℝ) →ᵃ[ℝ] (Fin n → ℝ) × ℝ) (O : Set (↥(s \ γ) → ℝ)),
      Function.Injective ι ∧ IsOpen O ∧ O.Nonempty ∧ ∀ w ∈ O, GoodApex s γ (ι w) := by
  classical
  obtain ⟨a₁, ha₁⟩ := hA
  set a₀ : ↥(s \ γ) := ⟨a₁, ha₁⟩
  set L : (↥(s \ γ) → ℝ) →ₗ[ℝ] (Fin n → ℝ) × ℝ :=
    LinearMap.prod (∑ j : ↥(s \ γ), (LinearMap.proj j).smulRight (j.1 - a₀.1))
      (LinearMap.proj a₀) with hL
  set ι : (↥(s \ γ) → ℝ) →ᵃ[ℝ] (Fin n → ℝ) × ℝ :=
    L.toAffineMap + AffineMap.const ℝ _ (a₀.1, (0 : ℝ)) with hι
  have happ : ∀ w, ι w = (∑ j, w j • (j.1 - a₀.1) + a₀.1, w a₀) := fun w => by
    simp [hι, hL]
  have hfst : ∀ w, (ι w).1 = ∑ e ∈ s, (extW s γ w e +
      (if e = a₀.1 then 1 - ∑ j, w j else 0)) • e := fun w => by
    rw [happ]
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul]
    have hm : a₀.1 ∈ s := (Finset.mem_sdiff.1 ha₁).1
    have hx := sum_extW_smul (s := s) (γ := γ) w (fun e => e)
    rw [Finset.sum_ite_eq' s]
    simp only [hm, ↓reduceIte]
    rw [hx, sub_smul, one_smul]
    abel
  have hsum : ∀ w, ∑ e ∈ s, (extW s γ w e + (if e = a₀.1 then 1 - ∑ j, w j else 0)) = 1 :=
    fun w => by
      have hm : a₀.1 ∈ s := (Finset.mem_sdiff.1 ha₁).1
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' s]
      simp only [hm, ↓reduceIte]
      rw [← sum_extW]
      ring
  refine ⟨ι, {w | ∀ j, 0 < w j} ∩ {w | ∑ j, w j - w a₀ < 1} ∩ {w | w a₀ < 1}, ?_, ?_, ?_, ?_⟩
  · intro w w' hww
    have h1 := congrArg Prod.fst hww
    have h2 : w a₀ = w' a₀ := by simpa [happ] using congrArg Prod.snd hww
    rw [hfst, hfst] at h1
    have heq := hs.eq_of_sum_eq_sum_subtype (by rw [hsum, hsum]) h1
    funext j
    by_cases hj : j = a₀
    · rw [hj, h2]
    · have := heq j.1 (Finset.mem_sdiff.1 j.2).1
      have hj' : j.1 ≠ a₀.1 := fun h => hj (Subtype.ext h)
      simpa [extW, j.2, hj'] using this
  · refine ((?_ : IsOpen {w : ↥(s \ γ) → ℝ | ∀ j, 0 < w j}).inter
      (isOpen_lt (by fun_prop) continuous_const)).inter (isOpen_lt (by fun_prop) continuous_const)
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  · have h : 1 ≤ Fintype.card ↥(s \ γ) := Fintype.card_pos_iff.2 ⟨a₀⟩
    have hN : (1 : ℝ) ≤ Fintype.card ↥(s \ γ) := by exact_mod_cast h
    refine ⟨fun _ => ((Fintype.card ↥(s \ γ) : ℝ) + 1)⁻¹, ⟨⟨fun _ => by positivity, ?_⟩, ?_⟩⟩
    · show ∑ _j : ↥(s \ γ), ((Fintype.card ↥(s \ γ) : ℝ) + 1)⁻¹ -
        ((Fintype.card ↥(s \ γ) : ℝ) + 1)⁻¹ < 1
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← sub_one_mul,
        mul_inv_lt_iff₀ (by positivity)]
      linarith
    · show ((Fintype.card ↥(s \ γ) : ℝ) + 1)⁻¹ < 1
      exact inv_lt_one_of_one_lt₀ (by linarith)
  · rintro w ⟨⟨hpos, hlt⟩, hlt1⟩
    have hpos' : ∀ j, 0 < w j := hpos
    have hlt' : ∑ j, w j - w a₀ < 1 := hlt
    have hc : ∀ e (he : e ∈ s \ γ), extW s γ w e + (if e = a₀.1 then 1 - ∑ j, w j else 0) =
        if e = a₀.1 then w a₀ + 1 - ∑ j, w j else w ⟨e, he⟩ := fun e he => by
      by_cases he0 : e = a₀.1
      · simp only [extW, he0, ↓reduceIte]
        simp only [a₀.2, dite_true, Subtype.coe_eta]; ring
      · simp only [extW, he, dite_true, he0, ↓reduceIte, add_zero]
    have hcpos : ∀ e (he : e ∈ s \ γ),
        0 < extW s γ w e + (if e = a₀.1 then 1 - ∑ j, w j else 0) := fun e he => by
      rw [hc e he]
      split_ifs
      · linarith
      · exact hpos' _
    have hc0 : ∀ e ∉ s \ γ, extW s γ w e + (if e = a₀.1 then 1 - ∑ j, w j else 0) = 0 :=
      fun e he => by
        have he0 : e ≠ a₀.1 := fun h => he (by rw [h]; exact a₀.2)
        simp [extW, he, he0]
    refine ⟨by rw [happ]; exact ⟨hpos' a₀, hlt1⟩, _, fun e _ => ?_, hsum w, fun e he => ?_,
      hcpos, (hfst w).symm⟩
    · by_cases hsg : e ∈ s \ γ
      · exact (hcpos e hsg).le
      · rw [hc0 e hsg]
    · exact hc0 e fun h => (Finset.mem_sdiff.1 h).2 he

/-- The rays from `b` through a set `Y`: the points `lineMap b y l`, `y ∈ Y`, `0 < l ≤ 1`. -/
def raysThrough (b : Fin n → ℝ) (Y : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ∃ y ∈ Y, ∃ l ∈ Ioc (0 : ℝ) 1, x = AffineMap.lineMap b y l}

/-- **The chart of the outer part of a simplex.** Under the hypotheses of `exists_trace_far`, an
injective PL map `h` on `F × [0,1]` (`F` the facets opposite the vertices of `γ`) maps onto the
outer part `conv s ∩ {Gf ≥ 1}`, maps `Y × [0,1]` onto the part on the rays through a given
subpolyhedron `Y ⊆ F`, and maps only the points of the boundary `modelBd` of the model into
`{Gf = 1}` or the boundary of the simplex. -/
theorem exists_farChart (hs : AffineIndependent ℝ ((↑) : s → Fin n → ℝ)) (hb : IsCentre γ b β)
    (hγs : γ ⊆ s) (hA : (s \ γ).Nonempty) {Gf : (Fin n → ℝ) → ℝ}
    (hGpl : TauCeti.IsPiecewiseAffineOn Gf (convexHull ℝ (s : Set (Fin n → ℝ))))
    (hhom : ∀ x ∈ convexHull ℝ (s : Set (Fin n → ℝ)), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Gf (AffineMap.lineMap b x t) = t * Gf x)
    (hfar : ∀ y ∈ farSet s γ, 1 < Gf y) {Y : Set (Fin n → ℝ)} (hYp : IsCompactPolyhedron Y)
    (hYF : Y ⊆ farSet s γ) :
    ∃ h : (Fin n → ℝ) × ℝ → Fin n → ℝ,
      TauCeti.IsPiecewiseAffineOn h (farSet s γ ×ˢ Icc (0 : ℝ) 1) ∧
      InjOn h (farSet s γ ×ˢ Icc (0 : ℝ) 1) ∧
      h '' (farSet s γ ×ˢ Icc (0 : ℝ) 1) =
        convexHull ℝ (s : Set (Fin n → ℝ)) ∩ {x | 1 ≤ Gf x} ∧
      h '' (Y ×ˢ Icc (0 : ℝ) 1) =
        convexHull ℝ (s : Set (Fin n → ℝ)) ∩ {x | 1 ≤ Gf x} ∩ raysThrough b Y ∧
      ∀ q ∈ farSet s γ ×ˢ Icc (0 : ℝ) 1,
        h q ∈ ({x | Gf x = 1} ∪ farSet s γ ∪ sideSet s γ) → q ∈ modelBd s γ := by
  classical
  set F := farSet s γ with hF_def
  have hbs : b ∈ convexHull ℝ (s : Set (Fin n → ℝ)) :=
    convexHull_mono (by exact_mod_cast hγs) hb.mem
  have hFs : F ⊆ convexHull ℝ (s : Set (Fin n → ℝ)) := farSet_subset
  have hFp : IsCompactPolyhedron F := isCompactPolyhedron_farSet
  have hFne : F.Nonempty := by
    obtain ⟨e, he⟩ := hb.nonempty
    obtain ⟨a, ha⟩ := hA
    have has : a ∈ s.erase e := Finset.mem_erase.2
      ⟨fun h => (Finset.mem_sdiff.1 ha).2 (by rw [h]; exact he), (Finset.mem_sdiff.1 ha).1⟩
    exact ⟨a, mem_iUnion.2 ⟨⟨e, he⟩, subset_convexHull ℝ _ (by exact_mod_cast has)⟩⟩
  -- bounds for `Gf - 1` on `F`
  have hGc : ContinuousOn Gf F := hGpl.continuousOn.mono hFs
  obtain ⟨y₁, hy₁F, hy₁⟩ := hFp.isCompact.exists_isMinOn hFne hGc
  obtain ⟨y₂, hy₂F, hy₂⟩ := hFp.isCompact.exists_isMaxOn hFne hGc
  set lo := Gf y₁ - 1 with hlo_def
  set hi := Gf y₂ - 1 with hhi_def
  have hlo : 0 < lo := by linarith [hfar y₁ hy₁F]
  have hbd : ∀ y ∈ F, lo ≤ Gf y - 1 ∧ Gf y - 1 ≤ hi := fun y hy =>
    ⟨by linarith [isMinOn_iff.1 hy₁ y hy], by linarith [isMaxOn_iff.1 hy₂ y hy]⟩
  have hhi : 0 < hi := lt_of_lt_of_le hlo ((hbd y₁ hy₁F).1.trans (hbd y₁ hy₁F).2)
  -- the model, the vertical map and the radial parameter
  set M : Set ((Fin n → ℝ) × ℝ) := F ×ˢ Set.Icc (0 : ℝ) 1 with hM_def
  set Vm : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ :=
    fun p => (p.1, -vlift lo hi (Gf p.1 - 1) p.2) with hVm_def
  set lam : (Fin n → ℝ) × ℝ → ℝ := fun p => (1 + vlift lo hi (Gf p.1 - 1) p.2)⁻¹ with hlam_def
  have hMp : IsCompactPolyhedron M :=
    UKCollar.isCompactPolyhedron_prod hFp (UKCollar.isCompactPolyhedron_Icc 0 1)
  have hv0 : ∀ p ∈ M, 0 ≤ vlift lo hi (Gf p.1 - 1) p.2 := fun p hp => vlift_nonneg hp.2.1 hlo
  have hvle : ∀ p ∈ M, vlift lo hi (Gf p.1 - 1) p.2 ≤ Gf p.1 - 1 := fun p hp =>
    vlift_le hlo hhi (hbd _ hp.1).1 hp.2.2
  have hlam : ∀ p ∈ M, 0 < lam p ∧ lam p ≤ 1 := fun p hp => by
    have := hv0 p hp
    exact ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  have hproj : ∀ p, ProjCollar.projR b 1 (Vm p) = AffineMap.lineMap b p.1 (lam p) := fun p => by
    simp only [ProjCollar.projR, hVm_def, hlam_def, lineMap_eq_add]
    congr 2
    ring
  -- PL and injectivity of the vertical map
  have hfstM : TauCeti.IsPiecewiseAffineOn (fun p : (Fin n → ℝ) × ℝ => p.1) M :=
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).toContinuousAffineMap M).congr fun _ _ => rfl
  have hsndM : TauCeti.IsPiecewiseAffineOn (fun p : (Fin n → ℝ) × ℝ => p.2) M :=
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).toContinuousAffineMap M).congr fun _ _ => rfl
  have hGM : TauCeti.IsPiecewiseAffineOn (fun p : (Fin n → ℝ) × ℝ => Gf p.1 - 1) M :=
    (hGpl.comp hfstM fun p hp => hFs hp.1).sub (TauCeti.isPiecewiseAffineOn_const 1 M)
  have hVpl : TauCeti.IsPiecewiseAffineOn Vm M :=
    hfstM.prodMk (((TauCeti.isPiecewiseAffineOn_const (0 : ℝ) M).sub
      (isPiecewiseAffineOn_vlift hGM hsndM lo hi)).congr fun p _ => by simp)
  have hVinj : InjOn Vm M := by
    rintro p hp q hq hpq
    have h1 : p.1 = q.1 := by
      have := congrArg Prod.fst hpq
      exact this
    have h2 : vlift lo hi (Gf p.1 - 1) p.2 = vlift lo hi (Gf p.1 - 1) q.2 := by
      have := congrArg Prod.snd hpq
      simp only [hVm_def, neg_inj] at this
      rw [this, h1]
    exact Prod.ext h1 (vlift_injective hlo hhi h2)
  set W := Vm '' M with hW_def
  have hWp : IsCompactPolyhedron W := hMp.image hVpl.isPLOn
  have hpos : ∀ q ∈ W, 0 < 1 - 1 * q.2 := by
    rintro _ ⟨p, hp, rfl⟩
    have := hv0 p hp
    simp only [hVm_def]
    linarith
  have hinjR : InjOn (ProjCollar.projR b 1) W := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [hproj, hproj] at hpq
    obtain ⟨h1, h2⟩ := far_ray_inj hs hb hγs hp.1 hq.1 (hlam p hp).1 (hlam q hq).1 hpq
    simp only [hlam_def, inv_inj, add_right_inj] at h2
    rw [← h1] at h2
    rw [Prod.ext h1 (vlift_injective hlo hhi h2)]
  -- the boundary pieces of the model, and the rays through `Y`
  let MB : Option (Option Bool) → Set ((Fin n → ℝ) × ℝ) := fun i => match i with
    | none => Y ×ˢ Set.Icc 0 1
    | some none => (F ∩ sideSet s γ) ×ˢ Set.Icc 0 1
    | some (some false) => F ×ˢ Set.Icc 0 0
    | some (some true) => F ×ˢ Set.Icc 1 1
  have hMBM : ∀ i, MB i ⊆ M := by
    rintro (_ | _ | _ | _)
    · exact Set.prod_mono hYF subset_rfl
    · exact Set.prod_mono inter_subset_left subset_rfl
    · exact Set.prod_mono subset_rfl (Set.Icc_subset_Icc le_rfl zero_le_one)
    · exact Set.prod_mono subset_rfl (Set.Icc_subset_Icc zero_le_one le_rfl)
  have hMBp : ∀ i, IsCompactPolyhedron (MB i) := by
    rintro (_ | _ | _ | _)
    · exact UKCollar.isCompactPolyhedron_prod hYp (UKCollar.isCompactPolyhedron_Icc 0 1)
    · exact UKCollar.isCompactPolyhedron_prod (hFp.inter isCompactPolyhedron_sideSet)
        (UKCollar.isCompactPolyhedron_Icc 0 1)
    · exact UKCollar.isCompactPolyhedron_prod hFp (UKCollar.isCompactPolyhedron_Icc 0 0)
    · exact UKCollar.isCompactPolyhedron_prod hFp (UKCollar.isCompactPolyhedron_Icc 1 1)
  obtain ⟨κ, hκpl, hκinj, hκW, hκY, -⟩ := ProjCollar.exists_projCollar (c := b) (θ := 1) hWp hpos
    hinjR (Y := fun i => Vm '' MB i) (fun i => (hMBp i).image (hVpl.isPLOn.mono (hMBM i)))
    (fun i => Set.image_mono (hMBM i))
  set h := κ ∘ Vm with hh_def
  have hhpl : TauCeti.IsPiecewiseAffineOn h M := hκpl.comp hVpl (Set.mapsTo_image Vm M)
  have hhinj : InjOn h M := hκinj.comp hVinj (Set.mapsTo_image Vm M)
  have hhM : h '' M = ProjCollar.projR b 1 '' W := by rw [hh_def, Set.image_comp, hκW]
  have hhY : ∀ i, h '' MB i = ProjCollar.projR b 1 '' (Vm '' MB i) := fun i => by
    rw [hh_def, Set.image_comp, hκY i]
  -- the forward and backward radial computations
  have hfwd : ∀ p ∈ M, ProjCollar.projR b 1 (Vm p) ∈
      convexHull ℝ (s : Set (Fin n → ℝ)) ∩ {x | 1 ≤ Gf x} ∧
      ProjCollar.projR b 1 (Vm p) = AffineMap.lineMap b p.1 (lam p) := by
    intro p hp
    rw [hproj]
    obtain ⟨hl0, hl1⟩ := hlam p hp
    refine ⟨⟨(convex_convexHull ℝ _).lineMap_mem hbs (hFs hp.1) ⟨hl0.le, hl1⟩, ?_⟩, rfl⟩
    show 1 ≤ Gf (AffineMap.lineMap b p.1 (lam p))
    rw [hhom p.1 (hFs hp.1) (lam p) ⟨hl0.le, hl1⟩]
    have h1 := hvle p hp
    have h2 := hv0 p hp
    simp only [hlam_def]
    rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have hback : ∀ y ∈ F, ∀ l ∈ Ioc (0 : ℝ) 1, 1 ≤ Gf (AffineMap.lineMap b y l) →
      ∃ u ∈ Icc (0 : ℝ) 1, ProjCollar.projR b 1 (Vm (y, u)) = AffineMap.lineMap b y l := by
    rintro y hyF l ⟨hl0, hl1⟩ hxG'
    have hGy : 1 ≤ l * Gf y := by rw [← hhom y (hFs hyF) l ⟨hl0.le, hl1⟩]; exact hxG'
    have hl1' : 1 ≤ l⁻¹ := (one_le_inv₀ hl0).2 hl1
    have hlG : l⁻¹ ≤ Gf y := by
      calc l⁻¹ = l⁻¹ * 1 := (mul_one _).symm
        _ ≤ l⁻¹ * (l * Gf y) := mul_le_mul_of_nonneg_left hGy (inv_nonneg.2 hl0.le)
        _ = Gf y := by field_simp
    have hu := vdrop_mem (v := l⁻¹ - 1) hlo hhi (hbd y hyF).1 (hbd y hyF).2
      ⟨by linarith, by linarith⟩
    refine ⟨vdrop lo hi (Gf y - 1) (l⁻¹ - 1), hu, ?_⟩
    rw [hproj]
    congr 1
    simp only [hlam_def, vlift_vdrop hlo hhi]
    rw [add_sub_cancel, inv_inv]
  -- the image of the chart is the outer part
  have hRW : ProjCollar.projR b 1 '' W = convexHull ℝ (s : Set (Fin n → ℝ)) ∩ {x | 1 ≤ Gf x} := by
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact (hfwd p hp).1
    · rintro ⟨hxs, hxG⟩
      have hxG' : 1 ≤ Gf x := hxG
      have hxb : x ≠ b := by
        intro hxb
        rw [hxb] at hxG'
        have := hhom b hbs 0 ⟨le_rfl, zero_le_one⟩
        rw [AffineMap.lineMap_apply_zero, zero_mul] at this
        linarith
      obtain ⟨y, hyF, l, hl, rfl⟩ := exists_far_of_mem hs hb hγs hxs hxb
      obtain ⟨u, hu, hpu⟩ := hback y hyF l hl hxG'
      exact ⟨Vm (y, u), ⟨_, ⟨hyF, hu⟩, rfl⟩, hpu⟩
  have hRY : ProjCollar.projR b 1 '' (Vm '' (Y ×ˢ Icc (0 : ℝ) 1)) =
      convexHull ℝ (s : Set (Fin n → ℝ)) ∩ {x | 1 ≤ Gf x} ∩ raysThrough b Y := by
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hpM : p ∈ M := ⟨hYF hp.1, hp.2⟩
      exact ⟨(hfwd p hpM).1, p.1, hp.1, lam p, hlam p hpM, (hfwd p hpM).2⟩
    · rintro ⟨⟨hxs, hxG⟩, y, hyY, l, hl, rfl⟩
      obtain ⟨u, hu, hpu⟩ := hback y (hYF hyY) l hl hxG
      exact ⟨Vm (y, u), ⟨_, ⟨hyY, hu⟩, rfl⟩, hpu⟩
  -- the boundary of the outer part comes from the boundary of the model
  have hbdry : ∀ p ∈ M, ProjCollar.projR b 1 (Vm p) ∈ ({x | Gf x = 1} ∪ F ∪ sideSet s γ) →
      p ∈ modelBd s γ := by
    intro p hp hz
    rw [hproj] at hz
    obtain ⟨hl0, hl1⟩ := hlam p hp
    have hv := hv0 p hp
    rcases hz with (hz | hz) | hz
    · refine Or.inl (Or.inr ⟨hp.1, ?_⟩)
      have hz' : Gf (AffineMap.lineMap b p.1 (lam p)) = 1 := hz
      rw [hhom p.1 (hFs hp.1) _ ⟨hl0.le, hl1⟩] at hz'
      have h1 : vlift lo hi (Gf p.1 - 1) p.2 = vlift lo hi (Gf p.1 - 1) 1 := by
        rw [vlift_one (hbd _ hp.1).1]
        simp only [hlam_def] at hz'
        rw [inv_mul_eq_div, div_eq_one_iff_eq (by linarith)] at hz'
        linarith
      have := vlift_injective hlo hhi h1
      exact ⟨this.ge, this.le⟩
    · refine Or.inl (Or.inl ⟨hp.1, ?_⟩)
      obtain ⟨e, he⟩ := mem_iUnion.1 hz
      have hl : lam p = 1 := by
        by_contra hne
        exact lineMap_not_mem_far_face hs hb hγs e.2 (hFs hp.1) hl0.le
          (lt_of_le_of_ne hl1 hne) he
      have h1 : vlift lo hi (Gf p.1 - 1) p.2 = vlift lo hi (Gf p.1 - 1) 0 := by
        rw [vlift_zero (hbd _ hp.1).2]
        simp only [hlam_def, inv_eq_one] at hl
        linarith
      have := vlift_injective hlo hhi h1
      exact ⟨this.ge, this.le⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hz
      exact Or.inr ⟨⟨hp.1, mem_iUnion.2 ⟨a, mem_side_of_lineMap hs hb hγs a.2 (hFs hp.1) hl0 hl1
        ha⟩⟩, hp.2⟩
  have hcorr : ∀ q ∈ M, h q ∈ ({x | Gf x = 1} ∪ F ∪ sideSet s γ) → q ∈ modelBd s γ := by
    intro q hq hz
    have hzR : h q ∈ ProjCollar.projR b 1 '' W := hhM ▸ Set.mem_image_of_mem h hq
    obtain ⟨_, ⟨p, hp, rfl⟩, hpz⟩ := hzR
    have hpB := hbdry p hp (by rw [hpz]; exact hz)
    have key : ∀ i, p ∈ MB i → q ∈ MB i := fun i hpi => by
      have : h q ∈ h '' MB i := by
        rw [hhY i, ← hpz]; exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hpi)
      obtain ⟨q', hq', hqq⟩ := this
      rwa [← hhinj (hMBM i hq') hq hqq]
    rcases hpB with (h0 | h1) | h2
    · exact Or.inl (Or.inl (key (some (some false)) h0))
    · exact Or.inl (Or.inr (key (some (some true)) h1))
    · exact Or.inr (key (some none) h2)
  exact ⟨h, hhpl, hhinj, by rw [hhM, hRW], (hhY none).trans hRY, hcorr⟩

/-- **Lemma 4 for the outer part of a simplex** (`B₂ᵖ`, and `τ₂` for Weber's slice). Let `s` be
affinely independent, `γ ⊆ s` with `s ∖ γ` nonempty, `b` a centre of `γ` (positive weights), and
`Gf` PL on `conv s`, homogeneous along the segments from `b`, with `Gf > 1` on the facets opposite
the vertices of `γ`. Let `X ⊆ conv s ∩ {Gf ≥ 1}` be a nonempty compact polyhedron of dimension
`≤ k`, `2k + 2 ≤ #(s ∖ γ)`. Then `X` lies in a collapsible compact polyhedron
`C ⊆ conv s ∩ {Gf ≥ 1}` of dimension `≤ k + 1` that meets `{Gf = 1}` and the boundary of `conv s`
(all facets) only in `X`. -/
theorem exists_trace_far (hs : AffineIndependent ℝ ((↑) : s → Fin n → ℝ)) (hb : IsCentre γ b β)
    (hγs : γ ⊆ s) (hA : (s \ γ).Nonempty) {Gf : (Fin n → ℝ) → ℝ}
    (hGpl : TauCeti.IsPiecewiseAffineOn Gf (convexHull ℝ (s : Set (Fin n → ℝ))))
    (hhom : ∀ x ∈ convexHull ℝ (s : Set (Fin n → ℝ)), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Gf (AffineMap.lineMap b x t) = t * Gf x)
    (hfar : ∀ y ∈ farSet s γ, 1 < Gf y) {k : ℤ} {X : Set (Fin n → ℝ)}
    (hXp : IsCompactPolyhedron X) (hXne : X.Nonempty) (hXk : DimLE X k)
    (hk : 2 * k + 2 ≤ #(s \ γ))
    (hXB : X ⊆ convexHull ℝ (s : Set (Fin n → ℝ)) ∩ {x | 1 ≤ Gf x}) :
    ∃ C : Set (Fin n → ℝ), (∃ x₀, Collapses C {x₀}) ∧ IsCompactPolyhedron C ∧
      DimLE C (k + 1) ∧ X ⊆ C ∧ C ⊆ convexHull ℝ (s : Set (Fin n → ℝ)) ∩ {x | 1 ≤ Gf x} ∧
      C ∩ ({x | Gf x = 1} ∪ farSet s γ ∪ sideSet s γ) ⊆ X := by
  classical
  obtain ⟨h, hhpl, hhinj, hhM, -, hcorr⟩ := exists_farChart hs hb hγs hA hGpl hhom hfar
    (Y := farSet s γ) isCompactPolyhedron_farSet subset_rfl
  have hMp : IsCompactPolyhedron (farSet s γ ×ˢ Icc (0 : ℝ) 1) :=
    UKCollar.isCompactPolyhedron_prod isCompactPolyhedron_farSet
      (UKCollar.isCompactPolyhedron_Icc 0 1)
  obtain ⟨ι, O, hιinj, hO, hOne, hgood⟩ := exists_apex_family (γ := γ) hs hA
  have hV : finrank ℝ (↥(s \ γ) → ℝ) = #(s \ γ) := by simp
  obtain ⟨C, hcol, hCp, hCk, hXC, hCM, hCB⟩ := exists_trace_of_chart hMp hhpl hhinj ι hιinj hO
    hOne (fun w hw x hx t ht => star_of_goodApex (hgood w hw) hx ht)
    (fun w hw x hx t ht => not_mem_modelBd hs (hgood w hw) hx ht) hcorr hXp hXne hXk
    (by rw [hV]; exact hk) (by rw [hhM]; exact hXB)
  exact ⟨C, hcol, hCp, hCk, hXC, by rw [← hhM]; exact hCM, hCB⟩

end Simplex

end TopComb.HW
