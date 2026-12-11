module

public import TopComb.Unknot.CrossShell
public import TopComb.Unknot.Standard
public import TopComb.RegNbhd.SimplexCoord

@[expose] public section

/-!
# Absorbing an external collar

Let `X` be a compact polyhedron and `L ⊆ X` a compact polyhedron. Let `A` be an **external
collar** on `L`: the image of an injective PL map `αf : L × [0,1] → E` that is the identity on
`L × 0` and meets `X` only there. Suppose `L` has **local collars** in `X` over the pieces of a
finite cover, with a subordinate PL partition of unity `φᵢ`. Then `X ≅ X ∪ A`, by a PL
homeomorphism that is `y ↦ αf (y, 1)` on `L` (`TopComb.UKCollar.exists_plEquiv_union_collar`).

This is Brown's collaring argument, in Connelly's form, made PL. The heights `Hₖ = φ₁ + ⋯ + φₖ`
define the intermediate sets `Yₖ = X ∪ {αf (y, s) | s ≤ Hₖ y}`. The step `Y_{k-1} ≅ Yₖ` is supported
in the `k`-th chart `χ`, which is the local collar for `t ≥ 0` and the external collar for `t ≤ 0`.
There it is `χ (y, t) ↦ χ (y, σ (φₖ y) t)`, with `σ φ t = min t (max (t - φ) (2t - 1))`. The
function `σ φ` is an increasing PL bijection of `ℝ`, with inverse `max u (min (u + φ) ((u + 1)/2))`.
It fixes `t = 1`, it is the identity when `φ = 0`, and it sends `-a` to `-a - φ`.

## Main definitions

* `TopComb.UKCollar.ExtCollar X L αf`, `TopComb.UKCollar.LocalCollar X L St Ψf`: the data, as
  ambient PL maps.
* `TopComb.UKCollar.pushT`, `TopComb.UKCollar.layer`, `TopComb.UKCollar.Yset`.

## Main results

* `TopComb.UKCollar.exists_push_step`: one push.
* `TopComb.UKCollar.exists_plEquiv_union_collar`: the composite.

## References

* M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. 75 (1962).
* R. Connelly, *A new proof of Brown's collaring theorem*, Proc. AMS 27 (1971).
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), 2.26.
-/

noncomputable section

open Set Topology TauCeti Geometry TopComb.RegNbhd

namespace TopComb

namespace UKCollar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Polyhedral tools -/

section Poly

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A product of cells is a cell. -/
theorem isCell_prod {C : Set E} {D : Set F} (hC : IsConvexCell C) (hD : IsConvexCell D) :
    IsConvexCell (C ×ˢ D) := by
  refine ⟨?_, hC.2.prod hD.2⟩
  have h1 := hC.1.preimage (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap
  have h2 := hD.1.preimage (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap
  convert h1.inter h2 using 1
  ext; simp [mem_prod]

/-- A product of compact polyhedra is a compact polyhedron. -/
theorem isCompactPolyhedron_prod {X : Set E} {Y : Set F} (hX : IsCompactPolyhedron X)
    (hY : IsCompactPolyhedron Y) : IsCompactPolyhedron (X ×ˢ Y) := by
  obtain ⟨S, hSf, hS, rfl⟩ := isCompactPolyhedron_iff_cells.1 hX
  obtain ⟨T, hTf, hT, rfl⟩ := isCompactPolyhedron_iff_cells.1 hY
  refine isCompactPolyhedron_iff_cells.2 ⟨(fun p : Set E × Set F => p.1 ×ˢ p.2) '' (S ×ˢ T),
    (hSf.prod hTf).image _, ?_, ?_⟩
  · rintro _ ⟨⟨C, D⟩, ⟨hC, hD⟩, rfl⟩
    exact isCell_prod (hS C hC) (hT D hD)
  · ext ⟨x, y⟩
    simp only [mem_prod, mem_sUnion, mem_image, Prod.exists]
    constructor
    · rintro ⟨⟨C, hC, hxC⟩, ⟨D, hD, hyD⟩⟩
      exact ⟨_, ⟨C, D, ⟨hC, hD⟩, rfl⟩, hxC, hyD⟩
    · rintro ⟨_, ⟨C, D, ⟨hC, hD⟩, rfl⟩, hxC, hyD⟩
      exact ⟨⟨C, hC, hxC⟩, ⟨D, hD, hyD⟩⟩

/-- A closed interval is a compact polyhedron. -/
theorem isCompactPolyhedron_Icc (a b : ℝ) : IsCompactPolyhedron (Icc a b) := by
  rcases lt_or_ge b a with h | h
  · rw [Icc_eq_empty_of_lt h]; exact isCompactPolyhedron_empty
  · have := isCompactPolyhedron_convexHull_finset ({a, b} : Finset ℝ)
    rwa [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc h] at this

/-- A closed simplex is the closure of its open simplex. -/
theorem convexHull_subset_closure_intrinsicInterior {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hne : s.Nonempty) :
    convexHull ℝ (s : Set E) ⊆ closure (intrinsicInterior ℝ (convexHull ℝ (s : Set E))) := by
  obtain ⟨b, hb⟩ := (Finset.coe_nonempty.2 hne).convexHull.intrinsicInterior
    (convex_convexHull ℝ _)
  obtain ⟨hbA, hbpos⟩ := (mem_intrinsicInterior_iff_simplexCoord hs).1 hb
  intro y hy
  obtain ⟨hyA, hynn⟩ := (mem_convexHull_iff_simplexCoord hs).1 hy
  have hlim : Filter.Tendsto (fun t : ℝ => AffineMap.lineMap y b t) (nhdsWithin 0 (Ioo 0 1))
      (nhds y) := by
    have hc : Continuous (fun t : ℝ => AffineMap.lineMap y b t) := by
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    have := hc.tendsto 0
    simp only [AffineMap.lineMap_apply_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := left_nhdsWithin_Ioo_neBot (zero_lt_one' ℝ)
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine (mem_intrinsicInterior_iff_simplexCoord hs).2
    ⟨AffineMap.lineMap_mem t hyA hbA, fun i => ?_⟩
  rw [simplexCoord_lineMap]
  have h1 := hynn i
  have h2 := hbpos i
  nlinarith [ht.1, ht.2]

omit [FiniteDimensional ℝ E] in
/-- In a triangulation with `Y` as a subcomplex, a simplex whose open simplex meets `Y` lies in
`Y`. -/
theorem subset_of_mem_intrinsicInterior_of_triangulates {K : SimplicialComplex ℝ E} {Y : Set E}
    (hKY : Triangulates (subcomplexIn K Y) Y) {s : Finset E} (hs : s ∈ K.faces) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) (hxY : x ∈ Y) :
    convexHull ℝ (s : Set E) ⊆ Y := by
  have hx' : x ∈ (subcomplexIn K Y).space := by rw [hKY.2]; exact hxY
  obtain ⟨ρ, hρ, hxρ⟩ := SimplicialComplex.mem_space_iff.1 hx'
  obtain ⟨hρK, hρY⟩ := mem_subcomplexIn_faces.1 hρ
  obtain ⟨ρ', hρ', hρ'ρ, hxρ'⟩ :=
    SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hρK hxρ
  have := SimplicialComplex.eq_of_mem_intrinsicInterior hs hρ' hx hxρ'
  rw [this]
  exact (convexHull_mono (by exact_mod_cast hρ'ρ)).trans hρY

/-- **The closure of a difference of compact polyhedra is a compact polyhedron.** (The same
statement as `IsCompactPolyhedron.closure_sdiff`.) -/
theorem isCompactPolyhedron_closure_sdiff {X Y : Set E} (hX : IsCompactPolyhedron X)
    (hY : IsCompactPolyhedron Y) : IsCompactPolyhedron (closure (X \ Y)) := by
  classical
  obtain ⟨K, hK, hKY, -⟩ := hX.exists_triangulation (ι := Unit) (Y := fun _ => X ∩ Y)
    (fun _ => hX.inter hY) (fun _ => inter_subset_left) (M := Empty) (F := E)
    (f := fun m => m.elim) (fun m => m.elim)
  have : Finite K.faces := hK.1.to_subtype
  let G : {s : K.faces // ¬ convexHull ℝ ((s : Finset E) : Set E) ⊆ Y} → Set E :=
    fun s => convexHull ℝ (((s : K.faces) : Finset E) : Set E)
  have heq : closure (X \ Y) = ⋃ s, G s := by
    apply Subset.antisymm
    · refine closure_minimal (fun x ⟨hxX, hxY⟩ => ?_) (isClosed_iUnion_of_finite fun s =>
        (isCompactPolyhedron_convexHull_finset _).isClosed)
      rw [← hK.2] at hxX
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hxX
      exact mem_iUnion.2 ⟨⟨⟨s, hs⟩, fun h => hxY (h hxs)⟩, hxs⟩
    · refine iUnion_subset fun s => ?_
      obtain ⟨⟨s, hs⟩, hsY⟩ := s
      refine (convexHull_subset_closure_intrinsicInterior (K.indep hs)
        (K.nonempty_of_mem_faces hs)).trans (closure_mono fun x hx => ⟨?_, fun hxY => ?_⟩)
      · exact hK.2 ▸ K.convexHull_subset_space hs (intrinsicInterior_subset hx)
      · have hxX : x ∈ X := hK.2 ▸ K.convexHull_subset_space hs (intrinsicInterior_subset hx)
        exact hsY ((subset_of_mem_intrinsicInterior_of_triangulates (hKY ()) hs hx
          ⟨hxX, hxY⟩).trans inter_subset_right)
  rw [heq]
  exact IsCompactPolyhedron.iUnion fun s => isCompactPolyhedron_convexHull_finset _

end Poly

/-! ### The push of the interval -/

section PushT

/-- `σ φ t = min t (max (t - φ) (2t - 1))`. -/
def pushT (φ t : ℝ) : ℝ := min t (max (t - φ) (2 * t - 1))

/-- The inverse `max u (min (u + φ) ((u + 1)/2))`. -/
def pushTInv (φ u : ℝ) : ℝ := max u (min (u + φ) ((u + 1) / 2))

variable {φ t u a : ℝ}

theorem pushTInv_pushT : pushTInv φ (pushT φ t) = t := by
  unfold pushT pushTInv
  rcases le_total t (max (t - φ) (2 * t - 1)) with hA | hB
  · rw [min_eq_left hA]
    refine max_eq_left ?_
    rcases le_max_iff.1 hA with h | h
    · exact min_le_of_left_le (by linarith)
    · exact min_le_of_right_le (by linarith)
  · rw [min_eq_right hB]
    rcases le_total (t - φ) (2 * t - 1) with h | h
    · rw [max_eq_right h] at hB ⊢
      rw [min_eq_right (show (2 * t - 1 + 1) / 2 ≤ 2 * t - 1 + φ by linarith),
        show (2 * t - 1 + 1) / 2 = t by ring]
      exact max_eq_right hB
    · rw [max_eq_left h] at hB ⊢
      rw [min_eq_left (show t - φ + φ ≤ (t - φ + 1) / 2 by linarith), sub_add_cancel]
      exact max_eq_right hB

theorem pushT_pushTInv : pushT φ (pushTInv φ u) = u := by
  unfold pushT pushTInv
  rcases le_total (min (u + φ) ((u + 1) / 2)) u with hA | hB
  · rw [max_eq_left hA]
    refine min_eq_left ?_
    rcases min_le_iff.1 hA with h | h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  · rw [max_eq_right hB]
    rcases le_total (u + φ) ((u + 1) / 2) with h | h
    · rw [min_eq_left h] at hB ⊢
      rw [max_eq_left (show 2 * (u + φ) - 1 ≤ u + φ - φ by linarith), add_sub_cancel_right]
      exact min_eq_right hB
    · rw [min_eq_right h] at hB ⊢
      rw [max_eq_right (show (u + 1) / 2 - φ ≤ 2 * ((u + 1) / 2) - 1 by linarith),
        show 2 * ((u + 1) / 2) - 1 = u by ring]
      exact min_eq_right hB

theorem pushT_one : pushT φ 1 = 1 := by
  unfold pushT
  rw [min_eq_left]
  exact le_max_of_le_right (by norm_num)

theorem pushT_zero_left (ht : t ≤ 1) : pushT 0 t = t := by
  unfold pushT
  rw [sub_zero, max_eq_left (by linarith), min_self]

theorem pushT_neg (hφ0 : 0 ≤ φ) (hφ : φ ≤ 1 + a) : pushT φ (-a) = -a - φ := by
  unfold pushT
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]

theorem pushT_mono {t t' : ℝ} (h : t ≤ t') : pushT φ t ≤ pushT φ t' := by
  unfold pushT
  exact min_le_min h (max_le_max (by linarith) (by linarith))

theorem pushT_le_one (ht : t ≤ 1) : pushT φ t ≤ 1 :=
  (min_le_left _ _).trans ht

theorem pushTInv_mono {u u' : ℝ} (h : u ≤ u') : pushTInv φ u ≤ pushTInv φ u' := by
  unfold pushTInv
  exact max_le_max h (min_le_min (by linarith) (by linarith))

theorem isPLOn_pushT_comp {s : Set E} {f g : E → ℝ} (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => pushT (f x) (g x)) s := by
  unfold pushT
  refine isPLOn_min hg (isPLOn_max (isPLOn_add hg (isPLOn_neg hf)) ?_)
  exact (isPLOn_add (isPLOn_const_mul hg 2) (isPLOn_const' (-1) s)).congr fun x _ => by ring

theorem isPLOn_pushTInv_comp {s : Set E} {f g : E → ℝ} (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => pushTInv (f x) (g x)) s := by
  unfold pushTInv
  refine isPLOn_max hg (isPLOn_min (isPLOn_add hg hf) ?_)
  exact (isPLOn_add (isPLOn_const_mul hg (1 / 2)) (isPLOn_const' (1 / 2) s)).congr
    fun x _ => by ring

end PushT

/-! ### The data -/

variable [FiniteDimensional ℝ E]

/-- An **external collar** on `L ⊆ X`: an injective PL map `αf` on `L × [0,1]`, the identity on
`L × 0`, whose image meets `X` only in `L × 0`. -/
structure ExtCollar (X L : Set E) (αf : E × ℝ → E) : Prop where
  polyX : IsCompactPolyhedron X
  polyL : IsCompactPolyhedron L
  subset : L ⊆ X
  pl : TauCeti.IsPLOn αf (L ×ˢ Icc 0 1)
  inj : InjOn αf (L ×ˢ Icc 0 1)
  zero : ∀ y ∈ L, αf (y, 0) = y
  disj : ∀ p ∈ L ×ˢ Icc (0 : ℝ) 1, αf p ∈ X → p.2 = 0

/-- A **local collar** of `L` in `X` over `St ⊆ L`: an injective PL map `Ψf` on `St × [0,1]`
into `X`, the identity on `St × 0`, meeting `L` only there. -/
structure LocalCollar (X L St : Set E) (Ψf : E × ℝ → E) : Prop where
  polySt : IsCompactPolyhedron St
  subset : St ⊆ L
  pl : TauCeti.IsPLOn Ψf (St ×ˢ Icc 0 1)
  inj : InjOn Ψf (St ×ˢ Icc 0 1)
  zero : ∀ y ∈ St, Ψf (y, 0) = y
  mapsTo : MapsTo Ψf (St ×ˢ Icc 0 1) X
  disj : ∀ p ∈ St ×ˢ Icc (0 : ℝ) 1, Ψf p ∈ L → p.2 = 0

/-- The part of the external collar below the height `H`. -/
def layer (L : Set E) (αf : E × ℝ → E) (H : E → ℝ) : Set E :=
  αf '' {p | p.1 ∈ L ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ p.2 ≤ H p.1}

/-- `X` together with the external collar below the height `H`. -/
def Yset (X L : Set E) (αf : E × ℝ → E) (H : E → ℝ) : Set E :=
  X ∪ layer L αf H

/-- The chart: the local collar for `t ≥ 0`, the external collar (reflected) for `t ≤ 0`. -/
def chart (αf Ψf : E × ℝ → E) (p : E × ℝ) : E :=
  if 0 ≤ p.2 then Ψf p else αf (p.1, -p.2)

/-- The domain of the chart below the height `H`. -/
def Dset (St : Set E) (H : E → ℝ) : Set (E × ℝ) :=
  {p | p.1 ∈ St ∧ p.2 ∈ Icc (-1 : ℝ) 1 ∧ -H p.1 ≤ p.2}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem chart_of_nonneg {αf Ψf : E × ℝ → E} {p : E × ℝ} (h : 0 ≤ p.2) :
    chart αf Ψf p = Ψf p := by
  simp only [chart, h, ↓reduceIte]

section Step

variable {X L St : Set E} {αf Ψf : E × ℝ → E} {H φ : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem chart_of_nonpos (hα : ExtCollar X L αf) (hΨ : LocalCollar X L St Ψf) {p : E × ℝ} (hp : p.1 ∈ St) (h : p.2 ≤ 0) :
    chart αf Ψf p = αf (p.1, -p.2) := by
  unfold chart
  split_ifs with h'
  · have : p.2 = 0 := le_antisymm h h'
    obtain ⟨y, t⟩ := p
    simp only at this hp ⊢
    rw [this, neg_zero, hΨ.zero y hp, hα.zero y (hΨ.subset hp)]
  · rfl

theorem isPLOn_chart (hα : ExtCollar X L αf) (hΨ : LocalCollar X L St Ψf) : TauCeti.IsPLOn (chart αf Ψf) (St ×ˢ Icc (-1) 1) := by
  have hpoly := hΨ.polySt
  have h1 : TauCeti.IsPLOn (chart αf Ψf) (St ×ˢ Icc 0 1) :=
    hΨ.pl.congr fun p hp => chart_of_nonneg hp.2.1
  have h2 : TauCeti.IsPLOn (chart αf Ψf) (St ×ˢ Icc (-1) 0) := by
    have hflip : TauCeti.IsPLOn (fun p : E × ℝ => (p.1, -p.2)) (St ×ˢ Icc (-1) 0) :=
      isPLOn_continuousAffineMap ((ContinuousLinearMap.fst ℝ E ℝ).prod
        (-ContinuousLinearMap.snd ℝ E ℝ)).toContinuousAffineMap _
    refine (hα.pl.comp hflip fun p hp => ⟨hΨ.subset hp.1, by
      simp only [mem_Icc]; constructor <;> linarith [hp.2.1, hp.2.2]⟩).congr fun p hp => ?_
    exact chart_of_nonpos hα hΨ hp.1 hp.2.2
  have hcov : St ×ˢ Icc (-1 : ℝ) 1 = St ×ˢ Icc 0 1 ∪ St ×ˢ Icc (-1) 0 := by
    rw [← prod_union, union_comm, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hcov]
  exact isPLOn_union (isCompactPolyhedron_prod hpoly (isCompactPolyhedron_Icc 0 1))
    (isCompactPolyhedron_prod hpoly (isCompactPolyhedron_Icc (-1) 0)) h1 h2

omit [FiniteDimensional ℝ E] in
theorem chart_mem_X (hΨ : LocalCollar X L St Ψf) {p : E × ℝ} (hp : p ∈ St ×ˢ Icc (-1 : ℝ) 1) (h : 0 ≤ p.2) :
    chart αf Ψf p ∈ X := by
  rw [chart_of_nonneg h]
  exact hΨ.mapsTo ⟨hp.1, h, hp.2.2⟩

omit [FiniteDimensional ℝ E] in
theorem injOn_chart (hα : ExtCollar X L αf) (hΨ : LocalCollar X L St Ψf) : InjOn (chart αf Ψf) (St ×ˢ Icc (-1) 1) := by
  rintro ⟨y, t⟩ ⟨hy, ht⟩ ⟨y', t'⟩ ⟨hy', ht'⟩ h
  simp only at hy hy' ht ht'
  rcases le_or_gt 0 t with h0 | h0 <;> rcases le_or_gt 0 t' with h0' | h0'
  · rw [chart_of_nonneg h0, chart_of_nonneg h0'] at h
    exact hΨ.inj ⟨hy, h0, ht.2⟩ ⟨hy', h0', ht'.2⟩ h
  · rw [chart_of_nonneg h0, chart_of_nonpos hα hΨ hy' h0'.le] at h
    have hm : αf (y', -t') ∈ X := h ▸ hΨ.mapsTo ⟨hy, h0, ht.2⟩
    have := hα.disj (y', -t') ⟨hΨ.subset hy', ⟨by linarith, by linarith [ht'.1]⟩⟩ hm
    simp only at this; linarith
  · rw [chart_of_nonpos hα hΨ hy h0.le, chart_of_nonneg h0'] at h
    have hm : αf (y, -t) ∈ X := h ▸ hΨ.mapsTo ⟨hy', h0', ht'.2⟩
    have := hα.disj (y, -t) ⟨hΨ.subset hy, ⟨by linarith, by linarith [ht'.1, ht.1]⟩⟩ hm
    simp only at this; linarith
  · rw [chart_of_nonpos hα hΨ hy h0.le, chart_of_nonpos hα hΨ hy' h0'.le] at h
    have := hα.inj ⟨hΨ.subset hy, ⟨by linarith, by linarith [ht.1]⟩⟩
      ⟨hΨ.subset hy', ⟨by linarith, by linarith [ht'.1]⟩⟩ h
    simp only [Prod.mk.injEq, neg_inj] at this
    rw [this.1, this.2]

/-- The hypotheses of one push. -/
structure PushHyp (X L St : Set E) (αf Ψf : E × ℝ → E) (H φ : E → ℝ) : Prop where
  ext : ExtCollar X L αf
  loc : LocalCollar X L St Ψf
  plH : TauCeti.IsPLOn H L
  plφ : TauCeti.IsPLOn φ L
  H0 : ∀ y ∈ L, 0 ≤ H y
  φ0 : ∀ y ∈ L, 0 ≤ φ y
  Hφ1 : ∀ y ∈ L, H y + φ y ≤ 1
  supp : ∀ y ∈ L, 0 < φ y → y ∈ St
  front : ∀ y ∈ St, ∀ t ∈ Ico (0 : ℝ) 1, 0 < φ y →
    Ψf (y, t) ∉ closure (X \ Ψf '' (St ×ˢ Icc 0 1))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem mem_layer {L : Set E} {αf : E × ℝ → E} {K : E → ℝ} {z : E} :
    z ∈ layer L αf K ↔ ∃ y ∈ L, ∃ s ∈ Icc (0 : ℝ) 1, s ≤ K y ∧ αf (y, s) = z := by
  constructor
  · rintro ⟨⟨y, s⟩, ⟨hy, hs, hsK⟩, rfl⟩
    exact ⟨y, hy, s, hs, hsK, rfl⟩
  · rintro ⟨y, hy, s, hs, hsK, rfl⟩
    exact ⟨(y, s), ⟨hy, hs, hsK⟩, rfl⟩

/-- Layers below a PL height in `[0,1]` are compact polyhedra. -/
theorem isCompactPolyhedron_layer (hα : ExtCollar X L αf) {K : E → ℝ} (hK : TauCeti.IsPLOn K L)
    (hK1 : ∀ y ∈ L, K y ≤ 1) : IsCompactPolyhedron (layer L αf K) := by
  have hP := isCompactPolyhedron_prod hα.polyL (isCompactPolyhedron_Icc 0 1)
  have hg : TauCeti.IsPLOn (fun p : E × ℝ => p.2 - K p.1) (L ×ˢ Icc 0 1) :=
    isPLOn_add (isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap _)
      (isPLOn_neg (hK.comp (isPLOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _) fun p hp => hp.1))
  have hQ := hP.inter_preimage hg (isCompactPolyhedron_Icc (-1) 0)
  have heq : {p : E × ℝ | p.1 ∈ L ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ p.2 ≤ K p.1} =
      L ×ˢ Icc 0 1 ∩ (fun p : E × ℝ => p.2 - K p.1) ⁻¹' Icc (-1) 0 := by
    ext ⟨y, s⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_preimage, mem_Icc]
    constructor
    · rintro ⟨hy, ⟨hs0, hs1⟩, hsK⟩
      exact ⟨⟨hy, hs0, hs1⟩, by linarith [hK1 y hy], by linarith⟩
    · rintro ⟨⟨hy, hs0, hs1⟩, -, h⟩
      exact ⟨hy, ⟨hs0, hs1⟩, by linarith⟩
  unfold layer
  rw [heq]
  exact hQ.image (hα.pl.mono inter_subset_left)

theorem isCompactPolyhedron_Yset (hα : ExtCollar X L αf) {K : E → ℝ} (hK : TauCeti.IsPLOn K L)
    (hK1 : ∀ y ∈ L, K y ≤ 1) : IsCompactPolyhedron (Yset X L αf K) :=
  hα.polyX.union (isCompactPolyhedron_layer hα hK hK1)

theorem isCompactPolyhedron_Dset (hΨ : LocalCollar X L St Ψf) {K : E → ℝ} (hK : TauCeti.IsPLOn K L)
    (hK1 : ∀ y ∈ L, K y ≤ 1) : IsCompactPolyhedron (Dset St K) := by
  have hP := isCompactPolyhedron_prod hΨ.polySt (isCompactPolyhedron_Icc (-1) 1)
  have hg : TauCeti.IsPLOn (fun p : E × ℝ => p.2 + K p.1) (St ×ˢ Icc (-1) 1) :=
    isPLOn_add (isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap _)
      (hK.comp (isPLOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _) fun p hp => hΨ.subset hp.1)
  have hQ := hP.inter_preimage hg (isCompactPolyhedron_Icc 0 2)
  convert hQ using 1
  ext ⟨y, t⟩
  simp only [Dset, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_preimage, mem_Icc]
  constructor
  · rintro ⟨hy, ⟨ht0, ht1⟩, htK⟩
    exact ⟨⟨hy, ht0, ht1⟩, by linarith, by linarith [hK1 y (hΨ.subset hy)]⟩
  · rintro ⟨⟨hy, ht0, ht1⟩, h, -⟩
    exact ⟨hy, ⟨ht0, ht1⟩, by linarith⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Dset_subset {K : E → ℝ} : Dset St K ⊆ St ×ˢ Icc (-1) 1 := fun _ hp => ⟨hp.1, hp.2.1⟩

omit [FiniteDimensional ℝ E] in
/-- The chart is in `Yset` on `Dset`. -/
theorem chart_mem_Yset (hα : ExtCollar X L αf) (hΨ : LocalCollar X L St Ψf) {K : E → ℝ}
    {p : E × ℝ} (hp : p ∈ Dset St K) : chart αf Ψf p ∈ Yset X L αf K := by
  rcases le_or_gt 0 p.2 with h | h
  · exact Or.inl (chart_mem_X hΨ (Dset_subset hp) h)
  · rw [chart_of_nonpos hα hΨ hp.1 h.le]
    exact Or.inr (mem_layer.2 ⟨p.1, hΨ.subset hp.1, -p.2, ⟨by linarith, by linarith [hp.2.1.1]⟩,
      by linarith [hp.2.2], rfl⟩)

omit [FiniteDimensional ℝ E] in
/-- A point of the layer over `St` is a chart point. -/
theorem layer_mem_chart (hα : ExtCollar X L αf) (hΨ : LocalCollar X L St Ψf) {K : E → ℝ}
    {y : E} (hy : y ∈ St) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hsK : s ≤ K y) :
    (y, -s) ∈ Dset St K ∧ chart αf Ψf (y, -s) = αf (y, s) := by
  refine ⟨⟨hy, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by linarith⟩, ?_⟩
  rw [chart_of_nonpos hα hΨ (p := (y, -s)) hy (by simp only; linarith [hs.1]), neg_neg]

omit [FiniteDimensional ℝ E] in
/-- The local collar lies in the chart image. -/
theorem collar_mem_chart {K : E → ℝ} (hK0 : ∀ y ∈ L, 0 ≤ K y) (hΨ : LocalCollar X L St Ψf)
    {q : E × ℝ} (hq : q ∈ St ×ˢ Icc (0 : ℝ) 1) :
    q ∈ Dset St K ∧ chart αf Ψf q = Ψf q :=
  ⟨⟨hq.1, ⟨by linarith [hq.2.1], hq.2.2⟩, by linarith [hK0 _ (hΨ.subset hq.1), hq.2.1]⟩,
    chart_of_nonneg hq.2.1⟩

/-- **The key point of the push.** Inside the support of `φ`, below the top of the chart, the
chart points are interior to the chart image in `Yset`. -/
theorem not_mem_closure_of_push (h : PushHyp X L St αf Ψf H φ) {p : E × ℝ}
    (hp : p ∈ Dset St H) (hφp : 0 < φ p.1) (ht1 : p.2 < 1) :
    chart αf Ψf p ∉ closure (Yset X L αf H \ chart αf Ψf '' Dset St H) := by
  obtain ⟨y, t⟩ := p
  simp only at hφp ht1
  have hy : y ∈ St := hp.1
  have hyL : y ∈ L := h.loc.subset hy
  set z := chart αf Ψf (y, t) with hz
  -- the inverse of the external collar, continuous on its image
  set A := αf '' (L ×ˢ Icc 0 1)
  have hPL := isCompactPolyhedron_prod h.ext.polyL (isCompactPolyhedron_Icc (0 : ℝ) 1)
  obtain ⟨-, ai, -, hai, -, haie⟩ := (PLEquiv.ofInjOn hPL h.ext.pl h.ext.inj).exists_maps
  have hai_apply : ∀ q ∈ L ×ˢ Icc (0 : ℝ) 1, ai (αf q) = q := fun q hq => by
    have := haie ⟨αf q, mem_image_of_mem _ hq⟩
    rw [this]
    have h2 : (⟨αf q, mem_image_of_mem _ hq⟩ : A) =
        (PLEquiv.ofInjOn hPL h.ext.pl h.ext.inj).toHomeomorph ⟨q, hq⟩ := rfl
    rw [h2, Homeomorph.symm_apply_apply]
  have hAc : IsClosed A := (hPL.image h.ext.pl).isClosed
  -- a neighbourhood of `y` in `L` inside the support of `φ`
  obtain ⟨V, hVo, hyV, hVL⟩ := mem_nhdsWithin.1
    ((h.plφ.continuousOn y hyL).preimage_mem_nhdsWithin (Ioi_mem_nhds hφp))
  -- `U₃`: layer points near `z` lie over `St`
  obtain ⟨U₃, hU₃, hU₃L⟩ : ∃ U₃ ∈ 𝓝 z, ∀ q ∈ L ×ˢ Icc (0 : ℝ) 1, αf q ∈ U₃ → q.1 ∈ St := by
    rcases le_or_gt t 0 with ht0 | ht0
    · have hzA : z = αf (y, -t) := by rw [hz, chart_of_nonpos h.ext h.loc hy ht0]
      have hq0 : (y, -t) ∈ L ×ˢ Icc (0 : ℝ) 1 := ⟨hyL, by linarith, by linarith [hp.2.1.1]⟩
      have hcont := (hai.continuousOn z (hzA ▸ mem_image_of_mem _ hq0))
      have hpre : ai ⁻¹' (V ×ˢ univ) ∈ 𝓝[A] z := by
        refine hcont.preimage_mem_nhdsWithin ?_
        rw [hzA, hai_apply _ hq0]
        exact prod_mem_nhds (hVo.mem_nhds hyV) Filter.univ_mem
      obtain ⟨U, hUo, hzU, hUA⟩ := mem_nhdsWithin.1 hpre
      refine ⟨U, hUo.mem_nhds hzU, fun q hq hqU => ?_⟩
      have := hUA ⟨hqU, mem_image_of_mem _ hq⟩
      rw [mem_preimage, hai_apply q hq] at this
      exact h.supp _ hq.1 (hVL ⟨this.1, hq.1⟩)
    · refine ⟨Aᶜ, hAc.isOpen_compl.mem_nhds ?_, fun q hq hqU => absurd (mem_image_of_mem _ hq) hqU⟩
      rintro ⟨q, hq, hqz⟩
      have hzX : z ∈ X := chart_mem_X h.loc (Dset_subset hp) ht0.le
      have h2 := h.ext.disj q hq (hqz ▸ hzX)
      have hzL : z ∈ L := by
        rw [← hqz, show q = (q.1, 0) from Prod.ext rfl h2, h.ext.zero _ hq.1]; exact hq.1
      rw [hz, chart_of_nonneg ht0.le] at hzL
      have := h.loc.disj (y, t) ⟨hy, ht0.le, ht1.le⟩ hzL
      simp only at this; linarith
  -- `U₁`: points of `X` near `z` lie in the local collar
  set R := Ψf '' (St ×ˢ Icc 0 1)
  obtain ⟨U₁, hU₁, hU₁X⟩ : ∃ U₁ ∈ 𝓝 z, ∀ w ∈ X, w ∈ U₁ → w ∈ R := by
    rcases le_or_gt 0 t with ht0 | ht0
    · refine ⟨(closure (X \ R))ᶜ, isClosed_closure.isOpen_compl.mem_nhds ?_, fun w hw hwU => ?_⟩
      · rw [hz, chart_of_nonneg ht0]
        exact h.front y hy t ⟨ht0, ht1⟩ hφp
      · by_contra hwR
        exact hwU (subset_closure ⟨hw, hwR⟩)
    · refine ⟨Xᶜ, h.ext.polyX.isClosed.isOpen_compl.mem_nhds ?_, fun w hw hwU => absurd hw hwU⟩
      intro hzX
      rw [hz, chart_of_nonpos h.ext h.loc hy ht0.le] at hzX
      have := h.ext.disj (y, -t) ⟨hyL, by linarith, by linarith [hp.2.1.1]⟩ hzX
      simp only at this; linarith
  -- conclusion
  intro hcl
  obtain ⟨w, ⟨hwU₁, hwU₃⟩, hwY, hwW⟩ :=
    mem_closure_iff_nhds.1 hcl (U₁ ∩ U₃) (Filter.inter_mem hU₁ hU₃)
  rcases hwY with hwX | hwl
  · obtain ⟨q, hq, rfl⟩ := hU₁X w hwX hwU₁
    exact hwW ⟨q, (collar_mem_chart (αf := αf) h.H0 h.loc hq).1,
      (collar_mem_chart (αf := αf) h.H0 h.loc hq).2⟩
  · obtain ⟨y', hy', s, hs, hsH, rfl⟩ := mem_layer.1 hwl
    have hy'St := hU₃L (y', s) ⟨hy', hs⟩ hwU₃
    obtain ⟨hD, hc⟩ := layer_mem_chart h.ext h.loc hy'St hs hsH
    exact hwW ⟨_, hD, hc⟩

/-- **One push**: `Yset H ≅ Yset (H + φ)`, by a PL homeomorphism supported in the chart, sending
`αf (y, H y)` to `αf (y, H y + φ y)`. -/
theorem exists_push_step (h : PushHyp X L St αf Ψf H φ) :
    ∃ G : PLEquiv (Yset X L αf H) (Yset X L αf (fun y => H y + φ y)),
      (∀ y ∈ L, ∀ hmem : αf (y, H y) ∈ Yset X L αf H,
        (G.toHomeomorph ⟨_, hmem⟩ : E) = αf (y, H y + φ y)) ∧
      ∀ Dd : Set E, Dd ⊆ X →
        (∀ y ∈ St, 0 < φ y → ∀ t ∈ Icc (0 : ℝ) 1, (Ψf (y, t) ∈ Dd ↔ y ∈ Dd)) →
        ∀ z (hz : z ∈ Yset X L αf H),
          ((G.toHomeomorph ⟨z, hz⟩ : E) ∈ Dd ∪ layer (L ∩ Dd) αf (fun y => H y + φ y) ↔
            z ∈ Dd ∪ layer (L ∩ Dd) αf H) := by
  classical
  set H' : E → ℝ := fun y => H y + φ y with hH'def
  have hH1 : ∀ y ∈ L, H y ≤ 1 := fun y hy => by linarith [h.Hφ1 y hy, h.φ0 y hy]
  have hφ1 : ∀ y ∈ L, φ y ≤ 1 + H y := fun y hy => by linarith [h.Hφ1 y hy, h.H0 y hy]
  have hplH' : TauCeti.IsPLOn H' L := isPLOn_add h.plH h.plφ
  have hH'1 : ∀ y ∈ L, H' y ≤ 1 := h.Hφ1
  -- the chart and its inverse
  set D := St ×ˢ Icc (-1 : ℝ) 1
  have hDpoly : IsCompactPolyhedron D :=
    isCompactPolyhedron_prod h.loc.polySt (isCompactPolyhedron_Icc (-1) 1)
  have hcpl := isPLOn_chart h.ext h.loc
  have hcinj := injOn_chart h.ext h.loc
  obtain ⟨-, ci, -, hci, -, hcie⟩ := (PLEquiv.ofInjOn hDpoly hcpl hcinj).exists_maps
  have hci_apply : ∀ q ∈ D, ci (chart αf Ψf q) = q := fun q hq => by
    have := hcie ⟨chart αf Ψf q, mem_image_of_mem _ hq⟩
    rw [this]
    have h2 : (⟨chart αf Ψf q, mem_image_of_mem _ hq⟩ : chart αf Ψf '' D) =
        (PLEquiv.ofInjOn hDpoly hcpl hcinj).toHomeomorph ⟨q, hq⟩ := rfl
    rw [h2, Homeomorph.symm_apply_apply]
  -- the sets
  set W := chart αf Ψf '' Dset St H with hW
  set W' := chart αf Ψf '' Dset St H' with hW'
  set Y := Yset X L αf H with hY
  set Y' := Yset X L αf H' with hY'
  set Z := closure (Y \ W) with hZ
  have hYpoly : IsCompactPolyhedron Y := isCompactPolyhedron_Yset h.ext h.plH hH1
  have hWpoly : IsCompactPolyhedron W :=
    (isCompactPolyhedron_Dset h.loc h.plH hH1).image (hcpl.mono Dset_subset)
  have hZpoly : IsCompactPolyhedron Z := isCompactPolyhedron_closure_sdiff hYpoly hWpoly
  -- the push of the interval, in the chart
  set τ : E × ℝ → E × ℝ := fun p => (p.1, pushT (φ p.1) p.2) with hτdef
  have hτ : ∀ p ∈ Dset St H, τ p ∈ Dset St H' := fun p hp => by
    have hpL := h.loc.subset hp.1
    have hlow : -H p.1 - φ p.1 ≤ pushT (φ p.1) p.2 := by
      rw [← pushT_neg (h.φ0 _ hpL) (hφ1 _ hpL)]; exact pushT_mono hp.2.2
    refine ⟨hp.1, ⟨by linarith [hH'1 _ hpL], pushT_le_one hp.2.1.2⟩, ?_⟩
    simp only [hH'def, τ]; linarith
  have hτinv : ∀ q ∈ Dset St H', (q.1, pushTInv (φ q.1) q.2) ∈ Dset St H := fun q hq => by
    have hqL := h.loc.subset hq.1
    have hlow : -H q.1 ≤ pushTInv (φ q.1) q.2 := by
      have := pushTInv_mono (φ := φ q.1) (show -H q.1 - φ q.1 ≤ q.2 by
        have := hq.2.2; simp only [hH'def] at this; linarith)
      rwa [← pushT_neg (h.φ0 _ hqL) (hφ1 _ hqL), pushTInv_pushT] at this
    have hup : pushTInv (φ q.1) q.2 ≤ 1 := by
      have := pushTInv_mono (φ := φ q.1) hq.2.1.2
      rwa [← pushT_one (φ := φ q.1), pushTInv_pushT] at this
    exact ⟨hq.1, ⟨by linarith [hH1 _ hqL], hup⟩, hlow⟩
  have hDH : Dset St H ⊆ Dset St H' := fun p hp =>
    ⟨hp.1, hp.2.1, by have := h.φ0 _ (h.loc.subset hp.1); simp only [hH'def]; linarith [hp.2.2]⟩
  -- the push map
  set g : E → E := fun z => if z ∈ W then chart αf Ψf (τ (ci z)) else z with hgdef
  have hgW : ∀ p ∈ Dset St H, g (chart αf Ψf p) = chart αf Ψf (τ p) := fun p hp => by
    have hmem : chart αf Ψf p ∈ W := mem_image_of_mem _ hp
    simp only [hgdef, hmem, ↓reduceIte, hci_apply p (Dset_subset hp)]
  have hfix : ∀ p ∈ Dset St H, chart αf Ψf p ∈ Z → τ p = p := by
    intro p hp hz
    by_contra hne
    have hφp : 0 < φ p.1 := by
      refine lt_of_le_of_ne (h.φ0 _ (h.loc.subset hp.1)) fun h0 => hne ?_
      simp only [hτdef, ← h0, pushT_zero_left hp.2.1.2]
    have ht1 : p.2 < 1 := by
      refine lt_of_le_of_ne hp.2.1.2 fun h1 => hne (Prod.ext rfl ?_)
      show pushT (φ p.1) p.2 = p.2
      rw [h1, pushT_one]
    exact not_mem_closure_of_push h hp hφp ht1 hz
  have hgZ : ∀ z ∈ Z, g z = z := by
    intro z hz
    by_cases hzW : z ∈ W
    · obtain ⟨p, hp, rfl⟩ := hzW
      rw [hgW p hp, hfix p hp hz]
    · simp only [hgdef, hzW, ↓reduceIte]
  -- `Y = W ∪ Z`, and the other set identities
  have hWY : W ⊆ Y := image_subset_iff.2 fun p hp => chart_mem_Yset h.ext h.loc hp
  have hYWZ : Y = W ∪ Z := by
    refine Subset.antisymm (fun z hz => ?_) (union_subset hWY (closure_minimal sdiff_subset
      hYpoly.isClosed))
    by_cases hzW : z ∈ W
    · exact Or.inl hzW
    · exact Or.inr (subset_closure ⟨hz, hzW⟩)
  have hW'Y : W' ∩ Y ⊆ W := by
    rintro _ ⟨⟨p, hp, rfl⟩, hpY⟩
    rcases le_or_gt 0 p.2 with h0 | h0
    · exact ⟨p, ⟨hp.1, hp.2.1, by linarith [h.H0 _ (h.loc.subset hp.1)]⟩, rfl⟩
    · refine ⟨p, ⟨hp.1, hp.2.1, ?_⟩, rfl⟩
      rw [chart_of_nonpos h.ext h.loc hp.1 h0.le] at hpY
      have hq : (p.1, -p.2) ∈ L ×ˢ Icc (0 : ℝ) 1 :=
        ⟨h.loc.subset hp.1, by linarith, by linarith [hp.2.1.1]⟩
      rcases hpY with hX | hl
      · have := h.ext.disj _ hq hX; simp only at this; linarith
      · obtain ⟨y', hy', s, hs, hsH, he⟩ := mem_layer.1 hl
        have := h.ext.inj ⟨hy', hs⟩ hq he
        simp only [Prod.mk.injEq] at this
        rw [← this.1]; linarith [this.2]
  have hYY' : Y ⊆ Y' := by
    rintro z (hz | hz)
    · exact Or.inl hz
    · obtain ⟨y', hy', s, hs, hsH, rfl⟩ := mem_layer.1 hz
      exact Or.inr (mem_layer.2 ⟨y', hy', s, hs, by simp only [hH'def]; linarith [h.φ0 y' hy'],
        rfl⟩)
  have hY'sub : Y' ⊆ W' ∪ Y := by
    rintro z (hz | hz)
    · exact Or.inr (Or.inl hz)
    · obtain ⟨y', hy', s, hs, hsH, rfl⟩ := mem_layer.1 hz
      rcases (h.φ0 y' hy').lt_or_eq with hpos | h0
      · obtain ⟨hD, hc⟩ := layer_mem_chart (K := H') h.ext h.loc (h.supp y' hy' hpos) hs hsH
        exact Or.inl ⟨_, hD, hc⟩
      · refine Or.inr (Or.inr (mem_layer.2 ⟨y', hy', s, hs, ?_, rfl⟩))
        have := hsH; simp only [hH'def, ← h0, add_zero] at this; exact this
  -- `g` is PL on `Y`
  have hτpl : TauCeti.IsPLOn τ D := by
    refine TauCeti.IsPLOn.prodMk (isPLOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _) (isPLOn_pushT_comp ?_
        (isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap _))
    exact h.plφ.comp (isPLOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _) fun p hp => h.loc.subset hp.1
  have hciW : MapsTo ci W (Dset St H) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hci_apply p (Dset_subset hp)]; exact hp
  have hgpl : TauCeti.IsPLOn g Y := by
    rw [hYWZ]
    refine isPLOn_union hWpoly hZpoly ?_ ((isPLOn_id Z).congr fun z hz => hgZ z hz)
    have h1 : TauCeti.IsPLOn (chart αf Ψf ∘ τ) (Dset St H) :=
      hcpl.comp (hτpl.mono Dset_subset) fun p hp => Dset_subset (hτ p hp)
    refine (h1.comp (hci.mono (image_mono Dset_subset)) hciW).congr fun z hz => ?_
    have hz' : z ∈ W := hz
    simp only [hgdef, hz', ↓reduceIte, Function.comp_apply]
  -- `g` is injective on `Y`, with image `Y'`
  have hchart_ci : ∀ z ∈ W, chart αf Ψf (ci z) = z := by
    rintro _ ⟨p, hp, rfl⟩; rw [hci_apply p (Dset_subset hp)]
  have hgW' : ∀ z ∈ W, g z ∈ W' := fun z hz => by
    simp only [hgdef, hz, ↓reduceIte]; exact mem_image_of_mem _ (hτ _ (hciW hz))
  have hgnot : ∀ z, z ∉ W → g z = z := fun z hz => by simp only [hgdef, hz, ↓reduceIte]
  have hginj : InjOn g Y := by
    intro z₁ hz₁ z₂ hz₂ he
    by_cases h₁ : z₁ ∈ W <;> by_cases h₂ : z₂ ∈ W
    · have hq₁ := hτ _ (hciW h₁)
      have hq₂ := hτ _ (hciW h₂)
      have he' : chart αf Ψf (τ (ci z₁)) = chart αf Ψf (τ (ci z₂)) := by
        simpa only [hgdef, h₁, h₂, ↓reduceIte] using he
      have := hcinj (Dset_subset hq₁) (Dset_subset hq₂) he'
      simp only [hτdef, Prod.mk.injEq] at this
      have hc : ci z₁ = ci z₂ := by
        refine Prod.ext this.1 ?_
        have h2 := congrArg (pushTInv (φ (ci z₁).1)) this.2
        rwa [pushTInv_pushT, this.1, pushTInv_pushT] at h2
      rw [← hchart_ci z₁ h₁, ← hchart_ci z₂ h₂, hc]
    · exfalso
      rw [hgnot z₂ h₂] at he
      exact h₂ (hW'Y ⟨he ▸ hgW' z₁ h₁, hz₂⟩)
    · exfalso
      rw [hgnot z₁ h₁] at he
      exact h₁ (hW'Y ⟨he.symm ▸ hgW' z₂ h₂, hz₁⟩)
    · rwa [hgnot z₁ h₁, hgnot z₂ h₂] at he
  have hgimg : g '' Y = Y' := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      by_cases hzW : z ∈ W
      · obtain ⟨q, hq, hqe⟩ := hgW' z hzW
        rw [← hqe]; exact chart_mem_Yset h.ext h.loc hq
      · rw [hgnot z hzW]; exact hYY' hz
    · by_cases hwW' : w ∈ W'
      · obtain ⟨q, hq, rfl⟩ := hwW'
        set p : E × ℝ := (q.1, pushTInv (φ q.1) q.2)
        refine ⟨chart αf Ψf p, hWY (mem_image_of_mem _ (hτinv q hq)), ?_⟩
        rw [hgW p (hτinv q hq)]
        simp only [hτdef, p, pushT_pushTInv]
      · have hwY : w ∈ Y := (hY'sub hw).resolve_left hwW'
        have hwW : w ∉ W := fun hwW => hwW' (image_mono hDH hwW)
        exact ⟨w, hwY, hgnot w hwW⟩
  -- the pair clause
  have hpair : ∀ Dd : Set E, Dd ⊆ X →
      (∀ y ∈ St, 0 < φ y → ∀ t ∈ Icc (0 : ℝ) 1, (Ψf (y, t) ∈ Dd ↔ y ∈ Dd)) →
      ∀ z ∈ Y, (g z ∈ Dd ∪ layer (L ∩ Dd) αf H' ↔ z ∈ Dd ∪ layer (L ∩ Dd) αf H) := by
    intro Dd hDdX hD
    have hXp : ∀ (K : E → ℝ) (w : E), w ∈ X → (w ∈ Dd ∪ layer (L ∩ Dd) αf K ↔ w ∈ Dd) := by
      intro K w hw
      refine ⟨fun h' => h'.elim id fun hl => ?_, Or.inl⟩
      obtain ⟨y, ⟨hyL, hyD⟩, s, hs, -, rfl⟩ := mem_layer.1 hl
      have h0 := h.ext.disj (y, s) ⟨hyL, hs⟩ hw
      simp only at h0
      subst h0
      rw [h.ext.zero y hyL]; exact hyD
    have hEp : ∀ (K : E → ℝ) (y : E) (s : ℝ), y ∈ L → s ∈ Ioc (0 : ℝ) 1 →
        (αf (y, s) ∈ Dd ∪ layer (L ∩ Dd) αf K ↔ y ∈ Dd ∧ s ≤ K y) := by
      intro K y s hy hs
      have hnX : αf (y, s) ∉ X := fun hX' => by
        have := h.ext.disj (y, s) ⟨hy, hs.1.le, hs.2⟩ hX'; simp only at this; linarith [hs.1]
      constructor
      · rintro (hd | hl)
        · exact absurd (hDdX hd) hnX
        · obtain ⟨y', ⟨hy'L, hy'D⟩, s', hs', hs'K, he⟩ := mem_layer.1 hl
          have := h.ext.inj ⟨hy'L, hs'⟩ ⟨hy, hs.1.le, hs.2⟩ he
          simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          exact ⟨hy'D, hs'K⟩
      · rintro ⟨hyD, hsK⟩
        exact Or.inr (mem_layer.2 ⟨y, ⟨hy, hyD⟩, s, ⟨hs.1.le, hs.2⟩, hsK, rfl⟩)
    have hCp : ∀ (K : E → ℝ) (p : E × ℝ), p ∈ Dset St K → 0 < φ p.1 →
        (chart αf Ψf p ∈ Dd ∪ layer (L ∩ Dd) αf K ↔ p.1 ∈ Dd) := by
      intro K p hp hφp
      rcases le_or_gt 0 p.2 with h0 | h0
      · rw [chart_of_nonneg h0, hXp K _ (h.loc.mapsTo ⟨hp.1, h0, hp.2.1.2⟩)]
        exact hD p.1 hp.1 hφp p.2 ⟨h0, hp.2.1.2⟩
      · rw [chart_of_nonpos h.ext h.loc hp.1 h0.le, hEp K p.1 (-p.2) (h.loc.subset hp.1)
          ⟨by linarith, by linarith [hp.2.1.1]⟩]
        exact ⟨And.left, fun hd => ⟨hd, by linarith [hp.2.2]⟩⟩
    -- the sets only grow
    have hmono : Dd ∪ layer (L ∩ Dd) αf H ⊆ Dd ∪ layer (L ∩ Dd) αf H' := by
      rintro w (hw | hw)
      · exact Or.inl hw
      · obtain ⟨y, hy, s, hs, hsH, rfl⟩ := mem_layer.1 hw
        exact Or.inr (mem_layer.2 ⟨y, hy, s, hs, by
          simp only [hH'def]; linarith [h.φ0 y hy.1], rfl⟩)
    -- a new point lies on a pushed line
    have hnew : ∀ w, w ∈ Dd ∪ layer (L ∩ Dd) αf H' → w ∉ Dd ∪ layer (L ∩ Dd) αf H →
        ∃ y ∈ L, ∃ s : ℝ, H y < s ∧ s ≤ 1 ∧ 0 < φ y ∧ αf (y, s) = w ∧ w ∈ W' := by
      intro w hw hw'
      rcases hw with hw | hw
      · exact absurd (Or.inl hw) hw'
      obtain ⟨y, hy, s, hs, hsH, rfl⟩ := mem_layer.1 hw
      have hlt : H y < s := lt_of_not_ge fun hle =>
        hw' (Or.inr (mem_layer.2 ⟨y, hy, s, hs, hle, rfl⟩))
      have hφy : 0 < φ y := by simp only [hH'def] at hsH; linarith
      obtain ⟨hDs, hc⟩ := layer_mem_chart (K := H') h.ext h.loc (h.supp y hy.1 hφy) hs hsH
      exact ⟨y, hy.1, s, hlt, hs.2, hφy, rfl, ⟨_, hDs, hc⟩⟩
    intro z hz
    by_cases hzW : z ∈ W
    · obtain ⟨p, hp, rfl⟩ := hzW
      rw [hgW p hp]
      by_cases hφp : 0 < φ p.1
      · exact (hCp H' (τ p) (hτ p hp) hφp).trans (hCp H p hp hφp).symm
      · have hφ0 : φ p.1 = 0 := le_antisymm (not_lt.1 hφp) (h.φ0 _ (h.loc.subset hp.1))
        have hτp : τ p = p := by
          simp only [hτdef]; rw [hφ0, pushT_zero_left hp.2.1.2]
        rw [hτp]
        refine ⟨fun hw => by_contra fun hw' => ?_, fun hw => hmono hw⟩
        obtain ⟨y, hy, s, hlt, hs1, hφy, he, -⟩ := hnew _ hw hw'
        have hys : (y, s) ∈ L ×ˢ Icc (0 : ℝ) 1 := ⟨hy, by linarith [h.H0 y hy], hs1⟩
        rcases le_or_gt 0 p.2 with h0 | h0
        · rw [chart_of_nonneg h0] at he
          have hX' : αf (y, s) ∈ X := he ▸ h.loc.mapsTo ⟨hp.1, h0, hp.2.1.2⟩
          have := h.ext.disj (y, s) hys hX'
          simp only at this; linarith [h.H0 y hy]
        · rw [chart_of_nonpos h.ext h.loc hp.1 h0.le] at he
          have := h.ext.inj hys (show (p.1, -p.2) ∈ L ×ˢ Icc (0 : ℝ) 1 from
            ⟨h.loc.subset hp.1, by linarith, by linarith [hp.2.1.1]⟩) he
          simp only [Prod.mk.injEq] at this
          rw [← this.1] at hφ0
          linarith
    · rw [hgnot z hzW]
      refine ⟨fun hw => by_contra fun hw' => ?_, fun hw => hmono hw⟩
      obtain ⟨y, hy, s, -, -, -, -, hW'⟩ := hnew _ hw hw'
      exact hzW (hW'Y ⟨hW', hz⟩)
  refine ⟨PLEquiv.ofInjOn' hYpoly hgpl hginj hgimg, fun y hy hmem => ?_,
    fun Dd hDdX hD z hz => by rw [PLEquiv.ofInjOn'_apply]; exact hpair Dd hDdX hD z hz⟩
  rw [PLEquiv.ofInjOn'_apply]
  show g (αf (y, H y)) = αf (y, H y + φ y)
  have hs : H y ∈ Icc (0 : ℝ) 1 := ⟨h.H0 y hy, hH1 y hy⟩
  by_cases hySt : y ∈ St
  · obtain ⟨hD, hc⟩ := layer_mem_chart h.ext h.loc hySt hs le_rfl
    rw [← hc, hgW _ hD]
    simp only [hτdef]
    rw [pushT_neg (h.φ0 y hy) (hφ1 y hy), show -H y - φ y = -(H y + φ y) by ring]
    exact (layer_mem_chart (K := H') h.ext h.loc hySt
      ⟨by linarith [h.H0 y hy, h.φ0 y hy], hH'1 y hy⟩ le_rfl).2
  · have hφy : φ y = 0 := by
      by_contra hne
      exact hySt (h.supp y hy (lt_of_le_of_ne (h.φ0 y hy) (Ne.symm hne)))
    rw [hφy, add_zero]
    refine hgnot _ fun hW => hySt ?_
    obtain ⟨p, hp, hpe⟩ := hW
    rcases le_or_gt 0 p.2 with h0 | h0
    · rw [chart_of_nonneg h0] at hpe
      have hX : αf (y, H y) ∈ X := hpe ▸ h.loc.mapsTo ⟨hp.1, h0, hp.2.1.2⟩
      have h2 := h.ext.disj (y, H y) ⟨hy, hs⟩ hX
      simp only at h2
      rw [h2, h.ext.zero y hy] at hpe
      have h3 := h.loc.disj p ⟨hp.1, h0, hp.2.1.2⟩ (hpe ▸ hy)
      rw [show p = (p.1, 0) from Prod.ext rfl h3, h.loc.zero _ hp.1] at hpe
      exact hpe ▸ hp.1
    · rw [chart_of_nonpos h.ext h.loc hp.1 h0.le] at hpe
      have := h.ext.inj (show (p.1, -p.2) ∈ L ×ˢ Icc (0 : ℝ) 1 from
        ⟨h.loc.subset hp.1, by linarith, by linarith [hp.2.1.1]⟩)
        (show (y, H y) ∈ L ×ˢ Icc (0 : ℝ) 1 from ⟨hy, hs⟩) hpe
      simp only [Prod.mk.injEq] at this
      exact this.1 ▸ hp.1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem layer_congr {K K' : E → ℝ} (h : ∀ y ∈ L, K y = K' y) : layer L αf K = layer L αf K' := by
  ext z
  simp only [mem_layer]
  exact exists_congr fun y => and_congr_right fun hy => exists_congr fun s =>
    and_congr_right fun _ => and_congr_left fun _ => by rw [h y hy]

omit [FiniteDimensional ℝ E] in
theorem Yset_zero (hα : ExtCollar X L αf) : Yset X L αf (fun _ => 0) = X := by
  refine union_eq_left.2 fun z hz => ?_
  obtain ⟨y, hy, s, hs, hs0, rfl⟩ := mem_layer.1 hz
  rw [show s = 0 from le_antisymm hs0 hs.1, hα.zero y hy]
  exact hα.subset hy

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Yset_one : Yset X L αf (fun _ => 1) = X ∪ αf '' (L ×ˢ Icc 0 1) := by
  show X ∪ layer L αf (fun _ => 1) = _
  congr 1
  ext z
  rw [mem_layer]
  constructor
  · rintro ⟨y, hy, s, hs, -, rfl⟩
    exact mem_image_of_mem _ ⟨hy, hs⟩
  · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    exact ⟨y, hy, s, hs, hs.2, rfl⟩

end Step

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem layer_one {A : Set E} {αf : E × ℝ → E} :
    layer A αf (fun _ => 1) = αf '' (A ×ˢ Icc 0 1) := by
  ext z
  rw [mem_layer]
  constructor
  · rintro ⟨y, hy, s, hs, -, rfl⟩
    exact mem_image_of_mem _ ⟨hy, hs⟩
  · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    exact ⟨y, hy, s, hs, hs.2, rfl⟩

/-- **Absorbing an external collar, for pairs** (Brown–Connelly, PL). Let `L ⊆ X` carry an
external collar `αf`, and local collars `Ψf i` of `L` in `X` over pieces `St i`, with a PL
partition of unity `φ i` on `L` subordinate to the open parts of the pieces. Then
`X ≅ X ∪ αf (L × [0,1])` by a PL homeomorphism that is `y ↦ αf (y, 1)` on `L`. If moreover every
local collar line over the support of `φ i` lies in `Dd ⊆ X` exactly when it starts in `Dd`, the
homeomorphism carries `Dd` onto `Dd ∪ αf ((L ∩ Dd) × [0,1])`. -/
theorem exists_plEquiv_union_collar_pair {X L : Set E} {αf : E × ℝ → E} {ι : Type*}
    (hα : ExtCollar X L αf) (V : Finset ι) (St : ι → Set E) (Ψf : ι → E × ℝ → E)
    (φ : ι → E → ℝ) (hloc : ∀ i ∈ V, LocalCollar X L (St i) (Ψf i))
    (hpl : ∀ i ∈ V, TauCeti.IsPLOn (φ i) L) (hφ0 : ∀ i ∈ V, ∀ y ∈ L, 0 ≤ φ i y)
    (hsum : ∀ y ∈ L, ∑ i ∈ V, φ i y = 1)
    (hsupp : ∀ i ∈ V, ∀ y ∈ L, 0 < φ i y → y ∈ St i ∧
      ∀ t ∈ Ico (0 : ℝ) 1, Ψf i (y, t) ∉ closure (X \ Ψf i '' (St i ×ˢ Icc 0 1)))
    (Dd : Set E) (hDdX : Dd ⊆ X)
    (hD : ∀ i ∈ V, ∀ y ∈ St i, 0 < φ i y → ∀ t ∈ Icc (0 : ℝ) 1, (Ψf i (y, t) ∈ Dd ↔ y ∈ Dd)) :
    ∃ G : PLEquiv X (X ∪ αf '' (L ×ˢ Icc 0 1)),
      (∀ y (hy : y ∈ L), (G.toHomeomorph ⟨y, hα.subset hy⟩ : E) = αf (y, 1)) ∧
      ∀ x (hx : x ∈ X), ((G.toHomeomorph ⟨x, hx⟩ : E) ∈ Dd ∪ αf '' ((L ∩ Dd) ×ˢ Icc 0 1) ↔
        x ∈ Dd) := by
  classical
  have key : ∀ V' ⊆ V, ∃ G : PLEquiv X (Yset X L αf (fun y => ∑ i ∈ V', φ i y)),
      (∀ y (hy : y ∈ L), (G.toHomeomorph ⟨y, hα.subset hy⟩ : E) = αf (y, ∑ i ∈ V', φ i y)) ∧
      ∀ x (hx : x ∈ X), ((G.toHomeomorph ⟨x, hx⟩ : E) ∈
        Dd ∪ layer (L ∩ Dd) αf (fun y => ∑ i ∈ V', φ i y) ↔ x ∈ Dd) := by
    intro V' hV'
    induction V' using Finset.induction_on with
    | empty =>
      refine ⟨(PLEquiv.refl X).cast rfl (by simp only [Finset.sum_empty]; exact
        (Yset_zero hα).symm), fun y hy => ?_, fun x hx => ?_⟩
      · rw [PLEquiv.cast_apply]
        show y = αf (y, ∑ i ∈ ∅, φ i y)
        rw [Finset.sum_empty, hα.zero y hy]
      · rw [PLEquiv.cast_apply]
        show x ∈ _ ↔ _
        refine ⟨fun h' => h'.elim id fun hl => ?_, Or.inl⟩
        obtain ⟨y, ⟨hyL, hyD⟩, s, hs, hs0, rfl⟩ := mem_layer.1 hl
        simp only [Finset.sum_empty] at hs0
        rw [show s = 0 from le_antisymm hs0 hs.1, hα.zero y hyL]; exact hyD
    | insert a V' ha ih =>
      have haV : a ∈ V := hV' (Finset.mem_insert_self a V')
      obtain ⟨G₁, hG₁, hG₁D⟩ := ih ((Finset.subset_insert a V').trans hV')
      have hsub : ∀ i ∈ V', i ∈ V := fun i hi => hV' (Finset.mem_insert_of_mem hi)
      have hH : PushHyp X L (St a) αf (Ψf a) (fun y => ∑ i ∈ V', φ i y) (φ a) := by
        refine ⟨hα, hloc a haV, isPLOn_finsetSum V' fun i hi => hpl i (hsub i hi), hpl a haV,
          fun y hy => Finset.sum_nonneg fun i hi => hφ0 i (hsub i hi) y hy, hφ0 a haV, ?_,
          fun y hy hpos => (hsupp a haV y hy hpos).1, fun y hy t ht hpos =>
            (hsupp a haV y ((hloc a haV).subset hy) hpos).2 t ht⟩
        intro y hy
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => φ i y) hV'
          fun i hi _ => hφ0 i hi y hy
        rw [Finset.sum_insert ha, hsum y hy] at h1
        linarith
      obtain ⟨G₂, hG₂, hG₂D⟩ := exists_push_step hH
      have hfun : (fun y => (∑ i ∈ V', φ i y) + φ a y) = fun y => ∑ i ∈ insert a V', φ i y := by
        funext y; rw [Finset.sum_insert ha, add_comm]
      have hY' : Yset X L αf (fun y => (∑ i ∈ V', φ i y) + φ a y) =
          Yset X L αf (fun y => ∑ i ∈ insert a V', φ i y) := by rw [hfun]
      refine ⟨G₁.trans (G₂.cast rfl hY'), fun y hy => ?_, fun x hx => ?_⟩
      · have h1 := hG₁ y hy
        have hmem : αf (y, ∑ i ∈ V', φ i y) ∈ Yset X L αf (fun y => ∑ i ∈ V', φ i y) :=
          h1 ▸ (G₁.toHomeomorph ⟨y, hα.subset hy⟩).2
        have h2 := hG₂ y hy hmem
        calc ((G₁.trans (G₂.cast rfl hY')).toHomeomorph ⟨y, hα.subset hy⟩ : E)
            = ((G₂.cast rfl hY').toHomeomorph (G₁.toHomeomorph ⟨y, hα.subset hy⟩) : E) := rfl
          _ = (G₂.toHomeomorph ⟨_, hmem⟩ : E) := by
            rw [PLEquiv.cast_apply]
            congr 2
            exact Subtype.ext h1
          _ = _ := by rw [h2, Finset.sum_insert ha, add_comm]
      · have h2 := hG₂D Dd hDdX (hD a haV) _ (G₁.toHomeomorph ⟨x, hx⟩).2
        show ((G₂.cast rfl hY').toHomeomorph (G₁.toHomeomorph ⟨x, hx⟩) : E) ∈ _ ↔ _
        rw [PLEquiv.cast_apply, ← hfun]
        exact h2.trans (hG₁D x hx)
  obtain ⟨G, hG, hGD⟩ := key V subset_rfl
  have hY : Yset X L αf (fun y => ∑ i ∈ V, φ i y) = X ∪ αf '' (L ×ˢ Icc 0 1) := by
    rw [← Yset_one]
    exact congrArg (X ∪ ·) (layer_congr hsum)
  have hDY : layer (L ∩ Dd) αf (fun y => ∑ i ∈ V, φ i y) = αf '' ((L ∩ Dd) ×ˢ Icc 0 1) := by
    rw [← layer_one]
    exact layer_congr fun y hy => hsum y hy.1
  refine ⟨G.cast rfl hY, fun y hy => ?_, fun x hx => ?_⟩
  · have := hG y hy
    rw [hsum y hy] at this
    rw [PLEquiv.cast_apply]
    exact this
  · rw [PLEquiv.cast_apply, ← hDY]
    exact hGD x hx

/-- **Absorbing an external collar** (Brown–Connelly, PL): the case `Dd = ∅` of
`exists_plEquiv_union_collar_pair`. -/
theorem exists_plEquiv_union_collar {X L : Set E} {αf : E × ℝ → E} {ι : Type*}
    (hα : ExtCollar X L αf) (V : Finset ι) (St : ι → Set E) (Ψf : ι → E × ℝ → E)
    (φ : ι → E → ℝ) (hloc : ∀ i ∈ V, LocalCollar X L (St i) (Ψf i))
    (hpl : ∀ i ∈ V, TauCeti.IsPLOn (φ i) L) (hφ0 : ∀ i ∈ V, ∀ y ∈ L, 0 ≤ φ i y)
    (hsum : ∀ y ∈ L, ∑ i ∈ V, φ i y = 1)
    (hsupp : ∀ i ∈ V, ∀ y ∈ L, 0 < φ i y → y ∈ St i ∧
      ∀ t ∈ Ico (0 : ℝ) 1, Ψf i (y, t) ∉ closure (X \ Ψf i '' (St i ×ˢ Icc 0 1))) :
    ∃ G : PLEquiv X (X ∪ αf '' (L ×ˢ Icc 0 1)),
      ∀ y (hy : y ∈ L), (G.toHomeomorph ⟨y, hα.subset hy⟩ : E) = αf (y, 1) := by
  obtain ⟨G, hG, -⟩ := exists_plEquiv_union_collar_pair hα V St Ψf φ hloc hpl hφ0 hsum hsupp ∅
    (empty_subset _) fun _ _ _ _ _ _ _ => by simp
  exact ⟨G, hG⟩

end UKCollar

end TopComb
