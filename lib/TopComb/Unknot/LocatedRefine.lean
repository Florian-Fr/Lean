module

public import TopComb.Unknot.LocatedBasic
public import TopComb.Unknot.LocatedLayers
public import TopComb.PLMfd.Ball

@[expose] public section

/-!
# Refining an elementary collapse into located steps

`collapsesIn_of_elemCollapse`: let `X = Y ∪ φ(prism a b)` be an elementary collapse (affine `φ`
injective on the admissible model prism, `φ(prism) ∩ Y = φ(kept part)`), and let finitely many
convex polyhedra `Δ j` cover `φ(prism)`. Then `X ↘ Y` by elementary collapses along affine
prism cells, each lying in one `Δ j` (`CollapsesIn (PrismIn Δ)`).

Route. Pull the `Δ j` back to the model `F × ℝ` (`F = ℝ^(k+1)`). Each inequality is
`w (y, t) = A y + c t`: a vertical half-space when `c = 0`, else a half-space above or below the
graph `t = -A y / c`. `exists_prism_layers` cuts the prism into layered cells, each on one side
of every graph and every vertical hyperplane, hence inside one pulled-back piece. Cells over
simplices with a vanishing barycentric coordinate lie in the walls (kept part). The other cells
are removed in order of decreasing rank, in the image, by `collapsesIn_iUnion_cells`.
-/

noncomputable section

open Set Finset

namespace TopComb

/-- `C` is an affine prism cell with kept part `K`. -/
def IsPrismCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C K : Set E) : Prop :=
  ∃ (k : ℕ) (φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E) (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ),
    PrismAdmissible a b ∧ InjOn φ (prism a b) ∧ C = φ '' prism a b ∧ K = φ '' prismKept a b

/-- The located predicate: an affine prism cell inside one of the `Δ j`. -/
def PrismIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Type*} (Δ : J → Set E)
    (C K : Set E) : Prop :=
  (∃ j, C ⊆ Δ j) ∧ IsPrismCell C K

section ImageCell

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Images of prism cells are affine prism cells (`isCollapseCell_image_cell`, with the prism
data kept). -/
theorem isPrismCell_image_cell {s : Finset F} (hs : AffineIndependent ℝ ((↑) : s → F))
    (hne : s.Nonempty) {β γ : F →ᵃ[ℝ] ℝ}
    (hle : ∀ y ∈ convexHull ℝ (s : Set F), β y ≤ γ y) (hlt : ∀ y ∈ openHull s, β y < γ y)
    (A : F × ℝ →ᵃ[ℝ] E) (hA : InjOn A (cell β γ s)) :
    IsPrismCell (A '' cell β γ s) (A '' cellKept β γ s) := by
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
  exact ⟨k, A.comp (prismMap p), _, _,
    ⟨fun x hx => hle _ (hrange ▸ simplexBaryMap_image_modelSimplex p ▸ mem_image_of_mem _ hx),
      fun x hx hpos => hlt _ (hopen x hx hpos)⟩, hinj, rfl, rfl⟩

end ImageCell

/-- The model simplex is a cell. -/
theorem isCell_modelSimplex (k : ℕ) : IsConvexCell (modelSimplex k) := by
  classical
  have : modelSimplex k = stdFace (Finset.univ : Finset (Fin (k + 1))) := by
    rw [stdFace, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine Subset.antisymm ?_ (convexHull_min ?_ ?_)
    · rintro w ⟨hw₀, hw₁⟩
      rw [pi_eq_sum_univ w]
      rw [← Finset.univ.centerMass_eq_of_sum_1 _ hw₁]
      refine Finset.univ.centerMass_mem_convexHull (fun i _ => hw₀ i) (hw₁.symm ▸ zero_lt_one)
        fun i _ => ⟨i, ?_⟩
      ext j
      simp [Pi.single_apply, eq_comm]
    · rintro _ ⟨i, rfl⟩
      refine ⟨fun j => ?_, ?_⟩
      · simp only [Pi.single_apply]; split_ifs <;> norm_num
      · simp
    · rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ s t hs ht hst
      refine ⟨fun i => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg hs (hx0 i)) (mul_nonneg ht (hy0 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx1, hy1, mul_one, hst]
  rw [this]
  exact isCell_stdFace _

/-- **Refining an elementary collapse into located steps.** -/
theorem collapsesIn_of_elemCollapse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {J : Type*} [Finite J] (Δ : J → Set E)
    (hΔ : ∀ j, TauCeti.IsConvexPolyhedron (Δ j)) {X Y : Set E} {k : ℕ}
    {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E} {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ}
    (had : PrismAdmissible a b) (hinj : InjOn φ (prism a b)) (hY : IsClosed Y)
    (hX : X = Y ∪ φ '' prism a b) (hCY : φ '' prism a b ∩ Y = φ '' prismKept a b)
    (hcov : φ '' prism a b ⊆ ⋃ j, Δ j) :
    CollapsesIn (PrismIn Δ) X Y := by
  classical
  have := Fintype.ofFinite J
  choose n hh hΔeq using fun j => TauCeti.isConvexPolyhedron_iff.1 (hΔ j)
  -- the pulled-back inequalities `w (y, t) = A y + c t`
  let w : (Σ j, Fin (n j)) → (Fin (k + 1) → ℝ) × ℝ →ᵃ[ℝ] ℝ := fun κ =>
    (hh κ.1 κ.2).toAffineMap.comp φ
  let A : (Σ j, Fin (n j)) → (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ := fun κ =>
    (w κ).comp (LinearMap.inl ℝ (Fin (k + 1) → ℝ) ℝ).toAffineMap
  let c : (Σ j, Fin (n j)) → ℝ := fun κ => w κ (0, 1) - w κ (0, 0)
  have hwac : ∀ κ q, w κ q = A κ q.1 + c κ * q.2 := fun κ q => by
    rw [show q = (q.1, q.2) from rfl, affine_prod_apply]
    simp [A, c]
  let g : Bool ⊕ {κ // c κ ≠ 0} → (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ :=
    Sum.elim (fun bb => if bb then b else a) fun κ => (-(c κ)⁻¹) • A κ
  let av : (Σ j, Fin (n j)) ⊕ Fin (k + 1) → (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ :=
    Sum.elim A fun l => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) l).toAffineMap
  have hglo : g (Sum.inl false) = a := rfl
  have hghi : g (Sum.inl true) = b := rfl
  obtain ⟨ι, _, s, β, γ, rk, hind, hne, hle, hlt, hbox, hcovr, h1, h2, hfree, hsign, hvert⟩ :=
    exists_prism_layers (isCell_modelSimplex k) g av (Sum.inl false) (Sum.inl true)
      (fun y hy => had.1 y hy)
  have hreg : prismRegion (modelSimplex k) (g (Sum.inl false)) (g (Sum.inl true)) = prism a b :=
    rfl
  rw [hreg] at hbox hcovr
  -- every cell lies in one piece
  have hpiece : ∀ i, ∃ j, ∀ q ∈ cell (β i) (γ i) (s i), φ q ∈ Δ j := by
    intro i
    obtain ⟨q₀, hq₀, hq₀o, hsg⟩ := hsign i
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (mem_image_of_mem φ (hbox i hq₀)))
    refine ⟨j, fun q hq => ?_⟩
    rw [hΔeq j] at hj ⊢
    intro l
    have h0 : w ⟨j, l⟩ q₀ ≤ 0 := hj l
    show w ⟨j, l⟩ q ≤ 0
    rw [hwac] at h0 ⊢
    by_cases hc : c ⟨j, l⟩ = 0
    · rw [hc, zero_mul, add_zero] at h0 ⊢
      rcases hvert i (Sum.inl ⟨j, l⟩) with h | h
      · exact h q.1 hq.1
      · exact absurd h0 (not_le.2 (h q₀.1 hq₀o))
    · have hgk : ∀ y, g (Sum.inr ⟨⟨j, l⟩, hc⟩) y = -(c ⟨j, l⟩)⁻¹ * A ⟨j, l⟩ y := fun y => by
        simp [g]
      have hcy : ∀ y t, A ⟨j, l⟩ y + c ⟨j, l⟩ * t =
          c ⟨j, l⟩ * (t - g (Sum.inr ⟨⟨j, l⟩, hc⟩) y) := fun y t => by
        rw [hgk]; field_simp; ring
      rw [hcy] at h0 ⊢
      rcases hsg (Sum.inr ⟨⟨j, l⟩, hc⟩) with ⟨hup, hq0⟩ | ⟨hdn, hq0⟩
      · rcases lt_or_gt_of_ne hc with hneg | hpos
        · nlinarith [hup q hq]
        · nlinarith [hup q hq]
      · rcases lt_or_gt_of_ne hc with hneg | hpos
        · nlinarith [hdn q hq]
        · nlinarith [hdn q hq]
  choose jj hjj using hpiece
  -- active cells: over simplices inside the open model simplex
  let act : ι → Prop := fun i => ∀ l, ∀ y ∈ openHull (s i), 0 < y l
  -- a cell over a non-active simplex lies in the walls
  have hwall : ∀ i, ¬ act i → ∀ q ∈ cell (β i) (γ i) (s i), q ∈ prismKept a b := by
    intro i hi q hq
    simp only [act, not_forall, not_lt] at hi
    obtain ⟨l, y, hy, hyl⟩ := hi
    rcases hvert i (Sum.inr l) with h | h
    · have hq' := hbox i hq
      refine ⟨hq', Or.inr ⟨l, le_antisymm ?_ (hq'.1.1 l)⟩⟩
      exact h q.1 hq.1
    · exact absurd hyl (not_le.2 (h y hy))
  have hkeptY : ∀ q ∈ prismKept a b, φ q ∈ Y := fun q hq =>
    ((hCY.symm ▸ mem_image_of_mem φ hq : φ q ∈ φ '' prism a b ∩ Y)).2
  let C : {i // act i} → Set E := fun i => φ '' cell (β i.1) (γ i.1) (s i.1)
  let K : {i // act i} → Set E := fun i => φ '' cellKept (β i.1) (γ i.1) (s i.1)
  have hinjc : ∀ i, InjOn φ (cell (β i) (γ i) (s i)) := fun i => hinj.mono (hbox i)
  have hmain := collapsesIn_iUnion_cells (D := PrismIn Δ) C K (fun i => rk i.1)
    (fun i => isCollapseCell_image_cell (hind i.1) (hne i.1) (hle i.1) (hlt i.1) φ (hinjc i.1))
    (fun i => ⟨⟨jj i.1, by rintro _ ⟨q, hq, rfl⟩; exact hjj i.1 q hq⟩,
      isPrismCell_image_cell (hind i.1) (hne i.1) (hle i.1) (hlt i.1) φ (hinjc i.1)⟩) hY
    (fun i => by
      rintro _ ⟨q, hqK, rfl⟩
      have hq := hbox i.1 hqK.1
      rcases h1 i.1 hqK with hbot | hlow
      · exact Or.inl (hkeptY q ⟨hq, Or.inl hbot⟩)
      · obtain ⟨j, hrk, hqj⟩ := mem_iUnion₂.1 hlow
        by_cases hj : act j
        · exact Or.inr (mem_iUnion₂.2 ⟨⟨j, hj⟩, hrk, q, hqj, rfl⟩)
        · exact Or.inl (hkeptY q (hwall j hj q hqj)))
    (fun i j hji hrk => by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro z ⟨⟨⟨x, hx, rfl⟩, hxK⟩, ⟨x', hx', hxx'⟩⟩
      have hxK' : x ∉ cellKept (β i.1) (γ i.1) (s i.1) := fun h => hxK ⟨x, h, rfl⟩
      have := hinj (hbox j.1 hx') (hbox i.1 hx) hxx'
      subst this
      have hji' : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
      exact (Set.eq_empty_iff_forall_notMem.1 (h2 i.1 j.1 hji' hrk)) x' ⟨⟨hx, hxK'⟩, hx'⟩)
    (fun i => by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro z ⟨⟨⟨q, hq, rfl⟩, hqK⟩, hqY⟩
      have hqK' : q ∉ cellKept (β i.1) (γ i.1) (s i.1) := fun h => hqK ⟨q, h, rfl⟩
      have hqo : q.1 ∈ openHull (s i.1) := by
        by_contra h
        exact hqK' ⟨hq, Or.inr h⟩
      have hpos := fun l => i.2 l q.1 hqo
      have hab := hfree i.1 q ⟨hq, hqK'⟩
      have hqP := hbox i.1 hq
      have : φ q ∈ φ '' prismKept a b := hCY ▸ ⟨mem_image_of_mem φ hqP, hqY⟩
      obtain ⟨q', hq', hqq'⟩ := this
      have := hinj hq'.1 hqP hqq'
      subst this
      rcases hq'.2 with h | ⟨l, hl⟩
      · exact absurd h (ne_of_gt hab)
      · exact absurd hl (ne_of_gt (hpos l)))
  have hXeq : X = Y ∪ ⋃ i, C i := by
    rw [hX]
    refine Subset.antisymm (union_subset subset_union_left ?_)
      (union_subset subset_union_left (iUnion_subset fun i => subset_union_of_subset_right
        (image_mono (hbox i.1)) _))
    rintro _ ⟨q, hq, rfl⟩
    rcases hcovr hq with hbot | hcell
    · exact Or.inl (hkeptY q ⟨hq, Or.inl hbot⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hcell
      by_cases ha : act i
      · exact Or.inr (mem_iUnion.2 ⟨⟨i, ha⟩, q, hi, rfl⟩)
      · exact Or.inl (hkeptY q (hwall i ha q hi))
  rw [hXeq]
  exact hmain

/-- **Located collapses.** A collapse `X ↘ Y` refines to one by affine prism cells, each inside one
of finitely many convex polyhedra covering `X`. -/
theorem Collapses.collapsesIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {J : Type*} [Finite J] (Δ : J → Set E)
    (hΔ : ∀ j, TauCeti.IsConvexPolyhedron (Δ j)) {X Y : Set E} (h : Collapses X Y)
    (hcov : X ⊆ ⋃ j, Δ j) : CollapsesIn (PrismIn Δ) X Y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact CollapsesIn.refl _ _
  | head hXZ hZY ih =>
    obtain ⟨k, φ, a, b, had, hinj, hZc, rfl, hCY⟩ := hXZ
    exact (collapsesIn_of_elemCollapse Δ hΔ had hinj hZc rfl hCY
      (subset_union_right.trans hcov)).trans (ih (subset_union_left.trans hcov))

end TopComb
