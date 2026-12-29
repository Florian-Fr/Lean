module

public import TopComb.FairDivision.Bapat
public import TopComb.FairDivision.PrismDeterminant
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.PiLex

/-!
# The boundary formula for symmetric triangulations of the simplex

Let `T` be a finite triangulation of the simplex in `ℝⁿ`. The vertices of the facets are written in
increasing lexicographic order (`increasingFacets`), and a facet has the sign of the determinant of
its vertices (`tupleSign`). For every function `F` of the ridges, the signed sum over the facets of
the alternating sums of `F` over their ridges is the signed sum of `F` over the ridges in the
boundary of the simplex (`sum_increasingFacets_eq_sum_boundaryRidges`), since the two facets on an
interior ridge lie on opposite sides of it.

The map `rʲ` (`facetMove j`) takes the facet `v₀ = 0` of the simplex to the facet `vⱼ = 0` and
preserves the order of the vertices. The triangulation is *nice* (F. Meunier and S. Zerbib,
arXiv:1804.00449) if the images of the simplices in the facet `v₀ = 0` under these maps are
simplices of `T` (`IsNiceTriangulation`). If in addition `F` is compatible with the maps `rʲ`, then
the `n` facets of the simplex have the same contribution, and the sum is a multiple of `n`
(`sum_increasingFacets_eq_mul`).
-/

@[expose] public section

noncomputable section

open Set Finset Matrix Geometry

namespace TopComb.FairDivision.SymmetricSperner

/-! ### Increasing orderings -/

section Increasing

variable {n k : ℕ}

/-- The tuple of points is increasing for the lexicographic order. -/
def IsIncreasing (w : Fin k → Fin n → ℝ) : Prop := StrictMono fun i => toLex (w i)

theorem IsIncreasing.injective {w : Fin k → Fin n → ℝ} (hw : IsIncreasing w) :
    Function.Injective w := fun _ _ h => StrictMono.injective hw (congrArg toLex h)

theorem IsIncreasing.comp {l : ℕ} {w : Fin k → Fin n → ℝ} (hw : IsIncreasing w)
    {f : Fin l → Fin k} (hf : StrictMono f) : IsIncreasing (w ∘ f) :=
  fun _ _ h => hw (hf h)

theorem exists_isIncreasing_comp {w : Fin k → Fin n → ℝ} (hw : Function.Injective w) :
    ∃ σ : Equiv.Perm (Fin k), IsIncreasing (w ∘ σ) :=
  ⟨Tuple.sort fun i => toLex (w i),
    (Tuple.monotone_sort fun i => toLex (w i)).strictMono_of_injective
      fun _ _ h => (Tuple.sort _).injective (hw (toLex.injective h))⟩

theorem IsIncreasing.eq_of_image_eq {w u : Fin k → Fin n → ℝ} (hw : IsIncreasing w)
    (hu : IsIncreasing u) (h : Finset.univ.image w = Finset.univ.image u) : w = u := by
  have h1 : Set.range w = Set.range u := by
    have := congrArg (fun s : Finset (Fin n → ℝ) => (s : Set (Fin n → ℝ))) h
    simpa using this
  have h2 : Set.range (fun i => toLex (w i)) = Set.range (fun i => toLex (u i)) := by
    have := congrArg (toLex '' ·) h1
    simpa only [← Set.range_comp, Function.comp_def] using this
  have h3 := (StrictMono.range_inj_of_wellFoundedLT hw hu).1 h2
  exact funext fun i => toLex.injective (congrFun h3 i)

end Increasing

/-! ### The symmetries of the boundary -/

section Move

variable {n : ℕ}

/-- The map `rʲ`, `rʲ(v) = ∑ᵢ vᵢ e_{ρʲ(i)}`, where `ρʲ` maps `0` to `j` and maps the other indices
increasingly to the indices different from `j`. It maps the facet `v₀ = 0` of the simplex to the
facet `vⱼ = 0`. -/
def facetMove (j : Fin (n + 1)) (v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := v ∘ j.cycleRange

theorem facetMove_self (j : Fin (n + 1)) (v : Fin (n + 1) → ℝ) : facetMove j v j = v 0 := by
  simp [facetMove]

theorem facetMove_succAbove (j : Fin (n + 1)) (v : Fin (n + 1) → ℝ) (i : Fin n) :
    facetMove j v (j.succAbove i) = v i.succ := by
  simp [facetMove]

theorem facetMove_single (j i : Fin (n + 1)) :
    facetMove j (Pi.single i 1) = Pi.single (j.cycleRange.symm i) 1 := by
  ext k
  simp [facetMove, Pi.single_apply, Equiv.eq_symm_apply]

theorem facetMove_injective (j : Fin (n + 1)) : Function.Injective (facetMove j) :=
  j.cycleRange.surjective.injective_comp_right

theorem toLex_facetMove_lt {v w : Fin (n + 1) → ℝ} (hv : v 0 = 0) (hw : w 0 = 0)
    (h : toLex v < toLex w) (j : Fin (n + 1)) :
    toLex (facetMove j v) < toLex (facetMove j w) := by
  obtain ⟨i, h1, h2⟩ := h
  simp only [Pi.toLex_apply] at h1 h2
  obtain ⟨i, rfl⟩ : ∃ i', i = Fin.succ i' := by
    refine (Fin.exists_succ_eq.2 fun h0 => ?_).imp fun _ => Eq.symm
    rw [h0, hv, hw] at h2
    exact lt_irrefl _ h2
  refine ⟨j.succAbove i, fun k hk => ?_, ?_⟩
  · simp only [Pi.toLex_apply]
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k, rfl⟩
    · rw [facetMove_self, facetMove_self, hv, hw]
    · rw [facetMove_succAbove, facetMove_succAbove]
      exact h1 _ (Fin.succ_lt_succ_iff.2 ((Fin.strictMono_succAbove j).lt_iff_lt.1 hk))
  · simp only [Pi.toLex_apply]
    rwa [facetMove_succAbove, facetMove_succAbove]

theorem IsIncreasing.facetMove {k : ℕ} {r : Fin k → Fin (n + 1) → ℝ} (hr : IsIncreasing r)
    (h0 : ∀ i, r i 0 = 0) (j : Fin (n + 1)) :
    IsIncreasing fun i => SymmetricSperner.facetMove j (r i) :=
  fun _ _ h => toLex_facetMove_lt (h0 _) (h0 _) (hr h) j

end Move

/-! ### The boundary formula -/

section Boundary

variable {n : ℕ} {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)} {R : Type*} [CommRing R]

/-- The sign of the determinant of a tuple of points, as an integer. -/
def tupleSign (w : Fin (n + 1) → Fin (n + 1) → ℝ) : ℤ := SignType.sign (Matrix.of w).det

theorem tupleSign_cast (w : Fin (n + 1) → Fin (n + 1) → ℝ) : (tupleSign w : ℝ) = orientation w := by
  unfold tupleSign orientation
  rcases SignType.sign (Matrix.of w).det with _ | _ | _ <;> simp

theorem tupleSign_comp_perm (w : Fin (n + 1) → Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) :
    tupleSign (w ∘ σ) = Equiv.Perm.sign σ * tupleSign w := by
  have h : ((tupleSign (w ∘ σ) : ℤ) : ℝ) = ((Equiv.Perm.sign σ * tupleSign w : ℤ) : ℝ) := by
    rw [tupleSign_cast, orientation_comp_perm, Int.cast_mul, tupleSign_cast]
  exact_mod_cast h

theorem tupleSign_eq_of_mul_pos {w u : Fin (n + 1) → Fin (n + 1) → ℝ} {t : ℝ} (ht : 0 < t)
    (h : (Matrix.of w).det = t * (Matrix.of u).det) : tupleSign w = tupleSign u := by
  unfold tupleSign
  rw [h, sign_mul, sign_pos ht, one_mul]

open Classical in
/-- The facets of the triangulation, with the vertices in increasing order. -/
def increasingFacets (T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)) (hfin : T.faces.Finite) :
    Finset (Fin (n + 1) → Fin (n + 1) → ℝ) :=
  (facetOrderingsFinset T hfin).filter IsIncreasing

theorem mem_increasingFacets {hfin : T.faces.Finite} {w : Fin (n + 1) → Fin (n + 1) → ℝ} :
    w ∈ increasingFacets T hfin ↔ w ∈ facetOrderings T ∧ IsIncreasing w := by
  classical
  rw [increasingFacets, Finset.mem_filter, mem_facetOrderingsFinset]
  rfl

theorem comp_perm_mem_facetOrderings {w : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hw : w ∈ facetOrderings T) (σ : Equiv.Perm (Fin (n + 1))) : w ∘ σ ∈ facetOrderings T :=
  ⟨hw.1.comp σ.injective, by rw [image_comp_perm]; exact hw.2⟩

/-- The sum over all orderings of the facets is `(n + 1)!` times the sum over the increasing
orderings, for a function that does not depend on the ordering. -/
theorem sum_facetOrderings_eq (hfin : T.faces.Finite)
    (F : (Fin (n + 1) → Fin (n + 1) → ℝ) → R)
    (hF : ∀ w (σ : Equiv.Perm (Fin (n + 1))), F (w ∘ σ) = F w) :
    ∑ w ∈ facetOrderingsFinset T hfin, F w =
      (n + 1).factorial * ∑ w ∈ increasingFacets T hfin, F w := by
  classical
  have h : ∑ p ∈ increasingFacets T hfin ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))),
      F p.1 = ∑ w ∈ facetOrderingsFinset T hfin, F w := by
    refine Finset.sum_bij (fun p _ => p.1 ∘ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      exact mem_facetOrderingsFinset.2 (comp_perm_mem_facetOrderings
        (mem_increasingFacets.1 (Finset.mem_product.1 hp).1).1 _)
    · rintro ⟨w, σ⟩ hw ⟨u, τ⟩ hu h
      have hw' := (mem_increasingFacets.1 (Finset.mem_product.1 hw).1).2
      have hu' := (mem_increasingFacets.1 (Finset.mem_product.1 hu).1).2
      simp only at h
      have h1 : w = u := hw'.eq_of_image_eq hu' (by
        rw [← image_comp_perm w σ, h, image_comp_perm])
      subst h1
      exact Prod.ext rfl (Equiv.ext fun i => hw'.injective (congrFun h i))
    · intro w hw
      have hw' := mem_facetOrderingsFinset.1 hw
      obtain ⟨σ, hσ⟩ := exists_isIncreasing_comp hw'.1
      refine ⟨(w ∘ σ, σ⁻¹), Finset.mem_product.2 ⟨mem_increasingFacets.2
        ⟨comp_perm_mem_facetOrderings hw' σ, hσ⟩, Finset.mem_univ _⟩, ?_⟩
      ext i
      simp
    · intro p _
      exact (hF p.1 p.2).symm
  rw [← h, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [Fintype.card_perm]

end Boundary

section Ridges

variable {n : ℕ} {T : SimplicialComplex ℝ (Fin (n + 2) → ℝ)} {R : Type*} [CommRing R]

theorem comp_cycleRange_symm {β : Type*} (w : Fin (n + 2) → β) (i : Fin (n + 2)) :
    w ∘ i.cycleRange.symm = Fin.cons (w i) (w ∘ i.succAbove) := by
  ext1 k
  refine Fin.cases ?_ (fun k => ?_) k <;> simp

/-- The sum of the boundaries of the facets as a sum over the pairs of a facet and a ridge. -/
theorem sum_increasingFacets_eq (hfin : T.faces.Finite)
    (F : (Fin (n + 1) → Fin (n + 2) → ℝ) → R) [DecidablePred fun w : Fin (n + 2) →
      Fin (n + 2) → ℝ => IsIncreasing (Fin.tail w)] :
    ∑ w ∈ increasingFacets T hfin,
        (tupleSign w : R) * ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * F (w ∘ i.succAbove) =
      ∑ u ∈ (facetOrderingsFinset T hfin).filter fun u => IsIncreasing (Fin.tail u),
        (tupleSign u : R) * F (Fin.tail u) := by
  classical
  simp only [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => p.1 ∘ p.2.cycleRange.symm) ?_ ?_ ?_ ?_
  · rintro ⟨w, i⟩ hp
    have hw := mem_increasingFacets.1 (Finset.mem_product.1 hp).1
    refine Finset.mem_filter.2
      ⟨mem_facetOrderingsFinset.2 (comp_perm_mem_facetOrderings hw.1 _), ?_⟩
    simp only [comp_cycleRange_symm, Fin.tail_cons]
    exact hw.2.comp (Fin.strictMono_succAbove i)
  · rintro ⟨w, i⟩ hw ⟨u, j⟩ hu h
    have hw' := (mem_increasingFacets.1 (Finset.mem_product.1 hw).1).2
    have hu' := (mem_increasingFacets.1 (Finset.mem_product.1 hu).1).2
    simp only at h
    have h1 : w = u := hw'.eq_of_image_eq hu' (by
      rw [← image_comp_perm w i.cycleRange.symm, h, image_comp_perm])
    subst h1
    refine Prod.ext rfl (hw'.injective ?_)
    simpa using congrFun h 0
  · intro u hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
    have hu' := mem_facetOrderingsFinset.1 hu1
    obtain ⟨σ, hσ⟩ := exists_isIncreasing_comp hu'.1
    refine ⟨(u ∘ σ, σ.symm 0), Finset.mem_product.2 ⟨mem_increasingFacets.2
      ⟨comp_perm_mem_facetOrderings hu' σ, hσ⟩, Finset.mem_univ _⟩, ?_⟩
    simp only [comp_cycleRange_symm, Function.comp_apply, Equiv.apply_symm_apply]
    refine Eq.trans (congrArg _ ?_) (Fin.cons_self_tail u)
    refine (hσ.comp (Fin.strictMono_succAbove _)).eq_of_image_eq hu2 ?_
    have h1 : Finset.univ.image ((u ∘ σ) ∘ (σ.symm 0).succAbove) =
        (Finset.univ.image u).erase (u 0) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, Function.comp_apply]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨fun h => ?_, _, rfl⟩
        exact Fin.succAbove_ne _ k (σ.injective ((hu'.1 h).trans (σ.apply_symm_apply 0).symm))
      · rintro ⟨hv, k, rfl⟩
        obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (x := σ.symm k) (y := σ.symm 0) fun h =>
          hv (by rw [σ.symm.injective h])
        exact ⟨l, by rw [hl, Equiv.apply_symm_apply]⟩
    have h2 : Finset.univ.image (Fin.tail u) = (Finset.univ.image u).erase (u 0) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, Fin.tail]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨fun h => Fin.succ_ne_zero k (hu'.1 h), _, rfl⟩
      · rintro ⟨hv, k, rfl⟩
        obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 fun h : k = 0 => hv (by rw [h])
        exact ⟨l, rfl⟩
    rw [h1, h2]
  · rintro ⟨w, i⟩ _
    rw [tupleSign_comp_perm, comp_cycleRange_symm, Fin.tail_cons, Equiv.Perm.sign_symm,
      Fin.sign_cycleRange]
    push_cast
    ring

/-- The contributions of the interior ridges cancel. -/
theorem sum_tail_eq_sum_boundary (hfin : T.faces.Finite) (hspace : T.space = simplex (Fin (n + 2)))
    (F : (Fin (n + 1) → Fin (n + 2) → ℝ) → R) (Q : (Fin (n + 1) → Fin (n + 2) → ℝ) → Prop)
    [DecidablePred fun u : Fin (n + 2) → Fin (n + 2) → ℝ => Q (Fin.tail u)]
    [DecidablePred fun u : Fin (n + 2) → Fin (n + 2) → ℝ =>
      ∃ a, ∀ k : Fin (n + 1), u k.succ a = 0] :
    ∑ u ∈ (facetOrderingsFinset T hfin).filter fun u => Q (Fin.tail u),
        (tupleSign u : R) * F (Fin.tail u) =
      ∑ u ∈ ((facetOrderingsFinset T hfin).filter fun u => Q (Fin.tail u)).filter
        fun u => ∃ a, ∀ k : Fin (n + 1), u k.succ a = 0, (tupleSign u : R) * F (Fin.tail u) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not ((facetOrderingsFinset T hfin).filter _)
    (fun u => ∃ a, ∀ k : Fin (n + 1), u k.succ a = 0), add_eq_left]
  have hself : ∀ u ∈ facetOrderingsFinset T hfin,
      (Fin.cons (u 0) (Fin.tail u) : Fin (n + 2) → Fin (n + 2) → ℝ) ∈ facetOrderings T := by
    intro u hu
    rw [Fin.cons_self_tail]
    exact mem_facetOrderingsFinset.1 hu
  have hP : ∀ u ∈ ((facetOrderingsFinset T hfin).filter fun u => Q (Fin.tail u)).filter
      (fun u => ¬ ∃ a, ∀ k : Fin (n + 1), u k.succ a = 0),
      ∃ y, y ≠ u 0 ∧ (Fin.cons y (Fin.tail u) : Fin (n + 2) → Fin (n + 2) → ℝ) ∈
        facetOrderings T := by
    intro u hu
    obtain ⟨hu, hB⟩ := Finset.mem_filter.1 hu
    have huW := (Finset.mem_filter.1 hu).1
    by_contra! hno
    obtain ⟨c, hc⟩ := exists_coord_eq_zero_of_isBoundaryRidge hfin hspace
      (isBoundaryRidge_of_unique (hself u huW) fun y hy => by
        by_contra hne
        exact hno y hne hy)
    exact hB ⟨c, fun k => hc _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩
  choose! f hf1 hf2 using hP
  have hmem : ∀ u ∈ ((facetOrderingsFinset T hfin).filter fun u => Q (Fin.tail u)).filter
      (fun u => ¬ ∃ a, ∀ k : Fin (n + 1), u k.succ a = 0),
      (Fin.cons (f u) (Fin.tail u) : Fin (n + 2) → Fin (n + 2) → ℝ) ∈
      ((facetOrderingsFinset T hfin).filter fun u => Q (Fin.tail u)).filter
      (fun u => ¬ ∃ a, ∀ k : Fin (n + 1), u k.succ a = 0) := by
    intro u hu
    obtain ⟨hu', hB⟩ := Finset.mem_filter.1 hu
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_facetOrderingsFinset.2 (hf2 u hu), ?_⟩, ?_⟩
    · rw [Fin.tail_cons]
      exact (Finset.mem_filter.1 hu').2
    · simpa only [Fin.cons_succ, Fin.tail] using hB
  refine Finset.sum_involution (fun u _ => Fin.cons (f u) (Fin.tail u)) ?_ ?_ hmem ?_
  · intro u hu
    have huW := (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).1
    have hneg := det_cons_mul_det_cons_neg hspace (hf1 u hu).symm (hself u huW) (hf2 u hu)
    have h : tupleSign u + tupleSign (Fin.cons (f u) (Fin.tail u)) = 0 := by
      have h1 := sign_add_sign_of_mul_neg hneg
      rw [Fin.cons_self_tail] at h1
      have h2 := tupleSign_cast u
      have h3 := tupleSign_cast (Fin.cons (f u) (Fin.tail u))
      unfold orientation at h2 h3
      rw [← h2, ← h3] at h1
      exact_mod_cast h1
    have h' := congrArg (Int.cast : ℤ → R) h
    push_cast at h'
    rw [Fin.tail_cons, ← add_mul, h', zero_mul]
  · intro u hu _ heq
    have := congrFun heq 0
    rw [Fin.cons_zero] at this
    exact hf1 u hu this
  · intro u hu
    have huW := (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).1
    have h1 := hf1 _ (hmem u hu)
    have h2 := hf2 _ (hmem u hu)
    simp only [Fin.tail_cons, Fin.cons_zero] at h1 h2 ⊢
    rw [← eq_of_three_apexes hspace (hself u huW) (hf2 u hu) h2 (hf1 u hu).symm h1.symm,
      Fin.cons_self_tail]

/-- The boundary ridges in the facet `vₐ = 0` of the simplex, with the vertices in increasing
order. -/
def boundaryRidges (T : SimplicialComplex ℝ (Fin (n + 2) → ℝ)) (hfin : T.faces.Finite)
    (a : Fin (n + 2)) : Finset (Fin (n + 1) → Fin (n + 2) → ℝ) := by
  classical
  exact ((facetOrderingsFinset T hfin).filter fun u : Fin (n + 2) → Fin (n + 2) → ℝ =>
    IsIncreasing (Fin.tail u) ∧ ∀ k : Fin (n + 1), u k.succ a = 0).image Fin.tail

theorem mem_boundaryRidges {hfin : T.faces.Finite} (hspace : T.space = simplex (Fin (n + 2)))
    {a : Fin (n + 2)} {r : Fin (n + 1) → Fin (n + 2) → ℝ} :
    r ∈ boundaryRidges T hfin a ↔
      IsIncreasing r ∧ Finset.univ.image r ∈ T.faces ∧ ∀ k, r k a = 0 := by
  classical
  rw [boundaryRidges, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hu, h1, h2⟩ := Finset.mem_filter.1 hu
    refine ⟨h1, (ridge_mem_faces (x := u 0) ?_).1, h2⟩
    rw [Fin.cons_self_tail]
    exact mem_facetOrderingsFinset.1 hu
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨s, hs, hrs, -, hcard⟩ := exists_face_card_eq_of_supportedIn hfin hspace Finset.univ h2
      fun v _ i hi => absurd (Finset.mem_univ i) hi
    have hr : (Finset.univ.image r).card = n + 1 := by
      rw [Finset.card_image_of_injective _ h1.injective, Finset.card_univ, Fintype.card_fin]
    obtain ⟨x, hx, rfl⟩ := exists_apex hrs (by rw [hcard, hr]; simp)
    refine ⟨Fin.cons x r, Finset.mem_filter.2 ⟨mem_facetOrderingsFinset.2
      (cons_mem_facetOrderings.2 ⟨hx, h1.injective, hs⟩), ?_, fun k => ?_⟩, Fin.tail_cons _ _⟩
    · rwa [Fin.tail_cons]
    · rw [Fin.cons_succ]
      exact h3 k

theorem det_cons_eq_mul {a : Fin (n + 2)} {r : Fin (n + 1) → Fin (n + 2) → ℝ}
    (hr : ∀ k, r k a = 0) (x : Fin (n + 2) → ℝ) :
    (Matrix.of (Fin.cons x r : Fin (n + 2) → Fin (n + 2) → ℝ)).det =
      x a * (Matrix.of (Fin.cons (Pi.single a 1) r : Fin (n + 2) → Fin (n + 2) → ℝ)).det := by
  rw [← firstRowDet_apply, ← firstRowDet_apply, ← smul_eq_mul, ← map_smul, ← sub_eq_zero,
    ← map_sub, firstRowDet_apply]
  refine Matrix.det_eq_zero_of_column_eq_zero a fun k => ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simpa using hr k

/-- The sign of a facet on a boundary ridge is determined by the ridge. -/
theorem tupleSign_eq_of_boundary (hspace : T.space = simplex (Fin (n + 2))) {a : Fin (n + 2)}
    {u : Fin (n + 2) → Fin (n + 2) → ℝ} (hu : u ∈ facetOrderings T)
    (ha : ∀ k : Fin (n + 1), u k.succ a = 0) :
    0 < u 0 a ∧ tupleSign u = tupleSign (Fin.cons (Pi.single a 1) (Fin.tail u)) := by
  have h := det_cons_eq_mul (r := Fin.tail u) ha (u 0)
  rw [Fin.cons_self_tail] at h
  have h0 := det_ne_zero_of_mem_facetOrderings hspace hu
  have hpos : 0 < u 0 a := by
    refine lt_of_le_of_ne ((mem_stdSimplex_of_mem_face hspace hu.2
      (Finset.mem_image_of_mem u (Finset.mem_univ 0))).1 a) fun h1 => h0 ?_
    rw [h, ← h1, zero_mul]
  exact ⟨hpos, tupleSign_eq_of_mul_pos hpos h⟩

theorem sum_boundary_eq (hfin : T.faces.Finite) (hspace : T.space = simplex (Fin (n + 2)))
    (F : (Fin (n + 1) → Fin (n + 2) → ℝ) → R) (a : Fin (n + 2))
    [DecidablePred fun u : Fin (n + 2) → Fin (n + 2) → ℝ =>
      IsIncreasing (Fin.tail u) ∧ ∀ k : Fin (n + 1), u k.succ a = 0] :
    ∑ u ∈ (facetOrderingsFinset T hfin).filter fun u : Fin (n + 2) → Fin (n + 2) → ℝ =>
        IsIncreasing (Fin.tail u) ∧ ∀ k : Fin (n + 1), u k.succ a = 0,
        (tupleSign u : R) * F (Fin.tail u) =
      ∑ r ∈ boundaryRidges T hfin a, (tupleSign (Fin.cons (Pi.single a 1) r) : R) * F r := by
  classical
  refine Finset.sum_bij (fun u _ => Fin.tail u) (fun u hu => ?_) (fun u hu w hw h => ?_)
    (fun r hr => ?_) fun u hu => ?_
  · unfold boundaryRidges
    refine Finset.mem_image_of_mem _ ?_
    convert hu
  · obtain ⟨hu1, -, hu2⟩ := Finset.mem_filter.1 hu
    obtain ⟨hw1, -, hw2⟩ := Finset.mem_filter.1 hw
    have hu3 := mem_facetOrderingsFinset.1 hu1
    have hw3 := mem_facetOrderingsFinset.1 hw1
    have hu4 := (tupleSign_eq_of_boundary hspace hu3 hu2).1
    have hw4 := (tupleSign_eq_of_boundary hspace hw3 hw2).1
    have h0 : u 0 = w 0 := by
      by_contra hne
      have h1 := det_cons_mul_det_cons_neg (T := T) (r := Fin.tail u) hspace hne
        (by rw [Fin.cons_self_tail]; exact hu3) (by rw [h, Fin.cons_self_tail]; exact hw3)
      rw [det_cons_eq_mul (r := Fin.tail u) hu2 (u 0),
        det_cons_eq_mul (r := Fin.tail u) hu2 (w 0)] at h1
      nlinarith [mul_pos hu4 hw4, mul_self_nonneg (Matrix.of (Fin.cons (Pi.single a 1)
        (Fin.tail u) : Fin (n + 2) → Fin (n + 2) → ℝ)).det]
    rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail w, h0, h]
  · unfold boundaryRidges at hr
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hr
    refine ⟨u, ?_, rfl⟩
    convert hu
  · obtain ⟨hu1, -, hu2⟩ := Finset.mem_filter.1 hu
    rw [(tupleSign_eq_of_boundary hspace (mem_facetOrderingsFinset.1 hu1) hu2).2]

/-- **The boundary formula.** The signed sum over the facets of the alternating sums over their
ridges is the signed sum over the ridges in the boundary of the simplex. -/
theorem sum_increasingFacets_eq_sum_boundaryRidges (hfin : T.faces.Finite)
    (hspace : T.space = simplex (Fin (n + 2))) (F : (Fin (n + 1) → Fin (n + 2) → ℝ) → R) :
    ∑ w ∈ increasingFacets T hfin,
        (tupleSign w : R) * ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * F (w ∘ i.succAbove) =
      ∑ a, ∑ r ∈ boundaryRidges T hfin a,
        (tupleSign (Fin.cons (Pi.single a 1) r) : R) * F r := by
  classical
  rw [sum_increasingFacets_eq hfin F, sum_tail_eq_sum_boundary hfin hspace F IsIncreasing]
  simp only [← sum_boundary_eq hfin hspace F]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := mem_facetOrderingsFinset.1 hu
  by_cases hinc : IsIncreasing (Fin.tail u)
  swap
  · simp [hinc]
  simp only [hinc, true_and, ite_true]
  by_cases h : ∃ a, ∀ k : Fin (n + 1), u k.succ a = 0
  · rw [ite_eq_left h]
    obtain ⟨a, ha⟩ := h
    rw [Finset.sum_eq_single a, ite_eq_left ha]
    · intro b _ hb
      refine ite_eq_right fun hb' => ?_
      -- a ridge does not lie in two facets of the simplex
      have h1 := ridge_mem_faces (T := T) (x := u 0) (r := Fin.tail u)
        (by rw [Fin.cons_self_tail]; exact hu')
      have h2 := card_le_of_supportedIn hspace h1.1 (I := (Finset.univ.erase a).erase b)
        fun v hv i hi => by
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
          have : i = a ∨ i = b := by
            by_contra! h3
            exact hi (by simp [h3.1, h3.2])
          rcases this with rfl | rfl
          · exact ha k
          · exact hb' k
      rw [h1.2, Finset.card_erase_of_mem (by simp [hb]), Finset.card_erase_of_mem (by simp),
        Finset.card_univ, Fintype.card_fin] at h2
      omega
    · exact fun h => absurd (Finset.mem_univ a) h
  · rw [ite_eq_right h, Finset.sum_eq_zero fun a _ => ite_eq_right fun ha => h ⟨a, ha⟩]

end Ridges

/-! ### Symmetric triangulations -/

section Symmetric

variable {n : ℕ}

/-- A triangulation of the simplex is *nice* if the images under the maps `rʲ` (`facetMove`) of the
simplices in the facet `v₀ = 0` are simplices of the triangulation. -/
def IsNiceTriangulation (T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)) : Prop :=
  ∀ σ ∈ T.faces, (∀ v ∈ σ, v 0 = 0) → ∀ j : Fin (n + 1), σ.image (facetMove j) ∈ T.faces

/-- A labeling of the vertices with subsets of the index set is *nice* if `Λ(rʲ(v)) = ρʲ(Λ(v))` for
all vertices `v` in the facet `v₀ = 0`. -/
def IsNiceLabeling (T : SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (Λ : (Fin (n + 1) → ℝ) → Finset (Fin (n + 1))) : Prop :=
  ∀ v ∈ T.vertices, v 0 = 0 → ∀ j : Fin (n + 1),
    Λ (facetMove j v) = (Λ v).image j.cycleRange.symm

/-- Every simplex of a nice triangulation in the facet `vⱼ = 0` is the image of a simplex in the
facet `v₀ = 0`. -/
theorem IsNiceTriangulation.exists_image_eq {T : SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
    (hT : IsNiceTriangulation T) (hspace : T.space = simplex (Fin (n + 1))) {j : Fin (n + 1)}
    {ρ : Finset (Fin (n + 1) → ℝ)} (hρ : ρ ∈ T.faces) (h0 : ∀ v ∈ ρ, v j = 0) :
    ∃ σ ∈ T.faces, (∀ v ∈ σ, v 0 = 0) ∧ σ.image (facetMove j) = ρ := by
  classical
  have hne := T.nonempty_of_mem_faces hρ
  have hc : (0 : ℝ) < ρ.card := by exact_mod_cast hne.card_pos
  let L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ j.cycleRange
  have hL : ∀ v, L v = facetMove j v := fun v => rfl
  -- the barycenter of `ρ` and its preimage
  set x := ∑ v ∈ ρ, (ρ.card : ℝ)⁻¹ • v with hx
  have hw1 : ∑ v ∈ ρ, (ρ.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have hxρ : x ∈ convexHull ℝ (ρ : Set (Fin (n + 1) → ℝ)) :=
    (convex_convexHull ℝ _).sum_mem (fun _ _ => (inv_pos.2 hc).le) hw1
      fun v hv => subset_convexHull ℝ _ hv
  have hxs : x ∈ simplex (Fin (n + 1)) := hspace ▸ T.convexHull_subset_space hρ hxρ
  have hxj : x j = 0 := by
    rw [hx, Finset.sum_apply]
    exact Finset.sum_eq_zero fun v hv => by simp [h0 v hv]
  have hy : L (L.symm x) = x := L.apply_symm_apply x
  have hy' : ∀ i, L.symm x (j.cycleRange i) = x i := fun i => congrFun hy i
  have hys : L.symm x ∈ T.space := by
    rw [hspace]
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := j.cycleRange.surjective i
      rw [hy']
      exact hxs.1 i
    · rw [← Equiv.sum_comp j.cycleRange]
      simp only [hy']
      exact hxs.2
  have hy0 : L.symm x 0 = 0 := by
    have := hy' j
    rwa [Fin.cycleRange_self, hxj] at this
  obtain ⟨t, ht, hyt⟩ := T.mem_space_iff.1 hys
  have hyt' := mem_convexHull_filter_supportedIn
    (fun v hv => (mem_stdSimplex_of_mem_face hspace ht hv).1) hyt (Finset.univ.erase 0)
    (fun i hi => by
      obtain rfl : i = 0 := by simpa using hi
      exact hy0)
  set t' := t.filter fun v => ∀ i ∉ Finset.univ.erase (0 : Fin (n + 1)), v i = 0 with ht'
  have ht'T : t' ∈ T.faces := T.down_closed ht (Finset.filter_subset _ _)
    (by simpa using convexHull_nonempty_iff.1 ⟨_, hyt'⟩)
  have ht'0 : ∀ v ∈ t', v 0 = 0 := fun v hv => (Finset.mem_filter.1 hv).2 0 (by simp)
  have himg := hT t' ht'T ht'0 j
  have hxt : x ∈ convexHull ℝ ((t'.image (facetMove j) : Finset _) : Set (Fin (n + 1) → ℝ)) := by
    rw [Finset.coe_image, ← hy]
    have := Set.mem_image_of_mem L hyt'
    rwa [← LinearEquiv.coe_coe, LinearMap.image_convexHull] at this
  have hsub : ρ ⊆ t'.image (facetMove j) :=
    subset_of_pos_weights hρ himg (fun _ _ => inv_pos.2 hc) hw1 hxt
  refine ⟨t'.filter fun v => facetMove j v ∈ ρ, T.down_closed ht'T (Finset.filter_subset _ _) ?_,
    fun v hv => ht'0 v (Finset.mem_filter.1 hv).1, ?_⟩
  · obtain ⟨v, hv⟩ := hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hsub hv)
    exact ⟨u, Finset.mem_filter.2 ⟨hu, hv⟩⟩
  · ext v
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨-, h⟩, rfl⟩
      exact h
    · intro hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hsub hv)
      exact ⟨u, ⟨hu, hv⟩, rfl⟩

end Symmetric

section SymmetricSum

variable {n : ℕ} {T : SimplicialComplex ℝ (Fin (n + 2) → ℝ)} {R : Type*} [CommRing R]

theorem tupleSign_cons_facetMove (r : Fin (n + 1) → Fin (n + 2) → ℝ) (a : Fin (n + 2)) :
    tupleSign (Fin.cons (Pi.single a 1) fun k => facetMove a (r k)) =
      (-1) ^ (a : ℕ) * tupleSign (Fin.cons (Pi.single 0 1) r) := by
  have h : (Matrix.of (Fin.cons (Pi.single a 1) fun k => facetMove a (r k) :
      Fin (n + 2) → Fin (n + 2) → ℝ)) =
      (Matrix.of (Fin.cons (Pi.single 0 1) r : Fin (n + 2) → Fin (n + 2) → ℝ)).submatrix id
        a.cycleRange := by
    ext k i
    refine Fin.cases ?_ (fun k => ?_) k
    · have := congrFun (facetMove_single a 0) i
      rw [Fin.cycleRange_symm_zero] at this
      simpa [facetMove] using this.symm
    · simp [facetMove]
  unfold tupleSign
  rw [h, Matrix.det_permute', Fin.sign_cycleRange]
  rcases neg_one_pow_eq_or ℤ (a : ℕ) with h1 | h1 <;>
    rcases neg_one_pow_eq_or ℤˣ (a : ℕ) with h2 | h2
  · simp [h1, h2]
  · have := congrArg (Units.val : ℤˣ → ℤ) h2
    simp [h1] at this
  · have := congrArg (Units.val : ℤˣ → ℤ) h2
    simp [h1] at this
  · simp [h1, h2, Left.sign_neg]

/-- **The boundary formula for nice triangulations.** If the function `F` of the ridges is
compatible with the maps `rʲ`, all facets of the simplex have the same contribution. -/
theorem sum_increasingFacets_eq_mul (hfin : T.faces.Finite)
    (hspace : T.space = simplex (Fin (n + 2))) (hT : IsNiceTriangulation T)
    (F : (Fin (n + 1) → Fin (n + 2) → ℝ) → R)
    (hF : ∀ r ∈ boundaryRidges T hfin 0, ∀ a : Fin (n + 2),
      F (fun k => facetMove a (r k)) = (-1) ^ (a : ℕ) * F r) :
    ∑ w ∈ increasingFacets T hfin,
        (tupleSign w : R) * ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * F (w ∘ i.succAbove) =
      (n + 2 : ℕ) * ∑ r ∈ boundaryRidges T hfin 0,
        (tupleSign (Fin.cons (Pi.single 0 1) r) : R) * F r := by
  classical
  rw [sum_increasingFacets_eq_sum_boundaryRidges hfin hspace F]
  have h : ∀ a : Fin (n + 2), ∑ r ∈ boundaryRidges T hfin a,
      (tupleSign (Fin.cons (Pi.single a 1) r) : R) * F r = ∑ r ∈ boundaryRidges T hfin 0,
        (tupleSign (Fin.cons (Pi.single 0 1) r) : R) * F r := by
    intro a
    symm
    refine Finset.sum_bij (fun r _ k => facetMove a (r k)) (fun r hr => ?_) (fun r _ s _ h => ?_)
      (fun r hr => ?_) fun r hr => ?_
    · obtain ⟨h1, h2, h3⟩ := (mem_boundaryRidges hspace).1 hr
      refine (mem_boundaryRidges hspace).2 ⟨h1.facetMove h3 a, ?_, fun k => ?_⟩
      · have := hT _ h2 (fun v hv => by
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
          exact h3 k) a
        rwa [Finset.image_image] at this
      · rw [facetMove_self]
        exact h3 k
    · exact funext fun k => facetMove_injective a (congrFun h k)
    · obtain ⟨h1, h2, h3⟩ := (mem_boundaryRidges hspace).1 hr
      obtain ⟨σ, hσ, hσ0, hσr⟩ := hT.exists_image_eq hspace h2 (j := a) fun v hv => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
        exact h3 k
      have hex : ∀ k, ∃ v ∈ σ, facetMove a v = r k := fun k =>
        Finset.mem_image.1 (hσr ▸ Finset.mem_image_of_mem r (Finset.mem_univ k))
      choose s hs hsr using hex
      have hs0 : ∀ k, s k 0 = 0 := fun k => hσ0 _ (hs k)
      have hsinj : Function.Injective s := fun k l h => h1.injective (by rw [← hsr, ← hsr, h])
      refine ⟨s, (mem_boundaryRidges hspace).2 ⟨fun k l hkl => ?_, ?_, hs0⟩, funext hsr⟩
      · rcases lt_trichotomy (toLex (s k)) (toLex (s l)) with h | h | h
        · exact h
        · exact absurd (hsinj (toLex.injective h)) hkl.ne
        · have h4 := toLex_facetMove_lt (hs0 l) (hs0 k) h a
          rw [hsr, hsr] at h4
          exact absurd (h1 hkl) h4.not_gt
      · refine T.down_closed hσ (fun v hv => ?_) (Finset.univ_nonempty.image s)
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
        exact hs k
    · rw [hF r hr a, tupleSign_cons_facetMove]
      have h1 : ((-1 : R) ^ (a : ℕ)) * (-1) ^ (a : ℕ) = 1 := by
        rw [← mul_pow]
        simp
      push_cast
      linear_combination -(tupleSign (Fin.cons (Pi.single 0 1) r) : R) * F r * h1
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end SymmetricSum

end TopComb.FairDivision.SymmetricSperner
