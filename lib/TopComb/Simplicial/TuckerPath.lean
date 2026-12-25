module

public import TopComb.Combinatorics.FacetLabels
public import TopComb.Combinatorics.ForcedPath
public import TopComb.Simplicial.TriangulatedSimplex

/-!
# A constructive proof of Tucker's lemma

R. M. Freund and M. J. Todd, *A constructive proof of Tucker's combinatorial lemma*, J. Combin.
Theory Ser. A 30 (1981), 321–325, find a complementary edge by following a path of simplices. Here
the path is constructed for a finite geometric triangulation `K` of the crosspolytope
`{x ∈ ℝⁿ | ∑ |xᵢ| ≤ 1}` whose simplices lie in the closed orthants and which is antipodally
symmetric on the boundary. The vertices carry labels `±1, …, ±n`, that is, elements `(i, ±1)` of
`Fin n × ℤˣ`, and antipodal vertices of the boundary carry opposite labels.

* The *signs* of a simplex `σ` are the labels `±i` such that the coordinate `±xᵢ` is positive for
  some vertex `x` of `σ`. A simplex is *happy* if its signs are among its labels.
* Two happy simplices are joined by an edge of the graph `TopComb.TuckerPath.graph` if one of them
  is a facet of the other whose labels are the signs of the other, or if they are antipodal
  simplices of the boundary.

The simplex `{0}` and the happy simplices with two opposite labels have exactly one neighbour
(`TopComb.TuckerPath.exists_unique_neighbor`), all other happy simplices have exactly two
(`TopComb.TuckerPath.exists_two_neighbors`). The path that starts in `{0}` repeats no simplex, is
forced in every step, and ends in a simplex with two opposite labels
(`TopComb.TuckerPath.exists_isForcedPath`).

The form of the graph follows Section 2.3 of J. Matoušek, *Using the Borsuk–Ulam Theorem*.
-/

@[expose] public section

noncomputable section

open Set TopComb.FairDivision TopComb.FacetLabels

attribute [local instance] Classical.decEq Classical.propDecidable

namespace TopComb.TuckerPath

variable {n : ℕ}

/-- The label opposite to `(i, s)`. -/
def opp (l : Fin n × ℤˣ) : Fin n × ℤˣ := (l.1, -l.2)

/-- The coordinate `s · xᵢ` of `x` that belongs to the label `(i, s)`. -/
def signedCoord (l : Fin n × ℤˣ) (x : Fin n → ℝ) : ℝ := ((l.2 : ℤ) : ℝ) * x l.1

/-- The signs of a set of points: the labels whose coordinate is positive in some point. -/
def signs (σ : Finset (Fin n → ℝ)) : Finset (Fin n × ℤˣ) :=
  Finset.univ.filter fun l => ∃ v ∈ σ, 0 < signedCoord l v

/-- A set of labels without two opposite ones. -/
def IsConsistent (S : Finset (Fin n × ℤˣ)) : Prop := ∀ l ∈ S, opp l ∉ S

/-- The set `σ` lies in the boundary of the crosspolytope. -/
def OnBoundary (σ : Finset (Fin n → ℝ)) : Prop := ∀ v ∈ σ, ∑ i, |v i| = 1

/-- Finite geometric triangulations of the crosspolytope whose simplices lie in the closed orthants
and which are antipodally symmetric on the boundary. -/
structure IsOctahedralTriangulation (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) : Prop where
  finite : K.faces.Finite
  space_eq : K.space = {x | ∑ i, |x i| ≤ 1}
  orthant : ∀ σ ∈ K.faces, ∀ i, (∀ v ∈ σ, 0 ≤ v i) ∨ ∀ v ∈ σ, v i ≤ 0
  neg_mem : ∀ σ ∈ K.faces, OnBoundary σ → σ.image (fun v => -v) ∈ K.faces

/-- Antipodal vertices of the boundary carry opposite labels. -/
def IsAntipodalLabelling (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ))
    (ℓ : (Fin n → ℝ) → Fin n × ℤˣ) : Prop :=
  ∀ v ∈ K.vertices, ∑ i, |v i| = 1 → ℓ (-v) = opp (ℓ v)

/-- A happy simplex: its signs are among its labels. -/
def IsHappy (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (ℓ : (Fin n → ℝ) → Fin n × ℤˣ)
    (σ : Finset (Fin n → ℝ)) : Prop :=
  σ ∈ K.faces ∧ signs σ ⊆ σ.image ℓ

/-- `ρ` is a facet of `σ` whose labels are the signs of `σ`. -/
def IsStep (ℓ : (Fin n → ℝ) → Fin n × ℤˣ) (ρ σ : Finset (Fin n → ℝ)) : Prop :=
  ρ.Nonempty ∧ IsDoorOf ℓ (signs σ) σ ρ

/-- The graph on the happy simplices: a facet is joined to a simplex if its labels are the signs of
the simplex, and antipodal simplices of the boundary are joined. -/
def graph (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (ℓ : (Fin n → ℝ) → Fin n × ℤˣ) :
    SimpleGraph (Finset (Fin n → ℝ)) :=
  SimpleGraph.fromRel fun ρ σ => IsHappy K ℓ ρ ∧ IsHappy K ℓ σ ∧
    (IsStep ℓ ρ σ ∨ OnBoundary ρ ∧ σ = ρ.image fun v => -v)

/-! ### Labels and coordinates -/

@[simp] theorem opp_opp (l : Fin n × ℤˣ) : opp (opp l) = l := by simp [opp]

theorem opp_ne (l : Fin n × ℤˣ) : opp l ≠ l := fun h => by
  have h' := congrArg Prod.snd h
  rcases Int.units_eq_one_or l.2 with h2 | h2 <;> simp [opp, h2] at h'

theorem opp_injective : Function.Injective (opp (n := n)) := fun a b h => by
  rw [← opp_opp a, h, opp_opp]

theorem eq_or_eq_opp {l l' : Fin n × ℤˣ} (h : l.1 = l'.1) : l = l' ∨ l = opp l' := by
  rcases Int.units_eq_one_or l.2 with h1 | h1 <;> rcases Int.units_eq_one_or l'.2 with h2 | h2 <;>
    simp [Prod.ext_iff, opp, h, h1, h2]

theorem signedCoord_opp (l : Fin n × ℤˣ) (x : Fin n → ℝ) :
    signedCoord (opp l) x = -signedCoord l x := by
  simp [signedCoord, opp]

theorem signedCoord_neg (l : Fin n × ℤˣ) (x : Fin n → ℝ) :
    signedCoord l (-x) = -signedCoord l x := by
  simp [signedCoord]

theorem eq_zero_iff_signedCoord {l : Fin n × ℤˣ} {x : Fin n → ℝ} :
    signedCoord l x = 0 ↔ x l.1 = 0 := by
  rcases Int.units_eq_one_or l.2 with h | h <;> simp [signedCoord, h]

theorem abs_signedCoord (l : Fin n × ℤˣ) (x : Fin n → ℝ) : |signedCoord l x| = |x l.1| := by
  rcases Int.units_eq_one_or l.2 with h | h <;> simp [signedCoord, h]

theorem ext_signedCoord {x y : Fin n → ℝ} (h : ∀ l, signedCoord l x = signedCoord l y) :
    x = y := by
  funext i
  simpa [signedCoord] using h (i, 1)

theorem mem_signs {σ : Finset (Fin n → ℝ)} {l : Fin n × ℤˣ} :
    l ∈ signs σ ↔ ∃ v ∈ σ, 0 < signedCoord l v := by simp [signs]

theorem signs_mono {ρ σ : Finset (Fin n → ℝ)} (h : ρ ⊆ σ) : signs ρ ⊆ signs σ := fun l hl => by
  obtain ⟨v, hv, h'⟩ := mem_signs.1 hl
  exact mem_signs.2 ⟨v, h hv, h'⟩

theorem signs_neg (σ : Finset (Fin n → ℝ)) :
    signs (σ.image fun v => -v) = (signs σ).image opp := by
  ext l
  simp only [mem_signs, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
    refine ⟨opp l, ⟨v, hv, ?_⟩, opp_opp l⟩
    rwa [signedCoord_opp, ← signedCoord_neg]
  · rintro ⟨l', ⟨v, hv, h⟩, rfl⟩
    exact ⟨-v, ⟨v, hv, rfl⟩, by rwa [signedCoord_neg, signedCoord_opp, neg_neg]⟩

/-! ### The simplices of the octahedral subdivision -/

/-- The points of the crosspolytope whose signs belong to `S`. -/
def cell (S : Finset (Fin n × ℤˣ)) : Set (Fin n → ℝ) :=
  {x | ∑ i, |x i| ≤ 1 ∧ ∀ l, 0 < signedCoord l x → l ∈ S}

theorem subset_cell_iff {K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)}
    (hK : IsOctahedralTriangulation K) {σ : Finset (Fin n → ℝ)} (hσ : σ ∈ K.faces)
    {S : Finset (Fin n × ℤˣ)} : (σ : Set (Fin n → ℝ)) ⊆ cell S ↔ signs σ ⊆ S := by
  constructor
  · intro h l hl
    obtain ⟨v, hv, h'⟩ := mem_signs.1 hl
    exact (h hv).2 l h'
  · exact fun h v hv => ⟨by
      have := K.subset_space hσ hv
      rwa [hK.space_eq] at this, fun l hl => h (mem_signs.2 ⟨v, hv, hl⟩)⟩

section Cell

variable {S : Finset (Fin n × ℤˣ)}

theorem signedCoord_nonneg (hS : IsConsistent S) {x : Fin n → ℝ}
    (hx : ∀ l, 0 < signedCoord l x → l ∈ S) {l : Fin n × ℤˣ} (hl : l ∈ S) :
    0 ≤ signedCoord l x := by
  by_contra h
  refine hS l hl (hx _ ?_)
  rw [signedCoord_opp]
  linarith

theorem sum_abs_eq (hS : IsConsistent S) {x : Fin n → ℝ} (hx : ∀ l, 0 < signedCoord l x → l ∈ S) :
    ∑ i, |x i| = ∑ l ∈ S, signedCoord l x := by
  have hinj : InjOn (Prod.fst : Fin n × ℤˣ → Fin n) S := fun l hl l' hl' h => by
    rcases eq_or_eq_opp h with h | h
    · exact h
    · exact absurd (h ▸ hl) (hS l' hl')
  have h1 : ∑ l ∈ S, signedCoord l x = ∑ i ∈ S.image Prod.fst, |x i| := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← abs_signedCoord, abs_of_nonneg (signedCoord_nonneg hS hx hl)]
  rw [h1]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [abs_eq_zero]
  by_contra h0
  rcases lt_or_gt_of_ne h0 with h | h
  · exact hi (Finset.mem_image.2 ⟨(i, -1), hx _ (by simpa [signedCoord] using h), rfl⟩)
  · exact hi (Finset.mem_image.2 ⟨(i, 1), hx _ (by simpa [signedCoord] using h), rfl⟩)

theorem eq_of_signedCoord_eq {x y : Fin n → ℝ} (hx : ∀ l, 0 < signedCoord l x → l ∈ S)
    (hy : ∀ l, 0 < signedCoord l y → l ∈ S)
    (h : ∀ l ∈ S, signedCoord l x = signedCoord l y) : x = y := by
  refine ext_signedCoord fun l => ?_
  by_cases h1 : l ∈ S
  · exact h l h1
  by_cases h2 : opp l ∈ S
  · have := h _ h2
    rwa [signedCoord_opp, signedCoord_opp, neg_inj] at this
  have hz : ∀ z : Fin n → ℝ, (∀ l, 0 < signedCoord l z → l ∈ S) → signedCoord l z = 0 := by
    intro z hz
    refine le_antisymm (not_lt.1 fun h => h1 (hz _ h)) (not_lt.1 fun h => h2 (hz _ ?_))
    rw [signedCoord_opp]
    linarith
  rw [hz x hx, hz y hy]

end Cell

theorem signedCoord_single (l l' : Fin n × ℤˣ) :
    signedCoord l (Pi.single l'.1 ((l'.2 : ℤ) : ℝ)) =
      if l = l' then 1 else if l = opp l' then -1 else 0 := by
  by_cases h : l.1 = l'.1
  · rcases eq_or_eq_opp h with rfl | rfl
    · rcases Int.units_eq_one_or l.2 with h2 | h2 <;> simp [signedCoord, h2]
    · rw [ite_eq_right (opp_ne l'), ite_eq_left rfl]
      rcases Int.units_eq_one_or l'.2 with h2 | h2 <;> simp [signedCoord, opp, h2]
  · rw [ite_eq_right fun h' => h (by rw [h']), ite_eq_right fun h' => h (by rw [h']; rfl)]
    simp [signedCoord, Pi.single_eq_of_ne h]

/-- The parametrization of the simplex of the octahedral subdivision with the signs `e j`. -/
def cellParam {k : ℕ} (e : Fin k → Fin n × ℤˣ) : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  ∑ j, (LinearMap.proj j.succ : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ).smulRight
    (Pi.single (e j).1 (((e j).2 : ℤ) : ℝ))

theorem signedCoord_cellParam {k : ℕ} (e : Fin k → Fin n × ℤˣ) (w : Fin (k + 1) → ℝ)
    (l : Fin n × ℤˣ) : signedCoord l (cellParam e w) =
      ∑ j, w j.succ * (if l = e j then 1 else if l = opp (e j) then -1 else 0) := by
  simp_rw [← signedCoord_single]
  simp only [cellParam, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    signedCoord, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Barycentric coordinates on the simplices of the octahedral subdivision: the coordinate of the
origin comes first. -/
def cellChart {k : ℕ} {S : Finset (Fin n × ℤˣ)} (hS : IsConsistent S) (e : Fin k ≃ S) :
    SimplexCoords k (cell S) :=
  have hself : ∀ w : Fin (k + 1) → ℝ, ∀ j,
      signedCoord (e j) (cellParam (fun j => (e j : Fin n × ℤˣ)) w) = w j.succ := fun w j => by
    rw [signedCoord_cellParam, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj
      have h1 : (e j : Fin n × ℤˣ) ≠ e j' := fun h => hj (e.injective (Subtype.ext h.symm))
      have h2 : (e j : Fin n × ℤˣ) ≠ opp (e j') := fun h => hS _ (e j').2 (h ▸ (e j).2)
      rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
    · simp
  have hsum : ∀ x : Fin n → ℝ, ∑ j, signedCoord (e j) x = ∑ l ∈ S, signedCoord l x := fun x => by
    rw [e.sum_comp fun l : S => signedCoord l x, Finset.sum_coe_sort S fun l => signedCoord l x]
  have hcone : ∀ w ∈ simplex (Fin (k + 1)), ∀ l,
      0 < signedCoord l (cellParam (fun j => (e j : Fin n × ℤˣ)) w) → l ∈ S := fun w hw l h => by
    by_contra hl
    rw [signedCoord_cellParam] at h
    refine h.not_ge (Finset.sum_nonpos fun j _ => ?_)
    have h1 : l ≠ e j := fun h => hl (h ▸ (e j).2)
    rw [ite_eq_right h1]
    exact mul_nonpos_of_nonneg_of_nonpos (hw.1 _) (by split_ifs <;> norm_num)
  have hmem : ∀ w ∈ simplex (Fin (k + 1)),
      cellParam (fun j => (e j : Fin n × ℤˣ)) w ∈ cell S := fun w hw => by
    refine ⟨?_, hcone w hw⟩
    rw [sum_abs_eq hS (hcone w hw), ← hsum]
    simp_rw [hself]
    have := hw.2
    rw [Fin.sum_univ_succ] at this
    have := hw.1 0
    linarith
  have hcoord : ∀ x ∈ cell S, (Fin.cons (1 - ∑ j, signedCoord (e j) x)
      (fun j => signedCoord (e j) x) : Fin (k + 1) → ℝ) ∈ simplex (Fin (k + 1)) := fun x hx => by
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.cons_zero, hsum, ← sum_abs_eq hS hx.2]
        linarith [hx.1]
      · rw [Fin.cons_succ]
        exact signedCoord_nonneg hS hx.2 (e j).2
    · rw [Fin.sum_univ_succ]
      simp
  { param := (cellParam fun j => (e j : Fin n × ℤˣ)).toAffineMap
    coord := fun x => Fin.cons (1 - ∑ j, signedCoord (e j) x) fun j => signedCoord (e j) x
    param_mem := hmem
    coord_param := fun w hw => by
      simp_rw [LinearMap.coe_toAffineMap, hself]
      have := hw.2
      rw [Fin.sum_univ_succ] at this
      refine funext (Fin.cases ?_ fun j => ?_)
      · rw [Fin.cons_zero]
        linarith
      · rw [Fin.cons_succ]
    coord_mem := hcoord
    param_coord := fun x hx => by
      refine eq_of_signedCoord_eq (hcone _ (hcoord x hx)) hx.2 fun l hl => ?_
      obtain ⟨j, hj⟩ := e.surjective ⟨l, hl⟩
      obtain rfl : (e j : Fin n × ℤˣ) = l := by rw [hj]
      exact (hself _ j).trans (Fin.cons_succ _ _ _) }

theorem cellChart_coord_zero {k : ℕ} {S : Finset (Fin n × ℤˣ)} (hS : IsConsistent S)
    (e : Fin k ≃ S) {x : Fin n → ℝ} (hx : x ∈ cell S) :
    (cellChart hS e).coord x 0 = 1 - ∑ i, |x i| := by
  rw [sum_abs_eq hS hx.2, ← Finset.sum_coe_sort S fun l => signedCoord l x,
    ← e.sum_comp fun l : S => signedCoord l x]
  rfl

theorem cellChart_coord_succ {k : ℕ} {S : Finset (Fin n × ℤˣ)} (hS : IsConsistent S)
    (e : Fin k ≃ S) (x : Fin n → ℝ) (j : Fin k) :
    (cellChart hS e).coord x j.succ = signedCoord (e j) x := rfl

/-! ### Counting simplices -/

variable {K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)} {ℓ : (Fin n → ℝ) → Fin n × ℤˣ}

theorem isConsistent_signs (hK : IsOctahedralTriangulation K) {σ : Finset (Fin n → ℝ)}
    (hσ : σ ∈ K.faces) : IsConsistent (signs σ) := fun l hl hl' => by
  obtain ⟨v, hv, h⟩ := mem_signs.1 hl
  obtain ⟨w, hw, h'⟩ := mem_signs.1 hl'
  rcases Int.units_eq_one_or l.2 with h2 | h2 <;> simp only [signedCoord, opp, h2] at h h' <;>
    norm_num at h h' <;> rcases hK.orthant σ hσ l.1 with h3 | h3 <;>
    linarith [h3 v hv, h3 w hw]

/-- The simplices of the octahedral subdivision are covered by the simplices of `K` in them. -/
theorem exists_face_in_cell (hK : IsOctahedralTriangulation K) (S : Finset (Fin n × ℤˣ))
    {x : Fin n → ℝ} (hx : x ∈ cell S) :
    ∃ σ ∈ K.faces, (σ : Set (Fin n → ℝ)) ⊆ cell S ∧ x ∈ convexHull ℝ (σ : Set (Fin n → ℝ)) := by
  obtain ⟨σ, hσ, hxσ⟩ := K.mem_space_iff.1
    (show x ∈ K.space from hK.space_eq ▸ hx.1)
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hxσ
  let τ := σ.filter fun v => w v ≠ 0
  have hsum1 : ∑ v ∈ τ, w v = 1 := by rw [Finset.sum_filter_ne_zero, hw1]
  have hsumx : ∑ v ∈ τ, w v • v = x := by
    rw [← hwx]
    exact Finset.sum_filter_of_ne fun v _ h h0 => h (by rw [h0, zero_smul])
  have hτ : τ ∈ K.faces := K.down_closed hσ (Finset.filter_subset _ _)
    (Finset.nonempty_of_sum_ne_zero (hsum1 ▸ one_ne_zero))
  refine ⟨τ, hτ, (subset_cell_iff hK hτ).2 fun l hl => hx.2 l ?_,
    Finset.mem_convexHull'.2 ⟨w, fun v hv => hw0 v (Finset.mem_filter.1 hv).1, hsum1, hsumx⟩⟩
  have hx' : signedCoord l x = ∑ v ∈ τ, w v * signedCoord l v := by
    rw [← hsumx]
    simp only [signedCoord, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hnn : ∀ v ∈ τ, 0 ≤ signedCoord l v := fun v hv => by
    by_contra h
    refine isConsistent_signs hK hτ l hl (mem_signs.2 ⟨v, hv, ?_⟩)
    rw [signedCoord_opp]
    linarith
  obtain ⟨v, hv, h⟩ := mem_signs.1 hl
  have hwv : 0 < w v := (hw0 v (Finset.mem_filter.1 hv).1).lt_of_ne'
    (Finset.mem_filter.1 hv).2
  rw [hx']
  exact (mul_pos hwv h).trans_le (Finset.single_le_sum (f := fun v => w v * signedCoord l v)
    (fun u hu => mul_nonneg (hw0 u (Finset.mem_filter.1 hu).1) (hnn u hu)) hv)

theorem card_le_card_signs (hK : IsOctahedralTriangulation K) {σ : Finset (Fin n → ℝ)}
    (hσ : σ ∈ K.faces) : σ.card ≤ (signs σ).card + 1 :=
  (cellChart (isConsistent_signs hK hσ) (signs σ).equivFin.symm).card_le
    (fun _ hx => exists_face_in_cell hK _ hx) hσ ((subset_cell_iff hK hσ).2 Finset.Subset.rfl)

theorem card_le_of_onBoundary (hK : IsOctahedralTriangulation K) {σ : Finset (Fin n → ℝ)}
    (hσ : σ ∈ K.faces) (hb : OnBoundary σ) : σ.card ≤ (signs σ).card := by
  have hcell := (subset_cell_iff hK hσ).2 Finset.Subset.rfl
  refine (cellChart (isConsistent_signs hK hσ) (signs σ).equivFin.symm).card_le_of_coord
    (fun _ hx => exists_face_in_cell hK _ hx) hσ hcell (i := 0) fun v hv => ?_
  rw [cellChart_coord_zero _ _ (hcell hv), hb v hv, sub_self]

/-- The simplices `τ` above `σ` for which the labels of `σ` are the signs of `τ`. -/
theorem step_up_iff (hK : IsOctahedralTriangulation K) {σ τ : Finset (Fin n → ℝ)}
    (hσ : σ ∈ K.faces) : (IsHappy K ℓ τ ∧ IsStep ℓ σ τ) ↔
      (σ.image ℓ).card = σ.card ∧ (τ ∈ K.faces ∧ (τ : Set (Fin n → ℝ)) ⊆ cell (σ.image ℓ) ∧
        σ ⊆ τ ∧ τ.card = σ.card + 1) := by
  constructor
  · rintro ⟨⟨hτ, -⟩, -, h1, h2, h3⟩
    have := card_le_card_signs hK hτ
    have := Finset.card_image_le (s := σ) (f := ℓ)
    exact ⟨by rw [h3] at *; omega, hτ, (subset_cell_iff hK hτ).2 h3.ge, h1, h2.symm⟩
  · rintro ⟨h0, hτ, h1, h2, h3⟩
    have h4 := (subset_cell_iff hK hτ).1 h1
    have := card_le_card_signs hK hτ
    have h5 := Finset.eq_of_subset_of_card_le h4 (by omega)
    exact ⟨⟨hτ, h5 ▸ Finset.image_subset_image h2⟩, K.nonempty_of_mem_faces hσ, h2, h3.symm,
      h5.symm⟩

theorem step_down_iff {ρ σ : Finset (Fin n → ℝ)} (hσ : IsHappy K ℓ σ) :
    (IsHappy K ℓ ρ ∧ IsStep ℓ ρ σ) ↔ ρ.Nonempty ∧ IsDoorOf ℓ (signs σ) σ ρ :=
  ⟨fun h => h.2, fun h => ⟨⟨K.down_closed hσ.1 h.2.1 h.1, h.2.2.2 ▸ signs_mono h.2.1⟩, h⟩⟩

theorem image_neg_neg (σ : Finset (Fin n → ℝ)) :
    (σ.image fun v => -v).image (fun v => -v) = σ := by
  rw [Finset.image_image]
  exact (Finset.image_congr fun v _ => neg_neg v).trans Finset.image_id

theorem OnBoundary.neg {σ : Finset (Fin n → ℝ)} (h : OnBoundary σ) :
    OnBoundary (σ.image fun v => -v) := fun v hv => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
  simpa using h w hw

theorem image_label_neg (hℓ : IsAntipodalLabelling K ℓ) {σ : Finset (Fin n → ℝ)}
    (hσ : σ ∈ K.faces) (h : OnBoundary σ) :
    (σ.image fun v => -v).image ℓ = (σ.image ℓ).image opp := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun v hv => hℓ v (K.down_closed hσ (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v)) (h v hv)

theorem IsHappy.neg (hK : IsOctahedralTriangulation K) (hℓ : IsAntipodalLabelling K ℓ)
    {σ : Finset (Fin n → ℝ)} (hσ : IsHappy K ℓ σ) (h : OnBoundary σ) :
    IsHappy K ℓ (σ.image fun v => -v) :=
  ⟨hK.neg_mem σ hσ.1 h, by
    rw [signs_neg, image_label_neg hℓ hσ.1 h]
    exact Finset.image_subset_image hσ.2⟩

theorem neg_ne_self (hK : IsOctahedralTriangulation K) {σ : Finset (Fin n → ℝ)}
    (hσ : σ ∈ K.faces) (hne : (signs σ).Nonempty) : (σ.image fun v => -v) ≠ σ := fun h => by
  obtain ⟨l, hl⟩ := hne
  refine isConsistent_signs hK hσ l hl ?_
  rw [← h, signs_neg]
  exact Finset.mem_image_of_mem _ hl

theorem signs_nonempty_of_ne {σ : Finset (Fin n → ℝ)} (hne : σ.Nonempty) (h0 : σ ≠ {0}) :
    (signs σ).Nonempty := by
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ σ, v ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨v, hv⟩ := hne
    exact h0 (Finset.eq_singleton_iff_unique_mem.2 ⟨h v hv ▸ hv, h⟩)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
  rcases lt_or_gt_of_ne hi with h | h
  · exact ⟨(i, -1), mem_signs.2 ⟨v, hv, by simpa [signedCoord] using h⟩⟩
  · exact ⟨(i, 1), mem_signs.2 ⟨v, hv, by simpa [signedCoord] using h⟩⟩

theorem signs_zero : signs ({0} : Finset (Fin n → ℝ)) = ∅ := by
  ext l
  simp [mem_signs, signedCoord]

/-- The neighbours of a happy simplex: simplices below, simplices above, the antipodal simplex. -/
theorem adj_iff (hK : IsOctahedralTriangulation K) (hℓ : IsAntipodalLabelling K ℓ)
    {σ τ : Finset (Fin n → ℝ)} (hσ : IsHappy K ℓ σ) : (graph K ℓ).Adj σ τ ↔
      (τ.Nonempty ∧ IsDoorOf ℓ (signs σ) σ τ) ∨
      ((σ.image ℓ).card = σ.card ∧ (τ ∈ K.faces ∧ (τ : Set (Fin n → ℝ)) ⊆ cell (σ.image ℓ) ∧
        σ ⊆ τ ∧ τ.card = σ.card + 1)) ∨
      (OnBoundary σ ∧ τ = σ.image fun v => -v) := by
  rw [← step_down_iff hσ, ← step_up_iff hK hσ.1, graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨-, h1, h2 | h2⟩ | ⟨h1, -, h2 | ⟨h2, h3⟩⟩⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr h2)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h3 ▸ h2.neg, by rw [h3, image_neg_neg]⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, rfl⟩)
    · exact ⟨fun h => by have := h2.2.2.1; rw [h] at this; omega, Or.inr ⟨h1, hσ, Or.inl h2⟩⟩
    · exact ⟨fun h => by have := h2.2.2.1; rw [h] at this; omega, Or.inl ⟨hσ, h1, Or.inl h2⟩⟩
    · refine ⟨(neg_ne_self hK hσ.1 (signs_nonempty_of_ne (K.nonempty_of_mem_faces hσ.1) ?_)).symm,
        Or.inl ⟨hσ, hσ.neg hK hℓ h1, Or.inr ⟨h1, rfl⟩⟩⟩
      rintro rfl
      simpa using h1 0 (Finset.mem_singleton_self 0)

/-- The simplex above `σ` if `σ` has a label that is not among its signs. -/
theorem exists_unique_up (hK : IsOctahedralTriangulation K) {σ : Finset (Fin n → ℝ)}
    (hσ : IsHappy K ℓ σ) (hc : IsConsistent (σ.image ℓ)) (hcard : (σ.image ℓ).card = σ.card)
    {l : Fin n × ℤˣ} (hl : l ∈ σ.image ℓ) (hl' : l ∉ signs σ) :
    ∃ τ₀, ∀ τ, (τ ∈ K.faces ∧ (τ : Set (Fin n → ℝ)) ⊆ cell (σ.image ℓ) ∧
        σ ⊆ τ ∧ τ.card = σ.card + 1) ↔ τ = τ₀ := by
  have hcell := (subset_cell_iff hK hσ.1).2 hσ.2
  let e := (σ.image ℓ).equivFinOfCardEq hcard
  refine (cellChart hc e.symm).exists_unique_facet hK.finite
    (fun _ hx => exists_face_in_cell hK _ hx) hσ.1 hcell rfl (i := (e ⟨l, hl⟩).succ) fun v hv => ?_
  rw [cellChart_coord_succ, Equiv.symm_apply_apply]
  exact le_antisymm (not_lt.1 fun h => hl' (mem_signs.2 ⟨v, hv, h⟩))
    (signedCoord_nonneg hc (hcell hv).2 hl)

/-- Every happy simplex except `{0}` and those with two opposite labels has exactly two
neighbours. -/
theorem exists_two_neighbors (hK : IsOctahedralTriangulation K) (hℓ : IsAntipodalLabelling K ℓ)
    {σ : Finset (Fin n → ℝ)} (hσ : IsHappy K ℓ σ) (h0 : σ ≠ {0}) (hc : IsConsistent (σ.image ℓ)) :
    ∃ a b, a ≠ b ∧ ∀ τ, (graph K ℓ).Adj σ τ ↔ τ = a ∨ τ = b := by
  have hne := K.nonempty_of_mem_faces hσ.1
  have hs := signs_nonempty_of_ne hne h0
  have hspos := hs.card_pos
  have h1 := card_le_card_signs hK hσ.1
  have h2 := Finset.card_le_card hσ.2
  have h3 := Finset.card_image_le (s := σ) (f := ℓ)
  have hdown : ∀ τ, (τ.Nonempty ∧ IsDoorOf ℓ (signs σ) σ τ) ↔ IsDoorOf ℓ (signs σ) σ τ :=
    fun τ => and_iff_right_of_imp fun h => Finset.image_nonempty.1 (h.2.2.symm ▸ hs)
  simp_rw [adj_iff hK hℓ hσ, hdown]
  rcases h1.lt_or_eq with h1 | h1
  · -- the labels are exactly the signs
    have himg : signs σ = σ.image ℓ := Finset.eq_of_subset_of_card_le hσ.2 (by omega)
    have hcard : (σ.image ℓ).card = σ.card := by omega
    have hno : ∀ τ, ¬ IsDoorOf ℓ (signs σ) σ τ := fun τ h => by
      have := h.2.1
      have := Finset.card_image_le (s := τ) (f := ℓ)
      rw [h.2.2, himg] at this
      omega
    have hcell := (subset_cell_iff hK hσ.1).2 hσ.2
    let e := (σ.image ℓ).equivFinOfCardEq hcard
    have hcov := fun x hx => exists_face_in_cell hK (σ.image ℓ) (x := x) hx
    simp only [hno, hcard, true_and, false_or]
    by_cases hb : OnBoundary σ
    · obtain ⟨τ₀, hτ₀⟩ := (cellChart hc e.symm).exists_unique_facet hK.finite hcov hσ.1 hcell rfl
        (i := 0) fun v hv => by rw [cellChart_coord_zero _ _ (hcell hv), hb v hv, sub_self]
      refine ⟨τ₀, σ.image fun v => -v, fun h => ?_, fun τ => ?_⟩
      · have := ((hτ₀ τ₀).2 rfl).2.2.2
        have := Finset.card_image_le (s := σ) (f := fun v => -v)
        rw [← h] at this
        omega
      · rw [hτ₀]
        simp [hb]
    · obtain ⟨a, b, hab, h⟩ := (cellChart hc e.symm).exists_two_facets hK.finite hcov hσ.1 hcell rfl
        fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · unfold OnBoundary at hb
            push Not at hb
            obtain ⟨v, hv, h⟩ := hb
            refine ⟨v, hv, ?_⟩
            rw [cellChart_coord_zero _ _ (hcell hv)]
            exact fun h' => h (by linarith)
          · obtain ⟨v, hv, h⟩ := mem_signs.1 (himg.symm.subset (e.symm j).2)
            exact ⟨v, hv, h.ne'⟩
      refine ⟨a, b, hab, fun τ => ?_⟩
      rw [h]
      simp [hb]
  · have hb : ¬ OnBoundary σ := fun h => by
      have := card_le_of_onBoundary hK hσ.1 h
      omega
    simp only [hb, false_and, or_false]
    by_cases hsub : σ.image ℓ ⊆ signs σ
    · -- two vertices have the same label
      obtain ⟨u, hu, v, hv, huv, hℓuv⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (show (signs σ).card < σ.card by omega)
        (fun v hv => hsub (Finset.mem_image_of_mem ℓ hv))
      have hdoor : IsDoorOf ℓ (signs σ) σ (σ.erase v) := by
        refine ⟨Finset.erase_subset _ _, Finset.card_erase_add_one hv, ?_⟩
        refine ((Finset.image_subset_image (Finset.erase_subset _ _)).trans hsub).antisymm ?_
        intro s hs
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hσ.2 hs)
        by_cases hxv : x = v
        · rw [hxv, ← hℓuv]
          exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨huv, hu⟩)
        · exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hxv, hx⟩)
      obtain ⟨ρ', hne', h⟩ := exists_other h1.symm hsub hdoor
      have hcard : (σ.image ℓ).card ≠ σ.card := by
        have := Finset.card_le_card hsub
        omega
      exact ⟨_, ρ', hne'.symm, fun τ => by simp [h, hcard]⟩
    · -- one label is not a sign
      obtain ⟨l, hl, hl'⟩ := Finset.not_subset.1 hsub
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hl
      have hcard : (σ.image ℓ).card = σ.card := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hσ.2, fun h => hl' (h ▸ hl)⟩)
        omega
      obtain ⟨δ, hδ⟩ := exists_unique_of_card h1.symm hσ.2 hv hl'
      obtain ⟨τ₀, hτ₀⟩ := exists_unique_up hK hσ hc hcard hl hl'
      refine ⟨δ, τ₀, fun h => ?_, fun τ => by simp [hδ, hτ₀, hcard]⟩
      have := ((hδ δ).2 rfl).2.1
      have := ((hτ₀ τ₀).2 rfl).2.2.2
      rw [h] at *
      omega

/-- The simplex `{0}` and the happy simplices with two opposite labels have exactly one
neighbour. -/
theorem exists_unique_neighbor (hK : IsOctahedralTriangulation K) (hℓ : IsAntipodalLabelling K ℓ)
    {σ : Finset (Fin n → ℝ)} (hσ : IsHappy K ℓ σ) (h : σ = {0} ∨ ¬ IsConsistent (σ.image ℓ)) :
    ∃ a, ∀ τ, (graph K ℓ).Adj σ τ ↔ τ = a := by
  have h3 := Finset.card_image_le (s := σ) (f := ℓ)
  have h1 := card_le_card_signs hK hσ.1
  rcases h with rfl | hc
  · have hno : ∀ τ, ¬ (τ.Nonempty ∧ IsDoorOf ℓ (signs ({0} : Finset (Fin n → ℝ))) {0} τ) :=
      fun τ h => by
        have := h.1.card_pos
        have := h.2.2.1
        rw [Finset.card_singleton] at this
        omega
    have hb : ¬ OnBoundary ({0} : Finset (Fin n → ℝ)) := fun h => by
      simpa using h 0 (Finset.mem_singleton_self 0)
    simp_rw [adj_iff hK hℓ hσ, hno]
    obtain ⟨τ₀, hτ₀⟩ := exists_unique_up hK hσ (l := ℓ 0)
      (by simpa [IsConsistent] using (opp_ne (ℓ 0))) (by simp) (by simp) (by simp [signs_zero])
    exact ⟨τ₀, fun τ => by rw [hτ₀]; simp [hb]⟩
  · obtain ⟨l, hl, hl'⟩ : ∃ l ∈ σ.image ℓ, l ∉ signs σ := by
      by_contra h
      push Not at h
      exact hc ((Finset.Subset.antisymm hσ.2 h) ▸ isConsistent_signs hK hσ.1)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hl
    have h4 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hσ.2, fun h => hl' (h ▸ hl)⟩)
    have hb : ¬ OnBoundary σ := fun h => by
      have := card_le_of_onBoundary hK hσ.1 h
      omega
    obtain ⟨δ, hδ⟩ := exists_unique_of_card (by omega) hσ.2 hv hl'
    refine ⟨δ, fun τ => ?_⟩
    rw [adj_iff hK hℓ hσ, hδ]
    constructor
    · rintro (h | ⟨-, h⟩ | h)
      · exact h.2
      · -- a simplex above `σ` would have opposite signs
        have h5 := (subset_cell_iff hK h.1).1 h.2.1
        have := card_le_card_signs hK h.1
        exact absurd (Finset.eq_of_subset_of_card_le h5 (by omega) ▸ isConsistent_signs hK h.1) hc
      · exact absurd h.1 hb
    · rintro rfl
      refine Or.inl ⟨Finset.card_pos.1 ?_, rfl⟩
      by_contra h
      have h6 := ((hδ τ).2 rfl).2.1
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 (show σ.card = 1 by omega)
      exact hc (by simpa [IsConsistent] using opp_ne (ℓ w))

theorem isHappy_zero (hK : IsOctahedralTriangulation K) : IsHappy K ℓ {0} := by
  obtain ⟨σ, hσ, hσc, -⟩ := exists_face_in_cell hK ∅ (x := 0) ⟨by simp, by simp [signedCoord]⟩
  have hsub : σ = {0} := by
    by_contra h
    obtain ⟨l, hl⟩ := signs_nonempty_of_ne (K.nonempty_of_mem_faces hσ) h
    exact absurd ((subset_cell_iff hK hσ).1 hσc hl) (Finset.notMem_empty l)
  exact ⟨hsub ▸ hσ, by simp [signs_zero]⟩

/-- **A constructive proof of Tucker's lemma** (R. M. Freund and M. J. Todd, *A constructive proof
of Tucker's combinatorial lemma* (1981)). Let `K` be a finite geometric triangulation of the
crosspolytope in `ℝⁿ` whose simplices lie in the closed orthants and which is antipodally symmetric
on the boundary, and let the vertices be labelled by `±1, …, ±n` such that antipodal vertices of the
boundary have opposite labels. The path of happy simplices that starts in `{0}` repeats no simplex,
is forced in every step, and ends in a simplex with a complementary edge: two of its vertices have
opposite labels. -/
theorem exists_isForcedPath (hK : IsOctahedralTriangulation K) (hℓ : IsAntipodalLabelling K ℓ) :
    ∃ (M : ℕ) (room : ℕ → Finset (Fin n → ℝ)), IsForcedPath (graph K ℓ) {0} M room ∧
      (∀ k ≤ M, IsHappy K ℓ (room k)) ∧ ∃ v ∈ room M, ∃ w ∈ room M, ℓ w = opp (ℓ v) := by
  have hhappy : ∀ {σ τ}, (graph K ℓ).Adj σ τ → IsHappy K ℓ σ := fun h => by
    rw [graph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact h.1
    · exact h.2.1
  obtain ⟨M, room, hM, hpath⟩ := TopComb.exists_isForcedPath (G := graph K ℓ) (a₀ := {0})
    (hK.finite.subset fun σ ⟨τ, h⟩ => (hhappy h).1) (fun σ τ h => by
      by_cases h' : σ = {0} ∨ ¬ IsConsistent (σ.image ℓ)
      · obtain ⟨a, ha⟩ := exists_unique_neighbor hK hℓ (hhappy h) h'
        exact ⟨a, fun x => by rw [ha, (ha τ).1 h, or_self]⟩
      · push Not at h'
        obtain ⟨a, b, -, hab⟩ := exists_two_neighbors hK hℓ (hhappy h) h'.1 h'.2
        rcases (hab τ).1 h with rfl | rfl
        · exact ⟨b, hab⟩
        · exact ⟨a, fun x => (hab x).trans or_comm⟩)
    (exists_unique_neighbor hK hℓ (isHappy_zero hK) (Or.inl rfl))
  have hrooms : ∀ k ≤ M, IsHappy K ℓ (room k) := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact hpath.start ▸ isHappy_zero hK
    · exact hhappy ((hpath.adj_iff k hk _).2 (Or.inr ⟨hk0, rfl⟩))
  refine ⟨M, room, hpath, hrooms, ?_⟩
  have hc : ¬ IsConsistent ((room M).image ℓ) := fun hc => by
    have h0 : room M ≠ {0} := fun h => by
      have := hpath.injOn M le_rfl 0 (Nat.zero_le _) (h.trans hpath.start.symm)
      omega
    obtain ⟨a, b, hab, h⟩ := exists_two_neighbors hK hℓ (hrooms M le_rfl) h0 hc
    have h' : ∀ x, (graph K ℓ).Adj (room M) x → x = room (M - 1) := fun x hx => by
      simpa [hM] using (hpath.adj_iff M le_rfl x).1 hx
    exact hab ((h' a ((h a).2 (Or.inl rfl))).trans (h' b ((h b).2 (Or.inr rfl))).symm)
  unfold IsConsistent at hc
  push Not at hc
  obtain ⟨l, hl, hl'⟩ := hc
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨w, hw, h⟩ := Finset.mem_image.1 hl'
  exact ⟨v, hv, w, hw, h⟩

end TopComb.TuckerPath
