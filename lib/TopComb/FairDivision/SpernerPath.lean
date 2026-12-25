module

public import TopComb.Combinatorics.DoorPath
public import TopComb.Combinatorics.FacetLabels
public import TopComb.Simplicial.TriangulatedSimplex

/-!
# A constructive proof of Sperner's lemma

D. I. A. Cohen, *On the Sperner lemma*, J. Combin. Theory 2 (1967), 585–587, finds a fully
labelled simplex of a triangulated simplex by following a path. Here the path is constructed for
every finite geometric triangulation `T` of the standard `n`-simplex. The faces of the `n`-simplex
on which all coordinates except the first `1, 2, …, n + 1` vanish are triangulated by faces of `T`.

* A *room* is a face of `T` with `m` vertices contained in the face of the first `m` coordinates.
* A *door* is a face of `T` with `m ≤ n` vertices and with the labels `0, …, m - 1`, contained in
  the face of the first `m + 1` coordinates.
* A door leads into the rooms with one more vertex that contain it and into the room that it is
  itself, if it is one (`TopComb.SpernerPath.LeadsInto`).

Every door leads into exactly two rooms, every room has at most two doors, and the vertex with
label `0` has one. The path that starts there visits no room twice and ends in a face with `n + 1`
vertices and all labels (`TopComb.SpernerPath.exists_isDoorPath`).
-/

@[expose] public section

noncomputable section

open Set TopComb.FairDivision TopComb.FacetLabels

attribute [local instance] Classical.decEq

namespace TopComb.SpernerPath

variable {n : ℕ}

/-- The points of the standard simplex for which all coordinates except the first `m` vanish. -/
def coordFace (n m : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ simplex (Fin (n + 1)) ∧ ∀ j : Fin (n + 1), m ≤ j → x j = 0}

/-- A room: a face with `m` vertices in the face of the first `m` coordinates. -/
def IsRoom (T : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (σ : Finset (Fin (n + 1) → ℝ)) : Prop :=
  σ ∈ T.faces ∧ (σ : Set (Fin (n + 1) → ℝ)) ⊆ coordFace n σ.card

/-- A door: a face with `m ≤ n` vertices and with the labels `0, …, m - 1` in the face of the first
`m + 1` coordinates. -/
def IsDoor (T : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (ℓ : (Fin (n + 1) → ℝ) → Fin (n + 1)) (ρ : Finset (Fin (n + 1) → ℝ)) : Prop :=
  ρ ∈ T.faces ∧ ρ.card ≤ n ∧ (ρ : Set (Fin (n + 1) → ℝ)) ⊆ coordFace n (ρ.card + 1) ∧
    ρ.image (fun v => (ℓ v : ℕ)) = Finset.range ρ.card

/-- The door `ρ` leads into the room `σ`: either `σ` contains `ρ` and has one more vertex, or
`σ = ρ`. -/
def LeadsInto (T : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ))
    (ℓ : (Fin (n + 1) → ℝ) → Fin (n + 1)) (ρ σ : Finset (Fin (n + 1) → ℝ)) : Prop :=
  IsDoor T ℓ ρ ∧ IsRoom T σ ∧ (σ = ρ ∨ ρ ⊆ σ ∧ ρ.card + 1 = σ.card)

theorem coordFace_mono {m m' : ℕ} (h : m ≤ m') : coordFace n m ⊆ coordFace n m' :=
  fun _ hx => ⟨hx.1, fun j hj => hx.2 j (h.trans hj)⟩

/-- Barycentric coordinates on the face of the first `m + 1` coordinates. -/
def coordFaceChart {m : ℕ} (hm : m ≤ n) : SimplexCoords m (coordFace n (m + 1)) where
  param := (LinearMap.pi fun j : Fin (n + 1) => if h : (j : ℕ) < m + 1 then
    LinearMap.proj (⟨j, h⟩ : Fin (m + 1)) else 0 : (Fin (m + 1) → ℝ) →ₗ[ℝ] _).toAffineMap
  coord x i := x ⟨i, by omega⟩
  param_mem w hw := by
    have hval : ∀ j : Fin (n + 1), (LinearMap.pi fun j : Fin (n + 1) => if h : (j : ℕ) < m + 1 then
        LinearMap.proj (⟨j, h⟩ : Fin (m + 1)) else 0 : (Fin (m + 1) → ℝ) →ₗ[ℝ] _) w j =
        if h : (j : ℕ) < m + 1 then w ⟨j, h⟩ else 0 := fun j => by
      rw [LinearMap.pi_apply]; split_ifs <;> rfl
    refine ⟨⟨fun j => ?_, ?_⟩, fun j hj => ?_⟩
    · rw [LinearMap.coe_toAffineMap, hval]
      split_ifs
      · exact hw.1 _
      · exact le_rfl
    · rw [← hw.2, LinearMap.coe_toAffineMap]
      simp_rw [hval]
      symm
      refine Finset.sum_of_injOn (Fin.castLE (by omega)) (Fin.castLE_injective _).injOn
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun j _ hj => ?_) (fun i _ => ?_)
      · rw [dite_eq_right]
        intro h
        exact hj ⟨⟨j, h⟩, by simp, Fin.ext rfl⟩
      · split_ifs with h
        · rfl
        · exact absurd i.2 h
    · rw [LinearMap.coe_toAffineMap, hval, dite_eq_right (by omega)]
  coord_param w hw := by
    funext i
    rw [LinearMap.coe_toAffineMap, LinearMap.pi_apply, dite_eq_left i.2]
    rfl
  coord_mem x hx := by
    refine ⟨fun i => hx.1.1 _, ?_⟩
    rw [← hx.1.2]
    refine Finset.sum_of_injOn (Fin.castLE (by omega)) (Fin.castLE_injective _).injOn
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun j _ hj => hx.2 j ?_) (fun i _ => rfl)
    by_contra h
    exact hj ⟨⟨j, by omega⟩, by simp, Fin.ext rfl⟩
  param_coord x hx := by
    funext j
    rw [LinearMap.coe_toAffineMap, LinearMap.pi_apply]
    split_ifs with h
    · rfl
    · exact (hx.2 j (by omega)).symm

theorem coordFaceChart_coord {m : ℕ} (hm : m ≤ n) (x : Fin (n + 1) → ℝ) (i : Fin (m + 1)) :
    (coordFaceChart hm).coord x i = x ⟨i, by omega⟩ := rfl

variable {T : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ)}
  {ℓ : (Fin (n + 1) → ℝ) → Fin (n + 1)}

/-- The faces of the simplex are covered by the faces of `T` that they contain. -/
theorem exists_face_in_coordFace (hspace : T.space = simplex (Fin (n + 1))) (m : ℕ)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ coordFace n m) :
    ∃ σ ∈ T.faces, (σ : Set (Fin (n + 1) → ℝ)) ⊆ coordFace n m ∧
      x ∈ convexHull ℝ (σ : Set (Fin (n + 1) → ℝ)) := by
  obtain ⟨σ, hσ, hxσ⟩ := T.mem_space_iff.1 (hspace ▸ hx.1)
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hxσ
  have hσΔ : ∀ v ∈ σ, v ∈ simplex (Fin (n + 1)) := fun v hv => hspace ▸ T.subset_space hσ hv
  let τ := σ.filter fun v => w v ≠ 0
  have hsum1 : ∑ v ∈ τ, w v = 1 := by rw [Finset.sum_filter_ne_zero, hw1]
  have hsumx : ∑ v ∈ τ, w v • v = x := by
    rw [← hwx]
    exact Finset.sum_filter_of_ne fun v _ h h0 => h (by rw [h0, zero_smul])
  have hτne : τ.Nonempty := Finset.nonempty_of_sum_ne_zero (hsum1 ▸ one_ne_zero)
  refine ⟨τ, T.down_closed hσ (Finset.filter_subset _ _) hτne, fun v hv => ?_,
    Finset.mem_convexHull'.2 ⟨w, fun v hv => hw0 v (Finset.mem_filter.1 hv).1, hsum1, hsumx⟩⟩
  obtain ⟨hvσ, hwv⟩ := Finset.mem_filter.1 hv
  refine ⟨hσΔ v hvσ, fun j hj => ?_⟩
  have h0 : ∑ u ∈ σ, w u * u j = 0 := by
    rw [← hx.2 j hj, ← hwx]
    simp
  exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun u hu =>
    mul_nonneg (hw0 u hu) ((hσΔ u hu).1 j)).1 h0 v hvσ)).resolve_left hwv

theorem label_lt (hℓ : IsSpernerLabeling T ℓ) {σ : Finset (Fin (n + 1) → ℝ)} (hσ : σ ∈ T.faces)
    {m : ℕ} (hσm : (σ : Set (Fin (n + 1) → ℝ)) ⊆ coordFace n m) {v : Fin (n + 1) → ℝ}
    (hv : v ∈ σ) : (ℓ v : ℕ) < m := by
  by_contra h
  exact (hℓ v (T.down_closed hσ (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v))).ne' ((hσm hv).2 _ (not_lt.1 h))

/-- Every door leads into exactly two rooms. -/
theorem exists_two_rooms (hfin : T.faces.Finite) (hspace : T.space = simplex (Fin (n + 1)))
    (hℓ : IsSpernerLabeling T ℓ) {ρ : Finset (Fin (n + 1) → ℝ)} (hρ : IsDoor T ℓ ρ) :
    ∃ σ σ', σ ≠ σ' ∧ ∀ τ, LeadsInto T ℓ ρ τ ↔ τ = σ ∨ τ = σ' := by
  obtain ⟨hρT, hcard, hρF, hlab⟩ := hρ
  have hcov := fun x hx => exists_face_in_coordFace hspace (ρ.card + 1) (x := x) hx
  have hpos : ∀ i : ℕ, i < ρ.card → ∀ h : i < n + 1, ∃ v ∈ ρ, v ⟨i, h⟩ ≠ 0 := by
    intro i hi h
    obtain ⟨v, hv, hvi⟩ := Finset.mem_image.1 (hlab.symm ▸ Finset.mem_range.2 hi)
    refine ⟨v, hv, ?_⟩
    have := hℓ v (T.down_closed hρT (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v))
    rw [show ℓ v = ⟨i, h⟩ from Fin.ext hvi] at this
    exact this.ne'
  have hiff : ∀ τ, (ρ ⊆ τ ∧ ρ.card + 1 = τ.card ∧ IsRoom T τ) ↔
      τ ∈ T.faces ∧ (τ : Set (Fin (n + 1) → ℝ)) ⊆ coordFace n (ρ.card + 1) ∧ ρ ⊆ τ ∧
        τ.card = ρ.card + 1 := fun τ =>
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h3.1, h2 ▸ h3.2, h1, h2.symm⟩, fun ⟨h1, h2, h3, h4⟩ =>
      ⟨h3, h4.symm, h1, h4 ▸ h2⟩⟩
  by_cases hlow : ∀ v ∈ ρ, v ⟨ρ.card, by omega⟩ = 0
  · -- the door is a room itself
    have hroom : IsRoom T ρ := ⟨hρT, fun v hv => ⟨(hρF hv).1, fun j hj => by
      rcases hj.eq_or_lt with h | h
      · rw [← hlow v hv]
        exact congrArg v (Fin.ext h.symm)
      · exact (hρF hv).2 j h⟩⟩
    obtain ⟨σ, hσ⟩ := (coordFaceChart hcard).exists_unique_facet hfin hcov hρT hρF rfl
      (i := Fin.last _) hlow
    refine ⟨ρ, σ, fun h => ?_, fun τ => ?_⟩
    · have := ((hσ σ).2 rfl).2.2.2
      rw [← h] at this
      omega
    · rw [← hσ τ, ← hiff τ]
      constructor
      · rintro ⟨-, h1, h2 | h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨h2.1, h2.2, h1⟩
      · rintro (rfl | h)
        · exact ⟨⟨hρT, hcard, hρF, hlab⟩, hroom, Or.inl rfl⟩
        · exact ⟨⟨hρT, hcard, hρF, hlab⟩, h.2.2, Or.inr ⟨h.1, h.2.1⟩⟩
  · obtain ⟨σ, σ', hne, hσ⟩ := (coordFaceChart hcard).exists_two_facets hfin hcov hρT hρF rfl (by
      intro i
      rcases (Nat.lt_succ_iff.1 i.2).lt_or_eq with h | h
      · exact hpos i h _
      · push Not at hlow
        obtain ⟨v, hv, h'⟩ := hlow
        refine ⟨v, hv, ?_⟩
        rw [coordFaceChart_coord]
        convert h')
    refine ⟨σ, σ', hne, fun τ => ?_⟩
    rw [← hσ τ, ← hiff τ]
    constructor
    · rintro ⟨-, h1, rfl | h2⟩
      · exact absurd (fun v hv => (h1.2 hv).2 _ le_rfl) hlow
      · exact ⟨h2.1, h2.2, h1⟩
    · exact fun h => ⟨⟨hρT, hcard, hρF, hlab⟩, h.2.2, Or.inr ⟨h.1, h.2.1⟩⟩

theorem card_le (hspace : T.space = simplex (Fin (n + 1))) {σ : Finset (Fin (n + 1) → ℝ)}
    (hσ : σ ∈ T.faces) : σ.card ≤ n + 1 := by
  simpa using card_le_of_supportedIn hspace hσ (I := Finset.univ)
    fun v _ i hi => absurd (Finset.mem_univ i) hi

theorem leadsInto_iff (hspace : T.space = simplex (Fin (n + 1)))
    {σ ρ : Finset (Fin (n + 1) → ℝ)} (hσ : IsRoom T σ) :
    LeadsInto T ℓ ρ σ ↔ (ρ = σ ∧ σ.card ≤ n ∧
      σ.image (fun v => (ℓ v : ℕ)) = Finset.range σ.card) ∨
      (2 ≤ σ.card ∧ IsDoorOf (fun v => (ℓ v : ℕ)) (Finset.range (σ.card - 1)) σ ρ) := by
  have hle := card_le hspace hσ.1
  constructor
  · rintro ⟨h1, -, rfl | ⟨h2, h3⟩⟩
    · exact Or.inl ⟨rfl, h1.2.1, h1.2.2.2⟩
    · have := (T.nonempty_of_mem_faces h1.1).card_pos
      exact Or.inr ⟨by omega, h2, h3, by rw [h1.2.2.2, ← h3, Nat.add_sub_cancel]⟩
  · rintro (⟨rfl, h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨⟨hσ.1, h1, hσ.2.trans (coordFace_mono (by omega)), h2⟩, hσ, Or.inl rfl⟩
    · refine ⟨⟨T.down_closed hσ.1 h2 (Finset.card_pos.1 (by omega)), by omega,
        (Finset.coe_subset.2 h2).trans (h3 ▸ hσ.2), ?_⟩, hσ, Or.inr ⟨h2, h3⟩⟩
      rw [h4, ← h3, Nat.add_sub_cancel]

/-- The entrance is the vertex on which only the first coordinate is not zero. -/
theorem isRoom_card_one {σ : Finset (Fin (n + 1) → ℝ)} (hσ : IsRoom T σ) (h : σ.card = 1) :
    σ = {Pi.single 0 1} := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
  have hv := hσ.2 (Finset.mem_coe.2 (Finset.mem_singleton_self v))
  rw [h] at hv
  have h0 : ∀ j, j ≠ 0 → v j = 0 := fun j hj => hv.2 j (by
    have := Fin.val_ne_zero_iff.2 hj; omega)
  congr 1
  funext j
  by_cases hj : j = 0
  · subst hj
    rw [Pi.single_eq_same, ← hv.1.2, Finset.sum_eq_single 0 (fun j _ hj => h0 j hj) (by simp)]
  · rw [h0 j hj, Pi.single_eq_of_ne hj]

theorem isRoom_entrance (hspace : T.space = simplex (Fin (n + 1))) :
    IsRoom T {Pi.single 0 1} := by
  have h1 : (Pi.single 0 1 : Fin (n + 1) → ℝ) ∈ coordFace n 1 :=
    ⟨single_mem_simplex 0, fun j hj => Pi.single_eq_of_ne (fun h => by simp [h] at hj) _⟩
  obtain ⟨σ, hσ, hσF, -⟩ := exists_face_in_coordFace hspace 1 h1
  have hsub : ∀ v ∈ σ, v = Pi.single 0 1 := by
    intro v hv
    have hv' : IsRoom T {v} := ⟨T.down_closed hσ (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v), by simpa using hσF hv⟩
    exact Finset.singleton_injective (isRoom_card_one hv' (Finset.card_singleton v))
  obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces hσ
  refine ⟨T.down_closed hσ (Finset.singleton_subset_iff.2 (hsub v hv ▸ hv))
    (Finset.singleton_nonempty _), by simpa using h1⟩

/-- A room into which a door leads has at most two doors, and exactly two if it is neither the
entrance nor a fully labelled face with `n + 1` vertices. -/
theorem exists_doors (hspace : T.space = simplex (Fin (n + 1))) (hℓ : IsSpernerLabeling T ℓ)
    {σ ρ : Finset (Fin (n + 1) → ℝ)}
    (h : LeadsInto T ℓ ρ σ) : ∃ ρ', (∀ x, LeadsInto T ℓ x σ ↔ x = ρ ∨ x = ρ') ∧
      (ρ' = ρ → σ = {Pi.single 0 1} ∨ σ.card = n + 1 ∧
        σ.image (fun v => (ℓ v : ℕ)) = Finset.range σ.card) := by
  have hσ := h.2.1
  have hpos := (T.nonempty_of_mem_faces hσ.1).card_pos
  have hlt : ∀ v ∈ σ, (ℓ v : ℕ) < σ.card := fun v hv => label_lt hℓ hσ.1 hσ.2 hv
  by_cases hfull : σ.image (fun v => (ℓ v : ℕ)) = Finset.range σ.card
  · rcases Nat.lt_or_ge σ.card 2 with h1 | h2
    · have hself : ∀ x, LeadsInto T ℓ x σ → x = σ := fun x hx => by
        rcases (leadsInto_iff hspace hσ).1 hx with h' | h'
        · exact h'.1
        · omega
      refine ⟨ρ, fun x => ?_, fun _ => Or.inl (isRoom_card_one hσ (by omega))⟩
      rw [or_self]
      exact ⟨fun hx => (hself x hx).trans (hself ρ h).symm, fun hx => hx ▸ h⟩
    · obtain ⟨v, hv, hv'⟩ := Finset.mem_image.1
        (hfull.symm ▸ Finset.mem_range.2 (show σ.card - 1 < σ.card by omega))
      obtain ⟨δ, hδ⟩ := exists_unique_of_card (S := Finset.range (σ.card - 1)) (σ := σ)
        (f := fun v => (ℓ v : ℕ)) (by rw [Finset.card_range]; omega)
        (by rw [hfull]; exact Finset.range_mono (by omega)) hv (by simp [hv'])
      have hδσ : δ ≠ σ := fun h => by
        have := ((hδ δ).2 rfl).2.1
        rw [h] at this
        omega
      by_cases hn : σ.card ≤ n
      · have key : ∀ x, LeadsInto T ℓ x σ ↔ x = σ ∨ x = δ := fun x => by
          rw [leadsInto_iff hspace hσ, hδ]
          simp [hn, hfull, h2]
        rcases (key ρ).1 h with rfl | rfl
        · exact ⟨δ, key, fun h' => absurd h' hδσ⟩
        · exact ⟨σ, fun x => (key x).trans or_comm, fun h' => absurd h'.symm hδσ⟩
      · have key : ∀ x, LeadsInto T ℓ x σ ↔ x = δ := fun x => by
          rw [leadsInto_iff hspace hσ, hδ]
          simp [hn, h2]
        refine ⟨ρ, fun x => ?_, fun _ => Or.inr ⟨?_, hfull⟩⟩
        · rw [or_self, key, (key ρ).1 h]
        · have := card_le hspace hσ.1
          omega
  · have key : ∀ x, LeadsInto T ℓ x σ ↔
        IsDoorOf (fun v => (ℓ v : ℕ)) (Finset.range (σ.card - 1)) σ x := fun x => by
      rw [leadsInto_iff hspace hσ]
      refine ⟨?_, fun h' => Or.inr ⟨?_, h'⟩⟩
      · rintro (h' | h')
        · exact absurd h'.2.2 hfull
        · exact h'.2
      · by_contra h2
        have h1 : σ.card = 1 := by omega
        refine hfull (Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_)
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
          exact Finset.mem_range.2 (hlt v hv)
        · rw [h1, Finset.card_range]
          exact Finset.card_pos.2 ((T.nonempty_of_mem_faces hσ.1).image _)
    have hsub : σ.image (fun v => (ℓ v : ℕ)) ⊆ Finset.range (σ.card - 1) := by
      intro y hy
      by_contra hy'
      have hy1 : y = σ.card - 1 := by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
        have := hlt v hv
        simp only [Finset.mem_range] at hy'
        omega
      refine hfull (Finset.Subset.antisymm (fun y hy => ?_) fun z hz => ?_)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
        exact Finset.mem_range.2 (hlt v hv)
      · by_cases hz1 : z = σ.card - 1
        · rw [hz1, ← hy1]
          exact hy
        · have hz2 := Finset.mem_range.1 hz
          have h' := ((key ρ).1 h)
          exact Finset.image_subset_image h'.1 (h'.2.2.symm ▸ Finset.mem_range.2 (by omega))
    obtain ⟨ρ', hne, hρ'⟩ := exists_other (by rw [Finset.card_range]; omega) hsub ((key ρ).1 h)
    exact ⟨ρ', fun x => (key x).trans (hρ' x), fun h' => absurd h' hne⟩

/-- **A constructive proof of Sperner's lemma** (D. I. A. Cohen, *On the Sperner lemma* (1967)), for
every finite geometric triangulation `T` of the standard `n`-simplex and every Sperner labelling:
the path of rooms that starts in the vertex `(1, 0, …, 0)` and leaves every room through the door
not used to enter it visits no room twice and ends in a face with `n + 1` vertices and all `n + 1`
labels. Every step is forced (`TopComb.IsDoorPath`). -/
theorem exists_isDoorPath (hfin : T.faces.Finite) (hspace : T.space = simplex (Fin (n + 1)))
    (hℓ : IsSpernerLabeling T ℓ) :
    ∃ (M : ℕ) (room door : ℕ → Finset (Fin (n + 1) → ℝ)),
      IsDoorPath (LeadsInto T ℓ) {Pi.single 0 1} M room door ∧
        room M ∈ T.faces ∧ (room M).card = n + 1 ∧ (room M).image ℓ = Finset.univ := by
  have hent := isRoom_entrance hspace
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun _ => {Pi.single 0 1}, fun _ => ∅, ⟨rfl, fun j hj k hk _ => by omega,
      fun k hk => by omega, fun k hk => by omega, fun b => ?_⟩, hent.1, by simp, ?_⟩
    · refine ⟨fun h => ?_, fun h => absurd h.1 (lt_irrefl _)⟩
      have := (T.nonempty_of_mem_faces h.1.1).card_pos
      have := h.1.2.1
      omega
    · exact Finset.eq_univ_of_forall fun i =>
        Finset.mem_image.2 ⟨_, Finset.mem_singleton_self _, Fin.ext (by omega)⟩
  have hstart : ∀ x, LeadsInto T ℓ x {Pi.single 0 1} ↔ x = {Pi.single 0 1} := fun x => by
    rw [leadsInto_iff hspace hent]
    have h0 : (ℓ (Pi.single 0 1) : ℕ) = 0 := by
      have := label_lt hℓ hent.1 hent.2 (Finset.mem_singleton_self _)
      rw [Finset.card_singleton] at this
      omega
    simp [h0, Nat.one_le_iff_ne_zero.2 hn.ne']
  obtain ⟨M, room, door, hM, hpath⟩ := TopComb.exists_isDoorPath (R := LeadsInto T ℓ)
    (a₀ := {Pi.single 0 1}) (hfin.subset fun σ ⟨ρ, hρ⟩ => hρ.2.1.1) (fun ρ σ h => by
      obtain ⟨a, a', hne, hiff⟩ := exists_two_rooms hfin hspace hℓ h.1
      rcases (hiff σ).1 h with rfl | rfl
      · exact ⟨a', hne.symm, hiff⟩
      · exact ⟨a, hne, fun x => (hiff x).trans or_comm⟩)
    (fun ρ σ h => (exists_doors hspace hℓ h).imp fun _ h' => h'.1) ⟨_, hstart⟩
  have hlast := (hpath.last_iff _).2 ⟨hM, rfl⟩
  obtain ⟨ρ', h1, h2⟩ := exists_doors hspace hℓ hlast
  rcases h2 ((hpath.last_iff ρ').1 ((h1 ρ').2 (Or.inr rfl))).2 with h | ⟨h, h'⟩
  · have := hpath.injOn M le_rfl 0 (Nat.zero_le _) (h.trans hpath.start.symm)
    omega
  · refine ⟨M, room, door, hpath, hlast.2.1.1, h, Finset.eq_univ_of_forall fun i => ?_⟩
    obtain ⟨v, hv, hvi⟩ := Finset.mem_image.1 (h'.symm ▸ Finset.mem_range.2 (i.2.trans_eq h.symm))
    exact Finset.mem_image.2 ⟨v, hv, Fin.ext hvi⟩

end TopComb.SpernerPath
