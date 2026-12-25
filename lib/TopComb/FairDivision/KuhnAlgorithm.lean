module

public import PaperLib.AlgebraicTopology.SimplicialComplex.KuhnTriangulation.Boundary
public import PaperLib.AlgebraicTopology.SimplicialComplex.Sperner
public import TopComb.Combinatorics.DoorPath
public import TopComb.FairDivision.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# The path-following algorithm for fixed points

H. W. Kuhn, *Simplicial approximation of fixed points*, Proc. Nat. Acad. Sci. U.S.A. 61 (1968),
1238–1242: a fully labelled cell of the standard subdivision of the simplex, and with it an
approximate fixed point of a continuous map of the simplex to itself, is found by following a path
of adjacent cells.

The subdivision `K d N = kuhnComplex d N` of the `d`-simplex has the points with barycentric
coordinates in `(1/N) ℤ` as its vertices. For `i ≤ d` the face of the `d`-simplex on which the
coordinates `i + 1, …, d` vanish is subdivided by a copy of `K i N` (`KuhnAlgorithm.toTop`). A
labelling `c` of the vertices by `0, …, d` is proper if the barycentric coordinate `c z` of `z` is
positive.

* A *room* is an `i`-dimensional cell of `K i N`, for some `i ≤ d`.
* A *door* is an `i`-dimensional cell with the labels `0, …, i` in the subdivision of the
  `(i + 1)`-dimensional face, for some `i < d`.
* A door leads into the `(i + 1)`-dimensional cells that contain it, and, if it lies in the
  `i`-dimensional face, into the room that it is itself (`KuhnAlgorithm.LeadsInto`).

Every door leads into exactly two rooms and every room has at most two doors. The vertex with label
`0` that forms the `0`-dimensional face has one door. The path that starts there ends, without
repetition, in a `d`-dimensional cell with all labels (`KuhnAlgorithm.exists_isDoorPath`). If the
labels come from a continuous map `f` of the simplex to itself, by a rule `f(x)_{c x} ≤ x_{c x}`,
and `N` is large, then all points of this cell are moved by at most `ε`
(`KuhnAlgorithm.exists_forall_abs_sub_le`, `KuhnAlgorithm.exists_path_to_approximate_fixed_point`).
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex TopComb.FairDivision

namespace TopComb.KuhnAlgorithm

variable {d N : ℕ}

/-! ### Rooms, doors and labels -/

/-- The vertices of the subdivision of the `i`-dimensional face, as vertices of the subdivision of
the `d`-simplex: the barycentric coordinates `i + 1, …, d` are zero. (The vertices are given by the
partial sums of their barycentric coordinates, multiplied by `N`.) -/
def toTop (d : ℕ) {i N : ℕ} (z : CumulativeGridPoint i N) : CumulativeGridPoint d N :=
  ⟨fun r => if h : (r : ℕ) < i then z.1 ⟨r, h⟩ else N, by
    refine ⟨fun a b hab => ?_, fun r => ?_⟩
    · have hab' : (a : ℕ) ≤ b := hab
      dsimp only
      split_ifs with h1 h2
      · exact z.2.1 (Fin.mk_le_mk.2 hab')
      · exact (z.2.2 _).2
      · omega
      · exact le_rfl
    · dsimp only
      split_ifs
      · exact z.2.2 _
      · exact ⟨Nat.cast_nonneg N, le_rfl⟩⟩

/-- The labels of the vertices of the `i`-dimensional face, as elements of `Fin (i + 1)`. For a
proper labelling this is the restriction of the labelling (`coe_faceLabel`). -/
def faceLabel (c : CumulativeGridPoint d N → Fin (d + 1)) (i : ℕ) (z : CumulativeGridPoint i N) :
    Fin (i + 1) :=
  ⟨min (c (toTop d z)) i, by omega⟩

/-- A room: a dimension `i` and a set of vertices of the `i`-dimensional face. -/
abbrev Room (N : ℕ) : Type := Σ i : ℕ, Finset (CumulativeGridPoint i N)

/-- A door: a dimension `i` and a set of vertices of the `(i + 1)`-dimensional face. -/
abbrev Door (N : ℕ) : Type := Σ i : ℕ, Finset (CumulativeGridPoint (i + 1) N)

/-- `ρ` is a door: `i < d`, and `ρ` is an `i`-dimensional cell of the subdivided
`(i + 1)`-dimensional face whose labels are `0, …, i`. -/
def IsDoor (c : CumulativeGridPoint d N → Fin (d + 1)) (ρ : Door N) : Prop :=
  ρ.1 < d ∧ ρ.2 ∈ kuhnComplex (ρ.1 + 1) N ∧ IsSpernerDoor (ρ.1 + 1) (faceLabel c (ρ.1 + 1)) ρ.2

/-- The incidence of an `i`-dimensional cell `ρ` of the `(i + 1)`-dimensional face with rooms: with
the `(i + 1)`-dimensional cells that contain `ρ`, and with the `i`-dimensional cell of the
`i`-dimensional face that `ρ` is itself, if `ρ` lies in this face. -/
inductive Incident : Door N → Room N → Prop
  | facet {i : ℕ} {ρ σ : Finset (CumulativeGridPoint (i + 1) N)} (hσ : σ ∈ kuhnComplex (i + 1) N)
      (hcard : σ.card = i + 2) (hsub : ρ ⊆ σ) : Incident ⟨i, ρ⟩ ⟨i + 1, σ⟩
  | face {i : ℕ} {σ : Finset (CumulativeGridPoint i N)} :
      Incident ⟨i, σ.image cumulativeGridPointSnoc⟩ ⟨i, σ⟩

/-- The door `ρ` leads into the room `σ`. -/
def LeadsInto (c : CumulativeGridPoint d N → Fin (d + 1)) (ρ : Door N) (σ : Room N) : Prop :=
  IsDoor c ρ ∧ Incident ρ σ

/-- The entrance: the vertex of the simplex that forms the face of dimension `0`. -/
def entrance (N : ℕ) : Room N := ⟨0, {default}⟩

/-! ### The labels on the faces -/

theorem toTop_snoc {i : ℕ} (z : CumulativeGridPoint i N) :
    toTop d (cumulativeGridPointSnoc z) = toTop d z := by
  refine Subtype.ext (funext fun r => ?_)
  simp only [toTop, coe_cumulativeGridPointSnoc, Fin.snoc]
  split_ifs <;> first | rfl | omega

theorem toTop_self (z : CumulativeGridPoint d N) : toTop d z = z :=
  Subtype.ext (funext fun r => by simp [toTop])

theorem kuhnExtendedCoord_toTop {i : ℕ} (hi : i ≤ d) (z : CumulativeGridPoint i N)
    (p : Fin (d + 2)) : kuhnExtendedCoord d N (toTop d z).1 p =
      if h : (p : ℕ) < i + 2 then kuhnExtendedCoord i N z.1 ⟨p, h⟩ else N := by
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · obtain rfl : p = 0 := Fin.ext h0
    rw [dite_eq_left (by simp)]
    simp only [kuhnExtendedCoord_zero]
    exact (kuhnExtendedCoord_zero i N z.1).symm
  rcases Nat.lt_or_ge p (d + 1) with h1 | h1
  · obtain ⟨r, rfl⟩ : ∃ r : Fin d, p = r.castSucc.succ :=
      ⟨⟨p - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [kuhnExtendedCoord_succ_castSucc]
    simp only [toTop, Fin.val_succ, Fin.val_castSucc]
    split_ifs with h2 h3 h3
    · exact (kuhnExtendedCoord_succ_castSucc i N z.1 ⟨r, h2⟩).symm
    · omega
    · have : (⟨(r : ℕ) + 1, h3⟩ : Fin (i + 2)) = Fin.last (i + 1) := Fin.ext (by simp; omega)
      rw [this, kuhnExtendedCoord_last]
    · rfl
  · obtain rfl : p = Fin.last (d + 1) := Fin.ext (by simp; omega)
    rw [kuhnExtendedCoord_last]
    split_ifs with h2
    · have : (⟨(Fin.last (d + 1) : Fin (d + 2)), h2⟩ : Fin (i + 2)) = Fin.last (i + 1) :=
        Fin.ext (by simp at h2 ⊢; omega)
      rw [this, kuhnExtendedCoord_last]
    · rfl

/-- The barycentric coordinates of the vertices of the `i`-dimensional face. -/
theorem kuhnBarycentricWeight_toTop {i : ℕ} (hi : i ≤ d) (z : CumulativeGridPoint i N)
    (j : Fin (d + 1)) : kuhnBarycentricWeight d N (toTop d z).1 j =
      if h : (j : ℕ) < i + 1 then kuhnBarycentricWeight i N z.1 ⟨j, h⟩ else 0 := by
  rw [kuhnBarycentricWeight_def, kuhnExtendedCoord_toTop hi, kuhnExtendedCoord_toTop hi]
  simp only [Fin.val_succ, Fin.val_castSucc]
  rcases Nat.lt_trichotomy (j : ℕ) (i + 1) with h | h | h
  · rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left h,
      kuhnBarycentricWeight_def]
    rfl
  · rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega)]
    have : (⟨(j : ℕ), by omega⟩ : Fin (i + 2)) = Fin.last (i + 1) := Fin.ext h
    rw [this, kuhnExtendedCoord_last, sub_self]
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), sub_self]

theorem coe_faceLabel {c : CumulativeGridPoint d N → Fin (d + 1)} (hc : IsSpernerColoring d N c)
    {i : ℕ} (hi : i ≤ d) (z : CumulativeGridPoint i N) :
    (faceLabel c i z : ℕ) = c (toTop d z) := by
  have h := hc (toTop d z)
  rw [kuhnBarycentricWeight_toTop hi] at h
  split_ifs at h with h1
  · simp only [faceLabel]; omega
  · exact absurd h (lt_irrefl _)

theorem isSpernerColoring_faceLabel {c : CumulativeGridPoint d N → Fin (d + 1)}
    (hc : IsSpernerColoring d N c) {i : ℕ} (hi : i ≤ d) :
    IsSpernerColoring i N (faceLabel c i) := by
  intro z
  have h := hc (toTop d z)
  rw [kuhnBarycentricWeight_toTop hi] at h
  split_ifs at h with h1
  · convert h using 2
    exact Fin.ext (coe_faceLabel hc hi z)
  · exact absurd h (lt_irrefl _)

theorem faceLabel_snoc {c : CumulativeGridPoint d N → Fin (d + 1)} (hc : IsSpernerColoring d N c)
    {i : ℕ} (hi : i + 1 ≤ d) (z : CumulativeGridPoint i N) :
    faceLabel c (i + 1) (cumulativeGridPointSnoc z) = (faceLabel c i z).castSucc :=
  Fin.ext (by rw [coe_faceLabel hc hi, toTop_snoc, Fin.val_castSucc, coe_faceLabel hc (by omega)])

theorem faceLabel_self {c : CumulativeGridPoint d N → Fin (d + 1)} : faceLabel c d = c :=
  funext fun z => Fin.ext (by simp only [faceLabel, toTop_self]; omega)

/-- A cell of the `i`-dimensional face is a door of the next face if and only if it has all the
labels `0, …, i`. -/
theorem isSpernerDoor_image_snoc {c : CumulativeGridPoint d N → Fin (d + 1)}
    (hc : IsSpernerColoring d N c) {i : ℕ} (hi : i + 1 ≤ d) {σ : Finset (CumulativeGridPoint i N)} :
    IsSpernerDoor (i + 1) (faceLabel c (i + 1)) (σ.image cumulativeGridPointSnoc) ↔
      IsPanchromatic i (faceLabel c i) σ := by
  rw [isSpernerDoor_iff, isPanchromatic_iff,
    Finset.card_image_of_injective _ (cumulativeGridPointSnoc_injective i N), Finset.coe_image,
    ← Set.image_comp, show faceLabel c (i + 1) ∘ cumulativeGridPointSnoc =
      Fin.castSucc ∘ faceLabel c i from funext (faceLabel_snoc hc hi), Set.image_comp]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · refine Set.eq_univ_of_forall fun y => ?_
    have hy : y.castSucc ∈ Fin.castSucc '' (faceLabel c i '' (σ : Set _)) := by
      rw [h]; exact ⟨Set.mem_univ _, Fin.castSucc_ne_last y⟩
    obtain ⟨y', hy', h'⟩ := hy
    exact Fin.castSucc_injective _ h' ▸ hy'
  · rw [h, Set.image_univ]
    ext w
    simp only [Set.mem_range, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    exact ⟨by rintro ⟨y, rfl⟩; exact Fin.castSucc_ne_last y, fun h =>
      ⟨w.castPred h, Fin.castSucc_castPred w h⟩⟩

/-! ### Doors have two rooms -/

/-- An `i`-dimensional cell of the subdivided `(i + 1)`-dimensional face that lies in the
`i`-dimensional face is contained in only one `(i + 1)`-dimensional cell. -/
theorem not_isInteriorRidge_image_snoc {i : ℕ} {σ : Finset (CumulativeGridPoint i N)} :
    ¬ (kuhnComplex (i + 1) N).IsInteriorRidge (i + 1) (σ.image cumulativeGridPointSnoc) := by
  intro hint
  obtain ⟨hridge, σ₁, σ₂, hne, hpair⟩ := isInteriorRidge_iff_exists_pair.1 hint
  obtain ⟨hρK, hρcard⟩ := isRidge_iff.1 hridge
  have hσ₁ : σ₁ ∈ (kuhnComplex (i + 1) N).incidentFacets (i + 1) _ := hpair ▸ Set.mem_insert _ _
  have hσ₂ : σ₂ ∈ (kuhnComplex (i + 1) N).incidentFacets (i + 1) _ :=
    hpair ▸ Set.mem_insert_of_mem _ rfl
  obtain ⟨h1, h2, h3⟩ := mem_incidentFacets_iff.1 hσ₁
  obtain ⟨b, π, hgrid, rfl⟩ := mem_kuhnComplex_and_card_eq_iff.1 ⟨h1, h3⟩
  obtain ⟨k, hk⟩ := exists_erase_of_subset_gridKuhnSimplexFinset hgrid h2 hρcard
  -- the last partial sum is `N` on all vertices except the one opposite to the ridge
  have hlast : ∀ j : Fin (i + 1), kuhnVertex b π (k.succAbove j) (Fin.last i) = (N : ℤ) := by
    intro j
    have hmem : gridKuhnVertex hgrid (k.succAbove j) ∈ σ.image cumulativeGridPointSnoc := by
      rw [hk]
      exact Finset.mem_erase.2 ⟨fun h => Fin.succAbove_ne k j (gridKuhnVertex_injective hgrid h),
        mem_gridKuhnSimplexFinset_iff.2 ⟨_, rfl⟩⟩
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hmem
    simpa [Fin.snoc_last] using (congrFun (congrArg Subtype.val hw) (Fin.last i)).symm
  have htop := (hgrid (Fin.last (i + 1))).2 (Fin.last i)
  simp only [kuhnVertex_last] at htop
  have hk0 : k = 0 := by
    by_contra hk0
    have h := hlast 0
    rw [Fin.succAbove_of_castSucc_lt k 0 (Fin.lt_def.2 (Nat.pos_of_ne_zero
      (Fin.val_ne_zero_iff.2 hk0)))] at h
    simp only [Fin.castSucc_zero, kuhnVertex_zero] at h
    omega
  subst hk0
  have hπ0 : π 0 = Fin.last i := by
    by_contra hπ
    have h := hlast 0
    have hs := Fin.val_ne_zero_iff.2 fun h' : π.symm (Fin.last i) = 0 =>
      hπ (by rw [← h', π.apply_symm_apply])
    simp only [Fin.succAbove_zero, kuhnVertex_apply, Fin.val_succ, Fin.val_zero] at h
    split_ifs at h <;> omega
  rcases incidentFacets_erase_subset_or_eq hgrid 0 hρcard hk hσ₂ with h | ⟨hp, -⟩
  · exact hne h.symm
  · -- the other cell would leave the simplex
    have h := (hp (Fin.last (i + 1))).2 (Fin.last i)
    have h0 := hlast (Fin.last i)
    simp only [Fin.succAbove_zero, Fin.succ_last, kuhnVertex_last] at h0
    simp only [kuhnVertex_last, kuhnPartner_zero, hπ0, Pi.add_apply, Pi.single_eq_same] at h
    omega

/-- Every door leads into exactly two rooms. -/
theorem exists_other_room {c : CumulativeGridPoint d N → Fin (d + 1)}
    (hc : IsSpernerColoring d N c) {ρ : Door N} (hρ : IsDoor c ρ) :
    ∃ σ₁ σ₂ : Room N, σ₁ ≠ σ₂ ∧ ∀ σ, Incident ρ σ ↔ σ = σ₁ ∨ σ = σ₂ := by
  obtain ⟨i, ρ⟩ := ρ
  obtain ⟨hi, hρK, hdoor⟩ := hρ
  dsimp only at hi hρK hdoor
  have hridge : (kuhnComplex (i + 1) N).IsRidge (i + 1) ρ := isRidge_iff.2 ⟨hρK, hdoor.1⟩
  rcases (isWeakPseudomanifold_kuhnComplex (i + 1) N).isBoundaryRidge_or_isInteriorRidge hridge
    with hb | hb
  · -- a door in the boundary lies in the face of the next smaller dimension
    obtain ⟨j, hj⟩ := exists_weight_eq_zero_of_isBoundaryRidge_kuhnComplex hb
    have hjlast : j = Fin.last (i + 1) := by
      by_contra hne
      have : j ∈ faceLabel c (i + 1) '' (ρ : Set _) := by
        rw [hdoor.2]; exact ⟨Set.mem_univ j, hne⟩
      obtain ⟨z, hz, hzj⟩ := this
      exact isSpernerColoring_iff_ne_of_weight_eq_zero.1
        (isSpernerColoring_faceLabel hc hi) z j (hj z hz) hzj
    subst hjlast
    obtain ⟨σ', hσ'⟩ : ∃ σ' : Finset (CumulativeGridPoint i N),
        ρ = σ'.image cumulativeGridPointSnoc := by
      refine ⟨ρ.image cumulativeGridPointInit, ?_⟩
      rw [Finset.image_image]
      refine Eq.trans Finset.image_id.symm (Finset.image_congr fun z hz => ?_)
      exact (cumulativeGridPointSnoc_init_of_weight_last_eq_zero (hj z hz)).symm
    obtain ⟨-, σ, hσ, huniq⟩ := isBoundaryRidge_iff_existsUnique.1 hb
    refine ⟨⟨i + 1, σ⟩, ⟨i, σ'⟩, fun h => by simpa using congrArg Sigma.fst h, fun τ => ?_⟩
    constructor
    · intro hτ
      cases hτ with
      | facet h1 h2 h3 => exact Or.inl (by rw [huniq _ (mem_incidentFacets_iff.2 ⟨h1, h3, h2⟩)])
      | @face _ σ₁ =>
        exact Or.inr (by
          rw [Finset.image_injective (cumulativeGridPointSnoc_injective i N) hσ'])
    · rintro (rfl | rfl)
      · obtain ⟨h1, h2, h3⟩ := mem_incidentFacets_iff.1 hσ
        exact .facet h1 h3 h2
      · rw [hσ']; exact .face
  · obtain ⟨-, σ₁, σ₂, hne, hpair⟩ := isInteriorRidge_iff_exists_pair.1 hb
    refine ⟨⟨i + 1, σ₁⟩, ⟨i + 1, σ₂⟩, fun h => hne (by simpa using h), fun τ => ?_⟩
    constructor
    · intro hτ
      cases hτ with
      | @facet _ _ σ h1 h2 h3 =>
        have : σ ∈ (kuhnComplex (i + 1) N).incidentFacets (i + 1) ρ :=
          mem_incidentFacets_iff.2 ⟨h1, h3, h2⟩
        rw [hpair] at this
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      | @face _ σ =>
        exact absurd hb not_isInteriorRidge_image_snoc
    · have hmem : ∀ σ ∈ ({σ₁, σ₂} : Set _), Incident ⟨i, ρ⟩ ⟨i + 1, σ⟩ := by
        intro σ hσ
        rw [← hpair] at hσ
        obtain ⟨h1, h2, h3⟩ := mem_incidentFacets_iff.1 hσ
        exact .facet h1 h3 h2
      rintro (rfl | rfl)
      · exact hmem _ (by simp)
      · exact hmem _ (by simp)

/-! ### Rooms have at most two doors -/

/-- The cell of a room into which a door leads is a cell of the subdivision. -/
theorem LeadsInto.mem_kuhnComplex (hN : 1 ≤ N) {c : CumulativeGridPoint d N → Fin (d + 1)}
    {ρ : Door N} {i : ℕ} {σ : Finset (CumulativeGridPoint i N)} (h : LeadsInto c ρ ⟨i, σ⟩) :
    σ ∈ kuhnComplex i N ∧ σ.card = i + 1 := by
  obtain ⟨hρ, hinc⟩ := h
  cases hinc with
  | facet h1 h2 h3 => exact ⟨h1, h2⟩
  | face =>
    have hridge := isRidge_iff.2 ⟨hρ.2.1, hρ.2.2.1⟩
    exact (isBoundaryRidge_image_snoc_iff hN).1
      (((isWeakPseudomanifold_kuhnComplex (i + 1) N).isBoundaryRidge_or_isInteriorRidge
        hridge).resolve_right not_isInteriorRidge_image_snoc)

/-- The door that a room is itself: the room has all its labels and dimension less than `d`. -/
theorem leadsInto_face_iff (hN : 1 ≤ N) {c : CumulativeGridPoint d N → Fin (d + 1)}
    (hc : IsSpernerColoring d N c) {i : ℕ} {σ : Finset (CumulativeGridPoint i N)}
    (hσ : σ ∈ kuhnComplex i N) :
    LeadsInto c ⟨i, σ.image cumulativeGridPointSnoc⟩ ⟨i, σ⟩ ↔
      i < d ∧ IsPanchromatic i (faceLabel c i) σ := by
  constructor
  · rintro ⟨⟨h1, -, h2⟩, -⟩
    exact ⟨h1, (isSpernerDoor_image_snoc hc h1).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, (isRidge_iff.1 (isBoundaryRidge_iff.1 ((isBoundaryRidge_image_snoc_iff hN).2
      ⟨hσ, h2.1⟩)).1).1,
      (isSpernerDoor_image_snoc hc h1).2 h2⟩, .face⟩

/-- The doors of a room of positive dimension: the doors among the facets, and the room itself. -/
theorem leadsInto_succ_iff (hN : 1 ≤ N) {c : CumulativeGridPoint d N → Fin (d + 1)}
    (hc : IsSpernerColoring d N c) {i : ℕ} {σ : Finset (CumulativeGridPoint (i + 1) N)}
    (hσ : σ ∈ kuhnComplex (i + 1) N) (hcard : σ.card = i + 2) (x : Door N) :
    LeadsInto c x ⟨i + 1, σ⟩ ↔
      (i < d ∧ ∃ ρ ∈ facetDoors (IsSpernerDoor (i + 1) (faceLabel c (i + 1))) (i + 1) σ,
        x = ⟨i, ρ⟩) ∨
      (x = ⟨i + 1, σ.image cumulativeGridPointSnoc⟩ ∧ i + 1 < d ∧
        IsPanchromatic (i + 1) (faceLabel c (i + 1)) σ) := by
  constructor
  · intro h
    have h' := h
    obtain ⟨hx, hinc⟩ := h
    cases hinc with
    | @facet _ ρ _ h1 h2 h3 =>
      exact Or.inl ⟨hx.1, ρ, mem_facetDoors_iff.2 ⟨h3, hx.2.2.1, hx.2.2⟩, rfl⟩
    | face => exact Or.inr ⟨rfl, (leadsInto_face_iff hN hc hσ).1 h'⟩
  · rintro (⟨hi, ρ, hρ, rfl⟩ | ⟨rfl, h⟩)
    · obtain ⟨h1, h2, h3⟩ := mem_facetDoors_iff.1 hρ
      exact ⟨⟨hi, (kuhnComplex (i + 1) N).isRelLowerSet_faces.mem_of_le hσ h1
        (Finset.card_pos.1 (by rw [h2]; omega)), h3⟩, .facet hσ hcard h1⟩
    · exact (leadsInto_face_iff hN hc hσ).2 h

/-- The only room of dimension `0` is the entrance. -/
theorem eq_entrance {σ : Finset (CumulativeGridPoint 0 N)} (hσ : σ ∈ kuhnComplex 0 N) :
    (⟨0, σ⟩ : Room N) = entrance N := by
  have : σ ∈ (kuhnComplex 0 N).faces := hσ
  rw [faces_kuhnComplex_zero_dim, Set.mem_singleton_iff] at this
  rw [this, entrance]

theorem entrance_mem : ({default} : Finset (CumulativeGridPoint 0 N)) ∈ kuhnComplex 0 N := by
  change _ ∈ (kuhnComplex 0 N).faces
  rw [faces_kuhnComplex_zero_dim]
  rfl

theorem isPanchromatic_entrance (c : CumulativeGridPoint 0 N → Fin (0 + 1)) :
    IsPanchromatic 0 c {default} :=
  ⟨by simp, Set.eq_univ_of_forall fun y => ⟨default, by simp, Fin.ext (by omega)⟩⟩

/-- The entrance has exactly one door. -/
theorem leadsInto_entrance_iff (hN : 1 ≤ N) (hd : 0 < d)
    {c : CumulativeGridPoint d N → Fin (d + 1)} (hc : IsSpernerColoring d N c) (x : Door N) :
    LeadsInto c x (entrance N) ↔
      x = ⟨0, ({default} : Finset (CumulativeGridPoint 0 N)).image cumulativeGridPointSnoc⟩ := by
  constructor
  · rintro ⟨-, hinc⟩
    unfold entrance at hinc
    cases hinc with
    | face => rfl
  · rintro rfl
    exact (leadsInto_face_iff hN hc entrance_mem).2 ⟨hd, isPanchromatic_entrance _⟩

/-- A room of positive dimension with a door has exactly one door if it has dimension `d` and all
labels, and exactly two doors otherwise. -/
theorem doors_of_room (hN : 1 ≤ N) {c : CumulativeGridPoint d N → Fin (d + 1)}
    (hc : IsSpernerColoring d N c) {i : ℕ} {σ : Finset (CumulativeGridPoint (i + 1) N)} {b : Door N}
    (hb : LeadsInto c b ⟨i + 1, σ⟩) :
    (i + 1 = d ∧ IsPanchromatic (i + 1) (faceLabel c (i + 1)) σ ∧
      ∀ x, LeadsInto c x ⟨i + 1, σ⟩ ↔ x = b) ∨
    ∃ b', b' ≠ b ∧ ∀ x, LeadsInto c x ⟨i + 1, σ⟩ ↔ x = b ∨ x = b' := by
  obtain ⟨hσ, hcard⟩ := hb.mem_kuhnComplex hN
  have hiff := leadsInto_succ_iff hN hc hσ hcard
  have hid : i < d := by
    rcases (hiff b).1 hb with h | h
    · exact h.1
    · omega
  by_cases hp : IsPanchromatic (i + 1) (faceLabel c (i + 1)) σ
  · obtain ⟨ρ, hρ⟩ := Set.ncard_eq_one.1
      (ncard_facetDoors_isSpernerDoor_of_isPanchromatic (Nat.succ_pos i) hp)
    rw [hρ] at hiff
    simp only [Set.mem_singleton_iff, exists_eq_left, hid, true_and, hp, and_true] at hiff
    by_cases hd : i + 1 < d
    · right
      simp only [hd, and_true] at hiff
      have hne : (⟨i, ρ⟩ : Door N) ≠ ⟨i + 1, σ.image cumulativeGridPointSnoc⟩ := fun h => by
        simpa using congrArg Sigma.fst h
      rcases (hiff b).1 hb with rfl | rfl
      · exact ⟨_, hne.symm, hiff⟩
      · exact ⟨_, hne, fun x => (hiff x).trans or_comm⟩
    · left
      simp only [hd, and_false, or_false] at hiff
      obtain rfl := (hiff b).1 hb
      exact ⟨by omega, hp, hiff⟩
  · right
    simp only [hp, and_false, or_false, hid, true_and] at hiff
    obtain ⟨ρ, hρ, rfl⟩ := (hiff b).1 hb
    have h2 := (ncard_facetDoors_isSpernerDoor_of_not_isPanchromatic (Nat.succ_pos i) hcard
      hp).resolve_left fun h => by
        rw [Set.ncard_eq_zero (finite_facetDoors _ _ _)] at h
        exact absurd (h ▸ hρ) (Set.notMem_empty _)
    obtain ⟨ρ₁, ρ₂, hne, hpair⟩ := Set.ncard_eq_two.1 h2
    have hne' : (⟨i, ρ₁⟩ : Door N) ≠ ⟨i, ρ₂⟩ := fun h => hne (by simpa using h)
    rw [hpair] at hiff hρ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left] at hiff
    rcases hρ with rfl | rfl
    · exact ⟨_, hne'.symm, hiff⟩
    · exact ⟨_, hne', fun x => (hiff x).trans or_comm⟩

/-! ### The path -/

/-- **Kuhn's path-following algorithm.** Let the vertices of the standard subdivision of the
`d`-simplex with denominator `N ≥ 1` be labelled by `0, …, d`, such that the barycentric coordinate
of every vertex belonging to its label is positive. The path that starts at the vertex forming the
`0`-dimensional face, passes from cell to cell through common facets with the labels `0, …, i`
(where `i` is their dimension), and enters the next larger or smaller face where such a facet is a
cell of the smaller face, is determined in every step (`TopComb.IsDoorPath`), visits no cell twice,
and ends in a `d`-dimensional cell with all labels `0, …, d`.

H. W. Kuhn, *Simplicial approximation of fixed points*, Proc. Nat. Acad. Sci. U.S.A. 61 (1968),
1238–1242. -/
theorem exists_isDoorPath (hN : 1 ≤ N) {c : CumulativeGridPoint d N → Fin (d + 1)}
    (hc : IsSpernerColoring d N c) :
    ∃ (M : ℕ) (room : ℕ → Room N) (door : ℕ → Door N) (σ : Finset (CumulativeGridPoint d N)),
      IsDoorPath (LeadsInto c) (entrance N) M room door ∧ room M = ⟨d, σ⟩ ∧
      σ ∈ kuhnComplex d N ∧ IsPanchromatic d c σ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, fun _ => entrance N, fun _ => ⟨0, ∅⟩, {default}, ⟨rfl, fun j hj k hk _ => by omega,
      fun k hk => by omega, fun k hk => by omega, fun b => ?_⟩, rfl, entrance_mem,
      isPanchromatic_entrance c⟩
    simp only [lt_irrefl, false_and, iff_false]
    exact fun h => absurd h.1.1 (Nat.not_lt_zero _)
  have hfin : {a | ∃ b, LeadsInto c b a}.Finite := by
    refine ((Set.finite_Iic d).sigma (t := fun _ => Set.univ) fun i _ => Set.toFinite _).subset ?_
    rintro ⟨i, σ⟩ ⟨b, hb⟩
    refine ⟨?_, Set.mem_univ _⟩
    have := hb.1.1
    cases hb.2 with
    | facet h1 h2 h3 => exact this
    | face => exact this.le
  obtain ⟨M, room, door, hM, hpath⟩ := TopComb.exists_isDoorPath (R := LeadsInto c)
    (a₀ := entrance N) hfin
    (fun b a hb => by
      obtain ⟨σ₁, σ₂, hne, hiff⟩ := exists_other_room hc hb.1
      have hiff' : ∀ x, LeadsInto c b x ↔ x = σ₁ ∨ x = σ₂ := fun x =>
        ⟨fun h => (hiff x).1 h.2, fun h => ⟨hb.1, (hiff x).2 h⟩⟩
      rcases (hiff' a).1 hb with rfl | rfl
      · exact ⟨σ₂, hne.symm, hiff'⟩
      · exact ⟨σ₁, hne, fun x => (hiff' x).trans or_comm⟩)
    (fun b a hb => by
      obtain ⟨_ | i, σ⟩ := a
      · have he := eq_entrance (hb.mem_kuhnComplex hN).1
        change ∃ b', ∀ x, LeadsInto c x (⟨0, σ⟩ : Room N) ↔ _
        rw [he]
        replace hb : LeadsInto c b (entrance N) := he ▸ hb
        have h := leadsInto_entrance_iff hN hd hc
        obtain rfl := (h b).1 hb
        exact ⟨_, fun x => (h x).trans (or_self_iff).symm⟩
      · rcases doors_of_room hN hc hb with ⟨-, -, h⟩ | ⟨b', -, h⟩
        · exact ⟨b, fun x => (h x).trans (or_self_iff).symm⟩
        · exact ⟨b', h⟩)
    ⟨_, leadsInto_entrance_iff hN hd hc⟩
  have hlast := (hpath.last_iff _).2 ⟨hM, rfl⟩
  generalize hroom : room M = a at hlast
  obtain ⟨_ | i, σ⟩ := a
  · rw [eq_entrance (hlast.mem_kuhnComplex hN).1, ← hpath.start] at hroom
    exact absurd (hpath.injOn M le_rfl 0 (Nat.zero_le _) hroom) (by omega)
  · rcases doors_of_room hN hc hlast with ⟨rfl, hp, -⟩ | ⟨b', hb', h⟩
    · rw [faceLabel_self] at hp
      exact ⟨M, room, door, σ, hpath, hroom, (hlast.mem_kuhnComplex hN).1, hp⟩
    · have := (h b').2 (Or.inr rfl)
      rw [← hroom, hpath.last_iff] at this
      exact absurd this.2 hb'

/-! ### Approximate fixed points -/

/-- The barycentric coordinates of the vertices of the subdivision lie in the simplex. -/
theorem kuhnToSimplex_mem_simplex (hN : 1 ≤ N) (z : CumulativeGridPoint d N) :
    kuhnToSimplex z ∈ simplex (Fin (d + 1)) :=
  ⟨kuhnToSimplex_nonneg z, sum_kuhnToSimplex hN z⟩

/-- The labels of a map `f` of the simplex to itself: the label `i` of the vertex `x` satisfies
`x_i > 0` and `f(x)_i ≤ x_i`. -/
def IsLabellingOf (f : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    (c : CumulativeGridPoint d N → Fin (d + 1)) : Prop :=
  ∀ z, 0 < kuhnToSimplex z (c z) ∧ f (kuhnToSimplex z) (c z) ≤ kuhnToSimplex z (c z)

theorem IsLabellingOf.isSpernerColoring (hN : 1 ≤ N) {f : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ}
    {c : CumulativeGridPoint d N → Fin (d + 1)} (hc : IsLabellingOf f c) :
    IsSpernerColoring d N c := fun z => by
  have h := (hc z).1
  rw [kuhnToSimplex_apply, div_pos_iff_of_pos_right (by exact_mod_cast hN)] at h
  exact_mod_cast h

/-- Every map of the simplex to itself has such a labelling. -/
theorem exists_isLabellingOf (hN : 1 ≤ N) {f : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ}
    (hf : Set.MapsTo f (simplex (Fin (d + 1))) (simplex (Fin (d + 1)))) :
    ∃ c : CumulativeGridPoint d N → Fin (d + 1), IsLabellingOf f c := by
  suffices h : ∀ z : CumulativeGridPoint d N, ∃ i, 0 < kuhnToSimplex z i ∧
      f (kuhnToSimplex z) i ≤ kuhnToSimplex z i from
    ⟨fun z => (h z).choose, fun z => (h z).choose_spec⟩
  intro z
  have hx := kuhnToSimplex_mem_simplex hN z
  have hy := hf hx
  by_contra! h
  have hle : ∀ i, kuhnToSimplex z i ≤ f (kuhnToSimplex z) i := fun i => by
    rcases (hx.1 i).lt_or_eq with h0 | h0
    · exact (h i h0).le
    · rw [← h0]; exact hy.1 i
  obtain ⟨i, hi⟩ : ∃ i, 0 < kuhnToSimplex z i := by
    by_contra! h0
    have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => h0 i
    rw [hx.2] at this
    linarith
  have := Finset.sum_lt_sum (fun i (_ : i ∈ Finset.univ) => hle i) ⟨i, Finset.mem_univ i, h i hi⟩
  rw [hx.2, hy.2] at this
  exact lt_irrefl _ this

/-- **Fully labelled cells approximate fixed points.** Let `f` be a continuous map of the simplex to
itself and `ε > 0`. If `N` is large, then every point `x` of a cell with all labels, for a
labelling of `f`, satisfies `|f(x)_i − x_i| ≤ ε` for all `i`.

H. W. Kuhn, *Simplicial approximation of fixed points*, Proc. Nat. Acad. Sci. U.S.A. 61 (1968). -/
theorem exists_forall_abs_sub_le {f : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ}
    (hcont : ContinuousOn f (simplex (Fin (d + 1))))
    (hf : Set.MapsTo f (simplex (Fin (d + 1))) (simplex (Fin (d + 1))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N, 1 ≤ N → N₀ ≤ N → ∀ c : CumulativeGridPoint d N → Fin (d + 1),
      IsLabellingOf f c → ∀ σ ∈ kuhnComplex d N, IsPanchromatic d c σ →
        ∀ x ∈ convexHull ℝ (kuhnToSimplex '' (σ : Set (CumulativeGridPoint d N))),
          ∀ i, |f x i - x i| ≤ ε := by
  let η : ℝ := ε / (2 * (d + 1))
  have hη : 0 < η := by positivity
  have hηε : (d + 1) * (2 * η) = ε := by simp only [η]; field_simp
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((compact_simplex (Fin (d + 1))).uniformContinuousOn_of_continuous hcont) η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (lt_min hδ hη)
  refine ⟨N₀ + 1, fun N hN hNN c hc σ hσ hp x hx i => ?_⟩
  have hmesh : (1 : ℝ) / N < min δ η := by
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hN₀
    exact_mod_cast hNN
  obtain ⟨b, π, hgrid, rfl⟩ := mem_kuhnComplex_and_card_eq_iff.1 ⟨hσ, hp.1⟩
  have hsub : kuhnToSimplex '' (gridKuhnSimplexFinset hgrid : Set (CumulativeGridPoint d N)) ⊆
      simplex (Fin (d + 1)) := by
    rintro _ ⟨z, -, rfl⟩; exact kuhnToSimplex_mem_simplex hN z
  have hxS : x ∈ simplex (Fin (d + 1)) := convexHull_min hsub (convex_simplex _) hx
  -- all points of the cell are close to its vertices
  have hdist : ∀ v ∈ gridKuhnSimplexFinset hgrid, dist x (kuhnToSimplex v) ≤ 1 / N := by
    intro v hv
    refine convexHull_min ?_ (convex_closedBall (kuhnToSimplex v) (1 / (N : ℝ))) hx
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨k, rfl⟩ := mem_gridKuhnSimplexFinset_iff.1 hw
    obtain ⟨l, rfl⟩ := mem_gridKuhnSimplexFinset_iff.1 hv
    rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
    exact fun j => abs_kuhnToSimplex_gridKuhnVertex_sub_le hN hgrid k l j
  have hupper : ∀ j, f x j - x j ≤ 2 * η := by
    intro j
    obtain ⟨v, hv, hvj⟩ := hp.exists_mem_color_eq j
    have h1 := hdist v hv
    have h2 := hunif x hxS _ (kuhnToSimplex_mem_simplex hN v)
      (h1.trans_lt (hmesh.trans_le (min_le_left _ _)))
    have h3 := (hc v).2
    rw [hvj] at h3
    have h4 := (abs_le.1 ((dist_le_pi_dist x (kuhnToSimplex v) j).trans h1)).1
    have h5 := (abs_le.1 ((dist_le_pi_dist (f x) (f (kuhnToSimplex v)) j).trans h2.le)).2
    have h6 := hmesh.trans_le (min_le_right _ _)
    linarith
  have hsum : ∑ j, (f x j - x j) = 0 := by
    rw [Finset.sum_sub_distrib, (hf hxS).2, hxS.2, sub_self]
  rw [abs_le]
  constructor
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
    have := Finset.sum_le_card_nsmul (Finset.univ.erase i) _ _ fun j _ => hupper j
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.add_sub_cancel,
      nsmul_eq_mul] at this
    nlinarith
  · have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [hupper i]

/-- **Approximation of fixed points by Kuhn's algorithm.** Let `f` be a continuous map of the
`d`-simplex to itself and `ε > 0`. For all large `N`, the vertices of the standard subdivision with
denominator `N` have a labelling with `f(x)_{c x} ≤ x_{c x}` and `x_{c x} > 0`, and for every such
labelling the path that starts at the vertex forming the `0`-dimensional face, with every step
forced and without repetition, ends in a cell all of whose points `x` satisfy
`|f(x)_i − x_i| ≤ ε` for all `i`.

H. W. Kuhn, *Simplicial approximation of fixed points*, Proc. Nat. Acad. Sci. U.S.A. 61 (1968),
1238–1242. -/
theorem exists_path_to_approximate_fixed_point {f : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ}
    (hcont : ContinuousOn f (simplex (Fin (d + 1))))
    (hf : Set.MapsTo f (simplex (Fin (d + 1))) (simplex (Fin (d + 1))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N, 1 ≤ N → N₀ ≤ N →
      (∃ c : CumulativeGridPoint d N → Fin (d + 1), IsLabellingOf f c) ∧
      ∀ c : CumulativeGridPoint d N → Fin (d + 1), IsLabellingOf f c →
        ∃ (M : ℕ) (room : ℕ → Room N) (door : ℕ → Door N) (σ : Finset (CumulativeGridPoint d N)),
          IsDoorPath (LeadsInto c) (entrance N) M room door ∧ room M = ⟨d, σ⟩ ∧
          σ ∈ kuhnComplex d N ∧ IsPanchromatic d c σ ∧
          ∀ x ∈ convexHull ℝ (kuhnToSimplex '' (σ : Set (CumulativeGridPoint d N))),
            ∀ i, |f x i - x i| ≤ ε := by
  obtain ⟨N₀, h⟩ := exists_forall_abs_sub_le hcont hf hε
  refine ⟨N₀, fun N hN hNN => ⟨exists_isLabellingOf hN hf, fun c hc => ?_⟩⟩
  obtain ⟨M, room, door, σ, h1, h2, h3, h4⟩ := exists_isDoorPath hN (hc.isSpernerColoring hN)
  exact ⟨M, room, door, σ, h1, h2, h3, h4, h N hN hNN c hc σ h3 h4⟩

end TopComb.KuhnAlgorithm
