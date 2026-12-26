module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card

/-!
# Arrangements of pseudolines by the sign vectors of their vertices

An arrangement of pseudolines in the projective plane lifts to an arrangement of pseudocircles in
the sphere. Each line `e` has two sides there, and a vertex `X` of the arrangement has a sign `X e`,
which is zero if the vertex is on the line `e`. This file describes such arrangements by the set
`𝒱` of the sign vectors of the vertices.

* `OrdinaryPoints.IsSignSystem 𝒱`: the axioms. Two lines have exactly two common vertices, `X` and
  `-X`; every vertex is on two lines; and if a line `f` separates two vertices `X`, `Y` of a line
  `i` then the common vertex of `i` and `f` is between `X` and `Y`.
* `OrdinaryPoints.Conf X Y`: no line separates `X` and `Y`.
* `IsSignSystem.exists_last`: on a line `i` with a point `Z` at infinity, i.e. on the line `g`,
  there is a last vertex before `Z`. Here the affine part is the set of the vertices with `X g = 1`.

The vertices of a simple oriented matroid of rank three satisfy the axioms
(`TopComb.OrdinaryPoints.isSignSystem_vertices`).
-/

@[expose] public section

namespace TopComb.OrdinaryPoints

/-! ### Signs -/

/-- The sign `v` at a point between two points with the signs `x` and `y`. Nothing is required if
`x` and `y` are opposite. -/
def SignBetween (x y v : SignType) : Prop :=
  (x = 0 ∧ v = y) ∨ (y = 0 ∧ v = x) ∨ (x = y ∧ v = x) ∨ (x ≠ 0 ∧ y = -x)

/-- The sign `v` at a point of the half-open segment from a point with the sign `x` to a point with
the sign `z`. -/
def SignSegment (x z v : SignType) : Prop := v = x ∨ (x = 0 ∧ v = z) ∨ (x ≠ 0 ∧ z = -x)

/-- The signs `x` and `z` are not opposite. -/
def SignConf (x z : SignType) : Prop := x = 0 ∨ z = 0 ∨ x = z

theorem sign_eq_zero_of_eq_neg {s : SignType} (h : s = -s) : s = 0 := by decide +revert

theorem sign_eq_zero_of_neg {s : SignType} (h : -s = 0) : s = 0 := by decide +revert

theorem sign_neg_zero : -(0 : SignType) = 0 := by decide

theorem sign_one_ne_zero : (1 : SignType) ≠ 0 := by decide

theorem sign_eq_or_eq_neg {s t : SignType} (hs : s ≠ 0) (ht : t ≠ 0) : t = s ∨ t = -s := by
  decide +revert

/-- Case distinctions on signs. -/
macro "signs" : tactic => `(tactic| grind [SignBetween, SignSegment, SignConf,
  → sign_eq_zero_of_eq_neg, → sign_eq_zero_of_neg, sign_neg_zero, sign_one_ne_zero, neg_neg])

variable {E : Type*} {𝒱 : Set (E → SignType)}

/-- No line separates `X` and `Y`. -/
def Conf (X Y : E → SignType) : Prop := ∀ e, SignConf (X e) (Y e)

theorem Conf.symm {X Y : E → SignType} (h : Conf X Y) : Conf Y X := fun e => by
  have := h e
  signs

theorem Conf.neg {X Y : E → SignType} (h : Conf X Y) : Conf (-X) (-Y) := fun e => by
  have := h e
  simp only [Pi.neg_apply]
  signs

/-- **Arrangements of pseudolines**, by the sign vectors of their vertices. -/
structure IsSignSystem (𝒱 : Set (E → SignType)) : Prop where
  /-- The vertices come in antipodal pairs. -/
  neg_mem : ∀ {X}, X ∈ 𝒱 → -X ∈ 𝒱
  /-- Two lines have a common vertex. -/
  exists_meet : ∀ {i j}, i ≠ j → ∃ X ∈ 𝒱, X i = 0 ∧ X j = 0
  /-- Two lines have only one pair of common vertices. -/
  eq_or_eq_neg : ∀ {X Y i j}, X ∈ 𝒱 → Y ∈ 𝒱 → i ≠ j → X i = 0 → X j = 0 → Y i = 0 → Y j = 0 →
    Y = X ∨ Y = -X
  /-- Every vertex is on two lines. -/
  exists_ne : ∀ {X}, X ∈ 𝒱 → ∀ i, ∃ j, j ≠ i ∧ X j = 0
  /-- No vertex is on all lines. -/
  exists_ne_zero : ∀ {X}, X ∈ 𝒱 → ∃ e, X e ≠ 0
  /-- If `f` separates two vertices of the line `i`, then `f` meets `i` between them. -/
  elim : ∀ {X Y i f}, X ∈ 𝒱 → Y ∈ 𝒱 → X i = 0 → Y i = 0 → X f ≠ 0 → Y f = -X f → Y ≠ -X →
    ∃ V ∈ 𝒱, V i = 0 ∧ V f = 0 ∧ ∀ e, SignBetween (X e) (Y e) (V e)

namespace IsSignSystem

variable {X Y Z V W : E → SignType} {i j f g m : E} {s : SignType}

/-- A vertex is determined by two lines and a sign. -/
theorem eq_of_sign (h : IsSignSystem 𝒱) (hX : X ∈ 𝒱) (hY : Y ∈ 𝒱) (hij : i ≠ j) (h1 : X i = 0)
    (h2 : X j = 0) (h3 : Y i = 0) (h4 : Y j = 0) (h5 : X g ≠ 0) (h6 : Y g = X g) : Y = X := by
  rcases h.eq_or_eq_neg hX hY hij h1 h2 h3 h4 with h | rfl
  · exact h
  · rw [Pi.neg_apply] at h6
    signs

/-- Two lines have a common vertex with a given sign. -/
theorem exists_meet_sign (h : IsSignSystem 𝒱) (hij : i ≠ j) (hs : s ≠ 0)
    (hg : ∀ X ∈ 𝒱, X i = 0 → X j = 0 → X g ≠ 0) : ∃ X ∈ 𝒱, X i = 0 ∧ X j = 0 ∧ X g = s := by
  obtain ⟨X, hX, h1, h2⟩ := h.exists_meet hij
  rcases sign_eq_or_eq_neg hs (hg X hX h1 h2) with h3 | h3
  · exact ⟨X, hX, h1, h2, h3⟩
  · exact ⟨-X, h.neg_mem hX, by simp [h1], by simp [h2], by simp [h3]⟩

/-- If `f` separates two vertices of the affine part, or a vertex and a point at infinity, of the
line `i`, then there is a vertex of the affine part between them on `f`. -/
theorem exists_between (h : IsSignSystem 𝒱) (hX : X ∈ 𝒱) (hY : Y ∈ 𝒱) (h1 : X i = 0) (h2 : Y i = 0)
    (h3 : X f ≠ 0) (h4 : Y f = -X f) (hs : s ≠ 0) (h5 : X g = s) (h6 : Y g = 0 ∨ Y g = s) :
    ∃ V ∈ 𝒱, V i = 0 ∧ V f = 0 ∧ V g = s ∧ ∀ e, SignBetween (X e) (Y e) (V e) := by
  obtain ⟨V, hV, h7, h8, h9⟩ := h.elim hX hY h1 h2 h3 h4 fun h7 => by
    rw [h7, Pi.neg_apply] at h6
    signs
  exact ⟨V, hV, h7, h8, by have := h9 g; signs, h9⟩

/-- The signs of the vertex on `f` if `f` separates two points of the line `i`. -/
theorem between (h : IsSignSystem 𝒱) (hX : X ∈ 𝒱) (hY : Y ∈ 𝒱) (hV : V ∈ 𝒱) (h1 : X i = 0)
    (h2 : Y i = 0) (h3 : X f ≠ 0) (h4 : Y f = -X f) (hs : s ≠ 0) (h5 : X g = s)
    (h6 : Y g = 0 ∨ Y g = s) (h7 : V i = 0) (h8 : V f = 0) (h9 : V g = s) (e : E) :
    SignBetween (X e) (Y e) (V e) := by
  obtain ⟨W, hW, h10, h11, h12, h13⟩ := h.exists_between hX hY h1 h2 h3 h4 hs h5 h6
  have hif : i ≠ f := fun h14 => h3 (h14 ▸ h1)
  rw [h.eq_of_sign (g := g) hW hV hif h10 h11 h7 h8 (h12 ▸ hs) (h9.trans h12.symm)]
  exact h13 e

/-- The direction from a vertex `X` to a vertex `V` of the affine part, on a line `i`. -/
theorem exists_direction (h : IsSignSystem 𝒱) (hX : X ∈ 𝒱) (hV : V ∈ 𝒱) (h1 : X i = 0)
    (h2 : V i = 0) (hs : s ≠ 0) (h3 : X g = s) (h4 : V g = s) (hne : V ≠ X) :
    ∃ Z ∈ 𝒱, Z i = 0 ∧ Z g = 0 ∧ ∀ e, SignBetween (V e) (-X e) (Z e) :=
  h.elim hV (h.neg_mem hX) h2 (by simp [h1]) (h4 ▸ hs) (by simp [h3, h4]) fun h5 =>
    hne (neg_injective h5).symm

/-- **Nothing is beyond the last vertex.** If `X` is the last vertex on the line `i` before the
point `Z` at infinity and the line `f` passes through `X`, then no vertex of `i` is on the same side
of `f` as `Z`. -/
theorem not_beyond (h : IsSignSystem 𝒱) (hX : X ∈ 𝒱) (hV : V ∈ 𝒱) (hZ : Z ∈ 𝒱) (h1 : X i = 0)
    (h2 : V i = 0) (h3 : Z i = 0) (hs : s ≠ 0) (h4 : X g = s) (h5 : V g = s) (h6 : Z g = 0)
    (hc : Conf X Z) (h7 : X f = 0) (h8 : Z f ≠ 0) : V f ≠ Z f := fun h9 => by
  have hne : V ≠ X := fun h10 => h8 (by rw [← h9, h10, h7])
  have hig : i ≠ g := fun h10 => hs (by rw [← h4, ← h10, h1])
  obtain ⟨U, hU, h10, h11, h12⟩ := h.exists_direction hX hV h1 h2 hs h4 h5 hne
  have h13 : U = Z := h.eq_of_sign (g := f) hZ hU hig h3 h6 h10 h11 h8 (by
    have := h12 f
    signs)
  obtain ⟨m, hm, h14⟩ := h.exists_ne hV i
  have h15 : X m ≠ 0 := fun h15 => hne
    (h.eq_of_sign (g := g) hX hV hm.symm h1 h15 h2 h14 (h4 ▸ hs) (h5.trans h4.symm))
  have h16 := h12 m
  have h17 := hc m
  rw [h13] at h16
  signs

/-- On a line `i`, all vertices of the affine part are on the same side of a line `m` that is
parallel to `i`. -/
theorem eq_of_parallel (h : IsSignSystem 𝒱) (hX : X ∈ 𝒱) (hV : V ∈ 𝒱) (hZ : Z ∈ 𝒱) (h1 : X i = 0)
    (h2 : V i = 0) (h3 : Z i = 0) (hs : s ≠ 0) (h4 : X g = s) (h5 : V g = s) (h6 : Z g = 0)
    (h7 : Z m = 0) : V m = X m := by
  by_cases hne : V = X
  · rw [hne]
  have hig : i ≠ g := fun h10 => hs (by rw [← h4, ← h10, h1])
  obtain ⟨U, hU, h10, h11, h12⟩ := h.exists_direction hX hV h1 h2 hs h4 h5 hne
  have h13 := h12 m
  rcases h.eq_or_eq_neg hZ hU hig h3 h6 h10 h11 with rfl | rfl
  · signs
  · rw [Pi.neg_apply] at h13
    signs

/-- **The last vertex on a line.** Let `X` be a vertex of the affine part on the line `i`, and let
`Z` be the point of `i` at infinity. There is a vertex `V` on `i` between `X` and `Z` such that no
line separates `V` and `Z`. -/
theorem exists_last [Finite E] (h : IsSignSystem 𝒱) (hs : s ≠ 0) (hZ : Z ∈ 𝒱) (h2 : Z i = 0)
    (h4 : Z g = 0) : ∀ X ∈ 𝒱, X i = 0 → X g = s →
    ∃ V ∈ 𝒱, V i = 0 ∧ V g = s ∧ Conf V Z ∧ ∀ e, SignSegment (X e) (Z e) (V e) := by
  suffices ∀ n, ∀ X ∈ 𝒱, X i = 0 → X g = s → {e | X e ≠ 0 ∧ Z e = -X e}.ncard = n →
      ∃ V ∈ 𝒱, V i = 0 ∧ V g = s ∧ Conf V Z ∧ ∀ e, SignSegment (X e) (Z e) (V e) from
    fun X hX h1 h3 => this _ X hX h1 h3 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro X hX h1 h3 rfl
    by_cases h5 : ∃ f, X f ≠ 0 ∧ Z f = -X f
    · obtain ⟨f, h6, h7⟩ := h5
      obtain ⟨V, hV, h8, h9, h10, h11⟩ := h.exists_between hX hZ h1 h2 h6 h7 hs h3 (Or.inl h4)
      have hlt : {e | V e ≠ 0 ∧ Z e = -V e}.ncard < {e | X e ≠ 0 ∧ Z e = -X e}.ncard := by
        refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset fun e he => ?_).2
          ⟨f, ⟨h6, h7⟩, fun he => he.1 h9⟩) (Set.toFinite _)
        have := h11 e
        simp only [Set.mem_ofPred_eq] at he ⊢
        signs
      obtain ⟨W, hW, h12, h13, h14, h15⟩ := ih _ hlt V hV h8 h10 rfl
      refine ⟨W, hW, h12, h13, h14, fun e => ?_⟩
      have h16 := h11 e
      have h17 := h15 e
      signs
    · push Not at h5
      refine ⟨X, hX, h1, h3, fun e => ?_, fun e => Or.inl rfl⟩
      have := h5 e
      rcases eq_or_ne (X e) 0 with h6 | h6
      · exact Or.inl h6
      · refine Or.inr ((eq_or_ne (Z e) 0).imp_right fun h7 => ?_)
        rcases sign_eq_or_eq_neg h6 h7 with h8 | h8
        exacts [h8.symm, (this h6 h8).elim]

/-- The last vertex on a line is unique. -/
theorem last_unique (h : IsSignSystem 𝒱) (hX : X ∈ 𝒱) (hV : V ∈ 𝒱) (hZ : Z ∈ 𝒱) (h1 : X i = 0)
    (h2 : V i = 0) (h3 : Z i = 0) (hs : s ≠ 0) (h4 : X g = s) (h5 : V g = s) (h6 : Z g = 0)
    (hc : Conf X Z) (hc' : Conf V Z) : V = X := by
  by_contra hne
  have hig : i ≠ g := fun h10 => hs (by rw [← h4, ← h10, h1])
  obtain ⟨m, hm, h7⟩ := h.exists_ne hX i
  have h8 : Z m ≠ 0 := fun h8 => by
    rcases h.eq_or_eq_neg hX hZ hm.symm h1 h7 h3 h8 with rfl | rfl
    · exact hs (h4.symm.trans h6)
    · rw [Pi.neg_apply] at h6
      signs
  have h9 : V m ≠ 0 := fun h9 => hne
    (h.eq_of_sign (g := g) hX hV hm.symm h1 h7 h2 h9 (h4 ▸ hs) (h5.trans h4.symm))
  refine h.not_beyond hX hV hZ h1 h2 h3 hs h4 h5 h6 hc h7 h8 ?_
  have := hc' m
  signs

/-- **The middle line at a vertex.** Let `e` be a vertex of the affine part, and let `P` and `R` be
points at infinity that no line separates from `e`. If a line `m` through `e` separates `P` and `R`,
then no line is parallel to `m`. -/
theorem not_parallel_of_middle (h : IsSignSystem 𝒱) {e P R M : E → SignType} (he : e ∈ 𝒱)
    (hP : P ∈ 𝒱) (hR : R ∈ 𝒱) (hM : M ∈ 𝒱) (hs : s ≠ 0) (h1 : e g = s) (h2 : P g = 0)
    (h3 : R g = 0) (h4 : M g = 0) (hPe : Conf e P) (hRe : Conf e R) (h5 : e m = 0) (h6 : P m ≠ 0)
    (h7 : R m = -P m) (h8 : R ≠ -P) (h9 : M m = 0) {m' : E} (h10 : M m' = 0) :
    m' = m ∨ m' = g := by
  by_contra! hne
  have hmg : m ≠ g := fun h11 => hs (by rw [← h1, ← h11, h5])
  have h11 : e m' ≠ 0 := fun h11 => by
    rcases h.eq_or_eq_neg he hM hne.1.symm h5 h11 h9 h10 with rfl | rfl
    · exact hs (h1.symm.trans h4)
    · rw [Pi.neg_apply] at h4
      signs
  obtain ⟨V, hV, h12, h13, h14⟩ := h.elim hP hR h2 h3 h6 h7 h8
  have h15 : V m' = 0 := by
    rcases h.eq_or_eq_neg hM hV hmg.symm h4 h9 h12 h13 with rfl | rfl
    · exact h10
    · simp [h10]
  have h16 : P m' ≠ 0 := fun h16 => by
    rcases h.eq_or_eq_neg hM hP hne.2 h10 h4 h16 h2 with rfl | rfl
    · exact h6 h9
    · exact h6 (by simp [h9])
  have h17 := h14 m'
  have h18 := hPe m'
  have h19 := hRe m'
  signs

end IsSignSystem

end TopComb.OrdinaryPoints
