module

public import TopComb.OrdinaryPoints.SignSystems
public import Mathlib.Order.WellFounded

/-!
# Search for a vertex whose lines have no further vertices

Let `𝒱` be a sign system (`TopComb.OrdinaryPoints.IsSignSystem`), i.e. an arrangement of
pseudolines, let `g` be the line at infinity and let `a` be another line. The lines that are not
parallel to `a` have one end on each side of `a`. The ends on the side with the sign `σ` have an
order, by the position of the points at infinity, and for parallel lines by the position of the
lines.

* `OrdinaryPoints.Rays`: for each line `i` that is not parallel to `a`, the end `Z i` at infinity on
  the side `σ` of `a` and the last vertex `w i` before this end.
* `OrdinaryPoints.Rays.Before i j`: the order of the ends.
* `OrdinaryPoints.Rays.exists_free`: **the search lemma**. Let `w i₀` be on the side `σ` of `a`, and
  let the ends of all other lines through `w i₀` be after the end of `i₀`. Then there is a vertex on
  the side `σ` that is the last vertex of all lines through it (except for a parallel of `a`), and
  the ends of these lines are not before the end of `i₀`.
-/

@[expose] public section

namespace TopComb.OrdinaryPoints

variable {E : Type*} {𝒱 : Set (E → SignType)}

/-- The ends of the lines on one side of the line `a`. The vertex `N` at infinity is on `a`. For a
line `i` that is not parallel to `a` the point `Z i` at infinity is the end on the side `σ`, and
`w i` is the last vertex of `i` before this end. -/
structure Rays (𝒱 : Set (E → SignType)) (g a : E) (σ : SignType) (N : E → SignType)
    (Z w : E → E → SignType) : Prop where
  /-- The axioms of a sign system. -/
  sys : IsSignSystem 𝒱
  /-- The line `a` is not the line at infinity. -/
  ne : a ≠ g
  /-- The side of `a`. -/
  σ_ne : σ ≠ 0
  /-- The end of `a`. -/
  N_mem : N ∈ 𝒱
  /-- The end of `a` is at infinity. -/
  N_g : N g = 0
  /-- The end of `a` is on `a`. -/
  N_a : N a = 0
  /-- The end of a line. -/
  Z_mem : ∀ {i}, N i ≠ 0 → Z i ∈ 𝒱
  /-- The end of a line is on the line. -/
  Z_self : ∀ {i}, N i ≠ 0 → Z i i = 0
  /-- The end of a line is at infinity. -/
  Z_g : ∀ {i}, N i ≠ 0 → Z i g = 0
  /-- The end of a line is on the side `σ` of `a`. -/
  Z_a : ∀ {i}, N i ≠ 0 → Z i a = σ
  /-- The last vertex of a line. -/
  w_mem : ∀ {i}, N i ≠ 0 → w i ∈ 𝒱
  /-- The last vertex is on the line. -/
  w_self : ∀ {i}, N i ≠ 0 → w i i = 0
  /-- The last vertex is in the affine part. -/
  w_g : ∀ {i}, N i ≠ 0 → w i g = 1
  /-- There is no line between the last vertex and the end. -/
  conf : ∀ {i}, N i ≠ 0 → Conf (w i) (Z i)

theorem IsSignSystem.exists_rays [Finite E] (h : IsSignSystem 𝒱) {g a : E} {σ : SignType}
    {N : E → SignType} (hag : a ≠ g) (hσ : σ ≠ 0) (hN : N ∈ 𝒱) (hNg : N g = 0) (hNa : N a = 0) :
    ∃ Z w, Rays 𝒱 g a σ N Z w := by
  have key : ∀ i, ∃ Z w : E → SignType, N i ≠ 0 → Z ∈ 𝒱 ∧ Z i = 0 ∧ Z g = 0 ∧ Z a = σ ∧ w ∈ 𝒱 ∧
      w i = 0 ∧ w g = 1 ∧ Conf w Z := by
    intro i
    by_cases hi : N i = 0
    · exact ⟨N, N, fun h => (h hi).elim⟩
    have hig : i ≠ g := fun h => hi (h ▸ hNg)
    have hia : i ≠ a := fun h => hi (h ▸ hNa)
    have h1 : ∀ X ∈ 𝒱, X g = 0 → X a = 0 → X i ≠ 0 := fun X hX h2 h3 h4 => by
      rcases h.eq_or_eq_neg hX hN hag.symm h2 h3 hNg hNa with rfl | rfl
      · exact hi h4
      · exact hi (by simp [h4])
    obtain ⟨Z, hZ, h2, h3, h4⟩ := h.exists_meet_sign (g := a) hig hσ
      fun X hX h2 h3 h4 => h1 X hX h3 h4 h2
    obtain ⟨X, hX, h5, h6, h7⟩ := h.exists_meet_sign (g := g) hia one_ne_zero
      fun X hX h2 h3 h4 => h1 X hX h4 h3 h2
    obtain ⟨w, hw, h8, h9, h10, -⟩ := h.exists_last one_ne_zero hZ h2 h3 X hX h5 h7
    exact ⟨Z, w, fun _ => ⟨hZ, h2, h3, h4, hw, h8, h9, h10⟩⟩
  choose Z w hZ using key
  exact ⟨Z, w, h, hag, hσ, hN, hNg, hNa, fun h => (hZ _ h).1, fun h => (hZ _ h).2.1,
    fun h => (hZ _ h).2.2.1, fun h => (hZ _ h).2.2.2.1, fun h => (hZ _ h).2.2.2.2.1,
    fun h => (hZ _ h).2.2.2.2.2.1, fun h => (hZ _ h).2.2.2.2.2.2.1,
    fun h => (hZ _ h).2.2.2.2.2.2.2⟩

namespace Rays

variable {g a : E} {σ : SignType} {N : E → SignType} {Z w : E → E → SignType} {i j m : E}

/-- The sign at the line `i` of the end of the line `j`; for parallel lines, the sign of the
vertices of `j`. -/
def endSign (Z w : E → E → SignType) (i j : E) : SignType := if Z j i = 0 then w j i else Z j i

/-- The end of `j` is after the end of `i`, i.e. on the same side of `i` as `N`. -/
def Before (N : E → SignType) (Z w : E → E → SignType) (i j : E) : Prop :=
  N i ≠ 0 ∧ N j ≠ 0 ∧ i ≠ j ∧ endSign Z w i j = N i

theorem ne_g (h : Rays 𝒱 g a σ N Z w) (hi : N i ≠ 0) : i ≠ g := fun h1 => hi (h1 ▸ h.N_g)

/-- Two lines that are parallel to each other have the same end. -/
theorem Z_eq (h : Rays 𝒱 g a σ N Z w) (hi : N i ≠ 0) (hj : N j ≠ 0) (h1 : Z j i = 0) :
    Z i = Z j :=
  h.sys.eq_of_sign (g := a) (h.Z_mem hj) (h.Z_mem hi) (h.ne_g hi) h1 (h.Z_g hj) (h.Z_self hi)
    (h.Z_g hi) (by rw [h.Z_a hj]; exact h.σ_ne) (by rw [h.Z_a hi, h.Z_a hj])

theorem Z_eq_zero_comm (h : Rays 𝒱 g a σ N Z w) (hi : N i ≠ 0) (hj : N j ≠ 0) (h1 : Z j i = 0) :
    Z i j = 0 := by rw [h.Z_eq hi hj h1, h.Z_self hj]

/-- The end of `j` is not on `i` or the last vertex of `j` is not on `i`. -/
theorem ne_zero_of_mem (h : Rays 𝒱 g a σ N Z w) (hj : N j ≠ 0) (hij : i ≠ j) {v : E → SignType}
    (hv : v ∈ 𝒱) (hvg : v g = 1) (h1 : v i = 0) (h2 : v j = 0) : Z j i ≠ 0 := fun h3 => by
  have h4 := h.Z_g hj
  rcases h.sys.eq_or_eq_neg hv (h.Z_mem hj) hij h1 h2 h3 (h.Z_self hj) with h5 | h5
  · rw [h5, hvg] at h4
    exact one_ne_zero h4
  · rw [h5, Pi.neg_apply, hvg] at h4
    exact absurd h4 (by decide)

/-- A vertex on the lines `a` and `i`. -/
theorem exists_meet_a (h : Rays 𝒱 g a σ N Z w) (hi : N i ≠ 0) :
    ∃ X ∈ 𝒱, X i = 0 ∧ X a = 0 ∧ X g = 1 := by
  refine h.sys.exists_meet_sign (fun h1 => hi (h1 ▸ h.N_a)) one_ne_zero fun X hX h2 h3 h4 => ?_
  rcases h.sys.eq_or_eq_neg hX h.N_mem h.ne.symm h4 h3 h.N_g h.N_a with h5 | h5
  · exact hi (h5 ▸ h2)
  · exact hi (by simp [h5, h2])

/-- **The order of two ends.** -/
theorem endSign_cases (h : Rays 𝒱 g a σ N Z w) (hi : N i ≠ 0) (hj : N j ≠ 0) (hij : i ≠ j) :
    (endSign Z w i j = N i ∧ endSign Z w j i = -N j) ∨
      (endSign Z w i j = -N i ∧ endSign Z w j i = N j) := by
  by_cases hp : Z j i = 0
  · -- parallel lines: compare the vertices on `a`
    have hp' := h.Z_eq_zero_comm hi hj hp
    simp only [endSign, hp, hp', ite_true]
    obtain ⟨X, hX, h1, h2, h3⟩ := h.exists_meet_a hi
    obtain ⟨Y, hY, h4, h5, h6⟩ := h.exists_meet_a hj
    have h7 := h.sys.eq_of_parallel (g := g) hY (h.w_mem hj) (h.Z_mem hj) h4 (h.w_self hj)
      (h.Z_self hj) one_ne_zero h6 (h.w_g hj) (h.Z_g hj) hp
    have h8 := h.sys.eq_of_parallel (g := g) hX (h.w_mem hi) (h.Z_mem hi) h1 (h.w_self hi)
      (h.Z_self hi) one_ne_zero h3 (h.w_g hi) (h.Z_g hi) hp'
    have hne : Y ≠ X := fun h9 => h.ne_zero_of_mem hj hij hY h6 (h9 ▸ h1) h4 hp
    obtain ⟨U, hU, h9, h10, h11⟩ :=
      h.sys.exists_direction (g := g) hX hY h2 h5 one_ne_zero h3 h6 hne
    have h12 := h11 i
    have h13 := h11 j
    rw [h7, h8]
    rcases h.sys.eq_or_eq_neg h.N_mem hU h.ne h.N_a h.N_g h9 h10 with rfl | rfl
    · signs
    · simp only [Pi.neg_apply] at h12 h13
      signs
  · have hp' : Z i j ≠ 0 := fun h1 => hp (h.Z_eq_zero_comm hj hi h1)
    simp only [endSign, hp, hp', ite_false]
    have h1 := h.Z_a hi
    have h2 := h.Z_a hj
    have hσ := h.σ_ne
    have hne : Z j ≠ Z i := fun h9 => hp (h9 ▸ h.Z_self hi)
    obtain ⟨U, hU, h9, h10, h11⟩ := h.sys.exists_direction (g := a) (h.Z_mem hi) (h.Z_mem hj)
      (h.Z_g hi) (h.Z_g hj) hσ h1 h2 hne
    have h12 := h11 i
    have h13 := h11 j
    rw [h.Z_self hi] at h12
    rw [h.Z_self hj] at h13
    rcases h.sys.eq_or_eq_neg h.N_mem hU h.ne h.N_a h.N_g h10 h9 with rfl | rfl
    · signs
    · simp only [Pi.neg_apply] at h12 h13
      signs

theorem before_or (h : Rays 𝒱 g a σ N Z w) (hi : N i ≠ 0) (hj : N j ≠ 0) (hij : i ≠ j) :
    Before N Z w i j ∨ Before N Z w j i :=
  (h.endSign_cases hi hj hij).imp (fun h1 => ⟨hi, hj, hij, h1.1⟩) fun h1 => ⟨hj, hi, hij.symm, h1.2⟩

theorem _root_.TopComb.OrdinaryPoints.Rays.Before.endSign_symm (h : Rays 𝒱 g a σ N Z w)
    (h1 : Before N Z w i j) : endSign Z w j i = -N j := by
  obtain ⟨hi, hj, hij, h2⟩ := h1
  rcases h.endSign_cases hi hj hij with h3 | h3
  · exact h3.2
  · have := h3.1
    signs

theorem not_before_symm (h : Rays 𝒱 g a σ N Z w) (h1 : Before N Z w i j) : ¬Before N Z w j i :=
  fun h2 => by
    have h3 := h1.endSign_symm h
    have h4 := h2.2.2.2
    have h5 := h2.1
    signs

theorem before_trans (h : Rays 𝒱 g a σ N Z w) (h1 : Before N Z w i j) (h2 : Before N Z w j m) :
    Before N Z w i m := by
  have h3 := h1.endSign_symm h
  obtain ⟨hi, hj, hij, h4⟩ := h1
  obtain ⟨-, hm, hjm, h5⟩ := h2
  have him : i ≠ m := by
    rintro rfl
    signs
  refine ⟨hi, hm, him, ?_⟩
  rcases h.endSign_cases hi hm him with h6 | h6
  · exact h6.1
  exfalso
  have h6 := h6.1
  have hσ := h.σ_ne
  by_cases hjm' : Z m j = 0
  · have h7 := h.Z_eq hj hm hjm'
    by_cases him' : Z m i = 0
    · -- all three lines are parallel: compare the vertices on `a`
      have hij' : Z j i = 0 := by rw [h7, him']
      have hji' := h.Z_eq_zero_comm hi hj hij'
      simp only [endSign, hjm', him', hij', hji', ite_true] at h3 h4 h5 h6
      obtain ⟨X, hX, h11, h12, h13⟩ := h.exists_meet_a hi
      obtain ⟨Y, hY, h14, h15, h16⟩ := h.exists_meet_a hj
      obtain ⟨V, hV, h17, h18, h19⟩ := h.exists_meet_a hm
      have h20 := h.sys.eq_of_parallel (g := g) hX (h.w_mem hi) (h.Z_mem hi) h11 (h.w_self hi)
        (h.Z_self hi) one_ne_zero h13 (h.w_g hi) (h.Z_g hi) hji'
      have h21 := h.sys.eq_of_parallel (g := g) hY (h.w_mem hj) (h.Z_mem hj) h14 (h.w_self hj)
        (h.Z_self hj) one_ne_zero h16 (h.w_g hj) (h.Z_g hj) hij'
      have h22 := h.sys.eq_of_parallel (g := g) hV (h.w_mem hm) (h.Z_mem hm) h17 (h.w_self hm)
        (h.Z_self hm) one_ne_zero h19 (h.w_g hm) (h.Z_g hm) him'
      have h23 := h.sys.eq_of_parallel (g := g) hV (h.w_mem hm) (h.Z_mem hm) h17 (h.w_self hm)
        (h.Z_self hm) one_ne_zero h19 (h.w_g hm) (h.Z_g hm) hjm'
      have h24 := h.sys.between (g := g) (f := i) hY hV hX h15 h18 (by signs) (by signs) one_ne_zero
        h16 (Or.inr h19) h12 h11 h13 j
      signs
    · have hij' : Z j i ≠ 0 := by rwa [h7]
      simp only [endSign, him', hij', ite_false] at h4 h6
      rw [h7] at h4
      signs
  · by_cases him' : Z m i = 0
    · have h7 := h.Z_eq hi hm him'
      have hij' : Z i j ≠ 0 := by rwa [h7]
      simp only [endSign, hjm', hij', ite_false] at h3 h5
      rw [h7] at h3
      signs
    · simp only [endSign, hjm', him', ite_false] at h5 h6
      by_cases hij' : Z j i = 0
      · have h7 := h.Z_eq hi hj hij'
        have h8 := h.sys.between (g := a) (f := i) (h.Z_mem hm) h.N_mem (h.Z_mem hi) (h.Z_g hm)
          h.N_g (by signs) (by signs) hσ (h.Z_a hm) (Or.inl h.N_a) (h.Z_g hi) (h.Z_self hi)
          (h.Z_a hi) j
        have h9 := h.Z_self hj
        rw [h7] at h8
        signs
      · have hji' : Z i j ≠ 0 := fun h8 => hij' (h.Z_eq_zero_comm hj hi h8)
        simp only [endSign, hij', hji', ite_false] at h3 h4
        have h8 := h.sys.between (g := a) (f := i) (h.Z_mem hj) (h.Z_mem hm) (h.Z_mem hi) (h.Z_g hj)
          (h.Z_g hm) (by signs) (by signs) hσ (h.Z_a hj) (Or.inr (h.Z_a hm)) (h.Z_g hi)
          (h.Z_self hi) (h.Z_a hi) j
        have h9 := h.Z_self hj
        signs

/-- A nonempty set of lines has a first and a last one. -/
theorem exists_extreme [Finite E] (h : Rays 𝒱 g a σ N Z w) {J : Set E} (hJ : J.Nonempty) :
    (∃ j ∈ J, ∀ i ∈ J, ¬Before N Z w i j) ∧ ∃ j ∈ J, ∀ i ∈ J, ¬Before N Z w j i := by
  have h1 : ∀ r : E → E → Prop, (∀ i, ¬r i i) → (∀ i j m, r i j → r j m → r i m) →
      ∃ j ∈ J, ∀ i ∈ J, ¬r i j := fun r hr hr' => by
    have : Std.Irrefl r := ⟨hr⟩
    have : IsTrans E r := ⟨hr'⟩
    exact (Finite.wellFounded_of_trans_of_irrefl r).has_min J hJ
  exact ⟨h1 _ (fun i h2 => h2.2.2.1 rfl) fun _ _ _ => h.before_trans,
    h1 (fun i j => Before N Z w j i) (fun i h2 => h2.2.2.1 rfl) fun _ _ _ h2 h3 =>
      h.before_trans h3 h2⟩

/-- The last vertex of a line is on the segment from any vertex to the end. -/
theorem segment [Finite E] (h : Rays 𝒱 g a σ N Z w) (hj : N j ≠ 0) {v : E → SignType} (hv : v ∈ 𝒱)
    (hvg : v g = 1) (h1 : v j = 0) (e : E) : SignSegment (v e) (Z j e) (w j e) := by
  obtain ⟨V, hV, h2, h3, h4, h5⟩ := h.sys.exists_last one_ne_zero (h.Z_mem hj) (h.Z_self hj)
    (h.Z_g hj) v hv h1 hvg
  rw [h.sys.last_unique (g := g) hV (h.w_mem hj) (h.Z_mem hj) h2 (h.w_self hj) (h.Z_self hj)
    one_ne_zero h3 (h.w_g hj) (h.Z_g hj) h4 (h.conf hj)]
  exact h5 e

/-- The last vertex of `i` is on the side `σ` of `a`, and the ends of all other lines through it are
after the end of `i`. -/
def IsStart (a : E) (σ : SignType) (N : E → SignType) (Z w : E → E → SignType) (i : E) : Prop :=
  N i ≠ 0 ∧ w i a = σ ∧ ∀ j, N j ≠ 0 → w i j = 0 → j ≠ i → Before N Z w i j

/-- If there is a vertex on the side `σ` of `a`, then there is a line for the start. -/
theorem exists_isStart [Finite E] (h : Rays 𝒱 g a σ N Z w) {v : E → SignType} (hv : v ∈ 𝒱)
    (hvg : v g = 1) (hva : v a = σ) : ∃ i, IsStart a σ N Z w i := by
  have hσ := h.σ_ne
  have h1 : ({j | N j ≠ 0 ∧ w j a = σ} : Set E).Nonempty := by
    obtain ⟨i, -, hi⟩ := h.sys.exists_ne hv g
    obtain ⟨j, hj, hj'⟩ := h.sys.exists_ne hv i
    obtain ⟨m, hm, hm'⟩ : ∃ m, N m ≠ 0 ∧ v m = 0 := by
      by_cases h2 : N i = 0
      · refine ⟨j, fun h3 => ?_, hj'⟩
        have h4 := h.N_g
        rcases h.sys.eq_or_eq_neg hv h.N_mem hj hj' hi h3 h2 with h5 | h5 <;> rw [h5] at h4
        · signs
        · rw [Pi.neg_apply] at h4
          signs
      · exact ⟨i, h2, hi⟩
    refine ⟨m, hm, ?_⟩
    have h3 := h.segment hm hv hvg hm' a
    have h4 := h.Z_a hm
    signs
  obtain ⟨⟨i, hi, hi'⟩, -⟩ := h.exists_extreme h1
  refine ⟨i, hi.1, hi.2, fun j hj h2 hji => (h.before_or hi.1 hj hji.symm).resolve_right
    (hi' j ⟨hj, ?_⟩)⟩
  have h3 := h.segment hj (h.w_mem hi.1) (h.w_g hi.1) h2 a
  have h4 := h.Z_a hj
  have h5 := hi.2
  signs

/-- **The search stays on one side.** Let `i` be as in `IsStart`, let `m` be another line through
the last vertex of `i`, and let `v` be a vertex on the side of `i` after `i`, and on the side of `m`
before `m` or on `m`. Then the ends of all lines through `v` are after the end of `i`. -/
theorem before_of_mem (h : Rays 𝒱 g a σ N Z w) (hi : N i ≠ 0) (h1 : w i m = 0)
    (him : Before N Z w i m) {v : E → SignType} (hv : v ∈ 𝒱) (hvg : v g = 1)
    (h2 : v i = N i) (h3 : v m = 0 ∨ v m = -N m) (hj : N j ≠ 0) (h4 : v j = 0) :
    Before N Z w i j := by
  have hσ := h.σ_ne
  have hm := him.2.1
  have hij : i ≠ j := by
    rintro rfl
    signs
  refine (h.before_or hi hj hij).resolve_right fun h5 => ?_
  have h6 := h5.endSign_symm h
  have h7 := (h.before_trans h5 him).endSign_symm h
  have h8 : Z j i = -N i := by
    unfold endSign at h6
    split_ifs at h6 with h9
    · have := h.sys.eq_of_parallel (g := g) hv (h.w_mem hj) (h.Z_mem hj) h4 (h.w_self hj)
        (h.Z_self hj) one_ne_zero hvg (h.w_g hj) (h.Z_g hj) h9
      signs
    · exact h6
  obtain ⟨V, hV, h9, h10, h11, h12⟩ := h.sys.exists_between (g := g) (f := i) hv (h.Z_mem hj) h4
    (h.Z_self hj) (by signs) (by signs) one_ne_zero hvg (Or.inl (h.Z_g hj))
  have h13 : V m = -N m := by
    have h14 := h12 m
    by_cases h15 : Z j m = 0
    · have : v m ≠ 0 := fun h16 =>
        h.ne_zero_of_mem hj (h.before_trans h5 him).2.2.1.symm hv hvg h16 h4 h15
      signs
    · simp only [endSign, h15, ite_false] at h7
      signs
  have h14 : Z i m = -N m := by
    have h15 := him.endSign_symm h
    unfold endSign at h15
    split_ifs at h15 with h16
    · signs
    · exact h15
  exact h.sys.not_beyond (g := g) (h.w_mem hi) hV (h.Z_mem hi) (h.w_self hi) h10 (h.Z_self hi)
    one_ne_zero (h.w_g hi) h11 (h.Z_g hi) (h.conf hi) h1 (by signs) (h13.trans h14.symm)

/-- **The search lemma.** Let `w i₀` be on the side `σ` of `a`, and let the ends of all other lines
through `w i₀` be after the end of `i₀`. Then there is a line `i` with the same properties such that
`w i` is the last vertex on all lines through it that are not parallel to `a`. -/
theorem exists_free [Finite E] (h : Rays 𝒱 g a σ N Z w) {i₀ : E} (h₀ : IsStart a σ N Z w i₀) :
    ∃ i, IsStart a σ N Z w i ∧ (i = i₀ ∨ Before N Z w i₀ i) ∧
      ∀ j, N j ≠ 0 → w i j = 0 → w j = w i := by
  have hσ := h.σ_ne
  obtain ⟨-, i, ⟨hi, hi'⟩, hmax⟩ := h.exists_extreme
    (J := {i | IsStart a σ N Z w i ∧ (i = i₀ ∨ Before N Z w i₀ i)}) ⟨i₀, h₀, Or.inl rfl⟩
  refine ⟨i, hi, hi', fun m hm h1 => ?_⟩
  by_contra hne
  have hmi : m ≠ i := fun h2 => hne (by rw [h2])
  have him := hi.2.2 m hm h1 hmi
  have h2 : w m i = N i := by
    have h3 := h.segment hm (h.w_mem hi.1) (h.w_g hi.1) h1 i
    have h4 := h.w_self hi.1
    have h5 := h.ne_zero_of_mem hm hmi.symm (h.w_mem hi.1) (h.w_g hi.1) h4 h1
    have h6 := him.2.2.2
    simp only [endSign, h5, ite_false] at h6
    have h7 : w m i ≠ 0 := fun h7 => hne (h.sys.eq_of_sign (g := g) (h.w_mem hi.1) (h.w_mem hm) hmi
      h1 h4 (h.w_self hm) h7 (by rw [h.w_g hi.1]; exact one_ne_zero)
      (by rw [h.w_g hi.1, h.w_g hm]))
    signs
  have h3 : w m a = σ := by
    have h4 := h.segment hm (h.w_mem hi.1) (h.w_g hi.1) h1 a
    have h5 := h.Z_a hm
    have h6 := hi.2.1
    signs
  obtain ⟨⟨j, ⟨hj, h4, h5, h6⟩, hmin⟩, -⟩ := h.exists_extreme
    (J := {j | N j ≠ 0 ∧ w j a = σ ∧ w j i = N i ∧ (w j m = 0 ∨ w j m = -N m)})
    ⟨m, hm, h3, h2, Or.inl (h.w_self hm)⟩
  have h7 := fun {j'} => h.before_of_mem (j := j') hi.1 h1 him (h.w_mem hj) (h.w_g hj) h5 h6
  have h8 : IsStart a σ N Z w j := by
    refine ⟨hj, h4, fun j' hj' h9 hne' => (h.before_or hj hj' hne'.symm).resolve_right fun h10 =>
      hmin j' ⟨hj', ?_, ?_, ?_⟩ h10⟩
    · have h11 := h.segment hj' (h.w_mem hj) (h.w_g hj) h9 a
      have h12 := h.Z_a hj'
      signs
    · have h11 := h.segment hj' (h.w_mem hj) (h.w_g hj) h9 i
      have h12 := (h7 hj' h9).2.2.2
      unfold endSign at h12
      split_ifs at h12 <;> signs
    · by_cases hjm' : j' = m
      · rw [hjm']
        exact Or.inl (h.w_self hm)
      have h13 : Before N Z w j' m := by
        by_cases hjm : j = m
        · exact hjm ▸ h10
        · exact h.before_trans h10 ((h.before_or hj hm hjm).resolve_right
            (hmin m ⟨hm, h3, h2, Or.inl (h.w_self hm)⟩))
      have h11 := h.segment hj' (h.w_mem hj) (h.w_g hj) h9 m
      have h12 := h13.endSign_symm h
      unfold endSign at h12
      split_ifs at h12 <;> signs
  have h9 := h7 hj (h.w_self hj)
  exact hmax j ⟨h8, Or.inr (hi'.elim (fun h10 => h10 ▸ h9) fun h10 => h.before_trans h10 h9)⟩ h9

end Rays

end TopComb.OrdinaryPoints
