module

public import TopComb.TriangulatedSurfaces.WordSpace
public import TauCeti.AlgebraicTopology.ClassifyingSpace.PresentationComplex
public import TauCeti.Topology.Circle.Loop
public import Mathlib.Topology.Subpath

/-!
# The polygon with a word as a presentation complex

If all vertices of a polygon are glued to one point, then its sides become a wedge of circles with
one circle for every letter, and the polygon is a `2`-cell attached along the loop that runs
through the circles as the word prescribes.

* `TopComb.TriangulatedSurfaces.letterLoop`: the loop of a word in a wedge of circles.
* `TopComb.TriangulatedSurfaces.wordSpaceHomeomorph`: the polygon with one vertex is homeomorphic to
  the wedge of circles with this `2`-cell.

The presentation complexes are in `TauCeti.AlgebraicTopology.ClassifyingSpace.PresentationComplex`.
The fundamental group and the Euler characteristic of the polygon are computed in
`TopComb.TriangulatedSurfaces.WordGroup`.
-/

@[expose] public section

open Set Topology Function TopComb.Surface TauCeti unitInterval

noncomputable section

namespace TopComb.TriangulatedSurfaces

/-! ### The disc as a quotient of the square -/

/-- The point `(1 - s) e^{2 π i t} + s` of the disc. For fixed `s` these are the points of a circle
that touches the unit circle at `1`. -/
def squareDisk (q : I × I) : Disk :=
  ⟨((1 - q.1 : ℝ) : ℂ) * circ q.2 + ((q.1 : ℝ) : ℂ), by
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_circ, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2), Real.norm_of_nonneg q.1.2.1]
    linarith⟩

theorem continuous_squareDisk : Continuous squareDisk := by
  refine Continuous.subtype_mk ?_ _
  have := continuous_circ
  fun_prop

theorem surjective_squareDisk : Surjective squareDisk := by
  intro z
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Icc (0 : ℝ) 1, ‖(z : ℂ) - s‖ - (1 - s) = 0 := by
    have hc : ContinuousOn (fun s : ℝ => ‖(z : ℂ) - s‖ - (1 - s)) (Icc 0 1) := by fun_prop
    exact intermediate_value_Icc zero_le_one hc ⟨by simpa using hz, by simp⟩
  have h1 : ‖(z : ℂ) - s‖ = 1 - s := by linarith
  rcases hs.2.eq_or_lt with rfl | h2
  · refine ⟨(1, 0), Subtype.ext ?_⟩
    rw [sub_self, norm_eq_zero, sub_eq_zero] at h1
    simp [squareDisk, h1]
  · have h3 : (0 : ℝ) < 1 - s := by linarith
    have h4 : ((1 - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h3.ne'
    have h5 : ‖((z : ℂ) - s) / ((1 - s : ℝ) : ℂ)‖ = 1 := by
      rw [norm_div, h1, Complex.norm_real, Real.norm_of_nonneg h3.le, div_self h3.ne']
    obtain ⟨t, ht, h6⟩ := exists_circPt 0
      (z := ⟨((z : ℂ) - s) / ((1 - s : ℝ) : ℂ), mem_closedBall_zero_iff.2 h5.le⟩) h5
    have h7 : circ t = ((z : ℂ) - s) / ((1 - s : ℝ) : ℂ) := congrArg Subtype.val h6
    refine ⟨(⟨s, hs⟩, ⟨t, ht.1, by simpa using ht.2.le⟩), Subtype.ext ?_⟩
    change ((1 - s : ℝ) : ℂ) * circ t + (s : ℂ) = z
    rw [h7, mul_div_cancel₀ _ h4]
    ring

theorem circ_eq_circ_cases {t t' : I} (h : circ t = circ t') :
    t = t' ∨ (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) := by
  obtain ⟨k, hk⟩ := circ_eq_circ_iff.1 h
  have h1 : (-1 : ℝ) ≤ k := by linarith [t.2.1, t'.2.2]
  have h2 : (k : ℝ) ≤ 1 := by linarith [t.2.2, t'.2.1]
  have h1' : -1 ≤ k := by exact_mod_cast h1
  have h2' : k ≤ 1 := by exact_mod_cast h2
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · push_cast at hk
    exact .inr ⟨.inl (Subtype.ext (le_antisymm (by simp; linarith [t'.2.2]) t.2.1)),
      .inr (Subtype.ext (le_antisymm t'.2.2 (by simp; linarith [t.2.1])))⟩
  · exact .inl (Subtype.ext (by simpa using hk))
  · push_cast at hk
    exact .inr ⟨.inr (Subtype.ext (le_antisymm t.2.2 (by simp; linarith [t'.2.1]))),
      .inl (Subtype.ext (le_antisymm (by simp; linarith [t.2.2]) t'.2.1))⟩

/-- Two points of the square have the same image in the disc only if they are equal or both lie on
the three sides that are mapped to `1`. -/
theorem squareDisk_eq_squareDisk {q q' : I × I} (h : squareDisk q = squareDisk q') :
    q = q' ∨ (q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1) ∧ (q'.1 = 1 ∨ q'.2 = 0 ∨ q'.2 = 1) := by
  have h0 : ((1 - q.1 : ℝ) : ℂ) * circ q.2 + ((q.1 : ℝ) : ℂ) =
      ((1 - q'.1 : ℝ) : ℂ) * circ q'.2 + ((q'.1 : ℝ) : ℂ) := congrArg Subtype.val h
  have key : ∀ q : I × I, ∀ z : ℂ, ((1 - q.1 : ℝ) : ℂ) * circ q.2 + ((q.1 : ℝ) : ℂ) = z →
      Complex.normSq z - 1 = 2 * q.1 * (z.re - 1) ∧ (z.re = 1 → q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1) := by
    rintro ⟨s, t⟩ z rfl
    have h1 : (circ t).re ^ 2 + (circ t).im ^ 2 = 1 := by
      have h2 : Complex.normSq (circ t) = 1 := by rw [Complex.normSq_eq_norm_sq, norm_circ, one_pow]
      rw [Complex.normSq_apply] at h2
      linarith
    refine ⟨?_, fun h2 => ?_⟩
    · simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination (1 - (s : ℝ)) ^ 2 * h1
    · simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h2
      rcases eq_or_ne s 1 with rfl | hs
      · exact .inl rfl
      · have hs' : (1 : ℝ) - s ≠ 0 := fun h => hs (Subtype.ext (sub_eq_zero.1 h).symm)
        have h3 : (circ t).re = 1 := by
          have : (1 - (s : ℝ)) * ((circ t).re - 1) = 0 := by linear_combination h2
          rcases mul_eq_zero.1 this with h | h
          · exact absurd h hs'
          · linarith
        have h4 : (circ t).im = 0 := by
          rw [h3] at h1
          exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
        have h5 : circ t = circ (0 : I) := by
          have h6 : circ (0 : I) = 1 := by simp [circ]
          rw [h6]
          exact Complex.ext h3 h4
        rcases circ_eq_circ_cases h5 with h | h
        · exact .inr (.inl h)
        · exact .inr h.1
  obtain ⟨h1, h2⟩ := key q _ h0
  obtain ⟨h3, h4⟩ := key q' _ rfl
  set z := ((1 - q'.1 : ℝ) : ℂ) * circ q'.2 + ((q'.1 : ℝ) : ℂ) with hz
  by_cases hz1 : z.re = 1
  · exact .inr ⟨h2 hz1, h4 hz1⟩
  · have h5 : (q.1 : ℝ) = q'.1 := by
      have : (z.re - 1) * ((q.1 : ℝ) - q'.1) = 0 := by linear_combination (h3 - h1) / 2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linarith) hz1
      · linarith
    by_cases h6 : (q'.1 : ℝ) = 1
    · exact .inr ⟨.inl (Subtype.ext (h5.trans h6)), .inl (Subtype.ext h6)⟩
    have h7 : circ q.2 = circ q'.2 := by
      have h8 : ((1 - q'.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (Ne.symm h6))
      rw [hz, h5] at h0
      exact mul_left_cancel₀ h8 (add_right_cancel h0)
    rcases circ_eq_circ_cases h7 with h | h
    · exact .inl (Prod.ext (Subtype.ext h5) h)
    · exact .inr ⟨.inr h.1, .inr h.2⟩

theorem squareDisk_zero (t : I) : squareDisk (0, t) = polarD 1 one_mem_Icc t :=
  Subtype.ext (by simp [squareDisk, polar])

theorem squareDisk_eq_one {q : I × I} (h : q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1) :
    squareDisk q = polarD 1 one_mem_Icc 0 := by
  have h0 : circ 0 = 1 := by simp [circ]
  have h1 : circ 1 = 1 := by simpa [h0] using circ_add_one 0
  refine Subtype.ext ?_
  rcases h with h | h | h <;> simp [squareDisk, polar, h, h0, h1]

/-! ### The loop of a word -/

variable {S : Type} (x : List (S × Bool))

/-- The wedge of circles with one circle for every letter. -/
abbrev Bouquet (S : Type) : Type := WedgeSum fun _ : S => (1 : Circle)

/-- The points of the subdivided interval. -/
def subdivision (m : ℕ) (q : Fin m × I) : I :=
  ⟨(q.1 + q.2) / m, by
    have := q.1.2
    have h1 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h2 : (q.1 : ℝ) + 1 ≤ m := by exact_mod_cast this
    have h3 := q.2.2.1
    have h4 := q.2.2.2
    exact ⟨by positivity, by rw [div_le_one h1]; linarith⟩⟩

theorem continuous_subdivision (m : ℕ) : Continuous (subdivision m) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem surjective_subdivision {m : ℕ} (hm : 0 < m) : Surjective (subdivision m) := by
  intro t
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases t.2.2.eq_or_lt with ht | ht
  · refine ⟨(⟨m - 1, by omega⟩, 1), Subtype.ext ?_⟩
    simp only [subdivision, ht, Icc.coe_one]
    rw [Nat.cast_sub hm]
    field_simp
    simp
  · have h1 : 0 ≤ (m : ℝ) * t := mul_nonneg hm'.le t.2.1
    refine ⟨(⟨⌊(m : ℝ) * t⌋₊, (Nat.floor_lt h1).2 (by nlinarith)⟩,
      ⟨m * t - ⌊(m : ℝ) * t⌋₊, sub_nonneg.2 (Nat.floor_le h1), ?_⟩), Subtype.ext ?_⟩
    · linarith [Nat.lt_floor_add_one ((m : ℝ) * t)]
    · simp only [subdivision]
      field_simp
      ring

/-- The circle of the letter of the side `q.1`, run through in the direction of the exponent. -/
def letterMap (q : Fin x.length × I) : Bouquet S :=
  WedgeSum.incl _ (x[q.1]).1 (Circle.exp (2 * Real.pi * flipParam (!(x[q.1]).2) q.2))

theorem incl_exp_flipParam (a : S) (b : Bool) {τ : ℝ} (hτ : τ = 0 ∨ τ = 1) :
    WedgeSum.incl (fun _ : S => (1 : Circle)) a (Circle.exp (2 * Real.pi * flipParam b τ)) =
      WedgeSum.base _ := by
  rw [WedgeSum.incl_eq_base_iff]
  rcases hτ with rfl | rfl <;> cases b <;> simp

theorem continuous_letterMap : Continuous (letterMap x) := by
  refine continuous_prod_of_discrete_left.2 fun k => ?_
  have : Continuous (flipParam (!(x[k]).2)) := by
    unfold flipParam
    split_ifs <;> fun_prop
  have h : Continuous fun τ : I => Circle.exp (2 * Real.pi * flipParam (!(x[k]).2) τ) :=
    Circle.exp.continuous.comp (continuous_const.mul (this.comp continuous_subtype_val))
  exact (WedgeSum.incl (fun _ : S => (1 : Circle)) (x[k]).1).continuous.comp h

theorem letterMap_eq_of_subdivision_eq {q q' : Fin x.length × I}
    (h : subdivision x.length q = subdivision x.length q') : letterMap x q = letterMap x q' := by
  obtain ⟨k, τ⟩ := q
  obtain ⟨k', τ'⟩ := q'
  have hm : (0 : ℝ) < x.length := by exact_mod_cast k.pos
  have h1 : (k : ℝ) + τ = k' + τ' := (div_left_inj₀ hm.ne').1 (congrArg Subtype.val h)
  have h2 := τ.2.1
  have h3 := τ.2.2
  have h4 := τ'.2.1
  have h5 := τ'.2.2
  have h6 : (k : ℕ) ≤ k' + 1 := by
    have : (k : ℝ) ≤ k' + 1 := by linarith
    exact_mod_cast this
  have h7 : (k' : ℕ) ≤ k + 1 := by
    have : (k' : ℝ) ≤ k + 1 := by linarith
    exact_mod_cast this
  obtain h8 | h8 | h8 : (k : ℕ) = k' ∨ (k : ℕ) = k' + 1 ∨ (k' : ℕ) = k + 1 := by omega
  · obtain rfl := Fin.ext h8
    obtain rfl : τ = τ' := Subtype.ext (by linarith)
    rfl
  · have h9 : (k : ℝ) = k' + 1 := by exact_mod_cast h8
    exact (incl_exp_flipParam _ _ (.inl (by linarith))).trans
      (incl_exp_flipParam _ _ (.inr (by linarith))).symm
  · have h9 : (k' : ℝ) = k + 1 := by exact_mod_cast h8
    exact (incl_exp_flipParam _ _ (.inr (by linarith))).trans
      (incl_exp_flipParam _ _ (.inl (by linarith))).symm

variable {x}

/-- The loop of a word as a map of the interval. -/
def letterLift (hx : 0 < x.length) : C(I, Bouquet S) :=
  (isQuotientMap_of_compact (continuous_subdivision x.length) (surjective_subdivision hx) :
    IsQuotientMap (⟨_, continuous_subdivision x.length⟩ : C(Fin x.length × I, I))).lift
    ⟨letterMap x, continuous_letterMap x⟩ fun _ _ h => letterMap_eq_of_subdivision_eq x h

theorem letterLift_subdivision (hx : 0 < x.length) (q : Fin x.length × I) :
    letterLift hx (subdivision x.length q) = letterMap x q :=
  DFunLike.congr_fun ((isQuotientMap_of_compact (continuous_subdivision x.length)
    (surjective_subdivision hx) : IsQuotientMap
      (⟨_, continuous_subdivision x.length⟩ : C(Fin x.length × I, I))).lift_comp
    ⟨letterMap x, continuous_letterMap x⟩ fun _ _ h => letterMap_eq_of_subdivision_eq x h) q

/-- **The loop of a word** in the wedge of circles: it runs through the circles of the letters, all
with the same speed. -/
def letterLoop (hx : 0 < x.length) :
    Path (WedgeSum.base fun _ : S => (1 : Circle)) (WedgeSum.base _) where
  toContinuousMap := letterLift hx
  source' := by
    have h : subdivision x.length (⟨0, hx⟩, 0) = 0 := Subtype.ext (by simp [subdivision])
    change letterLift hx 0 = _
    rw [← h, letterLift_subdivision]
    exact incl_exp_flipParam _ _ (.inl rfl)
  target' := by
    have hm : (x.length : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    have h : subdivision x.length (⟨x.length - 1, by omega⟩, 1) = 1 := Subtype.ext (by
      simp only [subdivision, Icc.coe_one]
      rw [Nat.cast_sub hx, div_eq_one_iff_eq hm]
      simp)
    change letterLift hx 1 = _
    rw [← h, letterLift_subdivision]
    exact incl_exp_flipParam _ _ (.inr rfl)

theorem letterLoop_subdivision (hx : 0 < x.length) (q : Fin x.length × I) :
    letterLoop hx (subdivision x.length q) = letterMap x q :=
  letterLift_subdivision hx q

/-! ### The homeomorphism -/

/-- The word with the names `ν s` for the letters. -/
def nameWord (ν : S → ℕ) (x : List (S × Bool)) : List Letter := x.map (Prod.map ν id)

@[simp] theorem length_nameWord (ν : S → ℕ) : (nameWord ν x).length = x.length := List.length_map _

/-- The `k`-th corner of the polygon with the word `u`, in the space of the word. -/
def corner (u : List Letter) (k : ℕ) : WordSpace u := Quot.mk _ ⟨(), edgeDisk u.length k 0⟩

/-- The points of the sides of the polygon with the word `u`, in the space of the word. -/
def side (u : List Letter) (k : ℕ) (τ : ℝ) : WordSpace u := Quot.mk _ ⟨(), edgeDisk u.length k τ⟩

theorem continuous_side (u : List Letter) (k : ℕ) : Continuous (side u k) := by
  refine continuous_quot_mk.comp (continuous_sigmaMk.comp (Continuous.subtype_mk ?_ _))
  have := continuous_circ
  unfold polar edgeTurn
  fun_prop

theorem side_zero (u : List Letter) (k : ℕ) : side u k 0 = corner u k := rfl

theorem side_one (u : List Letter) (k : ℕ) : side u k 1 = corner u (k + 1) := by
  rw [side, edgeDisk_one, corner]

theorem corner_length {u : List Letter} (hu : 0 < u.length) :
    corner u u.length = corner u 0 := by
  have h := edgeDisk_one u.length (u.length - 1)
  rw [edgeDisk_last hu, Nat.sub_add_cancel hu] at h
  rw [corner, ← h, corner]

/-- Sides with the same letter are glued. -/
theorem side_eq_side {u : List Letter} {k l a : ℕ} {s t : Bool} (hk : u[k]? = some (a, s))
    (hl : u[l]? = some (a, t)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    side u k (flipParam (!s) τ) = side u l (flipParam (!t) τ) := by
  by_cases hkl : k = l
  · subst hkl
    rw [hk] at hl
    cases hl
    rfl
  · have h : flipParam (!t) τ = flipParam (xor s t) (flipParam (!s) τ) := by
      rw [flipParam_flipParam_xor]
      cases s <;> cases t <;> rfl
    rw [h]
    exact Quot.sound ⟨(), (), k, l, a, s, t, hk, hl, fun h => hkl (congrArg Prod.snd h), _,
      flipParam_mem hτ, rfl, rfl⟩

section Homeomorph

variable {ν : S → ℕ} (hν : Injective ν) (hS : ∀ s, ∃ b, (s, b) ∈ x) (hx : 0 < x.length)
  (hc : ∀ k < x.length, corner (nameWord ν x) k = corner (nameWord ν x) 0)

include hS in
theorem exists_position (s : S) : ∃ (k : Fin x.length) (b : Bool), x[k] = (s, b) := by
  obtain ⟨b, hb⟩ := hS s
  obtain ⟨k, hk, h⟩ := List.getElem_of_mem hb
  exact ⟨⟨k, hk⟩, b, h⟩

theorem getElem?_nameWord {k : ℕ} (hk : k < x.length) :
    (nameWord ν x)[k]? = some (ν (x[k]).1, (x[k]).2) := by
  simp only [nameWord, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some]
  rfl

include hx hc in
theorem side_eq_corner {k : ℕ} (hk : k < x.length) {τ : ℝ} (hτ : τ = 0 ∨ τ = 1) :
    side (nameWord ν x) k τ = corner (nameWord ν x) 0 := by
  rcases hτ with rfl | rfl
  · exact hc k hk
  · rw [side_one]
    rcases (by omega : k + 1 < x.length ∨ k + 1 = x.length) with h | h
    · exact hc _ h
    · rw [h, ← length_nameWord ν, corner_length (by simpa using hx)]

/-- The loop of a letter in the polygon. -/
def sideLoop (s : S) : Path (corner (nameWord ν x) 0) (corner (nameWord ν x) 0) where
  toFun τ := side (nameWord ν x) (exists_position hS s).choose
    (flipParam (!(exists_position hS s).choose_spec.choose) τ)
  continuous_toFun := (continuous_side _ _).comp (by
    unfold flipParam
    split_ifs <;> fun_prop)
  source' := side_eq_corner hx hc (Fin.is_lt _) (by
    cases (exists_position hS s).choose_spec.choose <;> simp)
  target' := side_eq_corner hx hc (Fin.is_lt _) (by
    cases (exists_position hS s).choose_spec.choose <;> simp)

theorem sideLoop_apply (k : Fin x.length) (τ : I) :
    sideLoop hS hx hc (x[k]).1 τ = side (nameWord ν x) k (flipParam (!(x[k]).2) τ) := by
  have h := (exists_position hS (x[k]).1).choose_spec.choose_spec
  refine side_eq_side (a := ν (x[k]).1) ?_ (getElem?_nameWord k.2) τ.2
  rw [getElem?_nameWord (Fin.is_lt _)]
  have h' : x[((exists_position hS (x[k]).1).choose : ℕ)] = _ := h
  rw [h']

/-- The map of the wedge of circles onto the glued sides. -/
def sidesMap : C(Bouquet S, WordSpace (nameWord ν x)) :=
  WedgeSum.lift (fun s => (sideLoop hS hx hc s).toCircle) (corner _ 0) fun s =>
    (sideLoop hS hx hc s).toCircle_one

theorem sidesMap_letterMap (q : Fin x.length × I) :
    sidesMap hS hx hc (letterMap x q) = side (nameWord ν x) q.1 q.2 := by
  obtain ⟨k, τ⟩ := q
  have h := (sideLoop hS hx hc (x[k]).1).toCircle_exp ⟨flipParam (!(x[k]).2) τ, flipParam_mem τ.2⟩
  rw [sideLoop_apply] at h
  simp only [flipParam_flipParam] at h
  exact (WedgeSum.lift_incl _ _ _ _ _).trans h

theorem side_eq_subdivision (q : Fin x.length × I) :
    side (nameWord ν x) q.1 q.2 =
      Quot.mk _ ⟨(), squareDisk (0, subdivision x.length q)⟩ := by
  rw [squareDisk_zero, side, length_nameWord]
  rfl

theorem squareDisk_quot_eq {u : List Letter} {q : I × I} (h : q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1) :
    (Quot.mk _ ⟨(), squareDisk q⟩ : WordSpace u) = corner u 0 := by
  have h1 : edgeDisk u.length 0 0 = polarD 1 one_mem_Icc 0 := by simp [edgeDisk, edgeTurn]
  rw [squareDisk_eq_one h, corner, h1]

/-- The polygon as a homotopy from the loop of the word to the constant loop. -/
def squareHomotopy : Path.Homotopy ((letterLoop hx).map (sidesMap hS hx hc).continuous)
    (Path.refl (sidesMap hS hx hc (WedgeSum.base _))) where
  toFun q := Quot.mk _ ⟨(), squareDisk q⟩
  continuous_toFun := continuous_quot_mk.comp (continuous_sigmaMk.comp continuous_squareDisk)
  map_zero_left t := by
    obtain ⟨q, rfl⟩ := surjective_subdivision hx t
    exact (side_eq_subdivision q).symm.trans ((sidesMap_letterMap hS hx hc q).symm.trans
      (congrArg _ (letterLoop_subdivision hx q).symm))
  map_one_left t := (squareDisk_quot_eq (.inl rfl)).trans (WedgeSum.lift_base _ _ _).symm
  prop' s t ht := by
    have h : t = 0 ∨ t = 1 := ht
    refine (squareDisk_quot_eq (.inr h)).trans ?_
    rcases h with rfl | rfl
    · exact (((letterLoop hx).map (sidesMap hS hx hc).continuous).source.trans
        (WedgeSum.lift_base _ _ _)).symm
    · exact (((letterLoop hx).map (sidesMap hS hx hc).continuous).target.trans
        (WedgeSum.lift_base _ _ _)).symm

/-- The wedge of circles with one `2`-cell, attached along the loop of the word. -/
abbrev LetterComplex (hx : 0 < x.length) : Type := TwoCellAttachment fun _ : Unit => letterLoop hx

theorem factorsThrough_cell :
    FactorsThrough (TwoCellAttachment.cell (fun _ : Unit => letterLoop hx) ())
      (⟨_, continuous_squareDisk⟩ : C(I × I, Disk)) := fun q q' h => by
  rcases squareDisk_eq_squareDisk h with rfl | ⟨h1, h2⟩
  · rfl
  · have key : ∀ q : I × I, q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1 →
        TwoCellAttachment.cell (fun _ : Unit => letterLoop hx) () q =
          TwoCellAttachment.incl _ (WedgeSum.base _) := by
      rintro ⟨s, t⟩ (rfl | rfl | rfl)
      · exact TwoCellAttachment.cell_apply_one () t
      · exact TwoCellAttachment.cell_source () s
      · exact TwoCellAttachment.cell_target () s
    exact (key q h1).trans (key q' h2).symm

/-- The map of the disc to the complex. -/
def diskToComplex : C(Disk, LetterComplex hx) :=
  (isQuotientMap_of_compact continuous_squareDisk surjective_squareDisk :
    IsQuotientMap (⟨_, continuous_squareDisk⟩ : C(I × I, Disk))).lift _ (factorsThrough_cell hx)

theorem diskToComplex_squareDisk (q : I × I) :
    diskToComplex hx (squareDisk q) = TwoCellAttachment.cell _ () q :=
  DFunLike.congr_fun ((isQuotientMap_of_compact continuous_squareDisk surjective_squareDisk :
    IsQuotientMap (⟨_, continuous_squareDisk⟩ : C(I × I, Disk))).lift_comp _
      (factorsThrough_cell hx)) q

theorem diskToComplex_edgeDisk (q : Fin x.length × I) :
    diskToComplex hx (edgeDisk x.length q.1 q.2) = TwoCellAttachment.incl _ (letterMap x q) := by
  have h : edgeDisk x.length q.1 q.2 = squareDisk (0, subdivision x.length q) :=
    (squareDisk_zero (subdivision x.length q)).symm
  rw [h, diskToComplex_squareDisk, TwoCellAttachment.cell_apply_zero, letterLoop_subdivision]

/-- The map of the polygon to the complex. -/
def wordSpaceToComplex (hν : Injective ν) (hx : 0 < x.length) :
    C(WordSpace (nameWord ν x), LetterComplex hx) where
  toFun := Quot.lift (fun p => diskToComplex hx p.2) (by
    rintro _ _ ⟨i, j, k, l, a, s, t, hk, hl, -, τ, hτ, rfl, rfl⟩
    have hk' : k < x.length := by simpa using (List.getElem?_eq_some_iff.1 hk).1
    have hl' : l < x.length := by simpa using (List.getElem?_eq_some_iff.1 hl).1
    rw [getElem?_nameWord hk', Option.some.injEq, Prod.mk.injEq] at hk
    rw [getElem?_nameWord hl', Option.some.injEq, Prod.mk.injEq] at hl
    have h1 := diskToComplex_edgeDisk hx (⟨k, hk'⟩, ⟨τ, hτ⟩)
    have h2 := diskToComplex_edgeDisk hx (⟨l, hl'⟩, ⟨_, flipParam_mem (b := xor s t) hτ⟩)
    have h3 : (x[k]).1 = (x[l]).1 := hν (hk.1.trans hl.1.symm)
    simp only [length_nameWord]
    refine h1.trans (Eq.trans ?_ h2.symm)
    simp only [letterMap, Fin.getElem_fin, h3, hk.2, hl.2, flipParam_flipParam_xor]
    congr 4
    cases s <;> cases t <;> rfl)
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun _ =>
    (diskToComplex hx).continuous)

/-- **The polygon with one vertex is a wedge of circles with one `2`-cell.** -/
def wordSpaceHomeomorph : WordSpace (nameWord ν x) ≃ₜ LetterComplex hx where
  toFun := wordSpaceToComplex hν hx
  invFun := TwoCellAttachment.lift (sidesMap hS hx hc) fun _ => squareHomotopy hS hx hc
  left_inv := by
    rintro ⟨-, z⟩
    obtain ⟨q, rfl⟩ := surjective_squareDisk z
    change TwoCellAttachment.lift _ _ (diskToComplex hx (squareDisk q)) = _
    rw [diskToComplex_squareDisk, TwoCellAttachment.lift_cell]
    rfl
  right_inv := by
    refine DFunLike.congr_fun (f := (wordSpaceToComplex hν hx).comp
      (TwoCellAttachment.lift (sidesMap hS hx hc) fun _ => squareHomotopy hS hx hc))
      (g := ContinuousMap.id _) (TwoCellAttachment.hom_ext ?_ fun _ => ?_)
    · refine WedgeSum.hom_ext ?_ fun s => ContinuousMap.ext_unitToCircle fun t => ?_
      · change wordSpaceToComplex hν hx
          (TwoCellAttachment.lift _ _ (TwoCellAttachment.incl _ _)) = _
        rw [TwoCellAttachment.lift_incl]
        have h := diskToComplex_edgeDisk hx (⟨0, hx⟩, 0)
        rw [show letterMap x (⟨0, hx⟩, 0) = WedgeSum.base _ from
          incl_exp_flipParam _ _ (.inl rfl)] at h
        refine (congrArg _ (WedgeSum.lift_base _ _ _)).trans (Eq.trans ?_ h)
        change diskToComplex hx (edgeDisk (nameWord ν x).length 0 0) = _
        rw [length_nameWord]
        rfl
      · obtain ⟨k, b, hk⟩ := exists_position hS s
        obtain rfl : (x[k]).1 = s := by rw [hk]
        change wordSpaceToComplex hν hx (TwoCellAttachment.lift _ _ (TwoCellAttachment.incl _
          (WedgeSum.incl _ _ _))) = TwoCellAttachment.incl _ (WedgeSum.incl _ _ _)
        rw [TwoCellAttachment.lift_incl]
        have h1 : WedgeSum.incl (fun _ : S => (1 : Circle)) (x[k]).1 (unitToCircle t) =
            letterMap x (k, ⟨_, flipParam_mem (b := !(x[k]).2) t.2⟩) := by
          rw [letterMap, unitToCircle_apply]
          simp only [flipParam_flipParam]
        rw [h1, sidesMap_letterMap]
        refine Eq.trans ?_ (diskToComplex_edgeDisk hx _)
        change diskToComplex hx (edgeDisk (nameWord ν x).length _ _) = _
        rw [length_nameWord]
    · refine ContinuousMap.ext fun q => ?_
      change wordSpaceToComplex hν hx
        (TwoCellAttachment.lift _ _ (TwoCellAttachment.cell _ _ q)) = _
      rw [TwoCellAttachment.lift_cell]
      exact diskToComplex_squareDisk hx q
  continuous_toFun := (wordSpaceToComplex hν hx).continuous
  continuous_invFun := ContinuousMap.continuous _

end Homeomorph

end TopComb.TriangulatedSurfaces
