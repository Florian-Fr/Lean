module

public import TopComb.FramedManifolds.PathPairs
public import TopComb.InvolutionSignature.IdempotentThom
public import TopComb.InvolutionSignature.TubeForm

@[expose] public section

/-!
# The index of the form of the tube of the double of a bundle

Let `Q` be a continuous family of idempotents of rank `r` on a normed space `V` over a space `Y`,
with image bundle `ν`. The tube of radius `ρ` of `ν ⊕ ν` is the space of the triples `(y, u, w)`
with `u, w ∈ ν_y` and `‖u‖² + ‖w‖² < ρ²` (`TopComb.InvolutionSignature.doubleTube`), and the
involution is `(y, u, w) ↦ (y, w, u)`. A subset `U` of the tube is a lower set
(`TopComb.InvolutionSignature.IsLowerSet`) if `u ≠ 0` on `U`, if `U` contains with `(y, u, w)` all
`(y, u, t w)`, `0 ≤ t ≤ 1`, and with `(y, u, 0)` all `(y, s u, 0)`, `s ≥ 1`, in the tube, and if it
contains the `(y, u, 0)` with `‖u‖ ≥ η`, for one `η < ρ`. The pairs of the tube and `U` and of `ν`
and the complement of the zero section have the same cohomology.

For a piece with this involution and with such a lower set the index of the form is the index of
the form `(x, x') ↦ λ(x ⌣ x')` on `Hᵖ(Y; ℝ)` with `λ(z) = ⟨π^*z ⌣ Θ_u ⌣ Θ_w, [N]⟩`
(`TopComb.InvolutionSignature.quadIndex_form_doubleTube`).
-/

noncomputable section

open Set Topology TauCeti Module Function
open TopComb.FramedManifolds
open scoped unitInterval

namespace TopComb.InvolutionSignature

variable {Y V : Type} [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : C(Y, V →L[ℝ] V)} {ρ : ℝ}

/-- **The tube of `ν ⊕ ν`**: the triples `(y, u, w)` with `u, w` in the image of `Q_y` and
`‖u‖² + ‖w‖² < ρ²`. -/
def doubleTube (Q : C(Y, V →L[ℝ] V)) (ρ : ℝ) : Set (Y × V × V) :=
  {z | Q z.1 z.2.1 = z.2.1 ∧ Q z.1 z.2.2 = z.2.2 ∧ ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2 < ρ ^ 2}

/-- The projection of the tube to `Y`. -/
def tubeProj (Q : C(Y, V →L[ℝ] V)) (ρ : ℝ) : C(doubleTube Q ρ, Y) := ⟨fun z ↦ z.1.1, by fun_prop⟩

/-- The projection `(y, u, w) ↦ (y, u)`. -/
def tubeFst (Q : C(Y, V →L[ℝ] V)) (ρ : ℝ) : C(doubleTube Q ρ, imageBundle Q) :=
  ⟨fun z ↦ ⟨(z.1.1, z.1.2.1), z.2.1⟩, by fun_prop⟩

/-- The projection `(y, u, w) ↦ (y, w)`. -/
def tubeSnd (Q : C(Y, V →L[ℝ] V)) (ρ : ℝ) : C(doubleTube Q ρ, imageBundle Q) :=
  ⟨fun z ↦ ⟨(z.1.1, z.1.2.2), z.2.2.1⟩, by fun_prop⟩

/-- The involution `(y, u, w) ↦ (y, w, u)`. -/
def tubeSwap (Q : C(Y, V →L[ℝ] V)) (ρ : ℝ) : C(doubleTube Q ρ, doubleTube Q ρ) :=
  ⟨fun z ↦ ⟨(z.1.1, z.1.2.2, z.1.2.1), z.2.2.1, z.2.1, by
    simpa only [add_comm] using z.2.2.2⟩, by fun_prop⟩

/-- The triples with `u ≠ 0` or `w ≠ 0`. -/
def tubeCompl (Q : C(Y, V →L[ℝ] V)) (ρ : ℝ) : Set (doubleTube Q ρ) :=
  tubeFst Q ρ ⁻¹' imageBundleCompl Q ∪ tubeSnd Q ρ ⁻¹' imageBundleCompl Q

/-- **Lower sets of the tube.** -/
structure IsLowerSet (U : Set (doubleTube Q ρ)) : Prop where
  fst_ne_zero : ∀ z ∈ U, z.1.2.1 ≠ 0
  smul_snd : ∀ z ∈ U, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ h : (z.1.1, z.1.2.1, t • z.1.2.2) ∈ doubleTube Q ρ,
    (⟨_, h⟩ : doubleTube Q ρ) ∈ U
  smul_fst : ∀ (y : Y) (u : V) (h : (y, u, 0) ∈ doubleTube Q ρ), (⟨_, h⟩ : doubleTube Q ρ) ∈ U →
    ∀ s : ℝ, 1 ≤ s → ∀ h' : (y, s • u, 0) ∈ doubleTube Q ρ, (⟨_, h'⟩ : doubleTube Q ρ) ∈ U
  exists_radius : ∃ η, 0 < η ∧ η < ρ ∧ ∀ (y : Y) (u : V) (h : (y, u, 0) ∈ doubleTube Q ρ),
    η ≤ ‖u‖ → (⟨_, h⟩ : doubleTube Q ρ) ∈ U

section Homotopies

variable {k : Type} [Field k]

theorem smul_mem_doubleTube {y : Y} {u w : V} (h : (y, u, w) ∈ doubleTube Q ρ) {s t : ℝ}
    (hs₀ : 0 ≤ s) (hs : s ≤ 1) (ht₀ : 0 ≤ t) (ht : t ≤ 1) :
    (y, s • u, t • w) ∈ doubleTube Q ρ := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨?_, ?_, lt_of_le_of_lt (add_le_add ?_ ?_) h₃⟩
  · change Q y (s • u) = s • u
    rw [map_smul]
    exact congrArg _ h₁
  · change Q y (t • w) = t • w
    rw [map_smul]
    exact congrArg _ h₂
  · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, Real.norm_of_nonneg hs₀]
    exact mul_le_of_le_one_left (norm_nonneg _) hs
  · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, Real.norm_of_nonneg ht₀]
    exact mul_le_of_le_one_left (norm_nonneg _) ht

/-- The projection of the image bundle is a homotopy equivalence. -/
def imageBundleEquiv (Q : C(Y, V →L[ℝ] V)) :
    ContinuousMap.HomotopyEquiv (imageBundle Q) Y where
  toFun := imageBundleProj Q
  invFun := ⟨fun y ↦ ⟨(y, 0), map_zero (Q y)⟩, by fun_prop⟩
  left_inv := ⟨
    { toFun := fun p ↦ ⟨(p.2.1.1, (p.1 : ℝ) • p.2.1.2), by
        change Q _ ((p.1 : ℝ) • p.2.1.2) = _
        rw [map_smul]
        exact congrArg _ p.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ Subtype.ext (Prod.ext rfl (zero_smul ℝ _))
      map_one_left := fun z ↦ Subtype.ext (Prod.ext rfl (one_smul ℝ _)) }⟩
  right_inv := .refl _

/-- The projection of the tube is a homotopy equivalence. -/
def tubeEquiv (Q : C(Y, V →L[ℝ] V)) (hρ : 0 < ρ) :
    ContinuousMap.HomotopyEquiv (doubleTube Q ρ) Y where
  toFun := tubeProj Q ρ
  invFun := ⟨fun y ↦ ⟨(y, 0, 0), map_zero (Q y), map_zero (Q y), by
    simpa using pow_pos hρ 2⟩, by fun_prop⟩
  left_inv := ⟨
    { toFun := fun p ↦ ⟨(p.2.1.1, (p.1 : ℝ) • p.2.1.2.1, (p.1 : ℝ) • p.2.1.2.2),
        smul_mem_doubleTube p.2.2 p.1.2.1 p.1.2.2 p.1.2.1 p.1.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ Subtype.ext
        (Prod.ext rfl (Prod.ext (zero_smul ℝ _) (zero_smul ℝ _)))
      map_one_left := fun z ↦ Subtype.ext
        (Prod.ext rfl (Prod.ext (one_smul ℝ _) (one_smul ℝ _))) }⟩
  right_inv := .refl _

theorem bijective_absPull_tubeFst (hρ : 0 < ρ) (n : ℕ) :
    Bijective (absPull (k := k) (tubeFst Q ρ) n) := by
  have h₁ := bijective_absPull_of_homotopyEquiv (k := k) (tubeEquiv Q hρ) n
  have h₂ := bijective_absPull_of_homotopyEquiv (k := k) (imageBundleEquiv Q) n
  have h : ⇑(absPull (k := k) (tubeEquiv Q hρ).toFun n) =
      absPull (tubeFst Q ρ) n ∘ absPull (imageBundleEquiv Q).toFun n :=
    funext fun a ↦ (absPull_absPull (tubeFst Q ρ) (imageBundleProj Q) n a).symm
  rw [h] at h₁
  exact (Bijective.of_comp_iff _ h₂).1 h₁

variable {U : Set (doubleTube Q ρ)}

theorem IsLowerSet.mapsTo_tubeFst (hU : IsLowerSet U) :
    MapsTo (tubeFst Q ρ) U (imageBundleCompl Q) := hU.fst_ne_zero

theorem mk_mem_doubleTube {y : Y} {u : V} (hu : Q y u = u) (hρ : ‖u‖ < ρ) :
    (y, u, (0 : V)) ∈ doubleTube Q ρ := by
  refine ⟨hu, map_zero _, ?_⟩
  change ‖u‖ ^ 2 + ‖(0 : V)‖ ^ 2 < ρ ^ 2
  rw [norm_zero, zero_pow two_ne_zero, add_zero]
  exact pow_lt_pow_left₀ hρ (norm_nonneg _) two_ne_zero

theorem norm_lt_of_mem_doubleTube (hρ : 0 < ρ) {z : Y × V × V} (h : z ∈ doubleTube Q ρ) :
    ‖z.2.1‖ < ρ :=
  lt_of_pow_lt_pow_left₀ 2 hρ.le ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt h.2.2)

theorem map_smul_eq {y : Y} {u : V} (h : Q y u = u) (s : ℝ) : Q y (s • u) = s • u := by
  rw [map_smul, h]

/-- The positive factor `(1 - t) + t η / ‖u‖`: it carries `u` to a vector of norm
`(1 - t) ‖u‖ + t η`. -/
def radialFactor (η t a : ℝ) : ℝ := (1 - t) + t * (η / a)

theorem radialFactor_pos {η t a : ℝ} (hη : 0 < η) (ha : 0 < a) (ht₀ : 0 ≤ t) (ht : t ≤ 1) :
    0 < radialFactor η t a := by
  unfold radialFactor
  rcases ht₀.eq_or_lt with rfl | h
  · simp
  · have := mul_pos h (div_pos hη ha)
    linarith

theorem radialFactor_mul {η t a : ℝ} (ha : 0 < a) :
    radialFactor η t a * a = (1 - t) * a + t * η := by
  unfold radialFactor
  field_simp

/-- **A lower set is homotopy equivalent to the complement of the zero section.** -/
theorem IsLowerSet.exists_homotopyEquiv (hU : IsLowerSet U) (hρ : 0 < ρ) :
    ∃ e : ContinuousMap.HomotopyEquiv U (imageBundleCompl Q),
      e.toFun = restrictSub (tubeFst Q ρ) hU.mapsTo_tubeFst := by
  obtain ⟨η, hη, hηρ, hU'⟩ := hU.exists_radius
  have hn (z : imageBundleCompl Q) : 0 < ‖z.1.1.2‖ := norm_pos_iff.2 z.2
  have hnU (z : U) : 0 < ‖z.1.1.2.1‖ := norm_pos_iff.2 (hU.fst_ne_zero _ z.2)
  have hnorm {t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ 1) {u : V} (hu : 0 < ‖u‖) :
      ‖radialFactor η t ‖u‖ • u‖ = (1 - t) * ‖u‖ + t * η := by
    rw [norm_smul, Real.norm_of_nonneg (radialFactor_pos hη hu ht₀ ht).le, radialFactor_mul hu]
  have hlt {t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ 1) {a : ℝ} (ha : a < ρ) :
      (1 - t) * a + t * η < ρ := by
    rcases ht₀.eq_or_lt with rfl | h
    · simpa using ha
    · nlinarith [mul_pos h (sub_pos.2 hηρ), mul_nonneg (sub_nonneg.2 ht) (sub_pos.2 ha).le]
  let g : C(imageBundleCompl Q, U) :=
    ⟨fun z ↦ ⟨⟨(z.1.1.1, radialFactor η 1 ‖z.1.1.2‖ • z.1.1.2, 0),
      mk_mem_doubleTube (map_smul_eq z.1.2 _) (by
        rw [hnorm zero_le_one le_rfl (hn z)]
        linarith)⟩, hU' _ _ _ (by
        rw [hnorm zero_le_one le_rfl (hn z)]
        linarith)⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
        (Continuous.prodMk (Continuous.smul ?_ (by fun_prop)) continuous_const)) _) _
      unfold radialFactor
      refine continuous_const.add (continuous_const.mul (continuous_const.div (by fun_prop) ?_))
      exact fun z ↦ (hn z).ne'⟩
  have hU₀ (z : U) : (z.1.1.1, z.1.1.2.1, (0 : V)) ∈ doubleTube Q ρ :=
    mk_mem_doubleTube z.1.2.1 (norm_lt_of_mem_doubleTube hρ z.1.2)
  have hU₁ (z : U) : (⟨_, hU₀ z⟩ : doubleTube Q ρ) ∈ U := by
    have := hU.smul_snd _ z.2 0 le_rfl zero_le_one (by simpa using hU₀ z)
    simpa using this
  let H₁ : (ContinuousMap.id U).Homotopy ⟨fun z ↦ ⟨⟨_, hU₀ z⟩, hU₁ z⟩, by fun_prop⟩ :=
    { toFun := fun p ↦ ⟨⟨(p.2.1.1.1, p.2.1.1.2.1, (1 - (p.1 : ℝ)) • p.2.1.1.2.2), by
          simpa using smul_mem_doubleTube p.2.1.2 zero_le_one le_rfl
            (sub_nonneg.2 p.1.2.2) (sub_le_self 1 p.1.2.1)⟩,
        hU.smul_snd _ p.2.2 _ (sub_nonneg.2 p.1.2.2) (sub_le_self 1 p.1.2.1) _⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ Subtype.ext (Subtype.ext (by simp))
      map_one_left := fun z ↦ Subtype.ext (Subtype.ext (by simp)) }
  have hmem (p : I × U) : (p.2.1.1.1, radialFactor η p.1 ‖p.2.1.1.2.1‖ • p.2.1.1.2.1, (0 : V)) ∈
      doubleTube Q ρ :=
    mk_mem_doubleTube (map_smul_eq p.2.1.2.1 _) (by
      rw [hnorm p.1.2.1 p.1.2.2 (hnU p.2)]
      exact hlt p.1.2.1 p.1.2.2 (norm_lt_of_mem_doubleTube hρ p.2.1.2))
  have hmemU (p : I × U) : (⟨_, hmem p⟩ : doubleTube Q ρ) ∈ U := by
    have h₀ := p.1.2.1
    have h₁ := p.1.2.2
    rcases le_total η ‖p.2.1.1.2.1‖ with h | h
    · refine hU' _ _ _ ?_
      rw [hnorm h₀ h₁ (hnU p.2)]
      nlinarith
    · refine hU.smul_fst _ _ (hU₀ p.2) (hU₁ p.2) _ ?_ _
      have : 1 ≤ η / ‖p.2.1.1.2.1‖ := (one_le_div (hnU p.2)).2 h
      unfold radialFactor
      nlinarith
  let H₂ : ContinuousMap.Homotopy ⟨fun z : U ↦ (⟨⟨_, hU₀ z⟩, hU₁ z⟩ : U), by fun_prop⟩
      (g.comp (restrictSub (tubeFst Q ρ) hU.mapsTo_tubeFst)) :=
    { toFun := fun p ↦ ⟨⟨_, hmem p⟩, hmemU p⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
          (Continuous.prodMk (Continuous.smul ?_ (by fun_prop)) continuous_const)) _) _
        unfold radialFactor
        refine Continuous.add (by fun_prop) (Continuous.mul (by fun_prop)
          (continuous_const.div (by fun_prop) ?_))
        exact fun p ↦ (hnU p.2).ne'
      map_zero_left := fun z ↦ Subtype.ext (Subtype.ext (by simp [radialFactor]))
      map_one_left := fun z ↦ rfl }
  let H₃ : ((restrictSub (tubeFst Q ρ) hU.mapsTo_tubeFst).comp g).Homotopy
      (ContinuousMap.id _) :=
    { toFun := fun p ↦ ⟨⟨(p.2.1.1.1, radialFactor η (1 - p.1) ‖p.2.1.1.2‖ • p.2.1.1.2),
          map_smul_eq p.2.1.2 _⟩, smul_ne_zero (radialFactor_pos hη (hn p.2)
            (sub_nonneg.2 p.1.2.2) (sub_le_self 1 p.1.2.1)).ne' p.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
          (Continuous.smul ?_ (by fun_prop))) _) _
        unfold radialFactor
        refine Continuous.add (by fun_prop) (Continuous.mul (by fun_prop)
          (continuous_const.div (by fun_prop) ?_))
        exact fun p ↦ (hn p.2).ne'
      map_zero_left := fun z ↦ Subtype.ext (Subtype.ext (by simp; rfl))
      map_one_left := fun z ↦ Subtype.ext (Subtype.ext (by simp [radialFactor])) }
  exact ⟨⟨_, g, ⟨(H₁.trans H₂).symm⟩, ⟨H₃⟩⟩, rfl⟩

/-- **The cohomology of the tube relative to a lower set** is the cohomology of the image bundle
relative to the complement of the zero section. -/
theorem IsLowerSet.bijective_pairPull (hU : IsLowerSet U) (hρ : 0 < ρ) (n : ℕ) :
    Bijective (pairPull (k := k) (tubeFst Q ρ) hU.mapsTo_tubeFst n) := by
  obtain ⟨e, he⟩ := hU.exists_homotopyEquiv hρ
  refine bijective_pairPull_of_bijective _ _ (bijective_absPull_tubeFst hρ) (fun n ↦ ?_) n
  rw [← he]
  exact bijective_absPull_of_homotopyEquiv e n

end Homotopies

section Index

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space (doubleTube Q ρ)] [ChartedSpace E (doubleTube Q ρ)] {n m p r : ℕ}
  (o : HomologicalOrientation (doubleTube Q ρ) E (n + 1)) (hn : finrank ℝ E = n + 1)

theorem isOpen_imageBundleCompl : IsOpen (imageBundleCompl Q) :=
  isOpen_ne_fun (by fun_prop) continuous_const

omit [T2Space (doubleTube Q ρ)] in
theorem isOpen_tubeCompl : IsOpen (tubeCompl Q ρ) :=
  (isOpen_imageBundleCompl.preimage (tubeFst Q ρ).continuous).union
    (isOpen_imageBundleCompl.preimage (tubeSnd Q ρ).continuous)

omit [T2Space (doubleTube Q ρ)] in
/-- The complement of the triples with `u ≠ 0` or `w ≠ 0` is the zero section. -/
theorem isCompact_compl_tubeCompl [CompactSpace Y] (hρ : 0 < ρ) : IsCompact (tubeCompl Q ρ)ᶜ := by
  let s : C(Y, doubleTube Q ρ) := (tubeEquiv Q hρ).invFun
  convert isCompact_range s.continuous using 1
  ext z
  refine ⟨fun hz ↦ ⟨z.1.1, Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))⟩, ?_⟩
  · exact (by_contra fun h ↦ hz (.inl (Ne.symm h)) : (0 : V) = z.1.2.1)
  · exact (by_contra fun h ↦ hz (.inr (Ne.symm h)) : (0 : V) = z.1.2.2)
  · rintro ⟨y, rfl⟩ (h | h)
    exacts [h rfl, h rfl]

/-- **The product `Θ_u ⌣ Θ_w`** of the two pull-backs of a class of the image bundle. -/
def tubeClass (ρ : ℝ) (Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) r) :
    PairH ℝ (doubleTube Q ρ) (tubeCompl Q ρ) (r + r) :=
  unionCup (isOpen_imageBundleCompl.preimage (tubeFst Q ρ).continuous)
    (isOpen_imageBundleCompl.preimage (tubeSnd Q ρ).continuous) rfl
    (pairPull (tubeFst Q ρ) (mapsTo_preimage' _ _) r Θ)
    (pairPull (tubeSnd Q ρ) (mapsTo_preimage' _ _) r Θ)

/-- **The functional of the tube**: `z ↦ ⟨π^*z ⌣ Θ_u ⌣ Θ_w, [N]⟩`. -/
def tubeFunctional [CompactSpace Y] (hρ : 0 < ρ)
    (Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) r) (h : (p + p) + (r + r) = n + 1) :
    AbsH ℝ Y (p + p) →ₗ[ℝ] ℝ :=
  endFunctional o hn (isCompact_compl_tubeCompl hρ) ∘ₗ
    cupPull (tubeCompl Q ρ) (tubeProj Q ρ) h (tubeClass ρ Θ)

/-- The functional on the base for a piece with a lower set is the functional of the tube. -/
theorem baseFunctional_eq_tubeFunctional [CompactSpace Y] (hρ : 0 < ρ) (P : Piece (doubleTube Q ρ))
    (hT : P.T = tubeSwap Q ρ) (hU : IsLowerSet P.low)
    (Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) r) (h : (p + p) + (r + r) = n + 1) :
    P.baseFunctional o hn (tubeProj Q ρ) (pairPull (tubeFst Q ρ) hU.mapsTo_tubeFst r Θ) h =
      tubeFunctional o hn hρ Θ h := by
  have hup : MapsTo (tubeSnd Q ρ) P.up (imageBundleCompl Q) := fun z hz ↦ by
    have := hU.fst_ne_zero _ (P.mapsTo_up hz)
    rw [hT] at this
    exact this
  have h₁ : P.low ⊆ tubeFst Q ρ ⁻¹' imageBundleCompl Q := hU.mapsTo_tubeFst
  have h₂ : P.up ⊆ tubeSnd Q ρ ⁻¹' imageBundleCompl Q := hup
  have h₃ : P.low ∪ P.up ⊆ tubeCompl Q ρ := union_subset_union h₁ h₂
  have h₄ : pairPull P.T P.mapsTo_up r (pairPull (tubeFst Q ρ) hU.mapsTo_tubeFst r Θ) =
      pairPull (tubeSnd Q ρ) hup r Θ := by
    refine (pairPull_pairPull _ _ _ _ r Θ).trans
      (LinearMap.congr_fun (pairPull_congr ?_ _ _ r) Θ)
    rw [hT]
    rfl
  have e₁ : pairPull (tubeFst Q ρ) hU.mapsTo_tubeFst r Θ =
      res h₁ r (pairPull (tubeFst Q ρ) (mapsTo_preimage' _ _) r Θ) :=
    (res_pairPull (tubeFst Q ρ) (mapsTo_preimage' _ _) h₁ r Θ).symm
  have e₂ : pairPull (tubeSnd Q ρ) hup r Θ =
      res h₂ r (pairPull (tubeSnd Q ρ) (mapsTo_preimage' _ _) r Θ) :=
    (res_pairPull (tubeSnd Q ρ) (mapsTo_preimage' _ _) h₂ r Θ).symm
  have h₅ : unionCup P.isOpen_low P.isOpen_up rfl (pairPull (tubeFst Q ρ) hU.mapsTo_tubeFst r Θ)
      (pairPull P.T P.mapsTo_up r (pairPull (tubeFst Q ρ) hU.mapsTo_tubeFst r Θ)) =
        res h₃ (r + r) (tubeClass ρ Θ) := by
    rw [h₄, e₁, e₂]
    exact unionCup_res _ _ _ _ rfl h₁ h₂ _ _
  obtain ⟨c, hc⟩ : ∃ c, c = tubeClass ρ Θ := ⟨_, rfl⟩
  refine LinearMap.ext fun z ↦ ?_
  rw [Piece.baseFunctional, h₅, tubeFunctional, ← hc]
  have h₆ : cupPull (P.low ∪ P.up) (tubeProj Q ρ) h (res h₃ (r + r) c) z =
      res h₃ (n + 1) (cupPull (tubeCompl Q ρ) (tubeProj Q ρ) h c z) :=
    (pairPull_cupPull (ContinuousMap.id _) (mapsTo_id_of_subset h₃) (tubeProj Q ρ) h c z).symm
  exact (congrArg (endFunctional o hn P.isCompact) h₆).trans
    (endFunctional_res_of_subset o hn P.isCompact (isCompact_compl_tubeCompl hρ) h₃ _)

/-- **The index of the form near the critical points**: for a piece on the tube of `ν ⊕ ν` with the
involution `(y, u, w) ↦ (y, w, u)` and a lower set, and for a class `Θ` that is not zero on the
fibres of `ν`, whose rank `r ≥ 2` is even, the index of the form is the index of the form
`(x, x') ↦ ⟨π^*(x ⌣ x') ⌣ Θ_u ⌣ Θ_w, [N]⟩` on `Hᵖ(Y; ℝ)`. -/
theorem quadIndex_form_doubleTube [CompactSpace Y] [FiniteDimensional ℝ V] (hρ : 0 < ρ)
    (hQ : ∀ y, IsIdempotentElem (Q y)) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : 2 ≤ finrank ℝ F) (hr : ∀ y, finrank ℝ (Q y : V →ₗ[ℝ] V).range = finrank ℝ F)
    (he : Even (finrank ℝ F)) {Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) (finrank ℝ F)}
    (hΘ : IsNonzeroOnFibres F Θ) (P : Piece (doubleTube Q ρ)) (hT : P.T = tubeSwap Q ρ)
    (hU : IsLowerSet P.low) (h : p + finrank ℝ F = m) (hm : m + m = n + 1)
    (h₂ : (p + p) + (finrank ℝ F + finrank ℝ F) = n + 1) :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (P.form (k := ℝ) o hn hm)) =
      quadIndex (LinearMap.BilinMap.toQuadraticMap
        (Piece.baseForm (tubeFunctional o hn hρ Θ h₂))) := by
  rw [← baseFunctional_eq_tubeFunctional o hn hρ P hT hU Θ h₂]
  refine P.quadIndex_form_eq_base o hn (tubeProj Q ρ) (by rw [hT]; rfl) _ h hm h₂ he ?_
  have h₁ : ⇑(cupPull P.low (tubeProj Q ρ) h (pairPull (tubeFst Q ρ) hU.mapsTo_tubeFst _ Θ)) =
      pairPull (tubeFst Q ρ) hU.mapsTo_tubeFst m ∘
        cupPull (imageBundleCompl Q) (imageBundleProj Q) h Θ :=
    funext fun x ↦ (pairPull_cupPull (tubeFst Q ρ) hU.mapsTo_tubeFst (imageBundleProj Q) h Θ x).symm
  rw [h₁]
  exact (hU.bijective_pairPull hρ m).comp (bijective_cupPull_imageBundle hQ hF hr hΘ h)

end Index

end TopComb.InvolutionSignature
