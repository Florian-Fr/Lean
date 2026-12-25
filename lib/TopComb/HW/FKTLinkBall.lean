module

public import TopComb.HW.FKTLemma5Balls
public import TopComb.HW.FKTWeberDisj
public import TopComb.Unknot.LinkBoundary

@[expose] public section

/-!
# Step B of Weber's theorem: closed faces as PL balls

* `face_eq_stdFace`, `isPLBallE_face`, `notMem_plBoundary_face`: a closed face with `n + 1`
  vertices is a PL `n`-ball; its points with all coordinates positive are not on its boundary.
* `faceEmb`: the affine embedding of a face; `faceApexSet`, `faceApex`: an open family of points
  of the open face.
-/

noncomputable section

open Set Finset Module Geometry

namespace TopComb.HW

variable {N d : ℕ}

/-! ### Closed faces as PL balls -/

section Faces

theorem face_eq_stdFace (T : Finset (Fin (N + 1))) : face T = stdFace T := by
  classical
  rw [face_eq_convexHull, stdFace, Finset.coe_image]

/-- **A closed face with `n + 1` vertices is a PL `n`-ball.** -/
theorem isPLBallE_face {T : Finset (Fin (N + 1))} {n : ℕ} (hT : #T = n + 1) :
    IsPLBallE n (face T) := by
  classical
  rw [face_eq_stdFace]
  have hne : (stdFace T).Nonempty := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < #T)
    exact ⟨_, subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv))⟩
  have := isPLBall_of_isCell (isCell_stdFace T) hne
  rwa [finrank_vectorSpan_stdFace hT] at this

/-- The coordinate embedding of `ℝ^{m+2}` onto the coordinates of a face `T` with `m + 2`
vertices. -/
def faceEmb {m : ℕ} (T : Finset (Fin (N + 1))) (hT : #T = m + 2) :
    (Fin (m + 2) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) :=
  ∑ j : Fin (m + 2), (LinearMap.proj j).smulRight (Pi.single (T.orderEmbOfFin hT j) 1)

theorem faceEmb_apply {m : ℕ} {T : Finset (Fin (N + 1))} (hT : #T = m + 2) (y : Fin (m + 2) → ℝ) :
    faceEmb T hT y = ∑ j, y j • (Pi.single (T.orderEmbOfFin hT j) 1 : Fin (N + 1) → ℝ) := by
  simp [faceEmb]

theorem faceEmb_apply_emb {m : ℕ} {T : Finset (Fin (N + 1))} (hT : #T = m + 2)
    (y : Fin (m + 2) → ℝ) (j : Fin (m + 2)) : faceEmb T hT y (T.orderEmbOfFin hT j) = y j := by
  rw [faceEmb_apply, Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [(T.orderEmbOfFin hT).injective.ne hj']
  · simp

theorem faceEmb_injective {m : ℕ} {T : Finset (Fin (N + 1))} (hT : #T = m + 2) :
    Function.Injective (faceEmb T hT) := fun y y' h => funext fun j => by
  rw [← faceEmb_apply_emb hT y j, ← faceEmb_apply_emb hT y' j, h]

theorem faceEmb_image {m : ℕ} {T : Finset (Fin (N + 1))} (hT : #T = m + 2) :
    faceEmb T hT '' stdFace (Finset.univ : Finset (Fin (m + 2))) = face T := by
  classical
  rw [stdFace, ← LinearMap.coe_toAffineMap, AffineMap.image_convexHull, face_eq_convexHull,
    Finset.coe_image, ← Set.image_comp]
  congr 1
  ext x
  simp only [Finset.coe_univ, Set.image_univ, Set.mem_range, Function.comp_apply,
    LinearMap.coe_toAffineMap, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨T.orderEmbOfFin hT j, Finset.orderEmbOfFin_mem T hT j, ?_⟩
    rw [faceEmb_apply, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [hj']
    · simp
  · rintro ⟨i, hi, rfl⟩
    have hi' : i ∈ Set.range (T.orderEmbOfFin hT) := by
      rw [Finset.range_orderEmbOfFin]; exact hi
    obtain ⟨j, rfl⟩ := hi'
    refine ⟨j, ?_⟩
    rw [faceEmb_apply, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [hj']
    · simp

/-- **Interior points of a closed face**: a point of `face T` (`#T ≥ 2`) whose coordinates in `T`
are all positive is not on the boundary of the ball `face T`. -/
theorem notMem_plBoundary_face {m : ℕ} {T : Finset (Fin (N + 1))} (hT : #T = m + 2)
    {x : Fin (N + 1) → ℝ} (hx : x ∈ face T) (hpos : ∀ i ∈ T, 0 < x i) :
    x ∉ plBoundary (m + 1) (face T) := by
  classical
  set L := faceEmb T hT with hL
  have hcp : IsCompactPolyhedron (stdFace (Finset.univ : Finset (Fin (m + 2)))) :=
    (isCell_stdFace _).isCompactPolyhedron
  have hpl : TauCeti.IsPLOn L (stdFace (Finset.univ : Finset (Fin (m + 2)))) :=
    (isPiecewiseAffineOn_affineMap L.toAffineMap _).isPLOn
  let e := PLEquiv.ofInjOn' hcp hpl (faceEmb_injective hT).injOn (faceEmb_image hT)
  obtain ⟨y, hy, rfl⟩ := (faceEmb_image hT).ge hx
  have hey : (e.toHomeomorph ⟨y, hy⟩ : Fin (N + 1) → ℝ) = L y := PLEquiv.ofInjOn'_apply _ _ _ _ _
  rw [← hey, e.image_plBoundary (isPLBall_stdFace_univ m), mem_plBoundary_stdFace_iff hy]
  rintro ⟨j, hj⟩
  have := hpos _ (Finset.orderEmbOfFin_mem T hT j)
  rw [faceEmb_apply_emb] at this
  exact this.ne' hj

/-- A point of a PL ball off its boundary is a PL interior point. -/
theorem isPLInteriorPoint_of_notMem_plBoundary {s k : ℕ} {V : Set (Fin s → ℝ)}
    (hV : IsPLBallE k V) {x : Fin s → ℝ} (hx : x ∉ plBoundary k V) :
    IsPLInteriorPoint k V x :=
  ⟨V, subset_rfl, hV, self_mem_nhdsWithin, hx⟩

end Faces

/-! ### Interior apexes of a closed face -/

section Apex

variable {T : Finset (Fin (N + 1))} {e₀ : Fin (N + 1)}

/-- The affine parametrization `w ↦ e₀ + ∑ⱼ wⱼ (eⱼ - e₀)` of the plane of `face T`, by the
coordinates `wⱼ`, `j ∈ T ∖ {e₀}`. -/
def faceApex (T : Finset (Fin (N + 1))) (e₀ : Fin (N + 1)) :
    (↥(T.erase e₀) → ℝ) →ᵃ[ℝ] (Fin (N + 1) → ℝ) :=
  (∑ j : ↥(T.erase e₀), (LinearMap.proj j).smulRight
    ((Pi.single j.1 1 : Fin (N + 1) → ℝ) - Pi.single e₀ 1)).toAffineMap +
    AffineMap.const ℝ (↥(T.erase e₀) → ℝ) (Pi.single e₀ 1 : Fin (N + 1) → ℝ)

theorem faceApex_apply (w : ↥(T.erase e₀) → ℝ) (i : Fin (N + 1)) :
    faceApex T e₀ w i = ∑ j, w j * (Pi.single j.1 (1 : ℝ) : Fin (N + 1) → ℝ) i -
      (∑ j, w j) * (Pi.single e₀ (1 : ℝ) : Fin (N + 1) → ℝ) i +
        (Pi.single e₀ (1 : ℝ) : Fin (N + 1) → ℝ) i := by
  simp [faceApex, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

theorem faceApex_apply_mem (w : ↥(T.erase e₀) → ℝ) (j : ↥(T.erase e₀)) :
    faceApex T e₀ w j.1 = w j := by
  have hj : j.1 ≠ e₀ := (Finset.mem_erase.1 j.2).1
  rw [faceApex_apply, Finset.sum_eq_single j]
  · simp [hj]
  · intro j' _ hj'
    have : j'.1 ≠ j.1 := fun h => hj' (Subtype.ext h)
    simp [this]
  · simp

theorem faceApex_apply_base (w : ↥(T.erase e₀) → ℝ) :
    faceApex T e₀ w e₀ = 1 - ∑ j, w j := by
  rw [faceApex_apply, Finset.sum_eq_zero fun j _ => by
    simp [(Finset.mem_erase.1 j.2).1]]
  simp only [Pi.single_eq_same]
  ring

theorem faceApex_apply_out (he₀ : e₀ ∈ T) (w : ↥(T.erase e₀) → ℝ) {i : Fin (N + 1)}
    (hi : i ∉ T) : faceApex T e₀ w i = 0 := by
  rw [faceApex_apply]
  have hie : i ≠ e₀ := fun h => hi (h ▸ he₀)
  rw [Finset.sum_eq_zero fun j _ => by
    have : j.1 ≠ i := fun h => hi (h ▸ (Finset.mem_erase.1 j.2).2)
    simp [this.symm]]
  simp [hie]

theorem faceApex_injective : Function.Injective (faceApex T e₀) := fun w w' h =>
  funext fun j => by rw [← faceApex_apply_mem w j, ← faceApex_apply_mem w' j, h]

/-- The open set of apex coordinates of points of the open face. -/
def faceApexSet (T : Finset (Fin (N + 1))) (e₀ : Fin (N + 1)) : Set (↥(T.erase e₀) → ℝ) :=
  {w | (∀ j, 0 < w j) ∧ ∑ j, w j < 1}

theorem isOpen_faceApexSet : IsOpen (faceApexSet T e₀) := by
  have h1 : IsOpen {w : ↥(T.erase e₀) → ℝ | ∀ j, 0 < w j} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have h2 : Continuous fun w : ↥(T.erase e₀) → ℝ => ∑ j, w j := by fun_prop
  exact h1.inter (isOpen_lt h2 continuous_const)

theorem faceApexSet_nonempty (he₀ : e₀ ∈ T) : (faceApexSet T e₀).Nonempty := by
  refine ⟨fun _ => ((#T : ℝ))⁻¹, fun _ => inv_pos.2 (by
    have : 0 < #T := Finset.card_pos.2 ⟨e₀, he₀⟩
    exact_mod_cast this), ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem he₀,
    nsmul_eq_mul]
  have hT : 0 < #T := Finset.card_pos.2 ⟨e₀, he₀⟩
  have hT' : ((#T - 1 : ℕ) : ℝ) = (#T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hT', ← div_eq_mul_inv, div_lt_one (by exact_mod_cast hT)]
  linarith

/-- The apexes of the open set lie in the open face. -/
theorem faceApex_mem (he₀ : e₀ ∈ T) {w : ↥(T.erase e₀) → ℝ} (hw : w ∈ faceApexSet T e₀) :
    faceApex T e₀ w ∈ face T ∧ ∀ i ∈ T, 0 < faceApex T e₀ w i := by
  have hpos : ∀ i ∈ T, 0 < faceApex T e₀ w i := by
    intro i hi
    by_cases hie : i = e₀
    · subst hie; rw [faceApex_apply_base]; linarith [hw.2]
    · rw [faceApex_apply_mem w ⟨i, Finset.mem_erase.2 ⟨hie, hi⟩⟩]; exact hw.1 _
  refine ⟨mem_face_of (fun i => ?_) (fun i hi => faceApex_apply_out he₀ w hi) ?_, hpos⟩
  · by_cases hi : i ∈ T
    · exact (hpos i hi).le
    · rw [faceApex_apply_out he₀ w hi]
  · rw [← Finset.add_sum_erase T _ he₀, faceApex_apply_base,
      ← Finset.sum_coe_sort (T.erase e₀)]
    simp only [faceApex_apply_mem]
    ring

end Apex

end TopComb.HW
