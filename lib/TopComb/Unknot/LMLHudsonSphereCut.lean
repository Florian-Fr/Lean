module

public import TopComb.Unknot.LMLHudsonSublevel
public import TopComb.Unknot.BallCollapse

@[expose] public section

/-!
# Cutting the sphere parameter at a meridian

The height on the cube sphere cuts out a small disk in the top face. Its level sphere is
parametrized by the original smaller cube sphere. Newman's theorem identifies the entire
closed complementary disk and its boundary.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML

private def omitLast (m : ℕ) : (Fin (m+1) → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.castSucc

/-- Height on the sphere: the horizontal sup norm and the distance below the top face. -/
def sphereCutHeight (m : ℕ) (y : Fin (m+1) → ℝ) := max ‖Fin.init y‖ (1-y (Fin.last m))

theorem isPLOn_sphereCutHeight (m : ℕ) (S : Set (Fin (m+1) → ℝ)) : TauCeti.IsPLOn (sphereCutHeight m) S :=
  (isPLOn_max ((isPLOn_norm univ).comp (isPLOn_continuousAffineMap (omitLast m).toContinuousAffineMap S)
    (fun _ _ => mem_univ _)) (isPLOn_add (UKCollar.isPLOn_const' 1 S) (isPLOn_neg
      (isPLOn_continuousAffineMap (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => ℝ)
        (Fin.last m)).toContinuousAffineMap S)))).congr (fun x _ => by
          change max ‖Fin.init x‖ (1-x (Fin.last m)) = max ‖Fin.init x‖ (1+ -x (Fin.last m))
          rw [sub_eq_add_neg])

theorem sphereCutHeight_nonneg (m : ℕ) (y : Fin (m+1) → ℝ) : 0 ≤ sphereCutHeight m y :=
  (norm_nonneg _).trans (le_max_left _ _)

/-- On the upper side of any level below one, the last coordinate is exactly one. -/
theorem sphereCut_last {m : ℕ} {y : Fin (m+1) → ℝ} (hy : y ∈ sphere 0 1) {ε : ℝ} (he : ε<1)
    (hh : sphereCutHeight m y ≤ ε) : y (Fin.last m) = 1 := by
  have zeroOr := mem_sphere_iff_exists.1 hy
  obtain ⟨j, hj⟩ := zeroOr.2
  have ll := max_le_iff.1 hh
  refine Fin.lastCases (motive := fun j => |y j| = 1 → y (Fin.last m) = 1) ?_ (fun j h => ?_) j hj
  · intro h
    rcases (abs_eq zero_le_one).1 h with pos | neg
    · exact pos
    · linarith [ll.2]
  · have hr := norm_le_pi_norm (omitLast m y) j
    change |y j.castSucc| ≤ ‖Fin.init y‖ at hr
    linarith [ll.1]

private theorem height_snoc (m : ℕ) (v : Fin m → ℝ) : sphereCutHeight m (Fin.snoc v (1:ℝ)) = ‖v‖ := by
  change max ‖Fin.init (Fin.snoc v (1:ℝ) : Fin (m+1) → ℝ)‖ (1-(Fin.snoc v (1:ℝ) : Fin (m+1) → ℝ) (Fin.last m)) = ‖v‖
  simp [Fin.init_snoc, norm_nonneg]

/-- The zero set of the height on the sphere consists of the center of its top face. -/
theorem sphereCutHeight_zero {m : ℕ} {y : Fin (m+1) → ℝ} (hy : y ∈ sphere 0 1) :
    sphereCutHeight m y = 0 ↔ y = Fin.snoc 0 (1:ℝ) := by
  constructor
  · intro hz
    have hl := sphereCut_last hy zero_lt_one hz.le
    have hn : ‖omitLast m y‖ ≤ 0 := (max_le_iff.1 hz.le).1
    have hi : Fin.init y = 0 := norm_eq_zero.1 (le_antisymm hn (norm_nonneg _))
    simpa [hi, hl] using (Fin.snoc_init_self y).symm
  · rintro rfl
    rw [height_snoc, norm_zero]

/-- The upper cap is the affine image of the smaller cube, with its entire level sphere
parametrized by `v ↦ (εv, 1)`. -/
theorem exists_sphereCapChart (m : ℕ) {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∃ a : PLEquiv (closedBall (0 : Fin m → ℝ) 1) (cutSide (sphere 0 1) (sphereCutHeight m) ε true),
      ∀ x, (a.toHomeomorph x).val = Fin.snoc (ε • x.val) (1:ℝ) := by
  let D := closedBall (0 : Fin m → ℝ) 1
  let f (x : Fin m → ℝ) : Fin (m+1) → ℝ := Fin.snoc (ε • x) (1:ℝ)
  let l := (ε • ContinuousLinearMap.id ℝ (Fin m → ℝ)).toContinuousAffineMap
  have hf : TauCeti.IsPLOn f D := isPLOn_continuousAffineMap ((snocL m).comp (l.prod (ContinuousAffineMap.const ℝ _ 1))) D
  have inj : Function.Injective f := by
    intro x y h
    have eq := congrArg Fin.init h
    change Fin.init (Fin.snoc (ε • x) (1:ℝ) : Fin (m+1) → ℝ) =
      Fin.init (Fin.snoc (ε • y) (1:ℝ) : Fin (m+1) → ℝ) at eq
    rw [Fin.init_snoc, Fin.init_snoc] at eq
    simpa [smul_smul, he.ne'] using congrArg (fun v : Fin m → ℝ => ε⁻¹ • v) eq
  have him : f '' D = cutSide (sphere 0 1) (sphereCutHeight m) ε true := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hnorm : ‖ε • x‖ ≤ ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos he]
        simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) he.le
      have inunit := mem_closedBall_iff_abs.1 (mem_closedBall_zero_iff.2 (hnorm.trans he1.le))
      refine ⟨mem_sphere_iff_exists.2 ⟨fun j => ?_, Fin.last m, by simp [f]⟩, ?_⟩
      · refine Fin.lastCases (by simp [f]) (fun j => ?_) j
        simpa [f] using inunit j
      · exact (height_snoc m (ε • x)).le.trans hnorm
    · rintro ⟨hy, hu⟩
      have hy' := sphereCut_last hy he1 hu
      have hn : ‖Fin.init y‖ ≤ ε := (max_le_iff.1 hu).1
      let x := ε⁻¹ • Fin.init y
      refine ⟨x, mem_closedBall_zero_iff.2 ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos he, inv_mul_le_iff₀ he, mul_one]
        exact hn
      · change Fin.snoc (ε • ε⁻¹ • Fin.init y) (1:ℝ) = y
        rw [smul_smul, mul_inv_cancel₀ he.ne', one_smul, ← hy', Fin.snoc_init_self]
  let a := PLEquiv.ofInjOn' (isCell_closedBall _).isCompactPolyhedron hf inj.injOn him
  exact ⟨a, fun x => PLEquiv.ofInjOn'_apply _ _ _ _ x⟩

/-- Both halves of the cube sphere are genuine balls and meet in their common, explicitly
parametrized boundary. -/
theorem sphereCut_balls (m : ℕ) {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    (∀ s, TopComb.IsPLBallE m (cutSide (sphere 0 1) (sphereCutHeight m) ε s) ∧
      plBoundary m (cutSide (sphere 0 1) (sphereCutHeight m) ε s) = cutLevel (sphere 0 1) (sphereCutHeight m) ε) ∧
    Nonempty (PLEquiv (sphere (0 : Fin m → ℝ) 1) (cutLevel (sphere 0 1) (sphereCutHeight m) ε)) := by
  let S := sphere (0 : Fin (m+1) → ℝ) 1
  let A := cutSide S (sphereCutHeight m) ε true
  let G := cutLevel S (sphereCutHeight m) ε
  obtain ⟨a, ha⟩ := exists_sphereCapChart m he he1
  have hA := (isPLBall_closedBall _).of_plEquiv a
  have ga (x) : sphereCutHeight m (a.toHomeomorph x) = ε * ‖x.val‖ := by
    rw [ha, height_snoc, norm_smul, Real.norm_eq_abs, abs_of_pos he]
  have ma : a.MapsPair (sphere (0 : Fin m → ℝ) 1) G := by
    intro x
    change (a.toHomeomorph x).val ∈ S ∧ sphereCutHeight m (a.toHomeomorph x) = ε ↔ x.val ∈ sphere 0 1
    rw [and_iff_right (a.toHomeomorph x).2.1, ga, mem_sphere_zero_iff_norm]
    constructor <;> intro h <;> nlinarith
  have hGA : G ⊆ A := fun x hx => ⟨hx.1, hx.2.le⟩
  have hbd : plBoundary m A = G := by
    ext x
    by_cases h : x ∈ A
    · obtain ⟨u, ueq⟩ := a.toHomeomorph.surjective ⟨x, h⟩
      have ex : (a.toHomeomorph u : Fin (m+1) → ℝ) = x := congrArg Subtype.val ueq
      rw [← ex, a.image_plBoundary (isPLBall_closedBall _), plBoundary_closedBall, ← ma]
    · exact iff_of_false (fun hb => h (plBoundary_subset _ _ hb)) (fun hg => h (hGA hg))
  obtain ⟨hN, hNb, hNA⟩ := UKCollar.ballComplementStmt m _ S A (isPLSphere_sphere m) hA (fun _ h => h.1)
  have eq : closure (S \ A) = cutSide S (sphereCutHeight m) ε false := by
    ext x
    constructor
    · intro hx
      have hs : x ∈ S := closure_minimal sdiff_subset isClosed_sphere hx
      refine ⟨hs, ?_⟩
      by_cases ha' : x ∈ A
      · exact ((hbd ▸ hNA.le ⟨hx, ha'⟩ : x ∈ G).2).ge
      · exact le_of_not_ge fun le => ha' ⟨hs, le⟩
    · rintro ⟨hx, hl⟩
      rcases (show ε ≤ sphereCutHeight m x from hl).lt_or_eq with ht | eq
      · exact subset_closure ⟨hx, fun ha' => (not_le.2 ht) ha'.2⟩
      · exact (hNA.ge (hbd.ge ⟨hx, eq.symm⟩)).1
  refine ⟨fun s => ?_, ⟨a.restrictPair sphere_subset_closedBall hGA ma⟩⟩
  cases s
  · exact ⟨eq ▸ hN, eq ▸ hNb.trans hbd⟩
  · exact ⟨hA, hbd⟩

end TopComb.MW.LML
