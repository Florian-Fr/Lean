module

public import TopComb.MW.LML.GeneralPosition
public import TopComb.MW.LML.UpperRecognition
public import TopComb.Unknot.ConeSetCollapse

@[expose] public section

/-!
# A separating hyperplane for the zero-dimensional fixed-sheet spine

Choose the generic cone apex between the two endpoint heights. Each leg then
stays strictly on its own side until the common apex. This permits independent
proper-disk charts on the two sides of the same small neighborhood.
-/

noncomputable section

open Set Metric Topology Filter Module TauCeti TopComb

namespace TopComb.MW.LinearFrame.LML

variable {d ni nr : ℕ} {D : SurgeryData d ni nr 0}

/-- A generic apex in the open fixed sheet with the given endpoints on opposite
sides of one affine hyperplane through the apex. -/
theorem exists_splitFixedArc (D : SurgeryData d ni nr 0) (hd : 3 ≤ ni+nr-d)
    (x y : CubeBd 1) (hxy : x ≠ y) :
    ∃ (ℓ : (Fin nr → ℝ) →L[ℝ] ℝ) (a : Fin nr → ℝ), a ∈ ball 0 1 ∧
      ℓ (D.u x) < ℓ a ∧ ℓ a < ℓ (D.u y) ∧
      IsConeInjective a (D.u '' CubeBd 1) ∧
      ∀ z ∈ CubeBd 1, ∀ t ∈ Ico (0:ℝ) 1, let p := t • D.u z + (1-t) • a
        p ∈ ball 0 1 ∧ p ∉ D.M ∧ (p,(0 : Fin (d-nr) → ℝ)) ∉ D.Ξ := by
  have hne : D.u x ≠ D.u y := fun h => hxy (Subtype.ext (D.u_inj x.2 y.2 h))
  obtain ⟨i,hi⟩ := Function.ne_iff.1 hne
  let ev := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin nr => ℝ) i
  obtain ⟨ℓ,hs⟩ : ∃ ℓ : (Fin nr → ℝ) →L[ℝ] ℝ, ℓ (D.u x) < ℓ (D.u y) := by
    rcases lt_or_gt_of_ne hi with ht|ht
    · exact ⟨ev,ht⟩
    · exact ⟨-ev,neg_lt_neg ht⟩
  let W := ball (0 : Fin nr → ℝ) 1 ∩ ℓ ⁻¹' Ioo (ℓ (D.u x)) (ℓ (D.u y))
  have hw : IsOpen W := isOpen_ball.inter (isOpen_Ioo.preimage ℓ.continuous)
  have hneW : W.Nonempty := by
    let m := (1/2:ℝ) • D.u x + (1/2:ℝ) • D.u y
    have hℓ : ℓ m = (1/2) * ℓ (D.u x) + (1/2) * ℓ (D.u y) := by
      simp only [m,map_add,map_smul,smul_eq_mul]
    exact ⟨m, (convex_ball (0 : Fin nr → ℝ) 1) (D.u_mem x.2).2 (D.u_mem y.2).2
      (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num),
      by change ℓ (D.u x) < ℓ m ∧ ℓ m < ℓ (D.u y); rw [hℓ]; constructor <;> linarith⟩
  let Z : Set (Fin nr → ℝ) := {p | (p,(0 : Fin (d-nr) → ℝ)) ∈ D.Ξ}
  have hZ : DimLE Z ((nr:ℤ)-3) := by
    have h := D.Ξ_dim.image (LinearMap.fst ℝ (Fin nr → ℝ) (Fin (d-nr) → ℝ)).toAffineMap
    exact h.mono (fun p hp => ⟨(p,0),hp,rfl⟩) (by simp)
  have hY : DimLE (D.M ∪ Z) ((nr:ℤ)-3) :=
    ((TopComb.MW.LML.dimLE_surgeryManifold D).mono subset_rfl (by
      have := D.whitney_i
      have := D.whitney_r
      omega)).union hZ
  have hdS : DimLE (D.u '' CubeBd 1) (1:ℤ) := L4.CutDown.dimLE_image' D.u_pl
  obtain ⟨a,ha,hinj,hfree⟩ := TopComb.MW.LML.exists_relativeConeApex hdS hY
    (by rw [finrank_fin_fun]; have := D.whitney_i; omega)
    (by rw [finrank_fin_fun]; omega) hw hneW
  refine ⟨ℓ,a,ha.1,ha.2.1,ha.2.2,hinj,?_⟩
  intro z hz t ht
  have h := hfree _ (mem_image_of_mem D.u hz) t ht
  exact ⟨(convex_ball (0 : Fin nr → ℝ) 1) (D.u_mem hz).2 ha.1 ht.1 (sub_nonneg.2 ht.2.le)
    (by ring), fun hp => h (Or.inl hp), fun hp => h (Or.inr hp)⟩

/-- The side of the parameter cube selected by an oriented affine height. -/
def splitHalf {n : ℕ} (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Cube n ∩ {x | ℓ a ≤ ℓ x}

/-- For an interior apex, a small sublevel of a collapsible leg on one side
of the cut is a full-dimensional ball. The sole point on the hyperplane is
retained throughout the collapse. -/
theorem eventually_splitHalf_ball {n : ℕ} (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) {a : Fin n → ℝ}
    (ha : a ∈ ball 0 1) (hdir : ∃ w, 0 < ℓ w) {Z : Set (Fin n → ℝ)}
    (hZ : Z ⊆ ball 0 1) (hhalf : Z ⊆ splitHalf ℓ a) (hZcol : Collapses Z {a})
    (hcontact : ∀ z ∈ Z, ℓ z = ℓ a → z = a) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : IsNbhdFn (splitHalf ℓ a) Z ψ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPLBallE n {z ∈ splitHalf ℓ a | ψ z ≤ ε} := by
  let f := ℓ.toContinuousAffineMap - ContinuousAffineMap.const ℝ (Fin n → ℝ) (ℓ a)
  have hfn (z : Fin n → ℝ) : f z = ℓ z - ℓ a := rfl
  have heq : {z | (-f) z ≤ 0} = {z | ℓ a ≤ ℓ z} := by
    ext z
    change -(f z) ≤ 0 ↔ ℓ a ≤ ℓ z
    rw [neg_nonpos,hfn,sub_nonneg]
  have hi : IsConvexCell (splitHalf ℓ a) :=
    (isCell_closedBall n).inter (heq ▸ isConvexPolyhedron_setOf_le (-f))
  let wall : FlatWall (splitHalf ℓ a) {a} :=
    { fn := f
      window := ball 0 1
      window_open := isOpen_ball
      sub := singleton_subset_iff.2 ha
      local_mem := fun z hz => (and_iff_right (ball_subset_closedBall hz)).trans
        (by rw [hfn,sub_nonneg]; rfl)
      zero := by rintro z (rfl : z = a); rw [hfn,sub_self]
      inward := by
        obtain ⟨w,hw⟩ := hdir
        exact ⟨w,by simpa [f] using hw⟩ }
  have hbd : Z ∩ frontier (splitHalf ℓ a) ⊆ {a} := by
    rintro z ⟨hz,hf⟩
    apply hcontact _ hz
    apply le_antisymm _ (hhalf hz).2
    by_contra! hlt
    apply hf.2
    exact mem_interior.2 ⟨ball 0 1 ∩ ℓ ⁻¹' Ioi (ℓ a),
      fun _ hw => ⟨ball_subset_closedBall hw.1,le_of_lt hw.2⟩,
      isOpen_ball.inter (isOpen_Ioi.preimage ℓ.continuous),hZ hz,hlt⟩
  simpa only [finrank_fin_fun] using eventually_upper_ball hi.isCompactPolyhedron hhalf hZcol hbd
    wall (mem_singleton a) (Relation.ReflTransGen.refl : Collapses ({a} : Set (Fin n → ℝ)) {a}) hψ

end TopComb.MW.LinearFrame.LML
