module

public import TopComb.MW.LML.FixedSplitArc
public import TopComb.MW.LML.FixedNeighborhood

@[expose] public section

/-!
# Ball neighborhoods on either side of a separated meridian

A meridional disk and the straight leg from its center to an apex form a
collapsible spine in a closed half-cube. Its only point on the cutting
hyperplane is the apex. Small sublevels on that side are balls.
-/

noncomputable section
open Set Metric Topology Filter TauCeti

namespace TopComb.MW.LinearFrame.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
variable {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ}

namespace ParametrizedTube

variable (T : ParametrizedTube D A) (θ : CubeBd (k+1))

/-- One disk fiber, as a subset of the original fixed sheet. -/
def meridianDisk : Set (Fin nr → ℝ) :=
  T.tube '' ({θ.val} ×ˢ closedBall (0 : Fin D.q' → ℝ) 2)

/-- The meridian with its straight connecting segment. -/
def fixedLeg (a : Fin nr → ℝ) : Set (Fin nr → ℝ) :=
  T.meridianDisk θ ∪ coneSet a {D.u θ}

private theorem meridian_mem {p : (Fin (k+1) → ℝ) × (Fin D.q' → ℝ)}
    (hp : p ∈ ({θ.val} : Set (Fin (k+1) → ℝ)) ×ˢ closedBall 0 2) :
    p ∈ tubeDomain k D.q' := ⟨(mem_singleton_iff.1 hp.1).symm ▸ θ.2,hp.2⟩

theorem meridianDisk_collapses (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) :
    Collapses (T.meridianDisk θ) {D.u θ} := by
  have hpt : IsCompactPolyhedron ({θ.val} : Set (Fin (k+1) → ℝ)) := by
    simpa using isCompactPolyhedron_convexHull_finset ({θ.val} : Finset (Fin (k+1) → ℝ))
  have hp := collapses_prod_cube_zero hpt (by norm_num : (0:ℝ) < 2) D.q'
  have hsub : {θ.val} ×ˢ closedBall (0 : Fin D.q' → ℝ) 2 ⊆ tubeDomain k D.q' :=
    fun _ hp => meridian_mem θ hp
  have h := hp.image (isCompact_singleton.prod isCompact_singleton)
    (T.pl.mono hsub) (T.inj.mono hsub)
  have h0 : T.tube (θ,0) = D.u θ := by
    simpa [hend θ θ.2] using T.ray θ 0 ⟨by norm_num,by norm_num⟩
  have him : T.tube '' ({θ.val} ×ˢ {(0 : Fin D.q' → ℝ)}) = {D.u θ} := by
    ext y
    constructor
    · rintro ⟨⟨x,v⟩,⟨rfl : x = θ.val,rfl : v = 0⟩,rfl⟩
      exact h0
    · rintro (rfl : y = D.u θ)
      exact ⟨(θ,0),⟨rfl,rfl⟩,h0⟩
  change Collapses (T.meridianDisk θ) (T.tube '' ({θ.val} ×ˢ {(0 : Fin D.q' → ℝ)})) at h
  rwa [him] at h

/-- The disk with its leg collapses to the apex and meets the cutting plane only there. -/
theorem fixedLeg_geometry (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x)
    (ℓ : (Fin nr → ℝ) →L[ℝ] ℝ) {a : Fin nr → ℝ} (ha : a ∈ ball 0 1)
    (hs : ℓ a < ℓ (D.u θ)) (hrib : ∀ z ∈ T.meridianDisk θ, ℓ a < ℓ z)
    (hinj : IsConeInjective a (D.u '' CubeBd (k+1)))
    (hfree : ∀ t ∈ Ico (0:ℝ) 1, t • D.u θ + (1-t) • a ∉ D.M) :
    Collapses (T.fixedLeg θ a) {a} ∧ T.fixedLeg θ a ⊆ ball 0 1 ∧
      ∀ z ∈ T.fixedLeg θ a, z = a ∨ ℓ a < ℓ z := by
  let v := D.u θ
  let R := T.meridianDisk θ
  let L := coneSet a {v}
  have hve : v ∈ D.u '' CubeBd (k+1) := mem_image_of_mem D.u θ.2
  have hvin := (D.u_mem θ.2).2
  have hm (z) (hz : z ∈ R) : z ∈ D.M ∩ ball 0 1 := by
    obtain ⟨p,hp,rfl⟩ := hz
    exact T.mapsTo (meridian_mem θ hp)
  have hL : Collapses L {a} := by
    have hp : IsCompactPolyhedron ({v} : Set (Fin nr → ℝ)) := by
      simpa using isCompactPolyhedron_convexHull_finset ({v} : Finset (Fin nr → ℝ))
    exact collapses_coneSet hp (singleton_nonempty _) fun y hy y' hy' =>
      hinj y ((mem_singleton_iff.1 hy).symm ▸ hve) y' ((mem_singleton_iff.1 hy').symm ▸ hve)
  have hLpoly := isCompactPolyhedron_of_collapses_point hL
  have hvL : v ∈ L := ⟨v,rfl,1,⟨zero_le_one,le_rfl⟩,by simp⟩
  have hcol := (T.meridianDisk_collapses θ hend).union_right hLpoly.isClosed (show L ∩ R ⊆ {v} by
    rintro z ⟨⟨w,(rfl : w=v),t,ht,rfl⟩,hr⟩
    rcases ht.2.eq_or_lt with rfl|ht'
    · simp
    · exact (hfree t ⟨ht.1,ht'⟩ (hm _ hr).1).elim)
  rw [union_eq_right.2 (singleton_subset_iff.2 hvL)] at hcol
  have hleg : T.fixedLeg θ a = R ∪ L := rfl
  have hlin (t : ℝ) : ℓ (t • v + (1-t) • a) = t * ℓ v + (1-t)*ℓ a := by
    simp only [map_add,map_smul,smul_eq_mul]
  have hZ : T.fixedLeg θ a ⊆ ball 0 1 := by
    rintro z (hz | ⟨w,(rfl : w=v),t,ht,rfl⟩)
    · exact (hm _ hz).2
    · exact (convex_ball (0 : Fin nr → ℝ) 1) hvin ha ht.1 (sub_nonneg.2 ht.2) (by ring)
  have hsign (z) (hz : z ∈ T.fixedLeg θ a) : z = a ∨ ℓ a < ℓ z := by
    rcases hz with hr|⟨w,(rfl : w=v),t,ht,rfl⟩
    · exact Or.inr (hrib z hr)
    · rcases ht.1.eq_or_lt with h0|ht0
      · left; simp [← h0]
      · right; rw [hlin]; change ℓ a < ℓ v at hs; nlinarith [mul_pos ht0 (sub_pos.2 hs)]
  exact ⟨hleg ▸ hcol.trans hL,hZ,hsign⟩

/-- The exact leg sublevel in the half-cube is a PL ball for all small
positive levels. A single function on the union of two legs can be restricted
to either side of the cutting hyperplane. -/
theorem eventually_fixedLeg_ball (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x)
    (ℓ : (Fin nr → ℝ) →L[ℝ] ℝ) {a : Fin nr → ℝ} (ha : a ∈ ball 0 1)
    (hs : ℓ a < ℓ (D.u θ)) (hrib : ∀ z ∈ T.meridianDisk θ, ℓ a < ℓ z)
    (hinj : IsConeInjective a (D.u '' CubeBd (k+1)))
    (hfree : ∀ t ∈ Ico (0:ℝ) 1, t • D.u θ + (1-t) • a ∉ D.M) {ψ : (Fin nr → ℝ) → ℝ}
    (hψ : IsNbhdFn (splitHalf ℓ a) (T.fixedLeg θ a) ψ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), IsPLBallE nr {z ∈ splitHalf ℓ a | ψ z ≤ ε} := by
  obtain ⟨hcol,hZ,hsign⟩ := T.fixedLeg_geometry θ hend ℓ ha hs hrib hinj hfree
  have hin : T.fixedLeg θ a ⊆ splitHalf ℓ a := fun z hz => ⟨ball_subset_closedBall (hZ hz),
    (show ℓ a ≤ ℓ z from (hsign z hz).elim (fun e => (congrArg ℓ e).symm.le) le_of_lt)⟩
  exact eventually_splitHalf_ball ℓ ha ⟨D.u θ-a,by rw [map_sub,sub_pos]; exact hs⟩ hZ hin
    hcol (fun z hz h => (hsign z hz).resolve_right (fun hlt => hlt.ne' h)) hψ

end ParametrizedTube

end TopComb.MW.LinearFrame.LML
