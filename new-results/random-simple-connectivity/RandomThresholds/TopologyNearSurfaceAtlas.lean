import RandomThresholds.TopologySingularAtlas

/-! Explicit uniform near-surface atlas overhead in the exact parameters of the random support lemma. -/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F : Type} (X : TriComplex V E F) (Q : Set E)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1=e)
variable (hq : ∀ e : E,e∉Q → X.degree e=2)
noncomputable local instance : Fintype (X.SeamSplitEdge Q) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.seamCut Q).NormalVertex :=
  Fintype.ofSurjective (Quotient.mk (X.seamCut Q).linkSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype (X.seamCut Q).SheetClass := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.seamCut Q).SheetFace c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.seamCut Q).SheetVertex (X.generalSeam_every_edge Q he) c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.seamCut Q).SheetEdge (X.generalSeam_every_edge Q he) c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.generalSheet Q he c).BoundaryComponent := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.generalSheet Q he c).BoundaryVertex := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.generalSheet Q he c).BoundaryEdge := Fintype.ofFinite _

noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.generalSheet Q he c).capped.AffectedFace
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype ((X.generalSheet Q he c).capped.UnaffectedFace
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective
noncomputable local instance (c : (X.seamCut Q).SheetClass)
    (f : (X.generalSheet Q he c).capped.AffectedFace
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces) :
    Fintype ((X.generalSheet Q he c).capped.FanRole
      (X.generalSheet Q he c).initialRepairEdges (X.generalSheet Q he c).initialRepairFaces f) :=
  Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.InitialRepairedF Q he c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.InitialRepairedV Q he c) := Fintype.ofFinite _
noncomputable local instance (c : (X.seamCut Q).SheetClass) :
    Fintype (X.InitialRepairedE Q he c) := Fintype.ofFinite _

variable (q R : ℕ)
def nearSurfaceRoleBound : ℕ := R+Nat.sqrt (R*q)

variable (hR : 1≤R)
variable (hV : Nat.card X.NormalVertex≤q+R)
variable (hB : X.branchSurplus≤R)
variable (hD : X.freeEdges.card≤R)
variable (hM : Nat.card (X.ExtraSeams Q)≤R)
variable (hχ : -(R : ℤ)≤X.normalizedChi)
variable (hEcount : Nat.card E≤3*q+R)

include he hq hR hV hB hD hM hχ hEcount in
theorem near_surface_atlas_numeric :
    Nat.card (X.SeamSideCopy Q)≤6*R ∧
    Nat.card F≤2*q+R ∧
    X.singularAtlasGenusBudget Q≤28*R ∧
    X.singularAtlasCost Q≤880*nearSurfaceRoleBound q R := by
  classical
  have hp (e : E) : 1≤X.degree e := by
    obtain ⟨f,j,hj⟩ := he e
    unfold degree
    apply Finset.card_pos.mpr
    exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨j,hj⟩⟩⟩
  have hs0 := (X.seam_cut_count_bounds Q hp hq).1
  have hs : Nat.card (X.SeamSideCopy Q)≤6*R := by omega
  have hf0 := X.pure_branch_surplus_identity hp
  simp only [← Nat.card_eq_fintype_card] at hf0
  have hf : Nat.card F≤2*q+R := by omega
  have hG : X.singularAtlasGenusBudget Q≤28*R := by
    unfold singularAtlasGenusBudget
    have H : 4*(Nat.card (X.SeamSideCopy Q) : ℤ)+3-X.normalizedChi≤(28*R : ℕ) := by omega
    simpa only [Int.toNat_natCast] using Int.toNat_le_toNat H
  let z := nearSurfaceRoleBound q R
  have hz : R≤z := by simp [z,nearSurfaceRoleBound]
  have hroot : Nat.sqrt (R*q)+1≤z := by unfold z nearSurfaceRoleBound; omega
  have hRq : R*q≤z*z := by
    have H := Nat.lt_succ_sqrt (R*q)
    change R*q < (Nat.sqrt (R*q)+1)*(Nat.sqrt (R*q)+1) at H
    have H' := Nat.mul_le_mul hroot hroot
    exact (le_of_lt H).trans H'
  have hR2 : R*R≤z*z := Nat.mul_le_mul hz hz
  have hF : 2*(Nat.card F+43*Nat.card (X.SeamSideCopy Q))≤4*q+518*R := by omega
  have hprod : X.singularAtlasGenusBudget Q*(2*(Nat.card F+43*Nat.card (X.SeamSideCopy Q)))≤
      (200*z)*(200*z) := by
    calc
      _ ≤ (28*R)*(4*q+518*R) := Nat.mul_le_mul hG hF
      _ = 112*(R*q)+14504*(R*R) := by ring
      _ ≤ 112*(z*z)+14504*(z*z) := Nat.add_le_add (Nat.mul_le_mul_left _ hRq) (Nat.mul_le_mul_left _ hR2)
      _ ≤ (200*z)*(200*z) := by nlinarith
  have hC : Nat.sqrt (X.singularAtlasGenusBudget Q*(2*(Nat.card F+43*Nat.card (X.SeamSideCopy Q))))≤200*z := by
    have H := Nat.sqrt_le_sqrt hprod
    rw [Nat.sqrt_eq] at H
    exact H
  refine ⟨hs,hf,hG,?_⟩
  unfold singularAtlasCost
  change _≤880*z
  omega

variable {L : Type} [DecidableEq L] (lab : (X.seamCut Q).NormalVertex→L) (test : F→Finset L)
variable (hTest : ∀ f : F,((X.seamCut Q).normalize.faceVertexSet f).image lab=test f)
variable (hInj : Function.Injective test)
variable (hE : ∀ a b : X.SeamSplitEdge Q,
  (X.seamCut Q).degree a≠1 → (X.seamCut Q).degree b≠1 →
    (X.seamCut Q).normalize.ParallelEndpoints a b→a=b)

include he hq hR hV hB hD hM hχ hEcount hTest hInj hE in
/-- Exact finite near-surface atlas bound used by the probability
counting. The constants are deliberately conservative; the geometric
dependence is q+O(R+sqrt(Rq)), not a weaker q·polylog(q). -/
theorem literal_atlas_near_surface (hc : X.DualConnected) :
    ∃ U : LiteralSphereAtlas test,
      U.vertexCount test ≤ q+21200*nearSurfaceRoleBound q R ∧
      U.faceCount test ≤ 2*q+76000*nearSurfaceRoleBound q R ∧
      Nat.card U.lost ≤ 1800*nearSurfaceRoleBound q R ∧
      U.auxCount test ≤ 78000*nearSurfaceRoleBound q R ∧
      U.labelRange test=Set.range lab := by
  obtain ⟨U,hVR,hFR,hLost,hAux,hLabel⟩ :=
    X.literal_atlas_singular Q he hq lab test hTest hInj hE hc
  obtain ⟨hs,hf,hg,hc'⟩ := X.near_surface_atlas_numeric Q he hq q R hR hV hB hD hM hχ hEcount
  have hT : R≤nearSurfaceRoleBound q R := by simp [nearSurfaceRoleBound]
  exact ⟨U,by omega,by omega,by omega,by omega,hLabel⟩

end TriComplex
end RandomThresholds
