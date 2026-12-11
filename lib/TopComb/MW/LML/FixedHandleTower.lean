module

public import TopComb.MW.LML.FixedHandleRelativeCut
public import TopComb.MW.LML.FixedHandleFace
public import TopComb.MW.LML.FixedAngularSection

@[expose] public section

/-!
# A common-radius angular tower on the actual wide fixed-sheet ribbon

Each section retains the original spanning disk coordinates, the full
transverse parameter and the common radial gauge. The regular angular levels
are selected one at a time. The finitely many eventual radius conditions are
then intersected before the ambient collar is chosen.
-/

noncomputable section
open Set Metric Filter Topology TauCeti TopComb.MW.LML

namespace TopComb.MW.LinearFrame.LML

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k} {A : V (k+1) × ℝ → V nr}
  {P : FixedHandleDisk D} {T : ExtendedTube D A} {ψ : V nr → ℝ} {M : Set (V nr)}

private theorem angular_step {j m : ℕ} (U : AngularSection (j+1) (k+1))
    (hend : ∀ x∈CubeBd (k+1), A (x,1) = D.u x) (hψ : TauCeti.IsPLOn ψ (Cube nr))
    (H : HandleCarrier (m+1) M (P.piece T U.mask) ψ) :
    ∃ f : V nr → ℝ, ∃ t, ∃ ht : t∈Ioo (-1:ℝ) 1,
      (∀ r ≤ 3, ∀ z∈ribbonDomain j D.q' r, f ((T.tube ∘ U.liftRibbon) z) = angularHeight j z.1) ∧
      Nonempty (HandleCarrier m (cutLevel M f t) (P.piece T (U.atLevel ht).mask) ψ) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), LevelCutGeometry m {z∈M | ψ z≤ε} f t := by
  obtain ⟨f,hf,cap,tube,outer⟩ := exists_angular_height_for P T hend U.last
  have cuts (t) (ht : t∈Ioo (-1:ℝ) 1) := FixedHandleDisk.collapses_residualCuts (P:=P) (T:=T) U hend ht
    (fun x _ => cap x) (fun z hz _ => tube z hz)
  obtain ⟨t,ht,carrier,event⟩ := H.exists_regularCut hψ hf outer (fun t ht => ⟨(cuts t ht).1,(cuts t ht).2.2⟩)
  refine ⟨f,t,ht,fun r hr z hz => ?_,(cuts t ht).2.1.symm ▸ carrier,event⟩
  exact (tube _ ⟨(U.rim z.1).2 hz.1,closedBall_subset_closedBall hr hz.2⟩).trans (U.last_embed z.1)

/-- Successive regular cuts of a given residual section use one common radial
level. Their angular formulas hold up to every prescribed radius at most three. -/
theorem FixedHandleDisk.eventually_angularTowers (P : FixedHandleDisk D) (T : ExtendedTube D A)
    (hend : ∀ x∈CubeBd (k+1), A (x,1) = D.u x) (hψ : TauCeti.IsPLOn ψ (Cube nr)) (b j : ℕ)
    (U : AngularSection (j+1) (k+1)) (H : HandleCarrier (b+j+1) M (P.piece T U.mask) ψ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ r ≤ 3, AngularCutTower D.q' r j (b+j+1) {z∈M | ψ z≤ε} (T.tube ∘ U.liftRibbon) := by
  induction j generalizing M with
  | zero =>
    obtain ⟨f,t,ht,height,_,cut⟩ := angular_step U hend hψ H
    filter_upwards [cut] with ε hc
    exact fun r hr => .zero f t ht hc (height r hr)
  | succ j ih =>
    obtain ⟨f,t,ht,height,⟨child⟩,cut⟩ := angular_step U hend hψ H
    have lower := ih (U.atLevel ht) child
    filter_upwards [cut,lower] with ε hc low
    intro r hr
    refine .succ f t ht hc (height r hr) ?_
    have eq : {z∈cutLevel M f t | ψ z≤ε} = cutLevel {z∈M | ψ z≤ε} f t := by
      ext z
      exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
    rw [← eq]
    exact low r hr

/-- An actual fixed-sheet collar with an angular tower on its entire wide ribbon. -/
theorem ExtendedTube.exists_angularTower (T : ExtendedTube D A) (hm : 2*k+3 ≤ ni+nr-d)
    (hend : ∀ x∈CubeBd (k+1), A (x,1)=D.u x) :
    ∃ C : CollaredTube T.toParametrizedTube, C.wide=T.tube ∧ C.radius<3 ∧
      AngularCutTower D.q' C.radius k nr C.ballSet C.wide := by
  obtain ⟨P⟩ := exists_fixedHandleDisk D hm
  obtain ⟨S,hS⟩ := P.full_spine T hend
  let b := D.q' + D.β
  have dim : b+k+1=nr := by dsimp [b]; have := fixedBox_dim D; omega
  obtain ⟨C,wide,rad,tower⟩ := S.exists_exactCollaredTube_with T hm
    (fun N => ∀ r ≤ 3, AngularCutTower D.q' r k nr N T.tube) (by
      intro ψ hψ
      have base : HandleCarrier (b+k+1) (Cube nr) (P.piece T (AngularSection.full (k+1)).mask) ψ :=
        dim.symm ▸ hS ▸ HandleCarrier.cube hψ S.inside S.collapse
      have event := P.eventually_angularTowers T hend hψ.1 b k (AngularSection.full (k+1)) base
      filter_upwards [event] with ε h
      intro _
      rwa [dim] at h)
  exact ⟨C,wide,rad,wide.symm ▸ tower C.radius rad.le⟩

end TopComb.MW.LinearFrame.LML
