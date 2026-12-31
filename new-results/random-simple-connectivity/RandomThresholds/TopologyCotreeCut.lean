import RandomThresholds.TopologyGermDual
import RandomThresholds.TopologySeamCut

/-! Actual cotree cuts using the genuine original dual edge labels. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical
variable {V E F τ : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [Fintype τ]
variable [DecidableEq E] [DecidableEq V] [DecidableEq F]
variable (hd : ∀ e : E, X.degree e = 2) (b : τ → E)

noncomputable abbrev cotreeCut := X.seamCut {e | e ∉ Set.range b}

noncomputable local instance : Fintype (X.SeamSplitEdge {e | e ∉ Set.range b}) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.cotreeCut b).PairedEdge := (X.cotreeCut b).instFintypePairedEdge

/-- Every actual dual-cotree edge survives uncut, all other incidences
are separate boundary-side copies. -/
noncomputable def cotreeCutPairedEquiv (hb : Function.Injective b) :
    τ ≃ (X.cotreeCut b).PairedEdge := by
  classical
  let p (t : τ) : (X.cotreeCut b).PairedEdge :=
    ⟨Sum.inl ⟨b t,by simp⟩,by
      rw [X.seamCut_uncut_degree]
      exact hd (b t)⟩
  apply Equiv.ofBijective p
  constructor
  · intro t u h
    exact hb (congrArg (fun e : (X.cotreeCut b).PairedEdge => X.seamProjection _ e.1) h)
  · rintro ⟨e,he⟩
    rcases e with e|q
    · have h : e.1 ∈ Set.range b := not_not.mp e.2
      obtain ⟨t,ht⟩ := h
      exact ⟨t,Subtype.ext (congrArg Sum.inl (Subtype.ext ht))⟩
    · have H := X.seamCut_copy_degree {e | e ∉ Set.range b} q
      change (X.cotreeCut b).degree (Sum.inr q) = 1 at H
      omega

theorem cotreeCutPairedEquiv_val (hb : Function.Injective b) (t : τ) :
    X.seamProjection _ (X.cotreeCutPairedEquiv hd b hb t).1 = b t := rfl

theorem dualGraph_edgeBoundary_apply (e : E) (f : F) :
    ((X.dualGraph hd).edgeBoundary (K:=ZMod 2) e) f = if X.incident e f then 1 else 0 := by
  rw [X.dualGraph_incident hd]
  unfold edgeBoundary
  simp only [Pi.sub_apply,Pi.single_apply]
  have hn := (X.dualGraph hd).endpoint_ne e
  by_cases h₁ : f = (X.dualGraph hd).endpoint e false
  · subst f
    simp [hn,show -(1:ZMod 2)=1 by rfl]
  · by_cases h₂ : f = (X.dualGraph hd).endpoint e true
    · subst f
      simp [hn.symm]
    · simp [h₁,h₂]

theorem cotreeCut_dualColumn (hb : Function.Injective b) (t : τ) :
    (X.cotreeCut b).pairedDualGraph.edgeBoundary (K:=ZMod 2)
      (X.cotreeCutPairedEquiv hd b hb t) = (X.dualGraph hd).edgeBoundary (K:=ZMod 2) (b t) := by
  classical
  funext f
  rw [(X.cotreeCut b).pairedDualGraph_edgeBoundary_apply,X.dualGraph_edgeBoundary_apply hd]
  have H : (X.cotreeCut b).incident (X.cotreeCutPairedEquiv hd b hb t).1 f ↔ X.incident (b t) f :=
    X.seamCut_uncut_incident _ ⟨b t,by simp⟩ f
  exact if_congr H rfl rfl

/-- Actual cut-sheet dual acyclicity follows from the genuine cotree's
mod-two independent incidence columns, preserving every edge label. -/
theorem cotreeCut_dual_acyclic (hb : Function.Injective b)
    (hind : LinearIndependent (ZMod 2) ((X.dualGraph hd).edgeBoundary (K:=ZMod 2) ∘ b))
    (y : (X.cotreeCut b).PairedEdge → ZMod 2)
    (hy : (X.cotreeCut b).pairedDualGraph.boundary1 (K:=ZMod 2) y = 0) : y = 0 := by
  classical
  let p := X.cotreeCutPairedEquiv hd b hb
  let Z := X.cotreeCut b
  have hy' : (∑ t : τ, y (p t) • (X.dualGraph hd).edgeBoundary (K:=ZMod 2) (b t)) = 0 := by
    rw [← hy]
    change _ = ∑ e : Z.PairedEdge, y e • Z.pairedDualGraph.edgeBoundary (K:=ZMod 2) e
    apply Finset.sum_bij (fun t _ => p t)
    · simp
    · intro t _ u _ h; exact p.injective h
    · intro e _
      exact ⟨p.symm e,Finset.mem_univ _,p.apply_symm_apply e⟩
    · intro t _
      rw [X.cotreeCut_dualColumn hd b hb]
  have H := Fintype.linearIndependent_iffₛ.mp hind (fun t => y (p t)) 0 (by simpa using hy')
  funext e
  exact (p.apply_symm_apply e) ▸ H (p.symm e)

theorem cotreeCut_dual_connected (hf : Nonempty F)
    (hc : ∀ f g : F, ((X.dualGraph hd).graphSelect b).graphSetoid.r f g) :
    (X.cotreeCut b).DualConnected := by
  refine ⟨hf,fun f g => ?_⟩
  have H := hc f g
  induction H with
  | rel a c h =>
    obtain ⟨t,ha,hc⟩ := h
    change (X.dualGraph hd).endpoint (b t) false = a at ha
    change (X.dualGraph hd).endpoint (b t) true = c at hc
    have hia := (X.dualGraph_incident hd (b t) a).mpr (Or.inl ha.symm)
    have hic := (X.dualGraph_incident hd (b t) c).mpr (Or.inr hc.symm)
    exact .rel _ _ ⟨Sum.inl ⟨b t,by simp⟩,
      (X.seamCut_uncut_incident _ _ _).mpr hia,(X.seamCut_uncut_incident _ _ _).mpr hic⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

include hd in
theorem cotreeCut_has_free (hb : Function.Injective b) (hcard : Nat.card τ+1=Nat.card F) :
    ∃ e : X.SeamSplitEdge {e | e ∉ Set.range b}, (X.cotreeCut b).degree e = 1 := by
  classical
  have hsum := X.sum_degree
  simp only [hd,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  simp only [← Nat.card_eq_fintype_card] at hsum
  have hsum' : 2 * Nat.card E = 3 * Nat.card F := by simpa [Nat.mul_comm] using hsum
  have hn : ¬ Function.Surjective b := by
    intro hs
    have heq := Nat.card_congr (Equiv.ofBijective b ⟨hb,hs⟩)
    omega
  have H : ∃ e : E, e ∉ Set.range b := by
    by_contra h
    push Not at h
    exact hn h
  obtain ⟨e,he⟩ := H
  have hpos : ∃ f, X.incident e f := by
    by_contra h
    have h0 : X.degree e = 0 := by
      unfold degree
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      exact h ⟨f,(Finset.mem_filter.mp hf).2⟩
    have := hd e
    omega
  obtain ⟨f,i,hi⟩ := hpos
  let q : X.SeamSideCopy {e | e ∉ Set.range b} := ⟨(f,i),by
    change (X.boundary f i).1 ∉ Set.range b
    rw [hi]
    exact he⟩
  exact ⟨Sum.inr q,X.seamCut_copy_degree _ q⟩

/-- Cutting the actual complement of a genuine spanning dual cotree
gives exactly one normalized disk Euler sheet and one cap of genus zero. -/
theorem cotreeCut_disk_euler (hb : Function.Injective b)
    (hf : Nonempty F) (hc : ∀ f g : F, ((X.dualGraph hd).graphSelect b).graphSetoid.r f g)
    (hind : LinearIndependent (ZMod 2) ((X.dualGraph hd).edgeBoundary (K:=ZMod 2) ∘ b))
    (hcard : Nat.card τ+1=Nat.card F) :
    (X.cotreeCut b).normalizedChi = 1 ∧
    Nat.card (X.cotreeCut b).normalize.BoundaryComponent = 1 ∧
    (Nat.card (X.cotreeCut b).normalize.CappedVertex : ℤ) -
      Nat.card (X.cotreeCut b).normalize.CappedEdge + Nat.card (X.cotreeCut b).normalize.CappedFace = 2 := by
  classical
  let Z := X.cotreeCut b
  have hp : ∀ e, Z.degree e = 1 ∨ Z.degree e = 2 := X.seamCut_degree_one_or_two _ (fun e _ => hd e)
  have hconn := X.cotreeCut_dual_connected hd b hf hc
  have hfree := X.cotreeCut_has_free hd b hb hcard
  have hacy := X.cotreeCut_dual_acyclic hd b hb hind
  exact ⟨Z.dual_acyclic_sheet_normalizedChi hp hconn hfree hacy,
    Z.dual_acyclic_sheet_capped_chi hp hconn hfree hacy⟩

end TriComplex
end RandomThresholds
