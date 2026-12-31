import RandomThresholds.PruningCapPrivacy

/-! Clean actual old disk incidence gives the pre-swap privacy condition.
The capped model is genuinely degree two, and injectivity of the clean
edge labels prevents a cap from sharing a disk-interior edge. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning
open TriComplex SimpleGraph
variable {V E F : Type} [DecidableEq E] [DecidableEq F] [DecidableEq V] [Fintype E] [Fintype F]
variable (X : TriComplex V E F) {S : FaceState X.incident}
variable (C : CapSwap S (X.faceChain (K := ℚ)))
variable (K : CapSwapGeometry X S (X.faceChain (K := ℚ)) C)

theorem mem_pair_of_card_le_two {A : Type*} [DecidableEq A] (s : Finset A)
    (hcard : s.card ≤ 2) {a b t : A} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (ht : t ∈ s) : t = a ∨ t = b := by
  have he : ({a,b} : Finset A) = s := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
    rwa [Finset.card_pair hab]
  rw [← he] at ht
  simpa using ht

/-- Exact face-label coverage and edge-label injectivity on the clean
capped patch. The degree bound is on the *old* ambient state, before
any cap swaps change face labels. -/
structure CleanOldIncidence where
  facesSurj : ∀ i ∈ C.P, ∀ j ∈ C.D i, ∃ g : (K.patch i).F',
    g ≠ (K.patch i).cap ∧ (K.patch i).g.face g = j.1
  edgesInj : ∀ i ∈ C.P, Function.Injective (K.patch i).g.edge
  internalDegree : ∀ i ∈ C.P, ∀ f g : {f : F // f ∈ (C.D i).image Subtype.val},
    f ≠ g → ∀ e, X.incident e f.1 → X.incident e g.1 →
      X.degreeIn S.faces e ≤ 2

variable (D : CleanOldIncidence X C K)

include D in
theorem CleanOldIncidence.privateOld (i : OldFace S) (hi : i ∈ C.P)
    (f g : {f : F // f ∈ (C.D i).image Subtype.val}) (hne : f ≠ g)
    (e : E) (hex : ∀ t, X.incident e t.1 ↔ t = f ∨ t = g)
    (t : F) (ht : t ∈ S.faces) (hit : X.incident e t) :
    t ∈ (C.D i).image Subtype.val := by
  classical
  have hf := (hex f).mpr (Or.inl rfl)
  have hg := (hex g).mpr (Or.inr rfl)
  have hfm : f.1 ∈ S.faces := by
    obtain ⟨j,hj,h⟩ := Finset.mem_image.mp f.2
    exact h ▸ j.2
  have hgm : g.1 ∈ S.faces := by
    obtain ⟨j,hj,h⟩ := Finset.mem_image.mp g.2
    exact h ▸ j.2
  rcases mem_pair_of_card_le_two (S.faces.filter fun t => X.incident e t)
    (by simpa only [degreeIn] using D.internalDegree i hi f g hne e hf hg) (Finset.mem_filter.mpr ⟨hfm,hf⟩)
    (Finset.mem_filter.mpr ⟨hgm,hg⟩) (fun h => hne (Subtype.ext h))
    (Finset.mem_filter.mpr ⟨ht,hit⟩) with h|h
  · exact h.symm ▸ f.2
  · exact h.symm ▸ g.2

include D in
theorem CleanOldIncidence.notOwnCap (i : OldFace S) (hi : i ∈ C.P)
    (f g : {f : F // f ∈ (C.D i).image Subtype.val}) (hne : f ≠ g)
    (e : E) (hex : ∀ t, X.incident e t.1 ↔ t = f ∨ t = g) :
    ¬ X.incident e (C.cap i) := by
  classical
  intro hcap
  let P := K.patch i
  obtain ⟨f₀,hf₀,hf⟩ := Finset.mem_image.mp f.2
  obtain ⟨g₀,hg₀,hg⟩ := Finset.mem_image.mp g.2
  obtain ⟨u,hucap,hu⟩ := D.facesSurj i hi f₀ hf₀
  obtain ⟨v,hvcap,hv⟩ := D.facesSurj i hi g₀ hg₀
  have huu : P.g.face u = f.1 := hu.trans hf
  have hvv : P.g.face v = g.1 := hv.trans hg
  have huv : u ≠ v := fun h => hne (Subtype.ext (huu.symm.trans ((congrArg P.g.face h).trans hvv)))
  obtain ⟨k,hk⟩ := (hex f).mpr (Or.inl rfl)
  let a := (P.Z.boundary u k).1
  have ha : P.g.edge a = e := by
    have h := congrArg Prod.fst (P.g.boundary_comm u k)
    exact h.symm.trans (by rw [huu]; exact hk)
  have hinU : P.Z.incident a u := ⟨k,rfl⟩
  have hinV : P.Z.incident a v := (P.g.incident_map_iff (D.edgesInj i hi) a v).mp (ha.symm ▸ hvv.symm ▸
    (hex g).mpr (Or.inr rfl))
  have hinCap : P.Z.incident a P.cap := (P.g.incident_map_iff (D.edgesInj i hi) a P.cap).mp (by
    rw [ha]
    exact (K.capLabel i hi).symm ▸ hcap)
  have H := mem_pair_of_card_le_two (Finset.univ.filter fun t : P.F' => P.Z.incident a t)
    (by simpa only [TriComplex.degree] using P.degreeTwo a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hinU⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hinV⟩) huv
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hinCap⟩)
  exact H.elim (fun h => hucap h.symm) (fun h => hvcap h.symm)

include D in
theorem CleanOldIncidence.privacy : OldDiskPrivacy X C :=
  ⟨D.privateOld X C K,D.notOwnCap X C K⟩

#print axioms CleanOldIncidence.privateOld
#print axioms CleanOldIncidence.notOwnCap
#print axioms CleanOldIncidence.privacy
end RandomThresholds.Pruning
