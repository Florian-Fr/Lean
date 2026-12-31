import RandomThresholds.TopologyCotreeCut
import RandomThresholds.TopologySimpleBarycentric

/-! A genuine cap of Euler characteristic two is an actual sphere:
any additional vertex splitting would increase chi beyond two. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical TopComb.TriangulatedSurfaces
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- Closed Euler-two pure cores need no further normalization. -/
theorem closed_chi_two_normalProjection_bijective
    (hd : ∀ e : E, X.degree e = 2) (hc : X.DualConnected)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hchi : X.chi = 2) : Function.Bijective X.normalProjection := by
  classical
  let : Fintype X.NormalVertex := Fintype.ofSurjective (Quotient.mk X.linkSetoid) Quotient.mk_surjective
  have hs := X.normalProjection_surjective (fun v => by
    obtain ⟨e,b,h⟩ := hv v
    exact ⟨(e,b),h⟩)
  have hN := X.normalize.closed_chi_le_two hd
    (X.normalize.graphConnected_of_dual (X.edges_have_faces_of_degree_two hd)
      X.normalize_every_vertex_has_edge (X.normalize_dualConnected hc))
    (X.normalize_dualConnected hc)
  have hvle := Fintype.card_le_of_surjective X.normalProjection hs
  simp only [chi,← Nat.card_eq_fintype_card] at hchi hN
  simp only [← Nat.card_eq_fintype_card] at hvle
  have hEq : Nat.card X.NormalVertex = Nat.card V := by omega
  have hEq' : Fintype.card X.NormalVertex = Fintype.card V := by
    simpa [← Nat.card_eq_fintype_card] using hEq
  exact ⟨(Fintype.bijective_iff_surjective_and_card X.normalProjection).mpr ⟨hs,hEq'⟩ |>.1,hs⟩

theorem closed_chi_two_normalized_sphere
    (hd : ∀ e : E, X.degree e = 2) (hc : X.DualConnected)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hchi : X.chi = 2) :
    Nonempty (TopComb.Nerve.Poly X.normalize.barycentric.toPreAbstractSimplicialComplex ≃ₜ
      WordSpace (SurfaceType.orientable 0).word) := by
  classical
  let : Fintype X.NormalVertex := Fintype.ofSurjective (Quotient.mk X.linkSetoid) Quotient.mk_surjective
  have Hb := X.closed_chi_two_normalProjection_bijective hd hc hv hchi
  have He := Fintype.card_congr (Equiv.ofBijective X.normalProjection Hb)
  apply X.normalized_sphere hd hc
  simp only [chi] at hchi ⊢
  rw [He]
  exact hchi

/-- Every vertex of the actual boundary cap lies on an actual edge. -/
theorem capped_every_vertex (hv : ∀ v : V, ∃ e b, X.endpoint e b = v) :
    ∀ v : X.CappedVertex, ∃ e b, X.capped.endpoint e b = v := by
  intro v
  rcases v with v|c
  · obtain ⟨e,b,h⟩ := hv v
    exact ⟨Sum.inl e,b,congrArg Sum.inl h⟩
  · obtain ⟨v,rfl⟩ := Quotient.exists_rep c
    exact ⟨Sum.inr v,true,rfl⟩

noncomputable local instance : Fintype X.NormalVertex := Fintype.ofSurjective (Quotient.mk X.linkSetoid) Quotient.mk_surjective

/-- The actual capped, normalized dual-acyclic sheet is a genuine
topological sphere with no vertex split after capping. -/
theorem dual_acyclic_sheet_cap_sphere
    (hp : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (hc : X.DualConnected) (hfree : ∃ e : E, X.degree e = 1)
    (hacyclic : ∀ y : X.PairedEdge → ZMod 2,
      @boundary1 F X.PairedEdge PEmpty.{1} X.pairedDualGraph (ZMod 2) (ZMod.instField 2)
        X.instFintypePairedEdge _ y = 0 → y = 0) :
    Function.Bijective X.normalize.capped.normalProjection ∧
    Nonempty (TopComb.Nerve.Poly X.normalize.capped.normalize.barycentric.toPreAbstractSimplicialComplex ≃ₜ
      WordSpace (SurfaceType.orientable 0).word) := by
  classical
  let N := X.normalize
  let C := N.capped
  let : Fintype N.BoundaryVertex := Fintype.ofFinite _
  let : Fintype N.BoundaryComponent := Fintype.ofFinite _
  let : Fintype N.BoundaryEdge := Fintype.ofFinite _
  have he (e : E) : ∃ f i, (N.boundary f i).1 = e := by
    by_contra hn
    have h0 : X.degree e = 0 := by
      unfold degree
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hf).2
      exact hn ⟨f,i,hi⟩
    rcases hp e with h|h <;> omega
  have hv := X.normalize_every_vertex_has_edge
  have hl := X.normalized_vertex_link_connected he
  have hCp := N.capped_degree_two he hv (fun e => hp e) hl
  have hCc := N.capped_dualConnected he (X.normalize_dualConnected hc)
  have hCv := N.capped_every_vertex hv
  have hchi := (X.dual_acyclic_sheet_capped_chi hp hc hfree hacyclic).2
  have hchi' : C.chi = 2 := by simpa only [chi,← Nat.card_eq_fintype_card] using hchi
  exact ⟨C.closed_chi_two_normalProjection_bijective hCp hCc hCv hchi',
    C.closed_chi_two_normalized_sphere hCp hCc hCv hchi'⟩


variable {τ : Type} [Fintype τ] (b : τ → E)
noncomputable local instance : Fintype (X.SeamSplitEdge {e | e ∉ Set.range b}) := Fintype.ofFinite _

/-- The literal complement seam cut of any genuine spanning dual cotree,
after ordinary germ normalization and actual capping, realizes a sphere.
This is the geometric disk-cut step underlying genus planarization. -/
theorem cotreeCut_cap_sphere (hd : ∀ e : E, X.degree e = 2)
    (hb : Function.Injective b) (hf : Nonempty F)
    (hc : ∀ f g : F, ((X.dualGraph hd).graphSelect b).graphSetoid.r f g)
    (hind : LinearIndependent (ZMod 2) ((X.dualGraph hd).edgeBoundary (K:=ZMod 2) ∘ b))
    (hcard : Nat.card τ+1=Nat.card F) :
    Function.Bijective (X.cotreeCut b).normalize.capped.normalProjection ∧
    Nonempty (TopComb.Nerve.Poly
      (X.cotreeCut b).normalize.capped.normalize.barycentric.toPreAbstractSimplicialComplex ≃ₜ
      WordSpace (SurfaceType.orientable 0).word) := by
  classical
  let Z := X.cotreeCut b
  have hp : ∀ e, Z.degree e = 1 ∨ Z.degree e = 2 := X.seamCut_degree_one_or_two _ (fun e _ => hd e)
  have hconn := X.cotreeCut_dual_connected hd b hf hc
  have hfree := X.cotreeCut_has_free hd b hb hcard
  exact Z.dual_acyclic_sheet_cap_sphere hp hconn hfree (X.cotreeCut_dual_acyclic hd b hb hind)

end TriComplex
end RandomThresholds
