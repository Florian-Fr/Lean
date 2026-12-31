import RandomThresholds.TopologyRootedShortSphere
import RandomThresholds.TopologyHalfSheetRoots

/-! Actual sharp planarizing cut family over all capped half-integer
BFS slabs. Every chosen edge is literal, the total further seam budget
is O(k*g), and each actual resulting capped sheet is a sphere. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
open Classical TopComb.TriangulatedSurfaces
variable {V E F : Type} (X : TriComplex V E F) (hc : X.GraphConnected) (r : V) (k : ℕ) (i : Fin k)
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (hd : ∀ e : E, X.degree e = 2)
variable (he : ∀ e : E, ∃ f j, (X.boundary f j).1 = e)
variable (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
variable (hconn : ∀ d e : Dart E, X.start d = X.start e → X.linkSetoid.r d e)

noncomputable local instance : Fintype (X.HalfAffected r k i) :=
  Fintype.ofInjective (fun f : X.HalfAffected r k i => f.1) Subtype.val_injective
noncomputable local instance : Fintype (X.UnaffectedFace (X.halfSlabEdges r k i) ∅) :=
  Fintype.ofInjective (fun f : X.UnaffectedFace (X.halfSlabEdges r k i) ∅ => f.1) Subtype.val_injective
noncomputable local instance (f : X.HalfAffected r k i) :
    Fintype (X.FanRole (X.halfSlabEdges r k i) ∅ f) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfMid r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfFanV r k i) := instFintypeSum _ _
noncomputable local instance : Fintype (X.HalfFanE r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfFanF r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.HalfCutE r k i) := Fintype.ofFinite _
noncomputable local instance : Fintype (X.halfCut r k i).NormalVertex :=
  Fintype.ofSurjective (Quotient.mk (X.halfCut r k i).linkSetoid) Quotient.mk_surjective
noncomputable local instance : Fintype (X.HalfSheetClass r k i) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype ((X.halfCut r k i).SheetVertex (X.halfCut_every_edge r k i he) c) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype ((X.halfCut r k i).SheetEdge (X.halfCut_every_edge r k i he) c) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype ((X.halfCut r k i).SheetFace c) := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).BoundaryComponent := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).BoundaryVertex := Fintype.ofFinite _
noncomputable local instance (c : X.HalfSheetClass r k i) :
    Fintype (X.halfSheet r k i he c).BoundaryEdge := Fintype.ofFinite _

/-- The short, actual cut set on one actual capped slab, together with
the exact spherical-cap topology of the resulting cut. -/
theorem halfSlab_short_spherical_cut (c : X.HalfSheetClass r k i) :
    ∃ Q : Finset (X.halfSheet r k i he c).CappedEdge,
      Q.card ≤ (2*k+7)*((X.halfSheetEulerGenus r k i he c).toNat+
        ((X.halfSheetRoots hc r k i hd he hv hconn c).card-1)) ∧
      Nat.card ((X.halfSheet r k i he c).capped.seamCut (Q : Set _)).normalize.BoundaryComponent ≤ 1 ∧
      Function.Bijective ((X.halfSheet r k i he c).capped.seamCut (Q : Set _)).normalize.capped.normalProjection ∧
      Nonempty (TopComb.Nerve.Poly
        ((X.halfSheet r k i he c).capped.seamCut (Q : Set _)).normalize.capped.normalize.barycentric.toPreAbstractSimplicialComplex ≃ₜ
        WordSpace (SurfaceType.orientable 0).word) := by
  classical
  let Z := X.halfCut r k i
  let hz := X.halfCut_every_edge r k i he
  let S := X.halfSheet r k i he c
  let C := S.capped
  have hp (e : Z.SheetEdge hz c) : S.degree e=1 ∨ S.degree e=2 := by
    rw [Z.sheet_degree hz]
    exact X.halfCut_degrees r k i hd e.1
  have heS := Z.sheet_every_edge hz (c:=c)
  have hvS := Z.sheet_every_vertex hz (c:=c)
  have hl := Z.sheet_connected_links hz (c:=c)
  have hcd := S.capped_degree_two heS hvS hp hl
  have hcg := S.capped_graphConnected (Z.sheet_graphConnected hz c)
  have hcf := S.capped_dualConnected heS (Z.sheet_dualConnected hz c)
  have hev (e : S.CappedEdge) : ∃ f : S.CappedFace, C.incident e f := by
    obtain ⟨a,b,_,hh⟩ := C.exists_dual_endpoints hcd e
    exact ⟨a,(hh a).mpr (Or.inl rfl)⟩
  have hvC (v : S.CappedVertex) : ∃ d : Dart S.CappedEdge, C.start d=v := by
    obtain ⟨e,b,h⟩ := S.capped_every_vertex hvS v
    exact ⟨(e,b),h⟩
  have hcC := S.capped_connected_germs (Z.sheet_linkEquiv hz (c:=c))
  obtain ⟨Q,hQ,hB,hNorm,hSphere⟩ := C.exists_rooted_short_spherical_cut
    (X.halfSheetRoots hc r k i hd he hv hconn c) (k+3)
    (X.halfSheet_rootDistance hc r k i hd he hv hconn c)
    hcd hcg hcf hev hvC hcC
  have hgen : 2-C.chi = X.halfSheetEulerGenus r k i he c := by
    unfold chi halfSheetEulerGenus
    simp only [← Nat.card_eq_fintype_card]
    ring
  refine ⟨Q,?_,hB,hNorm,hSphere⟩
  rw [hgen] at hQ
  have hEq : 2*(k+3)+1=2*k+7 := by omega
  rw [hEq] at hQ
  exact hQ

include hc hd hv hconn in
/-- True summed O(k*g) role bound over all actual capped slabs. -/
theorem halfSlab_short_cut_family :
    ∃ Q : ∀ c : X.HalfSheetClass r k i, Finset (X.halfSheet r k i he c).CappedEdge,
      (∑ c : X.HalfSheetClass r k i,(Q c).card) ≤ (2*k+7)*(2-X.chi).toNat ∧
      ∀ c : X.HalfSheetClass r k i,
        Nat.card ((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.BoundaryComponent ≤ 1 ∧
        Function.Bijective ((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.capped.normalProjection ∧
        Nonempty (TopComb.Nerve.Poly
          ((X.halfSheet r k i he c).capped.seamCut (Q c : Set _)).normalize.capped.normalize.barycentric.toPreAbstractSimplicialComplex ≃ₜ
          WordSpace (SurfaceType.orientable 0).word) := by
  classical
  choose Q hQ hB hNorm hSphere using X.halfSlab_short_spherical_cut hc r k i hd he hv hconn
  refine ⟨Q,?_,fun c => ⟨hB c,hNorm c,hSphere c⟩⟩
  let g (c : X.HalfSheetClass r k i) := X.halfSheetEulerGenus r k i he c
  let R (c : X.HalfSheetClass r k i) := (X.halfSheetRoots hc r k i hd he hv hconn c).card
  have hg (c) : 0≤g c := X.halfSheetEulerGenus_nonneg r k i hd he c
  have hR (c) : 1≤R c := Finset.card_pos.mpr (X.halfSheetRoots_nonempty hc r k i hd he hv hconn c)
  have H := X.halfSheet_genus_root_budget hc r k i hd he hv hconn
  have hsum (c : X.HalfSheetClass r k i) : (((g c).toNat+(R c-1) : ℕ) : ℤ) = g c+(R c : ℤ)-1 := by
    push_cast
    rw [Int.toNat_of_nonneg (hg c),Int.ofNat_sub (hR c)]
    ring
  have hS : (∑ c : X.HalfSheetClass r k i,((R c : ℤ)-1)) ≥ 0 :=
    Finset.sum_nonneg (fun c _ => by have := hR c; omega)
  have hS' : (∑ c : X.HalfSheetClass r k i,((g c).toNat+(R c-1))) ≤ (2-X.chi).toNat := by
    have hcast : ((∑ c : X.HalfSheetClass r k i,((g c).toNat+(R c-1)) : ℕ) : ℤ) =
        (∑ c : X.HalfSheetClass r k i,g c)+(∑ c : X.HalfSheetClass r k i,((R c : ℤ)-1)) := by
      rw [Nat.cast_sum]
      have HH : (∑ c : X.HalfSheetClass r k i, (((g c).toNat+(R c-1) : ℕ) : ℤ)) =
          ∑ c : X.HalfSheetClass r k i, (g c+((R c : ℤ)-1)) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [hsum]
        ring
      rw [HH,Finset.sum_add_distrib]
    change 2-X.chi = (∑ c : X.HalfSheetClass r k i,g c)+2*(∑ c : X.HalfSheetClass r k i,((R c : ℤ)-1)) at H
    have hI : ((∑ c : X.HalfSheetClass r k i,((g c).toNat+(R c-1)) : ℕ) : ℤ) ≤ 2-X.chi := by omega
    simpa only [Int.toNat_natCast] using Int.toNat_le_toNat hI
  calc
    _ ≤ ∑ c : X.HalfSheetClass r k i, (2*k+7)*((g c).toNat+(R c-1)) :=
      Finset.sum_le_sum (fun c _ => hQ c)
    _ = (2*k+7)*(∑ c : X.HalfSheetClass r k i, ((g c).toNat+(R c-1))) := by rw [Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ hS'

end TriComplex
end RandomThresholds
