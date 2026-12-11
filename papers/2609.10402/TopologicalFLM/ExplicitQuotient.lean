module

public import TopologicalFLM.OrbitTest

@[expose] public section
noncomputable section
namespace TopologicalFLM.ConnectedCover
open TopComb TopComb.ConnectedCover

open Set Topology Finset EquivariantMorse ContinuousMap Examples
variable {G I E B : Type} [Group G] [Fintype G] [Nontrivial G] [TopologicalSpace E] [TopologicalSpace B]
  [MulAction G E] {p : C(E,B)} [Fintype I] [Nonempty I] [NormalSpace E]

omit [Nonempty I] [Nontrivial G] in
theorem sheets_model [MulAction G I] (density : DensityInput) (lift : CoverLiftInput)
    (hp : IsQuotientCoveringMap p G) (U : I → Set B) (ho : ∀ i, IsOpen (U i))
    (hconn : ∀ i j, IsPreconnected (U i ∩ U j)) (l : ∀ i, C(U i,E)) (hl : ∀ i x,p (l i x) = x.val)
    (hs : ∀ (t : G) i x,x ∈ range (l i) → t • x ∈ range (l (t • i)))
    (hc : ∀ x,∃ i,x ∈ range (l i)) (hn : 2 ≤ Fintype.card I) :
    ∃ (Z : FreeModel G ⌊4*Real.log (Fintype.card I)^2⌋₊) (j : C(E,Z.total)),Equivariant G j := by
  have := hp.toContinuousConstSMul
  have := hp.isCancelSMul
  let S (i : I) := range (l i)
  have so (i : I) : IsOpen (S i) := by
    have h : IsOpenEmbedding (p ∘ l i) := by
      rw [show p ∘ l i = Subtype.val from funext (hl i)]
      exact (ho i).isOpenEmbedding_subtypeVal
    exact (hp.isCoveringMap.isLocalHomeomorph.isOpenEmbedding_of_comp h (l i).continuous).isOpen_range
  have unique (t : G) (i j : I) (x y : E) (hx : x ∈ S i) (hx' : x ∈ S j) (hy : y ∈ S i) (hy' : t • y ∈ S j) : t=1 := by
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hx'
    obtain ⟨c,hc'⟩ := hy
    obtain ⟨d,hd⟩ := hy'
    have hab : a.val = b.val := by rw [← hl, ← hl, ha, hb]
    have hcd : c.val = d.val := by rw [← hl, ← hl, hc', hd, hp.map_smul]
    let D := U i ∩ U j
    let z : D := ⟨a.val,a.property,hab.symm ▸ b.property⟩
    let w : D := ⟨c.val,c.property,hcd.symm ▸ d.property⟩
    let f : D → E := fun z => l i ⟨z.val,z.property.1⟩
    let g : D → E := fun z => l j ⟨z.val,z.property.2⟩
    have : PreconnectedSpace D := Subtype.preconnectedSpace (hconn i j)
    have gb : g z = l j b := congrArg (l j) (Subtype.ext hab)
    have gd : g w = l j d := congrArg (l j) (Subtype.ext hcd)
    have he : f = g := hp.isCoveringMap.eq_of_comp_eq
      ((l i).continuous.comp (continuous_subtype_val.subtype_mk _))
      ((l j).continuous.comp (continuous_subtype_val.subtype_mk _))
      (funext fun t => (hl i ⟨t.val,t.property.1⟩).trans (hl j ⟨t.val,t.property.2⟩).symm) z (ha.trans (gb.trans hb).symm)
    exact (isCancelSMul_iff_eq_one_of_smul_eq.mp hp.isCancelSMul) _ _
      ((gd.trans hd).symm.trans ((congrFun he w).symm.trans hc'))
  refine OrbitTest.orbit_model S hs density lift hn so hc ?_
  rintro t i j ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
  exact inv_eq_one.mp (unique t⁻¹ _ _ x y hx hx' hy (by
    have h : t⁻¹ • y ∈ S (t⁻¹ • (t • j)) := hs t⁻¹ _ y hy'
    rwa [inv_smul_smul] at h))

theorem principal_model (density : DensityInput) (lift : CoverLiftInput) (hp : IsQuotientCoveringMap p G)
    (U : I → Set B) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (hcont : ∀ i, ContractibleSpace (U i)) (hconn : ∀ i j, IsPreconnected (U i ∩ U j)) :
    ∃ (Z : FreeModel G ⌊4*Real.log ((Fintype.card G:ℝ)*Fintype.card I)^2⌋₊) (j : C(E,Z.total)),Equivariant G j := by
  let _ : MulAction G (G × I) :=
    { smul := fun t x => (t*x.1,x.2)
      one_smul := fun x => Prod.ext (one_mul _) rfl
      mul_smul := fun _ _ _ => Prod.ext (mul_assoc _ _ _) rfl }
  have avail (i : I) : ∃ a : C(U i,E), ∀ x, p (a x) = x.val := by
    have := hcont i
    exact section_over hp (U i)
  choose a ha using avail
  let W := fun j : G × I => U j.2
  let l : ∀ j, C(W j,E) := fun j => (action hp j.1).comp (a j.2)
  have cov (x : E) : ∃ j, x ∈ range (l j) := by
    obtain ⟨i,hh⟩ := hc (p x)
    let z : U i := ⟨p x,hh⟩
    obtain ⟨g,hg⟩ := hp.apply_eq_iff_mem_orbit.mp (show p x = p (a i z) from (ha i z).symm)
    exact ⟨(g,i),z,hg⟩
  have eqv (t : G) (j) (x) (h : x ∈ range (l j)) : action hp t x ∈ range (l (t • j)) := by
    obtain ⟨z,rfl⟩ := h
    exact ⟨z,mul_smul t j.1 (a j.2 z)⟩
  have h := sheets_model density lift hp W (fun _ => ho _) (fun _ _ => hconn _ _) l
    (fun j x => (hp.map_smul j.1).trans (ha j.2 x)) eqv cov (Fintype.one_lt_card (α := G × I))
  rw [Fintype.card_prod,Nat.cast_mul] at h
  exact h

variable {V Y : Type} [Fintype V] (K : AbstractSimplicialComplex V) [MetricSpace Y] [MulAction G Y]
theorem explicit_dominated_of_inputs (density : DensityInput) (lift : CoverLiftInput) (dold : DoldInput)
    {p : C(Y,B)} (hp : IsQuotientCoveringMap p G) {d : ℕ} (hd : ConnectedBelow Y d)
    (a : C(B,K.Realization)) (b : C(K.Realization,B)) (hab : (ContinuousMap.id B).Homotopic (b.comp a)) :
    Bound d (Fintype.card G) (Fintype.card V) := by
  have := (K.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric K.Realization
  have : NormalSpace (Pull hp b) := inferInstanceAs (NormalSpace {w : K.Realization × Y // b w.1 = p w.2})
  have := hd.1
  obtain ⟨i,_⟩ := Stars.covered K (a (p (Classical.arbitrary Y)))
  have : Nonempty V := ⟨i⟩
  obtain ⟨s,hs,hs'⟩ := move hp hp hab (ContinuousMap.id Y) (fun _ _ => rfl) (fun _ => rfl)
  obtain ⟨v,hv⟩ := into_pull hp hp b a s hs hs'
  obtain ⟨Z,j,hj⟩ := principal_model density lift (Pull.quotient hp b) (Stars.star K) (Stars.open_star K)
      (Stars.covered K) (Stars.single K) (Stars.overlap K)
  have h := dold G Y B p hp d hd _ Z.base Z.total _ Z.cover (j.comp v)
    (fun t x => (congrArg j (hv t x)).trans (hj _ _))
  exact bound Fintype.card_pos Fintype.card_pos ((Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity)))

/-- Remark 15 for every nontrivial finite group. -/
theorem spherical_explicit_of_inputs (density : DensityInput) (lift : CoverLiftInput) (dold : DoldInput) (d : ℕ)
    [MulAction G (Sphere d)] [ContinuousConstSMul G (Sphere d)]
    (free : ∀ (t : G) (x : Sphere d), t • x = x → t = 1)
    (e : HomotopyEquiv K.Realization (Quotient (MulAction.orbitRel G (Sphere d)))) :
    Bound d (Fintype.card G) (Fintype.card V) := by
  have : IsCancelSMul G (Sphere d) := isCancelSMul_iff_eq_one_of_smul_eq.mpr free
  let p : C(Sphere d,Quotient (MulAction.orbitRel G (Sphere d))) := ⟨Quotient.mk _,continuous_quot_mk⟩
  have hp : IsQuotientCoveringMap p G := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  cases d with
  | zero =>
    obtain ⟨x⟩ := sphere_nonempty 0
    obtain ⟨i,_⟩ := Stars.covered K (e.invFun (p x))
    have : Nonempty V := ⟨i⟩
    exact bound Fintype.card_pos Fintype.card_pos (by simp; positivity)
  | succ m => exact explicit_dominated_of_inputs K density lift dold hp (sphere_connectivity m)
                e.invFun e.toFun e.right_inv.symm
end TopologicalFLM.ConnectedCover
