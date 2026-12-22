module

public import TopComb.Cohomology.BorelLocalization
public import TopComb.GCW.Adjunction

/-!
# Borel tautness of equivariant cofibrations

For a G-cofibration A ⊆ X the homotopy extension property gives a
retraction of the cylinder onto its bottom and the cylinder over A.
The points mapping to positive height at time one form an open invariant
neighborhood of A. Given any prescribed invariant open neighborhood V, the
tube lemma lets us shrink this neighborhood so the whole deformation stays
inside V. Homotopy invariance of Borel cohomology then gives tautness as in
tom Dieck III(3.8).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology Set Topology unitInterval

namespace TopComb

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (A : SubMulAction G X) (h : IsGCofibration G (A : Set X))

include h in
private theorem cofibration_deformation :
    ∃ (H : C(I × X,X)) (u : C(X,I)),
      (∀ (g : G) t x, H (t,g • x) = g • H (t,x)) ∧
      (∀ (g : G) x, u (g • x) = u x) ∧ (∀ x, H (0,x) = x) ∧
      (∀ t, ∀ x ∈ A, H (t,x) = x) ∧ (∀ x ∈ A, u x = 1) ∧
      ∀ x, u x ≠ 0 → H (1,x) ∈ A := by
  classical
  let : MulAction G I := {
    smul := fun _ t => t
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  have : ContinuousSMul G I := ⟨continuous_snd⟩
  let Z : SubMulAction G (I × X) := {
    carrier := {p | p.1 = 0 ∨ p.2 ∈ A}
    smul_mem' := fun g _ hp => Or.imp_right (A.smul_mem g) hp }
  let f : C(X,Z) := ⟨fun x => ⟨(0,x),Or.inl rfl⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let φ : I × X → Z := fun p => if hx : p.2 ∈ A then ⟨p,Or.inr hx⟩ else f p.2
  have hφ (t : I) (a : X) (ha : a ∈ A) : (φ (t,a)).val = (t,a) := by
    simp [φ,ha]
  have hφc : ContinuousOn φ (univ ×ˢ (A : Set X)) := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    exact continuousOn_id.congr (fun p hp => hφ p.1 p.2 hp.2)
  obtain ⟨Φ,he,h0,hA⟩ := h.2.2 Z f φ (fun _ _ => rfl) hφc (by
    intro g t a ha
    apply Subtype.ext
    change (φ (t,g • a)).val = g • (φ (t,a)).val
    rw [hφ _ _ (A.smul_mem g ha),hφ _ _ ha]
    rfl) (fun a ha => Subtype.ext (hφ 0 a ha))
  let H : C(I × X,X) := ⟨fun p => (Φ p).val.2,(continuous_subtype_val.comp Φ.continuous).snd⟩
  let u : C(X,I) := ⟨fun x => (Φ (1,x)).val.1,
    (continuous_subtype_val.comp (Φ.continuous.comp (continuous_const.prodMk continuous_id))).fst⟩
  have hfix (t : I) (a : X) (ha : a ∈ A) : (Φ (t,a)).val = (t,a) :=
    (congrArg Subtype.val (hA t a ha)).trans (hφ t a ha)
  refine ⟨H,u,?_,?_,?_,?_,?_,?_⟩
  · intro g t x
    exact congrArg (fun v : Z => v.val.2) (he g t x)
  · intro g x
    have hheight := congrArg (fun v : Z => v.val.1) (he g 1 x)
    exact hheight
  · intro x
    exact congrArg (fun v : Z => v.val.2) (h0 x)
  · intro t x hx
    exact congrArg Prod.snd (hfix t x hx)
  · intro x hx
    exact congrArg Prod.fst (hfix 1 x hx)
  · intro x hx
    exact (show (Φ (1,x)).val.1 = 0 ∨ (Φ (1,x)).val.2 ∈ A from (Φ (1,x)).property).resolve_left hx

include h in
/-- Inside any invariant open neighborhood V there is a smaller one U with
an equivariant retraction to A. Its composite with the inclusion into V is
equivariantly homotopic in V to the inclusion of U. -/
theorem exists_open_homotopy_retraction (V : SubMulAction G X) (ha : A ≤ V)
    (hv : IsOpen (V : Set X)) :
    ∃ (U : SubMulAction G X) (_ : A ≤ U) (hu : U ≤ V) (_ : IsOpen (U : Set X))
      (r : EquivariantMap G U A), (∀ x : U, x.val ∈ A → (r x).val = x.val) ∧
        EquivariantHomotopic (subMulActionInclOfLE hu) ((subMulActionInclOfLE ha).comp r) := by
  obtain ⟨H,u,he,hu,h0,hfix,h1,hend⟩ := cofibration_deformation A h
  let U : SubMulAction G X := {
    carrier := {x | u x ≠ 0 ∧ ∀ t, H (t,x) ∈ V}
    smul_mem' := by
      intro g x hx
      exact ⟨by rw [hu]; exact hx.1, fun t => by rw [he]; exact V.smul_mem g (hx.2 t)⟩ }
  have hAU : A ≤ U := by
    intro x hx
    exact ⟨by rw [h1 x hx]; exact one_ne_zero,fun t => by rw [hfix t x hx]; exact ha hx⟩
  have hUV : U ≤ V := fun x hx => h0 x ▸ hx.2 0
  have hopen : IsOpen (U : Set X) := by
    have hpos : IsOpen {x | u x ≠ 0} := isClosed_singleton.isOpen_compl.preimage u.continuous
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hsub : (univ : Set I) ×ˢ {x} ⊆ H ⁻¹' (V : Set X) := by
      rintro ⟨t,y⟩ ⟨_,hy⟩
      obtain rfl : y = x := hy
      exact hx.2 t
    obtain ⟨W,Y,_,hY,hW,hxY,hsub'⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton (hv.preimage H.continuous) hsub
    refine Filter.mem_of_superset (Filter.inter_mem (hpos.mem_nhds hx.1) (hY.mem_nhds (hxY rfl))) ?_
    exact fun y hy => ⟨hy.1,fun t => hsub' (show (t,y) ∈ W ×ˢ Y from ⟨hW trivial,hy.2⟩)⟩
  let r : EquivariantMap G U A := {
    toFun := fun x => ⟨H (1,x),hend x x.property.1⟩
    continuous_toFun := (H.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
    map_smul' := fun g x => Subtype.ext (he g 1 x) }
  refine ⟨U,hAU,hUV,hopen,r,fun x hx => hfix 1 x hx,⟨?_⟩⟩
  exact {
    toFun := fun p => ⟨H (p.1,p.2),p.2.property.2 p.1⟩
    continuous_toFun := (H.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (h0 x)
    map_one_left := fun _ => rfl
    prop' := fun t g x => Subtype.ext (he g t x) }

include h in
/-- Every equivariant cofibration admits an open invariant neighborhood
which retracts equivariantly onto its source. -/
theorem exists_open_retraction :
    ∃ (V : SubMulAction G X) (_ : A ≤ V) (_ : IsOpen (V : Set X))
      (r : EquivariantMap G V A), ∀ x : V, x.val ∈ A → (r x).val = x.val := by
  obtain ⟨U,ha,_,hu,r,hr,-⟩ := exists_open_homotopy_retraction A h ⊤ le_top isOpen_univ
  exact ⟨U,ha,hu,r,hr⟩

/-- Tom Dieck III(3.8). Equivariant cofibrations are taut for singular
Borel cohomology, with arbitrary coefficients. -/
theorem isBorelTaut_of_cofibration {k : Type} [CommRing k] (M : ModuleCat.{0} k)
    (A : SubMulAction G X) (h : IsGCofibration G (A : Set X)) :
    IsBorelTaut M A := by
  constructor
  · intro n y
    obtain ⟨V,ha,ho,r,hr⟩ := exists_open_retraction A h
    have e : r.comp (subMulActionInclOfLE ha) = EquivariantMap.id G A := by
      ext x
      exact hr _ x.property
    refine ⟨V,ha,ho,borelCohomologyMap r n y,?_⟩
    rw [← ConcreteCategory.comp_apply,← borelCohomologyMap_comp,e,borelCohomologyMap_id]
    rfl
  · intro V ha hv n x hx
    obtain ⟨U,hU,hu,ho,r,_,hr⟩ := exists_open_homotopy_retraction A h V ha hv
    refine ⟨U,hU,hu,ho,?_⟩
    rw [hr.borelCohomologyMap_eq,borelCohomologyMap_comp,ConcreteCategory.comp_apply,hx,map_zero]

end TopComb
