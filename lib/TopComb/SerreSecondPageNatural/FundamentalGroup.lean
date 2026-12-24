module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TopComb.SerreSecondPageNatural.ComponentSystem
public import TopComb.TransformationGroups.LashofLog

/-!
# The fundamental group of the classifying space of a topological group

Let `G` be a topological group, `EG` Milnor's infinite join, `BG = EG/G` and `e ∈ EG`. The
fundamental group of `BG` at the image of `e` is isomorphic to the group of components `π₀(G)`, the
quotient of `G` by the path component of the identity
(`TopComb.JoinBorel.fundamentalGroupEquiv`): the class of the image of a path of `EG` from `e` to
`g e` is mapped to the component of `g⁻¹`. The fundamental group operates on the fibre of the system
of local coefficients of a representation of `π₀(G)` through this isomorphism
(`TopComb.JoinBorel.fibreEval_componentSystem_fundamentalGroup`).

References: T. tom Dieck, *Transformation Groups*, III.1, p. 182.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology TauCeti MulAction unitInterval

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mk_smul_eq (g : G) (e : MilnorJoin G) :
    (Quotient.mk _ (g • e) : MilnorJoin.Base G) = Quotient.mk _ e :=
  Quotient.sound (s := orbitRel G (MilnorJoin G)) ⟨g, rfl⟩

/-- The loop of `BG` that is the image of a path of `EG` from `e` to `g e`. -/
def imageLoop {e : MilnorJoin G} {g : G} (δ : Path e (g • e)) :
    Path (Quotient.mk _ e : MilnorJoin.Base G) (Quotient.mk _ e) :=
  (δ.map continuous_quotient_mk').cast rfl (mk_smul_eq g e).symm

/-- Elements of `G` with the same class in `π₀(G)` are joined by a path. -/
theorem joined_of_mk_eq {g g' : G}
    (h : (QuotientGroup.mk g : G ⧸ Subgroup.pathComponentOne G) = QuotientGroup.mk g') :
    Joined g g' := by
  obtain ⟨δ⟩ : Joined 1 (g⁻¹ * g') := QuotientGroup.eq.1 h
  exact ⟨⟨⟨fun t ↦ g * δ t, by fun_prop⟩, by simp, by simp⟩⟩

/-- If the images of paths from `e` to `g e` and from `e` to `g' e` are homotopic, `g` and `g'` lie
in the same component. -/
theorem mk_eq_of_imageLoop_homotopic {e : MilnorJoin G} {g g' : G} (δ : Path e (g • e))
    (δ' : Path e (g' • e)) (h : (imageLoop δ).Homotopic (imageLoop δ')) :
    (QuotientGroup.mk g : G ⧸ Subgroup.pathComponentOne G) = QuotientGroup.mk g' := by
  let ρ := Representation.leftRegular ℤ (G ⧸ Subgroup.pathComponentOne G)
  let φ := (fibreEval ρ e rfl).symm (MonoidAlgebra.single 1 1)
  have h₁ := fibreEval_componentSystem_loop ρ e g δ φ
  have h₂ := fibreEval_componentSystem_loop ρ e g' δ' φ
  have h₃ : Path.Homotopic.Quotient.mk (imageLoop δ) = Path.Homotopic.Quotient.mk (imageLoop δ') :=
    Path.Homotopic.Quotient.eq.2 h
  have h₄ : ρ (QuotientGroup.mk g⁻¹) (MonoidAlgebra.single 1 1) =
      ρ (QuotientGroup.mk g'⁻¹) (MonoidAlgebra.single 1 1) := by
    have h₅ := h₁.symm.trans ((congrArg (fun q ↦ fibreEval ρ e rfl ((componentSystem ρ).map
      (X := FundamentalGroupoid.mk (Quotient.mk _ e : MilnorJoin.Base G))
      (Y := FundamentalGroupoid.mk (Quotient.mk _ e : MilnorJoin.Base G)) q φ)) h₃).trans h₂)
    rwa [LinearEquiv.apply_symm_apply] at h₅
  have h₅ (a : G ⧸ Subgroup.pathComponentOne G) :
      ρ a (MonoidAlgebra.single 1 1) = MonoidAlgebra.single a 1 :=
    (Representation.ofMulAction_single a 1 1).trans (by rw [smul_eq_mul, mul_one])
  rw [h₅, h₅] at h₄
  exact inv_injective (MonoidAlgebra.single_left_injective one_ne_zero h₄)

/-- If `g` and `g'` lie in the same component, the images of paths from `e` to `g e` and from `e` to
`g' e` are homotopic. -/
theorem imageLoop_homotopic_of_mk_eq {e : MilnorJoin G} {g g' : G} (δ : Path e (g • e))
    (δ' : Path e (g' • e))
    (h : (QuotientGroup.mk g : G ⧸ Subgroup.pathComponentOne G) = QuotientGroup.mk g') :
    (imageLoop δ).Homotopic (imageLoop δ') := by
  have : ContractibleSpace (MilnorJoin G) := Lashof.contractible G
  obtain ⟨τ⟩ := joined_of_mk_eq h
  let τ' : Path (g • e) (g' • e) := ⟨⟨fun t ↦ τ t • e, by fun_prop⟩, by simp, by simp⟩
  have h₁ : (δ.trans τ').Homotopic δ' := SimplyConnectedSpace.paths_homotopic _ _
  obtain ⟨H⟩ := h₁.map ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have h₂ : (imageLoop (δ.trans τ')).Homotopic (imageLoop δ') :=
    ⟨H.cast (Path.ext rfl) (Path.ext rfl)⟩
  have h₃ : imageLoop (δ.trans τ') = (imageLoop δ).trans (Path.refl _) := by
    refine Path.ext (funext fun t ↦ ?_)
    change Quotient.mk _ ((δ.trans τ') t) = _
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rfl
    · exact mk_smul_eq _ e
  rw [h₃] at h₂
  exact (Path.Homotopic.trans_refl _).symm.trans h₂

/-- The component of `g⁻¹` for a loop of `BG` that is homotopic to the image of a path of `EG` from
`e` to `g e`. -/
def loopComponent (e : MilnorJoin G)
    (q : FundamentalGroup (MilnorJoin.Base G) (Quotient.mk _ e)) :
    G ⧸ Subgroup.pathComponentOne G :=
  QuotientGroup.mk (exists_path_smul e q.asHom).choose⁻¹

theorem loopComponent_eq {e : MilnorJoin G} {g : G} (δ : Path e (g • e))
    {q : FundamentalGroup (MilnorJoin.Base G) (Quotient.mk _ e)}
    (h : q.asHom = Path.Homotopic.Quotient.mk (imageLoop δ)) :
    loopComponent e q = QuotientGroup.mk g⁻¹ := by
  obtain ⟨δ', h'⟩ := (exists_path_smul e q.asHom).choose_spec
  exact congrArg (fun a ↦ a⁻¹) (mk_eq_of_imageLoop_homotopic δ' δ
    (Path.Homotopic.Quotient.exact (h'.symm.trans h)))

/-- **`π₁(BG) ≅ π₀(G)`** for a topological group `G` and a point `e` of `EG`: the class of the image
of a path of `EG` from `e` to `g e` is mapped to the component of `g⁻¹`. -/
def fundamentalGroupEquiv (e : MilnorJoin G) :
    FundamentalGroup (MilnorJoin.Base G) (Quotient.mk _ e) ≃*
      G ⧸ Subgroup.pathComponentOne G :=
  MulEquiv.ofBijective (MonoidHom.mk' (loopComponent e) fun p q ↦ by
      obtain ⟨g, δ, h⟩ := exists_path_smul e q.asHom
      obtain ⟨g', δ', h'⟩ := exists_path_smul e p.asHom
      let δ₁ : Path (g • e) ((g * g') • e) :=
        ⟨⟨fun t ↦ g • δ' t, by fun_prop⟩, by simp, by simp [mul_smul]⟩
      have h₁ : imageLoop (δ.trans δ₁) = (imageLoop δ).trans (imageLoop δ') := by
        refine Path.ext (funext fun t ↦ ?_)
        change Quotient.mk _ ((δ.trans δ₁) t) = _
        rw [Path.trans_apply, Path.trans_apply]
        split_ifs
        · rfl
        · exact mk_smul_eq g _
      rw [loopComponent_eq δ h, loopComponent_eq δ' h', loopComponent_eq (δ.trans δ₁) (by
        rw [h₁]
        exact congrArg₂ Path.Homotopic.Quotient.trans h h'), mul_inv_rev, QuotientGroup.mk_mul]) (by
    constructor
    · intro p q hpq
      obtain ⟨g, δ, h⟩ := exists_path_smul e p.asHom
      obtain ⟨g', δ', h'⟩ := exists_path_smul e q.asHom
      have h₁ := (loopComponent_eq δ h).symm.trans (hpq.trans (loopComponent_eq δ' h'))
      have h₂ := Path.Homotopic.Quotient.eq.2
        (imageLoop_homotopic_of_mk_eq δ δ' (inv_injective h₁))
      exact congrArg End.of (h.trans (h₂.trans h'.symm))
    · intro a
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      have : ContractibleSpace (MilnorJoin G) := Lashof.contractible G
      let δ := PathConnectedSpace.somePath e (g⁻¹ • e)
      exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (imageLoop δ)),
        (loopComponent_eq δ rfl).trans (congrArg _ (inv_inv g))⟩)

theorem fundamentalGroupEquiv_imageLoop {e : MilnorJoin G} {g : G} (δ : Path e (g • e)) :
    fundamentalGroupEquiv e
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (imageLoop δ))) =
      QuotientGroup.mk g⁻¹ :=
  loopComponent_eq δ rfl

variable {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  (ρ : Representation k (G ⧸ Subgroup.pathComponentOne G) M)

/-- **The operation of `π₁(BG)` on the local coefficients.** For the system of local coefficients of
a representation `M` of `π₀(G)` an element `q` of `π₁(BG)` operates on the fibre `M` as its image
under the isomorphism `π₁(BG) ≅ π₀(G)`. -/
theorem fibreEval_componentSystem_fundamentalGroup (e : MilnorJoin G)
    (q : FundamentalGroup (MilnorJoin.Base G) (Quotient.mk _ e))
    (φ : fibreFunctions ρ (Quotient.mk _ e : MilnorJoin.Base G)) :
    fibreEval ρ e rfl ((componentSystem ρ).map q.asHom φ) =
      ρ (fundamentalGroupEquiv e q) (fibreEval ρ e rfl φ) := by
  obtain ⟨g, δ, h⟩ := exists_path_smul e q.asHom
  refine ((congrArg (fun q ↦ fibreEval ρ e rfl ((componentSystem ρ).map q φ)) h).trans
    (fibreEval_componentSystem_loop ρ e g δ φ)).trans ?_
  exact congrArg (fun a ↦ ρ a (fibreEval ρ e rfl φ)) (loopComponent_eq δ h).symm

end TopComb.JoinBorel
