module

public import TopComb.SerreGeneralGroups.SimplexLifts
public import TauCeti.AlgebraicTopology.LocalCoefficient
public import TauCeti.Topology.UnitInterval.Contractible
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Local coefficients on `BG` given by a representation of `π₀(G)`

Let `G` be a topological group, `EG → BG` the orbit map of Milnor's countable join and `M` a
representation of the group of path components `π₀(G) = G / G₀` over a commutative ring `k`. The
equivariant functions from the fibres of `EG → BG` to `M` form a system of local coefficients on
`BG` (`TopComb.JoinBorel.componentSystem`): for a path `δ` of `EG` from `e` to `e'` the transport
along the image of `δ` maps `φ` to the function `φ'` with `φ'(e') = φ(e)`
(`TopComb.JoinBorel.fibreEval_componentSystem_map`).

The evaluation at a point `e` of `EG` identifies the fibre at the image of `e` with `M`
(`TopComb.JoinBorel.fibreEval`). A path in `EG` from `e` to `g e` gives a loop of `BG`; every loop
at the image of `e` arises in this way (`TopComb.JoinBorel.exists_path_smul`), and its operation on
`M` is the one of the component of `g⁻¹` (`TopComb.JoinBorel.fibreEval_componentSystem_loop`). This
is the correspondence of representations of `π₀(G)` and `π₁(BG)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology TauCeti MulAction unitInterval

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G]

omit [TopologicalSpace G] in
theorem eq_one_of_smul_eq_self {g : G} {e : MilnorJoin G} (h : g • e = e) : g = 1 := by
  obtain ⟨i, hi⟩ := e.exists_pos
  have h' := columnLabel_smul (g := g) hi
  rw [h] at h'
  exact (mul_eq_right.1 h'.symm)

variable [IsTopologicalGroup G]

/-- Elements in the same path component have the same class in `π₀(G)`. -/
theorem mk_eq_of_joined {g g' : G} (h : Joined g g') :
    (QuotientGroup.mk g : G ⧸ Subgroup.pathComponentOne G) = QuotientGroup.mk g' := by
  refine QuotientGroup.eq.2 ?_
  obtain ⟨δ⟩ := h
  exact ⟨⟨⟨fun t ↦ g⁻¹ * δ t, by fun_prop⟩, by simp, by simp⟩⟩

variable {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  (ρ : Representation k (G ⧸ Subgroup.pathComponentOne G) M)

/-- The equivariant functions with values in `M` on the fibre of `EG → BG` over `b`. -/
def fibreFunctions (b : MilnorJoin.Base G) :
    Submodule k ({e : MilnorJoin G // (Quotient.mk _ e : MilnorJoin.Base G) = b} → M) where
  carrier := {φ | ∀ (g : G)
    (e e' : {e : MilnorJoin G // (Quotient.mk _ e : MilnorJoin.Base G) = b}),
      e'.1 = g • e.1 → φ e' = ρ (QuotientGroup.mk g) (φ e)}
  add_mem' h h' g e e' he := by
    rw [Pi.add_apply, Pi.add_apply, h g e e' he, h' g e e' he, map_add]
  zero_mem' g e e' _ := (map_zero _).symm
  smul_mem' r _ h g e e' he := by
    rw [Pi.smul_apply, Pi.smul_apply, h g e e' he, map_smul]

/-- The evaluation of the equivariant functions on the fibre over `b` at a point `e`. -/
def fibreEvalHom {b : MilnorJoin.Base G} (e : MilnorJoin G) (h : Quotient.mk _ e = b) :
    fibreFunctions ρ b →ₗ[k] M :=
  LinearMap.proj (⟨e, h⟩ : {e : MilnorJoin G // (Quotient.mk _ e : MilnorJoin.Base G) = b}) ∘ₗ
    (fibreFunctions ρ b).subtype

theorem bijective_fibreEvalHom {b : MilnorJoin.Base G} (e : MilnorJoin G)
    (h : Quotient.mk _ e = b) : Function.Bijective (fibreEvalHom ρ e h) := by
  have h₀ (e' : {e : MilnorJoin G // (Quotient.mk _ e : MilnorJoin.Base G) = b}) :
      ∃ g : G, e'.1 = g • e := by
    obtain ⟨g, hg⟩ : ∃ g : G, g • e = e'.1 :=
      Quotient.exact (s := orbitRel G (MilnorJoin G)) (e'.2.trans h.symm)
    exact ⟨g, hg.symm⟩
  refine ⟨fun φ ψ hφ ↦ Subtype.ext (funext fun e' ↦ ?_), fun m ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h₀ e'
    rw [φ.2 g ⟨e, h⟩ e' hg, ψ.2 g ⟨e, h⟩ e' hg]
    exact congrArg _ hφ
  · choose γ hγ using h₀
    refine ⟨⟨fun e' ↦ ρ (QuotientGroup.mk (γ e')) m, fun g e₁ e₂ h₁₂ ↦ ?_⟩, ?_⟩
    · have h₁ : γ e₂ = g * γ e₁ := by
        refine inv_mul_eq_one.1 (inv_eq_one.1 (eq_one_of_smul_eq_self (e := e) ?_))
        rw [mul_inv_rev, inv_inv, mul_smul, ← hγ, h₁₂, hγ e₁, inv_smul_eq_iff, ← mul_smul]
      change ρ (QuotientGroup.mk (γ e₂)) m = ρ (QuotientGroup.mk g) (ρ (QuotientGroup.mk (γ e₁)) m)
      rw [h₁, QuotientGroup.mk_mul, map_mul]
      rfl
    · have h₁ : γ ⟨e, h⟩ = 1 := eq_one_of_smul_eq_self (hγ ⟨e, h⟩).symm
      change ρ (QuotientGroup.mk (γ ⟨e, h⟩)) m = m
      rw [h₁, QuotientGroup.mk_one, map_one]
      rfl

/-- **The evaluation at a point** `e` of `EG` identifies the equivariant functions on the fibre
through `e` with `M`. -/
def fibreEval {b : MilnorJoin.Base G} (e : MilnorJoin G) (h : Quotient.mk _ e = b) :
    fibreFunctions ρ b ≃ₗ[k] M :=
  LinearEquiv.ofBijective _ (bijective_fibreEvalHom ρ e h)

theorem fibreEval_apply {b : MilnorJoin.Base G} (e : MilnorJoin G) (h : Quotient.mk _ e = b)
    (φ : fibreFunctions ρ b) : fibreEval ρ e h φ = φ.1 ⟨e, h⟩ := rfl

theorem fibreEval_smul {b : MilnorJoin.Base G} (e e' : MilnorJoin G) (h : Quotient.mk _ e = b)
    (h' : Quotient.mk _ e' = b) {g : G} (hg : e' = g • e) (φ : fibreFunctions ρ b) :
    fibreEval ρ e' h' φ = ρ (QuotientGroup.mk g) (fibreEval ρ e h φ) :=
  φ.2 g ⟨e, h⟩ ⟨e', h'⟩ hg

/-! ### Transport -/

/-- Two maps of a path connected space to `EG` over the same map to `BG` differ pointwise by
elements of one component of `G`. -/
theorem exists_component {K : Type} [TopologicalSpace K] [PathConnectedSpace K]
    (c c' : C(K, MilnorJoin G))
    (h : ∀ t, (Quotient.mk _ (c t) : MilnorJoin.Base G) = Quotient.mk _ (c' t)) (t₀ : K) {g₀ : G}
    (h₀ : c' t₀ = g₀ • c t₀) (t : K) : ∃ g : G, c' t = g • c t ∧
      (QuotientGroup.mk g : G ⧸ Subgroup.pathComponentOne G) = QuotientGroup.mk g₀ := by
  obtain ⟨γ, hγ⟩ := exists_continuous_smul_eq c c' h
  refine ⟨γ t, (hγ t).symm, mk_eq_of_joined ?_⟩
  have h₁ : γ t₀ = g₀ := by
    refine (inv_mul_eq_one.1 (eq_one_of_smul_eq_self (e := c t₀) ?_)).symm
    rw [mul_smul, hγ, h₀, inv_smul_smul]
  rw [← h₁]
  exact (PathConnectedSpace.joined t t₀).map γ.continuous

/-- The transport for two lifts of the same path agree. -/
theorem fibreEval_eq_of_lifts {K : Type} [TopologicalSpace K] [PathConnectedSpace K]
    (c c' : C(K, MilnorJoin G))
    (h : ∀ t, (Quotient.mk _ (c t) : MilnorJoin.Base G) = Quotient.mk _ (c' t)) {s t : K}
    {b b' : MilnorJoin.Base G} (hs : Quotient.mk _ (c s) = b) (ht : Quotient.mk _ (c t) = b')
    (φ : fibreFunctions ρ b) (φ' : fibreFunctions ρ b')
    (hφ : fibreEval ρ (c t) ht φ' = fibreEval ρ (c s) hs φ) :
    fibreEval ρ (c' t) ((h t).symm.trans ht) φ' = fibreEval ρ (c' s) ((h s).symm.trans hs) φ := by
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, c' s = g₀ • c s := by
    obtain ⟨g, hg⟩ : ∃ g : G, g • c s = c' s :=
      Quotient.exact (s := orbitRel G (MilnorJoin G)) (h s).symm
    exact ⟨g, hg.symm⟩
  obtain ⟨g, hg, hg'⟩ := exists_component c c' h s hg₀ t
  rw [fibreEval_smul ρ _ _ ht _ hg, fibreEval_smul ρ _ _ hs _ hg₀, hφ, hg']

/-- The values at two points of a fibre that are joined by a path in the fibre agree. -/
theorem fibreEval_eq_of_const (c : C(I, MilnorJoin G)) {b : MilnorJoin.Base G}
    (h : ∀ t, Quotient.mk _ (c t) = b) (φ : fibreFunctions ρ b) :
    fibreEval ρ (c 1) (h 1) φ = fibreEval ρ (c 0) (h 0) φ :=
  fibreEval_eq_of_lifts ρ (.const I (c 0)) c (fun t ↦ (h 0).trans (h t).symm) (s := 0) (t := 1)
    (h 0) (h 0) φ φ rfl

/-- The transport for lifts of homotopic paths agree. -/
theorem fibreEval_eq_of_homotopic {b b' : MilnorJoin.Base G} {γ γ' : Path b b'}
    (hγ : γ.Homotopic γ') (c c' : C(I, MilnorJoin G)) (h : ∀ t, Quotient.mk _ (c t) = γ t)
    (h' : ∀ t, Quotient.mk _ (c' t) = γ' t) (φ : fibreFunctions ρ b) (φ' : fibreFunctions ρ b')
    (hφ : fibreEval ρ (c 1) ((h 1).trans γ.target) φ' =
      fibreEval ρ (c 0) ((h 0).trans γ.source) φ) :
    fibreEval ρ (c' 1) ((h' 1).trans γ'.target) φ' =
      fibreEval ρ (c' 0) ((h' 0).trans γ'.source) φ := by
  obtain ⟨H⟩ := hγ
  obtain ⟨C, hC⟩ := exists_lift (K := I × I) (G := G) H.toContinuousMap
  have h₀ (t : I) : Quotient.mk _ (C (0, t)) = γ t := (hC (0, t)).trans (H.apply_zero t)
  have h₁ (t : I) : Quotient.mk _ (C (1, t)) = γ' t := (hC (1, t)).trans (H.apply_one t)
  have hs (s : I) : Quotient.mk _ (C (s, 0)) = b := (hC (s, 0)).trans (H.source s)
  have ht (s : I) : Quotient.mk _ (C (s, 1)) = b' := (hC (s, 1)).trans (H.target s)
  let r (s : I) : C(I, MilnorJoin G) := C.comp ⟨fun t ↦ (s, t), by fun_prop⟩
  let l (t : I) : C(I, MilnorJoin G) := C.comp ⟨fun s ↦ (s, t), by fun_prop⟩
  have e₀ := fibreEval_eq_of_lifts ρ c (r 0) (fun t ↦ (h t).trans (h₀ t).symm) (s := 0) (t := 1)
    ((h 0).trans γ.source) ((h 1).trans γ.target) φ φ' hφ
  have e₁ := fibreEval_eq_of_const ρ (l 0) hs φ
  have e₂ := fibreEval_eq_of_const ρ (l 1) ht φ'
  exact fibreEval_eq_of_lifts ρ (r 1) c' (fun t ↦ (h₁ t).trans (h' t).symm) (s := 0) (t := 1)
    (hs 1) (ht 1) φ φ' (e₂.trans (e₀.trans e₁.symm))

/-- The transport of the equivariant functions along a path class of `BG`. -/
theorem exists_transport {x y : FundamentalGroupoid (MilnorJoin.Base G)} (q : x ⟶ y) :
    ∃ T : fibreFunctions ρ x.as →ₗ[k] fibreFunctions ρ y.as,
      ∀ (γ : Path x.as y.as), q = Path.Homotopic.Quotient.mk γ → ∀ (c : C(I, MilnorJoin G))
        (h : ∀ t, Quotient.mk _ (c t) = γ t) (φ : fibreFunctions ρ x.as),
          fibreEval ρ (c 1) ((h 1).trans γ.target) (T φ) =
            fibreEval ρ (c 0) ((h 0).trans γ.source) φ := by
  obtain ⟨γ₀, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  obtain ⟨c₀, h₀⟩ := exists_lift (K := I) (G := G) γ₀.toContinuousMap
  refine ⟨(fibreEval ρ (c₀ 1) ((h₀ 1).trans γ₀.target)).symm.toLinearMap ∘ₗ
    (fibreEval ρ (c₀ 0) ((h₀ 0).trans γ₀.source)).toLinearMap, fun γ hγ c h φ ↦ ?_⟩
  exact fibreEval_eq_of_homotopic ρ (Path.Homotopic.Quotient.exact hγ) c₀ c h₀ h φ _
    (LinearEquiv.apply_symm_apply _ _)

/-- The transport of the equivariant functions along a path class of `BG`. -/
def fibreTransport {x y : FundamentalGroupoid (MilnorJoin.Base G)} (q : x ⟶ y) :
    fibreFunctions ρ x.as →ₗ[k] fibreFunctions ρ y.as :=
  (exists_transport ρ q).choose

theorem fibreEval_fibreTransport {x y : FundamentalGroupoid (MilnorJoin.Base G)} (q : x ⟶ y)
    (γ : Path x.as y.as) (hq : q = Path.Homotopic.Quotient.mk γ) (c : C(I, MilnorJoin G))
    (h : ∀ t, Quotient.mk _ (c t) = γ t) (φ : fibreFunctions ρ x.as) :
    fibreEval ρ (c 1) ((h 1).trans γ.target) (fibreTransport ρ q φ) =
      fibreEval ρ (c 0) ((h 0).trans γ.source) φ :=
  (exists_transport ρ q).choose_spec γ hq c h φ

/-- Every path of `BG` has a lift with a given initial point. -/
theorem exists_lift_path {b b' : MilnorJoin.Base G} (γ : Path b b') (e : MilnorJoin G)
    (he : Quotient.mk _ e = b) :
    ∃ c : C(I, MilnorJoin G), c 0 = e ∧ ∀ t, Quotient.mk _ (c t) = γ t := by
  obtain ⟨c, hc⟩ := exists_lift (K := I) (G := G) γ.toContinuousMap
  obtain ⟨g, hg⟩ : ∃ g : G, g • c 0 = e :=
    Quotient.exact (s := orbitRel G (MilnorJoin G)) (he.trans ((hc 0).trans γ.source).symm)
  refine ⟨⟨fun t ↦ g • c t, by fun_prop⟩, hg, fun t ↦ Eq.trans ?_ (hc t)⟩
  exact Quotient.sound (s := orbitRel G (MilnorJoin G)) ⟨g, rfl⟩

/-- **The system of local coefficients on `BG`** given by a representation `M` of `π₀(G)`: the
equivariant functions with values in `M` on the fibres of `EG → BG`. -/
def componentSystem : LocalCoefficientSystem.{0, 0, 0} k (TopCat.of (MilnorJoin.Base G)) where
  obj x := ModuleCat.of k (fibreFunctions ρ x.as)
  map q := ModuleCat.ofHom (fibreTransport ρ q)
  map_id x := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
    obtain ⟨e, he⟩ := Quotient.exists_rep x.as
    refine (fibreEval ρ e he).injective ?_
    exact fibreEval_fibreTransport ρ (𝟙 x) (Path.refl x.as) rfl (.const I e) (fun _ ↦ he) φ
  map_comp {x y z} q q' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    obtain ⟨γ', rfl⟩ := Path.Homotopic.Quotient.mk_surjective q'
    obtain ⟨e, he⟩ := Quotient.exists_rep x.as
    obtain ⟨c, hc₀, hc⟩ := exists_lift_path γ e he
    obtain ⟨c', hc₀', hc'⟩ := exists_lift_path γ' (c 1) ((hc 1).trans γ.target)
    let δ : Path (c 0) (c 1) := ⟨c, rfl, rfl⟩
    let δ' : Path (c 1) (c' 1) := ⟨c', hc₀', rfl⟩
    have h (t : I) : Quotient.mk _ ((δ.trans δ') t) = (γ.trans γ') t := by
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact hc _
      · exact hc' _
    refine (fibreEval ρ (c' 1) ((hc' 1).trans γ'.target)).injective ?_
    have h₁ := fibreEval_fibreTransport ρ (Path.Homotopic.Quotient.mk (γ.trans γ') : x ⟶ z)
      (γ.trans γ') rfl (δ.trans δ').toContinuousMap h φ
    have h₂ := fibreEval_fibreTransport ρ (Path.Homotopic.Quotient.mk γ : x ⟶ y) γ rfl c hc φ
    have h₃ := fibreEval_fibreTransport ρ (Path.Homotopic.Quotient.mk γ' : y ⟶ z) γ' rfl c' hc'
      (fibreTransport ρ (Path.Homotopic.Quotient.mk γ : x ⟶ y) φ)
    have e₁ : (δ.trans δ').toContinuousMap 1 = c' 1 := (δ.trans δ').target
    have e₀ : (δ.trans δ').toContinuousMap 0 = c 0 := (δ.trans δ').source
    simp only [fibreEval_apply, e₁, e₀, hc₀'] at h₁ h₂ h₃ ⊢
    exact h₁.trans (h₂.symm.trans h₃.symm)

theorem componentSystem_map_apply {x y : FundamentalGroupoid (MilnorJoin.Base G)} (q : x ⟶ y)
    (φ : fibreFunctions ρ x.as) : (componentSystem ρ).map q φ = fibreTransport ρ q φ := rfl

/-- **Transport along the image of a path of `EG`.** For a path class `δ` of `EG` from `e` to `e'`
the transport along its image in `BG` does not change the value: `φ'(e') = φ(e)`. -/
theorem fibreEval_componentSystem_map {e e' : FundamentalGroupoid (MilnorJoin G)} (δ : e ⟶ e')
    (φ : fibreFunctions ρ (Quotient.mk _ e.as)) :
    fibreEval ρ e'.as rfl ((componentSystem ρ).map ((FundamentalGroupoid.map
        (⟨Quotient.mk _, continuous_quotient_mk'⟩ : C(MilnorJoin G, MilnorJoin.Base G))).map δ) φ) =
      fibreEval ρ e.as rfl φ := by
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
  have h := fibreEval_fibreTransport ρ
    (x := (FundamentalGroupoid.map
        (⟨Quotient.mk _, continuous_quotient_mk'⟩ : C(MilnorJoin G, MilnorJoin.Base G))).obj e)
    (y := (FundamentalGroupoid.map
        (⟨Quotient.mk _, continuous_quotient_mk'⟩ : C(MilnorJoin G, MilnorJoin.Base G))).obj e')
    (Path.Homotopic.Quotient.mk (δ.map continuous_quotient_mk')) (δ.map continuous_quotient_mk')
      rfl δ.toContinuousMap (fun _ ↦ rfl) φ
  have e₁ : δ.toContinuousMap 1 = e'.as := δ.target
  have e₀ : δ.toContinuousMap 0 = e.as := δ.source
  simp only [fibreEval_apply, e₁, e₀] at h ⊢
  exact h

/-! ### The operation of the fundamental group -/

/-- **`π₀(G)` and `π₁(BG)`.** Every loop of `BG` at the image of `e` is homotopic to the image of a
path of `EG` from `e` to `g e` for an element `g` of `G`. -/
theorem exists_path_smul (e : MilnorJoin G)
    (q : FundamentalGroupoid.mk (Quotient.mk _ e : MilnorJoin.Base G) ⟶
      FundamentalGroupoid.mk (Quotient.mk _ e)) :
    ∃ (g : G) (δ : Path e (g • e)), q = Path.Homotopic.Quotient.mk
      ((δ.map continuous_quotient_mk').cast rfl
        (Quotient.sound (s := orbitRel G (MilnorJoin G)) ⟨g, rfl⟩).symm) := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  obtain ⟨c, hc₀, hc⟩ := exists_lift_path γ e rfl
  obtain ⟨g, hg⟩ : ∃ g : G, g • e = c 1 :=
    Quotient.exact (s := orbitRel G (MilnorJoin G)) ((hc 1).trans γ.target)
  exact ⟨g, ⟨c, hc₀, hg.symm⟩, congrArg _ (Path.ext (funext fun t ↦ (hc t).symm))⟩

/-- **The operation of a loop of `BG`** on the fibre `M` of the system of local coefficients: the
image of a path of `EG` from `e` to `g e` operates as the component of `g⁻¹`. -/
theorem fibreEval_componentSystem_loop (e : MilnorJoin G) (g : G) (δ : Path e (g • e))
    (φ : fibreFunctions ρ (Quotient.mk _ e : MilnorJoin.Base G)) :
    fibreEval ρ e rfl ((componentSystem ρ).map
        (X := FundamentalGroupoid.mk (Quotient.mk _ e : MilnorJoin.Base G))
        (Y := FundamentalGroupoid.mk (Quotient.mk _ e : MilnorJoin.Base G))
        (Path.Homotopic.Quotient.mk ((δ.map continuous_quotient_mk').cast rfl
          (Quotient.sound (s := orbitRel G (MilnorJoin G)) ⟨g, rfl⟩).symm)) φ) =
      ρ (QuotientGroup.mk g⁻¹) (fibreEval ρ e rfl φ) := by
  have h' : (Quotient.mk _ (g • e) : MilnorJoin.Base G) = Quotient.mk _ e :=
    Quotient.sound (s := orbitRel G (MilnorJoin G)) ⟨g, rfl⟩
  let γ : Path (Quotient.mk _ e : MilnorJoin.Base G) (Quotient.mk _ e) :=
    (δ.map continuous_quotient_mk').cast rfl h'.symm
  have h := fibreEval_fibreTransport ρ
    (x := FundamentalGroupoid.mk (Quotient.mk _ e : MilnorJoin.Base G))
    (y := FundamentalGroupoid.mk (Quotient.mk _ e : MilnorJoin.Base G))
    (Path.Homotopic.Quotient.mk γ) γ rfl δ.toContinuousMap (fun _ ↦ rfl) φ
  have e₁ : δ.toContinuousMap 1 = g • e := δ.target
  have e₀ : δ.toContinuousMap 0 = e := δ.source
  refine (fibreEval_smul ρ (g • e) e h' rfl (inv_smul_smul g e).symm _).trans (congrArg _ ?_)
  simp only [fibreEval_apply, e₁, e₀] at h ⊢
  exact h

/-! ### Homomorphisms of representations -/

variable {M' : Type} [AddCommGroup M'] [Module k M']
  {ρ} {ρ' : Representation k (G ⧸ Subgroup.pathComponentOne G) M'} (η : M →ₗ[k] M')
  (hη : ∀ a m, η (ρ a m) = ρ' a (η m))

/-- The composition of the equivariant functions with a homomorphism of representations. -/
def fibreFunctionsMap (b : MilnorJoin.Base G) : fibreFunctions ρ b →ₗ[k] fibreFunctions ρ' b :=
  (η.compLeft _ ∘ₗ (fibreFunctions ρ b).subtype).codRestrict _ fun φ g e e' he ↦
    (congrArg η (φ.2 g e e' he)).trans (hη _ _)

theorem fibreEval_fibreFunctionsMap {b : MilnorJoin.Base G} (e : MilnorJoin G)
    (h : Quotient.mk _ e = b) (φ : fibreFunctions ρ b) :
    fibreEval ρ' e h (fibreFunctionsMap η hη b φ) = η (fibreEval ρ e h φ) := rfl

/-- The homomorphism of systems of local coefficients on `BG` given by a homomorphism of
representations of `π₀(G)`. -/
def componentSystemMap : componentSystem ρ ⟶ componentSystem ρ' where
  app x := ModuleCat.ofHom (fibreFunctionsMap η hη x.as)
  naturality x y q := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (φ : fibreFunctions ρ x.as) ↦ ?_)
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    obtain ⟨c, hc⟩ := exists_lift (K := I) (G := G) γ.toContinuousMap
    refine (fibreEval ρ' (c 1) ((hc 1).trans γ.target)).injective ?_
    refine (congrArg η (fibreEval_fibreTransport ρ _ γ rfl c hc φ)).trans ?_
    exact (fibreEval_fibreTransport ρ' _ γ rfl c hc (fibreFunctionsMap η hη x.as φ)).symm

theorem componentSystemMap_app_apply (x : FundamentalGroupoid (MilnorJoin.Base G))
    (φ : fibreFunctions ρ x.as) :
    (componentSystemMap η hη).app x φ = fibreFunctionsMap η hη x.as φ := rfl

end TopComb.JoinBorel
