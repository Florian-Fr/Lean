module

public import TopComb.EquivariantHomotopy.StableTheories.SetSmash
public import TopComb.EquivariantHomotopy.StableTheory.SpherePinch

/-!
# Maps on `S^V ∧ (S⁺ ∧ X)`

Let `S` be a `G`-set, `X` a pointed `G`-space and `V` a representation. The space `S^V ∧ (S⁺ ∧ X)`
consists of the points `v ∧ s ∧ x`, which are equal to the base point for `v = ∞` and for
`x = x₀`. A pointed map on this space is given by a family of maps `S^V × X → B` for `s ∈ S`
(`SetSuspension.desc`), and similarly for homotopies (`SetSuspension.homotopic_of`).

These statements are used for the transfer maps of T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, II.(9.16), Exercise 5, p. 168.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set unitInterval Topology TauCeti

open scoped OnePoint

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]

namespace SetSuspension

variable (V : Type) [NormedAddCommGroup V] [DistribMulAction G V] {S : Type u} [MulAction G S]
  (X : PointedGSpace.{u} G) {B : PointedGSpace.{u} G}

/-- The point `v ∧ s ∧ x` of `S^V ∧ (S⁺ ∧ X)`. -/
def mk (v : OnePoint V) (s : S) (x : X) : (suspension V).obj (setSmash S X) :=
  Smash.mk v (SetSmash.mk X s x)

variable {X}

theorem mk_infty (s : S) (x : X) :
    mk V X ∞ s x = ((suspension V).obj (setSmash S X)).pt := Smash.mk_left _

theorem mk_pt (v : OnePoint V) (s : S) :
    mk V X v s X.pt = ((suspension V).obj (setSmash S X)).pt :=
  (congrArg (fun z : setSmash S X ↦ (Smash.mk v z : (suspension V).obj (setSmash S X)))
    (SetSmash.mk_pt s)).trans (Smash.mk_right v)

theorem smul_mk (g : G) (v : OnePoint V) (s : S) (x : X) :
    g • mk V X v s x = mk V X (g • v) (g • s) (g • x) := rfl

/-- Continuity of `z ↦ v(z) ∧ s ∧ x(z)`. -/
theorem continuous_mk_comp {Z : Type*} [TopologicalSpace Z] {v : Z → OnePoint V} {x : Z → X}
    (hv : Continuous v) (s : S) (hx : Continuous x) : Continuous fun z ↦ mk V X (v z) s (x z) :=
  Collapse.continuous_mk.comp (hv.prodMk ((SetSmash.continuous_mk s).comp hx))

@[elab_as_elim]
theorem induction {p : (suspension V).obj (setSmash S X) → Prop} (h : ∀ v s x, p (mk V X v s x))
    (hpt : p ((suspension V).obj (setSmash S X)).pt) (z : (suspension V).obj (setSmash S X)) :
    p z := by
  induction z using Smash.mk_induction with
  | h v z =>
    induction z using RelSmash.induction with
    | h s x => exact h v s x
    | hpt =>
      have h1 : (Smash.mk v (setSmash S X).pt : (suspension V).obj (setSmash S X)) =
        ((suspension V).obj (setSmash S X)).pt := Smash.mk_right v
      exact h1.symm ▸ hpt

/-- Two morphisms on `S^V ∧ (S⁺ ∧ X)` which agree on the points `v ∧ s ∧ x` are equal. -/
theorem hom_ext {f₀ f₁ : (suspension V).obj (setSmash S X) ⟶ B}
    (h : ∀ v s x, (map f₀).1 (mk V X v s x) = (map f₁).1 (mk V X v s x)) : f₀ = f₁ :=
  hom_ext_apply fun z ↦ by
    induction z using induction with
    | h v s x => exact h v s x
    | hpt => exact f₀.2.trans f₁.2.symm

/-! ### Maps given by families -/

open Classical in
/-- The function on `S⁺ ∧ X` given by a function `F(s, x)`. -/
def setLift (F : S → X → B) (z : setSmash S X) : B :=
  if h : ∃ p : S × X, SetSmash.mk X p.1 p.2 = z then F h.choose.1 h.choose.2 else B.pt

theorem setLift_mk {F : S → X → B} (hF : ∀ s, F s X.pt = B.pt) (s : S) (x : X) :
    setLift F (SetSmash.mk X s x) = F s x := by
  have h : ∃ p : S × X, SetSmash.mk X p.1 p.2 = SetSmash.mk X s x := ⟨(s, x), rfl⟩
  rw [setLift, dite_eq_left h]
  have h1 := h.choose_spec
  generalize h.choose = q at h1
  by_cases hx : x = X.pt
  · have h2 : SetSmash.mk X q.1 q.2 = (setSmash S X).pt := by
      rw [h1, hx, SetSmash.mk_pt]
    have h3 : q.2 = X.pt := (Collapse.mk_eq_pt_iff.1 h2).resolve_left fun h ↦ h.elim
    rw [h3, hx, hF, hF]
  · have h2 : (s, x) = q := (Collapse.mk_eq_mk_iff
      (E := relSmashSub (GTopPair.ofSpace (DiscreteSet S)) X) (x := (s, x))
        fun h ↦ Or.elim h (fun h ↦ h.elim) hx).1 h1.symm
    rw [← h2]

theorem setLift_pt {F : S → X → B} (hF : ∀ s, F s X.pt = B.pt) :
    setLift F (setSmash S X).pt = B.pt := by
  by_cases h : ∃ p : S × X, SetSmash.mk X p.1 p.2 = (setSmash S X).pt
  · obtain ⟨p, hp⟩ := h
    rw [← hp, setLift_mk hF, (Collapse.mk_eq_pt_iff.1 hp).resolve_left fun h ↦ h.elim, hF]
  · exact dite_eq_right h

/-- The function on `S^V ∧ (S⁺ ∧ X)` given by a function `F(v, s, x)`. -/
def lift (F : OnePoint V → S → X → B) : (suspension V).obj (setSmash S X) → B :=
  (Smash.isCollapse_mk onePoint_smul_infty (setSmash S X).smul_pt).desc
    fun p ↦ setLift (F p.1) p.2

section Lift

variable {V} {F : OnePoint V → S → X → B} (hv : ∀ s x, F ∞ s x = B.pt)
  (hx : ∀ v s, F v s X.pt = B.pt)

include hv hx

omit [NormedAddCommGroup V] [DistribMulAction G V] in
theorem setLift_eq_pt (p : OnePoint V × setSmash S X)
    (hp : p.1 = ∞ ∨ p.2 = (setSmash S X).pt) : setLift (F p.1) p.2 = B.pt := by
  obtain ⟨v, z⟩ := p
  obtain h | h := hp
  · obtain rfl : v = ∞ := h
    induction z using RelSmash.induction with
    | h s x => exact (setLift_mk (hx ∞) s x).trans (hv s x)
    | hpt => exact setLift_pt (hx ∞)
  · obtain rfl : z = (setSmash S X).pt := h
    exact setLift_pt (hx v)

theorem lift_mk (v : OnePoint V) (s : S) (x : X) : lift V F (mk V X v s x) = F v s x :=
  (IsCollapse.desc_apply _ (setLift_eq_pt hv hx) (v, SetSmash.mk X s x)).trans
    (setLift_mk (hx v) s x)

theorem lift_pt : lift V F ((suspension V).obj (setSmash S X)).pt = B.pt :=
  IsCollapse.desc_base _ (setLift_eq_pt hv hx) ⟨(∞, (setSmash S X).pt), Or.inl rfl⟩

end Lift

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem continuous_lift {P : Type*} [TopologicalSpace P] [LocallyCompactSpace P]
    {F : P → OnePoint V → S → X → B} (hv : ∀ t s x, F t ∞ s x = B.pt)
    (hx : ∀ t v s, F t v s X.pt = B.pt)
    (hF : ∀ s, Continuous fun p : (P × OnePoint V) × X ↦ F p.1.1 p.1.2 s p.2) :
    Continuous fun p : P × (suspension V).obj (setSmash S X) ↦ lift V (F p.1) p.2 := by
  refine IsCollapse.continuous_desc (c₀ := fun _ ↦ B.pt)
    (f := fun t (q : OnePoint V × setSmash S X) ↦ setLift (F t q.1) q.2) _
    (fun t ↦ setLift_eq_pt (hv t) (hx t)) ?_
  have h1 : Continuous fun p : (P × OnePoint V) × setSmash S X ↦ setLift (F p.1.1 p.1.2) p.2 := by
    refine RelSmash.continuous_prod_iff.2 ⟨?_, ?_⟩
    · have h2 : Continuous fun q : DiscreteSet S × ((P × OnePoint V) × X) ↦
          F q.2.1.1 q.2.1.2 q.1 q.2.2 := continuous_prod_of_discrete_left.2 hF
      refine (h2.comp (by fun_prop : Continuous fun p : (P × OnePoint V) × (DiscreteSet S × X) ↦
        (p.2.1, (p.1, p.2.2)))).congr fun p ↦ (setLift_mk (hx p.1.1 p.1.2) p.2.1 p.2.2).symm
    · exact continuous_const.congr fun p ↦ (setLift_pt (hx p.1 p.2)).symm
  exact h1.comp (by fun_prop : Continuous fun p : P × (OnePoint V × setSmash S X) ↦
    ((p.1, p.2.1), p.2.2))

/-- **The pointed `G`-map `S^V ∧ (S⁺ ∧ X) → B`**, `v ∧ s ∧ x ↦ F(v, s, x)`. -/
def desc (F : OnePoint V → S → X → B)
    (hF : ∀ s, Continuous fun p : OnePoint V × X ↦ F p.1 s p.2)
    (hG : ∀ (g : G) v s x, F (g • v) (g • s) (g • x) = g • F v s x) (hv : ∀ s x, F ∞ s x = B.pt)
    (hx : ∀ v s, F v s X.pt = B.pt) : (suspension V).obj (setSmash S X) ⟶ B :=
  ⟨⟨⟨lift V F, (continuous_lift V (P := PUnit.{1}) (F := fun _ ↦ F) (fun _ ↦ hv) (fun _ ↦ hx)
      fun s ↦ (hF s).comp (by fun_prop : Continuous fun p : (PUnit.{1} × OnePoint V) × X ↦
        (p.1.2, p.2))).comp (Continuous.prodMk_right PUnit.unit)⟩,
    fun g z ↦ by
      change lift V F (g • z) = g • lift V F z
      induction z using induction with
      | h v s x => rw [smul_mk, lift_mk hv hx, lift_mk hv hx, hG]
      | hpt => rw [((suspension V).obj (setSmash S X)).smul_pt, lift_pt hv hx, B.smul_pt]⟩,
    lift_pt hv hx⟩

theorem desc_mk (F : OnePoint V → S → X → B) (hF hG hv hx) (v : OnePoint V) (s : S) (x : X) :
    (map (desc V F hF hG hv hx)).1 (mk V X v s x) = F v s x := lift_mk hv hx v s x

/-- Homotopies on `S^V ∧ (S⁺ ∧ X)`. -/
theorem homotopic_of {f₀ f₁ : (suspension V).obj (setSmash S X) ⟶ B}
    (F : I → OnePoint V → S → X → B)
    (hF : ∀ s, Continuous fun p : (I × OnePoint V) × X ↦ F p.1.1 p.1.2 s p.2)
    (hG : ∀ t (g : G) v s x, F t (g • v) (g • s) (g • x) = g • F t v s x)
    (hv : ∀ t s x, F t ∞ s x = B.pt) (hx : ∀ t v s, F t v s X.pt = B.pt)
    (h0 : ∀ v s x, F 0 v s x = (map f₀).1 (mk V X v s x))
    (h1 : ∀ v s x, F 1 v s x = (map f₁).1 (mk V X v s x)) : Homotopic f₀ f₁ := by
  refine homotopic_mk (fun p ↦ lift V (F p.1) p.2) (continuous_lift V hv hx hF) (fun z ↦ ?_)
    (fun z ↦ ?_) (fun t g z ↦ ?_) fun t ↦ lift_pt (hv t) (hx t)
  · induction z using induction with
    | h v s x => exact (lift_mk (hv 0) (hx 0) v s x).trans (h0 v s x)
    | hpt => exact (lift_pt (hv 0) (hx 0)).trans f₀.2.symm
  · induction z using induction with
    | h v s x => exact (lift_mk (hv 1) (hx 1) v s x).trans (h1 v s x)
    | hpt => exact (lift_pt (hv 1) (hx 1)).trans f₁.2.symm
  · change lift V (F t) (g • z) = g • lift V (F t) z
    induction z using induction with
    | h v s x => rw [smul_mk, lift_mk (hv t) (hx t), lift_mk (hv t) (hx t), hG]
    | hpt =>
      rw [((suspension V).obj (setSmash S X)).smul_pt, lift_pt (hv t) (hx t), B.smul_pt]

end SetSuspension

end TopComb
