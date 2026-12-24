module

public import TopComb.Mackey.StableOrbits.DiscreteBundles
public import TopComb.Mackey.StableOrbits.GlobalRepresentations

/-!
# The bundles associated with bisets and the transfer

Let `G` and `H` be finite groups, let `E` be a finite `(G, H)`-set with free right action of `H` and
let `V` be a representation of `H`. Then `E ×_H V → E/H` is a `G`-vector bundle over the finite
discrete `G`-space `E/H`, `TopComb.BisetSections.assocBundle`. Its points are the classes `[e, v]`,
with `[e h⁻¹, h v] = [e, v]` (`assocPoint`, `assocPoint_eq_iff`, `surjective_assocPoint`). The
homomorphism `R(H) → R(G)` of `E` is the composite

`R(H) → K_G(E/H) → R(G)`, `[V] ↦ [E ×_H V] ↦ [Γ(E ×_H V)]`

of the homomorphism `assocHom` and the transfer of `E/H → Point`
(`TopComb.BisetSections.pointTransfer_assocHom`); see T. tom Dieck, *Transformation Groups*, de
Gruyter, 1987, IV.(8.14), Exercise 7, p. 279.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits MulAction TauCeti

namespace TopComb.BisetSections

open GlobalMackey LinearBundle

section Base

variable (G H : Type) [Group G] [Group H] (E : Type) [MulAction (G × H) E]

/-- The relation of being in the same orbit of `H` on a `(G, H)`-set. -/
def rightSetoid : Setoid E where
  r e e' := ∃ h : H, e' = ((1 : G), h) • e
  iseqv :=
    { refl := fun e ↦ ⟨1, (one_smul (G × H) e).symm⟩
      symm := fun {e e'} ⟨h, hh⟩ ↦ ⟨h⁻¹, by
        rw [hh, smul_smul, Prod.mk_mul_mk, one_mul, inv_mul_cancel]
        exact (one_smul (G × H) e).symm⟩
      trans := fun {_ _ _} ⟨h, hh⟩ ⟨h', hh'⟩ ↦ ⟨h' * h, by
        rw [hh', hh, smul_smul, Prod.mk_mul_mk, one_mul]⟩ }

/-- The set `E/H` of a `(G, H)`-set `E`. -/
def RightQuotient : Type := Quotient (rightSetoid G H E)

instance [Finite E] : Finite (RightQuotient G H E) := Quotient.finite _

/-- `E/H` is a discrete space. -/
instance : TopologicalSpace (RightQuotient G H E) := ⊥

instance : DiscreteTopology (RightQuotient G H E) := ⟨rfl⟩

variable {E} in
/-- The projection `E → E/H`. -/
def rightMk (e : E) : RightQuotient G H E := Quotient.mk (rightSetoid G H E) e

variable {G H E}

theorem rightMk_eq_iff {e e' : E} :
    rightMk G H e = rightMk G H e' ↔ ∃ h : H, e' = ((1 : G), h) • e :=
  Quotient.eq (r := rightSetoid G H E)

theorem rightMk_smul (h : H) (e : E) : rightMk G H (((1 : G), h) • e) = rightMk G H e :=
  (rightMk_eq_iff.2 ⟨h, rfl⟩).symm

/-- `G` acts on `E/H`. -/
instance : MulAction G (RightQuotient G H E) where
  smul g := Quotient.map (fun e ↦ (g, (1 : H)) • e) fun e _ ⟨h, hh⟩ ↦
    ⟨h, (congrArg _ hh).trans (smul_comm_biset E g h e)⟩
  one_smul b := by
    induction b using Quotient.ind with
    | _ e => exact congrArg (rightMk G H) (one_smul (G × H) e)
  mul_smul g g' b := by
    induction b using Quotient.ind with
    | _ e =>
      refine congrArg (rightMk G H) (Eq.trans ?_ (mul_smul (g, (1 : H)) (g', 1) e))
      rw [Prod.mk_mul_mk, one_mul]

theorem smul_rightMk (g : G) (e : E) :
    g • rightMk G H e = rightMk G H ((g, (1 : H)) • e) := rfl

instance [TopologicalSpace G] [DiscreteTopology G] : ContinuousSMul G (RightQuotient G H E) :=
  ⟨continuous_of_discreteTopology⟩

end Base

section Bundle

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {G H : Type} [Group G]
  [Group H] (E : Type) [MulAction (G × H) E] {V W : Type} [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] (ρ : Representation 𝕜 H V) (σ : Representation 𝕜 H W)

/-- The fibre of `E ×_H V` over a point `b` of `E/H`: the sections which vanish outside the orbit
`b`. The class `[e, v]` corresponds to the section with the value `v` at `e`, see `assocPoint`. -/
def assocFiber (b : RightQuotient G H E) : Submodule 𝕜 (sections (G := G) E ρ) where
  carrier := {f | ∀ e, rightMk G H e ≠ b → f.1 e = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hf' e he := (congrArg₂ (· + ·) (hf e he) (hf' e he)).trans (add_zero 0)
  smul_mem' c _ hf e he := (congrArg (c • ·) (hf e he)).trans (smul_zero c)

/-- The total space of `E ×_H V`. -/
abbrev AssocTotal : Type := TotalSpace Unit fun b : RightQuotient G H E ↦ assocFiber E ρ b

variable {E ρ}

theorem AssocTotal.ext {p q : AssocTotal (G := G) E ρ} (h : p.proj = q.proj)
    (h' : p.2.1 = q.2.1) : p = q := by
  obtain ⟨b, f⟩ := p
  obtain ⟨b', f'⟩ := q
  obtain rfl : b = b' := h
  exact congrArg (TotalSpace.mk b) (Subtype.ext h')

open scoped Classical in
/-- The restriction of a section to an orbit `b ∈ E/H`. -/
def restrictOrbit (b : RightQuotient G H E) : sections (G := G) E ρ →ₗ[𝕜] assocFiber E ρ b where
  toFun f := ⟨⟨fun e ↦ if rightMk G H e = b then f.1 e else 0, fun h e ↦ by
    have h1 : (rightMk G H (((1 : G), h) • e) = b) = (rightMk G H e = b) := by rw [rightMk_smul]
    change (if rightMk G H (((1 : G), h) • e) = b then f.1 (((1 : G), h) • e) else 0) =
      ρ h (if rightMk G H e = b then f.1 e else 0)
    rw [h1, apply_ite (ρ h), map_zero, f.2 h e]⟩, fun e he ↦ ite_eq_right he⟩
  map_add' f f' := Subtype.ext <| Subtype.ext <| funext fun e ↦ by
    change (if rightMk G H e = b then f.1 e + f'.1 e else 0) =
      (if rightMk G H e = b then f.1 e else 0) + if rightMk G H e = b then f'.1 e else 0
    split_ifs
    · rfl
    · exact (add_zero 0).symm
  map_smul' c f := Subtype.ext <| Subtype.ext <| funext fun e ↦ by
    change (if rightMk G H e = b then c • f.1 e else 0) = c • if rightMk G H e = b then f.1 e else 0
    split_ifs
    · rfl
    · exact (smul_zero c).symm

theorem restrictOrbit_apply (f : sections (G := G) E ρ) {b : RightQuotient G H E} {e : E}
    (h : rightMk G H e = b) : (restrictOrbit b f).1.1 e = f.1 e := ite_eq_left h

/-- An element of the fibre over the class of `e` is determined by its value at `e`. -/
theorem assocFiber_ext {b : RightQuotient G H E} {f f' : assocFiber E ρ b} {e : E}
    (h : rightMk G H e = b) (hf : f.1.1 e = f'.1.1 e) : f = f' := by
  refine Subtype.ext <| Subtype.ext <| funext fun e' ↦ ?_
  by_cases h' : rightMk G H e' = b
  · obtain ⟨l, rfl⟩ := rightMk_eq_iff.1 (h.trans h'.symm)
    rw [f.1.2 l e, f'.1.2 l e, hf]
  · rw [f.2 e' h', f'.2 e' h']

theorem sectionsRep_mem_assocFiber (g : G) {b : RightQuotient G H E}
    {f : sections (G := G) E ρ} (hf : f ∈ assocFiber E ρ b) :
    sectionsRep E ρ g f ∈ assocFiber E ρ (g • b) := fun e he ↦
  hf _ fun h ↦ he (by
    rw [← h, smul_rightMk, smul_smul, Prod.mk_mul_mk, mul_inv_cancel, one_mul]
    exact congrArg (rightMk G H) (one_smul (G × H) e).symm)

variable (E ρ) in
/-- The action of `G` on `E ×_H V`. -/
@[implicit_reducible]
def assocAction : MulAction G (AssocTotal (G := G) E ρ) where
  smul g p := ⟨g • p.proj, ⟨sectionsRep E ρ g p.2.1, sectionsRep_mem_assocFiber g p.2.2⟩⟩
  one_smul p := AssocTotal.ext (one_smul G p.proj) (by
    change sectionsRep E ρ 1 p.2.1 = p.2.1
    rw [map_one]
    rfl)
  mul_smul g g' p := AssocTotal.ext (mul_smul g g' p.proj) (by
    change sectionsRep E ρ (g * g') p.2.1 = sectionsRep E ρ g (sectionsRep E ρ g' p.2.1)
    rw [map_mul]
    rfl)

variable [CompleteSpace 𝕜] [TopologicalSpace G] [DiscreteTopology G] [Finite E]
  [Module.Finite 𝕜 V] [Module.Finite 𝕜 W]

variable (E ρ) in
/-- **The** `G`-**vector bundle** `E ×_H V → E/H`. -/
def assocBundle : EquivariantVectorBundle.{0, 0, 0, 0} 𝕜 G (RightQuotient G H E) :=
  .ofFibers 𝕜 (fun b ↦ assocFiber E ρ b) (assocAction E ρ) fun g b ↦
    ⟨((sectionsRep E ρ g).comp (assocFiber E ρ b).subtype).codRestrict (assocFiber E ρ (g • b))
      fun f ↦ sectionsRep_mem_assocFiber g f.2, fun _ ↦ rfl⟩

theorem assocBundle_smul (g : G) (p : (assocBundle (G := G) E ρ).Total) :
    (g • p : (assocBundle (G := G) E ρ).Total) =
      ⟨g • p.proj, ⟨sectionsRep E ρ g p.2.1, sectionsRep_mem_assocFiber g p.2.2⟩⟩ := rfl

omit [CompleteSpace 𝕜] [TopologicalSpace G] [DiscreteTopology G] [Finite E] [Module.Finite 𝕜 V] in
/-- The value at `e` of a section over the class of `e`. -/
theorem assocFiber_val_smul (s : ∀ b : RightQuotient G H E, assocFiber E ρ b) (h : H) (e : E) :
    (s (rightMk G H (((1 : G), h) • e))).1.1 (((1 : G), h) • e) =
      ρ h ((s (rightMk G H e)).1.1 e) :=
  (congrArg (fun b ↦ (s b).1.1 (((1 : G), h) • e)) (rightMk_smul h e)).trans
    ((s (rightMk G H e)).1.2 h e)

/-- **The sections of** `E ×_H V` are the maps `f : E → V` with `f(e h⁻¹) = h f(e)`. -/
def assocSections : (∀ b, (assocBundle (G := G) E ρ).Fiber b) ≃ₗ[𝕜] sections (G := G) E ρ where
  toFun s := ⟨fun e ↦ (s (rightMk G H e)).1.1 e, fun h e ↦ assocFiber_val_smul s h e⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f b := restrictOrbit b f
  left_inv s := funext fun b ↦ by
    obtain ⟨e, rfl⟩ : ∃ e, rightMk G H e = b := Quotient.exists_rep b
    exact assocFiber_ext rfl (restrictOrbit_apply _ rfl)
  right_inv f := Subtype.ext <| funext fun e ↦ restrictOrbit_apply f rfl

theorem assocSections_rep (g : G) (s : ∀ b, (assocBundle (G := G) E ρ).Fiber b) :
    assocSections ((assocBundle (G := G) E ρ).sectionRep g s) =
      sectionsRep E ρ g (assocSections s) :=
  Subtype.ext <| funext fun e ↦ congrArg (fun p : AssocTotal (G := G) E ρ ↦ p.2.1.1 e)
    ((assocBundle (G := G) E ρ).mk_sectionRep g s (rightMk G H e))

end Bundle

/-! ### The points `[e, v]` -/

section Points

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {G H : Type} [Group G]
  [Group H] {E : Type} [MulAction (G × H) E] {V : Type} [AddCommGroup V] [Module 𝕜 V]
  (ρ : Representation 𝕜 H V) (hE : RightFree G H E)

theorem eq_of_smul_eq_smul (hE : RightFree G H E) {h h' : H} {e : E}
    (hh : ((1 : G), h) • e = ((1 : G), h') • e) : h = h' := by
  have h1 : ((1 : G), h'⁻¹ * h) • e = e := by
    rw [← one_mul (1 : G), ← Prod.mk_mul_mk, mul_smul, hh, smul_smul, Prod.mk_mul_mk, one_mul,
      inv_mul_cancel]
    exact one_smul (G × H) e
  exact (inv_mul_eq_one.1 (hE _ e h1)).symm

open scoped Classical in
/-- The map `E → V` with the value `h v` at `e h⁻¹` and the value `0` outside the orbit of `e`. -/
def pointValue (G : Type) [Group G] [MulAction (G × H) E] (e : E) (v : V) (e' : E) : V :=
  if h : ∃ h : H, e' = ((1 : G), h) • e then ρ h.choose v else 0

include hE in
theorem pointValue_smul (e : E) (v : V) (h : H) :
    pointValue ρ G e v (((1 : G), h) • e) = ρ h v := by
  have h1 : ∃ l : H, ((1 : G), h) • e = ((1 : G), l) • e := ⟨h, rfl⟩
  rw [pointValue, dite_eq_left h1, ← eq_of_smul_eq_smul hE h1.choose_spec]

theorem pointValue_eq_zero (e : E) (v : V) {e' : E} (h : rightMk G H e' ≠ rightMk G H e) :
    pointValue ρ G e v e' = 0 := dite_eq_right fun h' ↦ h (rightMk_eq_iff.2 h').symm

/-- **The point** `[e, v]` **of** `E ×_H V`, for a free right action of `H` on `E`. -/
def assocPoint (e : E) (v : V) : AssocTotal (G := G) E ρ :=
  ⟨rightMk G H e, ⟨⟨pointValue ρ G e v, fun h e' ↦ by
    by_cases h' : rightMk G H e' = rightMk G H e
    · obtain ⟨l, rfl⟩ := rightMk_eq_iff.1 h'.symm
      rw [smul_smul, Prod.mk_mul_mk, one_mul, pointValue_smul ρ hE, pointValue_smul ρ hE, map_mul,
        mul_apply_eq_comp]
    · rw [pointValue_eq_zero ρ e v h', map_zero, pointValue_eq_zero ρ e v]
      rwa [rightMk_smul]⟩, fun _ he ↦ pointValue_eq_zero ρ e v he⟩⟩

/-- The value of the section `[e, v]` at `e` is `v`. -/
theorem assocPoint_apply (e : E) (v : V) : (assocPoint ρ hE e v).2.1.1 e = v := by
  have h1 := pointValue_smul ρ hE e v 1
  rw [map_one] at h1
  exact (congrArg (pointValue ρ G e v) (one_smul (G × H) e).symm).trans h1

/-- `[e, v] = [e', v']` if and only if `e' = e h⁻¹` and `v' = h v` for an element `h` of `H`. -/
theorem assocPoint_eq_iff {e e' : E} {v v' : V} : assocPoint ρ hE e v = assocPoint ρ hE e' v' ↔
    ∃ h : H, e' = ((1 : G), h) • e ∧ v' = ρ h v := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨l, rfl⟩ := rightMk_eq_iff.1 (congrArg TotalSpace.proj h)
    refine ⟨l, rfl, ?_⟩
    have h1 := congrArg (fun p : AssocTotal (G := G) E ρ ↦ p.2.1.1 (((1 : G), l) • e)) h
    exact ((assocPoint_apply ρ hE _ v').symm.trans h1.symm).trans (pointValue_smul ρ hE e v l)
  · rintro ⟨l, rfl, rfl⟩
    refine AssocTotal.ext (rightMk_smul l e).symm (Subtype.ext (funext fun e' ↦ ?_))
    change pointValue ρ G e v e' = pointValue ρ G (((1 : G), l) • e) (ρ l v) e'
    by_cases h' : rightMk G H e' = rightMk G H (((1 : G), l) • e)
    · obtain ⟨m, rfl⟩ := rightMk_eq_iff.1 h'.symm
      rw [pointValue_smul ρ hE, smul_smul, Prod.mk_mul_mk, one_mul, pointValue_smul ρ hE, map_mul,
        mul_apply_eq_comp]
    · rw [pointValue_eq_zero ρ _ _ h', pointValue_eq_zero ρ e v (by rwa [rightMk_smul] at h')]

/-- Each point of `E ×_H V` is a class `[e, v]`. -/
theorem exists_assocPoint_eq (p : AssocTotal (G := G) E ρ) : ∃ e v, assocPoint ρ hE e v = p := by
  obtain ⟨b, f⟩ := p
  obtain ⟨e, rfl⟩ : ∃ e, rightMk G H e = b := Quotient.exists_rep b
  exact ⟨e, f.1.1 e, congrArg (TotalSpace.mk _) (assocFiber_ext rfl (assocPoint_apply ρ hE e _))⟩

/-- The action of `G` on `E ×_H V` is `g [e, v] = [g e, v]`. -/
theorem smul_assocPoint (g : G) (e : E) (v : V) :
    (assocAction E ρ).smul g (assocPoint ρ hE e v) = assocPoint ρ hE ((g, (1 : H)) • e) v := by
  refine congrArg (TotalSpace.mk (rightMk G H ((g, (1 : H)) • e)))
    (assocFiber_ext (e := (g, (1 : H)) • e) rfl ?_)
  refine Eq.trans ?_ (assocPoint_apply ρ hE _ v).symm
  refine Eq.trans (congrArg (pointValue ρ G e v) ?_) (assocPoint_apply ρ hE e v)
  rw [smul_smul, Prod.mk_mul_mk, inv_mul_cancel, one_mul]
  exact one_smul (G × H) e

/-- The fibre of `E ×_H V` over the class of `e` is isomorphic to `V` by `v ↦ [e, v]`. -/
def assocFiberEquiv (e : E) : V ≃ₗ[𝕜] assocFiber (G := G) E ρ (rightMk G H e) :=
  LinearEquiv.symm
    { toFun := fun f ↦ f.1.1 e
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ (assocPoint ρ hE e v).2
      left_inv := fun _ ↦ assocFiber_ext rfl (assocPoint_apply ρ hE e _)
      right_inv := assocPoint_apply ρ hE e }

theorem mk_assocFiberEquiv (e : E) (v : V) :
    (⟨rightMk G H e, assocFiberEquiv ρ hE e v⟩ : AssocTotal (G := G) E ρ) = assocPoint ρ hE e v :=
  rfl

end Points

/-! ### The homomorphism `R(H) → K_G(E/H)` and the transfer -/

section Hom

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G H : Type} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] [Group H] (E : Type) [MulAction (G × H) E] [Finite E]

variable {V W : Type} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
  [Module.Finite 𝕜 V] [Module.Finite 𝕜 W] {ρ : Representation 𝕜 H V} {σ : Representation 𝕜 H W}

/-- An isomorphism `V ≅ W` of representations induces an isomorphism of the associated bundles. -/
def assocCongr (e : V ≃ₗ[𝕜] W) (he : ∀ h v, e (ρ h v) = σ h (e v)) :
    assocBundle (G := G) E ρ ≅ assocBundle (G := G) E σ :=
  have he' (h w) : e.symm (σ h w) = ρ h (e.symm w) := e.injective (by
    rw [he, e.apply_symm_apply, e.apply_symm_apply])
  let L (b : RightQuotient G H E) : assocFiber (G := G) E ρ b ≃ₗ[𝕜] assocFiber (G := G) E σ b :=
    { toFun := fun f ↦ ⟨sectionsMap E e.toLinearMap he f.1, fun x hx ↦
        (congrArg e (f.2 x hx)).trans (map_zero e)⟩
      map_add' := fun f f' ↦ Subtype.ext (map_add _ f.1 f'.1)
      map_smul' := fun c f ↦ Subtype.ext (map_smul _ c f.1)
      invFun := fun f ↦ ⟨sectionsMap E e.symm.toLinearMap he' f.1, fun x hx ↦
        (congrArg e.symm (f.2 x hx)).trans (map_zero e.symm)⟩
      left_inv := fun _ ↦ Subtype.ext <| Subtype.ext <| funext fun _ ↦ e.symm_apply_apply _
      right_inv := fun _ ↦ Subtype.ext <| Subtype.ext <| funext fun _ ↦ e.apply_symm_apply _ }
  EquivariantVectorBundle.isoMk (fun p ↦ ⟨p.proj, L p.proj p.2⟩)
    (TopVectorBundle.continuous_of_linearAt_discrete (E := (assocBundle E ρ).toTopVectorBundle)
      (F := (assocBundle E σ).toTopVectorBundle) _ fun b ↦ ⟨b, (L b).toLinearMap, fun _ ↦ rfl⟩)
    (fun b ↦ ⟨L b, fun _ ↦ rfl⟩) fun _ _ ↦ rfl

variable {U : Type} [AddCommGroup U] [Module 𝕜 U] [Module.Finite 𝕜 U] {τ : Representation 𝕜 H U}

/-- The bundle associated with a direct sum of representations is the Whitney sum of the associated
bundles. -/
def assocSum (e : U ≃ₗ[𝕜] V × W) (he : ∀ h u, e (τ h u) = (ρ h (e u).1, σ h (e u).2)) :
    assocBundle (G := G) E τ ≅ (assocBundle (G := G) E ρ).whitneySum (assocBundle (G := G) E σ) :=
  have h1 (h : H) (u : U) : (e (τ h u)).1 = ρ h (e u).1 := congrArg Prod.fst (he h u)
  have h2 (h : H) (u : U) : (e (τ h u)).2 = σ h (e u).2 := congrArg Prod.snd (he h u)
  let L (b : RightQuotient G H E) : assocFiber (G := G) E τ b ≃ₗ[𝕜]
      assocFiber (G := G) E ρ b × assocFiber (G := G) E σ b :=
    { toFun := fun f ↦
        (⟨sectionsMap E ((LinearMap.fst 𝕜 V W).comp e.toLinearMap) h1 f.1, fun x hx ↦
          (congrArg (fun u ↦ (e u).1) (f.2 x hx)).trans (congrArg Prod.fst (map_zero e))⟩,
        ⟨sectionsMap E ((LinearMap.snd 𝕜 V W).comp e.toLinearMap) h2 f.1, fun x hx ↦
          (congrArg (fun u ↦ (e u).2) (f.2 x hx)).trans (congrArg Prod.snd (map_zero e))⟩)
      map_add' := fun f f' ↦ Prod.ext (Subtype.ext (map_add _ f.1 f'.1))
        (Subtype.ext (map_add _ f.1 f'.1))
      map_smul' := fun c f ↦ Prod.ext (Subtype.ext (map_smul _ c f.1))
        (Subtype.ext (map_smul _ c f.1))
      invFun := fun p ↦ ⟨⟨fun x ↦ e.symm (p.1.1.1 x, p.2.1.1 x), fun h x ↦ e.injective (by
          rw [e.apply_symm_apply, he, e.apply_symm_apply, p.1.1.2 h x, p.2.1.2 h x])⟩,
        fun x hx ↦ (congrArg e.symm (Prod.ext (p.1.2 x hx) (p.2.2 x hx))).trans (map_zero e.symm)⟩
      left_inv := fun _ ↦ Subtype.ext <| Subtype.ext <| funext fun _ ↦ e.symm_apply_apply _
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext <| Subtype.ext <| funext fun x ↦
          congrArg Prod.fst (e.apply_symm_apply (p.1.1.1 x, p.2.1.1 x)))
        (Subtype.ext <| Subtype.ext <| funext fun x ↦
          congrArg Prod.snd (e.apply_symm_apply (p.1.1.1 x, p.2.1.1 x))) }
  EquivariantVectorBundle.isoMk (fun p ↦ ⟨p.proj, L p.proj p.2⟩)
    (TopVectorBundle.continuous_of_linearAt_discrete (E := (assocBundle E τ).toTopVectorBundle)
      (F := ((assocBundle E ρ).whitneySum (assocBundle E σ)).toTopVectorBundle) _
        fun b ↦ ⟨b, (L b).toLinearMap, fun _ ↦ rfl⟩)
    (fun b ↦ ⟨L b, fun _ ↦ rfl⟩) fun g p ↦
      EquivariantVectorBundle.sum_ext rfl
        (Eq.symm (EquivariantVectorBundle.sumFst_smul (assocBundle E ρ) (assocBundle E σ) g _))
        (Eq.symm (EquivariantVectorBundle.sumSnd_smul (assocBundle E ρ) (assocBundle E σ) g _))

/-- **The homomorphism** `R(H) → K_G(E/H)`, `[V] ↦ [E ×_H V]`. -/
def assocHom : repRing 𝕜 H →+
    EquivariantVectorBundle.KGroup.{0, 0, 0, 0} 𝕜 G (RightQuotient G H E) :=
  SplitK0.lift
    { obj := fun V ↦ Algebra.GrothendieckAddGroup.of (assocBundle (G := G) E V.ρ).cls
      map_iso := fun V W i ↦ congrArg _ (EquivariantVectorBundle.cls_eq_cls_iff.2
        ⟨assocCongr E (FDRep.isoToEquiv i).toLinearEquiv fun h v ↦
          LinearMap.congr_fun ((FDRep.isoToEquiv i).isIntertwining' h) v⟩)
      map_biprod := fun V W ↦ by
        obtain ⟨e, he⟩ := exists_biprod_equiv V W
        rw [← map_add, ← EquivariantVectorBundle.cls_whitneySum]
        exact congrArg _ (EquivariantVectorBundle.cls_eq_cls_iff.2 ⟨assocSum E e he⟩) }

theorem assocHom_of (V : FDRep 𝕜 H) : assocHom (G := G) E (SplitK0.of V) =
    Algebra.GrothendieckAddGroup.of (assocBundle (G := G) E V.ρ).cls := SplitK0.lift_of _ V

/-- **The homomorphism** `R(H) → R(G)` **of a** `(G, H)`-**set** `E` **is the composite**
`R(H) → K_G(E/H) → R(G)` of `[V] ↦ [E ×_H V]` and the transfer of `E/H → Point`. -/
theorem pointTransfer_assocHom (x : repRing 𝕜 H) :
    EquivariantVectorBundle.pointTransfer 𝕜 G (RightQuotient G H E) (assocHom E x) =
      sectionsHom E 𝕜 x := by
  refine DFunLike.congr_fun (SplitK0.hom_ext (f := (EquivariantVectorBundle.pointTransfer 𝕜 G
    (RightQuotient G H E)).comp (assocHom E)) (g := sectionsHom E 𝕜) fun V ↦ ?_) x
  rw [AddMonoidHom.comp_apply, assocHom_of, EquivariantVectorBundle.pointTransfer_cls,
    sectionsHom_of]
  exact SplitK0.of_congr (LinearEquiv.toFDRepIso
    (X := (assocBundle (G := G) E V.ρ).sectionObj) (Y := sectionsObj E V)
      (assocSections (ρ := V.ρ)) fun g s ↦ assocSections_rep (ρ := V.ρ) g s)

end Hom

end TopComb.BisetSections
