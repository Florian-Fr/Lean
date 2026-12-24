module

public import TopComb.EquivariantHomotopy.StableTheories.CollapseData

/-!
# Relations between transfer maps

This file contains the relations between the transfer maps `S^V ∧ T⁺ ∧ X → S^V ∧ S⁺ ∧ X` of
`CollapseData`, for maps `f : S → T` of finite `G`-sets.

* `CollapseData.ofPoints`, `exists_collapseData`: the family of collapse maps of an embedding of `S`
  in a representation is homotopic to the identity family; so transfer maps exist.
* `CollapseData.idData`: for an injective map `f` the transfer map of the identity family is the
  projection.
* `CollapseData.comp`: the transfer map of a composite.
* `CollapseData.pullback`: transfer maps in pullback squares, the double coset formula.
* `CollapseData.prodRight`, `CollapseData.prodLeft`: the families `id ∧ c_s` and `c_s ∧ id` on
  `S^U ∧ S^V`, and `transferMap_prodLeft_homotopic`: the comparison of the transfer maps of two
  families for the same map `f`.

These are the relations which are needed for T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, II.(9.16), Exercise 5, p. 168.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set unitInterval Topology TauCeti

open scoped OnePoint

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type u} [Group G]

namespace CollapseData

/-! ### Families of an embedding -/

section Points

variable {V : ComplexRep G} {S T : Type u} [MulAction G S] [MulAction G T]

/-- **The family of collapse maps of an embedding** `S → V`. -/
def ofPoints (a : SeparatedPoints G S V) (f : S →[G] T) : CollapseData V f where
  toFun := a.collapse
  continuous := a.continuous_collapse
  map_infty _ := rfl
  map_smul g s v := by
    rw [SeparatedPoints.collapse, SeparatedPoints.collapse, a.point_smul]
    exact sphereBallMap_smul_smul a.norm_smul g 0 v
  disjoint s s' _ h v := by
    by_cases h1 : v ∈ a.ball s
    · exact Or.inr (a.collapse_eq_infty (disjoint_left.1 (a.disjoint_ball h) h1))
    · exact Or.inl (a.collapse_eq_infty h1)

theorem isHomotopicId_ofPoints (a : SeparatedPoints G S V) (f : S →[G] T) :
    (ofPoints a f).IsHomotopicId :=
  ⟨fun t s v ↦ sphereBallMap (a.point s) a.radius t v,
    fun s ↦ continuous_sphereBallMap (a.norm_point_le s) a.radius_pos a.radius_le,
    fun _ _ ↦ rfl, fun t g s v ↦ by
      beta_reduce
      rw [a.point_smul]
      exact sphereBallMap_smul_smul a.norm_smul g t v,
    fun _ _ ↦ rfl, fun _ _ ↦ sphereBallMap_one _⟩

/-- A copy of a finite set in the lowest universe. -/
def SmallCopy (S : Type u) : Type := Fin (Nat.card S)

instance (S : Type u) : Finite (SmallCopy S) := inferInstanceAs (Finite (Fin _))

variable (S) in
/-- The bijection of a finite set and its copy in the lowest universe. -/
def smallCopyEquiv [Finite S] : SmallCopy S ≃ S := (Finite.equivFin S).symm

instance [Finite S] : MulAction G (SmallCopy S) := (smallCopyEquiv S).mulAction G

theorem smallCopyEquiv_symm_smul [Finite S] (g : G) (s : S) :
    (smallCopyEquiv S).symm (g • s) = g • (smallCopyEquiv S).symm s :=
  congrArg (fun s ↦ (smallCopyEquiv S).symm (g • s)) ((smallCopyEquiv S).apply_symm_apply s).symm

variable (G S) in
/-- The permutation representation `ℂ^S` as an object of the type of complex representations. -/
def permRep [Finite S] : ComplexRep G := ⟨SetRep (SmallCopy S)⟩

variable (G S) in
/-- The embedding of `S` in the permutation representation. -/
def permPoints [Finite S] : SeparatedPoints G S (permRep G S) :=
  let a := setPoints G (SmallCopy S)
  { point := fun s ↦ a.point ((smallCopyEquiv S).symm s)
    radius := a.radius
    point_smul := fun g s ↦ by rw [smallCopyEquiv_symm_smul]; exact a.point_smul g _
    norm_point_le := fun s ↦ a.norm_point_le _
    radius_pos := a.radius_pos
    radius_le := a.radius_le
    separated := fun s t h ↦ a.separated _ _ fun h' ↦ h ((smallCopyEquiv S).symm.injective h')
    norm_smul := a.norm_smul }

end Points

variable {S T U : Type u} [MulAction G S] [MulAction G T] [MulAction G U]

/-! ### Injective maps and composites -/

section Comp

variable {V : ComplexRep G} {f : S →[G] T}

/-- The family of identity maps for an injective map `f`. -/
def idData (V : ComplexRep G) (hf : Function.Injective f) : CollapseData V f where
  toFun _ v := v
  continuous _ := continuous_id
  map_infty _ := rfl
  map_smul _ _ _ := rfl
  disjoint _ _ h h' := (h' (hf h)).elim

theorem isHomotopicId_idData (hf : Function.Injective f) : (idData V hf).IsHomotopicId :=
  ⟨fun _ _ v ↦ v, fun _ ↦ continuous_snd, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩

/-- The family `c_s ∘ d_{f(s)}` for the composite of `f : S → T` and `f' : T → U`. -/
def comp {f' : T →[G] U} (d : CollapseData V f') (c : CollapseData V f) :
    CollapseData V (f'.comp f) where
  toFun s v := c.toFun s (d.toFun (f s) v)
  continuous s := (c.continuous s).comp (d.continuous (f s))
  map_infty s := by rw [d.map_infty, c.map_infty]
  map_smul g s v := by rw [f.map_smul, d.map_smul, c.map_smul]
  disjoint s s' h h' v := by
    by_cases h1 : f s = f s'
    · rw [← h1]
      exact c.disjoint s s' h1 h' _
    · refine (d.disjoint (f s) (f s') h h1 v).imp (fun h2 ↦ ?_) fun h2 ↦ ?_
      · rw [h2, c.map_infty]
      · rw [h2, c.map_infty]

theorem IsHomotopicId.comp {f' : T →[G] U} {d : CollapseData V f'} {c : CollapseData V f}
    (hd : d.IsHomotopicId) (hc : c.IsHomotopicId) : (d.comp c).IsHomotopicId := by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := hc
  obtain ⟨K, k1, k2, k3, k4, k5⟩ := hd
  refine ⟨fun t s v ↦ H t s (K t (f s) v),
    fun s ↦ (h1 s).comp (continuous_fst.prodMk (k1 (f s))), fun t s ↦ by beta_reduce; rw [k2, h2],
    fun t g s v ↦ by beta_reduce; rw [f.map_smul, k3, h3],
    fun s v ↦ by beta_reduce; rw [k4, h4]; rfl, fun s v ↦ by beta_reduce; rw [k5, h5]⟩

/-- **The family in a pullback square**: for a square with `h ∘ F = f ∘ H` such that `(F, H)` is
injective, a family for `h` gives a family for `H`. -/
def pullback {S' : Type u} [MulAction G S'] {F : S' →[G] S} {H : S' →[G] T} {h : S →[G] U}
    {f : T →[G] U} (hc : ∀ u, h (F u) = f (H u)) (hi : ∀ u u', F u = F u' → H u = H u' → u = u')
    (c : CollapseData V h) : CollapseData V H where
  toFun u := c.toFun (F u)
  continuous u := c.continuous (F u)
  map_infty u := c.map_infty (F u)
  map_smul g u v := by rw [F.map_smul, c.map_smul]
  disjoint u u' h1 h2 := c.disjoint _ _ (by rw [hc, hc, h1]) fun h3 ↦ h2 (hi u u' h3 h1)

theorem IsHomotopicId.pullback {S' : Type u} [MulAction G S'] {F : S' →[G] S} {H : S' →[G] T}
    {h : S →[G] U} {f : T →[G] U} (hc : ∀ u, h (F u) = f (H u))
    (hi : ∀ u u', F u = F u' → H u = H u' → u = u') {c : CollapseData V h}
    (h' : c.IsHomotopicId) : (c.pullback hc hi).IsHomotopicId := by
  obtain ⟨K, k1, k2, k3, k4, k5⟩ := h'
  exact ⟨fun t u ↦ K t (F u), fun u ↦ k1 (F u), fun t u ↦ k2 t (F u),
    fun t g u v ↦ by beta_reduce; rw [F.map_smul, k3], fun u ↦ k4 (F u), fun u ↦ k5 (F u)⟩

variable [TopologicalSpace G] [DiscreteTopology G] [Finite S]

/-- For an injective map `f` the transfer map of the identity family is the projection
`T⁺ ∧ X → S⁺ ∧ X`. -/
theorem transferMap_idData (hf : Function.Injective f) (X : PointedGSpace.{u} G) :
    (idData V hf).transferMap X = (suspension V).map (SetSmash.proj hf X) := by
  refine SetSuspension.hom_ext V fun v t x ↦ ?_
  rw [transferMap_mk]
  obtain ⟨s, hs, h⟩ | h := exists_or_forall_ne (idData V hf).disjoint v t
  · rw [transferFun_eq hs h, ← hs]
    exact (congrArg (fun z : setSmash S X ↦ (Smash.mk v z : (suspension V).obj (setSmash S X)))
      (SetSmash.proj_mk_apply hf s x)).symm
  · rw [transferFun_of_forall_ne h]
    refine Eq.symm ((congrArg (fun z : setSmash S X ↦ (Smash.mk v z :
      (suspension V).obj (setSmash S X))) (SetSmash.proj_mk_of_forall_ne hf h x)).trans ?_)
    exact Smash.mk_right v

/-- **The transfer map of a composite.** -/
theorem transferMap_comp [Finite T] {f' : T →[G] U} (d : CollapseData V f') (c : CollapseData V f)
    (X : PointedGSpace.{u} G) :
    (d.comp c).transferMap X = d.transferMap X ≫ c.transferMap X := by
  refine SetSuspension.hom_ext V fun v u x ↦ ?_
  rw [transferMap_mk]
  refine Eq.trans ?_ (congrArg (map (c.transferMap X)).1 (d.transferMap_mk v u x)).symm
  obtain ⟨t, ht, h⟩ | h := exists_or_forall_ne d.disjoint v u
  · rw [transferFun_eq ht h, transferMap_mk]
    obtain ⟨s, hs, h'⟩ | h' := exists_or_forall_ne c.disjoint (d.toFun t v) t
    · rw [transferFun_eq hs h']
      refine (transferFun_eq (by rw [MulActionHom.comp_apply, hs, ht]) (fun s' h1 h2 ↦ ?_)
        x).trans ?_
      · by_cases h3 : f s' = t
        · exact (congrArg (fun t ↦ c.toFun s' (d.toFun t v)) h3).trans (h' s' h3 h2)
        · exact (congrArg (c.toFun s') (h (f s') h1 h3)).trans (c.map_infty s')
      · exact congrArg (fun t ↦ SetSuspension.mk V X (c.toFun s (d.toFun t v)) s x) hs
    · rw [transferFun_of_forall_ne h']
      refine dite_eq_right ?_
      rintro ⟨s, h1, h2⟩
      refine h2 ?_
      exact (congrArg (c.toFun s) (h (f s) h1 (h' s))).trans (c.map_infty s)
  · rw [transferFun_of_forall_ne h]
    exact (transferFun_of_forall_ne (fun s ↦ h (f s)) v x).trans (map (c.transferMap X)).2.symm

/-- **The double coset formula**: in a pullback square `h ∘ F = f ∘ H` the transfer map of `h` after
the map induced by `f` is the map induced by `F` after the transfer map of `H`. -/
theorem map_comp_transferMap {S' : Type u} [MulAction G S'] [Finite S'] {F : S' →[G] S}
    {H : S' →[G] T} {h : S →[G] U} {f : T →[G] U} (hc : ∀ u, h (F u) = f (H u))
    (hi : ∀ u u', F u = F u' → H u = H u' → u = u') (hs : ∀ s t, h s = f t → ∃ u, F u = s ∧ H u = t)
    (c : CollapseData V h) (X : PointedGSpace.{u} G) :
    (suspension V).map (SetSmash.map f X) ≫ c.transferMap X =
      (c.pullback hc hi).transferMap X ≫ (suspension V).map (SetSmash.map F X) := by
  refine SetSuspension.hom_ext V fun v t x ↦ ?_
  refine (c.transferMap_mk v (f t) x).trans (Eq.trans ?_ (congrArg
    (map ((suspension V).map (SetSmash.map F X))).1 ((c.pullback hc hi).transferMap_mk v t x)).symm)
  obtain ⟨s, h1, h2⟩ | h1 := exists_or_forall_ne c.disjoint v (f t)
  · obtain ⟨u, rfl, h3⟩ := hs s t h1
    refine (transferFun_eq h1 h2 x).trans (congrArg
      (map ((suspension V).map (SetSmash.map F X))).1 (transferFun_eq (X := X)
        (c := (c.pullback hc hi).toFun) h3 (fun u' h4 h5 ↦ h2 (F u') (by rw [hc, h4]) fun h6 ↦
          h5 (hi u' u h6 (h4.trans h3.symm))) x)).symm
  · refine (transferFun_of_forall_ne h1 v x).trans (Eq.symm ((congrArg
      (map ((suspension V).map (SetSmash.map F X))).1 (transferFun_of_forall_ne (X := X)
        (c := (c.pullback hc hi).toFun) (fun u h2 ↦ h1 (F u) (by rw [hc, h2])) v x)).trans
          (map ((suspension V).map (SetSmash.map F X))).2))

end Comp

/-! ### Products of families -/

section Prod

variable {U₁ V W : ComplexRep G} {f : S →[G] T} (φ : (U₁ × V) ≃ₗ[ℝ] W)

/-- The smash product of two pointed self-maps of spheres. -/
def sphereProd (a : OnePoint U₁ → OnePoint U₁) (b : OnePoint V → OnePoint V) :
    OnePoint W → OnePoint W :=
  (isCollapse_sphereAdd φ).desc fun p ↦ sphereAdd φ (a p.1, b p.2)

variable {φ}

theorem sphereProd_wedge {a : OnePoint U₁ → OnePoint U₁} {b : OnePoint V → OnePoint V}
    (ha : a ∞ = ∞) (hb : b ∞ = ∞) (p : OnePoint U₁ × OnePoint V) (hp : p.1 = ∞ ∨ p.2 = ∞) :
    sphereAdd φ (a p.1, b p.2) = ∞ :=
  (sphereAdd_eq_infty_iff φ _).2 (hp.imp (fun h ↦ by rw [h, ha]) fun h ↦ by rw [h, hb])

theorem sphereProd_sphereAdd {a : OnePoint U₁ → OnePoint U₁} {b : OnePoint V → OnePoint V}
    (ha : a ∞ = ∞) (hb : b ∞ = ∞) (p : OnePoint U₁ × OnePoint V) :
    sphereProd φ a b (sphereAdd φ p) = sphereAdd φ (a p.1, b p.2) :=
  IsCollapse.desc_apply _ (sphereProd_wedge ha hb) p

theorem sphereProd_infty {a : OnePoint U₁ → OnePoint U₁} {b : OnePoint V → OnePoint V}
    (ha : a ∞ = ∞) (hb : b ∞ = ∞) : sphereProd φ a b ∞ = ∞ :=
  IsCollapse.desc_base _ (sphereProd_wedge ha hb) ⟨(∞, ∞), Or.inl rfl⟩

theorem continuous_sphereProd {P : Type*} [TopologicalSpace P] [LocallyCompactSpace P]
    {a : P → OnePoint U₁ → OnePoint U₁} {b : P → OnePoint V → OnePoint V} (ha : ∀ t, a t ∞ = ∞)
    (hb : ∀ t, b t ∞ = ∞) (ha' : Continuous fun p : P × OnePoint U₁ ↦ a p.1 p.2)
    (hb' : Continuous fun p : P × OnePoint V ↦ b p.1 p.2) :
    Continuous fun p : P × OnePoint W ↦ sphereProd φ (a p.1) (b p.1) p.2 :=
  IsCollapse.continuous_desc (c₀ := fun _ ↦ ∞)
    (f := fun t (p : OnePoint U₁ × OnePoint V) ↦ sphereAdd φ (a t p.1, b t p.2)) _
    (fun t ↦ sphereProd_wedge (ha t) (hb t)) ((continuous_sphereAdd φ).comp
      ((ha'.comp (by fun_prop : Continuous fun p : P × (OnePoint U₁ × OnePoint V) ↦
        (p.1, p.2.1))).prodMk (hb'.comp (by fun_prop :
          Continuous fun p : P × (OnePoint U₁ × OnePoint V) ↦ (p.1, p.2.2)))))

theorem sphereProd_smul (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    {a a' : OnePoint U₁ → OnePoint U₁} {b b' : OnePoint V → OnePoint V} (ha : a ∞ = ∞)
    (hb : b ∞ = ∞) (ha' : a' ∞ = ∞) (hb' : b' ∞ = ∞) (g : G) (h : ∀ u, a' (g • u) = g • a u)
    (h' : ∀ v, b' (g • v) = g • b v) (w : OnePoint W) :
    sphereProd φ a' b' (g • w) = g • sphereProd φ a b w := by
  obtain ⟨p, rfl⟩ := (isCollapse_sphereAdd φ).isQuotientMap.surjective w
  rw [← sphereAdd_smul φ hφ, sphereProd_sphereAdd ha' hb', sphereProd_sphereAdd ha hb,
    ← sphereAdd_smul φ hφ]
  exact congrArg (sphereAdd φ) (Prod.ext (h p.1) (h' p.2))

theorem sphereProd_id (w : OnePoint W) : sphereProd φ (fun u ↦ u) (fun v ↦ v) w = w := by
  obtain ⟨p, rfl⟩ := (isCollapse_sphereAdd φ).isQuotientMap.surjective w
  exact sphereProd_sphereAdd rfl rfl p

/-- If one of the families `(a_s)`, `(b_s)` has disjoint supports in the fibres of `f`, then the
family `(a_s ∧ b_s)` has disjoint supports in the fibres of `f`. -/
theorem sphereProd_disjoint {a : S → OnePoint U₁ → OnePoint U₁} {b : S → OnePoint V → OnePoint V}
    (ha : ∀ s, a s ∞ = ∞) (hb : ∀ s, b s ∞ = ∞)
    (h : (∀ s s', f s = f s' → s ≠ s' → ∀ v, a s v = ∞ ∨ a s' v = ∞) ∨
      ∀ s s', f s = f s' → s ≠ s' → ∀ v, b s v = ∞ ∨ b s' v = ∞) (s s' : S) (h1 : f s = f s')
    (h2 : s ≠ s') (w : OnePoint W) :
    sphereProd φ (a s) (b s) w = ∞ ∨ sphereProd φ (a s') (b s') w = ∞ := by
  obtain ⟨p, rfl⟩ := (isCollapse_sphereAdd φ).isQuotientMap.surjective w
  rw [sphereProd_sphereAdd (ha s) (hb s), sphereProd_sphereAdd (ha s') (hb s'),
    sphereAdd_eq_infty_iff, sphereAdd_eq_infty_iff]
  obtain h | h := h
  · exact (h s s' h1 h2 p.1).imp Or.inl Or.inl
  · exact (h s s' h1 h2 p.2).imp Or.inr Or.inr

variable (φ) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)

/-- The family `id ∧ c_s` on `S^W`, `U ⊕ V ≅ W`, for a family `(c_s)` on `S^V`. -/
def prodRight (c : CollapseData V f) : CollapseData W f where
  toFun s := sphereProd φ (fun u ↦ u) (c.toFun s)
  continuous s := (continuous_sphereProd (P := PUnit.{1}) (a := fun _ u ↦ u)
    (b := fun _ ↦ c.toFun s) (fun _ ↦ rfl) (fun _ ↦ c.map_infty s) continuous_snd
    ((c.continuous s).comp continuous_snd)).comp (Continuous.prodMk_right PUnit.unit)
  map_infty s := sphereProd_infty rfl (c.map_infty s)
  map_smul g s := sphereProd_smul hφ rfl (c.map_infty s) rfl (c.map_infty _) g (fun _ ↦ rfl)
    (c.map_smul g s)
  disjoint := sphereProd_disjoint (a := fun _ u ↦ u) (fun _ ↦ rfl) c.map_infty (Or.inr c.disjoint)

/-- The family `c_s ∧ id` on `S^W`, `U ⊕ V ≅ W`, for a family `(c_s)` on `S^U`. -/
def prodLeft (c : CollapseData U₁ f) : CollapseData W f where
  toFun s := sphereProd φ (c.toFun s) (fun v ↦ v)
  continuous s := (continuous_sphereProd (P := PUnit.{1}) (a := fun _ ↦ c.toFun s)
    (b := fun _ v ↦ v) (fun _ ↦ c.map_infty s) (fun _ ↦ rfl)
    ((c.continuous s).comp continuous_snd) continuous_snd).comp
      (Continuous.prodMk_right PUnit.unit)
  map_infty s := sphereProd_infty (c.map_infty s) rfl
  map_smul g s := sphereProd_smul hφ (c.map_infty s) rfl (c.map_infty _) rfl g (c.map_smul g s)
    fun _ ↦ rfl
  disjoint := sphereProd_disjoint (b := fun _ u ↦ u) c.map_infty (fun _ ↦ rfl) (Or.inl c.disjoint)

theorem IsHomotopicId.prodRight {c : CollapseData V f} (hc : c.IsHomotopicId) :
    (c.prodRight φ hφ).IsHomotopicId := by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := hc
  exact ⟨fun t s ↦ sphereProd φ (fun u ↦ u) (H t s),
    fun s ↦ continuous_sphereProd (a := fun _ u ↦ u) (b := fun t ↦ H t s) (fun _ ↦ rfl)
      (fun t ↦ h2 t s) continuous_snd (h1 s), fun t s ↦ sphereProd_infty rfl (h2 t s),
    fun t g s ↦ sphereProd_smul hφ rfl (h2 t s) rfl (h2 t _) g (fun _ ↦ rfl) (h3 t g s),
    fun s v ↦ congrArg (fun b ↦ sphereProd φ (fun u ↦ u) b v) (funext (h4 s)),
    fun s v ↦ (congrArg (fun b ↦ sphereProd φ (fun u ↦ u) b v) (funext (h5 s))).trans
      (sphereProd_id v)⟩

variable [TopologicalSpace G] [DiscreteTopology G] [Finite S]

/-- **Comparison of two families**: for families `(c_s)` on `S^U` and `(d_s)` on `S^V`, homotopic to
the identity families, the transfer maps of the families `c_s ∧ id` and `id ∧ d_s` are homotopic. -/
theorem transferMap_prodLeft_homotopic {c : CollapseData U₁ f} {d : CollapseData V f}
    (hc : c.IsHomotopicId) (hd : d.IsHomotopicId) (X : PointedGSpace.{u} G) :
    Homotopic ((c.prodLeft φ hφ).transferMap X) ((d.prodRight φ hφ).transferMap X) := by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := hc
  obtain ⟨K, k1, k2, k3, k4, k5⟩ := hd
  -- both families are homotopic to the family `c_s ∧ d_s`
  let e : CollapseData W f :=
    { toFun := fun s ↦ sphereProd φ (c.toFun s) (d.toFun s)
      continuous := fun s ↦ (continuous_sphereProd (P := PUnit.{1}) (a := fun _ ↦ c.toFun s)
        (b := fun _ ↦ d.toFun s) (fun _ ↦ c.map_infty s) (fun _ ↦ d.map_infty s)
        ((c.continuous s).comp continuous_snd) ((d.continuous s).comp continuous_snd)).comp
          (Continuous.prodMk_right PUnit.unit)
      map_infty := fun s ↦ sphereProd_infty (c.map_infty s) (d.map_infty s)
      map_smul := fun g s ↦ sphereProd_smul hφ (c.map_infty s) (d.map_infty s) (c.map_infty _)
        (d.map_infty _) g (c.map_smul g s) (d.map_smul g s)
      disjoint := sphereProd_disjoint c.map_infty d.map_infty (Or.inl c.disjoint) }
  have h6 : Homotopic (e.transferMap X) ((c.prodLeft φ hφ).transferMap X) :=
    transferMap_homotopic (fun t s ↦ sphereProd φ (c.toFun s) (K t s))
      (fun s ↦ continuous_sphereProd (a := fun _ ↦ c.toFun s) (b := fun t ↦ K t s)
        (fun _ ↦ c.map_infty s) (fun t ↦ k2 t s) ((c.continuous s).comp continuous_snd) (k1 s))
      (fun t s ↦ sphereProd_infty (c.map_infty s) (k2 t s))
      (fun t g s ↦ sphereProd_smul hφ (c.map_infty s) (k2 t s) (c.map_infty _) (k2 t _) g
        (c.map_smul g s) (k3 t g s))
      (fun t ↦ sphereProd_disjoint c.map_infty (k2 t) (Or.inl c.disjoint))
      (fun s v ↦ congrArg (fun b ↦ sphereProd φ (c.toFun s) b v) (funext (k4 s)))
      (fun s v ↦ congrArg (fun b ↦ sphereProd φ (c.toFun s) b v) (funext (k5 s))) X
  have h7 : Homotopic (e.transferMap X) ((d.prodRight φ hφ).transferMap X) :=
    transferMap_homotopic (fun t s ↦ sphereProd φ (H t s) (d.toFun s))
      (fun s ↦ continuous_sphereProd (a := fun t ↦ H t s) (b := fun _ ↦ d.toFun s)
        (fun t ↦ h2 t s) (fun _ ↦ d.map_infty s) (h1 s) ((d.continuous s).comp continuous_snd))
      (fun t s ↦ sphereProd_infty (h2 t s) (d.map_infty s))
      (fun t g s ↦ sphereProd_smul hφ (h2 t s) (d.map_infty s) (h2 t _) (d.map_infty _) g
        (h3 t g s) (d.map_smul g s))
      (fun t ↦ sphereProd_disjoint (h2 t) d.map_infty (Or.inr d.disjoint))
      (fun s v ↦ congrArg (fun b ↦ sphereProd φ b (d.toFun s) v) (funext (h4 s)))
      (fun s v ↦ congrArg (fun b ↦ sphereProd φ b (d.toFun s) v) (funext (h5 s))) X
  exact h6.symm.trans h7

end Prod

/-! ### Transfer maps and suspension -/

section Sum

variable [TopologicalSpace G] [DiscreteTopology G] [Finite S] [Finite T]
  {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsTransferStable C) {U₁ V W : ComplexRep G}
  {f : S →[G] T} (φ : (U₁ × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)

omit [Finite S] [Finite T] in
/-- Two morphisms on `S^U ∧ (S^V ∧ (T⁺ ∧ X))` which agree on the points `u ∧ v ∧ t ∧ x` are
equal. -/
theorem _root_.TopComb.SetSuspension.hom_ext₂ (U₁ V : ComplexRep G) {X B : PointedGSpace.{u} G}
    {k₀ k₁ : (suspension U₁).obj ((suspension V).obj (setSmash T X)) ⟶ B}
    (h : ∀ u v t x, (map k₀).1 (Smash.mk u (SetSuspension.mk V X v t x)) =
      (map k₁).1 (Smash.mk u (SetSuspension.mk V X v t x))) : k₀ = k₁ := by
  refine Smash.map_ext fun u z ↦ ?_
  induction z using SetSuspension.induction with
  | h v t x => exact h u v t x
  | hpt => exact (Smash.map_mk_right k₀ u).trans (Smash.map_mk_right k₁ u).symm

/-- The transfer map as a morphism of `C`. -/
def transferHom (c : CollapseData V f) (X : C.FullSubcategory) :
    hC.suspension.obj V (hC.obj T X) ⟶ hC.suspension.obj V (hC.obj S X) :=
  ObjectProperty.homMk (c.transferMap X.obj)

/-- If the family `(d_s)` on `S^W`, `U ⊕ V ≅ W`, is the family `id ∧ c_s`, then its transfer map is
the suspension of the transfer map of `(c_s)`. -/
theorem sumHom_comp_transferHom (c : CollapseData V f) (d : CollapseData W f)
    (h : ∀ s u v, d.toFun s (sphereAdd (φ.restrictScalars ℝ) (u, v)) =
      sphereAdd (φ.restrictScalars ℝ) (u, c.toFun s v)) (X : C.FullSubcategory) :
    sumHom hC.suspension φ hφ (hC.obj T X) ≫ d.transferHom hC X =
      suspHom hC.suspension U₁ (c.transferHom hC X) ≫
        sumHom hC.suspension φ hφ (hC.obj S X) := by
  refine ObjectProperty.hom_ext _ (SetSuspension.hom_ext₂ U₁ V fun u v t x ↦ ?_)
  refine (congrArg (map (d.transferMap X.obj)).1 (sphereSumHomeomorph_mk
    (setSmash T X.obj).smul_pt (φ.restrictScalars ℝ) u v (SetSmash.mk X.obj t x))).trans ?_
  refine (d.transferMap_mk _ t x).trans (Eq.symm ((congrArg (fun z ↦
    (map (sumHom hC.suspension φ hφ (hC.obj S X)).hom).1 (Smash.mk u z))
      (c.transferMap_mk v t x)).trans ?_))
  obtain ⟨s, h1, h2⟩ | h1 := exists_or_forall_ne c.disjoint v t
  · rw [transferFun_eq h1 h2, transferFun_eq h1 fun s' h3 h4 ↦ by
      rw [h, h2 s' h3 h4, sphereAdd_infty_right], h]
    exact sphereSumHomeomorph_mk (setSmash S X.obj).smul_pt (φ.restrictScalars ℝ) u
      (c.toFun s v) (SetSmash.mk X.obj s x)
  · rw [transferFun_of_forall_ne h1, transferFun_of_forall_ne h1]
    exact Smash.map_mk_right (map (sumHom hC.suspension φ hφ (hC.obj S X)).hom) u

theorem sumHom_comp_prodRight (c : CollapseData V f) (X : C.FullSubcategory) :
    sumHom hC.suspension φ hφ (hC.obj T X) ≫
        (c.prodRight (φ.restrictScalars ℝ) hφ).transferHom hC X =
      suspHom hC.suspension U₁ (c.transferHom hC X) ≫
        sumHom hC.suspension φ hφ (hC.obj S X) :=
  sumHom_comp_transferHom hC φ hφ c _
    (fun s u v ↦ sphereProd_sphereAdd (a := fun u ↦ u) rfl (c.map_infty s) (u, v)) X

theorem sumHom_comp_prodLeft (c : CollapseData U₁ f) (X : C.FullSubcategory) :
    sumHom hC.suspension ((LinearEquiv.prodComm ℂ V U₁).trans φ) (fun g p ↦ hφ g (p.2, p.1))
        (hC.obj T X) ≫ (c.prodLeft (φ.restrictScalars ℝ) hφ).transferHom hC X =
      suspHom hC.suspension V (c.transferHom hC X) ≫
        sumHom hC.suspension ((LinearEquiv.prodComm ℂ V U₁).trans φ) (fun g p ↦ hφ g (p.2, p.1))
          (hC.obj S X) := by
  have h1 : ∀ (u : OnePoint U₁) (v : OnePoint V),
      sphereAdd (((LinearEquiv.prodComm ℂ V U₁).trans φ).restrictScalars ℝ) (v, u) =
        sphereAdd (φ.restrictScalars ℝ) (u, v) := fun u v ↦ by cases u <;> cases v <;> rfl
  refine sumHom_comp_transferHom hC _ _ c _ (fun s v u ↦ ?_) X
  rw [h1, h1]
  exact sphereProd_sphereAdd (b := fun v ↦ v) (c.map_infty s) rfl (u, v)

end Sum

end CollapseData

end TopComb
