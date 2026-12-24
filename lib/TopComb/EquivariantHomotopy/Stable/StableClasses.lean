module

public import TopComb.EquivariantHomotopy.Stable.Independence

/-!
# Stable equivariant homotopy sets

Let `G` be a group and let `X`, `Y` be pointed `G`-spaces. The set `ω₀ᴳ(X; Y)` of stable maps is
the direct limit of the pointed `G`-homotopy sets `[S^V ∧ X, S^V ∧ Y]⁰_G` over the complex
representations `V` of `G`, with respect to the stabilization maps
`[S^V ∧ X, S^V ∧ Y]⁰_G → [S^W ∧ X, S^W ∧ Y]⁰_G` for isomorphisms `U ⊕ V ≅ W`
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 140).

Each complex representation is isomorphic to a representation on some `ℂⁿ`
(`TopComb.exists_complexModule`), and the direct limit is formed over these representations
(`TopComb.ComplexModule`). Two elements `c ∈ [S^V ∧ X, S^V ∧ Y]⁰_G` and
`d ∈ [S^{V'} ∧ X, S^{V'} ∧ Y]⁰_G` are identified if and only if there are isomorphisms
`U ⊕ V ≅ W ≅ U' ⊕ V'` for which `c` and `d` have the same stabilization in `W`
(`TopComb.StabRel`). The element of `ω₀ᴳ(X; Y)` represented by `c` is `TopComb.stableClass V c`,
which is defined for each complex representation `V`.

* `TopComb.stableClass_eq_iff`, `TopComb.stableClass_stab`, `TopComb.exists_stableClass_eq`: the
  description of the direct limit;
* `TopComb.StableClasses.lift`: its universal property.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

/-! ### Complex representations on `ℂⁿ` -/

/-- A complex representation of `G` on some `ℂⁿ`. -/
structure ComplexModule (G : Type*) [Group G] where
  /-- The dimension. -/
  dim : ℕ
  /-- The representation on `ℂⁿ`. -/
  rho : Representation ℂ G (Fin dim → ℂ)

namespace ComplexModule

variable {G : Type*} [Group G]

/-- The representation space `ℂⁿ` with the action of `G`. -/
def Space (M : ComplexModule G) : Type := Fin M.dim → ℂ

variable (M : ComplexModule G)

instance : NormedAddCommGroup M.Space := inferInstanceAs (NormedAddCommGroup (Fin M.dim → ℂ))

instance : NormedSpace ℂ M.Space := inferInstanceAs (NormedSpace ℂ (Fin M.dim → ℂ))

instance : FiniteDimensional ℂ M.Space :=
  inferInstanceAs (FiniteDimensional ℂ (Fin M.dim → ℂ))

instance : DistribMulAction G M.Space where
  smul g v := M.rho g v
  one_smul v := congrArg (fun f : Module.End ℂ (Fin M.dim → ℂ) ↦ f v) M.rho.map_one
  mul_smul g h v := congrArg (fun f : Module.End ℂ (Fin M.dim → ℂ) ↦ f v) (M.rho.map_mul g h)
  smul_zero g := (M.rho g).map_zero
  smul_add g := (M.rho g).map_add

instance : SMulCommClass G ℂ M.Space where
  smul_comm g z v := (M.rho g).map_smul z v

end ComplexModule

/-- **Each complex representation is isomorphic to one on `ℂⁿ`.** -/
theorem exists_complexModule (G : Type*) [Group G] (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] :
    ∃ (M : ComplexModule G) (e : V ≃ₗ[ℂ] M.Space), ∀ (g : G) v, e (g • v) = g • e v := by
  let e : V ≃ₗ[ℂ] (Fin (finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFun
  let ρ := Representation.ofDistribMulAction ℂ G V
  refine ⟨⟨finrank ℂ V,
    { toFun := fun g ↦ (e : V →ₗ[ℂ] _) ∘ₗ ρ g ∘ₗ (e.symm : _ →ₗ[ℂ] V)
      map_one' := LinearMap.ext fun v ↦ by simp
      map_mul' := fun g h ↦ LinearMap.ext fun v ↦ by simp }⟩, e, fun g v ↦ ?_⟩
  change e (g • v) = e (g • e.symm (e v))
  rw [LinearEquiv.symm_apply_apply]

/-- The inverse of an equivariant linear isomorphism is equivariant. -/
theorem symm_smul_of_smul {G 𝕜 A B : Type*} [Semiring 𝕜] [AddCommMonoid A] [Module 𝕜 A]
    [SMul G A] [AddCommMonoid B] [Module 𝕜 B] [SMul G B] {k : A ≃ₗ[𝕜] B}
    (hk : ∀ (g : G) v, k (g • v) = g • k v) (g : G) (v : B) : k.symm (g • v) = g • k.symm v := by
  rw [LinearEquiv.symm_apply_eq, hk, LinearEquiv.apply_symm_apply]

section CompIso

variable {G : Type*} [Group G] {U U' V W W' : Type*} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup U'] [Module ℂ U'] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W'] [DistribMulAction G U] [DistribMulAction G U']
  [DistribMulAction G V] [DistribMulAction G W] [DistribMulAction G W']

/-- The isomorphism `(U' ⊕ U) ⊕ V ≅ W'`, `(u', u, v) ↦ ψ(u', φ(u, v))`. -/
def compIso (ψ : (U' × W) ≃ₗ[ℂ] W') (φ : (U × V) ≃ₗ[ℂ] W) : ((U' × U) × V) ≃ₗ[ℂ] W' :=
  (LinearEquiv.prodAssoc ℂ U' U V).trans (((LinearEquiv.refl ℂ U').prodCongr φ).trans ψ)

theorem compIso_apply (ψ : (U' × W) ≃ₗ[ℂ] W') (φ : (U × V) ≃ₗ[ℂ] W) (u' : U') (u : U) (v : V) :
    compIso ψ φ ((u', u), v) = ψ (u', φ (u, v)) := rfl

theorem compIso_smul {ψ : (U' × W) ≃ₗ[ℂ] W'} (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p)
    {φ : (U × V) ≃ₗ[ℂ] W} (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (g : G) (p) :
    compIso ψ φ (g • p) = g • compIso ψ φ p := by
  obtain ⟨⟨u', u⟩, v⟩ := p
  exact (congrArg (fun w ↦ ψ (g • u', w)) (hφ g (u, v))).trans (hψ g (u', φ (u, v)))

end CompIso

/-! ### The relation defining the direct limit -/

section Rel

variable {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X] [MulAction G X]
  {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  (hy₀ : ∀ g : G, g • y₀ = y₀)

/-- The set `[S^V ∧ X, S^V ∧ Y]⁰_G`. -/
abbrev RepClasses (V : Type*) [NormedAddCommGroup V] [DistribMulAction G V] :
    Type _ :=
  PointedEquivariantHomotopyClasses G (RepSuspension G V hx₀) (RepSuspension G V hy₀) Smash.base
    Smash.base

variable {hx₀ hy₀}

variable {U U' V V' V'' W W' L L' : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
  [SMulCommClass G ℂ U]
  [NormedAddCommGroup U'] [NormedSpace ℂ U'] [FiniteDimensional ℂ U'] [DistribMulAction G U']
  [SMulCommClass G ℂ U']
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V'] [DistribMulAction G V']
  [SMulCommClass G ℂ V']
  [NormedAddCommGroup V''] [NormedSpace ℂ V''] [FiniteDimensional ℂ V''] [DistribMulAction G V'']
  [SMulCommClass G ℂ V'']
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
  [SMulCommClass G ℂ W]
  [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W'] [DistribMulAction G W']
  [SMulCommClass G ℂ W']
  [NormedAddCommGroup L] [NormedSpace ℂ L] [FiniteDimensional ℂ L] [DistribMulAction G L]
  [SMulCommClass G ℂ L]
  [NormedAddCommGroup L'] [NormedSpace ℂ L'] [FiniteDimensional ℂ L'] [DistribMulAction G L']
  [SMulCommClass G ℂ L']

/-- The stabilization map `[S^V ∧ X, S^V ∧ Y]⁰_G → [S^W ∧ X, S^W ∧ Y]⁰_G` of an isomorphism
`φ : U ⊕ V ≅ W` of complex representations. -/
def stab (φ : (U × V) ≃ₗ[ℂ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (c : RepClasses hx₀ hy₀ V) : RepClasses hx₀ hy₀ W :=
  stabClasses hx₀ hy₀ (φ.restrictScalars ℝ) hφ c

omit [SMulCommClass G ℂ U] [SMulCommClass G ℂ U'] [SMulCommClass G ℂ V] [SMulCommClass G ℂ W]
  [FiniteDimensional ℂ W'] [SMulCommClass G ℂ W'] in
theorem stab_stab {ψ : (U' × W) ≃ₗ[ℂ] W'} (hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p)
    {φ : (U × V) ≃ₗ[ℂ] W} (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (c : RepClasses hx₀ hy₀ V) :
    stab ψ hψ (stab φ hφ c) = stab (compIso ψ φ) (compIso_smul hψ hφ) c :=
  stabClasses_stabClasses _ _ _ _ _ _ (fun u'' ↦ ⟨u''.1, u''.2, fun _ ↦ rfl⟩) c

/-- **The relation of the direct limit**: `c ∈ [S^V ∧ X, S^V ∧ Y]⁰_G` and
`d ∈ [S^{V'} ∧ X, S^{V'} ∧ Y]⁰_G` are related if there are isomorphisms `φ : U ⊕ V ≅ W` and
`φ' : U' ⊕ V' ≅ W` of complex representations such that `c` and `d` have the same image in
`[S^W ∧ X, S^W ∧ Y]⁰_G`. -/
def StabRel (c : RepClasses hx₀ hy₀ V) (d : RepClasses hx₀ hy₀ V') : Prop :=
  ∃ (L U U' : ComplexModule G) (φ : (U.Space × V) ≃ₗ[ℂ] L.Space)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (φ' : (U'.Space × V') ≃ₗ[ℂ] L.Space)
    (hφ' : ∀ (g : G) p, φ' (g • p) = g • φ' p), stab φ hφ c = stab φ' hφ' d

omit [SMulCommClass G ℂ V] [SMulCommClass G ℂ V'] in
theorem StabRel.of_eq {φ : (U × V) ≃ₗ[ℂ] L} (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    {φ' : (U' × V') ≃ₗ[ℂ] L} (hφ' : ∀ (g : G) p, φ' (g • p) = g • φ' p)
    {c : RepClasses hx₀ hy₀ V} {d : RepClasses hx₀ hy₀ V'} (h : stab φ hφ c = stab φ' hφ' d) :
    StabRel c d := by
  obtain ⟨M, e, he⟩ := exists_complexModule G L
  obtain ⟨N, k, hk⟩ := exists_complexModule G U
  obtain ⟨N', k', hk'⟩ := exists_complexModule G U'
  let ε : (PUnit.{1} × L) ≃ₗ[ℂ] M.Space := LinearEquiv.uniqueProd.trans e
  have hε : ∀ (g : G) p, ε (g • p) = g • ε p := fun g p ↦ he g p.2
  let χ : (N.Space × V) ≃ₗ[ℂ] M.Space :=
    (k.symm.prodCongr (LinearEquiv.refl ℂ V)).trans (φ.trans e)
  have hχ : ∀ (g : G) p, χ (g • p) = g • χ p := fun g p ↦ by
    change e (φ (k.symm (g • p.1), g • p.2)) = g • e (φ (k.symm p.1, p.2))
    rw [symm_smul_of_smul hk, ← he, ← hφ]
    rfl
  let χ' : (N'.Space × V') ≃ₗ[ℂ] M.Space :=
    (k'.symm.prodCongr (LinearEquiv.refl ℂ V')).trans (φ'.trans e)
  have hχ' : ∀ (g : G) p, χ' (g • p) = g • χ' p := fun g p ↦ by
    change e (φ' (k'.symm (g • p.1), g • p.2)) = g • e (φ' (k'.symm p.1, p.2))
    rw [symm_smul_of_smul hk', ← he, ← hφ']
    rfl
  refine ⟨M, N, N', χ, hχ, χ', hχ', ?_⟩
  have h1 : stab ε hε (stab φ hφ c) = stab χ hχ c :=
    stabClasses_stabClasses _ _ _ _ _ _ (fun u ↦ ⟨PUnit.unit, k.symm u, fun _ ↦ rfl⟩) c
  have h2 : stab ε hε (stab φ' hφ' d) = stab χ' hχ' d :=
    stabClasses_stabClasses _ _ _ _ _ _ (fun u ↦ ⟨PUnit.unit, k'.symm u, fun _ ↦ rfl⟩) d
  rw [← h1, ← h2, h]

omit [SMulCommClass G ℂ V] in
/-- A class is related to its stabilizations. -/
theorem StabRel.stab {φ : (U × V) ≃ₗ[ℂ] W} (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (c : RepClasses hx₀ hy₀ V) : StabRel (stab φ hφ c) c :=
  StabRel.of_eq (φ := (LinearEquiv.uniqueProd : (PUnit.{1} × W) ≃ₗ[ℂ] W)) (fun _ _ ↦ rfl) hφ
    (stabClasses_eq_self _ _ (fun _ _ ↦ rfl) _)

omit [SMulCommClass G ℂ V] [SMulCommClass G ℂ V'] in
theorem StabRel.symm {c : RepClasses hx₀ hy₀ V} {d : RepClasses hx₀ hy₀ V'} (h : StabRel c d) :
    StabRel d c := by
  obtain ⟨L, U, U', φ, hφ, φ', hφ', h⟩ := h
  exact ⟨L, U', U, φ', hφ', φ, hφ, h.symm⟩

theorem StabRel.refl (c : RepClasses hx₀ hy₀ V) : StabRel c c :=
  StabRel.of_eq (φ := (LinearEquiv.uniqueProd : (PUnit.{1} × V) ≃ₗ[ℂ] V)) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) rfl

omit [SMulCommClass G ℂ V] [SMulCommClass G ℂ V''] in
theorem StabRel.trans {c : RepClasses hx₀ hy₀ V} {d : RepClasses hx₀ hy₀ V'}
    {e : RepClasses hx₀ hy₀ V''} (h : StabRel c d) (h' : StabRel d e) : StabRel c e := by
  obtain ⟨L, U, U', φ, hφ, φ', hφ', h⟩ := h
  obtain ⟨L', W, W', ψ, hψ, ψ', hψ', h'⟩ := h'
  -- Both `L` and `L'` are embedded into `K = (U' ⊕ W) ⊕ V'`, compatibly with `V'`.
  let π : (W.Space × (U'.Space × V')) ≃ₗ[ℂ] ((U'.Space × W.Space) × V') :=
    { toFun := fun p ↦ ((p.2.1, p.1), p.2.2)
      invFun := fun p ↦ (p.1.2, (p.1.1, p.2))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let α : (W.Space × L.Space) ≃ₗ[ℂ] ((U'.Space × W.Space) × V') :=
    ((LinearEquiv.refl ℂ W.Space).prodCongr φ'.symm).trans π
  let β : (U'.Space × L'.Space) ≃ₗ[ℂ] ((U'.Space × W.Space) × V') :=
    ((LinearEquiv.refl ℂ U'.Space).prodCongr ψ.symm).trans
      (LinearEquiv.prodAssoc ℂ U'.Space W.Space V').symm
  have hα' : ∀ w u v, α (w, φ' (u, v)) = ((u, w), v) := fun w u v ↦ by
    change (((φ'.symm (φ' (u, v))).1, w), (φ'.symm (φ' (u, v))).2) = _
    rw [LinearEquiv.symm_apply_apply]
  have hβ' : ∀ u w v, β (u, ψ (w, v)) = ((u, w), v) := fun u w v ↦ by
    change ((u, (ψ.symm (ψ (w, v))).1), (ψ.symm (ψ (w, v))).2) = _
    rw [LinearEquiv.symm_apply_apply]
  have hα : ∀ (g : G) p, α (g • p) = g • α p := by
    rintro g ⟨w, l⟩
    obtain ⟨⟨u, v⟩, rfl⟩ := φ'.surjective l
    rw [Prod.smul_mk, ← hφ']
    exact (hα' (g • w) (g • u) (g • v)).trans (congrArg (g • ·) (hα' w u v)).symm
  have hβ : ∀ (g : G) p, β (g • p) = g • β p := by
    rintro g ⟨u, l⟩
    obtain ⟨⟨w, v⟩, rfl⟩ := ψ.surjective l
    rw [Prod.smul_mk, ← hψ]
    exact (hβ' (g • u) (g • w) (g • v)).trans (congrArg (g • ·) (hβ' u w v)).symm
  refine StabRel.of_eq (compIso_smul hα hφ) (compIso_smul hβ hψ') ?_
  rw [← stab_stab hα hφ, ← stab_stab hβ hψ', h, ← h', stab_stab, stab_stab]
  refine stabClasses_congr _ _ _ _ (fun p ↦ ⟨(p.2, p.1), fun v ↦ ?_⟩) d
  exact (hα' p.1 p.2 v).trans (hβ' p.2 p.1 v).symm

/-! ### The direct limit -/

variable (hx₀ hy₀) in
/-- The setoid on the pairs of a representation `M` on some `ℂⁿ` and an element of
`[S^M ∧ X, S^M ∧ Y]⁰_G`. -/
def stabSetoid : Setoid (Σ M : ComplexModule G, RepClasses hx₀ hy₀ M.Space) where
  r p q := StabRel p.2 q.2
  iseqv := ⟨fun p ↦ StabRel.refl p.2, StabRel.symm, StabRel.trans⟩

variable (hx₀ hy₀) in
/-- **The set `ω₀ᴳ(X; Y)` of stable maps** of pointed `G`-spaces (T. tom Dieck, *Transformation
Groups*, p. 140): the direct limit of the sets `[S^V ∧ X, S^V ∧ Y]⁰_G` over the complex
representations `V` of `G`. -/
def StableClasses : Type _ := Quotient (stabSetoid hx₀ hy₀)

theorem exists_stab_complexModule (c : RepClasses hx₀ hy₀ V) :
    ∃ p : Σ M : ComplexModule G, RepClasses hx₀ hy₀ M.Space, StabRel p.2 c := by
  obtain ⟨M, e, he⟩ := exists_complexModule G V
  let φ : (PUnit.{1} × V) ≃ₗ[ℂ] M.Space := LinearEquiv.uniqueProd.trans e
  exact ⟨⟨M, stab φ (fun g p ↦ he g p.2) c⟩, StabRel.stab _ c⟩

/-- **The element of `ω₀ᴳ(X; Y)` represented by** an element of `[S^V ∧ X, S^V ∧ Y]⁰_G`. -/
def stableClass (c : RepClasses hx₀ hy₀ V) : StableClasses hx₀ hy₀ :=
  Quotient.mk _ (exists_stab_complexModule c).choose

/-- Two classes represent the same stable map if and only if they agree after stabilization. -/
theorem stableClass_eq_iff {c : RepClasses hx₀ hy₀ V} {d : RepClasses hx₀ hy₀ V'} :
    stableClass c = stableClass d ↔ StabRel c d := by
  have hc := (exists_stab_complexModule c).choose_spec
  have hd := (exists_stab_complexModule d).choose_spec
  refine Quotient.eq.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact hc.symm.trans (StabRel.trans h hd)
  · exact hc.trans (h.trans hd.symm)

/-- A class and its stabilizations represent the same stable map. -/
theorem stableClass_stab {φ : (U × V) ≃ₗ[ℂ] W} (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (c : RepClasses hx₀ hy₀ V) : stableClass (stab φ hφ c) = stableClass c :=
  stableClass_eq_iff.2 (StabRel.stab hφ c)

/-- Each stable map is represented over some representation. -/
theorem exists_stableClass_eq (z : StableClasses hx₀ hy₀) :
    ∃ (M : ComplexModule G) (c : RepClasses hx₀ hy₀ M.Space), stableClass c = z := by
  induction z using Quotient.inductionOn with
  | h p => exact ⟨p.1, p.2, Quotient.sound (exists_stab_complexModule p.2).choose_spec⟩

/-- **The universal property of the direct limit**: a family of maps `F_M` on the sets
`[S^M ∧ X, S^M ∧ Y]⁰_G` which is compatible with the stabilization maps defines a map on
`ω₀ᴳ(X; Y)`. -/
def StableClasses.lift {T : Type*} (F : ∀ M : ComplexModule G, RepClasses hx₀ hy₀ M.Space → T)
    (hF : ∀ (U M L : ComplexModule G) (φ : (U.Space × M.Space) ≃ₗ[ℂ] L.Space)
      (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (c), F L (stab φ hφ c) = F M c) :
    StableClasses hx₀ hy₀ → T :=
  Quotient.lift (fun p ↦ F p.1 p.2) fun p q h ↦ by
    obtain ⟨L, U, U', φ, hφ, φ', hφ', h⟩ := h
    rw [← hF _ _ _ φ hφ, ← hF _ _ _ φ' hφ', h]

theorem StableClasses.lift_stableClass {T : Type*}
    (F : ∀ M : ComplexModule G, RepClasses hx₀ hy₀ M.Space → T)
    (hF : ∀ (U M L : ComplexModule G) (φ : (U.Space × M.Space) ≃ₗ[ℂ] L.Space)
      (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (c), F L (stab φ hφ c) = F M c)
    (M : ComplexModule G) (c : RepClasses hx₀ hy₀ M.Space) :
    StableClasses.lift F hF (stableClass c) = F M c := by
  have h : (stableClass c : StableClasses hx₀ hy₀) =
      Quotient.mk (stabSetoid hx₀ hy₀) ⟨M, c⟩ :=
    Quotient.sound (exists_stab_complexModule c).choose_spec
  rw [h]
  rfl

end Rel

end TopComb
