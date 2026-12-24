module

public import TopComb.EquivariantHomotopy.StableTheory.SpherePinch
public import TopComb.EquivariantHomotopy.Stable.Graded

/-!
# The abelian group of stable equivariant homotopy classes

Let `G` be a group and let `X`, `Y` be pointed `G`-spaces. For a complex representation of the form
`ℂ ⊕ V` with trivial action on `ℂ`, the homotopy set `[S^{ℂ ⊕ V} ∧ X, S^{ℂ ⊕ V} ∧ Y]⁰_G` is an
abelian group, and the stabilization maps between these groups are homomorphisms
(`TopComb.stab_add`). Therefore the direct limit `ω₀ᴳ(X; Y)` is an abelian group
(`TopComb.StableClasses.instAddCommGroup`), and the map which sends a homotopy class to the stable
class which it represents is a homomorphism (`TopComb.stableClass_add`). See T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 140.

The maps induced by pointed `G`-maps of `X` and `Y` and the suspension maps `σ_A` are homomorphisms
(`TopComb.StableClasses.mapHom`, `TopComb.StableClasses.suspendHom`).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

/-! ### The trivial complex line -/

/-- The complex numbers with the trivial action of `G`. -/
def TrivialLine (_ : Type*) : Type := ℂ

namespace TrivialLine

variable {G : Type*}

instance : NormedAddCommGroup (TrivialLine G) := inferInstanceAs (NormedAddCommGroup ℂ)

instance : NormedSpace ℂ (TrivialLine G) := inferInstanceAs (NormedSpace ℂ ℂ)

instance : FiniteDimensional ℂ (TrivialLine G) := inferInstanceAs (FiniteDimensional ℂ ℂ)

instance [Group G] : DistribMulAction G (TrivialLine G) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance [Group G] : SMulCommClass G ℂ (TrivialLine G) := ⟨fun _ _ _ ↦ rfl⟩

end TrivialLine

variable {G : Type*} [Group G]

section Split

variable (G) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The isomorphism `ℝ ⊕ (ℝ ⊕ V) ≅ ℂ ⊕ V`, `(r, s, v) ↦ (r + i s, v)`. -/
def lineSplit : (TrivialRep G 1 × (TrivialRep G 1 × V)) ≃ₗ[ℝ] (TrivialLine G × V) where
  toFun p := ((⟨p.1 0, p.2.1 0⟩ : ℂ), p.2.2)
  invFun q := (fun _ ↦ Complex.re q.1, (fun _ ↦ Complex.im q.1, q.2))
  map_add' _ _ := rfl
  map_smul' c p := by
    refine Prod.ext (Complex.ext ?_ ?_) rfl
    · change c * p.1 0 = ((c : ℂ) * (⟨p.1 0, p.2.1 0⟩ : ℂ)).re
      simp
    · change c * p.2.1 0 = ((c : ℂ) * (⟨p.1 0, p.2.1 0⟩ : ℂ)).im
      simp
  left_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
    · funext i
      rw [Subsingleton.elim i 0]
  right_inv _ := rfl

theorem lineSplit_smul [DistribMulAction G V] (g : G) (p) :
    lineSplit G V (g • p) = g • lineSplit G V p := rfl

variable [FiniteDimensional ℂ V] [DistribMulAction G V]

/-- The pinch of `S^{ℂ ⊕ V}` in the direction of the real axis of `ℂ`. -/
def complexPinch : Pinch G (∞ : OnePoint (TrivialLine G × V)) :=
  (linePinch G).extend (lineSplit G V) (lineSplit_smul G V)

theorem complexPinch_left_coe (z : TrivialLine G) (v : V) :
    (complexPinch G V).left.1 (((z, v) : TrivialLine G × V) : OnePoint (TrivialLine G × V)) =
      ((linePinch G).left.1
        (OnePoint.some (X := TrivialRep G 1) fun _ ↦ Complex.re z)).elim ∞
          fun r ↦ ((((⟨r 0, Complex.im z⟩ : ℂ), v) : TrivialLine G × V) :
            OnePoint (TrivialLine G × V)) :=
  sphereExtend_coe (lineSplit G V) (lineSplit_smul G V) _ (fun _ ↦ Complex.re z)
    (fun _ ↦ Complex.im z, v)

theorem complexPinch_right_coe (z : TrivialLine G) (v : V) :
    (complexPinch G V).right.1 (((z, v) : TrivialLine G × V) : OnePoint (TrivialLine G × V)) =
      ((linePinch G).right.1
        (OnePoint.some (X := TrivialRep G 1) fun _ ↦ Complex.re z)).elim ∞
          fun r ↦ ((((⟨r 0, Complex.im z⟩ : ℂ), v) : TrivialLine G × V) :
            OnePoint (TrivialLine G × V)) :=
  sphereExtend_coe (lineSplit G V) (lineSplit_smul G V) _ (fun _ ↦ Complex.re z)
    (fun _ ↦ Complex.im z, v)

end Split

section Classes

variable {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  {hx₀ : ∀ g : G, g • x₀ = x₀} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  {hy₀ : ∀ g : G, g • y₀ = y₀}

/-! ### Stabilization and sums -/

section RealStab

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [DistribMulAction G U] [DistribMulAction G V] [DistribMulAction G W]

theorem translate_mk_onePoint (φ : (U × V) ≃ₗ[ℝ] W) (u : U) (v : OnePoint V) (x : X) :
    translate hx₀ φ u (Smash.mk v x) = Smash.mk (sphereAdd φ ((u : OnePoint U), v)) x :=
  sphereSumHomeomorph_mk hx₀ φ (u : OnePoint U) v x

/-- **The stabilization maps are additive** for pinches of `S^V` and `S^W` which correspond to each
other under `φ : U ⊕ V ≅ W`. -/
theorem stabClasses_pinchAddClasses (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (P : Pinch G (∞ : OnePoint V)) (P' : Pinch G (∞ : OnePoint W))
    (hl : ∀ (u : U) (v : V), P'.left.1 (φ (u, v) : OnePoint W) =
      sphereAdd φ ((u : OnePoint U), P.left.1 (v : OnePoint V)))
    (hr : ∀ (u : U) (v : V), P'.right.1 (φ (u, v) : OnePoint W) =
      sphereAdd φ ((u : OnePoint U), P.right.1 (v : OnePoint V)))
    (c d : PointedEquivariantHomotopyClasses G (RepSuspension G V hx₀) (RepSuspension G V hy₀)
      Smash.base Smash.base) :
    stabClasses hx₀ hy₀ φ hφ (pinchAddClasses P OnePoint.isClosed_infty Smash.smul_base c d) =
      pinchAddClasses P' OnePoint.isClosed_infty Smash.smul_base (stabClasses hx₀ hy₀ φ hφ c)
        (stabClasses hx₀ hy₀ φ hφ d) := by
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
  refine congrArg PointedEquivariantHomotopyClasses.mk
    (eq_stabMap_of_translate hx₀ hy₀ φ hφ _ fun u z ↦ ?_).symm
  induction z using RepSuspension.induction with
  | hbase =>
    rw [translate_base, (pinchAdd P' _ _ _ _).2, (pinchAdd P _ _ _ _).2, translate_base]
  | hmk v x =>
    rw [translate_mk]
    rcases P.disj (v : OnePoint V) with h | h
    · rw [pinchAdd_of_left P' _ _ _ _ (by rw [hl, h, sphereAdd_infty_right]),
        pinchAdd_of_left P _ _ _ _ h, hr, ← translate_mk_onePoint, stabMap_translate]
    · rw [pinchAdd_of_right P' _ _ _ _ (by rw [hr, h, sphereAdd_infty_right]),
        pinchAdd_of_right P _ _ _ _ h, hl, ← translate_mk_onePoint, stabMap_translate]

theorem stabClasses_zeroClass (φ : (U × V) ≃ₗ[ℝ] W) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) :
    stabClasses hx₀ hy₀ φ hφ (zeroClass Smash.base Smash.smul_base) =
      zeroClass Smash.base Smash.smul_base :=
  congrArg PointedEquivariantHomotopyClasses.mk
    (eq_stabMap_of_translate hx₀ hy₀ φ hφ _ fun u _ ↦ (translate_base hy₀ φ u).symm).symm

end RealStab

variable {U U' V V' W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U] [DistribMulAction G U]
  [SMulCommClass G ℂ U]
  [NormedAddCommGroup U'] [NormedSpace ℂ U'] [FiniteDimensional ℂ U'] [DistribMulAction G U']
  [SMulCommClass G ℂ U']
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V'] [DistribMulAction G V']
  [SMulCommClass G ℂ V']
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [DistribMulAction G W]
  [SMulCommClass G ℂ W]

/-- The abelian group `[S^{ℂ ⊕ V} ∧ X, S^{ℂ ⊕ V} ∧ Y]⁰_G`. -/
instance instAddCommGroupRepClasses : AddCommGroup (RepClasses hx₀ hy₀ (TrivialLine G × V)) :=
  repAddCommGroup (lineSplit G V) (lineSplit_smul G V) hx₀ Smash.smul_base

omit [SMulCommClass G ℂ V] in
theorem repClasses_add_def (c d : RepClasses hx₀ hy₀ (TrivialLine G × V)) :
    c + d = pinchAddClasses (complexPinch G V) OnePoint.isClosed_infty Smash.smul_base c d := rfl

omit [SMulCommClass G ℂ V] in
theorem repClasses_zero_def :
    (0 : RepClasses hx₀ hy₀ (TrivialLine G × V)) = zeroClass Smash.base Smash.smul_base := rfl

/-- The isomorphism `U ⊕ (ℂ ⊕ V) ≅ ℂ ⊕ W`, `(u, z, v) ↦ (z, φ(u, v))`. -/
def lineIso (φ : (U × V) ≃ₗ[ℂ] W) : (U × (TrivialLine G × V)) ≃ₗ[ℂ] (TrivialLine G × W) where
  toFun p := (p.2.1, φ (p.1, p.2.2))
  invFun q := ((φ.symm q.2).1, (q.1, (φ.symm q.2).2))
  map_add' p q := Prod.ext rfl (φ.map_add (p.1, p.2.2) (q.1, q.2.2))
  map_smul' c p := Prod.ext rfl (φ.map_smul c (p.1, p.2.2))
  left_inv p := by
    change ((φ.symm (φ (p.1, p.2.2))).1, (p.2.1, (φ.symm (φ (p.1, p.2.2))).2)) = p
    rw [LinearEquiv.symm_apply_apply]
  right_inv q := Prod.ext rfl (φ.apply_symm_apply q.2)

omit [FiniteDimensional ℂ U] [SMulCommClass G ℂ U] [FiniteDimensional ℂ V]
  [SMulCommClass G ℂ V] [FiniteDimensional ℂ W] [SMulCommClass G ℂ W] in
theorem lineIso_smul {φ : (U × V) ≃ₗ[ℂ] W} (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (g : G) (p) :
    lineIso (G := G) φ (g • p) = g • lineIso φ p :=
  Prod.ext rfl (hφ g (p.1, p.2.2))

omit [SMulCommClass G ℂ U] [SMulCommClass G ℂ V] [SMulCommClass G ℂ W] in
/-- The stabilization maps `[S^{ℂ ⊕ V} ∧ X, S^{ℂ ⊕ V} ∧ Y]⁰_G → [S^{ℂ ⊕ W} ∧ X, S^{ℂ ⊕ W} ∧ Y]⁰_G`
are homomorphisms. -/
theorem stab_add {φ : (U × V) ≃ₗ[ℂ] W} (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (c d : RepClasses hx₀ hy₀ (TrivialLine G × V)) :
    stab (lineIso φ) (lineIso_smul hφ) (c + d) =
      stab (lineIso φ) (lineIso_smul hφ) c + stab (lineIso φ) (lineIso_smul hφ) d := by
  refine stabClasses_pinchAddClasses ((lineIso φ).restrictScalars ℝ) (lineIso_smul hφ)
    (complexPinch G V) (complexPinch G W) (fun u p ↦ ?_) (fun u p ↦ ?_) c d
  · refine (complexPinch_left_coe G W p.1 (φ (u, p.2))).trans ?_
    rw [complexPinch_left_coe G V p.1 p.2]
    generalize (linePinch G).left.1 _ = r
    cases r <;> rfl
  · refine (complexPinch_right_coe G W p.1 (φ (u, p.2))).trans ?_
    rw [complexPinch_right_coe G V p.1 p.2]
    generalize (linePinch G).right.1 _ = r
    cases r <;> rfl

/-- The stabilization map `[S^V ∧ X, S^V ∧ Y]⁰_G → [S^{ℂ ⊕ V} ∧ X, S^{ℂ ⊕ V} ∧ Y]⁰_G`. -/
def toLine (c : RepClasses hx₀ hy₀ V) : RepClasses hx₀ hy₀ (TrivialLine G × V) :=
  stab (LinearEquiv.refl ℂ (TrivialLine G × V)) (fun _ _ ↦ rfl) c

omit [SMulCommClass G ℂ U] [SMulCommClass G ℂ V] [SMulCommClass G ℂ W] in
theorem stab_toLine {φ : (U × V) ≃ₗ[ℂ] W} (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)
    (c : RepClasses hx₀ hy₀ V) :
    stab (lineIso φ) (lineIso_smul hφ) (toLine c) = toLine (stab φ hφ c) := by
  let χ := compIso (LinearEquiv.refl ℂ (TrivialLine G × W)) φ
  have hχ := compIso_smul (G := G) (ψ := LinearEquiv.refl ℂ (TrivialLine G × W))
    (fun _ _ ↦ rfl) hφ
  refine (stabClasses_stabClasses _ _ _ _ (χ.restrictScalars ℝ) hχ
    (fun u ↦ ⟨u.2, u.1, fun _ ↦ rfl⟩) c).trans ?_
  exact (stabClasses_stabClasses _ _ _ _ (χ.restrictScalars ℝ) hχ
    (fun u ↦ ⟨u.1, u.2, fun _ ↦ rfl⟩) c).symm

theorem stableClass_toLine (c : RepClasses hx₀ hy₀ V) :
    stableClass (toLine c) = stableClass c :=
  stableClass_stab _ c

/-! ### Equality of stable classes over a fixed representation -/

/-- Two elements of `[S^V ∧ X, S^V ∧ Y]⁰_G` which represent the same stable map become equal in
`[S^{U ⊕ V} ∧ X, S^{U ⊕ V} ∧ Y]⁰_G` for some complex representation `U`. -/
theorem exists_stab_eq {c d : RepClasses hx₀ hy₀ V} (h : stableClass c = stableClass d) :
    ∃ U : ComplexModule G, stab (LinearEquiv.refl ℂ (U.Space × V)) (fun _ _ ↦ rfl) c =
      stab (LinearEquiv.refl ℂ (U.Space × V)) (fun _ _ ↦ rfl) d := by
  obtain ⟨L, U, U', φ, hφ, φ', hφ', h⟩ := stableClass_eq_iff.1 h
  refine ⟨L, ?_⟩
  -- For each isomorphism `θ : T ⊕ V ≅ L` the class `c` has the same image in `V ⊕ L` under
  -- `(t, φ(u, v))` and under the exchange `L ⊕ V ≅ V ⊕ L`.
  have key : ∀ (T : ComplexModule G) (θ : (T.Space × V) ≃ₗ[ℂ] L.Space)
      (hθ : ∀ (g : G) p, θ (g • p) = g • θ p) (e : RepClasses hx₀ hy₀ V),
      stab (LinearEquiv.refl ℂ (V × L.Space)) (fun _ _ ↦ rfl) (stab θ hθ e) =
        stab (LinearEquiv.prodComm ℂ L.Space V) (fun _ _ ↦ rfl) e := by
    intro T θ hθ e
    let χ : (L.Space × V) ≃ₗ[ℂ] (V × L.Space) :=
      { toFun := fun p ↦ ((θ.symm p.1).2, θ ((θ.symm p.1).1, p.2))
        invFun := fun q ↦ (θ ((θ.symm q.2).1, q.1), (θ.symm q.2).2)
        map_add' := fun p q ↦ by
          rw [Prod.fst_add, Prod.snd_add, map_add]
          exact Prod.ext rfl (θ.map_add ((θ.symm p.1).1, p.2) ((θ.symm q.1).1, q.2))
        map_smul' := fun a p ↦ by
          rw [Prod.smul_fst, Prod.smul_snd, map_smul]
          exact Prod.ext rfl (θ.map_smul a ((θ.symm p.1).1, p.2))
        left_inv := fun p ↦ by
          simp only [LinearEquiv.symm_apply_apply]
          exact Prod.ext (θ.apply_symm_apply p.1) rfl
        right_inv := fun q ↦ by
          simp only [LinearEquiv.symm_apply_apply]
          exact Prod.ext rfl (θ.apply_symm_apply q.2) }
    have hχ' : ∀ t v v', χ (θ (t, v), v') = (v, θ (t, v')) := fun t v v' ↦ by
      change ((θ.symm (θ (t, v))).2, θ ((θ.symm (θ (t, v))).1, v')) = _
      rw [LinearEquiv.symm_apply_apply]
    have hχ : ∀ (g : G) p, χ (g • p) = g • χ p := by
      rintro g ⟨l, v'⟩
      obtain ⟨⟨t, v⟩, rfl⟩ := θ.surjective l
      rw [Prod.smul_mk, ← hθ]
      have h1 : g • ((v, θ (t, v')) : V × L.Space) = (g • v, θ (g • t, g • v')) :=
        Prod.ext rfl (hθ g (t, v')).symm
      exact (hχ' (g • t) (g • v) (g • v')).trans
        ((congrArg (g • ·) (hχ' t v v')).trans h1).symm
    refine Eq.trans ?_ (stabClasses_eq_of_complex χ (LinearEquiv.prodComm ℂ L.Space V) hχ
      (fun _ _ ↦ rfl) e)
    refine stabClasses_stabClasses _ _ _ _ (χ.restrictScalars ℝ) hχ (fun l ↦ ?_) e
    obtain ⟨⟨t, v⟩, rfl⟩ := θ.surjective l
    exact ⟨v, t, hχ' t v⟩
  have h1 : stab (LinearEquiv.prodComm ℂ L.Space V) (fun _ _ ↦ rfl) c =
      stab (LinearEquiv.prodComm ℂ L.Space V) (fun _ _ ↦ rfl) d := by
    rw [← key U φ hφ, ← key U' φ' hφ', h]
  have h2 : ∀ e : RepClasses hx₀ hy₀ V,
      stab ((LinearEquiv.uniqueProd : (PUnit.{1} × (V × L.Space)) ≃ₗ[ℂ] _).trans
        (LinearEquiv.prodComm ℂ V L.Space)) (fun (_ : G) _ ↦ rfl)
          (stab (LinearEquiv.prodComm ℂ L.Space V) (fun _ _ ↦ rfl) e) =
        stab (LinearEquiv.refl ℂ (L.Space × V)) (fun _ _ ↦ rfl) e := fun e ↦
    stabClasses_stabClasses _ _ _ _ _ _ (fun l ↦ ⟨PUnit.unit, l, fun _ ↦ rfl⟩) e
  rw [← h2, h1, h2]

omit [SMulCommClass G ℂ U] [SMulCommClass G ℂ U'] [SMulCommClass G ℂ V] [FiniteDimensional ℂ W]
  [SMulCommClass G ℂ W] in
/-- If `c` and `d` become equal after suspension with `S^U`, then they also become equal after
suspension with `S^{U'}` for each representation `U'` which contains `U` as a summand. -/
theorem stab_eq_of_stab_eq {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]
    [FiniteDimensional ℂ T] [DistribMulAction G T] {c d : RepClasses hx₀ hy₀ V}
    (h : stab (LinearEquiv.refl ℂ (U × V)) (fun _ _ ↦ rfl) c =
      stab (LinearEquiv.refl ℂ (U × V)) (fun _ _ ↦ rfl) d)
    (α : (T × U) ≃ₗ[ℂ] U') (hα : ∀ (g : G) p, α (g • p) = g • α p) {φ : (U' × V) ≃ₗ[ℂ] W}
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) : stab φ hφ c = stab φ hφ d := by
  let ψ : (T × (U × V)) ≃ₗ[ℂ] W :=
    (LinearEquiv.prodAssoc ℂ T U V).symm.trans ((α.prodCongr (LinearEquiv.refl ℂ V)).trans φ)
  have hψ : ∀ (g : G) p, ψ (g • p) = g • ψ p := fun g p ↦
    (congrArg (fun u ↦ φ (u, g • p.2.2)) (hα g (p.1, p.2.1))).trans (hφ g (α (p.1, p.2.1), p.2.2))
  have h1 : ∀ e : RepClasses hx₀ hy₀ V,
      stab ψ hψ (stab (LinearEquiv.refl ℂ (U × V)) (fun _ _ ↦ rfl) e) = stab φ hφ e := fun e ↦ by
    refine stabClasses_stabClasses _ _ _ _ _ _ (fun u ↦ ?_) e
    obtain ⟨⟨t, u⟩, rfl⟩ := α.surjective u
    exact ⟨t, u, fun _ ↦ rfl⟩
  rw [← h1, h, h1]

/-- Two stable maps are represented over a common representation; more generally each pair of
representations `M`, `M'` is contained in a representation `N`. -/
theorem exists_common_complexModule (M M' : ComplexModule G) :
    ∃ (N : ComplexModule G) (φ : (M'.Space × M.Space) ≃ₗ[ℂ] N.Space)
      (φ' : (M.Space × M'.Space) ≃ₗ[ℂ] N.Space),
      (∀ (g : G) p, φ (g • p) = g • φ p) ∧ ∀ (g : G) p, φ' (g • p) = g • φ' p := by
  obtain ⟨N, e, he⟩ := exists_complexModule G (M'.Space × M.Space)
  exact ⟨N, e, (LinearEquiv.prodComm ℂ M.Space M'.Space).trans e, he, fun g p ↦ he g (p.2, p.1)⟩

theorem StableClasses.exists_common₂ (z w : StableClasses hx₀ hy₀) :
    ∃ (M : ComplexModule G) (c d : RepClasses hx₀ hy₀ M.Space),
      stableClass c = z ∧ stableClass d = w := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨M', d, rfl⟩ := exists_stableClass_eq w
  obtain ⟨N, φ, φ', hφ, hφ'⟩ := exists_common_complexModule M M'
  exact ⟨N, stab φ hφ c, stab φ' hφ' d, stableClass_stab hφ c, stableClass_stab hφ' d⟩

theorem StableClasses.exists_common₃ (z₁ z₂ z₃ : StableClasses hx₀ hy₀) :
    ∃ (M : ComplexModule G) (c₁ c₂ c₃ : RepClasses hx₀ hy₀ M.Space),
      stableClass c₁ = z₁ ∧ stableClass c₂ = z₂ ∧ stableClass c₃ = z₃ := by
  obtain ⟨M, c, d, rfl, rfl⟩ := exists_common₂ z₁ z₂
  obtain ⟨M', e, rfl⟩ := exists_stableClass_eq z₃
  obtain ⟨N, φ, φ', hφ, hφ'⟩ := exists_common_complexModule M M'
  exact ⟨N, stab φ hφ c, stab φ hφ d, stab φ' hφ' e, stableClass_stab hφ c, stableClass_stab hφ d,
    stableClass_stab hφ' e⟩

/-! ### The sum of two stable maps -/

theorem stableClass_toLine_add_stab {φ : (U × V) ≃ₗ[ℂ] W}
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (c d : RepClasses hx₀ hy₀ V) :
    stableClass (toLine (stab φ hφ c) + toLine (stab φ hφ d)) =
      stableClass (toLine c + toLine d) := by
  rw [← stab_toLine hφ, ← stab_toLine hφ, ← stab_add hφ, stableClass_stab]

theorem stableClass_toLine_add_congr_same {c c' d d' : RepClasses hx₀ hy₀ V}
    (h : stableClass c = stableClass c') (h' : stableClass d = stableClass d') :
    stableClass (toLine c + toLine d) = stableClass (toLine c' + toLine d') := by
  obtain ⟨U, hU⟩ := exists_stab_eq h
  obtain ⟨U', hU'⟩ := exists_stab_eq h'
  have hr : ∀ (g : G) p, LinearEquiv.refl ℂ ((U'.Space × U.Space) × V) (g • p) =
    g • LinearEquiv.refl ℂ ((U'.Space × U.Space) × V) p := fun _ _ ↦ rfl
  rw [← stableClass_toLine_add_stab hr c d, ← stableClass_toLine_add_stab hr c' d',
    stab_eq_of_stab_eq hU (LinearEquiv.refl ℂ (U'.Space × U.Space)) (fun _ _ ↦ rfl) hr,
    stab_eq_of_stab_eq hU' (LinearEquiv.prodComm ℂ U.Space U'.Space) (fun _ _ ↦ rfl) hr]

/-- The stable class of the sum of two representatives depends only on their stable classes. -/
theorem stableClass_toLine_add_congr {c d : RepClasses hx₀ hy₀ V} {c' d' : RepClasses hx₀ hy₀ V'}
    (h : stableClass c = stableClass c') (h' : stableClass d = stableClass d') :
    stableClass (toLine c + toLine d) = stableClass (toLine c' + toLine d') := by
  have h1 : ∀ (g : G) p, LinearEquiv.refl ℂ (V' × V) (g • p) =
    g • LinearEquiv.refl ℂ (V' × V) p := fun _ _ ↦ rfl
  have h2 : ∀ (g : G) p, LinearEquiv.prodComm ℂ V V' (g • p) =
    g • LinearEquiv.prodComm ℂ V V' p := fun _ _ ↦ rfl
  rw [← stableClass_toLine_add_stab h1 c d, ← stableClass_toLine_add_stab h2 c' d']
  refine stableClass_toLine_add_congr_same ?_ ?_ <;> rw [stableClass_stab, stableClass_stab] <;>
  assumption

namespace StableClasses

/-- The sum of two stable maps: both are represented over a common representation `M`, and then
their suspensions are added in the group `[S^{ℂ ⊕ M} ∧ X, S^{ℂ ⊕ M} ∧ Y]⁰_G`. -/
instance : Add (StableClasses hx₀ hy₀) where
  add z w := stableClass (toLine (exists_common₂ z w).choose_spec.choose +
    toLine (exists_common₂ z w).choose_spec.choose_spec.choose)

end StableClasses

theorem stableClass_toLine_add (c d : RepClasses hx₀ hy₀ V) :
    stableClass (toLine c + toLine d) = stableClass c + stableClass d := by
  have h := (StableClasses.exists_common₂ (stableClass c)
    (stableClass d)).choose_spec.choose_spec.choose_spec
  exact stableClass_toLine_add_congr h.1.symm h.2.symm

/-- **The map to the direct limit is additive**: for `c, d ∈ [S^{ℂ ⊕ V} ∧ X, S^{ℂ ⊕ V} ∧ Y]⁰_G` the
class `c + d` represents the sum of the stable maps represented by `c` and `d`. -/
theorem stableClass_add (c d : RepClasses hx₀ hy₀ (TrivialLine G × V)) :
    stableClass (c + d) = stableClass c + stableClass d := by
  have h1 : ∀ (g : G) p, LinearEquiv.refl ℂ (TrivialLine G × V) (g • p) =
    g • LinearEquiv.refl ℂ (TrivialLine G × V) p := fun _ _ ↦ rfl
  have h : ∀ e : RepClasses hx₀ hy₀ (TrivialLine G × V), toLine e =
      stab (lineIso (LinearEquiv.refl ℂ (TrivialLine G × V))) (lineIso_smul h1) e := fun e ↦
    stabClasses_eq_of_complex (LinearEquiv.refl ℂ (TrivialLine G × (TrivialLine G × V)))
      (lineIso (LinearEquiv.refl ℂ (TrivialLine G × V))) (fun _ _ ↦ rfl) (lineIso_smul h1) e
  rw [← stableClass_toLine_add, h, h, ← stab_add h1, stableClass_stab]

theorem stableClass_zeroClass_eq :
    (stableClass (zeroClass Smash.base Smash.smul_base : RepClasses hx₀ hy₀ V) :
      StableClasses hx₀ hy₀) =
      stableClass (zeroClass Smash.base Smash.smul_base : RepClasses hx₀ hy₀ V') := by
  have h1 : ∀ (g : G) p, LinearEquiv.refl ℂ (V' × V) (g • p) =
    g • LinearEquiv.refl ℂ (V' × V) p := fun _ _ ↦ rfl
  have h2 : ∀ (g : G) p, LinearEquiv.prodComm ℂ V V' (g • p) =
    g • LinearEquiv.prodComm ℂ V V' p := fun _ _ ↦ rfl
  rw [← stableClass_stab h1, ← stableClass_stab h2]
  exact congrArg stableClass ((stabClasses_zeroClass _ h1).trans (stabClasses_zeroClass _ h2).symm)

namespace StableClasses

/-- The stable class of the constant map. -/
instance : Zero (StableClasses hx₀ hy₀) where
  zero := stableClass (0 : RepClasses hx₀ hy₀ (TrivialLine G × PUnit.{1}))

theorem _root_.TopComb.stableClass_zeroClass :
    stableClass (zeroClass Smash.base Smash.smul_base : RepClasses hx₀ hy₀ V) =
      (0 : StableClasses hx₀ hy₀) :=
  stableClass_zeroClass_eq

theorem _root_.TopComb.stableClass_zero :
    stableClass (0 : RepClasses hx₀ hy₀ (TrivialLine G × V)) = (0 : StableClasses hx₀ hy₀) :=
  stableClass_zeroClass

theorem exists_neg (z : StableClasses hx₀ hy₀) : ∃ w, w + z = 0 := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  refine ⟨stableClass (-toLine c), ?_⟩
  rw [← stableClass_toLine c, ← stableClass_add, neg_add_cancel, stableClass_zero]

instance : Neg (StableClasses hx₀ hy₀) where
  neg z := (exists_neg z).choose

/-- **The abelian group `ω₀ᴳ(X; Y)`** (T. tom Dieck, *Transformation Groups*, p. 140). -/
instance instAddCommGroup : AddCommGroup (StableClasses hx₀ hy₀) :=
  { AddGroup.ofLeftAxioms (G := StableClasses hx₀ hy₀)
      (fun z₁ z₂ z₃ ↦ by
        obtain ⟨M, c₁, c₂, c₃, rfl, rfl, rfl⟩ := exists_common₃ z₁ z₂ z₃
        rw [← stableClass_toLine c₁, ← stableClass_toLine c₂, ← stableClass_toLine c₃,
          ← stableClass_add, ← stableClass_add, ← stableClass_add, ← stableClass_add, add_assoc])
      (fun z ↦ by
        obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
        rw [← stableClass_toLine c, ← stableClass_zero (V := M.Space), ← stableClass_add,
          zero_add])
      fun z ↦ (exists_neg z).choose_spec with
    add_comm := fun z w ↦ by
      obtain ⟨M, c, d, rfl, rfl⟩ := exists_common₂ z w
      rw [← stableClass_toLine c, ← stableClass_toLine d, ← stableClass_add, ← stableClass_add,
        add_comm] }

end StableClasses

/-- The homomorphism `[S^{ℂ ⊕ V} ∧ X, S^{ℂ ⊕ V} ∧ Y]⁰_G → ω₀ᴳ(X; Y)`. -/
def stableClassHom (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [DistribMulAction G V] [SMulCommClass G ℂ V] :
    RepClasses hx₀ hy₀ (TrivialLine G × V) →+ StableClasses hx₀ hy₀ where
  toFun := stableClass
  map_zero' := stableClass_zero
  map_add' := stableClass_add

theorem stableClass_neg (c : RepClasses hx₀ hy₀ (TrivialLine G × V)) :
    stableClass (-c) = -stableClass c := (stableClassHom (hx₀ := hx₀) (hy₀ := hy₀) V).map_neg c

end Classes

end TopComb
