module

public import TopComb.BurnsideRing.PowerOperations.PowerQuotient

/-!
# Operations of the Burnside rings of the symmetric groups

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV §2, pp. 246–247. Let `S_r` be the
symmetric group of `{0, …, r - 1}`.

* `BurnsideRing.symmetricAction : A(S_r) → A(G) → A(G)`, `(a, b) ↦ a · b`, induced by
  `(M, X) ↦ (M × X^r)/S_r` (`symmetricAction_classOf`).
* `BurnsideRing.juxtapose : A(S_r) → A(S_t) → A(S_{r+t})`, `(a, b) ↦ a ∘ b`, induced by
  `X ∘ Y = S_{r+t} ×_{S_r × S_t} (X × Y)`; it is additive in both variables.
* `BurnsideRing.plethysm : A(S_r) → A(S_t) → A(S_{rt})`, `(a, b) ↦ a * b`, induced by
  `X ⊛ Y = S_{rt} ×_{S_t ≀ S_r} (X × Y^r)`, where `S_t ≀ S_r` acts on
  `{0, …, r - 1} × {0, …, t - 1}`, identified with `{0, …, rt - 1}`. It is additive in the first
  variable and polynomial in the second one.
* The two formulas `(a₁ ∘ a₂) · b = (a₁ · b)(a₂ · b)` (`symmetricAction_juxtapose`) and
  `(a₁ * a₂) · b = a₁ · (a₂ · b)` (`symmetricAction_plethysm`).
-/

@[expose] public section

noncomputable section

open MulAction TauCeti Equiv

namespace TopComb

/-- **Associativity**: for `ρ : K → Sym(ι)` and a `K`-set `N`,
`((Sym(ι) ×_ρ N) × Z^ι)/Sym(ι) ≅ (N × Z^ι)/K`. -/
def powerQuotientAlongEquiv {G K ι : Type*} [Group G] [Group K] (ρ : K →* Perm ι) (N : Type*)
    [MulAction K N] (Z : Type*) [MulAction G Z] :
    GSetEquiv G (PowerQuotient (MonoidHom.id (Perm ι)) (AlongGSet ρ N) Z)
      (PowerQuotient ρ N Z) :=
  GSetEquiv.ofSameFibres (E := N × (ι → Z)) (fun p => PowerQuotient.mk (AlongGSet.mk 1 p.1) p.2)
    (fun p => PowerQuotient.mk p.1 p.2)
    (fun y => by
      obtain ⟨m, z, rfl⟩ := PowerQuotient.mk_surjective y
      obtain ⟨σ, x, rfl⟩ := AlongGSet.mk_surjective m
      refine ⟨(x, z ∘ σ), PowerQuotient.mk_eq_mk.2 ⟨σ, ?_, fun _ => rfl⟩⟩
      rw [AlongGSet.smul_mk, mul_one])
    (fun y => by
      obtain ⟨m, z, rfl⟩ := PowerQuotient.mk_surjective y
      exact ⟨(m, z), rfl⟩)
    (fun g p => ⟨(p.1, g • p.2), rfl, rfl⟩)
    (fun p q => by
      rw [PowerQuotient.mk_eq_mk, PowerQuotient.mk_eq_mk]
      constructor
      · rintro ⟨σ, h1, h2⟩
        rw [AlongGSet.smul_mk, mul_one, eq_comm, AlongGSet.mk_eq_mk] at h1
        obtain ⟨k, hk, hx⟩ := h1
        have hσ : ρ k⁻¹⁻¹ = σ := by rw [inv_inv, ← one_mul (ρ k), eq_mul_inv_iff_mul_eq.1 hk]
        rw [inv_inv] at hσ
        refine ⟨k, hx, fun i => ?_⟩
        · rw [hσ]
          exact h2 i
      · rintro ⟨k, h1, h2⟩
        refine ⟨ρ k, ?_, h2⟩
        rw [AlongGSet.smul_mk, mul_one, AlongGSet.mk_eq_mk]
        exact ⟨k⁻¹, by simp, by rw [h1, inv_smul_smul]⟩)

/-! ### Juxtaposition -/

/-- The standard embedding `S_r × S_t → S_{r+t}`. -/
def symSumHom (r t : ℕ) : Perm (Fin r) × Perm (Fin t) →* Perm (Fin (r + t)) :=
  (finSumFinEquiv.permCongrHom.toMonoidHom).comp (Perm.sumCongrHom (Fin r) (Fin t))

/-- On the first `r` numbers the block sum of two permutations is the first permutation. -/
lemma symSumHom_castAdd {r t : ℕ} (k : Perm (Fin r) × Perm (Fin t)) (i : Fin r) :
    symSumHom r t k (Fin.castAdd t i) = Fin.castAdd t (k.1 i) := by
  change finSumFinEquiv (Sum.map k.1 k.2 (finSumFinEquiv.symm (Fin.castAdd t i))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- On the last `t` numbers the block sum of two permutations is the second permutation. -/
lemma symSumHom_natAdd {r t : ℕ} (k : Perm (Fin r) × Perm (Fin t)) (i : Fin t) :
    symSumHom r t k (Fin.natAdd r i) = Fin.natAdd r (k.2 i) := by
  change finSumFinEquiv (Sum.map k.1 k.2 (finSumFinEquiv.symm (Fin.natAdd r i))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- The homomorphism `S_r × S_t → S_{r+t}` is injective. -/
lemma symSumHom_injective (r t : ℕ) : Function.Injective (symSumHom r t) :=
  finSumFinEquiv.permCongrHom.injective.comp Perm.sumCongrHom_injective

/-- The product `X × Y` of a `K`-set and an `L`-set as a `(K × L)`-set. -/
abbrev OuterProduct (K L X Y : Type*) [Group K] [Group L] : Type _ :=
  ResGSet (MonoidHom.fst K L) X × ResGSet (MonoidHom.snd K L) Y

/-- The `S_{r+t}`-set `X ∘ Y = S_{r+t} ×_{S_r × S_t} (X × Y)`. -/
abbrev Juxtaposition (r t : ℕ) (X Y : Type*) [MulAction (Perm (Fin r)) X]
    [MulAction (Perm (Fin t)) Y] : Type _ :=
  AlongGSet (symSumHom r t) (OuterProduct (Perm (Fin r)) (Perm (Fin t)) X Y)

/-- `((X × Y) × Z^{r+t})/(S_r × S_t) ≅ (X × Z^r)/S_r × (Y × Z^t)/S_t`. -/
def powerQuotientSumEquiv {G : Type*} [Group G] (r t : ℕ) (X Y : Type*)
    [MulAction (Perm (Fin r)) X] [MulAction (Perm (Fin t)) Y] (Z : Type*) [MulAction G Z] :
    GSetEquiv G
      (PowerQuotient (symSumHom r t) (OuterProduct (Perm (Fin r)) (Perm (Fin t)) X Y) Z)
      (PowerQuotient (MonoidHom.id (Perm (Fin r))) X Z ×
        PowerQuotient (MonoidHom.id (Perm (Fin t))) Y Z) :=
  GSetEquiv.ofSameFibres
    (E := (X × Y) × (Fin (r + t) → Z))
    (fun p => PowerQuotient.mk
      ((ResGSet.toFun _ X).symm p.1.1, (ResGSet.toFun _ Y).symm p.1.2) p.2)
    (fun p => (PowerQuotient.mk p.1.1 (p.2 ∘ Fin.castAdd t),
      PowerQuotient.mk p.1.2 (p.2 ∘ Fin.natAdd r)))
    (fun y => by
      obtain ⟨m, z, rfl⟩ := PowerQuotient.mk_surjective y
      exact ⟨((ResGSet.toFun _ X m.1, ResGSet.toFun _ Y m.2), z), rfl⟩)
    (fun y => by
      obtain ⟨y₁, y₂⟩ := y
      obtain ⟨x, z₁, rfl⟩ := PowerQuotient.mk_surjective y₁
      obtain ⟨y, z₂, rfl⟩ := PowerQuotient.mk_surjective y₂
      refine ⟨((x, y), Fin.append z₁ z₂), Prod.ext ?_ ?_⟩
      · exact congrArg (PowerQuotient.mk x) (funext fun i => Fin.append_left _ _ _)
      · exact congrArg (PowerQuotient.mk y) (funext fun i => Fin.append_right _ _ _))
    (fun g p => ⟨(p.1, g • p.2), rfl, rfl⟩)
    (fun p q => by
      refine PowerQuotient.mk_eq_mk.trans (Iff.trans ?_ (Prod.ext_iff.trans
        (and_congr PowerQuotient.mk_eq_mk PowerQuotient.mk_eq_mk)).symm)
      constructor
      · rintro ⟨⟨k, l⟩, h1, h2⟩
        refine ⟨⟨k, congrArg Prod.fst h1, fun i => ?_⟩, ⟨l, congrArg Prod.snd h1, fun i => ?_⟩⟩
        · have := h2 (Fin.castAdd t i)
          rwa [symSumHom_castAdd] at this
        · have := h2 (Fin.natAdd r i)
          rwa [symSumHom_natAdd] at this
      · rintro ⟨⟨k, h1, h2⟩, ⟨l, k1, k2⟩⟩
        refine ⟨(k, l), Prod.ext h1 k1, fun i => ?_⟩
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [symSumHom_castAdd]
          exact h2 i
        · rw [symSumHom_natAdd]
          exact k2 i)

/-! ### Plethysm -/

/-- The homomorphism `S_t ≀ S_r → S_{rt}` given by the action of the wreath product on
`{0, …, r - 1} × {0, …, t - 1}`, identified with `{0, …, rt - 1}`. -/
def symWreathHom (r t : ℕ) : WreathProduct (Perm (Fin t)) (Fin r) →* Perm (Fin (r * t)) :=
  (finProdFinEquiv.permCongrHom.toMonoidHom).comp
    (WreathProduct.imprimitiveToPerm (Perm (Fin t)) (Fin r) (Fin t))

/-- The action of `S_t ≀ S_r` on `{0, …, r - 1} × {0, …, t - 1}`, with this set identified with
`{0, …, rt - 1}`. -/
lemma symWreathHom_apply {r t : ℕ} (w : WreathProduct (Perm (Fin t)) (Fin r)) (i : Fin r)
    (j : Fin t) : symWreathHom r t w (finProdFinEquiv (i, j)) =
      finProdFinEquiv (w.right i, w.left (w.right i) j) := by
  change finProdFinEquiv (WreathProduct.imprimitiveToPerm (Perm (Fin t)) (Fin r) (Fin t) w
    (finProdFinEquiv.symm (finProdFinEquiv (i, j)))) = _
  rw [Equiv.symm_apply_apply, WreathProduct.imprimitiveToPerm_apply]
  rfl

/-- For `t > 0` the homomorphism `S_t ≀ S_r → S_{rt}` is injective. -/
lemma symWreathHom_injective (r t : ℕ) [NeZero t] : Function.Injective (symWreathHom r t) :=
  finProdFinEquiv.permCongrHom.injective.comp
    (WreathProduct.imprimitiveToPerm_injective (Perm (Fin t)) (Fin r) (Fin t))

/-- The `(S_t ≀ S_r)`-set `X × Y^r`. -/
abbrev WreathProductSet (r t : ℕ) (X Y : Type*) : Type _ :=
  ResGSet (SemidirectProduct.rightHom : WreathProduct (Perm (Fin t)) (Fin r) →* Perm (Fin r)) X ×
    (Fin r → Y)

/-- The `S_{rt}`-set `X ⊛ Y = S_{rt} ×_{S_t ≀ S_r} (X × Y^r)`. -/
abbrev Plethysm (r t : ℕ) (X Y : Type*) [MulAction (Perm (Fin r)) X]
    [MulAction (Perm (Fin t)) Y] : Type _ :=
  AlongGSet (symWreathHom r t) (WreathProductSet r t X Y)

/-- `((X × Y^r) × Z^{rt})/(S_t ≀ S_r) ≅ (X × ((Y × Z^t)/S_t)^r)/S_r`. -/
def powerQuotientWreathEquiv {G : Type*} [Group G] (r t : ℕ) (X Y : Type*)
    [MulAction (Perm (Fin r)) X] [MulAction (Perm (Fin t)) Y] (Z : Type*) [MulAction G Z] :
    GSetEquiv G
      (PowerQuotient (symWreathHom r t) (WreathProductSet r t X Y) Z)
      (PowerQuotient (MonoidHom.id (Perm (Fin r))) X
        (PowerQuotient (MonoidHom.id (Perm (Fin t))) Y Z)) :=
  GSetEquiv.ofSameFibres (E := (X × (Fin r → Y)) × (Fin (r * t) → Z))
    (fun p => PowerQuotient.mk ((ResGSet.toFun _ X).symm p.1.1, p.1.2) p.2)
    (fun p => PowerQuotient.mk p.1.1 fun i =>
      PowerQuotient.mk (p.1.2 i) fun j => p.2 (finProdFinEquiv (i, j)))
    (fun y => by
      obtain ⟨m, z, rfl⟩ := PowerQuotient.mk_surjective y
      exact ⟨((ResGSet.toFun _ X m.1, m.2), z), rfl⟩)
    (fun y => by
      obtain ⟨x, u, rfl⟩ := PowerQuotient.mk_surjective y
      choose y z h using fun i => PowerQuotient.mk_surjective (u i)
      refine ⟨((x, y), fun k => z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2), ?_⟩
      refine congrArg (PowerQuotient.mk x) (funext fun i => ?_)
      rw [← h]
      simp)
    (fun g p => ⟨(p.1, g • p.2), rfl, rfl⟩)
    (fun p q => by
      refine PowerQuotient.mk_eq_mk.trans (Iff.trans ?_ PowerQuotient.mk_eq_mk.symm)
      constructor
      · rintro ⟨w, h1, h2⟩
        refine ⟨w.right, congrArg Prod.fst h1, fun i => (PowerQuotient.mk_eq_mk.2
          ⟨w.left (w.right i), ?_, fun j => ?_⟩).symm⟩
        · have h3 : q.1.2 = w • p.1.2 := congrArg Prod.snd h1
          change q.1.2 (w.right i) = _
          rw [h3, WreathProduct.product_smul]
          exact congrArg _ (congrArg _ (w.right.symm_apply_apply i))
        · have := h2 (finProdFinEquiv (i, j))
          rwa [symWreathHom_apply] at this
      · rintro ⟨s, h1, h2⟩
        choose l k1 k2 using fun i => PowerQuotient.mk_eq_mk.1 (h2 i).symm
        refine ⟨⟨fun i => l (s⁻¹ i), s⟩, Prod.ext h1 (funext fun i => ?_), fun k => ?_⟩
        · have := k1 (s⁻¹ i)
          change q.1.2 (s (s⁻¹ i)) = _ at this
          rwa [show s (s⁻¹ i) = i from s.apply_symm_apply i] at this
        · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
          rw [symWreathHom_apply]
          have := k2 i j
          change q.2 (finProdFinEquiv (s i, l i j)) = _ at this
          change q.2 (finProdFinEquiv (s i, l (s⁻¹ (s i)) j)) = _
          rwa [show s⁻¹ (s i) = i from s.symm_apply_apply i])

/-! ### The operations on Burnside rings -/

namespace BurnsideRing

/-- A property of elements of `A(G)` which holds for the classes of `G`-sets and is preserved by
differences holds for all elements. -/
theorem induction_classOf {G : Type*} [Group G] [Finite G] {p : BurnsideRing G → Prop}
    (h : ∀ a : OrbitType G → ℕ, p (classOf (realization a)))
    (hsub : ∀ x y, p x → p y → p (x - y)) (x : BurnsideRing G) : p x := by
  rw [eq_classOf_sub_classOf x]
  exact hsub _ _ (h _) (h _)

section Action

variable {G : Type*} [Group G] [Finite G] {r t : ℕ}

/-- **The action of `A(S_r)` on `A(G)`** (tom Dieck IV (2.19)), `(a, b) ↦ a · b`, induced by
`(M, X) ↦ (M × X^r)/S_r`; additive in `a`. -/
def symmetricAction (b : BurnsideRing G) : BurnsideRing (Perm (Fin r)) →+ BurnsideRing G where
  toFun a := powerQuotient (MonoidHom.id (Perm (Fin r))) a b
  map_zero' := powerQuotient_zero _ b
  map_add' a a' := powerQuotient_add _ a a' b

/-- `a · b` is the value at `(a, b)` of the map induced by `(M, X) ↦ (M × X^r)/S_r`. -/
theorem symmetricAction_apply (b : BurnsideRing G) (a : BurnsideRing (Perm (Fin r))) :
    symmetricAction b a = powerQuotient (MonoidHom.id (Perm (Fin r))) a b := rfl

/-- `[M] · [X] = [(M × X^r)/S_r]`. -/
theorem symmetricAction_classOf (M : Type*) [MulAction (Perm (Fin r)) M] [Finite M] (X : Type*)
    [MulAction G X] [Finite X] : symmetricAction (r := r) (classOf X : BurnsideRing G) (classOf M) =
      classOf (PowerQuotient (MonoidHom.id (Perm (Fin r))) M X) :=
  powerQuotient_classOf _ M X

/-- For fixed `a ∈ A(S_r)` the operation `b ↦ a · b` is polynomial. -/
theorem isPolynomialMap_symmetricAction (a : BurnsideRing (Perm (Fin r))) :
    IsPolynomialMap fun b : BurnsideRing G => symmetricAction b a :=
  isPolynomialMap_powerQuotient _ a

/-- **Juxtaposition** `A(S_r) × A(S_t) → A(S_{r+t})`, `(a, b) ↦ a ∘ b`, induced by
`(X, Y) ↦ S_{r+t} ×_{S_r × S_t} (X × Y)` (tom Dieck IV (2.21)). -/
def juxtapose : BurnsideRing (Perm (Fin r)) →+ BurnsideRing (Perm (Fin t)) →+
    BurnsideRing (Perm (Fin (r + t))) where
  toFun a := (alongHom (symSumHom r t)).comp
    ((AddMonoidHom.mulLeft (res (MonoidHom.fst _ _) a)).comp
      (res (MonoidHom.snd (Perm (Fin r)) (Perm (Fin t)))).toAddMonoidHom)
  map_zero' := by ext b; simp
  map_add' a a' := by ext b; simp [add_mul]

/-- `a ∘ b` is the product of the restrictions of `a` and `b` to `S_r × S_t`, induced up to
`S_{r+t}`. -/
theorem juxtapose_apply (a : BurnsideRing (Perm (Fin r))) (b : BurnsideRing (Perm (Fin t))) :
    juxtapose a b = alongHom (symSumHom r t)
      (res (MonoidHom.fst _ _) a * res (MonoidHom.snd _ _) b) := rfl

/-- `[X] ∘ [Y] = [S_{r+t} ×_{S_r × S_t} (X × Y)]`. -/
theorem juxtapose_classOf (X : Type*) [MulAction (Perm (Fin r)) X] [Finite X] (Y : Type*)
    [MulAction (Perm (Fin t)) Y] [Finite Y] :
    juxtapose (r := r) (t := t) (classOf X) (classOf Y) = classOf (Juxtaposition r t X Y) := by
  rw [juxtapose_apply, res_classOf, res_classOf, ← classOf_prod, alongHom_classOf]

/-- **Plethysm** `A(S_r) × A(S_t) → A(S_{rt})`, `(a, b) ↦ a * b`, induced by
`(X, Y) ↦ S_{rt} ×_{S_t ≀ S_r} (X × Y^r)` (tom Dieck IV (2.21)); additive in `a`. -/
def plethysm (b : BurnsideRing (Perm (Fin t))) :
    BurnsideRing (Perm (Fin r)) →+ BurnsideRing (Perm (Fin (r * t))) :=
  (alongHom (symWreathHom r t)).comp
    ((AddMonoidHom.mulRight (wreathPower (Fin r) b)).comp
      (res (SemidirectProduct.rightHom :
        WreathProduct (Perm (Fin t)) (Fin r) →* Perm (Fin r))).toAddMonoidHom)

/-- `a * b` is the product of the restriction of `a` to `S_t ≀ S_r` and the wreath power of `b`,
induced up to `S_{rt}`. -/
theorem plethysm_apply (b : BurnsideRing (Perm (Fin t))) (a : BurnsideRing (Perm (Fin r))) :
    plethysm b a = alongHom (symWreathHom r t)
      (res SemidirectProduct.rightHom a * wreathPower (Fin r) b) := rfl

/-- `[X] * [Y] = [S_{rt} ×_{S_t ≀ S_r} (X × Y^r)]`. -/
theorem plethysm_classOf (X : Type*) [MulAction (Perm (Fin r)) X] [Finite X] (Y : Type*)
    [MulAction (Perm (Fin t)) Y] [Finite Y] :
    plethysm (r := r) (t := t) (classOf Y) (classOf X) = classOf (Plethysm r t X Y) := by
  rw [plethysm_apply, res_classOf, wreathPower_classOf, ← classOf_prod, alongHom_classOf]

/-- For fixed `a ∈ A(S_r)` the operation `b ↦ a * b` is polynomial. -/
theorem isPolynomialMap_plethysm (a : BurnsideRing (Perm (Fin r))) :
    IsPolynomialMap fun b : BurnsideRing (Perm (Fin t)) => plethysm b a :=
  (isPolynomialMap_addHom (alongHom (symWreathHom r t))).comp
    ((isPolynomialMap_const _).mul (isPolynomialMap_wreathPower (Fin r)))

/-- **tom Dieck IV (2.21)**: `(a₁ ∘ a₂) · b = (a₁ · b)(a₂ · b)`. -/
theorem symmetricAction_juxtapose (a₁ : BurnsideRing (Perm (Fin r)))
    (a₂ : BurnsideRing (Perm (Fin t))) (b : BurnsideRing G) :
    symmetricAction b (juxtapose a₁ a₂) = symmetricAction b a₁ * symmetricAction b a₂ := by
  induction a₁ using induction_classOf with
  | hsub x y hx hy => rw [map_sub, AddMonoidHom.sub_apply, map_sub, hx, hy, map_sub, sub_mul]
  | h m =>
    induction a₂ using induction_classOf with
    | hsub x y hx hy => rw [map_sub, map_sub, hx, hy, map_sub, mul_sub]
    | h n =>
      refine congrFun ((isPolynomialMap_symmetricAction _).ext
        ((isPolynomialMap_symmetricAction _).mul (isPolynomialMap_symmetricAction _))
        fun d => ?_) b
      rw [juxtapose_classOf, symmetricAction_classOf, symmetricAction_classOf,
        symmetricAction_classOf, ← classOf_prod]
      exact classOf_congr ((powerQuotientAlongEquiv _ _ _).trans (powerQuotientSumEquiv r t _ _ _))

/-- **tom Dieck IV (2.21)**: `(a₁ * a₂) · b = a₁ · (a₂ · b)`. -/
theorem symmetricAction_plethysm (a₁ : BurnsideRing (Perm (Fin r)))
    (a₂ : BurnsideRing (Perm (Fin t))) (b : BurnsideRing G) :
    symmetricAction b (plethysm a₂ a₁) = symmetricAction (symmetricAction b a₂) a₁ := by
  induction a₁ using induction_classOf with
  | hsub x y hx hy => rw [map_sub, map_sub, hx, hy, map_sub]
  | h m =>
    refine congrFun (((isPolynomialMap_addHom (symmetricAction b)).comp
      (isPolynomialMap_plethysm _)).ext ((isPolynomialMap_symmetricAction _).comp
        (isPolynomialMap_addHom (symmetricAction b))) fun n => ?_) a₂
    refine congrFun ((isPolynomialMap_symmetricAction _).ext
      ((isPolynomialMap_symmetricAction _).comp (isPolynomialMap_symmetricAction _))
      fun d => ?_) b
    rw [plethysm_classOf, symmetricAction_classOf, symmetricAction_classOf,
      symmetricAction_classOf]
    exact classOf_congr ((powerQuotientAlongEquiv _ _ _).trans
      (powerQuotientWreathEquiv r t _ _ _))

end Action

end BurnsideRing

end TopComb
