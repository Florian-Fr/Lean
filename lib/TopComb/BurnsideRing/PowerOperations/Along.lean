module

public import TopComb.BurnsideRing.Induction

/-!
# Induction of `G`-sets along an arbitrary homomorphism

For a homomorphism `ρ : K → G` of finite groups and a `K`-set `X` let `G ×_ρ X` be the quotient of
`G × X` by `(g, x) ~ (g ρ(k)⁻¹, k x)`, a `G`-set. This contains two constructions of
T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV §2:

* for an injective `ρ` it is the induced `G`-set `G ×_K X` of IV(2.14)
  (`alongHom_subtype` for a subgroup);
* for the projection `K × G → G` it is the orbit set `X/K` of a `(K × G)`-set
  (`FirstOrbits`, `alongHom_snd_classOf`), as in the map `q` of the proof of IV(2.19).

The main definition is the additive map `BurnsideRing.alongHom ρ : A(K) → A(G)`,
`[X] ↦ [G ×_ρ X]` (`alongHom_classOf`).
-/

@[expose] public section

noncomputable section

open MulAction

namespace TopComb

/-! ### Two quotients of the same set -/

/-- Two quotients `A`, `B` of a set `E` with the same fibre relation, on which `G` acts compatibly,
are `G`-isomorphic. -/
def GSetEquiv.ofSameFibres {G E A B : Type*} [SMul G A] [SMul G B] (p : E → A) (q : E → B)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hG : ∀ (g : G) e, ∃ e', p e' = g • p e ∧ q e' = g • q e)
    (h : ∀ e e', p e = p e' ↔ q e = q e') : GSetEquiv G A B where
  toFun a := q (Function.surjInv hp a)
  invFun b := p (Function.surjInv hq b)
  left_inv a := by
    conv_rhs => rw [← Function.surjInv_eq hp a]
    exact (h _ _).2 (Function.surjInv_eq hq _)
  right_inv b := by
    conv_rhs => rw [← Function.surjInv_eq hq b]
    exact (h _ _).1 (Function.surjInv_eq hp _)
  map_smul' g a := by
    obtain ⟨e', h1, h2⟩ := hG g (Function.surjInv hp a)
    rw [← h2]
    refine (h _ _).1 ?_
    rw [h1, Function.surjInv_eq hp, Function.surjInv_eq hp]

/-! ### `G ×_ρ X` -/

section Along

variable {K G : Type*} [Group K] [Group G] (ρ : K →* G) (X : Type*) [MulAction K X]

/-- The relation `(g, x) ~ (g ρ(k)⁻¹, k x)` on `G × X`. -/
def alongSetoid : Setoid (G × X) where
  r p q := ∃ k : K, q.1 = p.1 * (ρ k)⁻¹ ∧ q.2 = k • p.2
  iseqv :=
    { refl := fun p => ⟨1, by simp, by simp⟩
      symm := fun ⟨h, h1, h2⟩ => ⟨h⁻¹, by simp [h1], by simp [h2]⟩
      trans := fun ⟨h, h1, h2⟩ ⟨k, k1, k2⟩ => ⟨k * h, by simp [k1, h1, mul_assoc],
        by simp [k2, h2, mul_smul]⟩ }

/-- The `G`-set `G ×_ρ X` induced from the `K`-set `X` along `ρ : K → G`. -/
def AlongGSet : Type _ := Quotient (alongSetoid ρ X)

namespace AlongGSet

variable {ρ X}

/-- The class `[g, x]` in `G ×_ρ X`. -/
def mk (g : G) (x : X) : AlongGSet ρ X := Quotient.mk (alongSetoid ρ X) (g, x)

/-- Every element of `G ×_ρ X` is of the form `[g, x]`. -/
lemma mk_surjective (y : AlongGSet ρ X) : ∃ g x, (mk g x : AlongGSet ρ X) = y := by
  induction y using Quotient.ind with | _ p => exact ⟨p.1, p.2, rfl⟩

/-- `[g, x] = [g', x']` if and only if `g' = g ρ(k)⁻¹` and `x' = k x` for some `k ∈ K`. -/
lemma mk_eq_mk {g g' : G} {x x' : X} : (mk g x : AlongGSet ρ X) = mk g' x' ↔
    ∃ k : K, g' = g * (ρ k)⁻¹ ∧ x' = k • x :=
  Quotient.eq (r := alongSetoid ρ X)

/-- `[g ρ(k), x] = [g, k x]`. -/
lemma mk_mul (g : G) (k : K) (x : X) : (mk (g * ρ k) x : AlongGSet ρ X) = mk g (k • x) :=
  mk_eq_mk.2 ⟨k, by simp, rfl⟩

instance : MulAction G (AlongGSet ρ X) where
  smul a := Quotient.map (fun p => (a * p.1, p.2)) fun _ _ ⟨h, h1, h2⟩ =>
    ⟨h, by simp [h1, mul_assoc], h2⟩
  one_smul y := by
    induction y using Quotient.ind with | _ p =>
    exact congrArg (Quotient.mk _) (Prod.ext (one_mul _) rfl)
  mul_smul a b y := by
    induction y using Quotient.ind with | _ p =>
    exact congrArg (Quotient.mk _) (Prod.ext (mul_assoc _ _ _) rfl)

/-- `a [g, x] = [a g, x]`. -/
lemma smul_mk (a g : G) (x : X) : a • (mk g x : AlongGSet ρ X) = mk (a * g) x := rfl

instance [Finite G] [Finite X] : Finite (AlongGSet ρ X) :=
  inferInstanceAs (Finite (Quotient (alongSetoid ρ X)))

/-- `K`-isomorphic `K`-sets induce `G`-isomorphic `G`-sets. -/
def congr {Y : Type*} [MulAction K Y] (e : GSetEquiv K X Y) :
    GSetEquiv G (AlongGSet ρ X) (AlongGSet ρ Y) where
  toFun := Quotient.map (fun p => (p.1, e p.2)) fun a b ⟨k, h1, h2⟩ =>
    ⟨k, h1, (congrArg e h2).trans (e.map_smul k a.2)⟩
  invFun := Quotient.map (fun p => (p.1, e.symm p.2)) fun a b ⟨k, h1, h2⟩ =>
    ⟨k, h1, (congrArg e.symm h2).trans (e.symm.map_smul k a.2)⟩
  left_inv y := by
    obtain ⟨g, x, rfl⟩ := mk_surjective y
    exact congrArg (mk g) (e.symm_apply_apply x)
  right_inv y := by
    obtain ⟨g, x, rfl⟩ := mk_surjective y
    exact congrArg (mk g) (e.apply_symm_apply x)
  map_smul' a y := by
    obtain ⟨g, x, rfl⟩ := mk_surjective y
    rfl

/-- `G ×_ρ (⊔_i X_i) ≅ ⊔_i G ×_ρ X_i`. -/
def sigmaEquiv {ι : Type*} (X : ι → Type*) [∀ i, MulAction K (X i)] :
    GSetEquiv G (AlongGSet ρ (Σ i, X i)) (Σ i, AlongGSet ρ (X i)) where
  toFun := Quotient.lift (fun p => (⟨p.2.1, mk p.1 p.2.2⟩ : Σ i, AlongGSet ρ (X i)))
    fun a b hab => by
      obtain ⟨b1, b2⟩ := b
      obtain ⟨k, h1, h2⟩ : ∃ k : K, b1 = a.1 * (ρ k)⁻¹ ∧ b2 = k • a.2 := hab
      subst h2
      exact congrArg (Sigma.mk a.2.1) (mk_eq_mk.2 ⟨k, h1, rfl⟩)
  invFun p := Quotient.lift (fun x => (mk x.1 ⟨p.1, x.2⟩ : AlongGSet ρ (Σ i, X i)))
    (fun a b hab => by
      obtain ⟨k, h1, h2⟩ : ∃ k : K, b.1 = a.1 * (ρ k)⁻¹ ∧ b.2 = k • a.2 := hab
      exact mk_eq_mk.2 ⟨k, h1, Sigma.ext rfl (heq_of_eq h2)⟩) p.2
  left_inv y := by
    obtain ⟨g, x, rfl⟩ := mk_surjective y
    rfl
  right_inv := by
    rintro ⟨i, y⟩
    obtain ⟨g, x, rfl⟩ := mk_surjective y
    rfl
  map_smul' a y := by
    obtain ⟨g, x, rfl⟩ := mk_surjective y
    rfl

end AlongGSet

end Along

/-! ### The orbit set `X/K` of a `(K × G)`-set -/

section FirstOrbits

variable (K G : Type*) [Group K] [Group G] (X : Type*) [MulAction (K × G) X]

/-- The orbit relation of the first factor on a `(K × G)`-set. -/
def firstOrbitsSetoid : Setoid X where
  r x y := ∃ k : K, y = (k, (1 : G)) • x
  iseqv :=
    { refl := fun x => ⟨1, (one_smul (K × G) x).symm⟩
      symm := fun {x y} ⟨k, h⟩ => ⟨k⁻¹, by
        rw [h, smul_smul, Prod.mk_mul_mk, inv_mul_cancel, one_mul]
        exact (one_smul (K × G) x).symm⟩
      trans := fun ⟨k, h⟩ ⟨l, h'⟩ => ⟨l * k, by
        rw [h', h, smul_smul, Prod.mk_mul_mk, one_mul]⟩ }

/-- The orbit set `X/K` of a `(K × G)`-set `X`, with the action of `G`. -/
def FirstOrbits : Type _ := Quotient (firstOrbitsSetoid K G X)

namespace FirstOrbits

variable {K G X}

/-- The orbit `K x`. -/
def mk (x : X) : FirstOrbits K G X := Quotient.mk (firstOrbitsSetoid K G X) x

/-- Every element of `X/K` is an orbit `K x`. -/
lemma mk_surjective : Function.Surjective (mk : X → FirstOrbits K G X) := Quotient.mk_surjective

/-- Two points have the same orbit if and only if an element of `K` carries one to the other. -/
lemma mk_eq_mk {x y : X} : (mk x : FirstOrbits K G X) = mk y ↔ ∃ k : K, y = (k, (1 : G)) • x :=
  Quotient.eq (r := firstOrbitsSetoid K G X)

instance [Finite X] : Finite (FirstOrbits K G X) :=
  inferInstanceAs (Finite (Quotient (firstOrbitsSetoid K G X)))

instance : MulAction G (FirstOrbits K G X) where
  smul g := Quotient.map (fun x => ((1 : K), g) • x) fun x y ⟨k, h⟩ =>
    ⟨k, by rw [h, smul_smul, smul_smul]; simp⟩
  one_smul y := by
    obtain ⟨x, rfl⟩ := mk_surjective y
    exact congrArg mk (one_smul (K × G) x)
  mul_smul g h y := by
    obtain ⟨x, rfl⟩ := mk_surjective y
    refine congrArg mk ?_
    change ((1 : K), g * h) • x = ((1 : K), g) • ((1 : K), h) • x
    rw [smul_smul, Prod.mk_mul_mk, one_mul]

/-- `g (K x) = K (g x)`. -/
lemma smul_mk (g : G) (x : X) : g • (mk x : FirstOrbits K G X) = mk (((1 : K), g) • x) := rfl

variable (K G X) in
/-- `G ×_{K × G} X ≅ X/K`, induction along the projection `K × G → G`. -/
def alongEquiv : GSetEquiv G (AlongGSet (MonoidHom.snd K G) X) (FirstOrbits K G X) where
  toFun := Quotient.lift (fun p => (mk (((1 : K), p.1) • p.2) : FirstOrbits K G X))
    fun a b ⟨k, h1, h2⟩ => mk_eq_mk.2 ⟨k.1, by
      rw [h1, h2, smul_smul, smul_smul]
      exact congrArg (· • a.2) (Prod.ext (by simp) (by simp))⟩
  invFun := Quotient.lift (fun x => (AlongGSet.mk 1 x : AlongGSet (MonoidHom.snd K G) X))
    fun a b ⟨k, h⟩ => AlongGSet.mk_eq_mk.2 ⟨(k, 1), by simp, h⟩
  left_inv y := by
    obtain ⟨g, x, rfl⟩ := AlongGSet.mk_surjective y
    exact AlongGSet.mk_eq_mk.2 ⟨((1 : K), g⁻¹), by simp, by
      rw [smul_smul, Prod.mk_mul_mk, one_mul, inv_mul_cancel]
      exact (one_smul (K × G) x).symm⟩
  right_inv y := by
    obtain ⟨x, rfl⟩ := mk_surjective y
    exact congrArg mk (one_smul (K × G) x)
  map_smul' a y := by
    obtain ⟨g, x, rfl⟩ := AlongGSet.mk_surjective y
    refine congrArg mk ?_
    change ((1 : K), a * g) • x = ((1 : K), a) • ((1 : K), g) • x
    rw [smul_smul, Prod.mk_mul_mk, one_mul]

end FirstOrbits

end FirstOrbits

/-! ### The additive maps on Burnside rings -/

namespace BurnsideRing

variable {K G : Type*} [Group K] [Group G] [Finite K] [Finite G]

/-- The additive map `A(K) → A(G)`, `[X] ↦ [G ×_ρ X]`, for a homomorphism `ρ : K → G`. -/
def alongHom (ρ : K →* G) : BurnsideRing K →+ BurnsideRing G :=
  lift fun o => classOf (AlongGSet ρ (K ⧸ o.out))

/-- `alongHom ρ [X] = [G ×_ρ X]`. -/
theorem alongHom_classOf (ρ : K →* G) (X : Type*) [MulAction K X] [Finite X] :
    alongHom ρ (classOf X) = classOf (AlongGSet ρ X) := by
  let _ := Fintype.ofFinite (orbitRel.Quotient K X)
  have hq : ∀ H : Subgroup K,
      alongHom ρ (classOf (K ⧸ H)) = classOf (AlongGSet ρ (K ⧸ H)) := fun H => by
    rw [classOf_quotient, alongHom, lift_orbitClass]
    exact classOf_congr (AlongGSet.congr (quotientEquivOfIsConjugate
      (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk H)))))
  rw [← classOf_congr (orbitDecomposition K X), classOf_sigma, map_sum,
    Finset.sum_congr rfl fun ω _ => hq (stabilizer K ω.out), ← classOf_sigma,
    classOf_congr (AlongGSet.congr (ρ := ρ) (orbitDecomposition K X)).symm,
    classOf_congr (AlongGSet.sigmaEquiv (ρ := ρ) _)]

/-- For a subgroup `H`, induction along the inclusion is the induction `e^G_H` of IV(2.14). -/
theorem alongHom_subtype (H : Subgroup G) : alongHom H.subtype = ind H :=
  addHom_ext fun o => by
    rw [← OrbitType.mk_out o, ← classOf_quotient, alongHom_classOf, ind_classOf]
    rfl

/-- For the projection `K × G → G`, `[X] ↦ [X/K]`. -/
theorem alongHom_snd_classOf (X : Type*) [MulAction (K × G) X] [Finite X] :
    alongHom (MonoidHom.snd K G) (classOf X) = classOf (FirstOrbits K G X) := by
  rw [alongHom_classOf]
  exact classOf_congr (FirstOrbits.alongEquiv K G X)

end BurnsideRing

end TopComb
