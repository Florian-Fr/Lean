module

public import TopComb.BurnsideRing.PowerOperations.Along
public import TopComb.BurnsideRing.PowerOperations.WreathPower

/-!
# The operations `(M, X) ↦ (M × X^ι)/K` on Burnside rings

Let `K` be a finite group acting on a finite set `ι` through `ρ : K → Sym(ι)`, let `M` be a finite
`K`-set and `X` a finite `G`-set. Then `K` acts on `M × X^ι` by `k (m, z) = (k m, z ∘ ρ(k)⁻¹)`, and
the quotient `PowerQuotient ρ M X` is a `G`-set. For `K = S_r`, `ι = {1, …, r}` this is the
`G`-space `(M × X^r)/S_r` of T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV (2.19).

* `BurnsideRing.powerQuotient ρ : A(K) → A(G) → A(G)`, with
  `powerQuotient ρ [M] [X] = [(M × X^ι)/K]` (`powerQuotient_classOf`). It is defined as in the proof
  of IV (2.19): `powerQuotient ρ a b = q(p^* a · w(b))`, where `p` and `w` are the restriction
  `A(K) → A(K × G)` and the power operation `[X] ↦ [X^ι]`, `A(G) → A(K × G)`, and `q` is induced by
  the orbit set `T ↦ T/K` of a `(K × G)`-set.
* It is additive in the first variable, and polynomial in the second one
  (`isPolynomialMap_powerQuotient`). These properties and the values on sets determine it
  (`powerQuotient_unique`).
-/

@[expose] public section

noncomputable section

open MulAction TauCeti

namespace TopComb

/-! ### The `G`-set `(M × X^ι)/K` -/

section Sets

variable {K : Type*} [Group K] {ι : Type*} (ρ : K →* Equiv.Perm ι)
  (M : Type*) [MulAction K M] (X : Type*)

/-- The orbit relation of `k (m, z) = (k m, z ∘ ρ(k)⁻¹)` on `M × X^ι`. -/
def powerSetoid : Setoid (M × (ι → X)) where
  r p q := ∃ k : K, q.1 = k • p.1 ∧ ∀ i, q.2 (ρ k i) = p.2 i
  iseqv :=
    { refl := fun p => ⟨1, by simp, by simp⟩
      symm := fun {p q} ⟨k, h1, h2⟩ => ⟨k⁻¹, by simp [h1], fun i => by
        rw [← h2, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl⟩
      trans := fun ⟨k, h1, h2⟩ ⟨l, k1, k2⟩ => ⟨l * k, by simp [k1, h1, mul_smul], fun i => by
        rw [map_mul, Equiv.Perm.mul_apply, k2, h2]⟩ }

/-- The quotient `(M × X^ι)/K`. -/
def PowerQuotient : Type _ := Quotient (powerSetoid ρ M X)

namespace PowerQuotient

variable {ρ M X}

/-- The class `[m, z]`. -/
def mk (m : M) (z : ι → X) : PowerQuotient ρ M X := Quotient.mk (powerSetoid ρ M X) (m, z)

/-- Every element of `(M × X^ι)/K` is of the form `[m, z]`. -/
lemma mk_surjective (y : PowerQuotient ρ M X) : ∃ m z, (mk m z : PowerQuotient ρ M X) = y := by
  induction y using Quotient.ind with | _ p => exact ⟨p.1, p.2, rfl⟩

/-- `[m, z] = [m', z']` if and only if `m' = k m` and `z' ∘ ρ(k) = z` for some `k ∈ K`. -/
lemma mk_eq_mk {m m' : M} {z z' : ι → X} : (mk m z : PowerQuotient ρ M X) = mk m' z' ↔
    ∃ k : K, m' = k • m ∧ ∀ i, z' (ρ k i) = z i :=
  Quotient.eq (r := powerSetoid ρ M X)

/-- `[k m, z] = [m, z ∘ ρ(k)]`. -/
lemma mk_smul (k : K) (m : M) (z : ι → X) :
    (mk (k • m) z : PowerQuotient ρ M X) = mk m (z ∘ ρ k) :=
  (mk_eq_mk.2 ⟨k, rfl, fun _ => rfl⟩).symm

instance [Finite M] [Finite ι] [Finite X] : Finite (PowerQuotient ρ M X) :=
  inferInstanceAs (Finite (Quotient (powerSetoid ρ M X)))

variable {G : Type*} [Group G] [MulAction G X]

/-- `G` acts on `(M × X^ι)/K` through the diagonal action on `X^ι`. -/
instance : MulAction G (PowerQuotient ρ M X) where
  smul g := Quotient.map (fun p => (p.1, g • p.2)) fun _ _ ⟨k, h1, h2⟩ =>
    ⟨k, h1, fun i => congrArg (g • ·) (h2 i)⟩
  one_smul y := by
    obtain ⟨m, z, rfl⟩ := mk_surjective y
    exact congrArg (mk m) (one_smul G z)
  mul_smul g h y := by
    obtain ⟨m, z, rfl⟩ := mk_surjective y
    exact congrArg (mk m) (mul_smul g h z)

/-- `g [m, z] = [m, g z]`. -/
lemma smul_mk (g : G) (m : M) (z : ι → X) :
    g • (mk m z : PowerQuotient ρ M X) = mk m (g • z) := rfl

end PowerQuotient

/-- The homomorphism `K × G → G ≀ Sym(ι)`, `(k, g) ↦ ((g, …, g), ρ(k))`. -/
def diagWreath {G : Type*} [Group G] : K × G →* WreathProduct G ι where
  toFun p := ⟨fun _ => p.2, ρ p.1⟩
  map_one' := SemidirectProduct.ext rfl (map_one ρ)
  map_mul' p q := SemidirectProduct.ext (funext fun i => by simp) (by simp)

/-- `(M × X^ι)/K` as the orbit set of the `(K × G)`-set `M × X^ι`. -/
def powerQuotientEquiv {G : Type*} [Group G] [MulAction G X] :
    GSetEquiv G (FirstOrbits K G (ResGSet (MonoidHom.fst K G) M ×
      ResGSet (diagWreath (G := G) ρ) (ι → X))) (PowerQuotient ρ M X) :=
  GSetEquiv.ofSameFibres FirstOrbits.mk
    (fun p => PowerQuotient.mk (ResGSet.toFun _ M p.1) (ResGSet.toFun _ (ι → X) p.2))
    FirstOrbits.mk_surjective
    (fun y => by
      obtain ⟨m, z, rfl⟩ := PowerQuotient.mk_surjective y
      exact ⟨((ResGSet.toFun _ M).symm m, (ResGSet.toFun _ (ι → X)).symm z), rfl⟩)
    (fun g p => ⟨((1 : K), g) • p, rfl, PowerQuotient.mk_eq_mk.2 ⟨1, by
        change ResGSet.toFun _ M p.1 = (1 : K) • (1 : K) • ResGSet.toFun _ M p.1
        rw [one_smul, one_smul], fun i => by
        change g • ResGSet.toFun _ (ι → X) p.2 (ρ 1 i) =
          g • ResGSet.toFun _ (ι → X) p.2 ((ρ (1 : K))⁻¹ i)
        rw [map_one]
        rfl⟩⟩)
    (fun p q => by
      refine FirstOrbits.mk_eq_mk.trans (Iff.trans ?_ PowerQuotient.mk_eq_mk.symm)
      refine exists_congr fun k => Prod.ext_iff.trans (and_congr Iff.rfl ?_)
      refine Iff.trans (b := ∀ i, ResGSet.toFun _ (ι → X) q.2 i =
        (1 : G) • ResGSet.toFun _ (ι → X) p.2 ((ρ k)⁻¹ i)) funext_iff ?_
      constructor
      · intro h i
        rw [h, one_smul]
        exact congrArg _ ((ρ k).symm_apply_apply i)
      · intro h i
        rw [one_smul, ← h]
        exact congrArg _ ((ρ k).apply_symm_apply i).symm)

end Sets

/-! ### The operation on Burnside rings -/

namespace BurnsideRing

variable {K : Type*} [Group K] [Finite K] {ι : Type*} [Finite ι] (ρ : K →* Equiv.Perm ι)
  {G : Type*} [Group G] [Finite G]

/-- **The operation** `A(K) × A(G) → A(G)` induced by `(M, X) ↦ (M × X^ι)/K`, additive in the first
variable. -/
def powerQuotient (a : BurnsideRing K) (b : BurnsideRing G) : BurnsideRing G :=
  alongHom (MonoidHom.snd K G)
    (res (MonoidHom.fst K G) a * res (diagWreath ρ) (wreathPower ι b))

/-- `powerQuotient ρ [M] [X] = [(M × X^ι)/K]`. -/
theorem powerQuotient_classOf (M : Type*) [MulAction K M] [Finite M] (X : Type*) [MulAction G X]
    [Finite X] :
    powerQuotient ρ (classOf M) (classOf X : BurnsideRing G) = classOf (PowerQuotient ρ M X) := by
  rw [powerQuotient, wreathPower_classOf, res_classOf, res_classOf, ← classOf_prod,
    alongHom_snd_classOf]
  exact classOf_congr (powerQuotientEquiv ρ M X)

/-- `powerQuotient` is additive in the first variable. -/
theorem powerQuotient_add (a a' : BurnsideRing K) (b : BurnsideRing G) :
    powerQuotient ρ (a + a') b = powerQuotient ρ a b + powerQuotient ρ a' b := by
  simp only [powerQuotient, map_add, add_mul]

/-- `powerQuotient` vanishes for the element `0` in the first variable. -/
theorem powerQuotient_zero (b : BurnsideRing G) : powerQuotient ρ 0 b = 0 := by
  simp only [powerQuotient, map_zero, zero_mul]

/-- The operation is polynomial in the second variable. -/
theorem isPolynomialMap_powerQuotient (a : BurnsideRing K) :
    IsPolynomialMap (powerQuotient ρ a : BurnsideRing G → BurnsideRing G) := by
  have h1 := (isPolynomialMap_ringHom (res (diagWreath (G := G) ρ))).comp
    (isPolynomialMap_wreathPower (D := G) ι)
  have h2 := (isPolynomialMap_const (G := G) (res (MonoidHom.fst K G) a)).mul h1
  exact (isPolynomialMap_addHom (alongHom (MonoidHom.snd K G))).comp h2

/-- **Uniqueness**: a map `A(K) × A(G) → A(G)` which is additive in the first variable, polynomial
in the second variable and sends `([M], [X])` to `[(M × X^ι)/K]` is `powerQuotient ρ`. -/
theorem powerQuotient_unique (F : BurnsideRing K → BurnsideRing G → BurnsideRing G)
    (hadd : ∀ a a' b, F (a + a') b = F a b + F a' b) (hpol : ∀ a, IsPolynomialMap (F a))
    (hF : ∀ (c : OrbitType K → ℕ) (d : OrbitType G → ℕ), F (classOf (realization c))
      (classOf (realization d)) = classOf (PowerQuotient ρ (realization c) (realization d))) :
    F = powerQuotient ρ := by
  have h1 : ∀ c : OrbitType K → ℕ, F (classOf (realization c)) =
      powerQuotient ρ (classOf (realization c)) := fun c =>
    (hpol _).ext (isPolynomialMap_powerQuotient ρ _) fun d => by rw [hF, powerQuotient_classOf]
  funext a b
  obtain ⟨c, d, hcd⟩ : ∃ c d : OrbitType K → ℕ,
      a + classOf (realization d) = classOf (realization c) :=
    ⟨_, _, by rw [← sub_eq_iff_eq_add.1 (eq_classOf_sub_classOf a).symm]⟩
  have h2 := hadd a (classOf (realization d)) b
  have h3 := powerQuotient_add ρ a (classOf (realization d)) b
  rw [hcd, h1] at h2
  rw [hcd] at h3
  rw [h1, h3] at h2
  exact (add_right_cancel h2).symm

end BurnsideRing

end TopComb
