module

public import TopComb.BurnsideRing.Functoriality
public import TopComb.BurnsideRing.Induction

/-!
# Finite sets with two commuting group actions

Let `G`, `H`, `K` be finite groups. A finite set with a left action of `G` and a commuting right
action of `H` is a finite `(G × H)`-set `X`, where `(g, h)` acts by `x ↦ g x h⁻¹`. We define the
balanced product `X ×_H Y` of a `(G, H)`-set and an `(H, K)`-set, show that it is additive in both
variables, associative, and that the group `G` with left and right translation is a unit. This gives
a biadditive composition `bisetComp` of the Burnside groups `A(G × H)`.
-/

@[expose] public section

noncomputable section

open MulAction

namespace TopComb.GlobalMackey

open BurnsideRing

section Balanced

variable {G H K L : Type*} [Group G] [Group H] [Group K] [Group L]

section Defs

variable (H) (X Y : Type*) [MulAction (G × H) X] [MulAction (H × K) Y]

/-- The relation `(x h, y) ∼ (x, h y)` on the product of a `(G, H)`-set and an `(H, K)`-set. -/
def balancedSetoid : Setoid (X × Y) where
  r p q := ∃ h : H, q.1 = ((1 : G), h) • p.1 ∧ q.2 = (h, (1 : K)) • p.2
  iseqv :=
    { refl := fun p => ⟨1, (one_smul (G × H) p.1).symm, (one_smul (H × K) p.2).symm⟩
      symm := fun {p q} ⟨h, h1, h2⟩ => ⟨h⁻¹, by
        rw [h1, smul_smul, Prod.mk_mul_mk, one_mul, inv_mul_cancel]
        exact (one_smul (G × H) p.1).symm, by
        rw [h2, smul_smul, Prod.mk_mul_mk, one_mul, inv_mul_cancel]
        exact (one_smul (H × K) p.2).symm⟩
      trans := fun {p q r} ⟨h, h1, h2⟩ ⟨h', h3, h4⟩ => ⟨h' * h, by
        rw [h3, h1, smul_smul, Prod.mk_mul_mk, one_mul], by
        rw [h4, h2, smul_smul, Prod.mk_mul_mk, one_mul]⟩ }

/-- The balanced product `X ×_H Y` of a `(G, H)`-set `X` and an `(H, K)`-set `Y`. -/
def Balanced : Type _ := Quotient (balancedSetoid (G := G) (K := K) H X Y)

end Defs

namespace Balanced

variable {X Y : Type*} [MulAction (G × H) X] [MulAction (H × K) Y]

/-- The class of a pair in the balanced product. -/
def mk (x : X) (y : Y) : Balanced (G := G) (K := K) H X Y :=
  Quotient.mk (balancedSetoid H X Y) (x, y)

lemma exists_mk (z : Balanced (G := G) (K := K) H X Y) : ∃ x y, mk x y = z := by
  induction z using Quotient.ind with | _ p => exact ⟨p.1, p.2, rfl⟩

lemma mk_smul (h : H) (x : X) (y : Y) :
    (mk (((1 : G), h) • x) ((h, (1 : K)) • y) : Balanced (G := G) (K := K) H X Y) = mk x y :=
  (Quotient.sound ⟨h, rfl, rfl⟩ : mk x y = _).symm

lemma mk_eq_iff {x x' : X} {y y' : Y} :
    (mk x y : Balanced (G := G) (K := K) H X Y) = mk x' y' ↔
      ∃ h : H, x' = ((1 : G), h) • x ∧ y' = (h, (1 : K)) • y :=
  Quotient.eq (r := balancedSetoid H X Y)

/-- A map on the balanced product from a map on pairs. -/
def map {Z : Type*} (f : X → Y → Z)
    (hf : ∀ (h : H) x y, f (((1 : G), h) • x) ((h, (1 : K)) • y) = f x y) :
    Balanced (G := G) (K := K) H X Y → Z :=
  Quotient.lift (fun p => f p.1 p.2) fun p q ⟨h, h1, h2⟩ => by
    rw [h1, h2]
    exact (hf h p.1 p.2).symm

lemma map_mk {Z : Type*} (f : X → Y → Z)
    (hf : ∀ (h : H) x y, f (((1 : G), h) • x) ((h, (1 : K)) • y) = f x y) (x : X) (y : Y) :
    map f hf (mk x y) = f x y := rfl

/-- `G` acts on `X ×_H Y` on the left and `K` acts on the right. -/
instance : MulAction (G × K) (Balanced (G := G) (K := K) H X Y) where
  smul a := map (fun x y => mk ((a.1, (1 : H)) • x) (((1 : H), a.2) • y)) fun h x y => by
    refine mk_eq_iff.mpr ⟨h⁻¹, ?_, ?_⟩ <;> simp [smul_smul]
  one_smul z := by
    obtain ⟨x, y, rfl⟩ := exists_mk z
    exact congrArg₂ mk (one_smul (G × H) x) (one_smul (H × K) y)
  mul_smul a b z := by
    obtain ⟨x, y, rfl⟩ := exists_mk z
    change mk _ _ = mk (_ • _ • x) (_ • _ • y)
    simp [smul_smul]

lemma smul_mk (a : G × K) (x : X) (y : Y) :
    a • (mk x y : Balanced (G := G) (K := K) H X Y) =
      mk ((a.1, (1 : H)) • x) (((1 : H), a.2) • y) := rfl

instance [Finite X] [Finite Y] : Finite (Balanced (G := G) (K := K) H X Y) :=
  inferInstanceAs (Finite (Quotient (balancedSetoid H X Y)))

/-- Isomorphisms of the two factors induce an isomorphism of the balanced products. -/
def congr {X' Y' : Type*} [MulAction (G × H) X'] [MulAction (H × K) Y']
    (e : GSetEquiv (G × H) X X') (f : GSetEquiv (H × K) Y Y') :
    GSetEquiv (G × K) (Balanced (G := G) (K := K) H X Y) (Balanced (G := G) (K := K) H X' Y') where
  toFun := map (fun x y => mk (e x) (f y)) fun h x y => by
    rw [e.map_smul, f.map_smul, mk_smul]
  invFun := map (fun x y => mk (e.symm x) (f.symm y)) fun h x y => by
    rw [e.symm.map_smul, f.symm.map_smul, mk_smul]
  left_inv z := by
    obtain ⟨x, y, rfl⟩ := exists_mk z
    exact congrArg₂ mk (e.toEquiv.symm_apply_apply x) (f.toEquiv.symm_apply_apply y)
  right_inv z := by
    obtain ⟨x, y, rfl⟩ := exists_mk z
    exact congrArg₂ mk (e.toEquiv.apply_symm_apply x) (f.toEquiv.apply_symm_apply y)
  map_smul' a z := by
    obtain ⟨x, y, rfl⟩ := exists_mk z
    exact congrArg₂ mk (e.map_smul _ x) (f.map_smul _ y)

/-- The balanced product commutes with disjoint unions in the second variable. -/
def sigmaRight {ι : Type*} (Z : ι → Type*) [∀ i, MulAction (H × K) (Z i)] :
    GSetEquiv (G × K) (Σ i, Balanced (G := G) (K := K) H X (Z i))
      (Balanced (G := G) (K := K) H X (Σ i, Z i)) where
  toFun p := map (fun x z => mk x ⟨p.1, z⟩) (fun h x z => mk_smul h x (⟨p.1, z⟩ : Σ i, Z i)) p.2
  invFun := map (fun x z => ⟨z.1, mk x z.2⟩) fun h x z =>
    Sigma.ext rfl (heq_of_eq (mk_smul h x z.2))
  left_inv p := by
    obtain ⟨i, z⟩ := p
    obtain ⟨x, y, rfl⟩ := exists_mk z
    rfl
  right_inv z := by
    obtain ⟨x, y, rfl⟩ := exists_mk z
    rfl
  map_smul' a p := by
    obtain ⟨i, z⟩ := p
    obtain ⟨x, y, rfl⟩ := exists_mk z
    rfl

/-- The balanced product commutes with disjoint unions in the first variable. -/
def sigmaLeft {ι : Type*} (Z : ι → Type*) [∀ i, MulAction (G × H) (Z i)] :
    GSetEquiv (G × K) (Σ i, Balanced (G := G) (K := K) H (Z i) Y)
      (Balanced (G := G) (K := K) H (Σ i, Z i) Y) where
  toFun p := map (fun z y => mk ⟨p.1, z⟩ y) (fun h z y => mk_smul h (⟨p.1, z⟩ : Σ i, Z i) y) p.2
  invFun := map (fun z y => ⟨z.1, mk z.2 y⟩) fun h z y =>
    Sigma.ext rfl (heq_of_eq (mk_smul h z.2 y))
  left_inv p := by
    obtain ⟨i, z⟩ := p
    obtain ⟨x, y, rfl⟩ := exists_mk z
    rfl
  right_inv z := by
    obtain ⟨x, y, rfl⟩ := exists_mk z
    rfl
  map_smul' a p := by
    obtain ⟨i, z⟩ := p
    obtain ⟨x, y, rfl⟩ := exists_mk z
    rfl

/-- The balanced product is associative. -/
def assoc {Z : Type*} [MulAction (K × L) Z] :
    GSetEquiv (G × L)
      (Balanced (G := G) (K := L) K (Balanced (G := G) (K := K) H X Y) Z)
      (Balanced (G := G) (K := L) H X (Balanced (G := H) (K := L) K Y Z)) where
  toFun := map (fun p z => map (fun x y => mk x (mk y z)) (fun h x y => by
      rw [← mk_smul (G := G) (K := L) h x (mk y z), smul_mk]
      congr 2
      exact (one_smul (K × L) z).symm) p) fun k p z => by
    obtain ⟨x, y, rfl⟩ := exists_mk p
    rw [smul_mk]
    exact congrArg₂ mk (one_smul (G × H) x) (mk_smul k y z)
  invFun := map (fun x p => map (fun y z => mk (mk x y) z) (fun k y z => by
      rw [← mk_smul (G := G) (K := L) k (mk x y) z, smul_mk]
      congr 2
      exact (one_smul (G × H) x).symm) p) fun h x p => by
    obtain ⟨y, z, rfl⟩ := exists_mk p
    rw [smul_mk]
    exact congrArg₂ mk (mk_smul h x y) (one_smul (K × L) z)
  left_inv p := by
    obtain ⟨p, z, rfl⟩ := exists_mk p
    obtain ⟨x, y, rfl⟩ := exists_mk p
    rfl
  right_inv p := by
    obtain ⟨x, p, rfl⟩ := exists_mk p
    obtain ⟨y, z, rfl⟩ := exists_mk p
    rfl
  map_smul' a p := by
    obtain ⟨p, z, rfl⟩ := exists_mk p
    obtain ⟨x, y, rfl⟩ := exists_mk p
    change mk _ (mk _ _) = mk _ (mk _ _)
    congr 2

end Balanced

/-- The group `G` with the action of `G` by left and by right translation. -/
@[ext] structure Translation (G : Type*) where
  /-- The underlying element of the group. -/
  val : G

namespace Translation

/-- `(g, g')` acts on `G` by `u ↦ g u g'⁻¹`. -/
instance : MulAction (G × G) (Translation G) where
  smul a u := ⟨a.1 * u.val * a.2⁻¹⟩
  one_smul u := Translation.ext (by change 1 * u.val * 1⁻¹ = u.val; simp)
  mul_smul a b u := Translation.ext (by
    change a.1 * b.1 * u.val * (a.2 * b.2)⁻¹ = a.1 * (b.1 * u.val * b.2⁻¹) * a.2⁻¹
    simp [mul_assoc])

lemma val_smul (a : G × G) (u : Translation G) : (a • u).val = a.1 * u.val * a.2⁻¹ := rfl

instance [Finite G] : Finite (Translation G) :=
  Finite.of_injective Translation.val fun _ _ => Translation.ext

variable {X : Type*} [MulAction (G × H) X]

/-- The group `G` is a left unit for the balanced product. -/
def leftUnit :
    GSetEquiv (G × H) (Balanced (G := G) (K := H) G (Translation G) X) X where
  toFun := Balanced.map (fun u x => (u.val, (1 : H)) • x) fun h u x => by
    simp [val_smul, smul_smul]
  invFun x := Balanced.mk ⟨1⟩ x
  left_inv p := by
    obtain ⟨u, x, rfl⟩ := Balanced.exists_mk p
    refine Balanced.mk_eq_iff.mpr ⟨u.val⁻¹, Translation.ext ?_, ?_⟩
    · simp [val_smul]
    · change x = (u.val⁻¹, (1 : H)) • (u.val, (1 : H)) • x
      rw [smul_smul, Prod.mk_mul_mk, inv_mul_cancel, one_mul]
      exact (one_smul (G × H) x).symm
  right_inv x := one_smul (G × H) x
  map_smul' a p := by
    obtain ⟨u, x, rfl⟩ := Balanced.exists_mk p
    change (a.1 * u.val * 1⁻¹, (1 : H)) • ((1 : G), a.2) • x = a • (u.val, (1 : H)) • x
    simp [smul_smul, Prod.mul_def]

/-- The group `H` is a right unit for the balanced product. -/
def rightUnit :
    GSetEquiv (G × H) (Balanced (G := G) (K := H) H X (Translation H)) X where
  toFun := Balanced.map (fun x u => ((1 : G), u.val⁻¹) • x) fun h x u => by
    simp [val_smul, smul_smul]
  invFun x := Balanced.mk x ⟨1⟩
  left_inv p := by
    obtain ⟨x, u, rfl⟩ := Balanced.exists_mk p
    refine Balanced.mk_eq_iff.mpr ⟨u.val, ?_, Translation.ext ?_⟩
    · change x = ((1 : G), u.val) • ((1 : G), u.val⁻¹) • x
      rw [smul_smul, Prod.mk_mul_mk, mul_inv_cancel, one_mul]
      exact (one_smul (G × H) x).symm
    · simp [val_smul]
  right_inv x := by
    change ((1 : G), (1 : H)⁻¹) • x = x
    rw [inv_one]
    exact one_smul (G × H) x
  map_smul' a p := by
    obtain ⟨x, u, rfl⟩ := Balanced.exists_mk p
    change ((1 : G), (1 * u.val * a.2⁻¹)⁻¹) • (a.1, (1 : H)) • x = a • ((1 : G), u.val⁻¹) • x
    simp [smul_smul, Prod.mul_def]

end Translation

end Balanced

section Composition

variable {G H K L : Type*} [Group G] [Group H] [Group K] [Group L] [Finite G] [Finite H] [Finite K]
  [Finite L]

/-- The balanced product with a fixed first factor, as an additive map `A(H × K) → A(G × K)`. -/
def bisetCompRight (X : Type*) [MulAction (G × H) X] [Finite X] :
    BurnsideRing (H × K) →+ BurnsideRing (G × K) :=
  lift fun o => classOf (Balanced (G := G) (K := K) H X ((H × K) ⧸ o.out))

lemma bisetCompRight_classOf (X : Type*) [MulAction (G × H) X] [Finite X] (Y : Type*)
    [MulAction (H × K) Y] [Finite Y] :
    bisetCompRight (G := G) (H := H) (K := K) X (classOf Y) =
      classOf (Balanced (G := G) (K := K) H X Y) := by
  have := Fintype.ofFinite (orbitRel.Quotient (H × K) Y)
  rw [classOf_eq_sum_orbitClass, map_sum,
    ← classOf_congr (Balanced.congr (GSetEquiv.refl _ X) (orbitDecomposition (H × K) Y)),
    ← classOf_congr (Balanced.sigmaRight _), classOf_sigma]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [bisetCompRight, lift_orbitClass]
  exact classOf_congr (Balanced.congr (GSetEquiv.refl _ X)
    (quotientEquivOfIsConjugate (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out _))))

/-- The biadditive composition `A(G × H) × A(H × K) → A(G × K)` with `([X], [Y]) ↦ [X ×_H Y]`. -/
def bisetComp : BurnsideRing (G × H) →+ BurnsideRing (H × K) →+ BurnsideRing (G × K) :=
  lift fun o => bisetCompRight (G := G) (H := H) ((G × H) ⧸ o.out)

/-- The composition is given on classes by the balanced product. -/
theorem bisetComp_classOf (X : Type*) [MulAction (G × H) X] [Finite X] (Y : Type*)
    [MulAction (H × K) Y] [Finite Y] :
    bisetComp (classOf X : BurnsideRing (G × H)) (classOf Y : BurnsideRing (H × K)) =
      classOf (Balanced (G := G) (K := K) H X Y) := by
  have := Fintype.ofFinite (orbitRel.Quotient (G × H) X)
  rw [classOf_eq_sum_orbitClass (G := G × H) X, map_sum, AddMonoidHom.finsetSum_apply,
    ← classOf_congr (G := G × K) (Balanced.congr (orbitDecomposition (G × H) X)
      (GSetEquiv.refl (H × K) Y)),
    ← classOf_congr (G := G × K) (Balanced.sigmaLeft _), classOf_sigma]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [bisetComp, lift_orbitClass, bisetCompRight_classOf]
  exact classOf_congr (Balanced.congr
    (quotientEquivOfIsConjugate (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out _)))
    (GSetEquiv.refl _ Y))

lemma addHom_ext_classOf {A : Type*} [AddCommGroup A] {f g : BurnsideRing G →+ A}
    (h : ∀ L : Subgroup G, f (classOf (G ⧸ L)) = g (classOf (G ⧸ L))) : f = g :=
  addHom_ext fun o => by
    have := h o.out
    rwa [classOf_quotient, OrbitType.mk_out] at this

/-- The composition is associative. -/
theorem bisetComp_assoc (x : BurnsideRing (G × H)) (y : BurnsideRing (H × K))
    (z : BurnsideRing (K × L)) :
    bisetComp (bisetComp x y) z = bisetComp x (bisetComp y z) := by
  have h1 (M : Subgroup (G × H)) (N : Subgroup (H × K)) :
      bisetComp (K := L) (bisetComp (classOf ((G × H) ⧸ M) : BurnsideRing (G × H))
          (classOf ((H × K) ⧸ N) : BurnsideRing (H × K))) =
        (bisetComp (K := L) (classOf ((G × H) ⧸ M) : BurnsideRing (G × H))).comp
          (bisetComp (K := L) (classOf ((H × K) ⧸ N) : BurnsideRing (H × K))) :=
    addHom_ext_classOf fun P => by
      rw [AddMonoidHom.comp_apply, bisetComp_classOf, bisetComp_classOf, bisetComp_classOf,
        bisetComp_classOf]
      exact classOf_congr Balanced.assoc
  have h2 (M : Subgroup (G × H)) :
      (bisetComp.flip z).comp (bisetComp (K := K)
          (classOf ((G × H) ⧸ M) : BurnsideRing (G × H))) =
        (bisetComp (K := L) (classOf ((G × H) ⧸ M) : BurnsideRing (G × H))).comp
          (bisetComp.flip z) :=
    addHom_ext_classOf fun N => DFunLike.congr_fun (h1 M N) z
  have h3 : (bisetComp.flip z).comp (bisetComp.flip y) = bisetComp.flip (bisetComp y z) :=
    addHom_ext_classOf fun M => DFunLike.congr_fun (h2 M) y
  exact DFunLike.congr_fun h3 x

/-- The class of the group with left and right translation is a left unit. -/
theorem bisetComp_one_left (x : BurnsideRing (G × H)) :
    bisetComp (classOf (Translation G)) x = x := by
  have h : bisetComp (classOf (Translation G)) = AddMonoidHom.id (BurnsideRing (G × H)) :=
    addHom_ext_classOf fun M => by
      rw [bisetComp_classOf, classOf_congr Translation.leftUnit]
      rfl
  exact DFunLike.congr_fun h x

/-- The class of the group with left and right translation is a right unit. -/
theorem bisetComp_one_right (x : BurnsideRing (G × H)) :
    bisetComp x (classOf (Translation H)) = x := by
  have h : bisetComp.flip (classOf (Translation H)) = AddMonoidHom.id (BurnsideRing (G × H)) :=
    addHom_ext_classOf fun M => by
      rw [AddMonoidHom.flip_apply, bisetComp_classOf, classOf_congr Translation.rightUnit]
      rfl
  exact DFunLike.congr_fun h x

end Composition

end TopComb.GlobalMackey
