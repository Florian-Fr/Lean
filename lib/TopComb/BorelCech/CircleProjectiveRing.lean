module

public import TopComb.BorelCech.CircleLocalization
public import TopComb.CechBorel.ProjectiveCircle

/-!
# The equivariant Čech cohomology ring

For a topological group `G` and a `G`-space `X` the ring `Ȟ_G^*(X; R) = ⨁ₙ Ȟⁿ(EG ×_G X; R)` with the
cup product (`BorelCech.EquivariantRing`), its maps for homomorphisms of groups and equivariant
maps (`BorelCech.equivariantRingMap`), and the restriction to the fibre
(`BorelCech.fibreRestriction`).

For the circle the ring contains the central element `t` of degree `2` (`BorelCech.circleElement`),
and the Gysin sequence takes the following form: a homogeneous class whose restriction to the fibre
is zero is a multiple of `t` (`BorelCech.exists_circleElement_mul`). Hence, if the classes
`1, a, …, aʰ` generate `Ȟ^*(X; R)` as a module and `α` is an equivariant class that restricts to
`a`, every equivariant class is a sum of products `Pⱼ(t) αʲ` with polynomials `Pⱼ`
(`BorelCech.exists_sum_aeval_mul_pow`); compare Bredon, *Introduction to Compact Transformation
Groups*, p. 395.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages DirectSum

universe v

namespace TopComb.BorelCech

section Maps

/-- Composites of the ring maps of continuous maps, with the composite given pointwise. -/
theorem cohomologyRingMap_comp_eq {R : Type v} [CommRing R] {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {g : Y → Z} {l : X → Z}
    (hf : Continuous f) (hg : Continuous g) (hl : Continuous l) (h : ∀ x, g (f x) = l x)
    (x : Cech.CohomologyRing R Z) :
    Cech.cohomologyRingMap hf (Cech.cohomologyRingMap hg x) = Cech.cohomologyRingMap hl x := by
  obtain rfl : g ∘ f = l := funext h
  exact (Cech.cohomologyRingMap_comp hf hg hl x).symm

/-- The ring map of a map that is pointwise the identity. -/
theorem cohomologyRingMap_eq_self {R : Type v} [CommRing R] {X : Type} [TopologicalSpace X]
    {f : X → X} (hf : Continuous f) (h : ∀ x, f x = x) (x : Cech.CohomologyRing R X) :
    Cech.cohomologyRingMap hf x = x := by
  obtain rfl : f = id := funext h
  refine DFinsupp.ext fun n => ?_
  rw [Cech.cohomologyRingMap_apply]
  exact groupMap_id hf _

variable (R : Type v) [CommRing R] {G H K : Type} [Group G] [TopologicalSpace G] [Group H]
  [TopologicalSpace H] [Group K] [TopologicalSpace K] {X Y Z : Type} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G X] [MulAction H Y] [MulAction K Z]

variable (G X) in
/-- **The equivariant cohomology ring** `Ȟ_G^*(X; R) = ⨁ₙ Ȟⁿ(EG ×_G X; R)`. -/
abbrev EquivariantRing : Type v := Cech.CohomologyRing R (AssocSpace G (MilnorJoin G) X)

/-- The map `EG ×_G X → EH ×_H Y` of a homomorphism `φ : G → H` and a `φ`-equivariant map
`f : X → Y`. -/
def assocHom (φ : G →ₜ* H) (f : C(X, Y)) (hf : ∀ g x, f (g • x) = φ g • f x) :
    C(AssocSpace G (MilnorJoin G) X, AssocSpace H (MilnorJoin H) Y) :=
  assocMap φ.toMonoidHom (MilnorJoin.mapHom φ) f (MilnorJoin.mapHom_smul φ) hf

/-- **The ring map** `Ȟ_H^*(Y; R) → Ȟ_G^*(X; R)` of a homomorphism `φ : G → H` and a
`φ`-equivariant map `f : X → Y`. -/
def equivariantRingMap (φ : G →ₜ* H) (f : C(X, Y)) (hf : ∀ g x, f (g • x) = φ g • f x) :
    EquivariantRing R H Y →ₐ[R] EquivariantRing R G X :=
  Cech.cohomologyRingMap (assocHom φ f hf).continuous

/-- Composites. -/
theorem equivariantRingMap_comp {φ : G →ₜ* H} {ψ : H →ₜ* K} {χ : G →ₜ* K} {f : C(X, Y)}
    {g : C(Y, Z)} {l : C(X, Z)} (hf : ∀ g x, f (g • x) = φ g • f x)
    (hg : ∀ c x, g (c • x) = ψ c • g x) (hl : ∀ c x, l (c • x) = χ c • l x)
    (hχ : ∀ c, ψ (φ c) = χ c) (hgf : ∀ x, g (f x) = l x) (x : EquivariantRing R K Z) :
    equivariantRingMap R φ f hf (equivariantRingMap R ψ g hg x) =
      equivariantRingMap R χ l hl x := by
  refine cohomologyRingMap_comp_eq _ _ _ (fun z => Quotient.inductionOn z fun q => ?_) x
  refine congrArg (Quotient.mk (orbitRel K (MilnorJoin K × Z))) (Prod.ext ?_ (hgf q.2))
  exact MilnorJoin.ext (fun _ => rfl) fun _ _ _ => hχ _

/-- The identity. -/
theorem equivariantRingMap_id (h : ∀ (g : G) (x : X), ContinuousMap.id X (g • x) =
    ContinuousMonoidHom.id G g • x) (x : EquivariantRing R G X) :
    equivariantRingMap R (ContinuousMonoidHom.id G) (ContinuousMap.id X) h x = x :=
  cohomologyRingMap_eq_self _ (fun z => Quotient.inductionOn z fun _ => rfl) x

variable (G X) in
/-- **The restriction to the fibre** `Ȟ_G^*(X; R) → Ȟ^*(X; R)`. -/
def fibreRestriction : EquivariantRing R G X →ₐ[R] Cech.CohomologyRing R X :=
  Cech.cohomologyRingMap (fibreIncl G X (vertexPoint 0 (1 : G))).continuous

/-- A homomorphism maps the first vertex of the join to the first vertex. -/
theorem mapHom_vertexPoint (φ : G →ₜ* H) (n : ℕ) :
    MilnorJoin.mapHom φ (vertexPoint n (1 : G)) = vertexPoint n (1 : H) :=
  MilnorJoin.ext (fun _ => rfl) fun _ _ _ => map_one φ

/-- The restriction to the fibre is natural. -/
theorem fibreRestriction_equivariantRingMap (φ : G →ₜ* H) (f : C(X, Y))
    (hf : ∀ g x, f (g • x) = φ g • f x) (x : EquivariantRing R H Y) :
    fibreRestriction R G X (equivariantRingMap R φ f hf x) =
      Cech.cohomologyRingMap f.continuous (fibreRestriction R H Y x) := by
  have h₁ := (fibreIncl G X (vertexPoint 0 (1 : G))).continuous
  have h₂ := (assocHom φ f hf).continuous
  have h₃ := (fibreIncl H Y (vertexPoint 0 (1 : H))).continuous
  have h₄ := ((fibreIncl H Y (vertexPoint 0 (1 : H))).comp f).continuous
  have e : ∀ z, assocHom φ f hf (fibreIncl G X (vertexPoint 0 (1 : G)) z) =
      ((fibreIncl H Y (vertexPoint 0 (1 : H))).comp f) z := fun z =>
    congrArg (fun q => Quotient.mk (orbitRel H (MilnorJoin H × Y)) (q, f z))
      (mapHom_vertexPoint φ 0)
  exact (cohomologyRingMap_comp_eq h₁ h₂ h₄ e x).trans
    (cohomologyRingMap_comp_eq f.continuous h₃ h₄ (fun _ => rfl) x).symm

end Maps

section Groups

variable (G : Type) [Group G] [TopologicalSpace G] (X : Type) [TopologicalSpace X] [MulAction G X]
  (R : Type v) [CommRing R]

/-- The group `Ȟⁿ_G(X; R)` as the cohomology of the space `EG ×_G X` without a subspace. -/
def groupEquiv (n : ℕ) : cohomology G X ∅ (Smith.fieldCoeff.{v, 0} R) n ≃ₗ[R]
    Cech.CohomologyGroup R (AssocSpace G (MilnorJoin G) X) n :=
  LinearEquiv.ofBijective (Cech.cohomologyMap (G := PUnit.{1}) .rel _ n continuous_id
    (fun _ _ => rfl) (empty_subset _)).hom (bijective_cohomologyMap_id_of_eq orbitSet_empty.symm _)

variable {G X R}

theorem groupEquiv_cup {p q n : ℕ} (h : p + q = n)
    (a : cohomology G X ∅ (Smith.fieldCoeff.{v, 0} R) p)
    (b : cohomology G X ∅ (Smith.fieldCoeff.{v, 0} R) q) :
    groupEquiv G X R n (cup (Smith.smulPairing R _) (empty_subset (∅ ∪ ∅)) h a b) =
      ringCup h (groupEquiv G X R p a) (groupEquiv G X R q b) :=
  Cech.cohomologyMap_cup continuous_id (fun _ _ => rfl) _ _ _ _ _ _ h a b

theorem groupEquiv_one : groupEquiv G X R 0 (one G (MilnorJoin G) X R) = Cech.one PUnit.{1} _ R :=
  (Cech.cohomologyMap_cohomologyMap_apply _ 0 continuous_id continuous_id continuous_id
      (fun _ => rfl)
    _ _ (empty_subset _) _).trans (Cech.cohomologyMap_one _)

variable {H : Type} [Group H] [TopologicalSpace H] {Y : Type} [TopologicalSpace Y] [MulAction H Y]

theorem groupMap_groupEquiv (φ : G →ₜ* H) (f : C(X, Y)) (hf : ∀ g x, f (g • x) = φ g • f x)
    {n : ℕ} (y : cohomology H Y ∅ (Smith.fieldCoeff.{v, 0} R) n) :
    groupMap (assocHom φ f hf).continuous n (groupEquiv H Y R n y) =
      groupEquiv G X R n ((map φ f hf (empty_subset _) _ n).hom y) :=
  (Cech.cohomologyMap_cohomologyMap_apply _ n (assocHom φ f hf).continuous continuous_id
    (assocHom φ f hf).continuous (fun _ => rfl) _ _ (empty_subset _) y).trans
    (Cech.cohomologyMap_cohomologyMap_apply _ n continuous_id (assocHom φ f hf).continuous
      (assocHom φ f hf).continuous (fun _ => rfl) _ _ (empty_subset _) y).symm

/-- **The ring map on homogeneous classes.** -/
theorem equivariantRingMap_of (φ : G →ₜ* H) (f : C(X, Y)) (hf : ∀ g x, f (g • x) = φ g • f x)
    {n : ℕ} (y : cohomology H Y ∅ (Smith.fieldCoeff.{v, 0} R) n) :
    equivariantRingMap R φ f hf (of (Cech.CohomologyGroup R _) n (groupEquiv H Y R n y)) =
      of (Cech.CohomologyGroup R _) n
        (groupEquiv G X R n ((map φ f hf (empty_subset _) _ n).hom y)) :=
  (Cech.cohomologyRingMap_of _ n _).trans (congrArg _ (groupMap_groupEquiv φ f hf y))

/-- **The restriction to the fibre on homogeneous classes.** -/
theorem fibreRestriction_of {n : ℕ} (y : cohomology G X ∅ (Smith.fieldCoeff.{v, 0} R) n) :
    fibreRestriction R G X (of (Cech.CohomologyGroup R _) n (groupEquiv G X R n y)) =
      of (Cech.CohomologyGroup R X) n ((fibreMap ∅ _ n).hom y) :=
  (Cech.cohomologyRingMap_of _ n _).trans (congrArg _ (Cech.cohomologyMap_cohomologyMap_apply _ n
    (fibreIncl G X (vertexPoint 0 (1 : G))).continuous continuous_id
    (fibreIncl G X (vertexPoint 0 (1 : G))).continuous (fun _ => rfl) _ _ _ y))

end Groups

section Circle

variable (R : Type v) [CommRing R] (X : Type) [TopologicalSpace X] [MulAction Circle X]

/-- The map to the point is equivariant. -/
theorem const_equivariant {G H Y : Type} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] [TopologicalSpace Y] [MulAction G Y] (φ : G →ₜ* H) (g : G) (y : Y) :
    ContinuousMap.const Y PUnit.unit.{1} (g • y) = φ g • ContinuousMap.const Y PUnit.unit.{1} y :=
  rfl

/-- **The class** `t ∈ Ȟ²_{S¹}(X; R)`: the image of the generator of `H²(BS¹; R)`. -/
def circleElement : EquivariantRing R Circle X :=
  equivariantRingMap R (ContinuousMonoidHom.id Circle) (.const X PUnit.unit)
    (const_equivariant _) (circleRingEquiv R Polynomial.X)

variable {X}

/-- The class `t` is homogeneous of degree `2`. -/
theorem circleElement_eq : circleElement R X = of (Cech.CohomologyGroup R _) 2
    (groupEquiv Circle X R 2 ((fromPoint Circle (MilnorJoin Circle) R X 2).hom (circleClass R))) :=
  (congrArg _ (circleRingEquiv_X R)).trans (equivariantRingMap_of _ _ _ (circleClass R))

/-- The class `t` is natural. -/
theorem equivariantRingMap_circleElement {Y : Type} [TopologicalSpace Y] [MulAction Circle Y]
    (f : C(X, Y)) (hf : ∀ g x, f (g • x) = ContinuousMonoidHom.id Circle g • f x) :
    equivariantRingMap R (ContinuousMonoidHom.id Circle) f hf (circleElement R Y) =
      circleElement R X :=
  equivariantRingMap_comp R _ _ _ (fun _ => rfl) (fun _ => rfl) _

variable {R}

/-- The product with `t` on homogeneous classes. -/
theorem circleElement_mul_of {i n : ℕ} (h : 2 + i = n)
    (y : cohomology Circle X ∅ (Smith.fieldCoeff.{v, 0} R) i) :
    circleElement R X * of (Cech.CohomologyGroup R _) i (groupEquiv Circle X R i y) =
      of (Cech.CohomologyGroup R _) n (groupEquiv Circle X R n (act h (circleClass R) y)) := by
  rw [circleElement_eq, of_mul_of_eq h, ← groupEquiv_cup]
  rfl

/-- **The class `t` is central.** -/
theorem circleElement_mul_comm (x : EquivariantRing R Circle X) :
    circleElement R X * x = x * circleElement R X := by
  induction x using DirectSum.induction_on with
  | zero => rw [mul_zero, zero_mul]
  | of n x =>
    rw [circleElement_eq, of_mul_of_eq (rfl : 2 + n = 2 + n), of_mul_of_eq (Nat.add_comm n 2),
      ringCup, cechCup_comm (Smith.smulPairing R _) (Smith.smulPairing R _) (fun a b => ?_)
        (empty_subset _) (empty_subset _) rfl (Nat.add_comm n 2),
      (even_two.mul_right n).neg_one_pow, one_smul]
    exact ULift.ext (mul_comm _ _)
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]

section Gysin

variable [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X]

/-- The restriction of `t` to the fibre is zero. -/
theorem fibreRestriction_circleElement : fibreRestriction R Circle X (circleElement R X) = 0 := by
  have h := ((isGysinSequence_circle (R := R) (X := X) (A := ⊥) isClosed_empty
    (Smith.fieldCoeff.{v, 0} R)).exact_t_π (i := 0) (n := 2) rfl).apply_apply_eq_zero
      (one Circle (MilnorJoin Circle) X R)
  have e : circleElement R X = circleElement R X *
      of (Cech.CohomologyGroup R _) 0 (groupEquiv Circle X R 0
        (one Circle (MilnorJoin Circle) X R)) := by
    rw [groupEquiv_one]
    exact (mul_one _).symm
  rw [e, circleElement_mul_of (rfl : 2 + 0 = 2), fibreRestriction_of]
  exact (congrArg _ h).trans (map_zero _)

/-- **The Gysin sequence in ring form**: a class of degree `n` whose restriction to the fibre is
zero is zero if `n < 2`, and it is a multiple of `t` if `n ≥ 2`. -/
theorem exists_circleElement_mul {n : ℕ}
    (x : Cech.CohomologyGroup R (AssocSpace Circle (MilnorJoin Circle) X) n)
    (hx : fibreRestriction R Circle X (of (Cech.CohomologyGroup R _) n x) = 0) :
    of (Cech.CohomologyGroup R _) n x = 0 ∨ ∃ (i : ℕ) (_ : 2 + i = n)
      (y : Cech.CohomologyGroup R (AssocSpace Circle (MilnorJoin Circle) X) i),
        circleElement R X * of (Cech.CohomologyGroup R _) i y =
          of (Cech.CohomologyGroup R _) n x := by
  obtain ⟨x, rfl⟩ := (groupEquiv Circle X R n).surjective x
  have hS := isGysinSequence_circle (R := R) (X := X) (A := ⊥) isClosed_empty
      (Smith.fieldCoeff.{v, 0} R)
  rw [fibreRestriction_of] at hx
  have hx' := DirectSum.of_injective n (hx.trans (map_zero _).symm)
  by_cases hn : n < 2
  · left
    rw [hS.injective_π n hn (hx'.trans (map_zero _).symm)]
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
    obtain ⟨y, hy⟩ := (hS.exact_t_π (i := i) rfl x).1 hx'
    refine Or.inr ⟨i, rfl, groupEquiv Circle X R i y, ?_⟩
    rw [circleElement_mul_of rfl]
    exact congrArg (fun z => of (Cech.CohomologyGroup R _) (2 + i) (groupEquiv Circle X R _ z)) hy

omit [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X] in
/-- The polynomials in `t` are central. -/
theorem aeval_circleElement_mul_comm (P : Polynomial R) (x : EquivariantRing R Circle X) :
    Polynomial.aeval (circleElement R X) P * x = x * Polynomial.aeval (circleElement R X) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, add_mul, mul_add, hP, hQ]
  | monomial k r =>
    rw [Polynomial.aeval_monomial, mul_assoc,
      ((show Commute (circleElement R X) x from circleElement_mul_comm x).pow_left k).eq,
      ← mul_assoc, Algebra.commutes, mul_assoc]

/-- The powers of a homogeneous class are homogeneous. -/
theorem exists_of_eq_pow {T : Type} [TopologicalSpace T] {N : ℕ} (a : Cech.CohomologyGroup R T N)
    (j : ℕ) : ∃ y, of (Cech.CohomologyGroup R T) N a ^ j =
      of (Cech.CohomologyGroup R T) (N * j) y := by
  induction j with
  | zero => exact ⟨Cech.one PUnit.{1} T R, pow_zero _⟩
  | succ j ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨_, by rw [pow_succ, hy, of_mul_of_eq (n := N * (j + 1)) (Nat.mul_succ N j).symm]⟩

/-- **The equivariant cohomology of a circle action whose fibre is generated by one class**: let the
powers `1, a, …, aʰ` generate the `R`-module `Ȟ^*(X; R)`, and let the homogeneous class `α`
restrict to `a`. Then every equivariant class is a sum `∑ Pⱼ(t) αʲ`, `j ≤ h`, with polynomials `Pⱼ`
(compare Bredon, *Introduction to Compact Transformation Groups*, p. 395). -/
theorem exists_sum_aeval_mul_pow {N h : ℕ}
    (α : Cech.CohomologyGroup R (AssocSpace Circle (MilnorJoin Circle) X) N)
    (hα : ∀ y : Cech.CohomologyRing R X, ∃ r : Fin (h + 1) → R,
      ∑ j, r j • fibreRestriction R Circle X (of (Cech.CohomologyGroup R _) N α) ^ (j : ℕ) = y)
    (x : EquivariantRing R Circle X) : ∃ P : Fin (h + 1) → Polynomial R,
      ∑ j, Polynomial.aeval (circleElement R X) (P j) *
        of (Cech.CohomologyGroup R _) N α ^ (j : ℕ) = x := by
  classical
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩
  | of n x =>
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    obtain ⟨r, hr⟩ := hα (fibreRestriction R Circle X (of (Cech.CohomologyGroup R _) n x))
    choose y hy using exists_of_eq_pow α
    -- the part of degree `n` of the lift `∑ rⱼ αʲ`
    let z : Cech.CohomologyGroup R (AssocSpace Circle (MilnorJoin Circle) X) n :=
      (∑ j : Fin (h + 1), r j • of (Cech.CohomologyGroup R _) N α ^ (j : ℕ) :
        EquivariantRing R Circle X) n
    have hz : of (Cech.CohomologyGroup R _) n z = ∑ j : Fin (h + 1),
        (if N * (j : ℕ) = n then r j else 0) • of (Cech.CohomologyGroup R _) N α ^ (j : ℕ) := by
      rw [show z = _ from DFinsupp.finsetSum_apply _ _ _, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hy, DirectSum.smul_apply]
      split_ifs with hj
      · subst hj
        rw [DirectSum.of_eq_same]
        exact (DirectSum.lof R ℕ (Cech.CohomologyGroup R _) _).map_smul (r j) (y j)
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj), smul_zero, map_zero, zero_smul]
    have hfz : fibreRestriction R Circle X (of (Cech.CohomologyGroup R _) n (x - z)) = 0 := by
      have e : groupMap (R := R) (fibreIncl Circle X (vertexPoint 0 (1 : Circle))).continuous n z =
          groupMap (R := R) (fibreIncl Circle X (vertexPoint 0 (1 : Circle))).continuous n x := by
        rw [← Cech.cohomologyRingMap_apply]
        have h₁ := congrArg (fun w : Cech.CohomologyRing R X => w n) hr
        have h₂ : fibreRestriction R Circle X (∑ j : Fin (h + 1), r j •
            of (Cech.CohomologyGroup R _) N α ^ (j : ℕ)) = ∑ j : Fin (h + 1), r j •
              fibreRestriction R Circle X (of (Cech.CohomologyGroup R _) N α) ^ (j : ℕ) := by
          simp only [map_sum, map_smul, map_pow]
        refine (congrArg (fun w : Cech.CohomologyRing R X => w n) h₂).trans (h₁.trans ?_)
        exact (congrArg (fun w : Cech.CohomologyRing R X => w n)
          (Cech.cohomologyRingMap_of _ n x)).trans (DirectSum.of_eq_same _ _)
      refine (Cech.cohomologyRingMap_of _ n (x - z)).trans ?_
      rw [map_sub, e, sub_self, map_zero]
    have hxz : of (Cech.CohomologyGroup R _) n x =
        of (Cech.CohomologyGroup R _) n (x - z) + of (Cech.CohomologyGroup R _) n z := by
      rw [← map_add, sub_add_cancel]
    rcases exists_circleElement_mul (x - z) hfz with h₀ | ⟨i, hi, w, hw⟩
    · refine ⟨fun j => Polynomial.C (if N * (j : ℕ) = n then r j else 0), ?_⟩
      rw [hxz, h₀, zero_add, hz]
      simp only [Polynomial.aeval_C, Algebra.smul_def]
    · obtain ⟨P, hP⟩ := ih i (by omega) w
      refine ⟨fun j => Polynomial.X * P j +
        Polynomial.C (if N * (j : ℕ) = n then r j else 0), ?_⟩
      rw [hxz, ← hw, ← hP, hz, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, add_mul, mul_assoc,
        Algebra.smul_def]

end Gysin

end Circle

end TopComb.BorelCech
