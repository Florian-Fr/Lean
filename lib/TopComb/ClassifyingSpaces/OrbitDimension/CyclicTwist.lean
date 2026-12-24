module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.RotationPairs
public import TopComb.ClassifyingSpaces.OrbitDimension.OrbitTriples
public import TopComb.ClassifyingSpaces.OrbitDimension.RelativeComparison
public import TopComb.Volovikov.Periodicity

/-!
# The circle space of a space with an action of `ℤ/p`

Let `G = ℤ/p` act on `X`, and on `S¹` by rotations. The space `Y = (X × S¹)/G` is a circle space by
`w [x, z] = [x, w⁻¹ z]`; it is the space `S¹ ×_G X` induced from `X`. For every circle space `Q` the
map `(q, x) ↦ (q, [x, 1])` induces a homeomorphism `(Q × X)/G ≅ (Q × Y)/S¹`. So statements about the
circle space `Y` give statements about `S^q ×_G X`. This is the reduction of the case `p ≠ 0` of
(6.2)–(6.5) in T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.6, p. 219, to the case
of the circle.

* `TopComb.OrbitDimension.Rotated`: a circle space as a `ℤ/p`-space;
* `TopComb.OrbitDimension.Twist`: the circle space `Y`, and `twistSub A`, the part over `A ⊆ X`;
* `TopComb.OrbitDimension.twistOrbits`: the homeomorphism `(Q × X)/G ≅ (Q × Y)/S¹`;
* `TopComb.OrbitDimension.hasCollar_twist`: the condition on the deformation passes to `Y`;
* `TopComb.OrbitDimension.twistPartHomeomorph`: the part of `Y` over `F ⊆ X` is the circle space of
  `F`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti
open TopComb.PairLocalization (H R pull rel)
open TopComb.RelativeDouble (pair orbitSet pairMap rel_rel mk_mem_orbitSet)
open scoped unitInterval

namespace TopComb.OrbitDimension

open OrbitPairs
open Volovikov.Periodicity (Cg)

/-- A homeomorphism of pairs induces isomorphisms in cohomology. -/
theorem bijective_rel_homeomorph {K : Type} [CommRing K] (M : ModuleCat.{0} K) {Z Z' : Type}
    [TopologicalSpace Z] [TopologicalSpace Z'] (e : Z ≃ₜ Z') {B : Set Z} {B' : Set Z'}
    (h : ∀ x, x ∈ B ↔ e x ∈ B') (n : ℕ) :
    Function.Bijective (rel M (pairMap (B := B) (B' := B') ⟨e, e.continuous⟩
      fun x hx ↦ (h x).1 hx) n) := by
  let i := TopPair.ofSubsetIso (X := TopCat.of Z) (Y := TopCat.of Z') (B := B) (B' := B') e h
  have hi : i.hom = pairMap (B := B) (B' := B') ⟨e, e.continuous⟩ fun x hx ↦ (h x).1 hx :=
    TopPair.ofSubsetIso_hom _ _
  exact hi ▸ bijective_rel_iso M i n

variable (p : ℕ) [NeZero p]

/-! ### Rotations -/

section Rotated

variable (Q : Type) [TopologicalSpace Q] [MulAction Circle Q]

/-- A circle space with the action of `ℤ/p` through the rotations `e^{2πij/p}`. -/
def Rotated (_p : ℕ) (Q : Type) : Type := Q

/-- The topology of the circle space. -/
instance : TopologicalSpace (Rotated p Q) := inferInstanceAs (TopologicalSpace Q)

/-- The action of `ℤ/p` by rotations. -/
instance : MulAction (Cg p) (Rotated p Q) :=
  (MulAction.compHom Q (RotationCircle.rot p) : MulAction (Cg p) Q)

omit [TopologicalSpace Q] in
/-- The action is that of the rotations. -/
theorem smul_rotated (g : Cg p) (q : Rotated p Q) :
    g • q = (RotationCircle.rot p g • (show Q from q) : Q) := rfl

/-- The rotations act by homeomorphisms. -/
instance [ContinuousConstSMul Circle Q] : ContinuousConstSMul (Cg p) (Rotated p Q) :=
  ⟨fun g ↦ (continuous_const_smul (RotationCircle.rot p g) :
    Continuous fun q : Q ↦ RotationCircle.rot p g • q)⟩

end Rotated

/-! ### The circle space -/

variable (X : Type) [TopologicalSpace X] [MulAction (Cg p) X]

/-- **The circle space** `Y = (X × S¹)/G`, `G = ℤ/p`. -/
def Twist : Type := RotationCircle.Orbit p X

/-- The quotient topology. -/
instance : TopologicalSpace (Twist p X) := inferInstanceAs (TopologicalSpace
  (Quotient (MulAction.orbitRel (Cg p) (X × RotationCircle p))))

variable {X}

/-- The class `[x, z]`. -/
def twistMk (x : X) (z : Circle) : Twist p X :=
  Quotient.mk (orbitRel (Cg p) (X × RotationCircle p)) (x, z)

omit [TopologicalSpace X] in
/-- The classes of `(x, z)` and `(g x, g z)` agree. -/
theorem twistMk_smul (g : Cg p) (x : X) (z : Circle) :
    twistMk p (g • x) (RotationCircle.rot p g * z) = twistMk p x z :=
  Quotient.sound ⟨g, rfl⟩

omit [TopologicalSpace X] in
/-- All points are classes. -/
theorem twist_ind {P : Twist p X → Prop} (h : ∀ x z, P (twistMk p x z)) (y : Twist p X) : P y :=
  Quotient.inductionOn y fun w ↦ h w.1 w.2

omit [TopologicalSpace X] in
/-- The equality of classes. -/
theorem twistMk_eq_iff {x y : X} {z w : Circle} :
    twistMk p x z = twistMk p y w ↔ ∃ g : Cg p, g • y = x ∧ RotationCircle.rot p g * w = z :=
  ⟨fun h ↦ (Quotient.exact h).imp fun _ hg ↦ ⟨congrArg Prod.fst hg, congrArg Prod.snd hg⟩,
    fun ⟨g, h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ twistMk_smul p g y w⟩

/-- The action of the circle, `w [x, z] = [x, w⁻¹ z]`. -/
instance : MulAction Circle (Twist p X) where
  smul w := Quotient.map' (fun v : X × RotationCircle p ↦
      (v.1, ((w⁻¹ * (show Circle from v.2) : Circle) : RotationCircle p))) (by
    rintro _ b ⟨g, rfl⟩
    exact ⟨g, Prod.ext rfl (mul_left_comm (RotationCircle.rot p g) w⁻¹
      (show Circle from b.2))⟩)
  one_smul y := by
    induction y using twist_ind with | _ x z
    exact congrArg (twistMk p x) (show (1 : Circle)⁻¹ * z = z by rw [inv_one, one_mul])
  mul_smul v w y := by
    induction y using twist_ind with | _ x z
    exact congrArg (twistMk p x) (show (v * w)⁻¹ * z = v⁻¹ * (w⁻¹ * z) by
      rw [mul_inv, mul_assoc])

omit [TopologicalSpace X] in
/-- The action on classes. -/
theorem smul_twistMk (w : Circle) (x : X) (z : Circle) :
    w • twistMk p x z = twistMk p x (w⁻¹ * z) := rfl

omit [TopologicalSpace X] in
/-- Every point is a translate of a point `[x, 1]`. -/
theorem twistMk_eq_smul (x : X) (z : Circle) : twistMk p x z = z⁻¹ • twistMk p x 1 := by
  rw [smul_twistMk, inv_inv, mul_one]

variable [ContinuousConstSMul (Cg p) X]

/-- The class map is an open quotient map. -/
theorem isOpenQuotientMap_twistMk :
    IsOpenQuotientMap fun v : X × Circle ↦ twistMk p v.1 v.2 :=
  isOpenQuotientMap_quotientMk (Γ := Cg p) (T := X × RotationCircle p)

/-- The action of the circle is continuous. -/
instance : ContinuousSMul Circle (Twist p X) where
  continuous_smul := by
    have h := (IsOpenQuotientMap.id (X := Circle)).prodMap (isOpenQuotientMap_twistMk p (X := X))
    rw [h.isQuotientMap.continuous_iff]
    exact (isOpenQuotientMap_twistMk p (X := X)).continuous.comp
      (g := fun v : X × Circle ↦ twistMk p v.1 v.2)
      (f := fun v : Circle × X × Circle ↦ (v.2.1, v.1⁻¹ * v.2.2)) (by fun_prop)

omit [ContinuousConstSMul (Cg p) X] in
/-- **The part of** `Y` **over** `A ⊆ X`. -/
def twistSub (A : SubMulAction (Cg p) X) : SubMulAction Circle (Twist p X) where
  carrier := orbitPart (RotationCircle p) A
  smul_mem' w y hy := by
    induction y using twist_ind with | _ x z
    exact mk_mem_orbitPart.2 (mk_mem_orbitPart.1 hy)

omit [TopologicalSpace X] [ContinuousConstSMul (Cg p) X] in
/-- The class `[x, z]` lies over `A` if and only if `x ∈ A`. -/
theorem twistMk_mem {A : SubMulAction (Cg p) X} {x : X} {z : Circle} :
    twistMk p x z ∈ twistSub p A ↔ x ∈ A :=
  mk_mem_orbitPart

/-! ### The orbits of the products -/

section Orbits

variable (Q : Type) [TopologicalSpace Q] [MulAction Circle Q] [ContinuousSMul Circle Q] (X)

/-- The map `(Q × X)/G → (Q × Y)/S¹`, `[q, x] ↦ [q, [x, 1]]`. -/
def twistOrbitsFun : orbitRel.Quotient (Cg p) (Rotated p Q × X) →
    orbitRel.Quotient Circle (Q × Twist p X) :=
  Quotient.lift (fun v ↦ Quotient.mk _ (v.1, twistMk p v.2 1)) fun a b ⟨g, hg⟩ ↦ by
    subst hg
    refine Quotient.sound ⟨RotationCircle.rot p g, Prod.ext rfl ?_⟩
    change RotationCircle.rot p g • twistMk p b.2 1 = twistMk p (g • b.2) 1
    rw [smul_twistMk, ← twistMk_smul p g b.2, mul_one, mul_inv_cancel]

/-- The map `(Q × Y)/S¹ → (Q × X)/G`, `[q, [x, z]] ↦ [z q, x]`. -/
def twistOrbitsInv : orbitRel.Quotient Circle (Q × Twist p X) →
    orbitRel.Quotient (Cg p) (Rotated p Q × X) :=
  Quotient.lift (fun v ↦ Quotient.lift (fun w : X × RotationCircle p ↦
      Quotient.mk (orbitRel (Cg p) (Rotated p Q × X))
        (((show Circle from w.2) • v.1 : Q), w.1)) (by
        rintro _ w ⟨g, rfl⟩
        refine Quotient.sound ⟨g, Prod.ext ?_ rfl⟩
        exact (mul_smul (RotationCircle.rot p g) (show Circle from w.2) v.1).symm) v.2) (by
    rintro _ ⟨q, y⟩ ⟨w, rfl⟩
    induction y using twist_ind with | _ x z
    refine congrArg (Quotient.mk (orbitRel (Cg p) (Rotated p Q × X))) (Prod.ext ?_ rfl)
    change (w⁻¹ * z) • w • q = z • q
    rw [← mul_smul, mul_right_comm, inv_mul_cancel, one_mul])

/-- **The homeomorphism** `(Q × X)/G ≅ (Q × Y)/S¹` for a circle space `Q`. -/
def twistOrbits : orbitRel.Quotient (Cg p) (Rotated p Q × X) ≃ₜ
    orbitRel.Quotient Circle (Q × Twist p X) where
  toFun := twistOrbitsFun p X Q
  invFun := twistOrbitsInv p X Q
  left_inv v := by
    induction v using Quotient.inductionOn with | _ v
    exact congrArg (Quotient.mk (orbitRel (Cg p) (Rotated p Q × X)))
      (Prod.ext (one_smul Circle (show Q from v.1)) rfl)
  right_inv v := by
    induction v using Quotient.inductionOn with | _ v
    obtain ⟨q, y⟩ := v
    induction y using twist_ind with | _ x z
    exact Quotient.sound ⟨z, Prod.ext rfl (by
      change z • twistMk p x z = twistMk p x 1
      rw [smul_twistMk, inv_mul_cancel])⟩
  continuous_toFun := Continuous.quotient_lift ((continuous_quotient_mk'
    (s := orbitRel Circle (Q × Twist p X))).comp
    (continuous_fst.prodMk ((isOpenQuotientMap_twistMk p (X := X)).continuous.comp
      (continuous_snd.prodMk continuous_const)))) _
  continuous_invFun := by
    refine Continuous.quotient_lift ?_ _
    have h := (IsOpenQuotientMap.id (X := Q)).prodMap (isOpenQuotientMap_twistMk p (X := X))
    rw [h.isQuotientMap.continuous_iff]
    exact continuous_quotient_mk'.comp (f := fun v : Q × X × Circle ↦
      ((show Rotated p Q from (v.2.2 • v.1 : Q)), v.2.1))
      (((continuous_snd.comp continuous_snd).smul continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))

variable {X}

/-- The homeomorphism respects the parts over `A`. -/
theorem mem_twistOrbits (A : SubMulAction (Cg p) X)
    (v : orbitRel.Quotient (Cg p) (Rotated p Q × X)) :
    v ∈ orbitSet (prodRight (Rotated p Q) A) ↔
      twistOrbits p X Q v ∈ orbitSet (prodRight Q (twistSub p A)) := by
  induction v using Quotient.inductionOn with | _ v
  exact (mk_mem_orbitSet (prodRight (Rotated p Q) A)).trans
    ((twistMk_mem p (A := A) (x := v.2) (z := 1)).symm.trans
      (mk_mem_orbitSet (prodRight Q (twistSub p A)) (x := ((show Q from v.1), _))).symm)

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- The isomorphism `Hⁿ(Q ×_{S¹} (Y, Y_A)) ≅ Hⁿ(Q ×_G (X, A))`. -/
def twistEquiv (A : SubMulAction (Cg p) X) (n : ℕ) :
    R M (balanced Q (twistSub p A)) n ≃ₗ[K] R M (balanced (Rotated p Q) A) n :=
  LinearEquiv.ofBijective _
    (bijective_rel_homeomorph M (twistOrbits p X Q) (mem_twistOrbits p Q A) n)

end Orbits

/-! ### Deformations -/

/-- **The condition on the deformation** passes from `(X, A)` to the circle spaces. -/
theorem hasCollar_twist {A F : SubMulAction (Cg p) X} (h : HasCollar A F) :
    HasCollar (twistSub p A) (twistSub p F) := by
  obtain ⟨h, U, hg, h0, hA, hF, hU, hAU, hUA⟩ := h
  have hq := isOpenQuotientMap_twistMk p (X := X)
  have hQ := (IsOpenQuotientMap.id (X := I)).prodMap hq
  let W : I × Twist p X → Twist p X := fun v ↦ Quotient.lift
    (fun w : X × RotationCircle p ↦ twistMk p (h (v.1, w.1)) w.2) (by
      rintro _ w ⟨g, rfl⟩
      exact (congrArg (fun x ↦ twistMk p x _) (hg g v.1 w.1)).trans (twistMk_smul p g _ _)) v.2
  have hW : Continuous W := by
    rw [hQ.isQuotientMap.continuous_iff]
    exact hq.continuous.comp (f := fun v : I × X × Circle ↦ (h (v.1, v.2.1), v.2.2)) (by fun_prop)
  refine ⟨⟨W, hW⟩, twistSub p U, fun g t y ↦ ?_, fun y ↦ ?_, fun t y hy ↦ ?_, fun t y hy ↦ ?_, ?_,
    fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · induction y using twist_ind with | _ x z
    rfl
  · induction y using twist_ind with | _ x z
    exact congrArg (fun x ↦ twistMk p x z) (h0 x)
  · induction y using twist_ind with | _ x z
    exact (twistMk_mem p).2 (hA t x ((twistMk_mem p).1 hy))
  · induction y using twist_ind with | _ x z
    exact (twistMk_mem p).2 (hF t x ((twistMk_mem p).1 hy))
  · rw [← hq.isQuotientMap.isOpen_preimage]
    convert hU.preimage (continuous_fst (X := X) (Y := Circle)) using 1
    ext v
    exact twistMk_mem p
  · induction y using twist_ind with | _ x z
    exact (twistMk_mem p).2 (hAU x ((twistMk_mem p).1 hy))
  · induction y using twist_ind with | _ x z
    exact (twistMk_mem p).2 (hUA x ((twistMk_mem p).1 hy))

omit [TopologicalSpace X] [ContinuousConstSMul (Cg p) X] in
/-- The part over a union. -/
theorem twistSub_unionSub (F A : SubMulAction (Cg p) X) :
    twistSub p (unionSub F A) = unionSub (twistSub p F) (twistSub p A) := by
  ext y
  induction y using twist_ind with | _ x z
  exact (twistMk_mem p).trans (or_congr (twistMk_mem p).symm (twistMk_mem p).symm)

/-! ### Invariant subsets -/

section Part

variable (F : SubMulAction (Cg p) X)

/-- The map `Y_F → Y` of circle spaces of an invariant subset `F ⊆ X`. -/
def twistIncl : C(Twist p F, Twist p X) :=
  MilnorJoin.onOrbits (G := Cg p) (X := F × RotationCircle p) (Y := X × RotationCircle p)
    ⟨fun v ↦ ((v.1 : X), v.2), by fun_prop⟩ fun _ _ ↦ rfl

omit [ContinuousConstSMul (Cg p) X] in
/-- The map on classes. -/
theorem twistIncl_mk (x : F) (z : Circle) :
    twistIncl p F (twistMk p x z) = twistMk p (x : X) z := rfl

/-- **The part of** `Y` **over** `F` **is the circle space of** `F`. -/
def twistPartHomeomorph : Twist p F ≃ₜ twistSub p F :=
  have he : IsEmbedding (twistIncl p F) :=
    isEmbedding_onOrbits (G := Cg p) (E := F × RotationCircle p) (P := X × RotationCircle p)
      ⟨fun v ↦ ((v.1 : X), v.2), by fun_prop⟩ (fun _ _ ↦ rfl)
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)
  he.toHomeomorph.trans (Homeomorph.setCongr (by
    ext y
    constructor
    · rintro ⟨y, rfl⟩
      induction y using twist_ind with | _ x z
      exact (twistMk_mem p).2 x.2
    · intro hy
      induction y using twist_ind with | _ x z
      exact ⟨twistMk p ⟨x, (twistMk_mem p).1 hy⟩ z, rfl⟩))

/-- The homeomorphism on classes. -/
theorem coe_twistPartHomeomorph_mk (x : F) (z : Circle) :
    (twistPartHomeomorph p F (twistMk p x z) : Twist p X) = twistMk p (x : X) z := rfl

/-- The homeomorphism is equivariant. -/
theorem twistPartHomeomorph_smul (w : Circle) (y : Twist p F) :
    twistPartHomeomorph p F (w • y) = w • twistPartHomeomorph p F y := by
  induction y using twist_ind with | _ x z
  rfl

/-- The homeomorphism respects the parts over `A`. -/
theorem twistPartHomeomorph_mem (A : SubMulAction (Cg p) X) (y : Twist p F) :
    y ∈ twistSub p (restr F A) ↔
      twistPartHomeomorph p F y ∈ restr (twistSub p F) (twistSub p A) := by
  induction y using twist_ind with | _ x z
  exact (twistMk_mem p).trans (twistMk_mem p (A := A)).symm

end Part

end TopComb.OrbitDimension
