module

public import TopComb.ClassifyingSpaces.Circle.ChernAdditive
public import TopComb.PolyhedralProducts.FaceRingCohomology
public import TopComb.QuasitoricManifolds.Characters

/-!
# Cohomology rings of principal torus bundles whose classes form a regular sequence

Let `X → B` be a principal bundle for a group `T`, and let `χ₁, …, χₙ : T → G` be continuous
homomorphisms to the group `G = S¹` or `G = {1, -1}`. They give a principal bundle `P → B` for `Gⁿ`,
with the total space `P = X ×_T Gⁿ`. Every `χ j` has a class `e j` in the cohomology of `B`: the
Chern class, or the first Stiefel–Whitney class, of the line bundle of `χ j`. If `H*(B)` is a
commutative ring `A` and the `e j` form a regular sequence in `A`, then
`H*(P) = A / (e₁, …, eₙ)`. The proof is an induction on `n` with the Gysin sequence.

* `LineClass S G R`: a class `c` in the cohomology of `BG` with coefficients in `R`, with the
  properties of the first Chern class and of the first Stiefel–Whitney class: the part of the Gysin
  sequence that is needed, and additivity. See `circleClass` and `signClass`.
* `LineClass.character φ`: the class of a homomorphism `φ : T → G` in the cohomology of `BT`, and
  `LineClass.character_prod`, `LineClass.character_pow`.
* `characterTower χ`: the space `X ×_T Gⁿ`, and its projection to `B`.
* `surjective_and_ker_tower`: **the cohomology ring of `X ×_T Gⁿ`.**
* `exists_quotientKer_homeomorph`: if `(χ₁, …, χₙ) : T → Gⁿ` is surjective and open, then
  `X ×_T Gⁿ` is the orbit space of the kernel.

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory TauCeti TopComb.PolyhedralProducts

namespace TopComb.QuasitoricManifolds

/-! ### Classes of line bundles -/

/-- The projection to the orbit space, as a bundled map. -/
def orbitProj (G P : Type) [Group G] [TopologicalSpace P] [MulAction G P] :
    C(P, orbitRel.Quotient G P) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- The map of the orbit space given by an invariant map. -/
def orbitLift {G P B : Type} [Group G] [TopologicalSpace P] [TopologicalSpace B] [MulAction G P]
    (p : C(P, B)) (h : ∀ (g : G) x, p (g • x) = p x) : C(orbitRel.Quotient G P, B) where
  toFun := Quotient.lift p (by rintro _ x ⟨g, rfl⟩; exact h g x)
  continuous_toFun := p.continuous.quotient_lift _

/-- An open quotient map whose fibres are the orbits identifies the orbit space with its target. -/
theorem isHomeomorph_orbitLift {G P B : Type} [Group G] [TopologicalSpace P] [TopologicalSpace B]
    [MulAction G P] (p : C(P, B)) (hp : IsOpenQuotientMap p) (h : ∀ (g : G) x, p (g • x) = p x)
    (hfib : ∀ x y, p x = p y → ∃ g : G, g • x = y) : IsHomeomorph (orbitLift p h) := by
  refine ⟨(orbitLift p h).continuous, fun U hU => ?_, fun x y => ?_, fun y => ?_⟩
  · have h : orbitLift p h '' U = p '' (Quotient.mk _ ⁻¹' U) := by
      conv_lhs => rw [← image_preimage_eq U Quotient.mk_surjective, image_image]
      rfl
    rw [h]
    exact hp.isOpenMap _ (hU.preimage continuous_quotient_mk')
  · induction x using Quotient.inductionOn with | _ x
    induction y using Quotient.inductionOn with | _ y
    intro h
    obtain ⟨g, hg⟩ := hfib y x h.symm
    exact Quotient.sound ⟨g, hg⟩
  · obtain ⟨x, rfl⟩ := hp.surjective y
    exact ⟨Quotient.mk _ x, rfl⟩

/-- A class in the cohomology of `BG` with the properties of the first Chern class, for the circle,
and of the first Stiefel–Whitney class, for `{1, -1}`. The field `gysin_proj` is the consequence of
the Gysin sequence that is used here: if the multiplication by the class of a principal `G`-bundle
`P → P/G` is injective, then `p^*` is surjective, and its kernel consists of the multiples of the
class. -/
structure LineClass (S G R : Type) [CommRing S] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PowerGroup S G] [CommRing R] [Algebra S R] where
  /-- The degree of the class. -/
  degree : ℕ
  degree_ne_zero : degree ≠ 0
  /-- The class. -/
  cls : CohomologyGroup R (TopCat.of (MilnorJoin.Base G)) degree
  gysin_proj {P : Type} [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (l : C(P, MilnorJoin G)) (hl : ∀ (g : G) x, l (g • x) = g • l x)
    (hinj : ∀ y : CohomologyRing R (TopCat.of (orbitRel.Quotient G P)),
      y * ringPull R (MilnorJoin.onOrbits l hl) (cohomologyOf degree cls) = 0 → y = 0) :
    Function.Surjective (ringPull R (orbitProj G P)) ∧ ∀ y, ringPull R (orbitProj G P) y = 0 →
      ∃ z, z * ringPull R (MilnorJoin.onOrbits l hl) (cohomologyOf degree cls) = y
  pull_mul {T : Type} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] (φ ψ : T →ₜ* G) :
    ringPull R (classifyingMap (φ * ψ)) (cohomologyOf degree cls) =
      ringPull R (classifyingMap φ) (cohomologyOf degree cls) +
        ringPull R (classifyingMap ψ) (cohomologyOf degree cls)
  pull_pow (s : S) : ringPull R (classifyingMap (powHom G s)) (cohomologyOf degree cls) =
    algebraMap S R s • cohomologyOf degree cls

namespace LineClass

variable {S G R : Type} [CommRing S] [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PowerGroup S G] [CommRing R] [Algebra S R] (c : LineClass S G R)

/-- The property `gysin_proj` for a principal bundle `p : P → B`. -/
theorem gysin {P B : Type} [TopologicalSpace P] [TopologicalSpace B] [MulAction G P]
    [ContinuousSMul G P] (p : C(P, B)) (hp : IsOpenQuotientMap p)
    (hfib : ∀ x y, p x = p y ↔ ∃ g : G, g • x = y)
    (l : C(P, MilnorJoin G)) (hl : ∀ (g : G) x, l (g • x) = g • l x) (b : C(B, MilnorJoin.Base G))
    (hb : ∀ x, b (p x) = Quotient.mk _ (l x))
    (hinj : ∀ y : CohomologyRing R (TopCat.of B),
      y * ringPull R b (cohomologyOf c.degree c.cls) = 0 → y = 0) :
    Function.Surjective (ringPull R p) ∧ ∀ y, ringPull R p y = 0 →
      ∃ z, z * ringPull R b (cohomologyOf c.degree c.cls) = y := by
  let k := orbitLift p fun g x => ((hfib _ _).mpr ⟨g, rfl⟩).symm
  have hk : IsHomeomorph k := isHomeomorph_orbitLift p hp _ fun x y h => (hfib x y).mp h
  have hk' : Function.Bijective (ringPull R k) :=
    bijective_ringPull R hk.homeomorph.toHomotopyEquiv
  have h₁ : p = k.comp (orbitProj G P) := rfl
  have h₂ : MilnorJoin.onOrbits l hl = b.comp k :=
    ContinuousMap.ext fun x => Quotient.inductionOn x fun x => (hb x).symm
  have h := c.gysin_proj l hl fun y hy => by
    obtain ⟨y, rfl⟩ := hk'.2 y
    rw [h₂, ringPull_comp, ← map_mul] at hy
    rw [hinj y (hk'.1 (hy.trans (map_zero _).symm)), map_zero]
  rw [h₂] at h
  constructor
  · intro y
    obtain ⟨z, rfl⟩ := h.1 y
    obtain ⟨z, rfl⟩ := hk'.2 z
    exact ⟨z, ringPull_comp R k (orbitProj G P) z⟩
  · intro y hy
    rw [h₁, ringPull_comp] at hy
    obtain ⟨z, hz⟩ := h.2 _ hy
    obtain ⟨z, rfl⟩ := hk'.2 z
    rw [ringPull_comp, ← map_mul] at hz
    exact ⟨z, hk'.1 hz⟩

section Character

variable {T : Type} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]

omit [IsTopologicalGroup T] in
/-- The class of a continuous homomorphism `φ : T → G` in the cohomology of `BT`. -/
def character (φ : T →ₜ* G) : CohomologyRing R (TopCat.of (MilnorJoin.Base T)) :=
  ringPull R (classifyingMap φ) (cohomologyOf c.degree c.cls)

theorem character_mul (φ ψ : T →ₜ* G) :
    c.character (φ * ψ) = c.character φ + c.character ψ := c.pull_mul φ ψ

@[simp]
theorem character_one : c.character (1 : T →ₜ* G) = 0 := by
  have h := c.character_mul (1 : T →ₜ* G) 1
  rwa [mul_one, left_eq_add] at h

omit [IsTopologicalGroup T] in
theorem character_pow (φ : T →ₜ* G) (s : S) :
    c.character ((powHom G s).comp φ) = algebraMap S R s • c.character φ := by
  rw [character, classifyingMap_comp, ringPull_comp, c.pull_pow, map_smul]
  rfl

theorem character_prod {α : Type*} (u : Finset α) (φ : α → T →ₜ* G) :
    c.character (∏ a ∈ u, φ a) = ∑ a ∈ u, c.character (φ a) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, character_mul, ih]

end Character

/-- The class of `G`-bundles is zero on the total space. -/
theorem ringPull_proj_eq_zero {P : Type} [TopologicalSpace P] (l : C(P, MilnorJoin G))
    (f : C(P, MilnorJoin.Base G)) (h : ∀ x, f x = Quotient.mk _ (l x)) :
    ringPull R f (cohomologyOf c.degree c.cls) = 0 := by
  let q : C(MilnorJoin G, MilnorJoin.Base G) := ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hf : f = q.comp l := ContinuousMap.ext h
  have := Lashof.contractible G
  have hq : ringPull R q (cohomologyOf c.degree c.cls) = 0 := by
    refine (cohomologyRingMap_of (TopCat.ofHom q) _ _).trans ?_
    have := subsingleton_cohomologyGroup_of_contractible R (TopCat.of (MilnorJoin G))
      c.degree_ne_zero
    rw [Subsingleton.elim (cohomologyMap (TopCat.ofHom q) c.degree c.cls) 0, map_zero]
  rw [hf, ringPull_comp, hq, map_zero]

end LineClass

/-! ### The space `X ×_T Gⁿ` -/

section Tower

variable {G T X B : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [Group T]
  [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace B] [MulAction T X]
  [ContinuousSMul T X]

/-- The product `X × Gⁿ` with the action `t • (x, w) = (t • x, (χ j t)⁻¹ * w j)` of `T`. -/
def TwistedPower (X : Type) {n : ℕ} (_ : Fin n → T →ₜ* G) : Type := X × (Fin n → G)

variable {n : ℕ} (χ : Fin n → T →ₜ* G)

instance : TopologicalSpace (TwistedPower X χ) :=
  inferInstanceAs (TopologicalSpace (X × (Fin n → G)))

instance : MulAction T (TwistedPower X χ) where
  smul t z := (t • z.1, fun j => (χ j t)⁻¹ * z.2 j)
  one_smul z := Prod.ext (one_smul T z.1) (funext fun j => by
    change (χ j 1)⁻¹ * z.2 j = z.2 j
    rw [map_one, inv_one, one_mul])
  mul_smul s t z := Prod.ext (mul_smul s t z.1) (funext fun j => by
    change (χ j (s * t))⁻¹ * z.2 j = (χ j s)⁻¹ * ((χ j t)⁻¹ * z.2 j)
    rw [map_mul, mul_inv, mul_assoc])

omit [TopologicalSpace X] [ContinuousSMul T X] [IsTopologicalGroup G] in
theorem smul_twistedPower (t : T) (z : TwistedPower X χ) :
    t • z = (t • z.1, fun j => (χ j t)⁻¹ * z.2 j) := rfl

instance : ContinuousSMul T (TwistedPower X χ) where
  continuous_smul := (continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
    (continuous_pi fun j => (((χ j).continuous_toFun.comp continuous_fst).inv).mul
      ((continuous_apply j).comp (continuous_snd.comp continuous_snd)))

variable (X) in
/-- **The space `X ×_T Gⁿ`** for homomorphisms `χ j : T → G`. -/
abbrev characterTower : Type := orbitRel.Quotient T (TwistedPower X χ)

omit [TopologicalSpace X] [ContinuousSMul T X] [IsTopologicalGroup G] in
theorem mk_characterTower_eq_iff {z w : TwistedPower X χ} :
    (Quotient.mk _ z : characterTower X χ) = Quotient.mk _ w ↔ ∃ t : T, t • w = z := by
  rw [Quotient.eq, orbitRel_apply, mem_orbit_iff]

theorem isOpenQuotientMap_mk : IsOpenQuotientMap
    (fun z => Quotient.mk _ z : TwistedPower X χ → characterTower X χ) :=
  isOpenQuotientMap_quotientMk

variable (q : C(X, B)) (hq : ∀ (t : T) x, q (t • x) = q x)

/-- The projection `X ×_T Gⁿ → B` for an invariant map `X → B`. -/
def towerProj : C(characterTower X χ, B) where
  toFun := Quotient.lift (fun z => q z.1) (by rintro _ z ⟨t, rfl⟩; exact hq t z.1)
  continuous_toFun := (q.continuous.comp continuous_fst).quotient_lift _

omit [ContinuousSMul T X] [IsTopologicalGroup G] in
@[simp]
theorem towerProj_mk (z : TwistedPower X χ) : towerProj χ q hq (Quotient.mk _ z) = q z.1 := rfl

/-- For `n = 0` the projection is a homeomorphism if the fibres of `X → B` are the orbits. -/
theorem isHomeomorph_towerProj_zero (χ : Fin 0 → T →ₜ* G) (ho : IsOpenQuotientMap q)
    (hfib : ∀ x y, q x = q y → ∃ t : T, t • x = y) : IsHomeomorph (towerProj χ q hq) := by
  refine ⟨(towerProj χ q hq).continuous, fun U hU => ?_, ?_, fun b => ?_⟩
  · have h : towerProj χ q hq '' U = q '' (Prod.fst '' ((fun z : TwistedPower X χ =>
        (Quotient.mk _ z : characterTower X χ)) ⁻¹' U)) := by
      rw [image_image]
      conv_lhs => rw [← image_preimage_eq U (isOpenQuotientMap_mk χ).surjective, image_image]
      rfl
    rw [h]
    exact ho.isOpenMap _ (isOpenMap_fst _ (hU.preimage (isOpenQuotientMap_mk χ).continuous))
  · intro x y
    induction x using Quotient.inductionOn with | _ z
    induction y using Quotient.inductionOn with | _ w
    intro h
    obtain ⟨t, ht⟩ := hfib w.1 z.1 h.symm
    exact (mk_characterTower_eq_iff χ).mpr ⟨t, Prod.ext ht (Subsingleton.elim _ _)⟩
  · obtain ⟨x, rfl⟩ := ho.surjective b
    exact ⟨Quotient.mk _ (x, 1), rfl⟩

/-! ### One step of the tower -/

section Step

variable (χ : Fin (n + 1) → T →ₜ* G)

/-- The projection `X ×_T Gⁿ⁺¹ → X ×_T Gⁿ` that forgets the last coordinate. -/
def towerStep : C(characterTower X χ, characterTower X (Fin.init χ)) where
  toFun := Quotient.map (fun z => (z.1, Fin.init z.2)) (by
    rintro _ z ⟨t, rfl⟩
    exact ⟨t, rfl⟩)
  continuous_toFun := by
    refine Continuous.quotient_lift (continuous_quotient_mk'.comp ?_) _
    exact continuous_fst.prodMk (continuous_pi fun j =>
      (continuous_apply j.castSucc).comp continuous_snd)

omit [ContinuousSMul T X] [IsTopologicalGroup G] in
theorem towerStep_mk (z : TwistedPower X χ) : towerStep χ (Quotient.mk _ z) =
    (Quotient.mk _ (z.1, Fin.init z.2) : characterTower X (Fin.init χ)) := rfl

/-- The group `G` acts on `X ×_T Gⁿ⁺¹` by the last coordinate. -/
instance towerAction : MulAction G (characterTower X χ) where
  smul g := Quotient.map (fun z => (z.1, Pi.mulSingle (Fin.last n) g * z.2)) (by
    rintro _ z ⟨t, rfl⟩
    exact ⟨t, Prod.ext rfl (funext fun j => mul_left_comm _ _ _)⟩)
  one_smul x := by
    induction x using Quotient.inductionOn with | _ z
    refine congrArg (Quotient.mk _) (Prod.ext rfl ?_)
    change Pi.mulSingle (Fin.last n) (1 : G) * z.2 = z.2
    rw [Pi.mulSingle_one, one_mul]
  mul_smul g h x := by
    induction x using Quotient.inductionOn with | _ z
    refine congrArg (Quotient.mk _) (Prod.ext rfl ?_)
    change Pi.mulSingle (Fin.last n) (g * h) * z.2 =
      Pi.mulSingle (Fin.last n) g * (Pi.mulSingle (Fin.last n) h * z.2)
    rw [Pi.mulSingle_mul, mul_assoc]

omit [TopologicalSpace X] [ContinuousSMul T X] [IsTopologicalGroup G] in
theorem smul_tower_mk (g : G) (z : TwistedPower X χ) :
    g • (Quotient.mk _ z : characterTower X χ) =
      Quotient.mk _ (z.1, Pi.mulSingle (Fin.last n) g * z.2) := rfl

instance : ContinuousSMul G (characterTower X χ) where
  continuous_smul := by
    refine (IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_mk χ)).isQuotientMap.continuous_iff.mpr ?_
    have h : Continuous fun p : G × (X × (Fin (n + 1) → G)) =>
        (p.2.1, Pi.mulSingle (Fin.last n) p.1 * p.2.2) :=
      (continuous_fst.comp continuous_snd).prodMk
        (((continuous_mulSingle (A := fun _ => G) (Fin.last n)).comp continuous_fst).mul
          (continuous_snd.comp continuous_snd))
    exact continuous_quotient_mk'.comp h

theorem isOpenQuotientMap_towerStep : IsOpenQuotientMap (towerStep (X := X) χ) := by
  let f : TwistedPower X χ → TwistedPower X (Fin.init χ) := fun z => (z.1, Fin.init z.2)
  have hf : IsOpenQuotientMap f := by
    have h : IsOpenQuotientMap (Fin.init : (Fin (n + 1) → G) → Fin n → G) := by
      refine ⟨fun w => ⟨Fin.snoc w 1, Fin.init_snoc (α := fun _ => G) _ _⟩,
        continuous_pi fun j => continuous_apply j.castSucc, IsOpenMap.of_sections fun w =>
          ⟨fun v => Fin.snoc (α := fun _ => G) v (w (Fin.last n)), ?_,
            Fin.snoc_init_self (α := fun _ => G) w,
            fun v => Fin.init_snoc (α := fun _ => G) _ _⟩⟩
      refine (continuous_pi fun j => ?_).continuousAt
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last]
        exact continuous_const
      · simp only [Fin.snoc_castSucc]
        exact continuous_apply j
    exact IsOpenQuotientMap.id.prodMap h
  have h : IsOpenQuotientMap (towerStep (X := X) χ ∘ Quotient.mk _) :=
    (isOpenQuotientMap_mk (X := X) (Fin.init χ)).comp hf
  refine ⟨h.surjective.of_comp, (towerStep χ).continuous, fun U hU => ?_⟩
  have h₁ : towerStep χ '' U = (towerStep (X := X) χ ∘ Quotient.mk _) ''
      ((fun z : TwistedPower X χ => (Quotient.mk _ z : characterTower X χ)) ⁻¹' U) := by
    rw [image_comp]
    exact congrArg _ (image_preimage_eq U (isOpenQuotientMap_mk χ).surjective).symm
  rw [h₁]
  exact h.isOpenMap _ (hU.preimage (isOpenQuotientMap_mk χ).continuous)

omit [ContinuousSMul T X] [IsTopologicalGroup G] in
theorem towerStep_eq_iff (x y : characterTower X χ) :
    towerStep χ x = towerStep χ y ↔ ∃ g : G, g • x = y := by
  induction x using Quotient.inductionOn with | _ z
  induction y using Quotient.inductionOn with | _ w
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (mk_characterTower_eq_iff (Fin.init χ)).mp h
    have h₁ : t • w.1 = z.1 := congrArg Prod.fst ht
    have h₂ (j : Fin n) : (χ j.castSucc t)⁻¹ * w.2 j.castSucc = z.2 j.castSucc :=
      congrFun (congrArg Prod.snd ht) j
    refine ⟨(χ (Fin.last n) t)⁻¹ * w.2 (Fin.last n) * (z.2 (Fin.last n))⁻¹, ?_⟩
    rw [smul_tower_mk]
    refine (mk_characterTower_eq_iff χ).mpr ⟨t, Prod.ext h₁ (funext fun j => ?_)⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change (χ (Fin.last n) t)⁻¹ * w.2 (Fin.last n) =
        Pi.mulSingle (M := fun _ => G) (Fin.last n) _ (Fin.last n) * z.2 (Fin.last n)
      rw [Pi.mulSingle_eq_same, inv_mul_cancel_right]
    · change (χ j.castSucc t)⁻¹ * w.2 j.castSucc =
        Pi.mulSingle (M := fun _ => G) (Fin.last n) _ j.castSucc * z.2 j.castSucc
      rw [Pi.mulSingle_eq_of_ne (Fin.castSucc_lt_last j).ne, one_mul]
      exact h₂ j
  · rintro ⟨g, h⟩
    rw [← h, smul_tower_mk]
    refine congrArg (Quotient.mk _) (Prod.ext rfl (funext fun j => ?_))
    change z.2 j.castSucc =
      Pi.mulSingle (M := fun _ => G) (Fin.last n) g j.castSucc * z.2 j.castSucc
    rw [Pi.mulSingle_eq_of_ne (Fin.castSucc_lt_last j).ne, one_mul]

variable (l : C(X, MilnorJoin T)) (hl : ∀ (t : T) x, l (t • x) = t • l x)

/-- The equivariant map from `X ×_T Gⁿ⁺¹` to `EG`. -/
def towerLift : C(characterTower X χ, MilnorJoin G) where
  toFun := Quotient.lift (fun z => z.2 (Fin.last n) • MilnorJoin.mapHom (χ (Fin.last n)) (l z.1))
    (by
    rintro _ z ⟨t, rfl⟩
    change ((χ (Fin.last n) t)⁻¹ * z.2 (Fin.last n)) •
      MilnorJoin.mapHom (χ (Fin.last n)) (l (t • z.1)) = _
    rw [hl, MilnorJoin.mapHom_smul, ← mul_smul, mul_right_comm, inv_mul_cancel, one_mul])
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    exact ((continuous_apply (Fin.last n)).comp continuous_snd).smul
      ((MilnorJoin.mapHom _).continuous.comp (l.continuous.comp continuous_fst))

omit [ContinuousSMul T X] in
theorem towerLift_smul (g : G) (x : characterTower X χ) :
    towerLift χ l hl (g • x) = g • towerLift χ l hl x := by
  induction x using Quotient.inductionOn with | _ z
  change (Pi.mulSingle (M := fun _ => G) (Fin.last n) g (Fin.last n) * z.2 (Fin.last n)) •
    MilnorJoin.mapHom (χ (Fin.last n)) (l z.1) =
      g • z.2 (Fin.last n) • MilnorJoin.mapHom (χ (Fin.last n)) (l z.1)
  rw [Pi.mulSingle_eq_same, mul_smul]

end Step

/-! ### The cohomology ring -/

section Cohomology

variable {S R : Type} [CommRing S] [PowerGroup S G] [CommRing R] [Algebra S R]
  (c : LineClass S G R) {A : Type*} [CommRing A] [Algebra R A]

/-- **The cohomology ring of `X ×_T Gⁿ`.** Let `X → B` be an open quotient map whose fibres are the
orbits of `T`, and suppose that `X` has an equivariant map to `ET`. Let `A` be a commutative ring
with an isomorphism `φ : A ≃ H*(B; R)`, and let `a j ∈ A` be the element that corresponds to the
class of the homomorphism `χ j : T → G`. If `a 0, …, a (n - 1)` is a weakly regular sequence in `A`,
then the composition `A → H*(B; R) → H*(X ×_T Gⁿ; R)` is surjective, and its kernel is the ideal
generated by the `a j`. -/
theorem surjective_and_ker_tower (ho : IsOpenQuotientMap q)
    (hfib : ∀ x y, q x = q y → ∃ t : T, t • x = y)
    (l : C(X, MilnorJoin T)) (hl : ∀ (t : T) x, l (t • x) = t • l x)
    (b : C(B, MilnorJoin.Base T)) (hb : ∀ x, b (q x) = Quotient.mk _ (l x))
    (φ : A →ₐ[R] CohomologyRing R (TopCat.of B)) (hφ : Function.Bijective φ) :
    ∀ {n : ℕ} (χ : Fin n → T →ₜ* G) (a : Fin n → A)
      (_ : ∀ j, φ (a j) = ringPull R b (c.character (χ j)))
      (_ : ∀ j x, x * a j ∈ Ideal.span (a '' Iio j) → x ∈ Ideal.span (a '' Iio j)),
      Function.Surjective ((ringPull R (towerProj χ q hq)).comp φ) ∧
        ∀ x, ringPull R (towerProj χ q hq) (φ x) = 0 ↔ x ∈ Ideal.span (range a) := by
  intro n
  induction n with
  | zero =>
    intro χ a _ _
    have h := bijective_ringPull R
      ((isHomeomorph_towerProj_zero q hq χ ho hfib).homeomorph.toHomotopyEquiv)
    refine ⟨h.2.comp hφ.2, fun x => ?_⟩
    rw [range_eq_empty, Ideal.span_empty, Submodule.mem_bot]
    constructor
    · exact fun hx => hφ.1 ((h.1 (hx.trans (map_zero _).symm)).trans (map_zero _).symm)
    · rintro rfl
      rw [map_zero, map_zero]
  | succ n ih =>
    intro χ a ha hreg
    have himage (j : Fin n) : (Fin.init a) '' Iio j = a '' Iio j.castSucc := by
      ext y
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (hi.trans (Fin.castSucc_lt_last j)))
        exact ⟨i, Fin.castSucc_lt_castSucc_iff.mp hi, rfl⟩
    have hrange : range (Fin.init a) = a '' Iio (Fin.last n) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.castSucc, Fin.castSucc_lt_last i, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hi)
        exact ⟨i, rfl⟩
    have hrange' : range a = insert (a (Fin.last n)) (range (Fin.init a)) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases (.inl rfl) (fun i => .inr ⟨i, rfl⟩) i
      · rintro (rfl | ⟨i, rfl⟩)
        exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
    obtain ⟨h₁, h₂⟩ := ih (Fin.init χ) (Fin.init a) (fun j => ha j.castSucc) fun j x hx => by
      rw [himage] at hx ⊢
      exact hreg j.castSucc x hx
    let π := towerProj (Fin.init χ) q hq
    let β : C(characterTower X (Fin.init χ), MilnorJoin.Base G) :=
      (classifyingMap (χ (Fin.last n))).comp (b.comp π)
    have hβ : ringPull R β (cohomologyOf c.degree c.cls) = ringPull R π (φ (a (Fin.last n))) := by
      rw [ha, LineClass.character, ← ringPull_comp, ← ringPull_comp]
    have hβ' (x : characterTower X χ) :
        β (towerStep χ x) = Quotient.mk _ (towerLift χ l hl x) := by
      induction x using Quotient.inductionOn with | _ z
      change classifyingMap (χ (Fin.last n)) (b (q z.1)) = _
      rw [hb, classifyingMap_mk]
      exact Quotient.sound ⟨(z.2 (Fin.last n))⁻¹, inv_smul_smul _ _⟩
    have hcomp : towerProj χ q hq = π.comp (towerStep χ) :=
      ContinuousMap.ext fun x => Quotient.inductionOn x fun _ => rfl
    obtain ⟨h₃, h₄⟩ := c.gysin (towerStep χ) (isOpenQuotientMap_towerStep χ) (towerStep_eq_iff χ)
      (towerLift χ l hl) (towerLift_smul χ l hl) β hβ' fun y hy => by
        obtain ⟨x, rfl⟩ := h₁ y
        change ringPull R π (φ x) * _ = 0 at hy
        change ringPull R π (φ x) = 0
        rw [hβ, ← map_mul, ← map_mul, h₂, hrange] at hy
        rw [h₂, hrange]
        exact hreg _ x hy
    have h₅ : ringPull R (towerStep χ) (ringPull R β (cohomologyOf c.degree c.cls)) = 0 := by
      rw [← ringPull_comp]
      exact c.ringPull_proj_eq_zero (towerLift χ l hl) _ hβ'
    refine ⟨fun y => ?_, fun x => ?_⟩
    · obtain ⟨y, rfl⟩ := h₃ y
      obtain ⟨x, rfl⟩ := h₁ y
      refine ⟨x, ?_⟩
      change ringPull R (towerProj χ q hq) (φ x) = _
      rw [hcomp, ringPull_comp]
      rfl
    · rw [hcomp, ringPull_comp, hrange', Ideal.mem_span_insert]
      constructor
      · intro hx
        obtain ⟨z, hz⟩ := h₄ _ hx
        obtain ⟨u, rfl⟩ := h₁ z
        change ringPull R π (φ u) * _ = ringPull R π (φ x) at hz
        rw [hβ, ← map_mul, ← map_mul] at hz
        refine ⟨u, x - u * a (Fin.last n), (h₂ _).mp ?_, by ring⟩
        rw [map_sub, map_sub, hz, sub_self]
      · rintro ⟨u, v, hv, rfl⟩
        rw [map_add, map_add, map_add, (h₂ v).mpr hv, map_zero, add_zero, map_mul, map_mul, map_mul,
          ← hβ, h₅, mul_zero]

end Cohomology

/-! ### The orbit space of the kernel -/

/-- If the homomorphism `χ = (χ₁, …, χₙ) : T → Gⁿ` is surjective and open, then the orbit space of
the kernel of `χ` on `X` is homeomorphic to `X ×_T Gⁿ`, by `[x] ↦ [x, 1]`. -/
theorem exists_quotientKer_homeomorph (H : Subgroup T) (hH : ∀ t, t ∈ H ↔ ∀ j, χ j t = 1)
    (hs : Function.Surjective fun t j => χ j t) (ho : IsOpenMap fun t j => χ j t) :
    ∃ e : orbitRel.Quotient H X ≃ₜ characterTower X χ,
      ∀ x : X, e (Quotient.mk _ x) =
        (Quotient.mk _ ((x, 1) : TwistedPower X χ) : characterTower X χ) := by
  let f : orbitRel.Quotient H X → characterTower X χ :=
    Quotient.map (fun x => ((x, 1) : TwistedPower X χ)) (by
      rintro _ x ⟨t, rfl⟩
      refine ⟨t, Prod.ext rfl (funext fun j => ?_)⟩
      change (χ j t)⁻¹ * 1 = 1
      rw [(hH t).mp t.2 j, inv_one, one_mul])
  have hf₀ : Continuous fun x : X => (Quotient.mk _ ((x, 1) : TwistedPower X χ) :
      characterTower X χ) :=
    (isOpenQuotientMap_mk χ).continuous.comp (continuous_id.prodMk continuous_const)
  have hf : Continuous f := hf₀.quotient_lift _
  have hf' : IsHomeomorph f := by
    refine ⟨hf, fun U hU => ?_, fun x y => ?_, fun y => ?_⟩
    · rw [← (isOpenQuotientMap_mk χ).isQuotientMap.isOpen_preimage]
      let V : Set X := Quotient.mk _ ⁻¹' U
      have hV : IsOpen V := hU.preimage continuous_quotient_mk'
      have h₁ : (fun z => (Quotient.mk _ z : characterTower X χ)) ⁻¹' (f '' U) =
          (fun p : X × T => ((p.1, fun j => χ j p.2) : X × (Fin n → G))) ''
            {p | p.2 • p.1 ∈ V} := by
        ext z
        constructor
        · rintro ⟨x, hx, hxz⟩
          induction x using Quotient.inductionOn with | _ x
          obtain ⟨t, ht⟩ := (mk_characterTower_eq_iff χ).mp hxz
          have h₂ : t • z.1 = x := congrArg Prod.fst ht
          refine ⟨(z.1, t), by rw [mem_ofPred_eq, h₂]; exact hx, Prod.ext rfl (funext fun j => ?_)⟩
          have h₃ : (χ j t)⁻¹ * z.2 j = 1 := congrFun (congrArg Prod.snd ht) j
          exact inv_mul_eq_one.mp h₃
        · rintro ⟨⟨x, t⟩, hx, rfl⟩
          refine ⟨Quotient.mk _ (t • x), hx, (mk_characterTower_eq_iff χ).mpr ⟨t, ?_⟩⟩
          refine Prod.ext rfl (funext fun j => ?_)
          exact inv_mul_cancel (χ j t)
      rw [h₁]
      exact (IsOpenMap.id.prodMap ho) _ (hV.preimage (continuous_snd.smul continuous_fst))
    · induction x using Quotient.inductionOn with | _ x
      induction y using Quotient.inductionOn with | _ y
      intro h
      obtain ⟨t, ht⟩ := (mk_characterTower_eq_iff χ).mp h
      refine Quotient.sound ⟨⟨t, (hH t).mpr fun j => ?_⟩, congrArg Prod.fst ht⟩
      have h₃ : (χ j t)⁻¹ * 1 = 1 := congrFun (congrArg Prod.snd ht) j
      rwa [mul_one, inv_eq_one] at h₃
    · induction y using Quotient.inductionOn with | _ z
      obtain ⟨t, ht⟩ := hs z.2
      refine ⟨Quotient.mk _ (t • z.1), (mk_characterTower_eq_iff χ).mpr ⟨t, ?_⟩⟩
      refine Prod.ext rfl (funext fun j => ?_)
      change (χ j t)⁻¹ * z.2 j = 1
      rw [← congrFun ht j, inv_mul_cancel]
  exact ⟨hf'.homeomorph, fun x => rfl⟩

end Tower

end TopComb.QuasitoricManifolds
