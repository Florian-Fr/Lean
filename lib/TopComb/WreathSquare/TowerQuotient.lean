module

public import TopComb.WreathSquare.Tower
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# The iterated spaces `(X × X × S^k)/±` as quotients of products of spheres

Let `P_0` be a point and `P_{m+1} = P_m × P_m × S^k`, so that `P_m` is a product of `2^m - 1`
spheres. Let `𝒮_0` be the trivial group and `𝒮_{m+1} = (𝒮_m × 𝒮_m) ⋊ ℤ/2` the iterated wreath
product. The group `𝒮_{m+1}` acts on `P_{m+1}`: the pairs `(h₁, h₂)` act on the first two factors,
and the generator of `ℤ/2` acts by `(y₁, y₂, x) ↦ (y₂, y₁, -x)`. These are the space `Pe(ℝ^d, 2^m)`,
`d = k + 1`, and the group `𝒮_{2^m}` in Definition 2.1 of P. V. M. Blagojević, F. R. Cohen,
M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2*
(2021), arXiv:2004.12350.

* `WreathTower.SphereProduct k m`, `WreathTower.IteratedWreath m`: the space and the group;
* `WreathTower.swap_mul_pair_smul`: the element `ω (h₁, h₂)` acts by
  `(y₁, y₂, x) ↦ (h₂ y₂, h₁ y₁, -x)`, which is formula (12) there;
* `WreathTower.homeomorphOrbitSpace`: the orbit space `P_m / 𝒮_m` is homeomorphic to
  `WreathTower k m`.
-/

@[expose] public section

noncomputable section

open Topology TopComb.Examples

namespace TopComb

namespace WreathSquare

/-! ### The wreath product with `ℤ/2` -/

/-- The action of `ℤ/2 = {±1}` on `G × G` for which `-1` exchanges the factors. -/
def swapAut (G : Type) [Group G] : ℤˣ →* MulAut (G × G) where
  toFun u := if u = 1 then 1 else MulEquiv.prodComm
  map_one' := ite_eq_left rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      ext x <;> simp

theorem swapAut_neg_one {G : Type} [Group G] (h : G × G) : swapAut G (-1) h = (h.2, h.1) := rfl

/-- The wreath product `(G × G) ⋊ ℤ/2`. -/
abbrev Wreath (G : Type) [Group G] : Type := (G × G) ⋊[swapAut G] ℤˣ

variable {G X : Type} [Group G] [MulAction G X] {k : ℕ}

/-- The action of `G × G` on the first two factors of `X × X × S^k`. -/
def pairAct (h : G × G) (p : Cover X k) : Cover X k := (h.1 • p.1, h.2 • p.2.1, p.2.2)

theorem smul_pairAct (u : ℤˣ) (h : G × G) (p : Cover X k) :
    u • pairAct h p = pairAct (swapAut G u h) (u • p) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul, one_smul, map_one]
    rfl
  · rfl

theorem pairAct_mul (h h' : G × G) (p : Cover X k) :
    pairAct (h * h') p = pairAct h (pairAct h' p) :=
  Prod.ext (mul_smul _ _ _) (Prod.ext (mul_smul _ _ _) rfl)

/-- The action of the wreath product `(G × G) ⋊ ℤ/2` on `X × X × S^k`: the pair `(h₁, h₂)` acts on
the first two factors, and the generator of `ℤ/2` acts by `(y₁, y₂, x) ↦ (y₂, y₁, -x)`. -/
instance wreathAction : MulAction (Wreath G) (Cover X k) where
  smul g p := pairAct g.left (g.right • p)
  one_smul p := by
    change pairAct (1 : G × G) ((1 : ℤˣ) • p) = p
    rw [one_smul]
    exact Prod.ext (one_smul _ _) (Prod.ext (one_smul _ _) rfl)
  mul_smul g g' p := by
    change pairAct (g.left * swapAut G g.right g'.left) ((g.right * g'.right) • p) =
      pairAct g.left (g.right • pairAct g'.left (g'.right • p))
    rw [pairAct_mul, smul_pairAct, mul_smul]

theorem wreath_smul_def (g : Wreath G) (p : Cover X k) :
    g • p = pairAct g.left (g.right • p) := rfl

variable [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]

/-- If `q : X → Y` identifies exactly the points of the orbits of `G`, then
`X × X × S^k → (Y × Y × S^k)/±` identifies exactly the points of the orbits of `(G × G) ⋊ ℤ/2`. -/
theorem mk_map_eq_iff {q : C(X, Y)} (hq : ∀ x x', q x = q x' ↔ ∃ g : G, g • x' = x)
    (p p' : Cover X k) : mk (Cover.map q (.id _) p) = mk (Cover.map q (.id _) p') ↔
      ∃ g : Wreath G, g • p' = p := by
  have h1 : ∀ p p' : Cover X k, Cover.map q (.id _) p = Cover.map q (.id _) p' ↔
      ∃ h : G × G, pairAct h p' = p := fun p p' => by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := (hq _ _).1 (congrArg (fun z : Y × Y × Sphere k => z.1) h)
      obtain ⟨g', hg'⟩ := (hq _ _).1 (congrArg (fun z : Y × Y × Sphere k => z.2.1) h)
      have h3 : p.2.2 = p'.2.2 := congrArg (fun z : Y × Y × Sphere k => z.2.2) h
      exact ⟨(g, g'), Prod.ext hg (Prod.ext hg' h3.symm)⟩
    · rintro ⟨h, rfl⟩
      exact Prod.ext ((hq _ _).2 ⟨h.1, rfl⟩) (Prod.ext ((hq _ _).2 ⟨h.2, rfl⟩) rfl)
  rw [mk_eq_mk_iff_smul, ← Cover.map_neg_one_smul q (fun _ => rfl), h1, h1]
  constructor
  · rintro (⟨h, hh⟩ | ⟨h, hh⟩)
    · exact ⟨⟨h, 1⟩, by rw [wreath_smul_def, one_smul, hh]⟩
    · exact ⟨⟨h, -1⟩, hh⟩
  · rintro ⟨⟨h, u⟩, hh⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact .inl ⟨h, by rwa [wreath_smul_def, one_smul] at hh⟩
    · exact .inr ⟨h, hh⟩

theorem isOpenQuotientMap_coverMap {q : C(X, Y)} (hq : IsOpenQuotientMap q) :
    IsOpenQuotientMap (Cover.map (k := k) (l := k) q (.id _)) :=
  hq.prodMap (hq.prodMap .id)

end WreathSquare

namespace WreathTower

open WreathSquare

/-! ### Products of spheres and iterated wreath products -/

/-- The products of spheres together with their topology. -/
def sphereProductTop (k : ℕ) : ℕ → TopCat.{0}
  | 0 => TopCat.of PUnit
  | m + 1 => TopCat.of (Cover (sphereProductTop k m) k)

/-- **The product of `2^m - 1` spheres** `P_m`: `P_0` is a point and `P_{m+1} = P_m × P_m × S^k`.
This is the space `Pe(ℝ^{k+1}, 2^m)` in Definition 2.1 of arXiv:2004.12350. -/
def SphereProduct (k m : ℕ) : Type := sphereProductTop k m

instance (k m : ℕ) : TopologicalSpace (SphereProduct k m) :=
  inferInstanceAs (TopologicalSpace (sphereProductTop k m))

/-- The space `P_{m+1}` is `P_m × P_m × S^k`. -/
theorem sphereProduct_succ (k m : ℕ) :
    SphereProduct k (m + 1) = (SphereProduct k m × SphereProduct k m × Sphere k) := rfl

/-- The iterated wreath products together with their group structure. -/
def iteratedWreathGrp : ℕ → GrpCat.{0}
  | 0 => GrpCat.of PUnit
  | m + 1 => GrpCat.of (Wreath (iteratedWreathGrp m))

/-- **The iterated wreath product** `𝒮_m`: `𝒮_0` is trivial and `𝒮_{m+1} = (𝒮_m × 𝒮_m) ⋊ ℤ/2`. This
is the group `𝒮_{2^m}` in Definition 2.1 of arXiv:2004.12350. -/
def IteratedWreath (m : ℕ) : Type := iteratedWreathGrp m

instance (m : ℕ) : Group (IteratedWreath m) := inferInstanceAs (Group (iteratedWreathGrp m))

/-- The action of `𝒮_m` on `P_m`, by recursion on `m`. -/
@[instance_reducible]
def iteratedAction (k : ℕ) : ∀ m, MulAction (IteratedWreath m) (SphereProduct k m)
  | 0 => { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  | m + 1 =>
    letI := iteratedAction k m
    inferInstanceAs (MulAction (Wreath (IteratedWreath m)) (Cover (SphereProduct k m) k))

instance (k m : ℕ) : MulAction (IteratedWreath m) (SphereProduct k m) := iteratedAction k m

/-- The point `(y₁, y₂, x)` of `P_{m+1} = P_m × P_m × S^k`. -/
def join {k m : ℕ} (y₁ y₂ : SphereProduct k m) (x : Sphere k) : SphereProduct k (m + 1) :=
  ((y₁, y₂, x) : Cover (SphereProduct k m) k)

/-- The element of `𝒮_{m+1}` given by a pair of elements of `𝒮_m`. -/
def pair {m : ℕ} (h₁ h₂ : IteratedWreath m) : IteratedWreath (m + 1) :=
  (SemidirectProduct.inl (h₁, h₂) : Wreath (IteratedWreath m))

/-- The generator `ω` of the factor `ℤ/2` of `𝒮_{m+1}`. -/
def swap (m : ℕ) : IteratedWreath (m + 1) :=
  (SemidirectProduct.inr (-1) : Wreath (IteratedWreath m))

/-- The pair `(h₁, h₂)` acts by `(y₁, y₂, x) ↦ (h₁ y₁, h₂ y₂, x)`. -/
theorem pair_smul {k m : ℕ} (h₁ h₂ : IteratedWreath m) (y₁ y₂ : SphereProduct k m) (x : Sphere k) :
    pair h₁ h₂ • join y₁ y₂ x = join (h₁ • y₁) (h₂ • y₂) x :=
  congrArg (pairAct (h₁, h₂)) (one_smul ℤˣ (_ : Cover (SphereProduct k m) k))

/-- The element `ω (h₁, h₂)` acts by `(y₁, y₂, x) ↦ (h₂ y₂, h₁ y₁, -x)`. This is formula (12) in
Definition 2.1 of arXiv:2004.12350. -/
theorem swap_mul_pair_smul {k m : ℕ} (h₁ h₂ : IteratedWreath m) (y₁ y₂ : SphereProduct k m)
    (x : Sphere k) :
    (swap m * pair h₁ h₂) • join y₁ y₂ x = join (h₂ • y₂) (h₁ • y₁) (-x) := by
  rw [mul_smul, pair_smul]
  exact Prod.ext (one_smul (IteratedWreath m) (h₂ • y₂ : SphereProduct k m))
    (Prod.ext (one_smul (IteratedWreath m) (h₁ • y₁ : SphereProduct k m)) rfl)

/-! ### The orbit space -/

/-- The projection `P_m → WreathTower k m`. -/
def orbitProj (k : ℕ) : ∀ m, C(SphereProduct k m, WreathTower k m)
  | 0 => ⟨fun _ => default, continuous_const⟩
  | m + 1 => (WreathSquare.mk (X := WreathTower k m) (k := k)).comp
      (Cover.map (orbitProj k m) (.id _))

theorem isOpenQuotientMap_orbitProj (k m : ℕ) : IsOpenQuotientMap (orbitProj k m) := by
  induction m with
  | zero =>
    have : DiscreteTopology (WreathTower k 0) := Subsingleton.discreteTopology
    have h : Nonempty (SphereProduct k 0) := ⟨PUnit.unit⟩
    refine ⟨fun y => ⟨h.some, Subsingleton.elim _ _⟩, (orbitProj k 0).continuous, fun U _ => ?_⟩
    exact isOpen_discrete _
  | succ m ih => exact isOpenQuotientMap_mk.comp (isOpenQuotientMap_coverMap ih)

/-- Two points of `P_m` have the same image in `WreathTower k m` if and only if they lie in one
orbit of the group `𝒮_m`. -/
theorem orbitProj_eq_iff (k m : ℕ) (y y' : SphereProduct k m) :
    orbitProj k m y = orbitProj k m y' ↔ ∃ g : IteratedWreath m, g • y' = y := by
  induction m with
  | zero => exact ⟨fun _ => ⟨1, (rfl : (PUnit.unit : PUnit) = PUnit.unit)⟩, fun _ => rfl⟩
  | succ m ih => exact mk_map_eq_iff ih y y'

/-- **The iterated spaces as orbit spaces.** The quotient of the product `P_m` of `2^m - 1` spheres
`S^k` by the iterated wreath product `𝒮_m` of `ℤ/2` is homeomorphic to `WreathTower k m`. So
`WreathTower k m` is the space `Pe(ℝ^d, 2^m)/𝒮_{2^m}`, `d = k + 1`, of P. V. M. Blagojević,
F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces
mod 2* (2021), arXiv:2004.12350, Definition 2.1. -/
def homeomorphOrbitSpace (k m : ℕ) :
    MulAction.orbitRel.Quotient (IteratedWreath m) (SphereProduct k m) ≃ₜ WreathTower k m :=
  (Equiv.ofBijective
    (Quotient.lift (orbitProj k m) fun y y' h => (orbitProj_eq_iff k m y y').2 h)
    ⟨fun a b => Quotient.inductionOn₂ a b fun y y' h =>
        Quotient.sound ((orbitProj_eq_iff k m y y').1 h),
      fun z => ((isOpenQuotientMap_orbitProj k m).surjective z).elim fun y hy =>
        ⟨Quotient.mk _ y, hy⟩⟩).toHomeomorphOfContinuousOpen
    ((orbitProj k m).continuous.quotient_lift _) fun U hU => by
      have h : Quotient.lift (orbitProj k m) (fun y y' h => (orbitProj_eq_iff k m y y').2 h) '' U =
          orbitProj k m '' (Quotient.mk _ ⁻¹' U) := by
        ext z
        constructor
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨y, rfl⟩ := Quotient.exists_rep a
          exact ⟨y, ha, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨_, hy, rfl⟩
      exact h ▸ (isOpenQuotientMap_orbitProj k m).isOpenMap _ (hU.preimage continuous_quotient_mk')

theorem homeomorphOrbitSpace_mk (k m : ℕ) (y : SphereProduct k m) :
    homeomorphOrbitSpace k m (Quotient.mk _ y) = orbitProj k m y := rfl

end WreathTower

end TopComb
