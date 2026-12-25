module

public import PaperLib.Topology.Homotopy.EquivariantDescent
public import TopComb.WreathSquare.InfiniteTower
public import TopComb.WreathSquare.PermutationBundle

/-!
# Towers for the iterated wreath products

Let `B` be a space and let `S` be a space with an involution. The spaces `T_0 = B` and
`T_{m+1} = T_m × T_m × S` have an action of the iterated wreath products `𝒮_0 = 1` and
`𝒮_{m+1} = (𝒮_m × 𝒮_m) ⋊ ℤ/2`: the pair `(h₁, h₂)` acts by `(y₁, y₂, x) ↦ (h₁ y₁, h₂ y₂, x)` and the
generator of `ℤ/2` by `(y₁, y₂, x) ↦ (y₂, y₁, -x)`.

* `WreathTower.Tower B S m`: the space `T_m`; for a point `B` and `S = S^{d-1}` this is the space
  `Pe(ℝ^d, 2^m)` of the Ptolemaic epicycles, and for `B = C_d(1)` and `S = C_d(2)` it is the space
  `Ce(ℝ^d, 2^m)` of the little cubes epicycles;
* `WreathTower.towerMap`: the map of towers for maps `B → B'` and `S → S'`;
* **`WreathTower.towerEquiv`: a homotopy equivalence `B → B'` and an equivariant homotopy
  equivalence `S → S'` give an `𝒮_m`-equivariant homotopy equivalence of the towers.**

This is used for the comparison of the two constructions in Definition 2.1 and Remark 2.2 of
P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Topology
open scoped ContinuousMap
open TopComb.Examples

namespace TopComb

namespace WreathTower

open WreathSquare

/-! ### One step -/

/-- The space `Y × Y × S`, with the involution `(y₁, y₂, x) ↦ (y₂, y₁, -x)`. -/
def SwapProduct (Y S : Type) : Type := Y × Y × S

namespace SwapProduct

variable {G Y S : Type} [Group G] [MulAction G Y] [MulAction ℤˣ S]

instance [TopologicalSpace Y] [TopologicalSpace S] : TopologicalSpace (SwapProduct Y S) :=
  inferInstanceAs (TopologicalSpace (Y × Y × S))

/-- The involution `(y₁, y₂, x) ↦ (y₂, y₁, -x)`. -/
def flip (p : SwapProduct Y S) : SwapProduct Y S := (p.2.1, p.1, (-1 : ℤˣ) • p.2.2)

theorem flip_flip (p : SwapProduct Y S) : flip (flip p) = p :=
  Prod.ext rfl (Prod.ext rfl ((smul_smul _ _ _).trans (one_smul ℤˣ p.2.2)))

/-- The action of `G × G` on the first two factors of `Y × Y × S`. -/
def pairAct (h : G × G) (p : SwapProduct Y S) : SwapProduct Y S := (h.1 • p.1, h.2 • p.2.1, p.2.2)

omit [MulAction ℤˣ S] in
theorem pairAct_mul (h h' : G × G) (p : SwapProduct Y S) :
    pairAct (h * h') p = pairAct h (pairAct h' p) :=
  Prod.ext (mul_smul _ _ _) (Prod.ext (mul_smul _ _ _) rfl)

omit [MulAction ℤˣ S] in
theorem pairAct_one (p : SwapProduct Y S) : pairAct (1 : G × G) p = p :=
  Prod.ext (one_smul _ _) (Prod.ext (one_smul _ _) rfl)

/-- The action of `ℤ/2` on `Y × Y × S`. -/
def signAct (u : ℤˣ) (p : SwapProduct Y S) : SwapProduct Y S := if u = 1 then p else flip p

theorem signAct_one (p : SwapProduct Y S) : signAct 1 p = p := ite_eq_left rfl

theorem signAct_neg_one (p : SwapProduct Y S) : signAct (-1) p = flip p :=
  ite_eq_right (by decide)

theorem signAct_mul (u v : ℤˣ) (p : SwapProduct Y S) :
    signAct (u * v) p = signAct u (signAct v p) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  · rw [one_mul, signAct_one, signAct_one]
  · rw [one_mul, signAct_one]
  · rw [mul_one, signAct_one]
  · rw [neg_mul_neg, one_mul, signAct_one, signAct_neg_one, signAct_neg_one, flip_flip]

theorem signAct_pairAct (u : ℤˣ) (h : G × G) (p : SwapProduct Y S) :
    signAct u (pairAct h p) = pairAct (swapAut G u h) (signAct u p) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [signAct_one, signAct_one, map_one]
    rfl
  · rw [signAct_neg_one, signAct_neg_one]
    rfl

/-- The action of the wreath product `(G × G) ⋊ ℤ/2` on `Y × Y × S`: the pair `(h₁, h₂)` acts on
the first two factors, and the generator of `ℤ/2` acts by `(y₁, y₂, x) ↦ (y₂, y₁, -x)`. -/
instance : MulAction (Wreath G) (SwapProduct Y S) where
  smul g p := pairAct g.left (signAct g.right p)
  one_smul p := by
    change pairAct (1 : G × G) (signAct 1 p) = p
    rw [signAct_one, pairAct_one]
  mul_smul g g' p := by
    change pairAct (g.left * swapAut G g.right g'.left) (signAct (g.right * g'.right) p) =
      pairAct g.left (signAct g.right (pairAct g'.left (signAct g'.right p)))
    rw [pairAct_mul, signAct_pairAct, signAct_mul]

end SwapProduct

/-! ### The spaces and the actions -/

/-- The spaces `T_m` together with their topology. -/
def towerTop (B S : Type) [TopologicalSpace B] [TopologicalSpace S] : ℕ → TopCat.{0}
  | 0 => TopCat.of B
  | m + 1 => TopCat.of (SwapProduct (towerTop B S m) S)

/-- **The space `T_m`**: `T_0 = B` and `T_{m+1} = T_m × T_m × S`. -/
def Tower (B S : Type) [TopologicalSpace B] [TopologicalSpace S] (m : ℕ) : Type := towerTop B S m

variable {B B' B'' S S' S'' : Type} [TopologicalSpace B] [TopologicalSpace S] [TopologicalSpace B']
  [TopologicalSpace S'] [TopologicalSpace B''] [TopologicalSpace S''] {m : ℕ}

instance : TopologicalSpace (Tower B S m) := inferInstanceAs (TopologicalSpace (towerTop B S m))

theorem tower_succ : Tower B S (m + 1) = (Tower B S m × Tower B S m × S) := rfl

/-- The point `(y₁, y₂, x)` of `T_{m+1} = T_m × T_m × S`. -/
def towerJoin (y₁ y₂ : Tower B S m) (x : S) : Tower B S (m + 1) :=
  ((y₁, y₂, x) : SwapProduct (Tower B S m) S)

theorem exists_towerJoin (y : Tower B S (m + 1)) : ∃ y₁ y₂ x, y = towerJoin y₁ y₂ x :=
  ⟨y.1, y.2.1, y.2.2, rfl⟩

section Action

variable [MulAction ℤˣ S]

/-- The action of `𝒮_m` on `T_m`, by recursion on `m`. -/
@[instance_reducible]
def towerAction (B S : Type) [TopologicalSpace B] [TopologicalSpace S] [MulAction ℤˣ S] :
    ∀ m, MulAction (IteratedWreath m) (Tower B S m)
  | 0 => { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  | m + 1 =>
    letI := towerAction B S m
    inferInstanceAs (MulAction (Wreath (IteratedWreath m)) (SwapProduct (Tower B S m) S))

instance : MulAction (IteratedWreath m) (Tower B S m) := towerAction B S m

/-- The pair `(h₁, h₂)` acts by `(y₁, y₂, x) ↦ (h₁ y₁, h₂ y₂, x)`. -/
theorem pair_smul_towerJoin (h₁ h₂ : IteratedWreath m) (y₁ y₂ : Tower B S m) (x : S) :
    pair h₁ h₂ • towerJoin y₁ y₂ x = towerJoin (h₁ • y₁) (h₂ • y₂) x :=
  congrArg (SwapProduct.pairAct (h₁, h₂))
    (SwapProduct.signAct_one ((y₁, y₂, x) : SwapProduct (Tower B S m) S))

/-- The generator `ω` of `ℤ/2` acts by `(y₁, y₂, x) ↦ (y₂, y₁, -x)`. -/
theorem swap_smul_towerJoin (y₁ y₂ : Tower B S m) (x : S) :
    swap m • towerJoin y₁ y₂ x = towerJoin y₂ y₁ ((-1 : ℤˣ) • x) :=
  (congrArg (SwapProduct.pairAct (1 : IteratedWreath m × IteratedWreath m))
    (SwapProduct.signAct_neg_one ((y₁, y₂, x) : SwapProduct (Tower B S m) S))).trans
    (SwapProduct.pairAct_one _)

/-- The element `ω (h₁, h₂)` acts by `(y₁, y₂, x) ↦ (h₂ y₂, h₁ y₁, -x)`. This is formula (16) in
Remark 2.2 of arXiv:2004.12350. -/
theorem swap_mul_pair_smul_towerJoin (h₁ h₂ : IteratedWreath m) (y₁ y₂ : Tower B S m) (x : S) :
    (swap m * pair h₁ h₂) • towerJoin y₁ y₂ x =
      towerJoin (h₂ • y₂) (h₁ • y₁) ((-1 : ℤˣ) • x) := by
  rw [mul_smul, pair_smul_towerJoin, swap_smul_towerJoin]

/-- A map from the tower with values in a space with an action of `𝒮_{m+1}` is equivariant if it is
compatible with the pairs `(h₁, h₂)` and with the generator `ω`. -/
theorem tower_equivariant_succ {Z : Type*} [MulAction (IteratedWreath (m + 1)) Z]
    {f : Tower B S (m + 1) → Z}
    (h1 : ∀ (h₁ h₂ : IteratedWreath m) y₁ y₂ x, f (towerJoin (h₁ • y₁) (h₂ • y₂) x) =
      pair h₁ h₂ • f (towerJoin y₁ y₂ x))
    (h2 : ∀ y₁ y₂ x, f (towerJoin y₂ y₁ ((-1 : ℤˣ) • x)) = swap m • f (towerJoin y₁ y₂ x))
    (g : IteratedWreath (m + 1)) (y : Tower B S (m + 1)) : f (g • y) = g • f y := by
  induction g using iteratedWreath_induction generalizing y with
  | h1 h₁ h₂ =>
    obtain ⟨y₁, y₂, x, rfl⟩ := exists_towerJoin y
    rw [pair_smul_towerJoin, h1]
  | h2 =>
    obtain ⟨y₁, y₂, x, rfl⟩ := exists_towerJoin y
    rw [swap_smul_towerJoin, h2]
  | h3 g h hg hh => rw [mul_smul, hg, hh, mul_smul]

end Action

/-! ### Maps of towers -/

/-- The map `T_m(B, S) → T_m(B', S')` for maps `B → B'` and `S → S'`. -/
def towerFun (f : B → B') (g : S → S') : ∀ m, Tower B S m → Tower B' S' m
  | 0 => f
  | m + 1 => fun y ↦ towerJoin (towerFun f g m y.1) (towerFun f g m y.2.1) (g y.2.2)

theorem towerFun_towerJoin (f : B → B') (g : S → S') (y₁ y₂ : Tower B S m) (x : S) :
    towerFun f g (m + 1) (towerJoin y₁ y₂ x) =
      towerJoin (towerFun f g m y₁) (towerFun f g m y₂) (g x) := rfl

theorem towerFun_id (y : Tower B S m) : towerFun (fun x : B ↦ x) (fun x : S ↦ x) m y = y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨y₁, y₂, x, rfl⟩ := exists_towerJoin y
    rw [towerFun_towerJoin, ih, ih]

theorem towerFun_comp (f : B → B') (g : S → S') (f' : B' → B'') (g' : S' → S'')
    (y : Tower B S m) :
    towerFun f' g' m (towerFun f g m y) = towerFun (fun x ↦ f' (f x)) (fun x ↦ g' (g x)) m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨y₁, y₂, x, rfl⟩ := exists_towerJoin y
    rw [towerFun_towerJoin, towerFun_towerJoin, ih, ih, towerFun_towerJoin]

/-- For maps that depend continuously on a parameter, the maps of the towers do. -/
theorem continuous_towerFun {Z : Type*} [TopologicalSpace Z] {f : Z → B → B'} {g : Z → S → S'}
    (hf : Continuous fun p : Z × B ↦ f p.1 p.2) (hg : Continuous fun p : Z × S ↦ g p.1 p.2)
    (m : ℕ) : Continuous fun p : Z × Tower B S m ↦ towerFun (f p.1) (g p.1) m p.2 := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    have h1 : Continuous fun p : Z × Tower B S m × Tower B S m × S ↦ (p.1, p.2.1) := by fun_prop
    have h2 : Continuous fun p : Z × Tower B S m × Tower B S m × S ↦ (p.1, p.2.2.1) := by fun_prop
    have h3 : Continuous fun p : Z × Tower B S m × Tower B S m × S ↦ (p.1, p.2.2.2) := by fun_prop
    exact (ih.comp h1).prodMk ((ih.comp h2).prodMk (hg.comp h3))

variable [MulAction ℤˣ S] [MulAction ℤˣ S']

theorem towerFun_smul (f : B → B') {g : S → S'} (hg : ∀ x, g ((-1 : ℤˣ) • x) = (-1 : ℤˣ) • g x)
    (h : IteratedWreath m) (y : Tower B S m) : towerFun f g m (h • y) = h • towerFun f g m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine tower_equivariant_succ (fun h₁ h₂ y₁ y₂ x ↦ ?_) (fun y₁ y₂ x ↦ ?_) h y
    · rw [towerFun_towerJoin, towerFun_towerJoin, ih, ih, pair_smul_towerJoin]
    · rw [towerFun_towerJoin, towerFun_towerJoin, swap_smul_towerJoin, hg]

/-- **The equivariant map of towers** for a map `B → B'` and an equivariant map `S → S'`. -/
def towerMap (f : C(B, B')) (g : EquivariantMap ℤˣ S S') (m : ℕ) :
    EquivariantMap (IteratedWreath m) (Tower B S m) (Tower B' S' m) where
  toFun := towerFun f g m
  continuous_toFun := (continuous_towerFun (Z := Unit) (f := fun _ ↦ f) (g := fun _ ↦ g)
    (by fun_prop) (g.continuous.comp continuous_snd) m).comp (Continuous.prodMk_right ())
  map_smul' := towerFun_smul f (g.map_smul (-1))

/-- Homotopic maps `B → B'` and equivariantly homotopic maps `S → S'` give equivariantly homotopic
maps of towers. -/
theorem towerMap_homotopic {f₀ f₁ : C(B, B')} {g₀ g₁ : EquivariantMap ℤˣ S S'}
    (hf : f₀.Homotopic f₁) (hg : EquivariantHomotopic g₀ g₁) (m : ℕ) :
    EquivariantHomotopic (towerMap f₀ g₀ m) (towerMap f₁ g₁ m) := by
  obtain ⟨F⟩ := hf
  obtain ⟨H⟩ := hg
  exact ⟨{ toFun := fun p ↦ towerFun (fun x ↦ F (p.1, x)) (fun x ↦ H.toHomotopy (p.1, x)) m p.2
           continuous_toFun := continuous_towerFun (f := fun t x ↦ F (t, x))
             (g := fun t x ↦ H.toHomotopy (t, x)) F.continuous H.toHomotopy.continuous m
           map_zero_left := fun y ↦ by
             change towerFun _ _ m y = towerFun f₀ g₀ m y
             congr 1
             · exact funext F.map_zero_left
             · exact funext H.map_zero_left
           map_one_left := fun y ↦ by
             change towerFun _ _ m y = towerFun f₁ g₁ m y
             congr 1
             · exact funext F.map_one_left
             · exact funext H.map_one_left
           prop' := fun t h y ↦ towerFun_smul (fun x ↦ F (t, x))
             (g := fun x ↦ H.toHomotopy (t, x)) (H.prop' t (-1)) h y }⟩

/-- **A homotopy equivalence `B → B'` and an equivariant homotopy equivalence `S → S'` give an
`𝒮_m`-equivariant homotopy equivalence of the towers** `T_m(B, S)` and `T_m(B', S')`. -/
def towerEquiv (e : B ≃ₕ B') (e' : EquivariantHomotopyEquiv ℤˣ S S') (m : ℕ) :
    EquivariantHomotopyEquiv (IteratedWreath m) (Tower B S m) (Tower B' S' m) where
  toFun := towerMap e.toFun e'.toFun m
  invFun := towerMap e.invFun e'.invFun m
  left_inv := by
    have h := towerMap_homotopic e.left_inv e'.left_inv m
    have h1 : (towerMap e.invFun e'.invFun m).comp (towerMap e.toFun e'.toFun m) =
        towerMap (e.invFun.comp e.toFun) (e'.invFun.comp e'.toFun) m :=
      EquivariantMap.ext fun y ↦ towerFun_comp _ _ _ _ y
    have h2 : towerMap (.id B) (.id ℤˣ S) m = .id (IteratedWreath m) (Tower B S m) :=
      EquivariantMap.ext fun y ↦ towerFun_id y
    rwa [h1, ← h2]
  right_inv := by
    have h := towerMap_homotopic e.right_inv e'.right_inv m
    have h1 : (towerMap e.toFun e'.toFun m).comp (towerMap e.invFun e'.invFun m) =
        towerMap (e.toFun.comp e.invFun) (e'.toFun.comp e'.invFun) m :=
      EquivariantMap.ext fun y ↦ towerFun_comp _ _ _ _ y
    have h2 : towerMap (.id B') (.id ℤˣ S') m = .id (IteratedWreath m) (Tower B' S' m) :=
      EquivariantMap.ext fun y ↦ towerFun_id y
    rwa [h1, ← h2]

/-! ### The products of spheres as towers -/

/-- The bijection of the product `P_m` of `2^m - 1` spheres with the tower for a point and the
sphere. -/
def sphereProductEquivTower (k : ℕ) : ∀ m, SphereProduct k m ≃ₜ Tower PUnit (Sphere k) m
  | 0 => .refl PUnit
  | m + 1 => (sphereProductEquivTower k m).prodCongr
      ((sphereProductEquivTower k m).prodCongr (.refl (Sphere k)))

theorem sphereProductEquivTower_join {k : ℕ} (y₁ y₂ : SphereProduct k m) (x : Sphere k) :
    sphereProductEquivTower k (m + 1) (join y₁ y₂ x) =
      towerJoin (sphereProductEquivTower k m y₁) (sphereProductEquivTower k m y₂) x := rfl

/-- **The space `Pe(ℝ^d, 2^m)` of the Ptolemaic epicycles**, `d = k + 1`, is the tower for a point
and the sphere `S^{d-1}`. -/
def sphereProductTower (k m : ℕ) : EquivariantHomeomorph (IteratedWreath m) (SphereProduct k m)
    (Tower PUnit (Sphere k) m) where
  toHomeomorph := sphereProductEquivTower k m
  map_smul' g y := by
    induction m with
    | zero => rfl
    | succ m ih =>
      induction g using iteratedWreath_induction generalizing y with
      | h1 h₁ h₂ =>
        obtain ⟨y₁, y₂, x, rfl⟩ := exists_join y
        exact (congrArg _ (pair_smul h₁ h₂ y₁ y₂ x)).trans
          ((congrArg₂ (towerJoin · · x) (ih h₁ y₁) (ih h₂ y₂)).trans
            (pair_smul_towerJoin h₁ h₂ _ _ x).symm)
      | h2 =>
        obtain ⟨y₁, y₂, x, rfl⟩ := exists_join y
        refine (congrArg _ (swap_smul_join y₁ y₂ x)).trans (Eq.trans ?_
          (swap_smul_towerJoin _ _ x).symm)
        exact congrArg (towerJoin _ _) (TauCeti.Sphere.neg_one_smul x).symm
      | h3 g h hg hh => rw [mul_smul, hg, hh, mul_smul]

/-- The bijection of the product of `2^m - 1` infinite dimensional spheres with the tower for a
point and the sphere `S^∞`. -/
def infiniteSphereProductEquivTower : ∀ m, InfiniteSphereProduct m ≃ₜ Tower PUnit InfiniteSphere m
  | 0 => .refl PUnit
  | m + 1 => (infiniteSphereProductEquivTower m).prodCongr
      ((infiniteSphereProductEquivTower m).prodCongr (.refl InfiniteSphere))

/-- **The space `Pe(ℝ^∞, 2^m)` of the Ptolemaic epicycles** is the tower for a point and the sphere
`S^∞`. -/
def infiniteSphereProductTower (m : ℕ) : EquivariantHomeomorph (IteratedWreath m)
    (InfiniteSphereProduct m) (Tower PUnit InfiniteSphere m) where
  toHomeomorph := infiniteSphereProductEquivTower m
  map_smul' g y := by
    induction m with
    | zero => rfl
    | succ m ih =>
      induction g using iteratedWreath_induction generalizing y with
      | h1 h₁ h₂ =>
        obtain ⟨y₁, y₂, x, rfl⟩ := exists_infiniteJoin y
        exact (congrArg _ (pair_smul_infiniteJoin h₁ h₂ y₁ y₂ x)).trans
          ((congrArg₂ (towerJoin · · x) (ih h₁ y₁) (ih h₂ y₂)).trans
            (pair_smul_towerJoin h₁ h₂ _ _ x).symm)
      | h2 =>
        obtain ⟨y₁, y₂, x, rfl⟩ := exists_infiniteJoin y
        refine (congrArg _ (swap_smul_infiniteJoin y₁ y₂ x)).trans (Eq.trans ?_
          (swap_smul_towerJoin _ _ x).symm)
        exact congrArg (towerJoin _ _) (InfiniteSphere.neg_one_smul x).symm
      | h3 g h hg hh => rw [mul_smul, hg, hh, mul_smul]

end WreathTower

end TopComb
