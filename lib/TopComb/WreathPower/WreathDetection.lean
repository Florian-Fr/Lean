module

public import TopComb.WreathPower.GroupCochains
public import Mathlib.GroupTheory.RegularWreathProduct

@[expose] public section

/-!
# Detection for the wreath product with a cyclic group of prime order

Let `p` be a prime number, `F` a field of characteristic `p` and `G` a finite group. The wreath
product `G ≀ ℤ/p` contains the base group `Gᵖ` and, with the diagonal of the base group, the
product `G × ℤ/p`.

* `WreathPower.eq_zero_of_trivialRes_wreath`: **a class of `Hⁿ(G ≀ ℤ/p; F)` is zero if its
  restrictions to `Gᵖ` and to `G × ℤ/p` are zero.** This is Lemma 7.19 of arXiv:2004.12350, for all
  prime numbers `p`.

The cochains of `G ≀ ℤ/p` are compared with the equivariant cochains of the power `Yᵖ`, where `Y`
is the simplicial set `orbits G G` of the orbits of the tuples in `G`. For these the statement is
`WreathPower.isCob_of_diag`.

The reference is P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

noncomputable section

open Finset

namespace TopComb.WreathPower

open ReducedPower SimplicialSet

/-! ### The subgroups -/

section Homs

variable (G : Type) [Group G] (p : ℕ)

/-- **The inclusion of the base group** `Gᵖ → G ≀ ℤ/p`. -/
def baseHom : (Multiplicative (ZMod p) → G) →* G ≀ᵣ Multiplicative (ZMod p) where
  toFun n := ⟨n, 1⟩
  map_one' := rfl
  map_mul' a b := RegularWreathProduct.ext (funext fun x => by
    change a x * b x = a x * b (1⁻¹ * x)
    rw [inv_one, one_mul]) (one_mul 1).symm

/-- **The inclusion** `G × ℤ/p → G ≀ ℤ/p` given by the diagonal of the base group. -/
def diagonalWreathHom : G × Multiplicative (ZMod p) →* G ≀ᵣ Multiplicative (ZMod p) where
  toFun x := ⟨fun _ => x.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable {G p}

theorem baseHom_mul_inl (g : G ≀ᵣ Multiplicative (ZMod p)) :
    baseHom G p g.left * RegularWreathProduct.inl g.right = g :=
  RegularWreathProduct.ext (funext fun _ => mul_one _) (one_mul _)

/-- The rotation of the elements of the base group. -/
def rotateHom (G : Type) [Group G] (p : ℕ) (a : ZMod p) :
    (Multiplicative (ZMod p) → G) →* (Multiplicative (ZMod p) → G) where
  toFun n x := n (.ofAdd a * x)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem inl_mul_baseHom (a : ZMod p) (n : Multiplicative (ZMod p) → G) :
    RegularWreathProduct.inl (.ofAdd (-a)) * baseHom G p n =
      baseHom G p (rotateHom G p a n) * RegularWreathProduct.inl (.ofAdd (-a)) := by
  refine RegularWreathProduct.ext (funext fun x => ?_) (mul_comm _ _)
  change 1 * n ((Multiplicative.ofAdd (-a))⁻¹ * x) = n (.ofAdd a * x) * 1
  rw [one_mul, mul_one, ofAdd_neg, inv_inv]

/-- The base group acts on the wreath product by left multiplication. -/
local instance baseAction : MulAction (Multiplicative (ZMod p) → G)
    (G ≀ᵣ Multiplicative (ZMod p)) := MulAction.compHom _ (baseHom G p)

/-- The group `G` acts on the first factor by left multiplication. -/
local instance factorAction : MulAction G (G × Multiplicative (ZMod p)) :=
  MulAction.compHom _ (MonoidHom.inl G (Multiplicative (ZMod p)))

/-- **The action of the cyclic group** on the orbits of the base group. -/
def wreathAction (G : Type) [Group G] (p : ℕ) :
    Action p (orbits (Multiplicative (ZMod p) → G) (G ≀ᵣ Multiplicative (ZMod p))) where
  act a := orbitsMap (rotateHom G p a)
    (fun g => RegularWreathProduct.inl (.ofAdd (-a)) * g) fun n g => by
      change _ * (baseHom G p n * g) = baseHom G p _ * (_ * g)
      rw [← mul_assoc, inl_mul_baseHom, mul_assoc]
  act_zero x := by
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    refine congrArg _ (funext fun k => ?_)
    change RegularWreathProduct.inl (.ofAdd (-0)) * s k = s k
    rw [neg_zero, ofAdd_zero, map_one, one_mul]
  act_add a b m x := by
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    refine congrArg _ (funext fun k => ?_)
    change RegularWreathProduct.inl (.ofAdd (-(a + b))) * s k = RegularWreathProduct.inl
      (.ofAdd (-a)) * (RegularWreathProduct.inl (.ofAdd (-b)) * s k)
    rw [← mul_assoc, ← map_mul, ← ofAdd_add, neg_add]

/-- The action of the cyclic group on the orbits of `G` in `G × ℤ/p`. -/
def factorCyclicAction (G : Type) [Group G] (p : ℕ) :
    Action p (orbits G (G × Multiplicative (ZMod p))) where
  act a := orbitsMap (.id G) (fun g => (g.1, .ofAdd (-a) * g.2)) fun h g =>
    Prod.ext rfl (mul_left_comm _ _ _)
  act_zero x := by
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    refine congrArg (Quotient.mk _) (funext fun k => Prod.ext rfl ?_)
    change Multiplicative.ofAdd (-0) * (s k).2 = (s k).2
    rw [neg_zero, ofAdd_zero, one_mul]
  act_add a b m x := by
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    refine congrArg (Quotient.mk _) (funext fun k => Prod.ext rfl ?_)
    change Multiplicative.ofAdd (-(a + b)) * (s k).2 =
      .ofAdd (-a) * (.ofAdd (-b) * (s k).2)
    rw [← mul_assoc, ← ofAdd_add, neg_add]

/-! ### Maps of simplicial sets -/

/-- The orbits of the base group in itself are the power of the orbits of `G`. -/
def basePower (G : Type) [Group G] (p : ℕ) :
    SimplicialSet.Hom (orbits (Multiplicative (ZMod p) → G) (Multiplicative (ZMod p) → G))
      (power p (orbits G G)) where
  app m := fun x i => (orbitsMap (Pi.evalMonoidHom (fun _ => G) (.ofAdd i)) (fun n => n (.ofAdd i))
    fun _ _ => rfl).app m x
  naturality f x := funext fun _ => SimplicialSet.Hom.naturality _ f x

theorem basePower_bijective (m : ℕ) : Function.Bijective ((basePower G p).app m) := by
  constructor
  · intro x y h
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    obtain ⟨t, rfl⟩ := Quotient.exists_rep y
    have h' : ∀ i : ZMod p, ∃ g : G, ∀ k, g • t k (.ofAdd i) = s k (.ofAdd i) := fun i => by
      obtain ⟨g, hg⟩ := Quotient.exact (congrFun h i)
      exact ⟨g, congrFun hg⟩
    choose g hg using h'
    exact orbitMk_eq (fun i => g i.toAdd) fun k => funext fun i => hg i.toAdd k
  · intro y
    have h : ∀ i, ∃ s : Fin (m + 1) → G, orbitMk s = y i := fun i => Quotient.exists_rep (y i)
    choose s hs using h
    exact ⟨orbitMk fun k i => s i.toAdd k, funext hs⟩

/-- The projection of the orbits of the base group in the wreath product to the orbits of the base
group in itself. -/
def leftMap (G : Type) [Group G] (p : ℕ) :
    SimplicialSet.Hom (orbits (Multiplicative (ZMod p) → G) (G ≀ᵣ Multiplicative (ZMod p)))
      (orbits (Multiplicative (ZMod p) → G) (Multiplicative (ZMod p) → G)) :=
  orbitsMap (.id _) RegularWreathProduct.left fun n g => funext fun x => by
    change n x * g.left (1⁻¹ * x) = n x * g.left x
    rw [inv_one, one_mul]

/-- The map from the orbits of the base group in the wreath product to the power. -/
def toPower (G : Type) [Group G] (p : ℕ) :
    SimplicialSet.Hom (orbits (Multiplicative (ZMod p) → G) (G ≀ᵣ Multiplicative (ZMod p)))
      (power p (orbits G G)) where
  app m x := (basePower G p).app m ((leftMap G p).app m x)
  naturality f x := by rw [(leftMap G p).naturality, (basePower G p).naturality]

theorem toPower_act (a : ZMod p) {m : ℕ}
    (x : (orbits (Multiplicative (ZMod p) → G) (G ≀ᵣ Multiplicative (ZMod p))).obj m) :
    (toPower G p).app m (((wreathAction G p).act a).app m x) =
      ((rotate p (orbits G G)).act a).app m ((toPower G p).app m x) := by
  obtain ⟨s, rfl⟩ := Quotient.exists_rep x
  refine funext fun i => congrArg _ (funext fun k => ?_)
  change 1 * (s k).left ((Multiplicative.ofAdd (-a))⁻¹ * .ofAdd i) = (s k).left (.ofAdd (i + a))
  rw [one_mul, ofAdd_neg, inv_inv, ← ofAdd_add, add_comm]

/-- The projection of the orbits of `G` in `G × ℤ/p` to the orbits of `G` in `G`. -/
def fstMap (G : Type) [Group G] (p : ℕ) :
    SimplicialSet.Hom (orbits G (G × Multiplicative (ZMod p))) (orbits G G) :=
  orbitsMap (.id G) Prod.fst fun _ _ => rfl

/-- The inclusion of the orbits of `G` in `G × ℤ/p` in the orbits of the base group. -/
def diagonalOrbits (G : Type) [Group G] (p : ℕ) :
    SimplicialSet.Hom (orbits G (G × Multiplicative (ZMod p)))
      (orbits (Multiplicative (ZMod p) → G) (G ≀ᵣ Multiplicative (ZMod p))) :=
  orbitsMap (Pi.constMonoidHom _ G) (diagonalWreathHom G p) fun g x =>
    (diagonalWreathHom G p).map_mul (g, 1) x

theorem diagonalOrbits_act (a : ZMod p) {m : ℕ}
    (x : (orbits G (G × Multiplicative (ZMod p))).obj m) :
    (diagonalOrbits G p).app m (((factorCyclicAction G p).act a).app m x) =
      ((wreathAction G p).act a).app m ((diagonalOrbits G p).app m x) := by
  obtain ⟨s, rfl⟩ := Quotient.exists_rep x
  refine congrArg (Quotient.mk _) (funext fun k =>
    RegularWreathProduct.ext (funext fun i => ?_) rfl)
  exact (one_mul (s k).1).symm

/-! ### Isomorphisms in cohomology -/

variable {F : Type} [Field F]

theorem mem_cob_of_bijective {M N : CosimplicialModule F} (φ : CosimplicialModule.Hom M N)
    (h : ∀ m, Function.Bijective (φ.app m)) {m : ℕ} {x : M.obj m} (hx : φ.app m x ∈ N.cob m) :
    x ∈ M.cob m := by
  cases m with
  | zero =>
    exact (CosimplicialModule.mem_cob_zero _).2 ((h 0).1
      (((CosimplicialModule.mem_cob_zero _).1 hx).trans (map_zero _).symm))
  | succ m =>
    obtain ⟨y, hy⟩ := (CosimplicialModule.mem_cob_succ _).1 hx
    obtain ⟨y, rfl⟩ := (h m).2 y
    exact (CosimplicialModule.mem_cob_succ _).2 ⟨y, (h (m + 1)).1 (by rw [φ.app_d, hy])⟩

theorem funsPull_bijective {X Y : SimplicialSet} (s : SimplicialSet.Hom X Y)
    (h : ∀ m, Function.Bijective (s.app m)) (m : ℕ) :
    Function.Bijective ((funsPull F s).app m) :=
  ⟨(h m).2.injective_comp_right, (h m).1.surjective_comp_right⟩

/-- The pullback along `toPower` as a map of complexes. -/
def toPowerHom (F : Type) [Field F] (G : Type) [Group G] (p : ℕ) :
    CyclicComplex.Hom (funsComplex F (rotate p (orbits G G))) (funsComplex F (wreathAction G p)) :=
  funsHom F (toPower G p) (toPower_act 1)

/-- The pullback along `toPower` induces an isomorphism in cohomology. -/
theorem isQuasiIso_toPowerHom : (toPowerHom F G p).IsQuasiIso := by
  have hl : ∀ (n : Multiplicative (ZMod p) → G) (g : G ≀ᵣ Multiplicative (ZMod p)),
      (n • g).left = n * g.left := fun n g => funext fun x => by
    change n x * g.left (1⁻¹ * x) = n x * g.left x
    rw [inv_one, one_mul]
  have hb := funsPull_bijective (F := F) (basePower G p) basePower_bijective
  constructor
  · intro m x hx h
    have h₁ := (exists_of_cocycle (F := F) (m := m) (S := G ≀ᵣ Multiplicative (ZMod p))
      RegularWreathProduct.left hl).1 ((funsPull F (basePower G p)).app m x)
      (by rw [← CosimplicialModule.Hom.app_d]; exact (congrArg _ hx).trans (map_zero _))
      ((mem_cob_ofAction (funsAction F (wreathAction G p))).1 h)
    exact (mem_cob_ofAction (funsAction F (rotate p (orbits G G)))).2 (mem_cob_of_bijective _ hb h₁)
  · intro m y hy
    obtain ⟨b, hb₁, hb₂⟩ := (exists_of_cocycle (F := F) (m := m)
      (S := G ≀ᵣ Multiplicative (ZMod p)) RegularWreathProduct.left hl).2 y hy
    obtain ⟨x, rfl⟩ := (hb m).2 b
    refine ⟨x, (hb (m + 1)).1 ?_, (mem_cob_ofAction (funsAction F (wreathAction G p))).2 hb₂⟩
    refine Eq.trans ?_ (map_zero _).symm
    rw [← CosimplicialModule.Hom.app_d] at hb₁
    exact hb₁

/-- The pullback along `fstMap` as a map of complexes. -/
def fstHom (F : Type) [Field F] (G : Type) [Group G] (p : ℕ) :
    CyclicComplex.Hom (funsComplex F (SimplicialSet.Action.trivial p (orbits G G)))
      (funsComplex F (factorCyclicAction G p)) :=
  funsHom F (fstMap G p) fun x => by
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    rfl

/-- The pullback along `fstMap` induces an isomorphism in cohomology. -/
theorem isQuasiIso_fstHom : (fstHom F G p).IsQuasiIso := by
  have h := fun m => exists_of_cocycle (F := F) (m := m) (S := G × Multiplicative (ZMod p))
    (H := G) Prod.fst fun _ _ => rfl
  exact ⟨fun {m} x hx hc => (mem_cob_ofAction _).2 ((h m).1 x hx ((mem_cob_ofAction _).1 hc)),
    fun {m} y hy => (h m).2 y hy |>.imp fun _ hb => ⟨hb.1, (mem_cob_ofAction _).2 hb.2⟩⟩

end Homs

/-! ### Invariant cochains -/

section Descent

variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime] {F : Type} [Field F]

attribute [local instance] baseAction factorAction

/-- The cyclic group acts freely on the orbits of the base group. -/
theorem wreathAction_free {m : ℕ}
    (x : (orbits (Multiplicative (ZMod p) → G) (G ≀ᵣ Multiplicative (ZMod p))).obj m) :
    ((wreathAction G p).act 1).app m x ≠ x := by
  obtain ⟨s, rfl⟩ := Quotient.exists_rep x
  intro h
  obtain ⟨n, hn⟩ := Quotient.exact h
  have h₁ : (1 : Multiplicative (ZMod p)) * (s 0).right = .ofAdd (-1) * (s 0).right :=
    congrArg RegularWreathProduct.right (congrFun hn 0)
  have h₂ : (1 : Multiplicative (ZMod p)) = .ofAdd (-1) := mul_right_cancel h₁
  have h₃ : (0 : ZMod p) = -1 := congrArg Multiplicative.toAdd h₂
  exact one_ne_zero (neg_eq_zero.1 h₃.symm)

/-- The map from the orbits of the base group to the orbits of the wreath product. -/
def toWreathOrbits (G : Type) [Group G] (p : ℕ) :
    SimplicialSet.Hom (orbits (Multiplicative (ZMod p) → G) (G ≀ᵣ Multiplicative (ZMod p)))
      (orbits (G ≀ᵣ Multiplicative (ZMod p)) (G ≀ᵣ Multiplicative (ZMod p))) :=
  orbitsMap (baseHom G p) id fun _ _ => rfl

omit [Fact p.Prime] in
theorem toWreathOrbits_surjective (m : ℕ) : Function.Surjective ((toWreathOrbits G p).app m) := by
  intro x
  obtain ⟨s, rfl⟩ := Quotient.exists_rep x
  exact ⟨orbitMk s, rfl⟩

omit [Fact p.Prime] in
theorem toWreathOrbits_act (a : ZMod p) {m : ℕ}
    (x : (orbits (Multiplicative (ZMod p) → G) (G ≀ᵣ Multiplicative (ZMod p))).obj m) :
    (toWreathOrbits G p).app m (((wreathAction G p).act a).app m x) =
      (toWreathOrbits G p).app m x := by
  obtain ⟨s, rfl⟩ := Quotient.exists_rep x
  exact orbitMk_eq (RegularWreathProduct.inl (.ofAdd (-a))) fun _ => rfl

/-- **An invariant cochain** on the orbits of the base group is a cochain on the orbits of the
wreath product. -/
theorem exists_eq_pull_of_invariant {m : ℕ}
    {b : (orbits (Multiplicative (ZMod p) → G) (G ≀ᵣ Multiplicative (ZMod p))).obj m → F}
    (hb : ∀ x, b (((wreathAction G p).act 1).app m x) = b x) :
    ∃ c, b = (funsPull F (toWreathOrbits G p)).app m c := by
  have hb' : ∀ a x, b (((wreathAction G p).act a).app m x) = b x := by
    have key : ∀ (i : ℕ) x, b (((wreathAction G p).act (i : ZMod p)).app m x) = b x := by
      intro i x
      induction i with
      | zero => rw [Nat.cast_zero, (wreathAction G p).act_zero]
      | succ i ih => rw [Nat.cast_succ, add_comm, (wreathAction G p).act_add, hb, ih]
    intro a x
    rw [← ZMod.natCast_zmod_val a, key]
  refine ⟨fun x => Quotient.liftOn x (fun s => b (orbitMk s)) fun s t ⟨g, e⟩ => ?_,
    funext fun x => ?_⟩
  · rw [← hb' (-g.right.toAdd) (orbitMk t)]
    refine congrArg b (orbitMk_eq g.left fun k => ?_)
    rw [← e]
    change baseHom G p g.left * (RegularWreathProduct.inl (.ofAdd (- -g.right.toAdd)) * t k) =
      g * t k
    rw [neg_neg, ofAdd_toAdd, ← mul_assoc, baseHom_mul_inl]
  · obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    rfl

variable [CharP F p]

/-- **Detection for the cochains of the wreath product.** -/
theorem mem_cob_wreath [Finite G] {n : ℕ}
    {c : (orbits (G ≀ᵣ Multiplicative (ZMod p)) (G ≀ᵣ Multiplicative (ZMod p))).obj n → F}
    (hc : (funs F (orbits (G ≀ᵣ Multiplicative (ZMod p)) (G ≀ᵣ Multiplicative (ZMod p)))).d n c = 0)
    (h₁ : (funsPull F (orbitsMap (baseHom G p) (baseHom G p) (map_mul _))).app n c ∈
      (funs F (orbits (Multiplicative (ZMod p) → G) (Multiplicative (ZMod p) → G))).cob n)
    (h₂ : (funsPull F (orbitsMap (diagonalWreathHom G p) (diagonalWreathHom G p)
      (map_mul _))).app n c ∈
        (funs F (orbits (G × Multiplicative (ZMod p)) (G × Multiplicative (ZMod p)))).cob n) :
    c ∈ (funs F (orbits (G ≀ᵣ Multiplicative (ZMod p)) (G ≀ᵣ Multiplicative (ZMod p)))).cob n := by
  let M := funsComplex F (wreathAction G p)
  let a : M.obj n := (funsPull F (toWreathOrbits G p)).app n c
  have ha : M.d n a = 0 := by
    change (funs F _).d n ((funsPull F (toWreathOrbits G p)).app n c) = 0
    rw [← CosimplicialModule.Hom.app_d, hc, map_zero]
  have hTa : M.op 1 n a = 0 := by
    rw [CyclicComplex.op_one]
    exact funext fun x => sub_eq_zero.2 (congrArg c (toWreathOrbits_act 1 x))
  obtain ⟨A, hA, hs⟩ := isQuasiIso_toPowerHom.exists_isCocycle
    (CyclicComplex.isCocycle_single ha hTa)
  -- the restriction to the base group
  have hA₁ : A n ∈ (funsComplex F (rotate p (orbits G G))).cob n := by
    let j : SimplicialSet.Hom (orbits (Multiplicative (ZMod p) → G) (Multiplicative (ZMod p) → G))
        (orbits (Multiplicative (ZMod p) → G) (G ≀ᵣ Multiplicative (ZMod p))) :=
      orbitsMap (.id _) (baseHom G p) (map_mul (baseHom G p))
    have h := (funsPull F j).app_mem_cob ((mem_cob_ofAction _).1 hs.apply_top)
    rw [Pi.sub_apply, Pi.single_eq_same, map_sub] at h
    have h' := Submodule.sub_mem _ h₁ h
    refine (mem_cob_ofAction _).2 (mem_cob_of_bijective (funsPull F (basePower G p))
      (funsPull_bijective _ basePower_bijective) ((congrArg (· ∈ _) ?_).mp h'))
    refine (sub_eq_iff_eq_add.2 ?_)
    funext x
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    exact (add_sub_cancel _ _).symm
  -- the restriction to the product with the cyclic group
  have hA₂ : (funsComplex F (SimplicialSet.Action.trivial p (orbits G G))).IsCob n
      ((diagonalHom F p (orbits G G)).family A) := by
    refine isQuasiIso_fstHom.isCob_of_family ((diagonalHom F p (orbits G G)).isCocycle hA) ?_
    let D : CyclicComplex.Hom M (funsComplex F (factorCyclicAction G p)) :=
      funsHom F (diagonalOrbits G p) (diagonalOrbits_act 1)
    have h := D.isCob hs
    rw [CyclicComplex.Hom.family_sub, CyclicComplex.Hom.family_single] at h
    have h' : (funsComplex F (factorCyclicAction G p)).IsCob n (Pi.single n (D.app n a)) := by
      let r : SimplicialSet.Hom (orbits G (G × Multiplicative (ZMod p)))
          (orbits (G × Multiplicative (ZMod p)) (G × Multiplicative (ZMod p))) :=
        orbitsMap (MonoidHom.inl _ _) id fun _ _ => rfl
      have hr : D.app n a = (funsPull F r).app n ((funsPull F (orbitsMap (diagonalWreathHom G p)
          (diagonalWreathHom G p) (map_mul _))).app n c) := by
        funext x
        obtain ⟨s, rfl⟩ := Quotient.exists_rep x
        rfl
      rw [hr]
      cases n with
      | zero =>
        rw [(CosimplicialModule.mem_cob_zero _).1 h₂, map_zero]
        refine (congrArg _ (Pi.single_zero 0)).mpr (CyclicComplex.isCob_zero 0)
      | succ n =>
        obtain ⟨b, hb⟩ := (CosimplicialModule.mem_cob_succ _).1 h₂
        rw [← hb, CosimplicialModule.Hom.app_d]
        refine CyclicComplex.isCob_single_d (M := funsComplex F (factorCyclicAction G p)) ?_
        rw [CyclicComplex.op_one]
        refine funext fun x => sub_eq_zero.2 (congrArg b ?_)
        obtain ⟨s, rfl⟩ := Quotient.exists_rep x
        exact orbitMk_eq (1, .ofAdd (-1)) fun k => Prod.ext (one_mul _) rfl
    have h'' := h'.sub h
    rw [sub_sub_cancel] at h''
    refine (congrArg (CyclicComplex.IsCob _ n) (funext fun m => funext fun x => ?_)).mp h''
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    rfl
  have hcob : M.IsCob n (Pi.single n a) :=
    hs.of_sub ((toPowerHom F G p).isCob (isCob_of_diag hA hA₁ hA₂))
  cases n with
  | zero =>
    have h := CyclicComplex.mem_cob_zero.1 hcob.apply_top
    rw [Pi.single_eq_same] at h
    refine (CosimplicialModule.mem_cob_zero _).2 (funext fun x => ?_)
    obtain ⟨x, rfl⟩ := toWreathOrbits_surjective 0 x
    exact congrFun h x
  | succ n =>
    obtain ⟨b, hb, hd⟩ := CyclicComplex.exists_invariant_of_isCob_single (M := M)
      (fun j m x hx => by
        obtain ⟨y, -, hy⟩ := exists_eq_op_of_vanishing (wreathAction G p) j m x
          (fun y hy => absurd hy (wreathAction_free y)) hx
        exact ⟨y, hy⟩) hcob
    rw [CyclicComplex.op_one] at hb
    obtain ⟨b', rfl⟩ := exists_eq_pull_of_invariant fun x => sub_eq_zero.1 (congrFun hb x)
    refine (CosimplicialModule.mem_cob_succ _).2 ⟨b', funext fun x => ?_⟩
    obtain ⟨x, rfl⟩ := toWreathOrbits_surjective (n + 1) x
    have h := ((funsPull F (toWreathOrbits G p)).app_d b').trans hd
    exact congrFun h x

/-- **Detection for the wreath product with a cyclic group of prime order.** Let `G` be a finite
group and `F` a field of characteristic `p`. A class of `Hⁿ(G ≀ ℤ/p; F)` whose restrictions to the
base group `Gᵖ` and to the subgroup `G × ℤ/p` are zero is zero. This is Lemma 7.19 of
arXiv:2004.12350, here for all prime numbers `p`. -/
theorem eq_zero_of_trivialRes_wreath [Finite G] {n : ℕ}
    {x : groupCohomology (Rep.trivial F (G ≀ᵣ Multiplicative (ZMod p)) F) n}
    (h₁ : trivialRes F (baseHom G p) n x = 0) (h₂ : trivialRes F (diagonalWreathHom G p) n x = 0) :
    x = 0 := by
  obtain ⟨c, hc, h₀, h⟩ := exists_cochain x
  exact h₀.2 (mem_cob_wreath hc ((h _).1 h₁) ((h _).1 h₂))

end Descent

end TopComb.WreathPower
