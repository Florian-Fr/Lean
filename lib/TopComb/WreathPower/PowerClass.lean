module

public import TopComb.Cohomology.ReducedPower.Operations
public import TopComb.WreathPower.WreathDetection

@[expose] public section

/-!
# Power classes in the cohomology of wreath products

Let `p` be a prime number and `G` a group. A cocycle `v` of even degree `k` of `G` with values in
`𝔽_p` has a power `P(v)` of degree `p k` in the cohomology of the wreath product `G ≀ ℤ/p`. Its
product with the generator `f` of `H²(ℤ/p; 𝔽_p)` restricts to zero on the base group `Gᵖ`.

* `WreathPower.powerCochain`: the resolving family `ReducedPower.powerFamily`, evaluated at the `p`
  pullbacks of a natural family of cocycles over a simplicial set `Y`, is a cocycle of the total
  complex of the cyclic power `Yᵖ` (`WreathPower.isCocycle_powerCochain`).
* `WreathPower.exists_wreath_cocycle`: a cocycle of the total complex of the power of `orbits G G`
  is represented by a cocycle of `G ≀ ℤ/p`; it is a coboundary if and only if the cocycle of the
  wreath product is one (`WreathPower.Represents.mem_cob_iff`).
* `WreathPower.exists_ne_zero_of_character`: **let `a : G → ℤ/p` be a homomorphism with a section.
  There is a nonzero class of `H^{2p+2}(G ≀ ℤ/p; 𝔽_p)` that restricts to zero on `Gᵖ` and on
  `K × ℤ/p` for all homomorphisms `K → G` on which `a` is trivial.** The class is `f P(v)`, where
  `v` is the Bockstein image of `a`.

The class is used for a remark on Theorem 7.20 (2) of P. V. M. Blagojević, F. R. Cohen,
M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021),
arXiv:2004.12350.
-/

noncomputable section

open Finset

namespace TopComb.WreathPower

open ReducedPower SimplicialSet

/-! ### Evaluation of operations -/

section Evaluate

variable {F : Type} [CommRing F]

/-- **A natural family** of elements of a simplicial module over the simplices of a simplicial
set. -/
structure NaturalFamily (Y : SimplicialSet) (V : SimplicialModule F) where
  /-- The element over a simplex. -/
  val : ∀ m, Y.obj m → V.obj m
  naturality : ∀ {m n : ℕ} (f : Cell m n) (y : Y.obj n), val m (Y.map f y) = V.map f (val n y)

variable {X Y : SimplicialSet} {V : SimplicialModule F}

/-- The pullback of a natural family. -/
def NaturalFamily.pull (v : NaturalFamily Y V) (s : SimplicialSet.Hom X Y) :
    NaturalFamily X V where
  val m x := v.val m (s.app m x)
  naturality f x := by rw [s.naturality, v.naturality]

/-- **The evaluation** of multilinear forms at a natural family: the form `φ` gives the cochain
`y ↦ φ (i ↦ v (yᵢ))` of the power. -/
def evaluatePower (p : ℕ) (v : NaturalFamily Y V) :
    CyclicComplex.Hom (ofAction (rotation p V (CosimplicialModule.unit F)))
      (funsComplex F (rotate p Y)) :=
  homOfAction
    { app := fun m =>
        { toFun := fun φ y => (φ : MultilinearMap (RingHom.id F) (fun _ : ZMod p => V.obj m) F)
            fun i => v.val m (y i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun f φ => funext fun y =>
        congrArg (φ : MultilinearMap (RingHom.id F) (fun _ : ZMod p => V.obj _) F)
          (funext fun i => (v.naturality f (y i)).symm) }
    fun _ => rfl

end Evaluate

section Power

variable {p : ℕ} [Fact p.Prime] {X Y : SimplicialSet} {k : ℕ}

theorem op_ofAction {F : Type} [CommRing F] {M : CosimplicialModule F} (R : CyclicAction p M)
    (j m : ℕ) (x : M.obj m) : (ofAction R).op j m x = (R.step j).app m x := by
  by_cases h : Even j
  · rw [CyclicComplex.op_of_even h, CyclicAction.step_of_even h, norm_ofAction,
      CyclicAction.norm_apply]
  · rw [CyclicComplex.op_of_not_even h, CyclicAction.step_of_odd h]
    rfl

/-- The resolving family of the power as a cocycle of the total complex. -/
theorem isCocycle_powerFamily (hk : Even k) (hk' : 0 < k) :
    (ofAction (operationRotation p k)).IsCocycle (p * k) (powerFamily p k) := by
  have h := isPowerFamily (p := p) hk
  have hn : Even (p * k) := hk.mul_left p
  refine ⟨h.above, ?_, fun m hm => ?_⟩
  · rw [op_ofAction, CyclicAction.step_of_odd (by rw [Nat.even_add_one, not_not]; exact hn)]
    exact h.resolving.diff_zero ((concentrated_operations k).exactAt 0
      (Nat.mul_pos (Fact.out : p.Prime).pos hk').ne)
  · rw [op_ofAction, h.resolving m]
    by_cases hm' : Even m
    · rw [CyclicAction.step_of_even hm', CyclicAction.step_of_even (hn.tsub hm')]
    · rw [CyclicAction.step_of_odd hm', CyclicAction.step_of_odd fun h' => hm' ?_]
      exact (Nat.even_sub hm).1 h' |>.1 hn

variable (p)

/-- **The power of a natural family of cocycles** of degree `k` as a family of cochains of the
cyclic power. -/
def powerCochain (v : NaturalFamily Y (cocycles (ZMod p) k)) :
    ∀ m, (funsComplex (ZMod p) (rotate p Y)).obj m :=
  (evaluatePower p v).family (powerFamily p k)

variable {p}

theorem powerCochain_apply (v : NaturalFamily Y (cocycles (ZMod p) k)) {m : ℕ}
    (y : (power p Y).obj m) :
    powerCochain p v m y = powerFamily p k m fun i => v.val m (y i) := rfl

/-- **The power is a cocycle** of degree `p k` of the total complex. -/
theorem isCocycle_powerCochain (hk : Even k) (hk' : 0 < k)
    (v : NaturalFamily Y (cocycles (ZMod p) k)) :
    (funsComplex (ZMod p) (rotate p Y)).IsCocycle (p * k) (powerCochain p v) :=
  (evaluatePower p v).isCocycle (isCocycle_powerFamily hk hk')

/-- The power of the zero family. -/
theorem powerCochain_eq_zero {v : NaturalFamily Y (cocycles (ZMod p) k)}
    (hv : ∀ m y, v.val m y = 0) : powerCochain p v = 0 :=
  funext fun m => funext fun y => by
    rw [powerCochain_apply, funext fun i => hv m (y i)]
    exact MultilinearMap.map_zero _

end Power

/-! ### Cocycles of the wreath product -/

section Wreath

variable {G K : Type} [Group G] [Group K] {p : ℕ} {F : Type} [Field F]

attribute [local instance] baseAction factorAction

/-- **The homomorphism of wreath products** that is induced by a homomorphism of groups. -/
def wreathMap (p : ℕ) (ψ : K →* G) :
    K ≀ᵣ Multiplicative (ZMod p) →* G ≀ᵣ Multiplicative (ZMod p) where
  toFun g := ⟨fun i => ψ (g.left i), g.right⟩
  map_one' := RegularWreathProduct.ext (funext fun _ => ψ.map_one) rfl
  map_mul' _ _ := RegularWreathProduct.ext (funext fun _ => ψ.map_mul _ _) rfl

theorem wreathMap_comp_diagonalWreathHom (ψ : K →* G) :
    (wreathMap p ψ).comp (diagonalWreathHom K p) =
      (diagonalWreathHom G p).comp (ψ.prodMap (.id _)) := rfl

/-- **A cocycle `c` of the wreath product represents a cocycle `A`** of the total complex of the
power of `orbits G G`. -/
def Represents {n : ℕ} (A : ∀ m, (funsComplex F (rotate p (orbits G G))).obj m)
    (c : (orbits (G ≀ᵣ Multiplicative (ZMod p)) (G ≀ᵣ Multiplicative (ZMod p))).obj n → F) : Prop :=
  (funsComplex F (wreathAction G p)).IsCob n
    ((toPowerHom F G p).family A - Pi.single n ((funsPull F (toWreathOrbits G p)).app n c))

/-- **The restriction to the base group** of a class is given by the top component. -/
theorem Represents.base {n : ℕ} {A : ∀ m, (funsComplex F (rotate p (orbits G G))).obj m}
    {c : (orbits (G ≀ᵣ Multiplicative (ZMod p)) (G ≀ᵣ Multiplicative (ZMod p))).obj n → F}
    (h : Represents A c) (hA : A n = 0) :
    (funsPull F (orbitsMap (baseHom G p) (baseHom G p) (map_mul _))).app n c ∈
      (funs F (orbits (Multiplicative (ZMod p) → G) (Multiplicative (ZMod p) → G))).cob n := by
  let j : SimplicialSet.Hom (orbits (Multiplicative (ZMod p) → G) (Multiplicative (ZMod p) → G))
      (orbits (Multiplicative (ZMod p) → G) (G ≀ᵣ Multiplicative (ZMod p))) :=
    orbitsMap (.id _) (baseHom G p) (map_mul (baseHom G p))
  have h₁ := (funsPull F j).app_mem_cob ((mem_cob_ofAction _).1 h.apply_top)
  rw [Pi.sub_apply, Pi.single_eq_same, CyclicComplex.Hom.family, hA, map_zero, zero_sub,
    map_neg] at h₁
  refine (congrArg (· ∈ _) (funext fun x => ?_)).mp (Submodule.neg_mem _ h₁)
  obtain ⟨s, rfl⟩ := Quotient.exists_rep x
  exact neg_neg _

/-- **Naturality**: the pullback along the map of wreath products represents the pullback of the
cocycle. -/
theorem Represents.comap {n : ℕ} {A : ∀ m, (funsComplex F (rotate p (orbits G G))).obj m}
    {c : (orbits (G ≀ᵣ Multiplicative (ZMod p)) (G ≀ᵣ Multiplicative (ZMod p))).obj n → F}
    (h : Represents A c) (ψ : K →* G) :
    Represents (F := F) (fun m y => A m fun i => (orbitsMap ψ ψ (map_mul ψ)).app m (y i))
      ((funsPull F (orbitsMap (wreathMap p ψ) (wreathMap p ψ) (map_mul _))).app n c) := by
  let D : CyclicComplex.Hom (funsComplex F (wreathAction G p)) (funsComplex F (wreathAction K p)) :=
    funsHom F (orbitsMap (ψ.compLeft _) (wreathMap p ψ) fun g x =>
      (wreathMap p ψ).map_mul (baseHom K p g) x) fun x => by
        obtain ⟨s, rfl⟩ := Quotient.exists_rep x
        refine congrArg (Quotient.mk _) (funext fun k => ?_)
        refine ((wreathMap p ψ).map_mul _ _).trans (congrArg (· * _) ?_)
        exact RegularWreathProduct.ext (funext fun _ => ψ.map_one) rfl
  have h₁ := D.isCob h
  rw [CyclicComplex.Hom.family_sub, CyclicComplex.Hom.family_single] at h₁
  refine (congrArg (CyclicComplex.IsCob _ n) (congrArg₂ (· - ·) ?_ (congrArg _ ?_))).mp h₁
  · refine funext fun m => funext fun x => ?_
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    rfl
  · refine funext fun x => ?_
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    rfl

variable [Fact p.Prime]

theorem exists_eq_op_wreathAction (j m : ℕ) (x : (funsComplex F (wreathAction G p)).obj m)
    (hx : (funsComplex F (wreathAction G p)).op (j + 1) m x = 0) :
    ∃ y, x = (funsComplex F (wreathAction G p)).op j m y := by
  obtain ⟨y, -, hy⟩ := exists_eq_op_of_vanishing (wreathAction G p) j m x
    (fun y hy => absurd hy (wreathAction_free y)) hx
  exact ⟨y, hy⟩

/-- **Every cocycle of the total complex of the power is represented** by a cocycle of the wreath
product. -/
theorem exists_wreath_cocycle {n : ℕ} {A : ∀ m, (funsComplex F (rotate p (orbits G G))).obj m}
    (hA : (funsComplex F (rotate p (orbits G G))).IsCocycle n A) :
    ∃ c, (funs F (orbits (G ≀ᵣ Multiplicative (ZMod p)) (G ≀ᵣ Multiplicative (ZMod p)))).d n c =
      0 ∧ Represents A c := by
  obtain ⟨a, -, hd, hT, h⟩ := CyclicComplex.exists_isCob_sub_single
    (M := funsComplex F (wreathAction G p)) (fun _ => ⊤) (fun _ _ _ => trivial)
    (fun j m x _ hx => (exists_eq_op_wreathAction j m x hx).imp fun _ hy => ⟨trivial, hy⟩)
    ((toPowerHom F G p).isCocycle hA) fun _ => trivial
  rw [CyclicComplex.op_one] at hT
  obtain ⟨c, rfl⟩ := exists_eq_pull_of_invariant fun x => sub_eq_zero.1 (congrFun hT x)
  refine ⟨c, funext fun x => ?_, h⟩
  obtain ⟨x, rfl⟩ := toWreathOrbits_surjective (n + 1) x
  exact congrFun (((funsPull F (toWreathOrbits G p)).app_d c).trans hd) x

/-- **Coboundaries**: a cocycle of the wreath product is a coboundary if and only if the cocycle
that it represents is a coboundary. -/
theorem Represents.mem_cob_iff {n : ℕ} {A : ∀ m, (funsComplex F (rotate p (orbits G G))).obj m}
    (hA : (funsComplex F (rotate p (orbits G G))).IsCocycle n A)
    {c : (orbits (G ≀ᵣ Multiplicative (ZMod p)) (G ≀ᵣ Multiplicative (ZMod p))).obj n → F}
    (h : Represents A c) :
    c ∈ (funs F (orbits (G ≀ᵣ Multiplicative (ZMod p)) (G ≀ᵣ Multiplicative (ZMod p)))).cob n ↔
      (funsComplex F (rotate p (orbits G G))).IsCob n A := by
  let M := funsComplex F (wreathAction G p)
  constructor
  · intro hc
    refine isQuasiIso_toPowerHom.isCob_of_family hA (h.of_sub ?_)
    cases n with
    | zero =>
      rw [(CosimplicialModule.mem_cob_zero _).1 hc, map_zero]
      exact (congrArg _ (Pi.single_zero 0)).mpr (CyclicComplex.isCob_zero 0)
    | succ n =>
      obtain ⟨b, rfl⟩ := (CosimplicialModule.mem_cob_succ _).1 hc
      rw [CosimplicialModule.Hom.app_d]
      refine CyclicComplex.isCob_single_d (M := M) ?_
      rw [CyclicComplex.op_one]
      exact funext fun x => sub_eq_zero.2 (congrArg b (toWreathOrbits_act 1 x))
  · intro hc
    have hcob : M.IsCob n (Pi.single n ((funsPull F (toWreathOrbits G p)).app n c)) := by
      have h₁ := ((toPowerHom F G p).isCob hc).sub h
      rwa [sub_sub_cancel] at h₁
    cases n with
    | zero =>
      have h := CyclicComplex.mem_cob_zero.1 hcob.apply_top
      rw [Pi.single_eq_same] at h
      refine (CosimplicialModule.mem_cob_zero _).2 (funext fun x => ?_)
      obtain ⟨x, rfl⟩ := toWreathOrbits_surjective 0 x
      exact congrFun h x
    | succ n =>
      obtain ⟨b, hb, hd⟩ := CyclicComplex.exists_invariant_of_isCob_single (M := M)
        exists_eq_op_wreathAction hcob
      rw [CyclicComplex.op_one] at hb
      obtain ⟨b', rfl⟩ := exists_eq_pull_of_invariant fun x => sub_eq_zero.1 (congrFun hb x)
      refine (CosimplicialModule.mem_cob_succ _).2 ⟨b', funext fun x => ?_⟩
      obtain ⟨x, rfl⟩ := toWreathOrbits_surjective (n + 1) x
      exact congrFun (((funsPull F (toWreathOrbits G p)).app_d b').trans hd) x

/-- **Coboundaries on the diagonal**: in characteristic `p` the components of a coboundary of the
total complex of the power are coboundaries on the diagonal. -/
theorem diagonal_mem_cob [CharP F p] {Y : SimplicialSet} {n : ℕ}
    {A : ∀ m, (funsComplex F (rotate p Y)).obj m} (h : (funsComplex F (rotate p Y)).IsCob n A)
    (m : ℕ) : (fun y => A m fun _ => y) ∈ (funs F Y).cob m := by
  obtain ⟨B, -, hB⟩ := (diagonalHom F p Y).isCob h
  have hop : ∀ j m x, (funsComplex F (SimplicialSet.Action.trivial p Y)).op j m x = 0 := by
    intro j m x
    by_cases hj : Even j
    · rw [CyclicComplex.op_of_even hj, norm_ofAction]
      refine (sum_const (s := univ) (b := x)).trans ?_
      rw [card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]
    · rw [CyclicComplex.op_of_not_even hj]
      exact sub_self _
  refine (congrArg (· ∈ (funs F Y).cob m) (congrFun hB m)).mpr ?_
  cases m with
  | zero => exact (CosimplicialModule.mem_cob_zero _).2 (hop _ _ _)
  | succ m =>
    refine (CosimplicialModule.mem_cob_succ _).2 ⟨B m, ?_⟩
    change _ = (funs F Y).d m (B m) + (funsComplex F _).op _ (m + 1) (B (m + 1))
    rw [hop, add_zero]

end Wreath

/-! ### The class of a character -/

section Character

variable {G K : Type} [Group G] [Group K] {p : ℕ} [hp : Fact p.Prime]

/-- **The Bockstein image of a character** `a : G → ℤ/p`: the carry cocycle of the values of `a` as
a natural family of cocycles of degree `2`. -/
def characterFamily (a : G →* Multiplicative (ZMod p)) :
    NaturalFamily (orbits G G) (cocycles (ZMod p) (1 * 2)) where
  val m x := Quotient.liftOn x (fun s => (carryPower (ZMod p) p 1).val m fun i => (a (s i)).toAdd)
    fun s t ⟨g, e⟩ => by
      rw [← (carryPower (ZMod p) p 1).invariant m (fun i => (a (t i)).toAdd) (a g).toAdd]
      refine congrArg _ (funext fun i => ?_)
      rw [← e]
      exact (congrArg Multiplicative.toAdd (a.map_mul g (t i))).trans (add_comm _ _)
  naturality {m n} f x := by
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    exact (carryPower (ZMod p) p 1).naturality f fun i => (a (s i)).toAdd

theorem characterFamily_orbitMk (a : G →* Multiplicative (ZMod p)) {m : ℕ}
    (s : Fin (m + 1) → G) : (characterFamily a).val m (orbitMk s) =
      (carryPower (ZMod p) p 1).val m fun i => (a (s i)).toAdd := rfl

/-- The family of a character is zero where the character is trivial. -/
theorem characterFamily_eq_zero {a : G →* Multiplicative (ZMod p)} {ψ : K →* G}
    (h : ∀ k, a (ψ k) = 1) (m : ℕ) (x : (orbits K K).obj m) :
    (characterFamily a).val m ((orbitsMap ψ ψ (map_mul ψ)).app m x) = 0 := by
  obtain ⟨s, rfl⟩ := Quotient.exists_rep x
  have e : (characterFamily a).val m ((orbitsMap ψ ψ (map_mul ψ)).app m (orbitMk s)) =
      (carryPower (ZMod p) p 1).val m fun _ => 0 :=
    (characterFamily_orbitMk a (ψ ∘ s)).trans
      (congrArg _ (funext fun i => congrArg Multiplicative.toAdd (h (s i))))
  refine e.trans (Subtype.ext (funext fun μ => ?_))
  change ∏ _i ∈ range 1, carry (ZMod p) 0 0 0 = 0
  rw [prod_range_one]
  refine ite_eq_right ?_
  rw [sub_self, ZMod.val_zero, add_zero, Nat.not_le]
  exact hp.out.pos

/-- **The power of the Bockstein image** of a character with a section is not a coboundary of the
total complex, in any degree. -/
theorem not_isCob_powerCochain {a : G →* Multiplicative (ZMod p)}
    {s : Multiplicative (ZMod p) →* G} (hs : ∀ i, a (s i) = i) (n : ℕ) :
    ¬ (funsComplex (ZMod p) (rotate p (orbits G G))).IsCob n
      (powerCochain p (characterFamily a)) := by
  intro h
  obtain ⟨N, hN⟩ : ∃ N, p * (1 * 2) = N + 1 :=
    ⟨p * (1 * 2) - 1, by have := hp.out.pos; omega⟩
  have h₁ := diagonal_mem_cob h (p * (1 * 2))
  -- the value on the cycle of the cyclic group
  let w (m : ℕ) (t : Fin (m + 1) → ZMod p) : (orbits G G).obj m := orbitMk fun i => s (.ofAdd (t i))
  have h₂ : ∑ t : Fin p → ZMod p, powerCochain p (characterFamily a) (p * (1 * 2))
      (fun _ => w _ (cycleSimplex _ t)) = 1 := by
    refine Eq.trans ?_ (sum_isPowerOn (N := p) (p := p) (F := ZMod p) fun t => by
      have := IsPowerOn.cupPower (fun _ => isPowerOn_carryPower (F := ZMod p)
        (n := p * (1 * 2)) t 1) p
      rwa [mul_one] at this)
    refine sum_congr rfl fun t _ => ?_
    rw [powerCochain_apply, (isPowerFamily (p := p) (k := 1 * 2) (by decide)).top,
      topOperation_apply]
    refine congrArg (fun c : (cocycles (ZMod p) (1 * 2)).obj (p * (1 * 2)) =>
      cupPower (1 * 2) p (fun _ => c.1) OrderHom.id) ?_
    refine (characterFamily_orbitMk a _).trans (congrArg _ (funext fun i => ?_))
    exact congrArg Multiplicative.toAdd (hs _)
  generalize powerCochain p (characterFamily a) = A at h₁ h₂
  have key : ∀ q, q = N + 1 → (fun y => A q fun _ => y) ∈ (funs (ZMod p) (orbits G G)).cob q →
      ∑ t : Fin p → ZMod p, A q (fun _ => w _ (cycleSimplex _ t)) = 0 := by
    rintro _ rfl h₃
    obtain ⟨η, hη⟩ := (CosimplicialModule.mem_cob_succ _).1 h₃
    refine Eq.trans (sum_congr rfl fun t _ => ?_) (sum_cycle_faces (p := p) (N := p)
      (ZMod.natCast_self p) (by omega) (fun t => η (w N t)) fun t b => ?_)
    · refine (congrFun hη _).symm.trans ((orbits_d_apply η _).trans ?_)
      rfl
    · refine congrArg η (orbitMk_eq (s (.ofAdd b)) fun k => ?_)
      rw [smul_eq_mul, ← map_mul, ← ofAdd_add, add_comm]
  exact one_ne_zero (h₂.symm.trans (key _ hN h₁))

/-- **A class of the wreath product that is not seen by the base group and by the subgroups on which
a character is trivial.** Let `a : G → ℤ/p` be a homomorphism with a section. There is a nonzero
class of `H^{2p+2}(G ≀ ℤ/p; 𝔽_p)` that restricts to zero on the base group `Gᵖ` and on `K × ℤ/p` for
every homomorphism `ψ : K → G` such that `a` is trivial on the image of `ψ`. -/
theorem exists_ne_zero_of_character (a : G →* Multiplicative (ZMod p))
    (s : Multiplicative (ZMod p) →* G) (hs : ∀ i, a (s i) = i) :
    ∃ x : groupCohomology
        (Rep.trivial (ZMod p) (G ≀ᵣ Multiplicative (ZMod p)) (ZMod p)) (2 * p + 2),
      x ≠ 0 ∧ trivialRes (ZMod p) (baseHom G p) _ x = 0 ∧
        ∀ {K : Type} [Group K] (ψ : K →* G), (∀ k, a (ψ k) = 1) →
          trivialRes (ZMod p) ((diagonalWreathHom G p).comp (ψ.prodMap (.id _))) _ x = 0 := by
  have hA := (isCocycle_powerCochain (p := p) (by decide) (by decide) (characterFamily a)).add_two
  rw [show p * (1 * 2) + 2 = 2 * p + 2 by ring] at hA
  obtain ⟨c, hc, h⟩ := exists_wreath_cocycle hA
  obtain ⟨x, hx, hres⟩ := exists_class hc
  refine ⟨x, fun h₀ => ?_, ?_, fun {K} _ ψ hψ => ?_⟩
  · exact not_isCob_powerCochain hs _ ((h.mem_cob_iff hA).1 (hx.1 h₀))
  · refine (hres _).2 (h.base ?_)
    rw [powerCochain, CyclicComplex.Hom.family,
      (isPowerFamily (p := p) (k := 1 * 2) (by decide)).above _ (by omega), map_zero]
  · rw [← wreathMap_comp_diagonalWreathHom, trivialRes_comp, (hres _).2, map_zero]
    have h₁ := h.comap ψ
    have h₀ : (fun m y => powerCochain p (characterFamily a) m fun i =>
        (orbitsMap ψ ψ (map_mul ψ)).app m (y i)) =
          (0 : ∀ m, (funsComplex (ZMod p) (rotate p (orbits K K))).obj m) :=
      powerCochain_eq_zero (v := (characterFamily a).pull (orbitsMap ψ ψ (map_mul ψ)))
        (characterFamily_eq_zero hψ)
    rw [h₀] at h₁
    refine (h₁.mem_cob_iff ?_).2 (CyclicComplex.isCob_zero _)
    exact (CyclicComplex.isCob_zero _).isCocycle

end Character

end TopComb.WreathPower
