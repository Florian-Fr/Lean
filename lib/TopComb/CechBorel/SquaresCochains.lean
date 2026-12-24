module

public import TopComb.Cohomology.SteenrodSquares.CochainSquares
public import TopComb.Cohomology.SteenrodSquares.Cartan
public import TopComb.CechBorel.Module

@[expose] public section

/-!
# Mod-two equivariant tuple cochains as cochains of a simplicial set

The equivariant tuple cochains of a pair `(K, L)` with trivial coefficients `ℤ₂` are cochains on the
simplicial set of vertex tuples of `K`. The products `∪ᵢ` of `Cohomology/Steenrod` and the
cochains in the Cartan formula depend only on the restriction of their arguments to one simplex.
So they take invariant cochains to invariant cochains, and cochains that vanish on `L₁`, `L₂` to
cochains that vanish on every `L₃` contained in the union of `L₁` and `L₂`.

* `CechBorel.invariantCochains`: the families of cochains, in all degrees, that are invariant and
  vanish on `L`; `CechBorel.cupWith_mem`, `CechBorel.cartanHtpy_mem`, `CechBorel.cobd_mem`.
* `CechBorel.fam`: a cochain of one degree as a family.
* `CechBorel.famClass`: the class of the component of degree `n` of a cocycle;
  `CechBorel.famClass_cobd`, `CechBorel.famClass_fam`, `CechBorel.famClass_cup`.
-/

noncomputable section

open CategoryTheory Finset TopComb.Smith Simplicial Opposite

namespace TopComb.CechBorel

universe u

variable {W : Type u} {G : Type} [Group G] [MulAction G W]
  {K L L₁ L₂ L₃ : PreAbstractSimplicialComplex W}

/-- The coefficients `ℤ₂` with the trivial action of `G`. -/
abbrev twoCoeff (G : Type) [Group G] : Representation (ZMod 2) G (fieldCoeff.{0, u} (ZMod 2)) :=
  trivialCoeff G (fieldCoeff.{0, u} (ZMod 2))

variable (K L G) in
/-- **Invariant families of cochains** on the tuples of `K` that vanish on the tuples of `L`. -/
def invariantCochains : Submodule (ZMod 2) (Steenrod.Cochains (tupleSet K)) where
  carrier := {a | (∀ (n : ℕ) (g : G) (x y : Tuple K n), y.1 = g • x.1 → a n y = a n x) ∧
    ∀ (n : ℕ) (x : Tuple K n), Spans L x.1 → a n x = 0}
  add_mem' {a b} ha hb := ⟨fun n g x y h => by
    change a n y + b n y = a n x + b n x
    rw [ha.1 n g x y h, hb.1 n g x y h], fun n x hx => by
    change a n x + b n x = 0
    rw [ha.2 n x hx, hb.2 n x hx, add_zero]⟩
  zero_mem' := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' r a ha := ⟨fun n g x y h => by
    change r • a n y = r • a n x
    rw [ha.1 n g x y h], fun n x hx => by
    change r • a n x = 0
    rw [ha.2 n x hx, smul_zero]⟩

/-- The restrictions of an invariant family to a simplex and to its translate agree. -/
theorem ev_smul {a : Steenrod.Cochains (tupleSet K)} (ha : a ∈ invariantCochains G K L) {n : ℕ}
    (g : G) {x y : Tuple K n} (h : y.1 = g • x.1) :
    Steenrod.ev (K := tupleSet K) y a = Steenrod.ev (K := tupleSet K) x a := by
  refine Steenrod.Ch.hom_ext fun p f => ?_
  refine (Steenrod.ev_ch (K := tupleSet K) y a f).trans
    (Eq.trans ?_ (Steenrod.ev_ch (K := tupleSet K) x a f).symm)
  exact ha.1 p g (x.comp f.toOrderHom) (y.comp f.toOrderHom) (congrArg (· ∘ f.toOrderHom) h)

/-- The restriction to a simplex of `L` vanishes. -/
theorem ev_eq_zero {a : Steenrod.Cochains (tupleSet K)} (ha : a ∈ invariantCochains G K L)
    {n : ℕ} {x : Tuple K n} (h : Spans L x.1) : Steenrod.ev (K := tupleSet K) x a = 0 := by
  refine Steenrod.Ch.hom_ext fun p f => ?_
  exact (Steenrod.ev_ch (K := tupleSet K) x a f).trans (ha.2 p (x.comp f.toOrderHom) (h.comp _))

theorem pr_smul {a b : Steenrod.Cochains (tupleSet K)} (ha : a ∈ invariantCochains G K L₁)
    (hb : b ∈ invariantCochains G K L₂) {n : ℕ} (g : G) {x y : Tuple K n} (h : y.1 = g • x.1) :
    Steenrod.pr (K := tupleSet K) y a b = Steenrod.pr (K := tupleSet K) x a b := by
  unfold Steenrod.pr
  rw [ev_smul ha g h, ev_smul hb g h]

theorem pr_eq_zero (hL : CupSpans L₁ L₂ L₃) {a b : Steenrod.Cochains (tupleSet K)}
    (ha : a ∈ invariantCochains G K L₁) (hb : b ∈ invariantCochains G K L₂) {n : ℕ}
    {x : Tuple K n} (h : Spans L₃ x.1) : Steenrod.pr (K := tupleSet K) x a b = 0 := by
  refine TensorProduct.ext' fun u v => (Steenrod.pr_tmul (K := tupleSet K) x a b u v).trans ?_
  rcases hL h with h | h
  · rw [ev_eq_zero ha h, LinearMap.zero_apply, zero_mul]
    rfl
  · rw [ev_eq_zero hb h, LinearMap.zero_apply, mul_zero]
    rfl

/-- **The products of invariant families** are invariant, and vanish on `L₃ ⊆ L₁ ∪ L₂`. -/
theorem cupWith_mem (x : ℕ → (n : ℕ) → Steenrod.PC n) (i : ℕ) (hL : CupSpans L₁ L₂ L₃)
    {a b : Steenrod.Cochains (tupleSet K)} (ha : a ∈ invariantCochains G K L₁)
    (hb : b ∈ invariantCochains G K L₂) :
    Steenrod.cupWith x i a b ∈ invariantCochains G K L₃ := by
  refine ⟨fun n g y z h => ?_, fun n y h => ?_⟩
  · exact LinearMap.congr_fun (pr_smul ha hb g h) _
  · exact LinearMap.congr_fun (pr_eq_zero hL ha hb h) _

/-- The products with a family that vanishes on `L`, from the left. -/
theorem cupSpans_left : CupSpans L L₂ L := fun h => Or.inl h

/-- The products with a family that vanishes on `L`, from the right. -/
theorem cupSpans_right : CupSpans L₁ L L := fun h => Or.inr h

/-- **The cochain of the Cartan formula** is invariant, and vanishes on `L₃ ⊆ L₁ ∪ L₂`. -/
theorem cartanHtpy_mem (x : ℕ → (n : ℕ) → Steenrod.PC n) (i : ℕ) (hL : CupSpans L₁ L₂ L₃)
    {a c : Steenrod.Cochains (tupleSet K)} (ha : a ∈ invariantCochains G K L₁)
    (hc : c ∈ invariantCochains G K L₂) :
    Steenrod.cartanHtpy x i a c ∈ invariantCochains G K L₃ := by
  refine ⟨fun n g y z h => ?_, fun n y h => ?_⟩
  · change Steenrod.pr4 (K := tupleSet K) z a a c c _ = Steenrod.pr4 (K := tupleSet K) y a a c c _
    unfold Steenrod.pr4
    rw [pr_smul ha ha g h, pr_smul hc hc g h]
  · rcases hL h with h | h
    · exact Steenrod.pr4_eq_zero_left (pr_eq_zero cupSpans_left ha ha h) _ _ _
    · exact Steenrod.pr4_eq_zero_right _ _ (pr_eq_zero cupSpans_left hc hc h) _

theorem cobd_succ_apply (a : Steenrod.Cochains (tupleSet K)) (n : ℕ) (x : Tuple K (n + 1)) :
    Steenrod.cobd a (n + 1) x = ∑ j : Fin (n + 2), a n (x.comp j.succAbove) :=
  rfl

/-- The coboundary of an invariant family. -/
theorem cobd_mem {a : Steenrod.Cochains (tupleSet K)} (ha : a ∈ invariantCochains G K L) :
    Steenrod.cobd a ∈ invariantCochains G K L := by
  refine ⟨fun n g x y h => ?_, fun n x h => ?_⟩
  · cases n with
    | zero => rfl
    | succ n =>
      rw [cobd_succ_apply, cobd_succ_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact ha.1 n g (x.comp j.succAbove) (y.comp j.succAbove) (congrArg (· ∘ j.succAbove) h)
  · cases n with
    | zero => rfl
    | succ n =>
      exact (cobd_succ_apply a n x).trans (Finset.sum_eq_zero fun j _ =>
        ha.2 n (x.comp j.succAbove) (h.comp _))

/-! ### Cochains of one degree -/

/-- **The component of degree `n`** of an invariant family. -/
def component (n : ℕ) : invariantCochains G K L →ₗ[ZMod 2] cochains K L (twoCoeff.{u} G) n where
  toFun a := ⟨fun w => ULift.up (a.1 n w), fun g x y h => congrArg ULift.up (a.2.1 n g x y h),
    fun x h => congrArg ULift.up (a.2.2 n x h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **A cochain of degree `n`** as a family of cochains. -/
def fam {n : ℕ} (c : cochains K L (twoCoeff.{u} G) n) : Steenrod.Cochains (tupleSet K) :=
  Pi.single n fun w : Tuple K n => (c.1 w).down

theorem fam_self {n : ℕ} (c : cochains K L (twoCoeff.{u} G) n) :
    fam c n = fun w : Tuple K n => (c.1 w).down :=
  Pi.single_eq_same _ _

theorem fam_ne {n : ℕ} (c : cochains K L (twoCoeff.{u} G) n) (m : ℕ) (h : m ≠ n) :
    fam c m = 0 :=
  Pi.single_eq_of_ne h _

theorem fam_mem {n : ℕ} (c : cochains K L (twoCoeff.{u} G) n) :
    fam c ∈ invariantCochains G K L := by
  refine ⟨fun m g x y h => ?_, fun m x h => ?_⟩
  · by_cases hm : m = n
    · subst hm
      rw [fam_self]
      exact congrArg ULift.down (c.2.1 g x y h)
    · rw [fam_ne c m hm]
      rfl
  · by_cases hm : m = n
    · subst hm
      rw [fam_self]
      exact congrArg ULift.down (c.2.2 x h)
    · rw [fam_ne c m hm]
      rfl

theorem fam_add {n : ℕ} (c d : cochains K L (twoCoeff.{u} G) n) : fam (c + d) = fam c + fam d :=
  Pi.single_add (f := fun p => (tupleSet K) _⦋p⦌ → ZMod 2) n (fun w : Tuple K n => (c.1 w).down)
    fun w : Tuple K n => (d.1 w).down

theorem fam_zero {n : ℕ} : fam (0 : cochains K L (twoCoeff.{u} G) n) = 0 :=
  Pi.single_zero n

/-- A family concentrated in the degree `n` is determined by its component. -/
theorem eq_fam {n : ℕ} (a : invariantCochains G K L) (h : ∀ m ≠ n, a.1 m = 0) :
    fam (component n a) = a.1 := by
  funext m
  by_cases hm : m = n
  · subst hm
    rw [fam_self]
    rfl
  · rw [fam_ne _ m hm, h m hm]

theorem component_fam {n : ℕ} (c : cochains K L (twoCoeff.{u} G) n) :
    component n ⟨fam c, fam_mem c⟩ = c := by
  refine Subtype.ext (funext fun w => ?_)
  exact congrArg ULift.up (congrFun (fam_self c) w)

/-- The coboundary of the component of degree `n`. -/
theorem coboundary_component (n : ℕ) (a : invariantCochains G K L) :
    coboundary K L (twoCoeff.{u} G) n (component n a) =
      component (n + 1) ⟨Steenrod.cobd a.1, cobd_mem a.2⟩ := by
  refine Subtype.ext (funext fun w => ULift.ext ?_)
  rw [coboundary_apply]
  have h : ∀ j : Fin (n + 2), (-1 : ZMod 2) ^ (j : ℕ) = 1 := fun j => by
    rw [Steenrod.neg_mod_two, one_pow]
  simp only [h, one_smul]
  exact map_sum (ULift.moduleEquiv (R := ZMod 2) (M := ZMod 2)).toLinearMap _ _

theorem cobd_fam {n : ℕ} (c : cochains K L (twoCoeff.{u} G) n) :
    Steenrod.cobd (fam c) = fam (coboundary K L (twoCoeff.{u} G) n c) := by
  have h := coboundary_component n ⟨fam c, fam_mem c⟩
  rw [component_fam] at h
  rw [h]
  refine (eq_fam ⟨_, cobd_mem (fam_mem c)⟩ fun m hm => ?_).symm
  cases m with
  | zero => rfl
  | succ m =>
    funext w
    refine (cobd_succ_apply (fam c) m w).trans ?_
    rw [fam_ne c m (by omega)]
    exact Finset.sum_const_zero

/-! ### Classes -/

variable (K L G) in
/-- **Invariant cocycles** in all degrees. -/
def invariantCocycles : Submodule (ZMod 2) (Steenrod.Cochains (tupleSet K)) :=
  invariantCochains G K L ⊓ LinearMap.ker (Steenrod.cobd (K := tupleSet K))

theorem mem_invariantCocycles {a : Steenrod.Cochains (tupleSet K)} :
    a ∈ invariantCocycles G K L ↔ a ∈ invariantCochains G K L ∧ Steenrod.cobd a = 0 :=
  Iff.rfl

/-- The component of degree `n` of an invariant cocycle. -/
def cocycleComponent (n : ℕ) :
    invariantCocycles G K L →ₗ[ZMod 2] cocycles K L (twoCoeff.{u} G) n where
  toFun a := ⟨component n ⟨a.1, a.2.1⟩, mem_cocycles.2 <| by
    rw [coboundary_component]
    refine Subtype.ext (funext fun w => congrArg ULift.up ?_)
    exact congrFun (congrFun a.2.2 (n + 1)) w⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The class of the component of degree `n`** of an invariant cocycle. -/
def famClass (n : ℕ) :
    invariantCocycles G K L →ₗ[ZMod 2] tupleCohomology K L (twoCoeff.{u} G) n :=
  cocycleClass K L (twoCoeff.{u} G) n ∘ₗ cocycleComponent n

theorem famClass_apply (n : ℕ) (a : invariantCocycles G K L) :
    famClass n a = cocycleClass K L (twoCoeff.{u} G) n (cocycleComponent n a) :=
  rfl

/-- The family of a cocycle. -/
def famCocycle {n : ℕ} (c : cocycles K L (twoCoeff.{u} G) n) : invariantCocycles G K L :=
  ⟨fam c.1, fam_mem c.1, by
    change Steenrod.cobd (fam c.1) = 0
    rw [cobd_fam, mem_cocycles.1 c.2, fam_zero]⟩

theorem famClass_famCocycle {n : ℕ} (c : cocycles K L (twoCoeff.{u} G) n) :
    famClass n (famCocycle c) = cocycleClass K L (twoCoeff.{u} G) n c :=
  congrArg (cocycleClass K L (twoCoeff.{u} G) n) (Subtype.ext (component_fam c.1))

/-- Families with the same component of degree `n` have the same class. -/
theorem famClass_congr {n : ℕ} {a b : invariantCocycles G K L} (h : a.1 n = b.1 n) :
    famClass n a = famClass n b :=
  congrArg (cocycleClass K L (twoCoeff.{u} G) n)
    (Subtype.ext (Subtype.ext (funext fun w => congrArg ULift.up (congrFun h w))))

theorem famClass_eq_zero {n : ℕ} {a : invariantCocycles G K L} (h : a.1 n = 0) :
    famClass n a = 0 :=
  (famClass_congr (b := 0) h).trans (map_zero _)

/-- **The class of a coboundary vanishes.** -/
theorem famClass_cobd {n : ℕ} {a : invariantCocycles G K L}
    {b : Steenrod.Cochains (tupleSet K)} (hb : b ∈ invariantCochains G K L)
    (h : a.1 = Steenrod.cobd b) : famClass n a = 0 := by
  cases n with
  | zero => exact famClass_eq_zero (congrFun h 0)
  | succ n =>
    rw [famClass_apply, cocycleClass_succ_eq_zero_iff]
    refine ⟨component n ⟨b, hb⟩, ?_⟩
    rw [coboundary_component]
    exact Subtype.ext (funext fun w => congrArg ULift.up (congrFun (congrFun h (n + 1)) w).symm)

/-- Cocycles whose sum is a coboundary have the same class. -/
theorem famClass_eq_of_add {n : ℕ} {a b : invariantCocycles G K L}
    {c : Steenrod.Cochains (tupleSet K)} (hc : c ∈ invariantCochains G K L)
    (h : a.1 + b.1 = Steenrod.cobd c) : famClass n a = famClass n b := by
  have e : famClass n (a + b) = 0 := famClass_cobd hc h
  rw [map_add, add_eq_zero_iff_eq_neg] at e
  rw [e, ← neg_one_smul (ZMod 2), Steenrod.neg_mod_two, one_smul]

/-! ### Products -/

/-- The product of invariant cocycles. -/
def famCup (hL : CupSpans L₁ L₂ L₃) (a : invariantCocycles G K L₁) (b : invariantCocycles G K L₂) :
    invariantCocycles G K L₃ :=
  ⟨Steenrod.cup 0 a.1 b.1, cupWith_mem _ 0 hL a.2.1 b.2.1, by
    change Steenrod.cobd (Steenrod.cup 0 a.1 b.1) = 0
    rw [Steenrod.cobd_cup_zero, show Steenrod.cobd a.1 = 0 from a.2.2,
      show Steenrod.cobd b.1 = 0 from b.2.2, Steenrod.cup_zero_left, Steenrod.cup_zero_right,
      add_zero]⟩

/-- **The class of the product** of cocycles of degrees `p` and `q`. -/
theorem famClass_cup (hL : CupSpans L₁ L₂ L₃) {p q n : ℕ} (h : p + q = n)
    (a : invariantCocycles G K L₁) (b : invariantCocycles G K L₂) (ha : ∀ m ≠ p, a.1 m = 0) :
    famClass n (famCup hL a b) =
      tupleCohomologyCup (scalarPairing (twoCoeff.{u} G)) hL h (famClass p a) (famClass q b) := by
  subst h
  rw [famClass_apply, famClass_apply, famClass_apply, tupleCohomologyCup_cocycleClass]
  refine congrArg (cocycleClass K L₃ (twoCoeff.{u} G) (p + q)) (Subtype.ext
    (Subtype.ext (funext fun w => ULift.ext ?_)))
  refine (Steenrod.cup_zero_apply_of_degree (K := tupleSet K) ha w).trans ?_
  have e₁ : Tuple.comp w (Steenrod.front (p + q) p).toOrderHom = w.comp (frontPos rfl) :=
    Subtype.ext (funext fun (i : Fin (p + 1)) => congrArg w.1 (Fin.ext (by
      rw [Steenrod.front_apply]
      exact Nat.min_eq_left (by have := i.2; omega))))
  have e₂ : Tuple.comp w (Steenrod.back (p + q) q).toOrderHom = w.comp (backPos rfl) :=
    Subtype.ext (funext fun (i : Fin (q + 1)) => congrArg w.1 (Fin.ext (by
      rw [Steenrod.back_apply]
      have := i.2
      change min ((i : ℕ) + (p + q - q)) (p + q) = p + i
      omega)))
  exact congrArg₂ (fun s t => a.1 p s * b.1 q t) e₁ e₂

end TopComb.CechBorel
