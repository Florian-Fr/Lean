module

public import TopComb.WreathPower.Periodicity

@[expose] public section

/-!
# Equivariant cohomology of cyclic powers

Let `Y` be a simplicial set with finitely many simplices in every degree, `p` a prime and `F` a
field of characteristic `p`. The cyclic group of order `p` rotates the factors of the power `Yᵖ`.

* `WreathPower.SimplicialSet`, `WreathPower.funs`: simplicial sets and their cochains.
* `WreathPower.isCob_of_diag`: **a class in the equivariant cohomology of `Yᵖ` is zero if its
  images in the cohomology of `Yᵖ` and in the equivariant cohomology of the diagonal are zero.**

The equivariant cohomology is the one of the total complex `WreathPower.CyclicComplex.total`. The
proof for `Y` of finite dimension uses that the cochains that vanish on the diagonal have no
equivariant cohomology in large degrees, and the injectivity of the periodicity
(`WreathPower.isCob_of_isCob_add_two`).
-/

noncomputable section

open Finset

namespace TopComb.WreathPower

open ReducedPower

/-! ### Simplicial sets -/

/-- **Simplicial sets**, with the maps of the cells `Fin (m + 1) →o Fin (n + 1)`. -/
structure SimplicialSet where
  /-- The simplices of dimension `m`. -/
  obj : ℕ → Type
  /-- The map of a cell. -/
  map : ∀ {m n : ℕ}, Cell m n → obj n → obj m
  map_id : ∀ {m : ℕ} (x : obj m), map OrderHom.id x = x
  map_comp : ∀ {l m n : ℕ} (f : Cell m n) (g : Cell l m) (x : obj n),
    map (f.comp g) x = map g (map f x)

namespace SimplicialSet

/-- **Natural maps** of simplicial sets. -/
structure Hom (X Y : SimplicialSet) where
  /-- The map in dimension `m`. -/
  app : ∀ m, X.obj m → Y.obj m
  naturality : ∀ {m n : ℕ} (f : Cell m n) (x : X.obj n), app m (X.map f x) = Y.map f (app n x)

/-- **An action of the cyclic group** `ZMod p` on a simplicial set. -/
structure Action (p : ℕ) (X : SimplicialSet) where
  /-- The action of an element. -/
  act : ZMod p → Hom X X
  act_zero : ∀ {m : ℕ} (x : X.obj m), (act 0).app m x = x
  act_add : ∀ (a b : ZMod p) {m : ℕ} (x : X.obj m),
    (act (a + b)).app m x = (act a).app m ((act b).app m x)

/-- The trivial action. -/
abbrev Action.trivial (p : ℕ) (X : SimplicialSet) : Action p X where
  act _ := ⟨fun _ x => x, fun _ _ => rfl⟩
  act_zero _ := rfl
  act_add _ _ _ _ := rfl

/-- **The power** `Yᵖ`. -/
abbrev power (p : ℕ) (Y : SimplicialSet) : SimplicialSet where
  obj m := ZMod p → Y.obj m
  map f y i := Y.map f (y i)
  map_id y := funext fun i => Y.map_id (y i)
  map_comp f g y := funext fun i => Y.map_comp f g (y i)

/-- **The rotation of the factors** of the power. -/
abbrev rotate (p : ℕ) (Y : SimplicialSet) : Action p (power p Y) where
  act a := ⟨fun _ y i => y (i + a), fun _ _ => rfl⟩
  act_zero y := funext fun i => congrArg y (add_zero i)
  act_add a b m y := funext fun i => congrArg y (by ring)

/-- The diagonal. -/
abbrev diagonal (p : ℕ) (Y : SimplicialSet) : Hom Y (power p Y) :=
  ⟨fun _ y _ => y, fun _ _ => rfl⟩

/-- **The skeleton** of dimension `L`. -/
abbrev skeleton (Y : SimplicialSet) (L : ℕ) : SimplicialSet where
  obj m := {y : Y.obj m // ∃ μ : Cell m L, ∃ z, Y.map μ z = y}
  map f y := ⟨Y.map f y.1, by
    obtain ⟨μ, z, h⟩ := y.2
    exact ⟨μ.comp f, z, by rw [Y.map_comp, h]⟩⟩
  map_id y := Subtype.ext (Y.map_id y.1)
  map_comp f g y := Subtype.ext (Y.map_comp f g y.1)

/-- The simplices of dimension at most `L` are in the skeleton. -/
theorem exists_map_eq (Y : SimplicialSet) {L m : ℕ} (h : m ≤ L) (y : Y.obj m) :
    ∃ μ : Cell m L, ∃ z, Y.map μ z = y := by
  let μ : Cell m L := ⟨fun x => ⟨x.1, by omega⟩, fun _ _ h => h⟩
  let ν : Cell L m := ⟨fun x => ⟨min x.1 m, by omega⟩, fun x y h => Fin.mk_le_mk.2
    (min_le_min_right _ h)⟩
  refine ⟨μ, Y.map ν y, ?_⟩
  rw [← Y.map_comp, show ν.comp μ = OrderHom.id from cell_ext fun x => ?_, Y.map_id]
  change min x.1 m = x.1
  omega

end SimplicialSet

open SimplicialSet

/-! ### Cochains and chains -/

section Cochains

variable (F : Type) [CommRing F] {X Y : SimplicialSet} {p : ℕ}

/-- **The cochains of a simplicial set.** -/
abbrev funs (Y : SimplicialSet) : CosimplicialModule F where
  obj m := Y.obj m → F
  map f := LinearMap.funLeft F F (Y.map f)
  map_id φ := funext fun y => congrArg φ (Y.map_id y)
  map_comp f g φ := funext fun y => congrArg φ (Y.map_comp f g y)

theorem funs_d_apply {m : ℕ} (φ : Y.obj m → F) (y : Y.obj (m + 1)) :
    (funs F Y).d m φ y = ∑ j ∈ range (m + 2), (-1 : F) ^ j * φ (Y.map (face m j) y) := by
  have h := congrFun (CosimplicialModule.d_apply (M := funs F Y) φ) y
  rw [Finset.sum_apply] at h
  exact h

/-- **The free simplicial module** on a simplicial set. -/
abbrev free (Y : SimplicialSet) : SimplicialModule F where
  obj m := Y.obj m →₀ F
  map f := Finsupp.lmapDomain F F (Y.map f)
  map_id x := by
    change Finsupp.mapDomain _ x = x
    rw [show Y.map OrderHom.id = id from funext Y.map_id, Finsupp.mapDomain_id]
  map_comp f g x := by
    change Finsupp.mapDomain _ x = Finsupp.mapDomain _ (Finsupp.mapDomain _ x)
    rw [← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · x) (funext (Y.map_comp f g))

variable {F}

theorem free_map_single {m n : ℕ} (f : Cell m n) (y : Y.obj n) (r : F) :
    (free F Y).map f (Finsupp.single y r) = Finsupp.single (Y.map f y) r :=
  Finsupp.mapDomain_single

variable (F)

/-- The pullback of cochains. -/
abbrev funsPull (s : SimplicialSet.Hom X Y) : CosimplicialModule.Hom (funs F Y) (funs F X) where
  app m := LinearMap.funLeft F F (s.app m)
  naturality f φ := funext fun x => congrArg φ (s.naturality f x).symm

/-- The action on the cochains. -/
abbrev funsAction (α : Action p Y) : CyclicAction p (funs F Y) where
  act a := funsPull F (α.act a)
  act_zero φ := funext fun y => congrArg φ (α.act_zero y)
  act_add a b m φ := funext fun y => congrArg φ (by rw [add_comm, α.act_add])

/-- **The complex of cochains** of a simplicial set with an action of the cyclic group. -/
abbrev funsComplex (α : Action p Y) : CyclicComplex F p := ofAction (funsAction F α)

/-- The pullback of cochains along an equivariant map. -/
abbrev funsHom {α : Action p X} {β : Action p Y} (s : SimplicialSet.Hom X Y)
    (h : ∀ {m : ℕ} (x : X.obj m), s.app m ((α.act 1).app m x) = (β.act 1).app m (s.app m x)) :
    CyclicComplex.Hom (funsComplex F β) (funsComplex F α) :=
  homOfAction (funsPull F s) fun φ => funext fun x => congrArg φ (h x).symm

/-- The restriction to the diagonal. -/
abbrev diagonalHom (p : ℕ) (Y : SimplicialSet) :
    CyclicComplex.Hom (funsComplex F (rotate p Y)) (funsComplex F (Action.trivial p Y)) :=
  funsHom F (diagonal p Y) fun _ => rfl

variable {F}

theorem norm_ofAction [NeZero p] {M : CosimplicialModule F} (R : CyclicAction p M) {m : ℕ}
    (x : M.obj m) : (ofAction R).norm m x = ∑ a, (R.act a).app m x := by
  rw [CyclicComplex.norm, LinearMap.sum_apply]
  refine sum_nbij' (fun a => (a : ZMod p)) (fun a => a.val) (fun _ _ => mem_univ _)
    (fun a _ => mem_range.2 (ZMod.val_lt _)) (fun a ha => ZMod.val_cast_of_lt (mem_range.1 ha))
    (fun a _ => ZMod.natCast_zmod_val _) fun a _ => rot_pow_ofAction R x a

end Cochains

/-! ### Cochains that vanish at the fixed points -/

section Fixed

variable {F : Type} [CommRing F] {Y : SimplicialSet} {p : ℕ} (α : Action p Y)

variable (F) in
/-- The cochains that vanish at the fixed simplices. -/
def vanishing (m : ℕ) : Submodule F (Y.obj m → F) where
  carrier := {φ | ∀ y, (α.act 1).app m y = y → φ y = 0}
  add_mem' {φ ψ} h h' y hy := by rw [Pi.add_apply, h y hy, h' y hy, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r φ h y hy := by rw [Pi.smul_apply, h y hy, smul_zero]

/-- **The periodic resolution of the cochains that vanish at the fixed simplices is exact.** -/
theorem exists_eq_op_of_vanishing [Fact p.Prime] (j m : ℕ) (φ : Y.obj m → F)
    (h : φ ∈ vanishing F α m) (hφ : (funsComplex F α).op (j + 1) m φ = 0) :
    ∃ ψ ∈ vanishing F α m, φ = (funsComplex F α).op j m ψ := by
  classical
  have h₀ : ∀ y, (α.act 0).app m y = y := α.act_zero
  have h₁ : ∀ a b y, (α.act (a + b)).app m y = (α.act a).app m ((α.act b).app m y) :=
    fun a b y => α.act_add a b y
  -- the value at the fixed simplices can be changed to zero
  have hfix : ∀ a y, (α.act 1).app m ((α.act a).app m y) = (α.act a).app m y ↔
      (α.act 1).app m y = y := by
    intro a y
    constructor
    · intro hy
      rw [← h₁, add_comm, h₁] at hy
      have := congrArg ((α.act (-a)).app m) hy
      rwa [← h₁, ← h₁, neg_add_cancel, zero_add, ← h₁, neg_add_cancel, h₀] at this
    · intro hy
      rw [← h₁, add_comm, h₁, hy]
  let mod : (Y.obj m → F) → Y.obj m → F := fun g y => if (α.act 1).app m y = y then 0 else g y
  have hmod : ∀ g, mod g ∈ vanishing F α m := fun g y hy => ite_eq_left hy
  have hmod' : ∀ g y, ¬ (α.act 1).app m y = y → ∀ a, mod g ((α.act a).app m y) =
      g ((α.act a).app m y) := fun g y hy a => ite_eq_right fun h => hy ((hfix a y).1 h)
  by_cases hj : Even j
  · have hj' : ¬ Even (j + 1) := by rwa [Nat.even_add_one, not_not]
    rw [CyclicComplex.op_of_not_even hj'] at hφ
    have hinv : ∀ y, φ ((α.act 1).app m y) = φ y := fun y => sub_eq_zero.1 (congrFun hφ y)
    have hinv' : ∀ a y, φ ((α.act a).app m y) = φ y := by
      have key : ∀ (i : ℕ) y, φ ((α.act (i : ZMod p)).app m y) = φ y := by
        intro i y
        induction i with
        | zero => rw [Nat.cast_zero, h₀]
        | succ i ih => rw [Nat.cast_succ, add_comm, h₁, hinv, ih]
      intro a y
      rw [← ZMod.natCast_zmod_val a, key]
    obtain ⟨g, hg⟩ := exists_eq_sum_act (act := fun a => (α.act a).app m) h₀ h₁ φ hinv' h
    refine ⟨mod g, hmod g, ?_⟩
    rw [CyclicComplex.op_of_even hj, norm_ofAction]
    funext y
    rw [Finset.sum_apply]
    change φ y = ∑ a, mod g ((α.act a).app m y)
    by_cases hy : (α.act 1).app m y = y
    · rw [h y hy, sum_eq_zero fun a _ => ite_eq_left ((hfix a y).2 hy)]
    · rw [hg]
      exact sum_congr rfl fun a _ => (hmod' g y hy a).symm
  · have hj' : Even (j + 1) := by rwa [Nat.even_add_one]
    rw [CyclicComplex.op_of_even hj', norm_ofAction] at hφ
    obtain ⟨g, hg⟩ := exists_eq_act_sub (act := fun a => (α.act a).app m) h₀ h₁ φ (fun y => by
      have := congrFun hφ y
      rwa [Finset.sum_apply] at this) h
    refine ⟨mod g, hmod g, ?_⟩
    rw [CyclicComplex.op_of_not_even hj]
    funext y
    change φ y = mod g ((α.act 1).app m y) - mod g y
    by_cases hy : (α.act 1).app m y = y
    · rw [h y hy, hy, sub_self]
    · have := hmod' g y hy 0
      rw [h₀] at this
      rw [hmod' g y hy, this, hg]

theorem d_mem_vanishing {m : ℕ} {φ : Y.obj m → F} (h : φ ∈ vanishing F α m) :
    (funs F Y).d m φ ∈ vanishing F α (m + 1) := by
  intro y hy
  rw [funs_d_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [h _ (by rw [(α.act 1).naturality, hy]), mul_zero]

end Fixed

/-! ### Vanishing in large degrees -/

section Quotient

variable {F : Type} [CommRing F]

/-- The quotient of a simplicial module by a family of submodules. -/
abbrev quotientModule (V : SimplicialModule F) (R : ∀ m, Submodule F (V.obj m))
    (hR : ∀ {m n : ℕ} (f : Cell m n), R n ≤ (R m).comap (V.map f)) : SimplicialModule F where
  obj m := V.obj m ⧸ R m
  map f := Submodule.mapQ _ _ (V.map f) (hR f)
  map_id x := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg _ (V.map_id x)
  map_comp f g x := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg _ (V.map_comp f g x)

variable (F) {Y : SimplicialSet} {p : ℕ} (α : Action p Y)

/-- The relations: the differences of a simplex and its image, and the fixed simplices. -/
def relations (m : ℕ) : Submodule F (Y.obj m →₀ F) :=
  Submodule.span F ({x | ∃ y, Finsupp.single ((α.act 1).app m y) 1 - Finsupp.single y 1 = x} ∪
    {x | ∃ y, (α.act 1).app m y = y ∧ Finsupp.single y 1 = x})

theorem relations_le {m n : ℕ} (f : Cell m n) :
    relations F α n ≤ (relations F α m).comap ((free F Y).map f) := by
  refine Submodule.span_le.2 ?_
  rintro _ (⟨y, rfl⟩ | ⟨y, hy, rfl⟩)
  · refine Submodule.mem_comap.2 ?_
    rw [map_sub, free_map_single, free_map_single, ← (α.act 1).naturality]
    exact Submodule.subset_span (.inl ⟨_, rfl⟩)
  · refine Submodule.mem_comap.2 ?_
    rw [free_map_single]
    exact Submodule.subset_span (.inr ⟨_, by rw [(α.act 1).naturality, hy], rfl⟩)

/-- The chains modulo the relations. -/
abbrev reducedChains : SimplicialModule F := quotientModule (free F Y) (relations F α)
  (relations_le F α)

/-- The linear forms on the reduced chains as cochains. -/
def reducedCochains :
    CosimplicialModule.Hom (hom (reducedChains F α) (CosimplicialModule.unit F)) (funs F Y) where
  app m :=
    { toFun := fun φ y => (φ : (reducedChains F α).obj m →ₗ[F] F)
        (Submodule.Quotient.mk (Finsupp.single y 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality f φ := funext fun y => congrArg (φ : (reducedChains F α).obj _ →ₗ[F] F)
    (congrArg Submodule.Quotient.mk (free_map_single f y 1))

variable {F α}

theorem reducedCochains_injective {m : ℕ}
    {φ : (hom (reducedChains F α) (CosimplicialModule.unit F)).obj m}
    (h : (reducedCochains F α).app m φ = 0) : φ = 0 :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun y => LinearMap.ext_ring (congrFun h y))

theorem reducedCochains_mem {m : ℕ}
    (φ : (hom (reducedChains F α) (CosimplicialModule.unit F)).obj m) :
    (reducedCochains F α).app m φ ∈ vanishing F α m ∧
      ∀ y, (reducedCochains F α).app m φ ((α.act 1).app m y) =
        (reducedCochains F α).app m φ y := by
  constructor
  · intro y hy
    refine (congrArg (φ : (reducedChains F α).obj m →ₗ[F] F)
      ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (.inr ⟨y, hy, rfl⟩)))).trans ?_
    exact map_zero _
  · intro y
    exact congrArg (φ : (reducedChains F α).obj m →ₗ[F] F)
      ((Submodule.Quotient.eq _).2 (Submodule.subset_span (.inl ⟨y, rfl⟩)))

theorem exists_reducedCochains {m : ℕ} {a : Y.obj m → F} (h : a ∈ vanishing F α m)
    (h' : ∀ y, a ((α.act 1).app m y) = a y) : ∃ φ, (reducedCochains F α).app m φ = a := by
  refine ⟨(relations F α m).liftQ (Finsupp.linearCombination F a) ?_, funext fun y => ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ (⟨y, rfl⟩ | ⟨y, hy, rfl⟩)
    · refine LinearMap.mem_ker.2 ?_
      rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, h', sub_self]
    · refine LinearMap.mem_ker.2 ?_
      rw [Finsupp.linearCombination_single, h y hy, smul_zero]
  · exact (Finsupp.linearCombination_single F 1 y).trans (one_smul F _)

end Quotient

section Large

variable {F : Type} [Field F] {Y : SimplicialSet} {p : ℕ} {α : Action p Y}

/-- **Vanishing in large degrees**: if the simplices of dimension `m > L` are degenerate, then an
invariant cocycle of degree `m > L` that vanishes at the fixed simplices is the coboundary of an
invariant cochain that vanishes at the fixed simplices. -/
theorem exists_d_eq_of_degenerate [∀ m, Finite (Y.obj m)] {L : ℕ}
    (hL : ∀ m, L ≤ m → ∀ y : Y.obj (m + 1), ∃ i ≤ m, ∃ z, Y.map (degen m i) z = y)
    {m : ℕ} (hm : L ≤ m) {a : Y.obj (m + 1) → F} (h : a ∈ vanishing F α (m + 1))
    (h' : ∀ y, a ((α.act 1).app (m + 1) y) = a y) (hd : (funs F Y).d (m + 1) a = 0) :
    ∃ b ∈ vanishing F α m, (∀ y, b ((α.act 1).app m y) = b y) ∧ (funs F Y).d m b = a := by
  have hdeg : ∀ m, L < m → degenerate (reducedChains F α) m = ⊤ := by
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction x using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
    | single y r =>
      obtain ⟨i, hi, z, rfl⟩ := hL m (by omega) y
      have := degen_mem_degenerate (V := reducedChains F α) hi
        (Submodule.Quotient.mk (Finsupp.single z r))
      refine (congrArg (· ∈ degenerate (reducedChains F α) (m + 1)) ?_).mp this
      exact congrArg Submodule.Quotient.mk (free_map_single (degen m i) z r)
  have : ∀ m, FiniteDimensional F ((reducedChains F α).obj m) := fun m =>
    inferInstanceAs (FiniteDimensional F ((Y.obj m →₀ F) ⧸ relations F α m))
  obtain ⟨φ, rfl⟩ := exists_reducedCochains h h'
  rw [← CosimplicialModule.Hom.app_d] at hd
  obtain ⟨ψ, rfl⟩ := (CosimplicialModule.mem_cob_succ _).1
    (exactAt_hom_unit_of_degenerate _ hdeg (by omega) φ (reducedCochains_injective hd))
  exact ⟨_, (reducedCochains_mem ψ).1, (reducedCochains_mem ψ).2,
    (CosimplicialModule.Hom.app_d _ ψ).symm⟩

/-- **The simplices of the power** of a simplicial set of dimension `L` are degenerate in the
dimensions beyond `p L`. -/
theorem exists_degen_power [NeZero p] {L : ℕ}
    (hY : ∀ m (y : Y.obj m), ∃ μ : Cell m L, ∃ z, Y.map μ z = y) {m : ℕ} (hm : p * L ≤ m)
    (y : (power p Y).obj (m + 1)) : ∃ i ≤ m, ∃ z, (power p Y).map (degen m i) z = y := by
  choose μ z hz using fun i => hY (m + 1) (y i)
  obtain ⟨j, hj, h⟩ : ∃ j, ∃ hj : j ≤ m, ∀ i, μ i ⟨j, by omega⟩ = μ i ⟨j + 1, by omega⟩ := by
    by_contra hc
    push Not at hc
    -- the sum of the vertices increases
    have key : ∀ j : ℕ, ∀ hj : j < m + 1 + 1, j ≤ ∑ i, (μ i ⟨j, hj⟩).1 := by
      intro j
      induction j with
      | zero => exact fun _ => Nat.zero_le _
      | succ j ih =>
        intro hj
        obtain ⟨i, hi⟩ := hc j (by omega)
        refine (ih (by omega)).trans_lt (sum_lt_sum (fun i _ => ?_) ⟨i, mem_univ _, ?_⟩)
        · exact (μ i).monotone' (Fin.mk_le_mk.2 (by omega))
        · exact lt_of_le_of_ne ((μ i).monotone' (Fin.mk_le_mk.2 (by omega)))
            fun h => hi (Fin.ext h)
    have h₁ := key (m + 1) (by omega)
    have h₂ : ∑ i, (μ i ⟨m + 1, by omega⟩).1 ≤ ∑ _i : ZMod p, L :=
      sum_le_sum fun i _ => by have := (μ i ⟨m + 1, by omega⟩).2; omega
    rw [sum_const, card_univ, ZMod.card, smul_eq_mul] at h₂
    omega
  refine ⟨j, hj, fun i => Y.map ((μ i).comp (face m j)) (z i), funext fun i => ?_⟩
  change Y.map _ (Y.map _ _) = _
  rw [← Y.map_comp, comp_face_comp_degen hj (h i), hz]

end Large

/-! ### Multilinear forms and cochains of the power -/

namespace CyclicComplex

variable {F : Type} [CommRing F] {p : ℕ} {M N : CyclicComplex F p}

/-- The inverse of a bijective map of complexes. -/
def Hom.symm (φ : Hom M N) (h : ∀ m, Function.Bijective (φ.app m)) : Hom N M where
  app m := (LinearEquiv.ofBijective (φ.app m) (h m)).symm.toLinearMap
  app_d {m} x := by
    refine (h (m + 1)).1 ?_
    rw [φ.app_d]
    exact (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (h (m + 1))) _).trans
      (congrArg _ (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (h m)) x).symm)
  app_rot {m} x := by
    refine (h m).1 ?_
    rw [φ.app_rot]
    exact (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (h m)) _).trans
      (congrArg _ (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (h m)) x).symm)

theorem Hom.app_symm (φ : Hom M N) (h : ∀ m, Function.Bijective (φ.app m)) {m : ℕ} (y : N.obj m) :
    φ.app m ((φ.symm h).app m y) = y :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (h m)) y

theorem Hom.family_symm (φ : Hom M N) (h : ∀ m, Function.Bijective (φ.app m))
    (A : ∀ m, N.obj m) : φ.family ((φ.symm h).family A) = A :=
  funext fun m => φ.app_symm h (A m)

end CyclicComplex

section Main

variable {F : Type} [Field F] {Y : SimplicialSet} {p : ℕ} [Fact p.Prime]

variable (F p Y) in
/-- A multilinear form on the chains as a cochain of the power. -/
def multiToFuns : CyclicComplex.Hom (multiComplex p (free F Y)) (funsComplex F (rotate p Y)) :=
  homOfAction
    { app := fun m =>
        { toFun := fun φ y => (φ : MultilinearMap (RingHom.id F) (fun _ : ZMod p => Y.obj m →₀ F) F)
            fun i => Finsupp.single (y i) 1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun f φ => funext fun y =>
        congrArg (φ : MultilinearMap (RingHom.id F) (fun _ : ZMod p => Y.obj _ →₀ F) F)
          (funext fun i => free_map_single f (y i) 1) }
    fun _ => rfl

theorem multiToFuns_bijective [∀ m, Finite (Y.obj m)] (m : ℕ) :
    Function.Bijective ((multiToFuns F Y p).app m) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun φ hφ => ?_
    refine Module.Basis.ext_multilinear (R := F)
      (fun _ : ZMod p => (Finsupp.basisSingleOne (R := F) (ι := Y.obj m))) fun v => ?_
    refine Eq.trans (congrArg _ (funext fun i => ?_)) (congrFun hφ v)
    exact congrFun (Finsupp.coe_basisSingleOne (R := F)) (v i)
  · intro a
    let _ : Fintype (Y.obj m) := Fintype.ofFinite _
    obtain ⟨ψ, hψ⟩ := exists_multilinear_of_basis (ι := ZMod p)
      (Finsupp.basisSingleOne (R := F) (ι := Y.obj m)) a
    refine ⟨ψ, funext fun v => (Eq.trans (congrArg ψ (funext fun i => ?_)) (hψ v))⟩
    exact (congrFun (Finsupp.coe_basisSingleOne (R := F)) (v i)).symm

variable [CharP F p]

/-- The periodicity for the cochains of the power. -/
theorem isCob_power_of_isCob_add_two [∀ m, Finite (Y.obj m)] {L : ℕ}
    (hY : ∀ m (y : Y.obj m), ∃ μ : Cell m L, ∃ z, Y.map μ z = y) {n : ℕ}
    {A : ∀ m, (funsComplex F (rotate p Y)).obj m} (hA : (funsComplex F (rotate p Y)).IsCocycle n A)
    (h₀ : A n ∈ (funsComplex F (rotate p Y)).cob n)
    (h₂ : (funsComplex F (rotate p Y)).IsCob (n + 2) A) :
    (funsComplex F (rotate p Y)).IsCob n A := by
  have hdeg : ∀ m, L < m → degenerate (free F Y) m = ⊤ := by
    intro m hm
    refine eq_top_iff.2 fun x _ => ?_
    induction x using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
    | single y r =>
      obtain ⟨μ, z, rfl⟩ := hY m y
      rw [← free_map_single]
      refine map_mem_degenerate (V := free F Y) (fun h => ?_) _
      have := Fintype.card_le_of_injective μ h
      rw [Fintype.card_fin, Fintype.card_fin] at this
      omega
  have : ∀ m, FiniteDimensional F ((free F Y).obj m) := fun m =>
    inferInstanceAs (FiniteDimensional F (Y.obj m →₀ F))
  let Φ := (multiToFuns F Y p).symm multiToFuns_bijective
  have h := isCob_of_isCob_add_two hdeg (Φ.isCocycle hA) (Φ.app_mem_cob h₀) (Φ.isCob h₂)
  have h' := (multiToFuns F Y p).isCob h
  rwa [CyclicComplex.Hom.family_symm] at h'

/-- **Detection by the diagonal**, for simplicial sets of finite dimension. -/
theorem isCob_of_diag_of_skeletal [∀ m, Finite (Y.obj m)] {L : ℕ}
    (hY : ∀ m (y : Y.obj m), ∃ μ : Cell m L, ∃ z, Y.map μ z = y) {n : ℕ}
    {A : ∀ m, (funsComplex F (rotate p Y)).obj m} (hA : (funsComplex F (rotate p Y)).IsCocycle n A)
    (h₀ : A n ∈ (funsComplex F (rotate p Y)).cob n)
    (h₁ : (funsComplex F (Action.trivial p Y)).IsCob n ((diagonalHom F p Y).family A)) :
    (funsComplex F (rotate p Y)).IsCob n A := by
  classical
  -- extend by zero to make the restriction to the diagonal zero
  obtain ⟨B, hB, hAB⟩ := h₁
  let B' : ∀ m, (funsComplex F (rotate p Y)).obj m := fun m y =>
    if (∀ i, y i = y 0) then B m (y 0) else 0
  have hB' : ∀ m, n ≤ m → B' m = 0 := fun m hm => funext fun y => by
    change ite _ _ _ = _
    rw [hB m hm]
    exact ite_self _
  have hBB' : (diagonalHom F p Y).family B' = B := funext fun m => funext fun y =>
    ite_eq_left fun _ => rfl
  have hC : (funsComplex F (rotate p Y)).IsCob n ((funsComplex F (rotate p Y)).total n B') :=
    CyclicComplex.isCob_total hB'
  refine CyclicComplex.IsCob.of_sub ?_ hC
  have hA₁ := hA.sub hC.isCocycle
  have h₀₁ : (A - (funsComplex F (rotate p Y)).total n B') n ∈ (funsComplex F (rotate p Y)).cob n :=
    Submodule.sub_mem _ h₀ hC.apply_top
  have hv : ∀ m, (A - (funsComplex F (rotate p Y)).total n B') m ∈ vanishing F (rotate p Y) m := by
    intro m y hy
    have hy' : ∀ i : ZMod p, y (i + 1) = y i := congrFun hy
    have key : ∀ i : ℕ, y (i : ZMod p) = y 0 := by
      intro i
      induction i with
      | zero => rw [Nat.cast_zero]
      | succ i ih => rw [Nat.cast_succ, hy', ih]
    have e : y = fun _ => y 0 := funext fun i => by rw [← ZMod.natCast_zmod_val i, key]
    have h : (diagonalHom F p Y).family (A - (funsComplex F (rotate p Y)).total n B') = 0 := by
      rw [CyclicComplex.Hom.family_sub, CyclicComplex.Hom.family_total, hBB', hAB, sub_self]
    rw [e]
    exact congrFun (congrFun h m) (y 0)
  generalize A - (funsComplex F (rotate p Y)).total n B' = C at hA₁ h₀₁ hv
  -- the cocycle in large degrees
  have hk : ∀ k, (funsComplex F (rotate p Y)).IsCocycle (n + 2 * k) C := by
    intro k
    induction k with
    | zero => exact hA₁
    | succ k ih => exact ih.add_two
  have hlarge : (funsComplex F (rotate p Y)).IsCob (n + 2 * (p * L + 1)) C := by
    obtain ⟨N, hN⟩ : ∃ N, n + 2 * (p * L + 1) = N + 1 := ⟨n + 2 * (p * L) + 1, by ring⟩
    have hk' := hk (p * L + 1)
    rw [hN] at hk' ⊢
    obtain ⟨a, ha, hda, hTa, h⟩ := CyclicComplex.exists_isCob_sub_single
      (M := funsComplex F (rotate p Y)) (fun m => vanishing F (rotate p Y) m)
      (fun m x hx => d_mem_vanishing _ hx) (fun j m x hx => exists_eq_op_of_vanishing _ j m x hx)
      hk' hv
    refine h.of_sub ?_
    have hinv : ∀ y, a (((rotate p Y).act 1).app (N + 1) y) = a y := fun y => by
      rw [CyclicComplex.op_one] at hTa
      exact sub_eq_zero.1 (congrFun hTa y)
    have : ∀ m, Finite ((power p Y).obj m) := fun m =>
      inferInstanceAs (Finite (ZMod p → Y.obj m))
    obtain ⟨b, -, hb, rfl⟩ := exists_d_eq_of_degenerate (α := rotate p Y) (L := p * L)
      (fun m hm y => exists_degen_power hY hm y) (m := N) (by omega) ha hinv hda
    refine CyclicComplex.isCob_single_d ?_
    rw [CyclicComplex.op_one]
    exact funext fun y => sub_eq_zero.2 (hb y)
  -- descend
  have hdesc : ∀ k, (funsComplex F (rotate p Y)).IsCob (n + 2 * k) C →
      (funsComplex F (rotate p Y)).IsCob n C := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
      refine fun h => ih (isCob_power_of_isCob_add_two hY (hk k) ?_ h)
      cases k with
      | zero => exact h₀₁
      | succ k =>
        rw [hA₁.eq_zero _ (by omega)]
        exact Submodule.zero_mem _
  exact hdesc _ hlarge

/-- **Detection by the diagonal.** Let `Y` be a simplicial set with finitely many simplices in every
dimension and `F` a field of characteristic `p`. A cocycle of the total complex of the cyclic power
`Yᵖ` is a coboundary if its top component is a coboundary and its restriction to the diagonal is a
coboundary. -/
theorem isCob_of_diag [∀ m, Finite (Y.obj m)] {n : ℕ}
    {A : ∀ m, (funsComplex F (rotate p Y)).obj m} (hA : (funsComplex F (rotate p Y)).IsCocycle n A)
    (h₀ : A n ∈ (funsComplex F (rotate p Y)).cob n)
    (h₁ : (funsComplex F (Action.trivial p Y)).IsCob n ((diagonalHom F p Y).family A)) :
    (funsComplex F (rotate p Y)).IsCob n A := by
  classical
  let Z := Y.skeleton n
  let ι : SimplicialSet.Hom (power p Z) (power p Y) := ⟨fun _ y i => (y i).1, fun _ _ => rfl⟩
  let ι' : SimplicialSet.Hom Z Y := ⟨fun _ y => y.1, fun _ _ => rfl⟩
  let Φ : CyclicComplex.Hom (funsComplex F (rotate p Y)) (funsComplex F (rotate p Z)) :=
    funsHom F ι fun _ => rfl
  let Φ' : CyclicComplex.Hom (funsComplex F (Action.trivial p Y))
    (funsComplex F (Action.trivial p Z)) := funsHom F ι' fun _ => rfl
  have : ∀ m, Finite (Z.obj m) := fun m => inferInstanceAs (Finite {y : Y.obj m // _})
  obtain ⟨B, hB, hAB⟩ := isCob_of_diag_of_skeletal (Y := Z) (L := n)
    (fun m y => by
      obtain ⟨μ, z, h⟩ := y.2
      exact ⟨μ, ⟨z, OrderHom.id, z, Y.map_id z⟩, Subtype.ext h⟩)
    (Φ.isCocycle hA) (Φ.app_mem_cob h₀) (Φ'.isCob h₁)
  let B' : ∀ m, (funsComplex F (rotate p Y)).obj m := fun m y =>
    if h : ∀ i, ∃ μ : Cell m n, ∃ z, Y.map μ z = y i then B m fun i => ⟨y i, h i⟩ else 0
  have hB' : ∀ m, n ≤ m → B' m = 0 := fun m hm => funext fun y => by
    change dite _ _ _ = _
    rw [hB m hm]
    exact dite_eq_ite.trans (ite_self _)
  have hBB' : Φ.family B' = B := funext fun m => funext fun y => dite_eq_left fun i => (y i).2
  refine ⟨B', hB', funext fun m => ?_⟩
  rcases Nat.lt_or_ge n m with hm | hm
  · rw [hA.eq_zero m hm, (CyclicComplex.isCob_total hB').apply_eq_zero hm]
  · funext y
    have h : Φ.family A = Φ.family ((funsComplex F (rotate p Y)).total n B') := by
      rw [CyclicComplex.Hom.family_total, hBB', hAB]
    exact congrFun (congrFun h m) fun i => ⟨y i, Y.exists_map_eq hm (y i)⟩

end Main

end TopComb.WreathPower
