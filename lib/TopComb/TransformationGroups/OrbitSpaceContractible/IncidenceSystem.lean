module

public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Module.Submodule.Ker

/-!
# Incidence systems and their orbit systems

The cellular chain complex of a CW complex is given by the sets of cells and by the integral
incidence numbers. An `IncidenceSystem` consists of sets of cells in the dimensions `n = 0, 1, …`
and of integral boundaries whose compositions vanish; it defines a chain complex of free modules
over every commutative ring. If a group acts on the cells, compatibly with the boundaries, then the
orbits of cells form an incidence system again: for a `G`-complex `X` it is the one of `X/G`
(T. tom Dieck, *Transformation Groups*, II.1).

* `IncidenceSystem`, `IncidenceSystem.d`, `IncidenceSystem.cycles`, `IncidenceSystem.IsExact`:
  the chain complex with coefficients in `R`, its cycles, and exactness in all degrees;
* `IncidenceSystem.IsExact.zmod`: an exact integral complex is exact with coefficients in `ℤ/m`;
* `IncidenceSystem.Hom`: maps of cells compatible with the boundaries;
* `IncidenceSystem.IsEquivariant`: a cellular action of a group, for which the cells in the
  boundary of a cell `e` are fixed by the elements fixing `e`;
* `IncidenceSystem.orbit`: the incidence system of the orbits.
-/

@[expose] public section

noncomputable section

open Finsupp MulAction

universe u

namespace TopComb

/-- An **incidence system**: a set of `n`-cells for every `n ≥ 0` and the integral boundaries of the
cells, with vanishing composition of consecutive boundaries. -/
structure IncidenceSystem where
  /-- The set of `n`-cells. -/
  cell : ℕ → Type u
  /-- The boundary of an `(n + 1)`-cell, an integral chain of `n`-cells. -/
  boundary : ∀ n, cell (n + 1) → (cell n →₀ ℤ)
  boundary_boundary : ∀ n (a : cell (n + 1 + 1)),
    linearCombination ℤ (boundary n) (boundary (n + 1) a) = 0

namespace IncidenceSystem

variable (S : IncidenceSystem.{u}) (R : Type*) [CommRing R]

/-- The integral chains as chains with coefficients in `R`. -/
def castChain (n : ℕ) : (S.cell n →₀ ℤ) →+ (S.cell n →₀ R) :=
  mapRange.addMonoidHom (Int.castAddHom R)

@[simp]
theorem castChain_single (n : ℕ) (a : S.cell n) (r : ℤ) :
    S.castChain R n (single a r) = single a (r : R) := by
  simp [castChain]

theorem castChain_apply (n : ℕ) (x : S.cell n →₀ ℤ) (a : S.cell n) :
    S.castChain R n x a = (x a : R) := rfl

theorem castChain_int (n : ℕ) (x : S.cell n →₀ ℤ) : S.castChain ℤ n x = x := by
  ext a; simp [castChain_apply]

theorem castChain_zsmul (n : ℕ) (r : ℤ) (x : S.cell n →₀ ℤ) :
    S.castChain R n (r • x) = (r : R) • S.castChain R n x := by
  ext a; simp [castChain_apply]

/-- The differential `R[cell (n + 1)] → R[cell n]`. -/
def d (n : ℕ) : (S.cell (n + 1) →₀ R) →ₗ[R] (S.cell n →₀ R) :=
  linearCombination R fun a => S.castChain R n (S.boundary n a)

variable {R}

@[simp]
theorem d_single (n : ℕ) (a : S.cell (n + 1)) (r : R) :
    S.d R n (single a r) = r • S.castChain R n (S.boundary n a) := by
  simp [d, linearCombination_single]

variable (R)

theorem d_castChain (n : ℕ) (x : S.cell (n + 1) →₀ ℤ) :
    S.d R n (S.castChain R (n + 1) x) = S.castChain R n (S.d ℤ n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single a r => rw [castChain_single, d_single, d_single, castChain_zsmul, castChain_int]

theorem d_boundary (n : ℕ) (a : S.cell (n + 1 + 1)) : S.d ℤ n (S.boundary (n + 1) a) = 0 := by
  refine Eq.trans ?_ (S.boundary_boundary n a)
  simp only [d, castChain_int]

@[simp]
theorem d_d (n : ℕ) (x : S.cell (n + 1 + 1) →₀ R) : S.d R n (S.d R (n + 1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single a r => rw [d_single, map_smul, d_castChain, d_boundary, map_zero, smul_zero]

/-- The cycles in degree `n`; all chains are cycles in degree `0`. -/
def cycles : ∀ n, Submodule R (S.cell n →₀ R)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (S.d R n)

variable {R}

theorem mem_cycles_succ {n : ℕ} {x : S.cell (n + 1) →₀ R} :
    x ∈ S.cycles R (n + 1) ↔ S.d R n x = 0 := Iff.rfl

theorem mem_cycles_zero (x : S.cell 0 →₀ R) : x ∈ S.cycles R 0 := Submodule.mem_top

theorem d_mem_cycles (n : ℕ) (x : S.cell (n + 1) →₀ R) : S.d R n x ∈ S.cycles R n := by
  cases n with
  | zero => exact S.mem_cycles_zero _
  | succ n => exact S.d_d R n x

variable (R)

/-- The chain complex with coefficients in `R` is **exact**: every cycle, in every degree `n ≥ 0`,
is a boundary. -/
def IsExact : Prop := ∀ n, ∀ x ∈ S.cycles R n, ∃ y, S.d R n y = x

/-- The incidence system has cells in only finitely many dimensions. -/
def IsBounded : Prop := ∃ m, ∀ n, m ≤ n → IsEmpty (S.cell n)

variable {S R}

/-- **Change of coefficients.** If the integral complex of an incidence system is exact, then the
complex with coefficients in `ℤ/m`, `m > 0`, is exact. -/
theorem IsExact.zmod (h : S.IsExact ℤ) (m : ℕ) [NeZero m] : S.IsExact (ZMod m) := by
  have hsurj : ∀ n (x : S.cell n →₀ ZMod m), ∃ y, S.castChain (ZMod m) n y = x := fun n x =>
    mapRange_surjective (Int.castAddHom (ZMod m)) (map_zero _) (ZMod.intCast_surjective) x
  have hker : ∀ n (x : S.cell n →₀ ℤ), S.castChain (ZMod m) n x = 0 → ∃ y, (m : ℤ) • y = x := by
    intro n x hx
    have hdvd : ∀ a, (m : ℤ) ∣ x a := fun a =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (DFunLike.congr_fun hx a)
    refine ⟨mapRange (· / (m : ℤ)) (Int.zero_ediv _) x, ?_⟩
    ext a
    simpa using Int.mul_ediv_cancel' (hdvd a)
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  intro n x hx
  obtain ⟨x, rfl⟩ := hsurj n x
  -- change the lift by a multiple of `m` to a cycle
  obtain ⟨z, hz, hzx⟩ : ∃ z ∈ S.cycles ℤ n, S.castChain (ZMod m) n z = S.castChain (ZMod m) n x := by
    cases n with
    | zero => exact ⟨x, S.mem_cycles_zero _, rfl⟩
    | succ n =>
      rw [mem_cycles_succ, d_castChain] at hx
      obtain ⟨y, hy⟩ := hker n _ hx
      obtain ⟨w, hw⟩ := h n y (by
        cases n with
        | zero => exact S.mem_cycles_zero _
        | succ n =>
          rw [mem_cycles_succ]
          have h1 := S.d_d ℤ n x
          rw [← hy, map_smul] at h1
          exact (smul_eq_zero.1 h1).resolve_left hm)
      refine ⟨x - (m : ℤ) • w, ?_, ?_⟩
      · rw [mem_cycles_succ, map_sub, map_smul, hw, hy, sub_self]
      · rw [map_sub, castChain_zsmul]
        simp
  obtain ⟨w, hw⟩ := h n z hz
  exact ⟨S.castChain _ _ w, by rw [d_castChain, hw, hzx]⟩

/-- **Divisibility of cycles.** If the complex with coefficients in `ℤ/m` is exact, then every
integral cycle is the sum of `m` times a cycle and a boundary. -/
theorem IsExact.exists_eq_smul_add {m : ℕ} [NeZero m] (h : S.IsExact (ZMod m)) {n : ℕ}
    {x : S.cell n →₀ ℤ} (hx : x ∈ S.cycles ℤ n) :
    ∃ z ∈ S.cycles ℤ n, ∃ y, x = (m : ℤ) • z + S.d ℤ n y := by
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  obtain ⟨y, hy⟩ := h n (S.castChain (ZMod m) n x) (by
    cases n with
    | zero => exact S.mem_cycles_zero _
    | succ n => rw [mem_cycles_succ, d_castChain, S.mem_cycles_succ.1 hx, map_zero])
  obtain ⟨y, rfl⟩ := mapRange_surjective (Int.castAddHom (ZMod m)) (map_zero _)
    (ZMod.intCast_surjective) y
  change S.d (ZMod m) n (S.castChain (ZMod m) (n + 1) y) = _ at hy
  rw [d_castChain] at hy
  have hdvd : ∀ a, (m : ℤ) ∣ (x - S.d ℤ n y) a := fun a => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := DFunLike.congr_fun hy a
    rw [castChain_apply, castChain_apply] at this
    simp [this]
  refine ⟨mapRange (· / (m : ℤ)) (Int.zero_ediv _) (x - S.d ℤ n y), ?_, y, ?_⟩
  · have hz : (m : ℤ) • mapRange (· / (m : ℤ)) (Int.zero_ediv _) (x - S.d ℤ n y) =
        x - S.d ℤ n y := by
      ext a
      simpa using Int.mul_ediv_cancel' (hdvd a)
    have hc : x - S.d ℤ n y ∈ S.cycles ℤ n := Submodule.sub_mem _ hx (S.d_mem_cycles n y)
    cases n with
    | zero => exact S.mem_cycles_zero _
    | succ n =>
      rw [mem_cycles_succ] at hc ⊢
      rw [← hz, map_smul] at hc
      exact (smul_eq_zero.1 hc).resolve_left hm
  · ext a
    have := Int.mul_ediv_cancel' (hdvd a)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, mapRange_apply, smul_eq_mul]
    rw [this, Finsupp.sub_apply, sub_add_cancel]

/-- A **map of incidence systems**: maps between the sets of cells which send the boundary of a cell
to the boundary of its image. -/
structure Hom (S S' : IncidenceSystem.{u}) where
  /-- The maps between the sets of cells. -/
  toFun : ∀ n, S.cell n → S'.cell n
  map_boundary : ∀ n a, S'.boundary n (toFun (n + 1) a) = mapDomain (toFun n) (S.boundary n a)

namespace Hom

variable {S' : IncidenceSystem.{u}} (f : Hom S S') (R)

/-- The chain map of a map of incidence systems. -/
def chain (n : ℕ) : (S.cell n →₀ R) →ₗ[R] (S'.cell n →₀ R) := lmapDomain R R (f.toFun n)

variable {R}

@[simp]
theorem chain_single (n : ℕ) (a : S.cell n) (r : R) :
    f.chain R n (single a r) = single (f.toFun n a) r := by
  simp [chain]

variable (R)

theorem chain_castChain (n : ℕ) (x : S.cell n →₀ ℤ) :
    f.chain R n (S.castChain R n x) = S'.castChain R n (mapDomain (f.toFun n) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, mapDomain_add, map_add, hx, hy]
  | single a r => simp [mapDomain_single]

variable {R}

theorem d_chain (n : ℕ) (x : S.cell (n + 1) →₀ R) :
    S'.d R n (f.chain R (n + 1) x) = f.chain R n (S.d R n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single a r =>
    rw [chain_single, d_single, d_single, map_smul, chain_castChain, f.map_boundary]

theorem chain_mem_cycles {n : ℕ} {x : S.cell n →₀ R} (hx : x ∈ S.cycles R n) :
    f.chain R n x ∈ S'.cycles R n := by
  cases n with
  | zero => exact S'.mem_cycles_zero _
  | succ n => rw [mem_cycles_succ, d_chain, S.mem_cycles_succ.1 hx, map_zero]

/-- Exactness is transported along bijections of cells compatible with the boundaries. -/
theorem isExact_iff (hf : ∀ n, Function.Bijective (f.toFun n)) : S.IsExact R ↔ S'.IsExact R := by
  have hb : ∀ n, Function.Bijective (f.chain R n) := fun n =>
    ⟨mapDomain_injective (hf n).1, mapDomain_surjective (hf n).2⟩
  constructor
  · intro h n x hx
    obtain ⟨x, rfl⟩ := (hb n).2 x
    obtain ⟨y, hy⟩ := h n x (by
      cases n with
      | zero => exact S.mem_cycles_zero _
      | succ n =>
        rw [mem_cycles_succ, d_chain] at hx
        exact (hb n).1 (hx.trans (map_zero _).symm))
    exact ⟨f.chain R _ y, by rw [d_chain, hy]⟩
  · intro h n x hx
    obtain ⟨y, hy⟩ := h n _ (f.chain_mem_cycles hx)
    obtain ⟨y, rfl⟩ := (hb _).2 y
    exact ⟨y, (hb n).1 (by rw [← d_chain, hy])⟩

end Hom

section Action

variable (S) (G : Type*) [Group G] [∀ n, MulAction G (S.cell n)]

/-- A **cellular action** of a group on an incidence system: the action on the cells commutes with
the boundaries, and an element that fixes a cell fixes the cells in its boundary. -/
structure IsEquivariant : Prop where
  smul_boundary : ∀ (g : G) n (a : S.cell (n + 1)),
    S.boundary n (g • a) = mapDomain (g • ·) (S.boundary n a)
  smul_eq_of_mem : ∀ (g : G) n (a : S.cell (n + 1)), g • a = a →
    ∀ b ∈ (S.boundary n a).support, g • b = b

variable {S G}

/-- The action of a group element as a map of incidence systems. -/
@[simps]
def IsEquivariant.smulHom (h : S.IsEquivariant G) (g : G) : Hom S S where
  toFun _ := (g • ·)
  map_boundary := h.smul_boundary g

/-- The restriction of a cellular action to a subgroup. -/
theorem IsEquivariant.subgroup (h : S.IsEquivariant G) (H : Subgroup G) : S.IsEquivariant H where
  smul_boundary g := h.smul_boundary g
  smul_eq_of_mem g := h.smul_eq_of_mem g

/-- Passage to orbits identifies the boundaries of cells in the same orbit. -/
theorem mapDomain_mk_boundary_eq (h : S.IsEquivariant G) {n : ℕ} {a b : S.cell (n + 1)}
    (hab : orbitRel G _ a b) :
    mapDomain (Quotient.mk (orbitRel G (S.cell n))) (S.boundary n a) =
      mapDomain (Quotient.mk (orbitRel G (S.cell n))) (S.boundary n b) := by
  obtain ⟨g, rfl⟩ := hab
  dsimp only
  rw [h.smul_boundary, ← mapDomain_comp]
  exact mapDomain_congr fun x _ => Quotient.sound ⟨g, rfl⟩

private theorem linearCombination_mapDomain_boundary (h : S.IsEquivariant G) (n : ℕ)
    (x : S.cell (n + 1) →₀ ℤ) :
    linearCombination ℤ (Quotient.lift
      (fun a => mapDomain (Quotient.mk (orbitRel G (S.cell n))) (S.boundary n a))
        fun _ _ => mapDomain_mk_boundary_eq h)
        (mapDomain (Quotient.mk (orbitRel G (S.cell (n + 1)))) x) =
      mapDomain (Quotient.mk (orbitRel G (S.cell n))) (linearCombination ℤ (S.boundary n) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mapDomain_add, map_add, map_add, mapDomain_add, hx, hy]
  | single a r =>
    rw [mapDomain_single, linearCombination_single, linearCombination_single, mapDomain_smul]
    rfl

/-- **The incidence system of the orbits** of a cellular action. -/
abbrev orbit (h : S.IsEquivariant G) : IncidenceSystem.{u} where
  cell n := orbitRel.Quotient G (S.cell n)
  boundary n := Quotient.lift
    (fun a => mapDomain (Quotient.mk (orbitRel G (S.cell n))) (S.boundary n a))
      fun _ _ => mapDomain_mk_boundary_eq h
  boundary_boundary n a := by
    induction a using Quotient.inductionOn' with
    | h a =>
      refine (linearCombination_mapDomain_boundary h n (S.boundary (n + 1) a)).trans ?_
      rw [S.boundary_boundary, mapDomain_zero]

/-- The projection of an incidence system with cellular action onto the system of the orbits. -/
@[simps]
def orbitMk (h : S.IsEquivariant G) : Hom S (S.orbit h) where
  toFun n := Quotient.mk (orbitRel G (S.cell n))
  map_boundary _ _ := rfl

theorem orbitMk_surjective (h : S.IsEquivariant G) (n : ℕ) :
    Function.Surjective ((orbitMk h).chain R n) :=
  mapDomain_surjective Quotient.mk_surjective

/-- A map of incidence systems which is onto on cells and whose fibres are the orbits of a cellular
action identifies the system of the orbits with its target; in particular the exactness of the two
complexes is equivalent. -/
theorem isExact_orbit_iff_of_hom {S' : IncidenceSystem.{u}} (h : S.IsEquivariant G) (f : Hom S S')
    (hs : ∀ n, Function.Surjective (f.toFun n))
    (hf : ∀ n a b, f.toFun n a = f.toFun n b ↔ orbitRel G (S.cell n) a b) :
    (S.orbit h).IsExact R ↔ S'.IsExact R := by
  let φ : Hom (S.orbit h) S' :=
    { toFun := fun n => Quotient.lift (f.toFun n) fun a b hab => (hf n a b).2 hab
      map_boundary := fun n a => by
        obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
        change S'.boundary n (f.toFun (n + 1) a) = mapDomain _ (mapDomain _ (S.boundary n a))
        rw [f.map_boundary, ← mapDomain_comp]
        rfl }
  refine φ.isExact_iff fun n => ⟨fun a b hab => ?_, fun b => ?_⟩
  · obtain ⟨a, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective b
    exact Quotient.sound ((hf n a b).1 hab)
  · obtain ⟨a, rfl⟩ := hs n b
    exact ⟨Quotient.mk _ a, rfl⟩

theorem IsBounded.orbit (hS : S.IsBounded) (h : S.IsEquivariant G) : (S.orbit h).IsBounded := by
  obtain ⟨m, hm⟩ := hS
  refine ⟨m, fun n hn => ⟨fun a => ?_⟩⟩
  obtain ⟨a, -⟩ := Quotient.mk_surjective a
  exact (hm n hn).false a

/-- For the action of the trivial group, exactness passes to the system of the orbits. -/
theorem IsExact.orbit_of_subsingleton [Subsingleton G] (hS : S.IsExact R)
    (h : S.IsEquivariant G) : (S.orbit h).IsExact R := by
  refine ((orbitMk h).isExact_iff fun n => ⟨fun a b hab => ?_, Quotient.mk_surjective⟩).1 hS
  obtain ⟨g, hg⟩ : orbitRel G _ a b := Quotient.exact hab
  rw [← hg, Subsingleton.elim g 1]
  exact one_smul G b

end Action

end IncidenceSystem

end TopComb
