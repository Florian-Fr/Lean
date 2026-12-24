module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Topology.Maps.OpenQuotient

/-!
# The telescope of an open embedding

Let `e : X → X` be an open embedding. Its *telescope* `TopComb.Telescope e` is the direct limit of
the sequence `X → X → X → ⋯` with all maps `e`: the quotient of `ℕ × X` by the relation
`(m, x) ∼ (n, y) ↔ eⁿ x = eᵐ y`.

* `TopComb.Telescope.stage n : X → Telescope e` is an open embedding
  (`TopComb.Telescope.isOpenEmbedding_stage`), `stage (n + 1) (e x) = stage n x`, and every compact
  set lies in the image of some stage (`TopComb.Telescope.exists_subset_range_stage`).
* The telescope is Hausdorff and `σ`-compact if `X` is.
* A continuous action of a group `G` on `X` which commutes with `e` gives a continuous action on the
  telescope, and `stage n x` is fixed exactly when `x` is
  (`TopComb.Telescope.stage_mem_fixedPoints`).
-/

@[expose] public section

open Set Topology Function

namespace TopComb

variable {X : Type*} [TopologicalSpace X]

/-- The relation `(m, x) ∼ (n, y) ↔ eⁿ x = eᵐ y` on `ℕ × X`, for an injective map `e : X → X`. -/
def telescopeSetoid {e : X → X} (he : Injective e) : Setoid (ℕ × X) where
  r a b := e^[b.1] a.2 = e^[a.1] b.2
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {a b c} (h₁ : e^[b.1] a.2 = e^[a.1] b.2) (h₂ : e^[c.1] b.2 = e^[b.1] c.2) => by
        refine he.iterate b.1 ?_
        rw [← iterate_add_apply, add_comm, iterate_add_apply, h₁, ← iterate_add_apply, add_comm,
          iterate_add_apply, h₂, ← iterate_add_apply, add_comm, iterate_add_apply] }

/-- **The telescope of an open embedding** `e : X → X`: the direct limit of the sequence
`X → X → X → ⋯` with all maps `e`. -/
def Telescope {e : X → X} (he : IsOpenEmbedding e) : Type _ :=
  Quotient (telescopeSetoid he.injective)

namespace Telescope

variable {e : X → X} {he : IsOpenEmbedding e}

instance : TopologicalSpace (Telescope he) := inferInstanceAs (TopologicalSpace (Quotient _))

/-- The map of the `n`-th copy of `X` in the telescope. -/
def stage (he : IsOpenEmbedding e) (n : ℕ) (x : X) : Telescope he :=
  Quotient.mk (telescopeSetoid he.injective) (n, x)

theorem stage_eq_stage_iff {m n : ℕ} {x y : X} :
    stage he m x = stage he n y ↔ e^[n] x = e^[m] y :=
  Quotient.eq (r := telescopeSetoid he.injective)

theorem stage_add (n k : ℕ) (x : X) : stage he (n + k) (e^[k] x) = stage he n x := by
  rw [stage_eq_stage_iff, iterate_add_apply]

theorem stage_succ (n : ℕ) (x : X) : stage he (n + 1) (e x) = stage he n x := stage_add n 1 x

theorem exists_stage (y : Telescope he) : ∃ n x, stage he n x = y := by
  obtain ⟨⟨n, x⟩, rfl⟩ := Quotient.exists_rep y
  exact ⟨n, x, rfl⟩

theorem stage_injective (n : ℕ) : Injective (stage he n) := fun _ _ h =>
  he.injective.iterate n (stage_eq_stage_iff.1 h)

theorem continuous_stage (n : ℕ) : Continuous (stage he n) :=
  continuous_quotient_mk'.comp (Continuous.prodMk_right n)

/-- A set is open in the telescope if its preimages in all stages are open. -/
theorem isOpen_iff {U : Set (Telescope he)} : IsOpen U ↔ ∀ n, IsOpen (stage he n ⁻¹' U) := by
  refine ⟨fun h n => h.preimage (continuous_stage n), fun h => ?_⟩
  refine isQuotientMap_quotient_mk'.isOpen_preimage.1 (isOpen_prod_iff.2 fun n x hx => ?_)
  exact ⟨{n}, _, isOpen_discrete _, h n, rfl, hx, fun ⟨m, y⟩ hy => by
    obtain ⟨rfl : m = n, hy⟩ := hy
    exact hy⟩

theorem isOpenEmbedding_iterate (he : IsOpenEmbedding e) (n : ℕ) : IsOpenEmbedding e^[n] := by
  induction n with
  | zero => exact .id
  | succ n ih => exact ih.comp he

/-- **The stages are open embeddings.** -/
theorem isOpenEmbedding_stage (n : ℕ) : IsOpenEmbedding (stage he n) := by
  refine .of_continuous_injective_isOpenMap (continuous_stage n) (stage_injective n) fun O hO => ?_
  refine isOpen_iff.2 fun m => ?_
  have h : stage he m ⁻¹' (stage he n '' O) = e^[n] ⁻¹' (e^[m] '' O) := by
    ext y
    simp only [mem_preimage, mem_image, stage_eq_stage_iff]
  rw [h]
  exact ((isOpenEmbedding_iterate he m).isOpenMap O hO).preimage
    (isOpenEmbedding_iterate he n).continuous

theorem monotone_range_stage : Monotone fun n => range (stage he n) :=
  monotone_nat_of_le_succ fun n => by
    rintro _ ⟨x, rfl⟩
    exact ⟨e x, stage_succ n x⟩

theorem iUnion_range_stage : ⋃ n, range (stage he n) = univ :=
  eq_univ_of_forall fun y => by
    obtain ⟨n, x, rfl⟩ := exists_stage y
    exact mem_iUnion.2 ⟨n, x, rfl⟩

/-- **Every compact set of the telescope lies in one stage.** -/
theorem exists_subset_range_stage {C : Set (Telescope he)} (hC : IsCompact C) :
    ∃ n, C ⊆ range (stage he n) :=
  hC.elim_directed_cover (fun n => range (stage he n))
    (fun n => (isOpenEmbedding_stage (he := he) n).isOpen_range)
    (iUnion_range_stage (he := he) ▸ subset_univ C)
    (monotone_range_stage (he := he)).directed_le

instance [T2Space X] : T2Space (Telescope he) := ⟨fun x y hxy => by
  obtain ⟨n, hn⟩ := exists_subset_range_stage (Set.toFinite ({x, y} : Set (Telescope he))).isCompact
  obtain ⟨a, rfl⟩ := hn (mem_insert x {y})
  obtain ⟨b, rfl⟩ := hn (mem_insert_of_mem _ (mem_singleton y))
  obtain ⟨U, V, hU, hV, ha, hb, hUV⟩ := t2_separation fun h : a = b => hxy (h ▸ rfl)
  have h := isOpenEmbedding_stage (he := he) n
  exact ⟨_, _, h.isOpenMap U hU, h.isOpenMap V hV, mem_image_of_mem _ ha, mem_image_of_mem _ hb,
    (disjoint_image_iff h.injective).2 hUV⟩⟩

instance [SigmaCompactSpace X] : SigmaCompactSpace (Telescope he) := by
  refine isSigmaCompact_univ_iff.1 (iUnion_range_stage (he := he) ▸ isSigmaCompact_iUnion _
    fun n => isSigmaCompact_range (continuous_stage n))

section Action

variable {G : Type*} [Group G] [MulAction G X]

/-- **The action on the telescope** of a group which acts on `X` and commutes with `e`. -/
@[reducible] def mulAction (h : ∀ (g : G) x, e (g • x) = g • e x) : MulAction G (Telescope he) where
  smul g := Quotient.map' (s₁ := telescopeSetoid he.injective) (s₂ := telescopeSetoid he.injective)
    (fun a => (a.1, g • a.2)) fun a b (hab : e^[b.1] a.2 = e^[a.1] b.2) => by
      have h' (n : ℕ) (x : X) : e^[n] (g • x) = g • e^[n] x :=
        (Function.Commute.iterate_left (f := e) (g := (g • ·)) (h g) n) x
      change e^[b.1] (g • a.2) = e^[a.1] (g • b.2)
      rw [h', h', hab]
  one_smul y := by
    obtain ⟨n, x, rfl⟩ := exists_stage y
    exact congrArg (stage he n) (one_smul G x)
  mul_smul g g' y := by
    obtain ⟨n, x, rfl⟩ := exists_stage y
    exact congrArg (stage he n) (mul_smul g g' x)

theorem smul_stage (h : ∀ (g : G) x, e (g • x) = g • e x) (g : G) (n : ℕ) (x : X) :
    letI := mulAction (he := he) h
    g • stage he n x = stage he n (g • x) := rfl

theorem continuousSMul [TopologicalSpace G] [ContinuousSMul G X]
    (h : ∀ (g : G) x, e (g • x) = g • e x) :
    letI := mulAction (he := he) h
    ContinuousSMul G (Telescope he) := by
  let _ := mulAction (he := he) h
  refine ⟨continuous_iff_continuousAt.2 fun ⟨g, y⟩ => ?_⟩
  obtain ⟨n, x, rfl⟩ := exists_stage y
  have h1 : IsOpenEmbedding (Prod.map id (stage he n) : G × X → G × Telescope he) :=
    IsOpenEmbedding.id.prodMap (isOpenEmbedding_stage n)
  refine (h1.continuousAt_iff (x := (g, x))).1 ?_
  exact ((continuous_stage n).comp continuous_smul).continuousAt

/-- A point `stage n x` is fixed exactly when `x` is fixed. -/
theorem stage_mem_fixedPoints (h : ∀ (g : G) x, e (g • x) = g • e x) {n : ℕ} {x : X} :
    letI := mulAction (he := he) h
    stage he n x ∈ MulAction.fixedPoints G (Telescope he) ↔ x ∈ MulAction.fixedPoints G X :=
  forall_congr' fun _ => (stage_injective n).eq_iff

end Action

end Telescope

end TopComb
