module

public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Data.Nat.Init

/-!
# The union of a sequence of closed embeddings

For a sequence `X 0 → X 1 → X 2 → ⋯` of closed embeddings `i n` the union `SequentialUnion i` is
the quotient of the disjoint union of the `X n` that identifies a point with its images, with the
quotient topology (the colimit topology).

* `SequentialUnion.of i n`: the map `X n → SequentialUnion i`; it is a closed embedding
  (`isClosedEmbedding_of`), and `of (n + 1) ∘ i n = of n` (`of_succ`).
* `SequentialUnion.isClosed_iff`: a subset is closed if and only if its preimages in all `X n` are.
* `SequentialUnion.lift`: a compatible family of functions on the `X n` defines a function on the
  union.
* `SequentialUnion.mulAction`: compatible actions of a group on the `X n` define an action on the
  union, which is continuous for a discrete group (`continuousSMul`).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

variable {X : ℕ → Type*} (i : ∀ n, X n → X (n + 1))

/-- The composite `X m → X n`, `m ≤ n`, of the maps of a sequence. -/
def sequencePush {m n : ℕ} (h : m ≤ n) (x : X m) : X n := Nat.leRecOn h (fun {k} ↦ i k) x

/-- Pushing forward by no step is the identity. -/
theorem sequencePush_self {n : ℕ} (x : X n) : sequencePush i le_rfl x = x := Nat.leRecOn_self x

/-- Pushing forward by one more step. -/
theorem sequencePush_succ {m n : ℕ} (h : m ≤ n) (x : X m) :
    sequencePush i (h.trans n.le_succ) x = i n (sequencePush i h x) := Nat.leRecOn_succ h x

/-- Pushing forward in two stages. -/
theorem sequencePush_trans {m n k : ℕ} (h : m ≤ n) (h' : n ≤ k) (x : X m) :
    sequencePush i h' (sequencePush i h x) = sequencePush i (h.trans h') x := by
  induction h' with
  | refl => exact sequencePush_self i _
  | step h' ih => exact (sequencePush_succ i h' _).trans ((congrArg _ ih).trans
      (sequencePush_succ i (h.trans h') x).symm)

/-- Two points of the disjoint union are equivalent if they have the same image at some later
stage. -/
def sequentialSetoid : Setoid (Σ n, X n) where
  r a b := ∃ (k : ℕ) (ha : a.1 ≤ k) (hb : b.1 ≤ k), sequencePush i ha a.2 = sequencePush i hb b.2
  iseqv :=
    { refl := fun a ↦ ⟨a.1, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨k, ha, hb, h⟩ ↦ ⟨k, hb, ha, h.symm⟩
      trans := fun {a b c} ⟨k, ha, hb, h⟩ ⟨k', hb', hc, h'⟩ ↦
        ⟨max k k', ha.trans (le_max_left _ _), hc.trans (le_max_right _ _), by
          rw [← sequencePush_trans i ha (le_max_left k k'), h, sequencePush_trans,
            ← sequencePush_trans i hc (le_max_right k k'), ← h', sequencePush_trans]⟩ }

/-- The union of the sequence `X 0 → X 1 → ⋯`. -/
def SequentialUnion : Type _ := Quotient (sequentialSetoid i)

namespace SequentialUnion

/-- The map from the `n`-th space to the union. -/
def of (n : ℕ) (x : X n) : SequentialUnion i := Quotient.mk (sequentialSetoid i) ⟨n, x⟩

/-- Every point of the union comes from some stage. -/
theorem exists_of_eq (z : SequentialUnion i) : ∃ n x, of i n x = z := by
  obtain ⟨⟨n, x⟩, rfl⟩ := Quotient.mk_surjective z
  exact ⟨n, x, rfl⟩

/-- The maps to the union are compatible with pushing forward. -/
theorem of_push {m n : ℕ} (h : m ≤ n) (x : X m) : of i n (sequencePush i h x) = of i m x :=
  Quotient.sound ⟨n, le_rfl, h, sequencePush_self i _⟩

/-- The maps to the union are compatible with the maps of the sequence. -/
theorem of_succ (n : ℕ) (x : X n) : of i (n + 1) (i n x) = of i n x := by
  rw [← of_push i n.le_succ x, sequencePush_succ i le_rfl, sequencePush_self]

section Lift

variable {Z : Type*} (f : ∀ n, X n → Z) (hf : ∀ n x, f (n + 1) (i n x) = f n x)
include hf

/-- A compatible family is constant along the sequence. -/
theorem apply_push {m n : ℕ} (h : m ≤ n) (x : X m) : f n (sequencePush i h x) = f m x := by
  induction h with
  | refl => rw [sequencePush_self]
  | step h ih => exact (congrArg _ (sequencePush_succ i h x)).trans ((hf _ _).trans ih)

/-- The function on the union given by a compatible family of functions. -/
def lift : SequentialUnion i → Z :=
  Quotient.lift (fun a : Σ n, X n ↦ f a.1 a.2) fun a b ⟨_, ha, hb, h⟩ ↦ by
    rw [← apply_push i f hf ha, h, apply_push i f hf hb]

/-- The value of the function given by a compatible family. -/
theorem lift_of (n : ℕ) (x : X n) : lift i f hf (of i n x) = f n x := rfl

end Lift

section Topology

variable [∀ n, TopologicalSpace (X n)]

/-- The union has the colimit topology. -/
instance : TopologicalSpace (SequentialUnion i) := inferInstanceAs (TopologicalSpace (Quotient _))

/-- The map from the `n`-th space to the union is continuous. -/
theorem continuous_of (n : ℕ) : Continuous (of i n) :=
  continuous_quotient_mk'.comp continuous_sigmaMk

/-- A subset of the union is closed if and only if its preimages in all spaces are closed. -/
theorem isClosed_iff {S : Set (SequentialUnion i)} :
    IsClosed S ↔ ∀ n, IsClosed (of i n ⁻¹' S) :=
  (isQuotientMap_quotient_mk'.isClosed_preimage (s := S)).symm.trans isClosed_sigma_iff

/-- A function on the union is continuous if its restrictions to all spaces are. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {F : SequentialUnion i → Z} :
    Continuous F ↔ ∀ n, Continuous fun x ↦ F (of i n x) := by
  refine ⟨fun h n ↦ h.comp (continuous_of i n), fun h ↦ ?_⟩
  exact isQuotientMap_quotient_mk'.continuous_iff.2 (continuous_sigma h)

variable {i} (hi : ∀ n, IsClosedEmbedding (i n))
include hi

/-- The composites of the maps of the sequence are closed embeddings. -/
theorem isClosedEmbedding_push {m n : ℕ} (h : m ≤ n) :
    IsClosedEmbedding (sequencePush i h : X m → X n) := by
  induction h with
  | refl =>
    rw [show (sequencePush i le_rfl : X m → X m) = id from funext (sequencePush_self i)]
    exact IsClosedEmbedding.id
  | step h ih =>
    rw [show (sequencePush i (Nat.le.step h) : X m → _) = i _ ∘ sequencePush i h from
      funext (sequencePush_succ i h)]
    exact (hi _).comp ih

/-- The map from the `n`-th space to the union is injective. -/
theorem of_injective (n : ℕ) : Function.Injective (of i n) := fun x y h ↦ by
  obtain ⟨_, hk, _, h'⟩ := Quotient.exact h
  exact (isClosedEmbedding_push hi hk).injective h'

/-- **The map from the `n`-th space to the union is a closed embedding.** -/
theorem isClosedEmbedding_of (n : ℕ) : IsClosedEmbedding (of i n) := by
  refine .of_continuous_injective_isClosedMap (continuous_of i n) (of_injective hi n)
    fun C hC ↦ (isClosed_iff i).2 fun m ↦ ?_
  rcases le_total m n with h | h
  · convert hC.preimage (isClosedEmbedding_push hi h).continuous using 1
    ext x
    rw [mem_preimage, mem_preimage, ← of_push i h x]
    exact (of_injective hi n).mem_set_image
  · convert (isClosedEmbedding_push hi h).isClosedMap C hC using 1
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y, hy, of_injective hi m ((of_push i h y).trans hyx)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (of_push i h y).symm⟩

end Topology

section Action

variable {G : Type*} [Group G] [∀ n, MulAction G (X n)]

/-- The action on the union given by compatible actions. -/
abbrev mulAction (hG : ∀ n (g : G) (x : X n), i n (g • x) = g • i n x) :
    MulAction G (SequentialUnion i) where
  smul g := lift i (fun n x ↦ of i n (g • x)) fun n x ↦ by rw [← hG, of_succ]
  one_smul z := by
    obtain ⟨n, x, rfl⟩ := exists_of_eq i z
    exact congrArg (of i n) (one_smul G x)
  mul_smul g h z := by
    obtain ⟨n, x, rfl⟩ := exists_of_eq i z
    exact congrArg (of i n) (mul_smul g h x)

/-- For a discrete group the action on the union is continuous. -/
theorem continuousSMul [∀ n, TopologicalSpace (X n)] [TopologicalSpace G] [DiscreteTopology G]
    [∀ n, ContinuousSMul G (X n)] (hG : ∀ n (g : G) (x : X n), i n (g • x) = g • i n x) :
    letI := mulAction i hG
    ContinuousSMul G (SequentialUnion i) := by
  let _ := mulAction i hG
  refine ⟨continuous_prod_of_discrete_left.2 fun g ↦ (continuous_iff i).2 fun n ↦ ?_⟩
  exact (continuous_of i n).comp (continuous_const_smul g)

end Action

end SequentialUnion

end TopComb
