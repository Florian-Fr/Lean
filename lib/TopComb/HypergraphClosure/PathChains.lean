module

public import TopComb.HypergraphClosure.Homology

/-!
# Ordinary and regular path complexes

Definitions 28–33 of arXiv:2409.18310v2. All words live in a single free
module. Length selects the chain degree. In the regular complex the words
with a consecutive repetition generate the submodule divided out.
-/

@[expose] public section

noncomputable section

namespace TopComb.HypergraphClosure.Path

variable {V : Type} (R : Type) [Field R]

/-- An elementary word as a chain. -/
def word (s : List V) : List V →₀ R := Finsupp.single s 1

/-- Attach one vertex on the left of each word. -/
def prepend (v : V) : (List V →₀ R) →ₗ[R] (List V →₀ R) :=
  Finsupp.linearCombination R fun s => word R (v :: s)

theorem prepend_word (v : V) (s : List V) :
    prepend R v (word R s) = word R (v :: s) := by
  rw [word, prepend, Finsupp.linearCombination_single, one_smul]

/-- Alternating deletion. After the first deletion the vertex stays in front
and the sign of every other deletion is reversed. -/
def delete : List V → (List V →₀ R)
  | [] => 0
  | v :: s => word R s - prepend R v (delete s)

/-- Alternating boundary on all elementary paths, including the augmentation. -/
def diff : (List V →₀ R) →ₗ[R] (List V →₀ R) :=
  Finsupp.linearCombination R (delete R)

theorem diff_word (s : List V) : diff R (word R s) = delete R s := by
  rw [diff, word, Finsupp.linearCombination_single, one_smul]

theorem diff_prepend (v : V) (x : List V →₀ R) :
    diff R (prepend R v x) = x - prepend R v (diff R x) := by
  have h : (diff R).comp (prepend R v) =
      LinearMap.id - (prepend R v).comp (diff R) := by
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    change diff R (prepend R v (word R s)) = word R s - prepend R v (diff R (word R s))
    rw [prepend_word, diff_word, diff_word, delete]
  exact DFunLike.congr_fun h x

theorem diff_delete (s : List V) : diff R (delete R s) = 0 := by
  induction s with
  | nil => simp [delete]
  | cons v s ih => rw [delete, map_sub, diff_word, diff_prepend, ih, map_zero, sub_zero, sub_self]

theorem diff_diff (x : List V →₀ R) : diff R (diff R x) = 0 := by
  have h : (diff R).comp (diff R) = (0 : (List V →₀ R) →ₗ[R] (List V →₀ R)) := by
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    change diff R (diff R (word R s)) = 0
    rw [diff_word, diff_delete]
  exact DFunLike.congr_fun h x

/-- Definition 29, a word with two equal adjacent letters. -/
inductive Irregular : List V → Prop
  | double (v : V) (s : List V) : Irregular (v :: v :: s)
  | cons (v : V) {s : List V} : Irregular s → Irregular (v :: s)

/-- The span of the irregular words. -/
def irregularSpan (V : Type) : Submodule R (List V →₀ R) :=
  Submodule.span R (word R '' {s | Irregular s})

theorem word_mem {s : List V} (h : Irregular s) : word R s ∈ irregularSpan R V :=
  Submodule.subset_span ⟨s,h,rfl⟩

theorem prepend_mem (v : V) {x : List V →₀ R} (hx : x ∈ irregularSpan R V) :
    prepend R v x ∈ irregularSpan R V := by
  have h : irregularSpan R V ≤ (irregularSpan R V).comap (prepend R v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, prepend_word]
    exact word_mem R (.cons _ hs)
  exact h hx

theorem double_mem (v : V) (x : List V →₀ R) :
    prepend R v (prepend R v x) ∈ irregularSpan R V := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  | single s c =>
    have h : Finsupp.single s c = c • word R s := by simp [word, Finsupp.smul_single]
    rw [h,map_smul,map_smul,prepend_word,prepend_word]
    exact Submodule.smul_mem _ _ (word_mem R (.double _ _))

theorem delete_mem {s : List V} (h : Irregular s) : delete R s ∈ irregularSpan R V := by
  induction h with
  | double v s =>
    rw [delete,delete,map_sub,prepend_word,sub_sub_cancel]
    exact double_mem _ _ _
  | cons v h ih =>
    rw [delete]
    exact Submodule.sub_mem _ (word_mem R h) (prepend_mem R v ih)

/-- The regular theory kills irregular words. The ordinary theory keeps
every word, using the quotient by zero. -/
def relations (V : Type) (regular : Bool) : Submodule R (List V →₀ R) :=
  if regular then irregularSpan R V else ⊥

theorem preserves_relations (regular : Bool) :
    relations R V regular ≤ (relations R V regular).comap (diff R) := by
  cases regular
  · exact bot_le
  · change irregularSpan R V ≤ (irregularSpan R V).comap (diff R)
    apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, diff_word]
    exact delete_mem _ hs

/-- All path chains with the chosen convention for repetitions. -/
abbrev Chains (V : Type) (regular : Bool) := (List V →₀ R) ⧸ relations R V regular

variable (regular : Bool)

/-- Boundary on the quotient. -/
def boundary : Chains R V regular →ₗ[R] Chains R V regular :=
  (relations R V regular).mapQ _ (diff R) (preserves_relations R regular)

theorem boundary_boundary (x : Chains R V regular) :
    boundary R regular (boundary R regular x) = 0 := by
  refine Submodule.Quotient.induction_on _ x fun z => ?_
  rw [boundary, Submodule.mapQ_apply, Submodule.mapQ_apply, diff_diff]
  rfl

variable (P : List V → Prop)

/-- Allowed chains in degree `n`. -/
def allowed (n : ℕ) : Submodule R (Chains R V regular) :=
  Submodule.span R {x | ∃ s, P s ∧ s.length = n + 1 ∧ x = Submodule.Quotient.mk (word R s)}

/-- The boundary-invariant paths Ω. In degree zero the ordinary complex
has no augmentation condition. -/
def omega : ℕ → Submodule R (Chains R V regular)
  | 0 => allowed R regular P 0
  | n + 1 => allowed R regular P (n + 1) ⊓
      (allowed R regular P n).comap (boundary R regular)

/-- The restricted boundary Ωₙ₊₁ → Ωₙ. -/
def omegaBoundary (n : ℕ) : omega R regular P (n+1) →ₗ[R] omega R regular P n :=
  (boundary R regular).restrict (by
    intro x hx
    cases n with
    | zero => exact hx.2
    | succ n =>
      refine ⟨hx.2,?_⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, boundary_boundary]
      exact Submodule.zero_mem _)

/-- The standard path chain complex, ordinary or regular. -/
def complex : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (omega R regular P n))
    (fun n => ModuleCat.ofHom (omegaBoundary R regular P n))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
      (boundary_boundary R regular x.val)))

end TopComb.HypergraphClosure.Path
