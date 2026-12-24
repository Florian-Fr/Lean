module

public import Mathlib.RingTheory.Length
public import Mathlib.Algebra.Exact.Basic

@[expose] public section

/-!
# Lengths in a sequence of modules with connecting maps

Let `Λ` be a commutative ring and let `D_n : A_n → A_{n+1}`, `ρ_n : A_n → H_n`, `σ_n : H_n → A_n` be
homomorphisms such that `H_n → A_n → A_{n+1} → H_{n+1}` is exact for every `n`. In `A_{n+1}` there
is the chain of the images of the kernels of `ρ_0, …, ρ_n` under the composites of the maps `D`.
The length of the image of `D_n` modulo the smallest term of the chain is at most the sum of the
lengths of `ρ_i(A_i) / ρ_i σ_i(H_i)`, `i ≤ n` (`TopComb.relLength_kernelChain_le`), with equality if
`D_{i+1}` is injective on the image of `D_i` (`TopComb.relLength_kernelChain_eq`).

`TopComb.relLength U V` is the length of `V / U` for submodules `U ≤ V`, with values in `ℕ ∪ {∞}`.
-/

noncomputable section

namespace TopComb

universe u v

section RelLength

variable {Λ : Type v} [CommRing Λ] {M N P : Type*} [AddCommGroup M] [Module Λ M] [AddCommGroup N]
  [Module Λ N] [AddCommGroup P] [Module Λ P]

/-- **The length of `V / U`** for submodules `U ≤ V` of a module. -/
def relLength (U V : Submodule Λ M) : ℕ∞ := Module.length Λ (V ⧸ U.submoduleOf V)

/-- Lengths are additive in a chain of submodules. -/
theorem relLength_add {U V W : Submodule Λ M} (hUV : U ≤ V) (hVW : V ≤ W) :
    relLength U W = relLength U V + relLength V W := by
  let f : (V ⧸ U.submoduleOf V) →ₗ[Λ] (W ⧸ U.submoduleOf W) :=
    Submodule.mapQ _ _ (Submodule.inclusion hVW) fun _ h => h
  let g : (W ⧸ U.submoduleOf W) →ₗ[Λ] (W ⧸ V.submoduleOf W) :=
    Submodule.mapQ _ _ LinearMap.id fun _ h => hUV h
  refine Module.length_eq_add_of_exact f g ?_ ?_ ?_
  · refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h : Submodule.inclusion hVW x ∈ U.submoduleOf W := (Submodule.Quotient.mk_eq_zero _).1 hx
    exact (Submodule.Quotient.mk_eq_zero _).2 h
  · intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  · intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun hx => ?_, fun ⟨y, hy⟩ => ?_⟩
    · exact ⟨Submodule.Quotient.mk ⟨x.1, hx⟩, rfl⟩
    · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have h : (y.1 - x.1 : M) ∈ U := (Submodule.Quotient.eq (U.submoduleOf W)
        (x := Submodule.inclusion hVW y) (y := x)).1 hy
      change x.1 ∈ V
      rw [← sub_sub_cancel y.1 x.1]
      exact V.sub_mem y.2 (hUV h)

/-- The map of quotients `V / U → V' / U'` of a homomorphism. -/
theorem relLength_le_of_map {U V : Submodule Λ M} {U' V' : Submodule Λ N} (f : M →ₗ[Λ] N)
    (hU : U.map f ≤ U') (hV : V.map f = V') : relLength U' V' ≤ relLength U V := by
  subst hV
  refine Module.length_le_of_surjective (Submodule.mapQ _ _ (f.submoduleMap V)
    fun x hx => hU ⟨x.1, hx, rfl⟩) fun x => ?_
  obtain ⟨⟨_, y, hy, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Submodule.Quotient.mk ⟨y, hy⟩, rfl⟩

/-- A homomorphism that is injective on `V` preserves the length of `V / U`. -/
theorem relLength_map_eq {U V : Submodule Λ M} (hUV : U ≤ V) (f : M →ₗ[Λ] N)
    (hf : ∀ v ∈ V, f v = 0 → v = 0) : relLength (U.map f) (V.map f) = relLength U V := by
  refine le_antisymm (relLength_le_of_map f le_rfl rfl) (Module.length_le_of_injective
    (Submodule.mapQ _ _ (f.submoduleMap V) fun x hx => ⟨x.1, hx, rfl⟩)
      ((injective_iff_map_eq_zero _).2 fun x hx => ?_))
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, hy, h⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
  have h' : y - x.1 = 0 := hf _ (V.sub_mem (hUV hy) x.2) (by
    rw [map_sub, sub_eq_zero]
    exact h)
  exact (Submodule.Quotient.mk_eq_zero _).2 (show x.1 ∈ U from sub_eq_zero.1 h' ▸ hy)

/-- `f(M) / f(ker g)` and `M / (ker f + ker g)` have the same length. -/
theorem relLength_map_ker_range (f : M →ₗ[Λ] N) (g : M →ₗ[Λ] P) :
    relLength ((LinearMap.ker g).map f) (LinearMap.range f) =
      Module.length Λ (M ⧸ (LinearMap.ker f ⊔ LinearMap.ker g)) := by
  let φ : M →ₗ[Λ] (LinearMap.range f ⧸ ((LinearMap.ker g).map f).submoduleOf (LinearMap.range f)) :=
    Submodule.mkQ _ ∘ₗ f.rangeRestrict
  have hφ : Function.Surjective φ :=
    (Submodule.mkQ_surjective _).comp f.surjective_rangeRestrict
  have hker : LinearMap.ker φ = LinearMap.ker f ⊔ LinearMap.ker g := by
    ext x
    rw [LinearMap.mem_ker]
    refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun ⟨y, hy, h⟩ => ?_, fun hx => ?_⟩
    · rw [← sub_add_cancel x y]
      refine Submodule.add_mem_sup ?_ hy
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact h.symm
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      refine ⟨z, hz, ?_⟩
      change f z = f (y + z)
      rw [map_add, LinearMap.mem_ker.1 hy, zero_add]
  rw [← hker]
  exact (LinearMap.quotKerEquivOfSurjective φ hφ).length_eq.symm

/-- `f(M) / f(ker g)` and `g(M) / g(ker f)` have the same length. -/
theorem relLength_map_ker_comm (f : M →ₗ[Λ] N) (g : M →ₗ[Λ] P) :
    relLength ((LinearMap.ker g).map f) (LinearMap.range f) =
      relLength ((LinearMap.ker f).map g) (LinearMap.range g) := by
  rw [relLength_map_ker_range, relLength_map_ker_range, sup_comm]

theorem relLength_top (U : Submodule Λ M) : relLength U ⊤ = Module.length Λ (M ⧸ U) := by
  have h := relLength_map_ker_range (LinearMap.id : M →ₗ[Λ] M) U.mkQ
  rwa [LinearMap.range_id, Submodule.map_id, LinearMap.ker_id, bot_sup_eq, U.ker_mkQ] at h

theorem relLength_bot (U : Submodule Λ M) : relLength ⊥ U = Module.length Λ U := by
  refine (Submodule.quotEquivOfEqBot _ (eq_bot_iff.2 fun x hx => ?_)).length_eq
  exact (Submodule.mem_bot _).2 (Subtype.ext hx)

theorem relLength_mono_right {U V W : Submodule Λ M} (hUV : U ≤ V) (hVW : V ≤ W) :
    relLength U V ≤ relLength U W :=
  le_self_add.trans (relLength_add hUV hVW).ge

/-- A submodule `V` lies in `U` if the length of `V` relative to `U` is zero. -/
theorem le_of_relLength_eq_zero {U V : Submodule Λ M} (h : relLength U V = 0) : V ≤ U := by
  rw [relLength, Module.length_eq_zero_iff] at h
  exact fun x hx => (Submodule.Quotient.mk_eq_zero (U.submoduleOf V)).1
    (Subsingleton.elim (Submodule.Quotient.mk (⟨x, hx⟩ : V)) 0)

/-- For an exact sequence `M → M → P → N → N` the length of `P` is the sum of the lengths of the
cokernel of the first map and the kernel of the last. -/
theorem length_eq_relLength_add {f : M →ₗ[Λ] M} {r : M →ₗ[Λ] P} {β : P →ₗ[Λ] N} {f' : N →ₗ[Λ] N}
    (h₁ : Function.Exact f r) (h₂ : Function.Exact r β) (h₃ : Function.Exact β f') :
    Module.length Λ P = relLength (LinearMap.range f) ⊤ + relLength ⊥ (LinearMap.ker f') := by
  rw [relLength_top, relLength_bot, ← h₁.linearMap_ker_eq, h₃.linearMap_ker_eq,
    r.quotKerEquivRange.length_eq, ← h₂.linearMap_ker_eq]
  exact Module.length_eq_add_of_exact (LinearMap.ker β).subtype β.rangeRestrict
    (Submodule.subtype_injective _) β.surjective_rangeRestrict (fun x => by
      refine ⟨fun h => ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩, ?_⟩
      rintro ⟨x, rfl⟩
      exact Subtype.ext x.2)

end RelLength

section Chain

variable {Λ : Type v} [CommRing Λ] {A H : ℕ → Type u} [∀ n, AddCommGroup (A n)]
  [∀ n, Module Λ (A n)] [∀ n, AddCommGroup (H n)] [∀ n, Module Λ (H n)]
  (D : ∀ n, A n →ₗ[Λ] A (n + 1)) (ρ : ∀ n, A n →ₗ[Λ] H n) (σ : ∀ n, H n →ₗ[Λ] A n)

/-- **The images of the kernel of `ρ_0`** under the composites `A_0 → A_n` of the maps `D`. -/
def kernelChain : ∀ n, Submodule Λ (A n)
  | 0 => LinearMap.ker (ρ 0)
  | n + 1 => (kernelChain n).map (D n)

variable (h₁ : ∀ n, Function.Exact (σ n) (D n)) (h₂ : ∀ n, Function.Exact (D n) (ρ (n + 1)))

include h₂ in
theorem kernelChain_le_ker (n : ℕ) : kernelChain D ρ n ≤ LinearMap.ker (ρ n) := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [(h₂ n).linearMap_ker_eq]
    exact LinearMap.map_le_range

include h₁ in
theorem relLength_map_ker_eq (n : ℕ) :
    relLength ((LinearMap.ker (ρ n)).map (D n)) (LinearMap.range (D n)) =
      relLength (LinearMap.range (ρ n ∘ₗ σ n)) (LinearMap.range (ρ n)) := by
  rw [relLength_map_ker_comm, (h₁ n).linearMap_ker_eq, LinearMap.range_comp]

include h₂ in
theorem relLength_kernelChain_succ (n : ℕ) :
    relLength (kernelChain D ρ (n + 2)) (LinearMap.range (D (n + 1))) =
      relLength (kernelChain D ρ (n + 2)) ((LinearMap.range (D n)).map (D (n + 1))) +
      relLength ((LinearMap.ker (ρ (n + 1))).map (D (n + 1))) (LinearMap.range (D (n + 1))) := by
  have h : kernelChain D ρ (n + 2) ≤ (LinearMap.range (D n)).map (D (n + 1)) :=
    Submodule.map_mono LinearMap.map_le_range
  rw [(h₂ n).linearMap_ker_eq]
  exact relLength_add h LinearMap.map_le_range

include h₁ h₂ in
/-- **An upper bound**: the length of `D_n(A_n)` modulo the image of `ker ρ_0` is at most the sum of
the lengths of `ρ_i(A_i) / ρ_i σ_i(H_i)` for `i ≤ n`. -/
theorem relLength_kernelChain_le (n : ℕ) :
    relLength (kernelChain D ρ (n + 1)) (LinearMap.range (D n)) ≤
      ∑ i ∈ Finset.range (n + 1),
        relLength (LinearMap.range (ρ i ∘ₗ σ i)) (LinearMap.range (ρ i)) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    exact (relLength_map_ker_eq D ρ σ h₁ 0).le
  | succ n ih =>
    rw [Finset.sum_range_succ, relLength_kernelChain_succ D ρ h₂, relLength_map_ker_eq D ρ σ h₁]
    exact add_le_add_left ((relLength_le_of_map (D (n + 1)) le_rfl rfl).trans ih) _

include h₁ h₂ in
/-- **The case of equality**: if `D_{i+1}` is injective on the image of `D_i`, the length of
`D_n(A_n)` modulo the image of `ker ρ_0` is the sum of the lengths of `ρ_i(A_i) / ρ_i σ_i(H_i)`. -/
theorem relLength_kernelChain_eq (h₃ : ∀ n x, D (n + 1) (D n x) = 0 → D n x = 0) (n : ℕ) :
    relLength (kernelChain D ρ (n + 1)) (LinearMap.range (D n)) =
      ∑ i ∈ Finset.range (n + 1),
        relLength (LinearMap.range (ρ i ∘ₗ σ i)) (LinearMap.range (ρ i)) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    exact relLength_map_ker_eq D ρ σ h₁ 0
  | succ n ih =>
    rw [Finset.sum_range_succ, relLength_kernelChain_succ D ρ h₂, relLength_map_ker_eq D ρ σ h₁,
      ← ih]
    refine congrArg (· + _) (relLength_map_eq LinearMap.map_le_range _ ?_)
    rintro _ ⟨x, rfl⟩
    exact h₃ n x

/-- **Comparison of two sequences**: homomorphisms `j_n : A_n → A'_n` that commute with the maps
`D`, map `ker ρ_0` into `ker ρ'_0` and map `D_n(A_n)` onto `D'_n(A'_n)`. -/
theorem relLength_kernelChain_mono {A' H' : ℕ → Type u} [∀ n, AddCommGroup (A' n)]
    [∀ n, Module Λ (A' n)] [∀ n, AddCommGroup (H' n)] [∀ n, Module Λ (H' n)]
    (D' : ∀ n, A' n →ₗ[Λ] A' (n + 1)) (ρ' : ∀ n, A' n →ₗ[Λ] H' n) (j : ∀ n, A n →ₗ[Λ] A' n)
    (hj : ∀ n x, j (n + 1) (D n x) = D' n (j n x)) (h0 : ∀ x, ρ 0 x = 0 → ρ' 0 (j 0 x) = 0)
    (n : ℕ) (hn : ∀ y, ∃ x, D' n (j n x) = D' n y) :
    relLength (kernelChain D' ρ' (n + 1)) (LinearMap.range (D' n)) ≤
      relLength (kernelChain D ρ (n + 1)) (LinearMap.range (D n)) := by
  have hchain : ∀ n, (kernelChain D ρ n).map (j n) ≤ kernelChain D' ρ' n := fun n => by
    induction n with
    | zero =>
      rintro _ ⟨x, hx, rfl⟩
      exact h0 x hx
    | succ n ih =>
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨j n x, ih ⟨x, hx, rfl⟩, (hj n x).symm⟩
  refine relLength_le_of_map (j (n + 1)) (hchain (n + 1)) (le_antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨j n x, (hj n x).symm⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hn y
    exact ⟨D n x, ⟨x, rfl⟩, (hj n x).trans hx⟩

end Chain

end TopComb
