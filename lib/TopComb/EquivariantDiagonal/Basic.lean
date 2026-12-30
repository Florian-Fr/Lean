module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Tactic.LinearCombination

/-!
# Equivariant cohomology of chain complexes with an involution, over the field with two elements

Let `G = ℤ/2`, and let `C` be a nonnegatively graded chain complex of vector spaces over `𝔽₂` with
an action of `G`, that is, with an involution `T` that commutes with the boundary. The
**equivariant cohomology** `H_G^*(C)` is the cohomology of the total complex of
`Hom_{𝔽₂[G]}(P, Hom(C, 𝔽₂))`, where `P` is the periodic resolution of `𝔽₂` by free
`𝔽₂[G]`-modules of rank one, all of whose differentials are `1 + T`.

A cochain of degree `n` of this total complex is a sequence `u₀, …, u_n` with
`u_q ∈ Hom(C_q, 𝔽₂)`, and the coboundary is `(D u)_q = u_{q-1} ∘ ∂ + u_q ∘ (1 + T)`. Here such a
sequence is written as one linear functional on the direct sum `A` of all chain groups: a cochain
of degree `n` is a functional `u : A → 𝔽₂` that vanishes on all chains of degree greater than `n`,
and `D u = u ∘ (∂ + 1 + T)`. In this form the cochains of degree `n` are also cochains of degree
`n + 1`, and the inclusion is the multiplication by the generator `t ∈ H¹(BG; 𝔽₂)`.

* `InvolutiveComplex A`: a graded chain complex with an involution, with total space `A`.
* `InvolutiveComplex.Cohomology C S n`: the group `H_G^n(C, S)` for a subspace `S` that
  is preserved by the boundary and the involution. For `S = ⊥` it is `H_G^n(C)`.
* `InvolutiveComplex.Hom.pullback`: functoriality, with `pullback_id`, `pullback_comp`, and
  additivity `pullback_add`.
* `InvolutiveComplex.pullback_eq_of_homotopy`: two equivariant chain maps `f` and `g` induce the
  same map if `f + g = ∂K + K∂` for a homotopy `K` that commutes with the involution up to a
  further homotopy `L`, `TK + KT = ∂L + L∂` with `TL = LT`.
* `InvolutiveComplex.tMul`: the multiplication by `t`, and `InvolutiveComplex.tPow ε n`, the class
  `tⁿ` of a complex with an invariant augmentation `ε`.
* `InvolutiveComplex.kronecker`: the evaluation of a class of degree `n` on an ordinary cycle of
  degree `n`, that is, the image of the class under the map to ordinary cohomology that forgets the
  action. It vanishes on boundaries.
-/

@[expose] public section

noncomputable section

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

/-- The field with two elements. -/
abbrev 𝔽₂ := ZMod 2

/-- In a vector space over the field with two elements, `x + x = 0`. -/
theorem add_self_zero {A : Type*} [AddCommGroup A] [Module 𝔽₂ A] (x : A) : x + x = 0 := by
  rw [← two_smul 𝔽₂ x, show (2 : 𝔽₂) = 0 from rfl, zero_smul]

/-- In a vector space over the field with two elements, `x + y = 0` means `x = y`. -/
theorem add_eq_zero_iff {A : Type*} [AddCommGroup A] [Module 𝔽₂ A] {x y : A} :
    x + y = 0 ↔ x = y := by
  constructor
  · intro h
    rw [← add_zero x, ← add_self_zero y, ← add_assoc, h, zero_add]
  · rintro rfl
    exact add_self_zero x

universe u v w

variable {A : Type u} {B : Type v} {E : Type w} [AddCommGroup A] [Module 𝔽₂ A]
  [AddCommGroup B] [Module 𝔽₂ B] [AddCommGroup E] [Module 𝔽₂ E]

/-- A nonnegatively graded chain complex of vector spaces over `𝔽₂` with an involution. The type
`A` is the direct sum of the chain groups `gr 0, gr 1, …`. -/
structure InvolutiveComplex (A : Type u) [AddCommGroup A] [Module 𝔽₂ A] where
  /-- The group of chains of degree `q`. -/
  gr : ℕ → Submodule 𝔽₂ A
  /-- The boundary. -/
  d : A →ₗ[𝔽₂] A
  /-- The involution. -/
  swap : A →ₗ[𝔽₂] A
  internal : DirectSum.IsInternal gr
  d_mem : ∀ q, ∀ x ∈ gr (q + 1), d x ∈ gr q
  d_zero : ∀ x ∈ gr 0, d x = 0
  d_d : ∀ x, d (d x) = 0
  swap_mem : ∀ q, ∀ x ∈ gr q, swap x ∈ gr q
  swap_swap : ∀ x, swap (swap x) = x
  swap_d : ∀ x, swap (d x) = d (swap x)

namespace InvolutiveComplex

variable (C : InvolutiveComplex A) (C' : InvolutiveComplex B) (C'' : InvolutiveComplex E)

theorem iSup_gr : ⨆ q, C.gr q = ⊤ :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top C.gr).1 C.internal |>.2

/-- Linear maps out of the complex agree if they agree on homogeneous chains. -/
theorem hom_ext {f g : A →ₗ[𝔽₂] B} (h : ∀ q, ∀ x ∈ C.gr q, f x = g x) : f = g := by
  have h1 : ⨆ q, C.gr q ≤ LinearMap.eqLocus f g := iSup_le fun q x hx ↦ h q x hx
  rw [C.iSup_gr] at h1
  exact LinearMap.ext fun x ↦ h1 (Submodule.mem_top : x ∈ ⊤)

/-- A subspace preserved by the boundary and by the involution. -/
structure Stable (S : Submodule 𝔽₂ A) : Prop where
  d_mem : ∀ x ∈ S, C.d x ∈ S
  swap_mem : ∀ x ∈ S, C.swap x ∈ S

theorem stable_bot : C.Stable ⊥ where
  d_mem x hx := by rw [(Submodule.mem_bot _).1 hx, map_zero]; exact Submodule.zero_mem _
  swap_mem x hx := by rw [(Submodule.mem_bot _).1 hx, map_zero]; exact Submodule.zero_mem _

/-! ### Cochains -/

/-- The equivariant cochains of degree less than `n` of the pair `(C, S)`: functionals that vanish
on `S` and on all chains of degree at least `n`. -/
def cochains (S : Submodule 𝔽₂ A) (n : ℕ) : Submodule 𝔽₂ (A →ₗ[𝔽₂] 𝔽₂) where
  carrier := {u | (∀ x ∈ S, u x = 0) ∧ ∀ q, n ≤ q → ∀ x ∈ C.gr q, u x = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  add_mem' {u v} hu hv := ⟨fun x hx ↦ by rw [LinearMap.add_apply, hu.1 x hx, hv.1 x hx, add_zero],
    fun q hq x hx ↦ by rw [LinearMap.add_apply, hu.2 q hq x hx, hv.2 q hq x hx, add_zero]⟩
  smul_mem' a u hu := ⟨fun x hx ↦ by rw [LinearMap.smul_apply, hu.1 x hx, smul_zero],
    fun q hq x hx ↦ by rw [LinearMap.smul_apply, hu.2 q hq x hx, smul_zero]⟩

variable {C} in
theorem cochains_mono {S : Submodule 𝔽₂ A} {m n : ℕ} (h : m ≤ n) :
    C.cochains S m ≤ C.cochains S n :=
  fun _ hu ↦ ⟨hu.1, fun q hq ↦ hu.2 q (h.trans hq)⟩

/-- The coboundary `D u = u ∘ (∂ + 1 + T)` of the total complex. -/
def coboundary : (A →ₗ[𝔽₂] 𝔽₂) →ₗ[𝔽₂] (A →ₗ[𝔽₂] 𝔽₂) :=
  LinearMap.lcomp 𝔽₂ 𝔽₂ (C.d + LinearMap.id + C.swap)

@[simp]
theorem coboundary_apply (u : A →ₗ[𝔽₂] 𝔽₂) (x : A) :
    C.coboundary u x = u (C.d x) + u x + u (C.swap x) := by
  simp [coboundary]

/-- The square of the coboundary is zero. -/
theorem coboundary_coboundary (u : A →ₗ[𝔽₂] 𝔽₂) : C.coboundary (C.coboundary u) = 0 := by
  ext x
  simp only [coboundary_apply, C.d_d, C.swap_swap, C.swap_d, map_zero, LinearMap.zero_apply]
  have h : (2 : 𝔽₂) = 0 := rfl
  linear_combination (u (C.d x) + u (C.d (C.swap x)) + u x + u (C.swap x)) * h

theorem coboundary_mem {S : Submodule 𝔽₂ A} (hS : C.Stable S) {n : ℕ} {u : A →ₗ[𝔽₂] 𝔽₂}
    (hu : u ∈ C.cochains S n) : C.coboundary u ∈ C.cochains S (n + 1) := by
  refine ⟨fun x hx ↦ ?_, fun q hq x hx ↦ ?_⟩
  · rw [coboundary_apply, hu.1 x hx, hu.1 _ (hS.d_mem x hx), hu.1 _ (hS.swap_mem x hx)]
    rfl
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [coboundary_apply, hu.2 _ (by omega) x hx, hu.2 p (by omega) _ (C.d_mem p x hx),
      hu.2 _ (by omega) _ (C.swap_mem _ x hx)]
    rfl

/-- The equivariant cocycles of degree `n` of the pair `(C, S)`: functionals `u` that vanish on `S`
and on all chains of degree greater than `n`, with `u ∘ (∂ + 1 + T) = 0`. -/
def cocycles (S : Submodule 𝔽₂ A) (n : ℕ) : Submodule 𝔽₂ (A →ₗ[𝔽₂] 𝔽₂) :=
  C.cochains S (n + 1) ⊓ LinearMap.ker C.coboundary

/-- The equivariant coboundaries of degree `n` of the pair `(C, S)`. -/
def coboundaries (S : Submodule 𝔽₂ A) (n : ℕ) : Submodule 𝔽₂ (A →ₗ[𝔽₂] 𝔽₂) :=
  (C.cochains S n).map C.coboundary

variable {C} in
theorem mem_cocycles {S : Submodule 𝔽₂ A} {n : ℕ} {u : A →ₗ[𝔽₂] 𝔽₂} : u ∈ C.cocycles S n ↔
    ((∀ x ∈ S, u x = 0) ∧ ∀ q, n < q → ∀ x ∈ C.gr q, u x = 0) ∧
      ∀ x, u (C.d x) = u x + u (C.swap x) := by
  refine and_congr Iff.rfl ?_
  refine LinearMap.mem_ker.trans ?_
  refine LinearMap.ext_iff.trans (forall_congr' fun x ↦ ?_)
  rw [coboundary_apply, add_assoc, LinearMap.zero_apply, add_eq_zero_iff]

theorem coboundaries_le {S : Submodule 𝔽₂ A} (hS : C.Stable S) (n : ℕ) :
    C.coboundaries S n ≤ C.cocycles S n := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨C.coboundary_mem hS hw, LinearMap.mem_ker.2 (C.coboundary_coboundary w)⟩

/-! ### Cohomology -/

instance (S : Submodule 𝔽₂ A) (n : ℕ) : AddCommGroup (C.cocycles S n) := inferInstance

/-- The **equivariant cohomology** `H_G^n(C, S)` of a chain complex `C` over `𝔽₂` with an
involution, relative to a subcomplex `S`. -/
abbrev Cohomology (S : Submodule 𝔽₂ A) (n : ℕ) : Type u :=
  C.cocycles S n ⧸ (C.coboundaries S n).comap (C.cocycles S n).subtype

/-- The class of a cocycle. -/
def cls (S : Submodule 𝔽₂ A) (n : ℕ) : C.cocycles S n →ₗ[𝔽₂] C.Cohomology S n :=
  Submodule.mkQ _

theorem cls_surjective (S : Submodule 𝔽₂ A) (n : ℕ) : Function.Surjective (C.cls S n) :=
  Submodule.mkQ_surjective _

theorem cls_eq_cls {S : Submodule 𝔽₂ A} {n : ℕ} {u v : C.cocycles S n} :
    C.cls S n u = C.cls S n v ↔ ∃ w ∈ C.cochains S n, C.coboundary w = u.1 + v.1 := by
  rw [cls, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap]
  have h : (C.cocycles S n).subtype (u - v) = u.1 + v.1 := by
    rw [map_sub, sub_eq_iff_eq_add, add_assoc]
    exact (add_zero _).symm.trans (congrArg _ (add_self_zero _).symm)
  rw [h]
  rfl

theorem cls_eq_zero {S : Submodule 𝔽₂ A} {n : ℕ} {u : C.cocycles S n} :
    C.cls S n u = 0 ↔ ∃ w ∈ C.cochains S n, C.coboundary w = u.1 := by
  rw [cls, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  rfl

/-! ### Equivariant chain maps -/

/-- An equivariant chain map. -/
structure Hom where
  /-- The underlying linear map. -/
  toLin : A →ₗ[𝔽₂] B
  mem : ∀ q, ∀ x ∈ C.gr q, toLin x ∈ C'.gr q
  comm : ∀ x, toLin (C.d x) = C'.d (toLin x)
  equivariant : ∀ x, toLin (C.swap x) = C'.swap (toLin x)

namespace Hom

variable {C C' C''}

/-- The identity. -/
@[simps]
def id (C : InvolutiveComplex A) : Hom C C := ⟨LinearMap.id, fun _ _ h ↦ h, fun _ ↦ rfl,
  fun _ ↦ rfl⟩

/-- The composition of equivariant chain maps. -/
@[simps]
def comp (g : Hom C' C'') (f : Hom C C') : Hom C C'' where
  toLin := g.toLin ∘ₗ f.toLin
  mem q _ hx := g.mem q _ (f.mem q _ hx)
  comm x := by rw [LinearMap.comp_apply, f.comm, g.comm]; rfl
  equivariant x := by rw [LinearMap.comp_apply, f.equivariant, g.equivariant]; rfl

/-- The sum of equivariant chain maps. -/
instance : Add (Hom C C') := ⟨fun f g ↦
  { toLin := f.toLin + g.toLin
    mem := fun q _ hx ↦ Submodule.add_mem _ (f.mem q _ hx) (g.mem q _ hx)
    comm := fun x ↦ by simp only [LinearMap.add_apply, f.comm, g.comm, map_add]
    equivariant := fun x ↦ by simp only [LinearMap.add_apply, f.equivariant, g.equivariant,
      map_add] }⟩

@[simp]
theorem add_toLin (f g : Hom C C') : (f + g).toLin = f.toLin + g.toLin := rfl

theorem coboundary_comp (f : Hom C C') (u : B →ₗ[𝔽₂] 𝔽₂) :
    C.coboundary (u ∘ₗ f.toLin) = C'.coboundary u ∘ₗ f.toLin := by
  ext x
  simp only [coboundary_apply, LinearMap.comp_apply, f.comm, f.equivariant]

variable {S : Submodule 𝔽₂ A} {S' : Submodule 𝔽₂ B} {S'' : Submodule 𝔽₂ E}

theorem comp_mem_cochains (f : Hom C C') (h : S ≤ S'.comap f.toLin) {n : ℕ} {u : B →ₗ[𝔽₂] 𝔽₂}
    (hu : u ∈ C'.cochains S' n) : u ∘ₗ f.toLin ∈ C.cochains S n :=
  ⟨fun _ hx ↦ hu.1 _ (h hx), fun q hq _ hx ↦ hu.2 q hq _ (f.mem q _ hx)⟩

/-- The pullback of cocycles. -/
@[simps]
def pullbackCocycles (f : Hom C C') (h : S ≤ S'.comap f.toLin) (n : ℕ) :
    C'.cocycles S' n →ₗ[𝔽₂] C.cocycles S n where
  toFun u := ⟨u.1 ∘ₗ f.toLin, f.comp_mem_cochains h u.2.1, LinearMap.mem_ker.2 (by
    rw [f.coboundary_comp, LinearMap.mem_ker.1 u.2.2, LinearMap.zero_comp])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The map `H_G^n(C', S') → H_G^n(C, S)` induced by an equivariant chain map `C → C'` that maps `S`
to `S'`. -/
def pullback (f : Hom C C') (h : S ≤ S'.comap f.toLin) (n : ℕ) :
    C'.Cohomology S' n →ₗ[𝔽₂] C.Cohomology S n :=
  Submodule.mapQ _ _ (f.pullbackCocycles h n) (by
    rintro ⟨_, _⟩ ⟨w, hw, rfl⟩
    exact ⟨w ∘ₗ f.toLin, f.comp_mem_cochains h hw, f.coboundary_comp w⟩)

@[simp]
theorem pullback_cls (f : Hom C C') (h : S ≤ S'.comap f.toLin) (n : ℕ) (u : C'.cocycles S' n) :
    f.pullback h n (C'.cls S' n u) = C.cls S n (f.pullbackCocycles h n u) := rfl

/-- The identity induces the identity. -/
theorem pullback_id (n : ℕ) (x : C.Cohomology S n) :
    (Hom.id C).pullback (S := S) (S' := S) (fun _ h ↦ h) n x = x := by
  obtain ⟨u, rfl⟩ := C.cls_surjective S n x
  rfl

/-- Functoriality of the equivariant cohomology. -/
theorem pullback_comp (g : Hom C' C'') (f : Hom C C') (hg : S' ≤ S''.comap g.toLin)
    (hf : S ≤ S'.comap f.toLin) (n : ℕ) (x : C''.Cohomology S'' n) :
    (g.comp f).pullback (S := S) (S' := S'') (fun _ hx ↦ hg (hf hx)) n x =
      f.pullback hf n (g.pullback hg n x) := by
  obtain ⟨u, rfl⟩ := C''.cls_surjective S'' n x
  rfl

/-- The sum of two equivariant chain maps induces the sum of the induced maps. -/
theorem pullback_add (f g : Hom C C') (hf : S ≤ S'.comap f.toLin) (hg : S ≤ S'.comap g.toLin)
    (n : ℕ) (x : C'.Cohomology S' n) :
    (f + g).pullback (S := S) (S' := S')
      (fun _ hx ↦ Submodule.add_mem _ (hf hx) (hg hx)) n x =
        f.pullback hf n x + g.pullback hg n x := by
  obtain ⟨u, rfl⟩ := C'.cls_surjective S' n x
  rw [pullback_cls, pullback_cls, pullback_cls, ← map_add]
  congr 1
  exact Subtype.ext (LinearMap.ext fun x ↦ map_add u.1 _ _)

end Hom

/-- Two equivariant chain maps `f` and `g` induce the same map in equivariant cohomology if
`f + g = ∂K + K∂` for a map `K` of degree one that commutes with the involutions up to a homotopy
`L` of degree two, that is, `TK + KT = ∂L + L∂`, where `L` commutes with the involutions. -/
theorem pullback_eq_of_homotopy {C : InvolutiveComplex A} {C' : InvolutiveComplex B}
    {S : Submodule 𝔽₂ A} {S' : Submodule 𝔽₂ B} (f g : Hom C C')
    (hf : S ≤ S'.comap f.toLin) (hg : S ≤ S'.comap g.toLin) (K L : A →ₗ[𝔽₂] B)
    (hKS : S ≤ S'.comap K) (hLS : S ≤ S'.comap L)
    (hK1 : ∀ q, ∀ x ∈ C.gr q, K x ∈ C'.gr (q + 1)) (hL2 : ∀ q, ∀ x ∈ C.gr q, L x ∈ C'.gr (q + 2))
    (hK : ∀ x, C'.d (K x) + K (C.d x) = f.toLin x + g.toLin x)
    (hL : ∀ x, C'.d (L x) + L (C.d x) = C'.swap (K x) + K (C.swap x))
    (hLT : ∀ x, C'.swap (L x) = L (C.swap x)) (n : ℕ) (x : C'.Cohomology S' n) :
    f.pullback hf n x = g.pullback hg n x := by
  obtain ⟨u, rfl⟩ := C'.cls_surjective S' n x
  rw [Hom.pullback_cls, Hom.pullback_cls, cls_eq_cls]
  obtain ⟨⟨huS, hun⟩, hu⟩ := mem_cocycles.1 u.2
  refine ⟨u.1 ∘ₗ (K + L), ⟨fun x hx ↦ ?_, fun q hq x hx ↦ ?_⟩, LinearMap.ext fun x ↦ ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.add_apply, map_add, huS _ (hKS hx), huS _ (hLS hx),
      add_zero]
  · rw [LinearMap.comp_apply, LinearMap.add_apply, map_add, hun _ (by omega) _ (hK1 q x hx),
      hun _ (by omega) _ (hL2 q x hx), add_zero]
  · have h1 := congrArg u.1 (hK x)
    have h2 := congrArg u.1 (hL x)
    have h3 := hu (K x)
    have h4 := hu (L x)
    rw [hLT] at h4
    simp only [map_add] at h1 h2
    simp only [coboundary_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add,
      Hom.pullbackCocycles_apply_coe]
    have h5 : (2 : 𝔽₂) = 0 := rfl
    linear_combination h1 + h2 - h3 - h4 + u.1 (K (C.swap x)) * h5

/-! ### Multiplication by the generator of `H¹(BG)` -/

/-- The inclusion of the cocycles of degree `n` in those of degree `n + 1`. -/
@[simps]
def tMulCocycles (S : Submodule 𝔽₂ A) (n : ℕ) : C.cocycles S n →ₗ[𝔽₂] C.cocycles S (n + 1) where
  toFun u := ⟨u.1, cochains_mono (Nat.le_succ _) u.2.1, u.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The multiplication `H_G^n(C, S) → H_G^{n+1}(C, S)` by the generator `t` of `H¹(BG; 𝔽₂)`. -/
def tMul (S : Submodule 𝔽₂ A) (n : ℕ) : C.Cohomology S n →ₗ[𝔽₂] C.Cohomology S (n + 1) :=
  Submodule.mapQ _ _ (C.tMulCocycles S n) (by
    rintro ⟨_, _⟩ ⟨w, hw, rfl⟩
    exact ⟨w, cochains_mono (Nat.le_succ _) hw, rfl⟩)

@[simp]
theorem tMul_cls (S : Submodule 𝔽₂ A) (n : ℕ) (u : C.cocycles S n) :
    C.tMul S n (C.cls S n u) = C.cls S (n + 1) (C.tMulCocycles S n u) := rfl

/-- An invariant augmentation: a functional on the chains of degree zero, extended by zero to all
chains, that vanishes on boundaries and is invariant under the involution. -/
structure IsAugmentation (ε : A →ₗ[𝔽₂] 𝔽₂) : Prop where
  pos : ∀ q, 0 < q → ∀ x ∈ C.gr q, ε x = 0
  d : ∀ x, ε (C.d x) = 0
  swap : ∀ x, ε (C.swap x) = ε x

variable {C} in
theorem IsAugmentation.mem_cocycles {ε : A →ₗ[𝔽₂] 𝔽₂} (h : C.IsAugmentation ε) (n : ℕ) :
    ε ∈ C.cocycles ⊥ n :=
  InvolutiveComplex.mem_cocycles.2 ⟨⟨fun x hx ↦ by rw [(Submodule.mem_bot _).1 hx, map_zero],
    fun q hq ↦ h.pos q (by omega)⟩, fun x ↦ by rw [h.d, h.swap, add_self_zero]⟩

variable {C} in
/-- The class `tⁿ ∈ H_G^n(C)`: the pullback of the generator of `Hⁿ(BG; 𝔽₂)` along the augmentation
`ε`. It is represented by the cocycle `ε`, regarded as a cochain of degree `n`. -/
def tPow {ε : A →ₗ[𝔽₂] 𝔽₂} (h : C.IsAugmentation ε) (n : ℕ) : C.Cohomology ⊥ n :=
  C.cls ⊥ n ⟨ε, h.mem_cocycles n⟩

theorem tMul_tPow {ε : A →ₗ[𝔽₂] 𝔽₂} (h : C.IsAugmentation ε) (n : ℕ) :
    C.tMul ⊥ n (tPow h n) = tPow h (n + 1) := rfl

/-! ### Forgetting the action -/

/-- The evaluation of an equivariant class of degree `n` on a chain `z` of degree `n` with
`∂z = 0`, or more generally `∂z ∈ S`. This is the map from `H_G^n(C, S)` to the ordinary cohomology
`Hⁿ(C, S) = Hom(H_n(C, S), 𝔽₂)` that forgets the action. -/
def kronecker {S : Submodule 𝔽₂ A} {n : ℕ} {z : A} (hz : z ∈ C.gr n) (hd : C.d z ∈ S) :
    C.Cohomology S n →ₗ[𝔽₂] 𝔽₂ :=
  Submodule.liftQ _ ((LinearMap.applyₗ z).comp (C.cocycles S n).subtype) (by
    rintro ⟨_, _⟩ ⟨w, hw, rfl⟩
    change C.coboundary w z = 0
    rw [coboundary_apply, hw.1 _ hd, hw.2 n le_rfl z hz, hw.2 n le_rfl _ (C.swap_mem n z hz)]
    rfl)

@[simp]
theorem kronecker_cls {S : Submodule 𝔽₂ A} {n : ℕ} {z : A} (hz : z ∈ C.gr n) (hd : C.d z ∈ S)
    (u : C.cocycles S n) : C.kronecker hz hd (C.cls S n u) = u.1 z := rfl

/-- The evaluation vanishes on boundaries. -/
theorem kronecker_boundary {S : Submodule 𝔽₂ A} {n : ℕ} {y : A} (hy : y ∈ C.gr (n + 1))
    (hd : C.d (C.d y) ∈ S) (x : C.Cohomology S n) : C.kronecker (C.d_mem n y hy) hd x = 0 := by
  obtain ⟨u, rfl⟩ := C.cls_surjective S n x
  obtain ⟨⟨-, hun⟩, hu⟩ := mem_cocycles.1 u.2
  rw [kronecker_cls, hu, hun _ (Nat.lt_succ_self n) y hy,
    hun _ (Nat.lt_succ_self n) _ (C.swap_mem _ y hy), add_zero]

end InvolutiveComplex

end TopComb.EquivariantDiagonal
