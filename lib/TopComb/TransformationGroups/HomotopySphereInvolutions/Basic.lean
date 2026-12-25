module

public import TopComb.TransformationGroups.SphereInvolutions.Basic
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Smooth involutions of homotopy spheres: equivalence, `L`-equivalence and connected sums

Bredon, *Introduction to Compact Transformation Groups*, Section VI.8 (p. 340). The definitions of
pp. 338–339 for the sphere, with a closed smooth manifold in place of `Sⁿ`.

* `TopComb.SmoothInvolution n k M`: a smooth involution of the `n`-manifold `M` with nonempty
  fixed set of dimension `k`, an orientation of `M` and an orientation of the fixed set;
* `TopComb.SmoothInvolution.Equivalent`: the relation `≈` of equivariant diffeomorphism preserving
  both orientations, `TopComb.SmoothInvolution.neg`: the object with the opposite orientations;
* `TopComb.SmoothInvolution.LEquivalent`: the relation of `L`-equivalence, by a smooth involution
  of `M × [0, 1]`;
* `TopComb.SmoothInvolution.IsPositiveChart`, `TopComb.SmoothInvolution.IsConnectedSum A B C`:
  invariant charts, and connected sums along invariant charts;
* `TopComb.HomotopySphereInvolution n k`: the objects of the group `Θ_kⁿ`: closed smooth manifolds
  homotopy equivalent to `Sⁿ` with such an involution;
* `TopComb.SphereInvolution.toSmoothInvolution`: the objects of `Φ_kⁿ`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

/-- **Smooth involutions of an `n`-manifold `M` with fixed set of dimension `k`**: a smooth
involution of `M` with nonempty fixed set, an orientation of `M` and an orientation of the fixed set
as a manifold of dimension `k` (Bredon, *Introduction to Compact Transformation Groups*, p. 338,
for `M = Sⁿ`, and p. 340). -/
structure SmoothInvolution (n k : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] where
  /-- The involution. -/
  toFun : M → M
  contMDiff : ContMDiff (𝓡 n) (𝓡 n) ∞ toFun
  involutive : Function.Involutive toFun
  exists_apply_eq : ∃ x, toFun x = x
  /-- The orientation of the manifold. -/
  orientation : FixedOrientation (𝓡 n) (id : M → M) n
  /-- The orientation of the fixed set. -/
  fixedOrientation : FixedOrientation (𝓡 n) toFun k

namespace SmoothInvolution

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc n) N]
  [IsManifold (𝓡 n) ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (Euc n) P]
  [IsManifold (𝓡 n) ∞ P]

instance : CoeFun (SmoothInvolution n k M) fun _ => M → M := ⟨toFun⟩

/-- **Equivariant orientation-preserving embeddings** on a set `U`: `j` is a local diffeomorphism at
the points of `U`, injective on `U`, it commutes there with the involutions and preserves the
orientations of the manifolds and of the fixed sets. -/
structure IsEmbeddingOn (A : SmoothInvolution n k M) (B : SmoothInvolution n k N) (U : Set M)
    (j : M → N) : Prop where
  isLocalDiffeomorphAt : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j x
  injOn : InjOn j U
  apply_eq : ∀ x ∈ U, j (A x) = B (j x)
  positive : ∀ x ∈ U, ∀ b, A.orientation.Positive x b →
    B.orientation.Positive (j x) fun i => mfderiv (𝓡 n) (𝓡 n) j x (b i)
  fixedPositive : ∀ x ∈ U, ∀ b, A.fixedOrientation.Positive x b →
    B.fixedOrientation.Positive (j x) fun i => mfderiv (𝓡 n) (𝓡 n) j x (b i)

/-- A diffeomorphism that commutes with the involutions and preserves the orientations of the
manifolds and of the fixed sets. -/
structure IsEquivalence (A : SmoothInvolution n k M) (B : SmoothInvolution n k N)
    (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) : Prop where
  apply_eq : ∀ x, h (A x) = B (h x)
  preserves : A.orientation.Preserves B.orientation h
  preserves_fixed : A.fixedOrientation.Preserves B.fixedOrientation h

/-- **The relation `≈`** (Bredon, *Introduction to Compact Transformation Groups*, pp. 338, 340):
there is an equivariant diffeomorphism that preserves the orientations of the manifolds and of the
fixed sets. -/
def Equivalent (A : SmoothInvolution n k M) (B : SmoothInvolution n k N) : Prop :=
  ∃ h, A.IsEquivalence B h

/-- **The opposite object** `-(Σ, T, F) = (-Σ, T, -F)`: both orientations are reversed. -/
def neg [NeZero n] [NeZero k] (A : SmoothInvolution n k M) : SmoothInvolution n k M :=
  { A with
    orientation := A.orientation.reverse
    fixedOrientation := A.fixedOrientation.reverse }

/-- **Invariant charts at a fixed point.** A diffeomorphism `e` of `ℝⁿ` onto an open set of `M`
that commutes with the linear involution of `ℝⁿ` and the given involution and that preserves the
orientations of the manifolds and of the fixed sets. -/
structure IsPositiveChart (A : SmoothInvolution n k M) (e : Euc n → M) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e
  injective : Function.Injective e
  apply_eq : ∀ v, e (linInvolution n k v) = A (e v)
  positive : ∀ v, A.orientation.Positive (e v)
    fun i => mfderiv (𝓡 n) (𝓡 n) e v (stdFrame n n i : Euc n)
  fixedPositive : ∀ v, linInvolution n k v = v → A.fixedOrientation.Positive (e v)
    fun i => mfderiv (𝓡 n) (𝓡 n) e v (stdFrame n k i : Euc n)

/-- **Connected sums** (Bredon, *Introduction to Compact Transformation Groups*, pp. 338, 340). The
object `C` is the union of open invariant copies of the manifolds of `A` and `B` without the centre
of an invariant chart, which are glued along the punctured charts by the inversion. The embeddings
`j₁`, `j₂` of the two parts are equivariant and preserve the orientations. -/
def IsConnectedSum (A : SmoothInvolution n k M) (B : SmoothInvolution n k N)
    (C : SmoothInvolution n k P) : Prop :=
  ∃ (φ₁ : Euc n → M) (φ₂ : Euc n → N) (j₁ : M → P) (j₂ : N → P), A.IsPositiveChart φ₁ ∧
    B.IsPositiveChart φ₂ ∧ A.IsEmbeddingOn C {φ₁ 0}ᶜ j₁ ∧ B.IsEmbeddingOn C {φ₂ 0}ᶜ j₂ ∧
    (∀ v, v ≠ 0 → j₁ (φ₁ v) = j₂ (φ₂ (SphereInvolution.inversion n v))) ∧
    (∀ x y, x ≠ φ₁ 0 → y ≠ φ₂ 0 → j₁ x = j₂ y →
      ∃ v, v ≠ 0 ∧ φ₁ v = x ∧ φ₂ (SphereInvolution.inversion n v) = y) ∧
    j₁ '' {φ₁ 0}ᶜ ∪ j₂ '' {φ₂ 0}ᶜ = univ

/-- The derivative of the second coordinate of `M × [0, 1]` in the direction of a tangent vector. -/
def heightDeriv (p : M × Icc (0 : ℝ) 1) (ν : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) p) : ℝ :=
  mfderiv ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) (fun q : M × Icc (0 : ℝ) 1 => (q.2 : ℝ)) p ν

/-- **An end of a cylinder.** The involution `J` of `M × [0, 1]` with orientations `o` of
`M × [0, 1]` and `o'` of the fixed set restricts on `M × {i}` to an object equivalent to `A`, by a
diffeomorphism `h`: a positive frame of `A`, mapped by `h` and preceded by a vector that points in
the direction of the second coordinate, is positive for `o`, and likewise for the fixed sets. -/
def IsCylinderEnd (A : SmoothInvolution n k N) {J : M × Icc (0 : ℝ) 1 → M × Icc (0 : ℝ) 1}
    (o : FixedOrientation ((𝓡 n).prod (𝓡∂ 1)) (id : M × Icc (0 : ℝ) 1 → _) (n + 1))
    (o' : FixedOrientation ((𝓡 n).prod (𝓡∂ 1)) J (k + 1)) (i : Icc (0 : ℝ) 1) : Prop :=
  ∃ h : N ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M, (∀ x, J (h x, i) = (h (A x), i)) ∧
    (∀ x (b : Fin n → TangentSpace (𝓡 n) x) (ν : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (h x, i)),
      A.orientation.Positive x b → 0 < heightDeriv (h x, i) ν →
      o.Positive (h x, i) (Fin.cons ν fun j => (mfderiv (𝓡 n) (𝓡 n) h x (b j), 0))) ∧
    ∀ x (b : Fin k → TangentSpace (𝓡 n) x) (ν : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (h x, i)),
      A.fixedOrientation.Positive x b → 0 < heightDeriv (h x, i) ν →
      (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) J (h x, i) ν : Euc n × Euc 1) = ν →
      o'.Positive (h x, i) (Fin.cons ν fun j => (mfderiv (𝓡 n) (𝓡 n) h x (b j), 0))

/-- **`L`-equivalence** (Bredon, *Introduction to Compact Transformation Groups*, pp. 339, 340):
there is a smooth involution of `M × [0, 1]` that preserves the ends, with orientations of
`M × [0, 1]` and of the fixed set, that restricts to `A` on `M × {0}` and to `B` on `M × {1}`, up to
`≈` and with the compatible orientations. In terms of the orientations of the boundary, the end
`M × {0}` represents one of `A`, `-A` and the end `M × {1}` represents the opposite one of `B`,
`-B`. -/
def LEquivalent (A : SmoothInvolution n k M) (B : SmoothInvolution n k N) : Prop :=
  ∃ (J : M × Icc (0 : ℝ) 1 → M × Icc (0 : ℝ) 1)
    (o : FixedOrientation ((𝓡 n).prod (𝓡∂ 1)) (id : M × Icc (0 : ℝ) 1 → _) (n + 1))
    (o' : FixedOrientation ((𝓡 n).prod (𝓡∂ 1)) J (k + 1)),
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ J ∧ Function.Involutive J ∧
      A.IsCylinderEnd o o' 0 ∧ B.IsCylinderEnd o o' 1

end SmoothInvolution

/-- An object `(Sⁿ, T, Σᵏ)` of the group `Φ_kⁿ` as an involution of the manifold `Sⁿ`. -/
def SphereInvolution.toSmoothInvolution {n k : ℕ} (A : SphereInvolution n k) :
    SmoothInvolution n k (USph n) :=
  { A with }

/-- **Smooth involutions of homotopy spheres with fixed set of dimension `k`**: the objects of the
group `Θ_kⁿ` of Bredon, *Introduction to Compact Transformation Groups*, p. 340. A closed smooth
`n`-manifold homotopy equivalent to `Sⁿ`, a smooth involution with nonempty fixed set, an
orientation of the manifold and an orientation of the fixed set as a manifold of dimension `k`. -/
structure HomotopySphereInvolution (n k : ℕ) where
  /-- The manifold. -/
  Carrier : Type
  [topologicalSpace : TopologicalSpace Carrier]
  [chartedSpace : ChartedSpace (Euc n) Carrier]
  [isManifold : IsManifold (𝓡 n) ∞ Carrier]
  [t2Space : T2Space Carrier]
  [compactSpace : CompactSpace Carrier]
  nonempty_homotopyEquiv : Nonempty (ContinuousMap.HomotopyEquiv Carrier (USph n))
  /-- The involution with the orientations. -/
  involution : SmoothInvolution n k Carrier

namespace HomotopySphereInvolution

attribute [instance] topologicalSpace chartedSpace isManifold t2Space compactSpace

variable {n k : ℕ}

/-- **`L`-equivalence** of involutions of homotopy spheres `(Σ, T)`, `(Σ', T')`: there is a smooth
involution of `Σ × [0, 1]` that restricts to `(Σ, T)` and `(Σ', T')` on the ends, see
`TopComb.SmoothInvolution.LEquivalent`. -/
def LEquivalent (A B : HomotopySphereInvolution n k) : Prop :=
  A.involution.LEquivalent B.involution

/-- **Connected sums** of involutions of homotopy spheres, see
`TopComb.SmoothInvolution.IsConnectedSum`. -/
def IsConnectedSum (A B C : HomotopySphereInvolution n k) : Prop :=
  A.involution.IsConnectedSum B.involution C.involution

/-- **The opposite object**: both orientations are reversed. -/
def neg [NeZero n] [NeZero k] (A : HomotopySphereInvolution n k) : HomotopySphereInvolution n k :=
  { A with involution := A.involution.neg }

end HomotopySphereInvolution

/-- An object `(Sⁿ, T, Σᵏ)` of the group `Φ_kⁿ` as an involution of a homotopy sphere. -/
def SphereInvolution.toHomotopySphereInvolution {n k : ℕ} (A : SphereInvolution n k) :
    HomotopySphereInvolution n k where
  Carrier := USph n
  nonempty_homotopyEquiv := ⟨.refl _⟩
  involution := A.toSmoothInvolution

/-- For involutions of `Sⁿ` the relation of `L`-equivalence is the one of
`TopComb.SphereInvolution.LEquivalent`. -/
theorem SphereInvolution.lEquivalent_toHomotopySphereInvolution {n k : ℕ}
    {A B : SphereInvolution n k} :
    A.toHomotopySphereInvolution.LEquivalent B.toHomotopySphereInvolution ↔ A.LEquivalent B :=
  Iff.rfl

end TopComb
