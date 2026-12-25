module

public import TopComb.TransformationGroups.SphereInvolutions.LocalMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Smooth involutions of spheres: equivalence, `L`-equivalence and connected sums

Bredon, *Introduction to Compact Transformation Groups*, Section VI.8 (pp. 337–340). The objects are
the smooth involutions of `Sⁿ` whose fixed set has dimension `k`, with an orientation of `Sⁿ` and
an orientation of the fixed set.

* `TopComb.SphereInvolution n k`: the objects `(Sⁿ, T, Σᵏ)`;
* `TopComb.SphereInvolution.Equivalent`: the relation `≈` of equivariant diffeomorphism preserving
  both orientations, `TopComb.SphereInvolution.neg`: the object with the opposite orientations;
* `TopComb.SphereInvolution.LEquivalent`: the relation of `L`-equivalence, by a smooth involution
  of `Sⁿ × [0, 1]`;
* `TopComb.SphereInvolution.IsPositiveChart`: invariant charts at a fixed point;
* `TopComb.SphereInvolution.IsConnectedSum A B C`: the object `C` is a connected sum of `A` and `B`
  along invariant charts;
* `TopComb.SphereInvolution.ExtendsOverDisc`: the restriction to `Sⁿ` of a smooth involution of
  `Dⁿ⁺¹`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module

open scoped Manifold ContDiff

namespace TopComb

/-- The euclidean space of dimension `n`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The unit sphere of dimension `n`. -/
abbrev USph (n : ℕ) : Type := sphere (0 : Euc (n + 1)) 1

instance fact_finrank_euc (n : ℕ) : Fact (finrank ℝ (Euc (n + 1)) = n + 1) := ⟨by simp⟩

/-- **The linear involution** of `ℝⁿ` that fixes the first `k` coordinates and changes the sign of
the other ones. -/
def linInvolution (n k : ℕ) : Euc n ≃ₗᵢ[ℝ] Euc n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin n =>
    if (i : ℕ) < k then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

@[simp] theorem linInvolution_apply {n k : ℕ} (v : Euc n) (i : Fin n) :
    linInvolution n k v i = if (i : ℕ) < k then v i else -v i := by
  change (if (i : ℕ) < k then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ) (v i) = _
  split_ifs <;> simp

@[simp] theorem linInvolution_linInvolution {n k : ℕ} (v : Euc n) :
    linInvolution n k (linInvolution n k v) = v := by
  ext i
  simp only [linInvolution_apply]
  split_ifs <;> simp

/-- The standard frame of the span of the first `k` coordinates. -/
def stdFrame (n k : ℕ) : Fin k → Euc n := fun i =>
  if h : (i : ℕ) < n then EuclideanSpace.single ⟨i, h⟩ 1 else 0

/-- **Constant orientations**: the orientation of the fixed set of a linear map given by a basis of
its fixed space. -/
def linearFixedOrientation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (L : E →L[ℝ] E) (c : Fin k → E) (hc : LinearIndependent ℝ c)
    (h : ∀ v, v ∈ Submodule.span ℝ (range c) ↔ L v = v) : FixedOrientation 𝓘(ℝ, E) L k where
  Positive x b := L x = x ∧ SameSide (E := E) b c
  apply_eq_of_positive h := h.1
  orientsNear x hx := by
    refine ⟨fun _ => c, fun i => ?_, .of_forall fun y hy => ⟨⟨hc, fun v => ?_⟩, fun b => ?_⟩⟩
    · exact ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp
        (Continuous.prodMk_left (X := E) (c i))).continuousAt
    · rw [mfderiv_eq_fderiv, L.fderiv]
      exact h v
    · exact and_iff_right hy

/-- **Smooth involutions of `Sⁿ` with fixed set of dimension `k`**: the objects `(Sⁿ, T, Σᵏ)` of
Bredon, *Introduction to Compact Transformation Groups*, Section VI.8 (p. 338): a smooth
involution of `Sⁿ` with nonempty fixed set, an orientation of `Sⁿ` and an orientation of the
fixed set as a manifold of dimension `k`. -/
structure SphereInvolution (n k : ℕ) where
  /-- The involution. -/
  toFun : USph n → USph n
  contMDiff : ContMDiff (𝓡 n) (𝓡 n) ∞ toFun
  involutive : Function.Involutive toFun
  exists_apply_eq : ∃ x, toFun x = x
  /-- The orientation of the sphere. -/
  orientation : FixedOrientation (𝓡 n) (id : USph n → USph n) n
  /-- The orientation of the fixed set. -/
  fixedOrientation : FixedOrientation (𝓡 n) toFun k

namespace SphereInvolution

variable {n k : ℕ}

instance : CoeFun (SphereInvolution n k) fun _ => USph n → USph n := ⟨toFun⟩

/-- **Equivariant orientation-preserving embeddings** on a set `U`: `j` is a local diffeomorphism at
the points of `U`, injective on `U`, it commutes there with the involutions and preserves the
orientations of the spheres and of the fixed sets. -/
structure IsEmbeddingOn (A B : SphereInvolution n k) (U : Set (USph n)) (j : USph n → USph n) :
    Prop where
  isLocalDiffeomorphAt : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j x
  injOn : InjOn j U
  apply_eq : ∀ x ∈ U, j (A x) = B (j x)
  positive : ∀ x ∈ U, ∀ b, A.orientation.Positive x b →
    B.orientation.Positive (j x) fun i => mfderiv (𝓡 n) (𝓡 n) j x (b i)
  fixedPositive : ∀ x ∈ U, ∀ b, A.fixedOrientation.Positive x b →
    B.fixedOrientation.Positive (j x) fun i => mfderiv (𝓡 n) (𝓡 n) j x (b i)

/-- A diffeomorphism that commutes with the involutions and preserves the orientations of the
spheres and of the fixed sets. -/
structure IsEquivalence (A B : SphereInvolution n k) (h : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) : Prop where
  apply_eq : ∀ x, h (A x) = B (h x)
  preserves : A.orientation.Preserves B.orientation h
  preserves_fixed : A.fixedOrientation.Preserves B.fixedOrientation h

/-- **The relation `≈`** (Bredon, *Introduction to Compact Transformation Groups*, p. 338): there is
an equivariant diffeomorphism that preserves the orientations of the spheres and of the fixed
sets. -/
def Equivalent (A B : SphereInvolution n k) : Prop := ∃ h, A.IsEquivalence B h

/-- **The opposite object** `-(Sⁿ, T, Σᵏ) = (-Sⁿ, T, -Σᵏ)`: both orientations are reversed. -/
def neg [NeZero n] [NeZero k] (A : SphereInvolution n k) : SphereInvolution n k :=
  { A with
    orientation := A.orientation.reverse
    fixedOrientation := A.fixedOrientation.reverse }

/-- **Invariant charts at a fixed point.** A diffeomorphism `e` of `ℝⁿ` onto an open set of `Sⁿ`
that commutes with the linear involution of `ℝⁿ` and the given involution and that preserves the
orientations of the manifolds and of the fixed sets. -/
structure IsPositiveChart (A : SphereInvolution n k) (e : Euc n → USph n) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e
  injective : Function.Injective e
  apply_eq : ∀ v, e (linInvolution n k v) = A (e v)
  positive : ∀ v, A.orientation.Positive (e v)
    fun i => mfderiv (𝓡 n) (𝓡 n) e v (stdFrame n n i : Euc n)
  fixedPositive : ∀ v, linInvolution n k v = v → A.fixedOrientation.Positive (e v)
    fun i => mfderiv (𝓡 n) (𝓡 n) e v (stdFrame n k i : Euc n)

/-- **The inversion** `v ↦ (-v₀, v₁, …) / |v|²` of `ℝⁿ ∖ {0}`; it preserves the orientations of `ℝⁿ`
and of the space of the first `k` coordinates. -/
def inversion (n : ℕ) (v : Euc n) : Euc n :=
  (‖v‖ ^ 2)⁻¹ • WithLp.toLp 2 fun i : Fin n => if (i : ℕ) = 0 then -v i else v i

/-- **Connected sums** (Bredon, *Introduction to Compact Transformation Groups*, p. 338). The object
`C` is the union of open invariant copies of `Sⁿ` without the centre of an invariant chart for
`A` and for `B`, which are glued along the punctured charts by the inversion. The embeddings `j₁`,
`j₂` of the two parts are equivariant and preserve the orientations. -/
def IsConnectedSum (A B C : SphereInvolution n k) : Prop :=
  ∃ (φ₁ φ₂ : Euc n → USph n) (j₁ j₂ : USph n → USph n), A.IsPositiveChart φ₁ ∧
    B.IsPositiveChart φ₂ ∧ A.IsEmbeddingOn C {φ₁ 0}ᶜ j₁ ∧ B.IsEmbeddingOn C {φ₂ 0}ᶜ j₂ ∧
    (∀ v, v ≠ 0 → j₁ (φ₁ v) = j₂ (φ₂ (inversion n v))) ∧
    (∀ x y, x ≠ φ₁ 0 → y ≠ φ₂ 0 → j₁ x = j₂ y → ∃ v, v ≠ 0 ∧ φ₁ v = x ∧ φ₂ (inversion n v) = y) ∧
    j₁ '' {φ₁ 0}ᶜ ∪ j₂ '' {φ₂ 0}ᶜ = univ

/-- The derivative of the second coordinate of `Sⁿ × [0, 1]` in the direction of a tangent
vector. -/
def heightDeriv {n : ℕ} (p : USph n × Icc (0 : ℝ) 1)
    (ν : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) p) : ℝ :=
  mfderiv ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) (fun q : USph n × Icc (0 : ℝ) 1 => (q.2 : ℝ)) p ν

/-- **An end of a cylinder.** The involution `J` of `Sⁿ × [0, 1]` with orientations `o` of
`Sⁿ × [0, 1]` and `o'` of the fixed set restricts on `Sⁿ × {i}` to an object equivalent to `A`, by a
diffeomorphism `h`: a positive frame of `A`, mapped by `h` and preceded by a vector that points in
the direction of the second coordinate, is positive for `o`, and likewise for the fixed sets. -/
def IsCylinderEnd (A : SphereInvolution n k) {J : USph n × Icc (0 : ℝ) 1 → USph n × Icc (0 : ℝ) 1}
    (o : FixedOrientation ((𝓡 n).prod (𝓡∂ 1)) (id : USph n × Icc (0 : ℝ) 1 → _) (n + 1))
    (o' : FixedOrientation ((𝓡 n).prod (𝓡∂ 1)) J (k + 1)) (i : Icc (0 : ℝ) 1) : Prop :=
  ∃ h : USph n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n, (∀ x, J (h x, i) = (h (A x), i)) ∧
    (∀ x (b : Fin n → TangentSpace (𝓡 n) x) (ν : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (h x, i)),
      A.orientation.Positive x b → 0 < heightDeriv (h x, i) ν →
      o.Positive (h x, i) (Fin.cons ν fun j => (mfderiv (𝓡 n) (𝓡 n) h x (b j), 0))) ∧
    ∀ x (b : Fin k → TangentSpace (𝓡 n) x) (ν : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (h x, i)),
      A.fixedOrientation.Positive x b → 0 < heightDeriv (h x, i) ν →
      (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) J (h x, i) ν : Euc n × Euc 1) = ν →
      o'.Positive (h x, i) (Fin.cons ν fun j => (mfderiv (𝓡 n) (𝓡 n) h x (b j), 0))

/-- **`L`-equivalence** (Bredon, *Introduction to Compact Transformation Groups*, p. 338): there is
a smooth involution of `Sⁿ × [0, 1]` that preserves the ends, with orientations of `Sⁿ × [0, 1]` and
of the fixed set, that restricts to `A` on `Sⁿ × {0}` and to `B` on `Sⁿ × {1}`, up to `≈` and with
the compatible orientations. In terms of the orientations of the boundary, the end `Sⁿ × {0}`
represents one of `A`, `-A` and the end `Sⁿ × {1}` represents the opposite one of `B`, `-B`. -/
def LEquivalent (A B : SphereInvolution n k) : Prop :=
  ∃ (J : USph n × Icc (0 : ℝ) 1 → USph n × Icc (0 : ℝ) 1)
    (o : FixedOrientation ((𝓡 n).prod (𝓡∂ 1)) (id : USph n × Icc (0 : ℝ) 1 → _) (n + 1))
    (o' : FixedOrientation ((𝓡 n).prod (𝓡∂ 1)) J (k + 1)),
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ J ∧ Function.Involutive J ∧
      A.IsCylinderEnd o o' 0 ∧ B.IsCylinderEnd o o' 1

/-- **Involutions that extend over the disc**: the involution of `Sⁿ` is the restriction of a smooth
involution of `Dⁿ⁺¹`. -/
def ExtendsOverDisc (A : SphereInvolution n k) : Prop :=
  ∃ T : Euc (n + 1) → Euc (n + 1), ContDiffOn ℝ ∞ T (closedBall 0 1) ∧
    MapsTo T (closedBall 0 1) (closedBall 0 1) ∧ (∀ y ∈ closedBall 0 1, T (T y) = y) ∧
    ∀ x : USph n, T x = A x

end SphereInvolution

end TopComb
