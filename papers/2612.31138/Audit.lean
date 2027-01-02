module

import HypercubeHalving.Defs
import HypercubeHalving.Equivariance
import HypercubeHalving.NorthFacing
import HypercubeHalving.Examples
import HypercubeHalving.Gauges
import HypercubeHalving.CubeFunctions
import HypercubeHalving.Main
import HypercubeHalving.Balls

/-! The statements of the results of arXiv:2612.31138, the definitions in them, and the axioms. -/
open HypercubeHalving TopComb

/--
info: def TopComb.Z2.Stiefel : ℕ → ℕ → Type :=
fun k n => TauCeti.finiteOrthonormalFrame ℝ k n
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Z2.Stiefel

/--
info: 'TopComb.Z2.Stiefel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.Stiefel

/--
info: def TopComb.Z2.Stiefel.vec : {k n : ℕ} → Z2.Stiefel k n → Fin k → Fin n → ℝ :=
fun {k n} f => ↑f
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Z2.Stiefel.vec

/--
info: 'TopComb.Z2.Stiefel.vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.Stiefel.vec

/--
info: def TopComb.Z2.Stiefel.flip : {k n : ℕ} → Finset (Fin k) → Z2.Stiefel k n → Z2.Stiefel k n
    :=
fun {k n} T f => ⟨fun i => if i ∈ T then -f.vec i else f.vec i, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Z2.Stiefel.flip

/--
info: 'TopComb.Z2.Stiefel.flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.Stiefel.flip

/--
info: def TopComb.Z2.Stiefel.negAt : {k n : ℕ} → Fin k → Z2.Stiefel k n → Z2.Stiefel k n :=
fun {k n} i f => Z2.Stiefel.flip {i} f
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Z2.Stiefel.negAt

/--
info: 'TopComb.Z2.Stiefel.negAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Z2.Stiefel.negAt

/--
info: def TopComb.MassPartition.NullHyperplanes : {d : ℕ} → MeasureTheory.Measure (EuclideanSpace
    ℝ (Fin d)) → Prop :=
fun {d} μ => ∀ (z : EuclideanSpace ℝ (Fin d)), z ≠ 0 → ∀ (b : ℝ), μ {x | inner ℝ x z = b} = 0
-/
#guard_msgs (whitespace := lax) in
#print TopComb.MassPartition.NullHyperplanes

/--
info: 'TopComb.MassPartition.NullHyperplanes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassPartition.NullHyperplanes

/--
info: @[reducible] def HypercubeHalving.E : ℕ → Type :=
fun d => EuclideanSpace ℝ (Fin d)
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.E

/--
info: 'HypercubeHalving.E' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.E

/--
info: @[reducible] def HypercubeHalving.Stiefel : ℕ → ℕ → Type :=
fun k d => Z2.Stiefel k d
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.Stiefel

/--
info: 'HypercubeHalving.Stiefel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.Stiefel

/--
info: def HypercubeHalving.frameMap : {k d : ℕ} → Stiefel k d → E k →ₗᵢ[ℝ] E d :=
fun {k d} v =>
  (((EuclideanSpace.basisFun (Fin k) ℝ).toBasis.constr ℝ) fun i =>
        WithLp.toLp 2 (Z2.Stiefel.vec v i)).isometryOfOrthonormal
    ⋯ ⋯
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.frameMap

/--
info: 'HypercubeHalving.frameMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.frameMap

/--
info: def HypercubeHalving.rotate : {k d : ℕ} → Stiefel k d → (E k ≃ₗᵢ[ℝ] E k) → Stiefel k d :=
fun {k d} v U => ⟨fun j => ((frameMap v) (U (EuclideanSpace.single j 1))).ofLp, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.rotate

/--
info: 'HypercubeHalving.rotate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.rotate

/--
info: structure HypercubeHalving.MassAssignment (k d : ℕ) : Type
number of parameters: 2
fields:
  HypercubeHalving.MassAssignment.toFun : Stiefel k d → MeasureTheory.FiniteMeasure (E k)
  HypercubeHalving.MassAssignment.continuous_toFun : Continuous self.toFun
  HypercubeHalving.MassAssignment.null : ∀ (v : Stiefel k d), MassPartition.NullHyperplanes
    ↑(self.toFun v)
  HypercubeHalving.MassAssignment.apply_rotate : ∀ (v : Stiefel k d) (U : E k ≃ₗᵢ[ℝ] E k) (A :
    Set (E k)),
      MeasurableSet A → ↑(self.toFun (rotate v U)) A = ↑(self.toFun v) (⇑U '' A)
constructor:
  HypercubeHalving.MassAssignment.mk {k d : ℕ} (toFun : Stiefel k d → MeasureTheory.FiniteMeasure
    (E k))
    (continuous_toFun : Continuous toFun) (null : ∀ (v : Stiefel k d),
    MassPartition.NullHyperplanes ↑(toFun v))
    (apply_rotate :
      ∀ (v : Stiefel k d) (U : E k ≃ₗᵢ[ℝ] E k) (A : Set (E k)),
        MeasurableSet A → ↑(toFun (rotate v U)) A = ↑(toFun v) (⇑U '' A)) :
    MassAssignment k d
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.MassAssignment

/--
info: 'HypercubeHalving.MassAssignment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.MassAssignment

/--
info: def HypercubeHalving.MassAssignment.onSubspace : {k d : ℕ} →
  MassAssignment k d → Submodule ℝ (E d) → MeasureTheory.Measure (E d) :=
fun {k d} μ L =>
  if h : ∃ v, (frameMap v).range = L then MeasureTheory.Measure.map ⇑(frameMap h.choose)
    ↑(μ.toFun h.choose) else 0
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.MassAssignment.onSubspace

/--
info: 'HypercubeHalving.MassAssignment.onSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.MassAssignment.onSubspace

/--
info: def HypercubeHalving.flip : {k : ℕ} → Fin k → E k ≃ₗᵢ[ℝ] E k :=
fun {k} i =>
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.flip

/--
info: 'HypercubeHalving.flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.flip

set_option pp.funBinderTypes true in
/--
info: def HypercubeHalving.IsHypercube : {d : ℕ} → Submodule ℝ (E d) → Set (E d) → Prop :=
fun {d : ℕ} (L : Submodule ℝ (E d)) (K : Set (E d)) =>
  ∃ (n : ℕ) (b : OrthonormalBasis (Fin n) ℝ ↥L) (c : ↥L) (r : ℝ),
    0 < r ∧ K = {x : E d | x ∈ L ∧ ∀ (i : Fin n), |inner ℝ (↑(b i)) (x - ↑c)| ≤ r}
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.IsHypercube

/--
info: 'HypercubeHalving.IsHypercube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.IsHypercube

set_option pp.funBinderTypes true in
/--
info: def HypercubeHalving.IsDegenerateHypercube : {d : ℕ} → Submodule ℝ (E d) → Set (E d) → Prop
    :=
fun {d : ℕ} (L : Submodule ℝ (E d)) (K : Set (E d)) =>
  ∃ (n : ℕ) (u : Fin n → E d) (a : Fin n → ℝ),
    (∀ (i : Fin n), u i ∈ L ∧ u i ≠ 0) ∧
      (Pairwise fun (i j : Fin n) => inner ℝ (u i) (u j) = 0) ∧
        K = {x : E d | x ∈ L ∧ ∀ (i : Fin n), a i ≤ inner ℝ (u i) x}
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.IsDegenerateHypercube

/--
info: 'HypercubeHalving.IsDegenerateHypercube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.IsDegenerateHypercube

set_option pp.funBinderTypes true in
/--
info: def HypercubeHalving.IsClosedHalfspace : {d : ℕ} → Submodule ℝ (E d) → Set (E d) → Prop :=
fun {d : ℕ} (L : Submodule ℝ (E d)) (K : Set (E d)) =>
  ∃ (u : E d) (a : ℝ), u ∈ L ∧ u ≠ 0 ∧ K = {x : E d | x ∈ L ∧ a ≤ inner ℝ u x}
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.IsClosedHalfspace

/--
info: 'HypercubeHalving.IsClosedHalfspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.IsClosedHalfspace

/--
info: HypercubeHalving.frameMap_apply {k d : ℕ} (v : Stiefel k d) (x : E k) :
  (frameMap v) x = ∑ i, x.ofLp i • WithLp.toLp 2 (Z2.Stiefel.vec v i)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.frameMap_apply

/--
info: 'HypercubeHalving.frameMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.frameMap_apply

/--
info: HypercubeHalving.frameMap_rotate {k d : ℕ} (v : Stiefel k d) (U : E k ≃ₗᵢ[ℝ] E k) (x : E k)
    :
  (frameMap (rotate v U)) x = (frameMap v) (U x)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.frameMap_rotate

/--
info: 'HypercubeHalving.frameMap_rotate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.frameMap_rotate

/--
info: HypercubeHalving.rotate_flip {k d : ℕ} (v : Stiefel k d) (i : Fin k) :
  rotate v (HypercubeHalving.flip i) = Z2.Stiefel.negAt i v
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.rotate_flip

/--
info: 'HypercubeHalving.rotate_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.rotate_flip

/--
info: HypercubeHalving.MassAssignment.onSubspace_range {k d : ℕ} (μ : MassAssignment k d) (v :
    Stiefel k d) :
  μ.onSubspace (frameMap v).range = MeasureTheory.Measure.map ⇑(frameMap v) ↑(μ.toFun v)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.MassAssignment.onSubspace_range

/--
info: 'HypercubeHalving.MassAssignment.onSubspace_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.MassAssignment.onSubspace_range

/--
info: HypercubeHalving.apply_rotate_of_inv {k d : ℕ} {μ : Stiefel k d →
    MeasureTheory.FiniteMeasure (E k)}
  (h :
    ∀ (v : Stiefel k d) (U : E k ≃ₗᵢ[ℝ] E k) (A : Set (E k)),
      MeasurableSet A → ↑(μ (rotate v U)) A = ↑(μ v) (⇑U⁻¹ '' A))
  (v : Stiefel k d) (U : E k ≃ₗᵢ[ℝ] E k) {A : Set (E k)} (hA : MeasurableSet A) : ↑(μ (rotate v
    U)) A = ↑(μ v) (⇑U '' A)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.apply_rotate_of_inv

/--
info: 'HypercubeHalving.apply_rotate_of_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.apply_rotate_of_inv

/--
info: def HypercubeHalving.north : (d : ℕ) → Fin (d + 1) → ℝ :=
fun d => Pi.single (Fin.last d) 1
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.north

/--
info: 'HypercubeHalving.north' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.north

/--
info: def HypercubeHalving.northFacing : (d : ℕ) → Set (Stiefel (d + 1) (d + 1)) :=
fun d => {p | north d ∈ Submodule.span ℝ {Z2.Stiefel.vec p 0, Z2.Stiefel.vec p (Fin.last d)}}
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.northFacing

/--
info: 'HypercubeHalving.northFacing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.northFacing

/--
info: def HypercubeHalving.negAt : {d : ℕ} → Fin (d + 1) → ↑(northFacing d) → ↑(northFacing d) :=
fun {d} i p => ⟨Z2.Stiefel.negAt i ↑p, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.negAt

/--
info: 'HypercubeHalving.negAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.negAt

/--
info: HypercubeHalving.theorem_2 {k d : ℕ} (hkd : k ≤ d) (g : Stiefel k d → (i : Fin k) → Fin (d
    - k + ↑i) → ℝ)
  (hg : Continuous g)
  (heq : ∀ (v : Stiefel k d) (i j : Fin k), g (Z2.Stiefel.negAt i v) j = if j = i then -g v j
    else g v j) : ∃ v, g v = 0
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.theorem_2

/--
info: 'HypercubeHalving.theorem_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.theorem_2

/--
info: HypercubeHalving.mem_northFacing_iff {d : ℕ} {p : Stiefel (d + 1) (d + 1)} :
  p ∈ northFacing d ↔ ∀ (i : Fin (d + 1)), i ≠ 0 → i ≠ Fin.last d → Z2.Stiefel.vec p i (Fin.last
    d) = 0
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.mem_northFacing_iff

/--
info: 'HypercubeHalving.mem_northFacing_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.mem_northFacing_iff

/--
info: HypercubeHalving.exists_zero_northFacing {d : ℕ} (q : ℕ → Fin (d + 1) → ℝ) (f :
    ↑(northFacing d) → Fin d → ℝ)
  (hf : Continuous f) (hodd : ∀ (p : ↑(northFacing d)), f (negAt 0 p) = -f p)
  (hinv : ∀ (p : ↑(northFacing d)) (i : Fin (d + 1)), i ≠ 0 → f (negAt i p) = f p) :
  ∃ p, f p = 0 ∧ ∀ (i : Fin (d + 1)) (j : ℕ), i ≠ Fin.last d → j + 1 < ↑i → Z2.Stiefel.vec (↑p) i
    ⬝ᵥ q j = 0
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.exists_zero_northFacing

/--
info: 'HypercubeHalving.exists_zero_northFacing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.exists_zero_northFacing

/--
info: HypercubeHalving.lemma_1 {d : ℕ} (q : Fin (d + 1) → Fin (d + 1) → ℝ) (f : ↑(northFacing d)
    → Fin d → ℝ)
  (hf : Continuous f) (hodd : ∀ (p : ↑(northFacing d)), f (negAt 0 p) = -f p)
  (hinv : ∀ (p : ↑(northFacing d)) (i : Fin (d + 1)), i ≠ 0 → f (negAt i p) = f p) :
  ∃ p, f p = 0 ∧ ∀ (i : Fin (d + 1)), q i ∈ Submodule.span ℝ (Z2.Stiefel.vec ↑p '' {j | j =
    Fin.last d ∨ ↑j ≤ ↑i + 1})
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.lemma_1

/--
info: 'HypercubeHalving.lemma_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.lemma_1

/--
info: HypercubeHalving.lemma_1_succ {d : ℕ} (q : Fin (d + 1) → Fin (d + 1) → ℝ) (f :
    ↑(northFacing d) → Fin d → ℝ)
  (hf : Continuous f) (hodd : ∀ (p : ↑(northFacing d)), f (negAt 0 p) = -f p)
  (hinv : ∀ (p : ↑(northFacing d)) (i : Fin (d + 1)), i ≠ 0 → f (negAt i p) = f p) :
  ∃ p, f p = 0 ∧ ∀ (i : Fin (d + 1)), i ≠ 0 → q i ∈ Submodule.span ℝ (Z2.Stiefel.vec ↑p '' {j | j
    = Fin.last d ∨ j ≤ i})
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.lemma_1_succ

/--
info: 'HypercubeHalving.lemma_1_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.lemma_1_succ

/--
info: HypercubeHalving.lemma_1_invariance_needed {d : ℕ} (hd : 1 ≤ d) :
  ∃ f, Continuous f ∧ (∀ (p : ↑(northFacing d)), f (negAt 0 p) = -f p) ∧ ∀ (p : ↑(northFacing
    d)), f p ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.lemma_1_invariance_needed

/--
info: 'HypercubeHalving.lemma_1_invariance_needed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.lemma_1_invariance_needed

/--
info: HypercubeHalving.lemma_1_index_sharp {d : ℕ} (hd : 2 ≤ d) :
  ∃ q₀ f,
    Continuous f ∧
      (∀ (p : ↑(northFacing d)), f (negAt 0 p) = -f p) ∧
        (∀ (p : ↑(northFacing d)) (i : Fin (d + 1)), i ≠ 0 → f (negAt i p) = f p) ∧
          ∀ (p : ↑(northFacing d)),
            f p = 0 → q₀ ∉ Submodule.span ℝ {Z2.Stiefel.vec (↑p) (Fin.last d), Z2.Stiefel.vec
    (↑p) 0}
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.lemma_1_index_sharp

/--
info: 'HypercubeHalving.lemma_1_index_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.lemma_1_index_sharp

/--
info: def HypercubeHalving.shifted : {m : ℕ} → ℝ → ℝ → E (m + 1) → E (m + 1) :=
fun {m} s t x => s • x - EuclideanSpace.single 0 t
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.shifted

/--
info: 'HypercubeHalving.shifted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.shifted

/--
info: structure HypercubeHalving.SignRules {m : ℕ} (φ : ℝ → ℝ → E (m + 1) → ℝ) : Prop
number of parameters: 2
fields:
  HypercubeHalving.SignRules.neg_fst : ∀ (s t : ℝ) (x : E (m + 1)), φ (-s) t
    ((HypercubeHalving.flip 0) x) = -φ s t x
  HypercubeHalving.SignRules.neg_snd : ∀ (s t : ℝ) (x : E (m + 1)), φ s (-t)
    ((HypercubeHalving.flip 0) x) = φ s t x
  HypercubeHalving.SignRules.flip_succ : ∀ (s t : ℝ) (x : E (m + 1)) (i : Fin (m + 1)),
      i ≠ 0 → φ s t ((HypercubeHalving.flip i) x) = φ s t x
constructor:
  HypercubeHalving.SignRules.mk {m : ℕ} {φ : ℝ → ℝ → E (m + 1) → ℝ}
    (neg_fst : ∀ (s t : ℝ) (x : E (m + 1)), φ (-s) t ((HypercubeHalving.flip 0) x) = -φ s t x)
    (neg_snd : ∀ (s t : ℝ) (x : E (m + 1)), φ s (-t) ((HypercubeHalving.flip 0) x) = φ s t x)
    (flip_succ : ∀ (s t : ℝ) (x : E (m + 1)) (i : Fin (m + 1)), i ≠ 0 → φ s t
    ((HypercubeHalving.flip i) x) = φ s t x) :
    SignRules φ
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.SignRules

/--
info: 'HypercubeHalving.SignRules' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.SignRules

/--
info: def HypercubeHalving.gaugeFun : {m : ℕ} → (E (m + 1) → ℝ) → ℝ → ℝ → E (m + 1) → ℝ :=
fun {m} N s t x => if s = 0 then -(t * x.ofLp 0) else (N (shifted s t x) - |t|) / s
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.gaugeFun

/--
info: 'HypercubeHalving.gaugeFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.gaugeFun

/--
info: HypercubeHalving.exists_halving_gauge {m d : ℕ} (hmd : m + 1 ≤ d) {N : E (m + 1) → ℝ}
  (hneg : ∀ (y : E (m + 1)), N (-y) = N y)
  (hflip : ∀ (i : Fin (m + 1)) (y : E (m + 1)), N ((HypercubeHalving.flip i) y) = N y)
  (hc : ContinuousOn (fun p => gaugeFun N p.1 p.2.1 p.2.2) {p | p.1 ^ 2 + p.2.1 ^ 2 = 1})
  (μ : Fin (d + 1) → MassAssignment (m + 1) d)
  (hnull :
    ∀ (i : Fin (d + 1)) (v : Stiefel (m + 1) d) (s t b : ℝ),
      s ^ 2 + t ^ 2 = 1 → ↑((μ i).toFun v) {x | gaugeFun N s t x = b} = 0)
  (L' : Submodule ℝ (E d)) (hL' : Module.finrank ℝ ↥L' = m) :
  ∃ v s t,
    L' ≤ (frameMap v).range ∧
      s ^ 2 + t ^ 2 = 1 ∧
        ((s = 0 ∧
            t ≠ 0 ∧
              ∃ a,
                ∀ (i : Fin (d + 1)),
                  (↑((μ i).toFun v)).real {x | a ≤ t * x.ofLp 0} = (↑((μ i).toFun v)).real
    Set.univ / 2) ∨
          (s ≠ 0 ∧
              ∃ ρ,
                ∀ (i : Fin (d + 1)),
                  (↑((μ i).toFun v)).real {x | N (shifted s t x) ≤ ρ} = (↑((μ i).toFun v)).real
    Set.univ / 2) ∨
            ∀ (i : Fin (d + 1)), (↑((μ i).toFun v)).real Set.univ = 0)
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.exists_halving_gauge

/--
info: 'HypercubeHalving.exists_halving_gauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.exists_halving_gauge

/--
info: def HypercubeHalving.cubeNorm : {m : ℕ} → E (m + 1) → ℝ :=
fun {m} y => ‖y.ofLp‖
-/
#guard_msgs (whitespace := lax) in
#print HypercubeHalving.cubeNorm

/--
info: 'HypercubeHalving.cubeNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.cubeNorm

/--
info: HypercubeHalving.setOf_cubeNorm_le {m : ℕ} {s t ρ : ℝ} (hs : s ≠ 0) (hρ : 0 < ρ) :
  {x | cubeNorm (shifted s t x) ≤ ρ} =
    {x | ∀ (i : Fin (m + 1)), |x.ofLp i - (EuclideanSpace.single 0 (t / s)).ofLp i| ≤ ρ / |s|}
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.setOf_cubeNorm_le

/--
info: 'HypercubeHalving.setOf_cubeNorm_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.setOf_cubeNorm_le

/--
info: HypercubeHalving.theorem_1_halfspace {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) (μ : Fin (d + 1)
    → MassAssignment k d)
  (L' : Submodule ℝ (E d)) (hL' : Module.finrank ℝ ↥L' = k - 1) :
  ∃ L K,
    Module.finrank ℝ ↥L = k ∧
      L' ≤ L ∧
        (IsHypercube L K ∨ IsClosedHalfspace L K) ∧
          ∀ (i : Fin (d + 1)), ((μ i).onSubspace L) K = ((μ i).onSubspace L) ↑L / 2
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.theorem_1_halfspace

/--
info: 'HypercubeHalving.theorem_1_halfspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.theorem_1_halfspace

/--
info: HypercubeHalving.theorem_1 {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) (μ : Fin (d + 1) →
    MassAssignment k d)
  (L' : Submodule ℝ (E d)) (hL' : Module.finrank ℝ ↥L' = k - 1) :
  ∃ L K,
    Module.finrank ℝ ↥L = k ∧
      L' ≤ L ∧
        (IsHypercube L K ∨ IsDegenerateHypercube L K) ∧
          ∀ (i : Fin (d + 1)), ((μ i).onSubspace L) K = ((μ i).onSubspace L) ↑L / 2
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.theorem_1

/--
info: 'HypercubeHalving.theorem_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.theorem_1

/--
info: HypercubeHalving.remark_balls {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) (μ : Fin (d + 1) →
    MassAssignment k d)
  (hac : ∀ (i : Fin (d + 1)) (v : Stiefel k d), (↑((μ i).toFun v)).AbsolutelyContinuous
    MeasureTheory.volume)
  (L' : Submodule ℝ (E d)) (hL' : Module.finrank ℝ ↥L' = k - 1) :
  ∃ L K,
    Module.finrank ℝ ↥L = k ∧
      L' ≤ L ∧
        ((∃ c ∈ L, ∃ r > 0, K = {x | x ∈ L ∧ ‖x - c‖ ≤ r}) ∨ IsClosedHalfspace L K) ∧
          ∀ (i : Fin (d + 1)), ((μ i).onSubspace L) K = ((μ i).onSubspace L) ↑L / 2
-/
#guard_msgs (whitespace := lax) in
#check HypercubeHalving.remark_balls

/--
info: 'HypercubeHalving.remark_balls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HypercubeHalving.remark_balls
