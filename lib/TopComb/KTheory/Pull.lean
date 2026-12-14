module

public import TopComb.KTheory.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

/-!
# Functoriality, homotopy invariance and rank

A continuous map `f : X → Y` pulls families of projections back, `P ↦ P ∘ f`, which induces a ring
homomorphism `pull f : K Y →+* K X`; it depends only on the homotopy class of `f` when `X` is
compact (Atiyah, *K-Theory*, §1.4, §2.1). The rank `rank (P x)` at a point is a ring
homomorphism `K X →+* ℤ`; it equals the trace of `P x`, and it does not depend on the point when
`X` is connected. The reduced group `K̃ X` at a base point is the kernel of the rank there.

* `TopComb.KTheory.pull`, `TopComb.KTheory.pull_toK`, `TopComb.KTheory.pull_id`,
  `TopComb.KTheory.pull_comp`;
* `TopComb.KTheory.pull_eq_of_homotopic`: homotopy invariance;
* `TopComb.KTheory.K.rankAt`, `TopComb.KTheory.K.rankAt_toK`,
  `TopComb.KTheory.K.rankAt_eq_rankAt`: the rank, constant on connected spaces;
* `TopComb.KTheory.Ktilde`: the reduced K-group at a base point.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Algebra Topology
open scoped Kronecker ComplexOrder

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem MvNEquiv.comp {ι κ : Type*} [Fintype ι] [Fintype κ] {p : Y → Matrix ι ι ℂ}
    {q : Y → Matrix κ κ ℂ} (h : MvNEquiv p q) (f : C(X, Y)) :
    MvNEquiv (fun x => p (f x)) (fun x => q (f x)) := by
  obtain ⟨hp, hq, v, hc, h1, h2⟩ := h
  exact ⟨fun x => hp (f x), fun x => hq (f x), fun x => v (f x), hc.comp f.continuous,
    fun x => h1 (f x), fun x => h2 (f x)⟩

namespace Proj

variable {N M : ℕ}

theorem comp_blockSum (P : Proj Y N) (Q : Proj Y M) (f : C(X, Y)) :
    (P.blockSum Q).comp f = (P.comp f).blockSum (Q.comp f) := rfl

theorem comp_kron (P : Proj Y N) (Q : Proj Y M) (f : C(X, Y)) :
    (P.kron Q).comp f = (P.comp f).kron (Q.comp f) := rfl

theorem comp_id (P : Proj X N) : P.comp (ContinuousMap.id X) = P := rfl

theorem comp_comp (P : Proj Z N) (g : C(Y, Z)) (f : C(X, Y)) :
    (P.comp g).comp f = P.comp (g.comp f) := rfl

end Proj

/-- Pullback of classes of families of projections. -/
def Vect.pull (f : C(X, Y)) : Vect Y →+* Vect X where
  toFun := Quotient.map (fun a => ⟨a.1, a.2.comp f⟩) fun _ _ h => MvNEquiv.comp h f
  map_one' := rfl
  map_mul' a b := by
    induction a using Vect.ind; induction b using Vect.ind; rfl
  map_zero' := rfl
  map_add' a b := by
    induction a using Vect.ind; induction b using Vect.ind; rfl

theorem Vect.pull_toVect {N : ℕ} (f : C(X, Y)) (P : Proj Y N) :
    Vect.pull f P.toVect = (P.comp f).toVect := rfl

/-- The ring homomorphism `K Y →+* K X` induced by a continuous map `f : X → Y`. -/
def pull (f : C(X, Y)) : K Y →+* K X := K.liftRingHom (Vect.toK.comp (Vect.pull f))

@[simp]
theorem pull_toK {N : ℕ} (f : C(X, Y)) (P : Proj Y N) : pull f P.toK = (P.comp f).toK :=
  K.liftRingHom_toK _ _

theorem pull_id : pull (ContinuousMap.id X) = RingHom.id (K X) :=
  K.ringHom_ext fun P => by rw [pull_toK, Proj.comp_id, RingHom.id_apply]

theorem pull_comp (g : C(Y, Z)) (f : C(X, Y)) : pull (g.comp f) = (pull f).comp (pull g) :=
  K.ringHom_ext fun P => by
    rw [RingHom.comp_apply, pull_toK, pull_toK, pull_toK, Proj.comp_comp]

/-- Homotopy invariance: homotopic maps from a compact space induce the same homomorphism. -/
theorem pull_eq_of_homotopic [CompactSpace X] {f g : C(X, Y)} (h : f.Homotopic g) :
    pull f = pull g :=
  K.ringHom_ext fun P => by
    rw [pull_toK, pull_toK]
    exact (P.homotopic_comp_of_homotopic h).toK_eq

/-! ### Trace and rank -/

theorem trace_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (a : Matrix ι ι ℂ) :
    (reindex e e a).trace = a.trace := by
  simp only [trace, diag, reindex_apply, submatrix_apply]
  exact e.symm.sum_comp fun i => a i i

theorem trace_fromBlocks_zero {ι κ : Type*} [Fintype ι] [Fintype κ] (a : Matrix ι ι ℂ)
    (b : Matrix κ κ ℂ) : (Matrix.fromBlocks a 0 0 b).trace = a.trace + b.trace := by
  simp [trace, Fintype.sum_sum_type]

/-- The trace of an idempotent matrix is its rank. -/
theorem trace_eq_rank {N : ℕ} {p : Mat N} (hp : p * p = p) : p.trace = (p.rank : ℂ) := by
  rw [← Matrix.trace_toLin'_eq]
  have hidem : IsIdempotentElem (Matrix.toLin' p) := by
    show Matrix.toLin' p * Matrix.toLin' p = Matrix.toLin' p
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hp]
  rw [(LinearMap.IsIdempotentElem.isProj_range _ hidem).trace]
  rfl

namespace Proj

variable {N M : ℕ}

theorem trace_blockSum (P : Proj X N) (Q : Proj X M) (x : X) :
    (P.blockSum Q x).trace = (P x).trace + (Q x).trace := by
  rw [blockSum_apply, trace_reindex, trace_fromBlocks_zero]

theorem trace_kron (P : Proj X N) (Q : Proj X M) (x : X) :
    (P.kron Q x).trace = (P x).trace * (Q x).trace := by
  rw [kron_apply, trace_reindex, trace_kronecker]

theorem rank_eq_of_mvnEquiv {P : Proj X N} {Q : Proj X M} (h : MvNEquiv P Q) (x : X) :
    (P x).rank = (Q x).rank := by
  obtain ⟨-, -, v, -, h1, h2⟩ := h
  rw [← h1, ← h2, rank_conjTranspose_mul_self, rank_self_mul_conjTranspose]

theorem rank_blockSum (P : Proj X N) (Q : Proj X M) (x : X) :
    (P.blockSum Q x).rank = (P x).rank + (Q x).rank := by
  have h := trace_blockSum P Q x
  rw [trace_eq_rank ((P.blockSum Q).mul_self x), trace_eq_rank (P.mul_self x),
    trace_eq_rank (Q.mul_self x)] at h
  exact_mod_cast h

theorem rank_kron (P : Proj X N) (Q : Proj X M) (x : X) :
    (P.kron Q x).rank = (P x).rank * (Q x).rank := by
  have h := trace_kron P Q x
  rw [trace_eq_rank ((P.kron Q).mul_self x), trace_eq_rank (P.mul_self x),
    trace_eq_rank (Q.mul_self x)] at h
  exact_mod_cast h

theorem rank_one (N : ℕ) (x : X) : (Proj.one X N x).rank = N := by
  rw [one_apply, Matrix.rank_one, Fintype.card_fin]

open scoped Matrix.Norms.L2Operator in
/-- The rank of a family of projections is locally constant. -/
theorem isLocallyConstant_rank (P : Proj X N) : IsLocallyConstant fun x => (P x).rank := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun y => ‖P y - P x‖ := by have := P.continuous; fun_prop
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
    (show ‖P x - P x‖ < 1 / 2 by simp)] with y hy
  obtain ⟨h1, h2⟩ := polarIso_spec (P.mul_self y) (P.mul_self x) (P.conjTranspose_eq y)
    (P.conjTranspose_eq x) hy.le
  have e1 := rank_conjTranspose_mul_self (polarIso (P y) (P x))
  have e2 := rank_self_mul_conjTranspose (polarIso (P y) (P x))
  rw [h1] at e1
  rw [h2] at e2
  show (P y).rank = (P x).rank
  rw [e1, e2]

/-- On a connected space the rank of a family of projections is constant. -/
theorem rank_apply_eq [PreconnectedSpace X] (P : Proj X N) (x y : X) :
    (P x).rank = (P y).rank :=
  P.isLocallyConstant_rank.apply_eq_of_preconnectedSpace x y

end Proj

/-- The rank at a point, on classes of families of projections. -/
def Vect.rankAt (x : X) : Vect X →+* ℕ where
  toFun := Quotient.lift (fun a => (a.2 x).rank) fun _ _ h => Proj.rank_eq_of_mvnEquiv h x
  map_one' := Proj.rank_one 1 x
  map_mul' a b := by
    induction a using Vect.ind; induction b using Vect.ind
    exact Proj.rank_kron _ _ x
  map_zero' := Proj.rank_one 0 x
  map_add' a b := by
    induction a using Vect.ind; induction b using Vect.ind
    exact Proj.rank_blockSum _ _ x

/-- The rank at a point, `K X →+* ℤ`. -/
def K.rankAt (x : X) : K X →+* ℤ := K.liftRingHom ((Nat.castRingHom ℤ).comp (Vect.rankAt x))

@[simp]
theorem K.rankAt_toK (x : X) {N : ℕ} (P : Proj X N) : K.rankAt x P.toK = ((P x).rank : ℤ) :=
  K.liftRingHom_toK _ _

/-- On a connected space the rank does not depend on the point. -/
theorem K.rankAt_eq_rankAt [PreconnectedSpace X] (x y : X) : K.rankAt (X := X) x = K.rankAt y :=
  K.ringHom_ext fun P => by rw [K.rankAt_toK, K.rankAt_toK, P.rank_apply_eq x y]

theorem K.rankAt_pull (f : C(X, Y)) (x : X) (a : K Y) : K.rankAt x (pull f a) = K.rankAt (f x) a :=
  DFunLike.congr_fun (K.ringHom_ext (f := (K.rankAt x).comp (pull f)) (g := K.rankAt (f x))
    fun P => by rw [RingHom.comp_apply, pull_toK, K.rankAt_toK, K.rankAt_toK]; rfl) a

/-- The reduced K-group at a base point: classes of virtual rank zero there. -/
def Ktilde (x₀ : X) : Ideal (K X) := RingHom.ker (K.rankAt x₀)

theorem mem_Ktilde {x₀ : X} {a : K X} : a ∈ Ktilde x₀ ↔ K.rankAt x₀ a = 0 := RingHom.mem_ker

end TopComb.KTheory
