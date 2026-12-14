module

public import TopComb.KTheory.Monoid
public import TopComb.KTheory.Polar
public import TauCeti.RingTheory.GrothendieckRing

@[expose] public section

/-!
# The K-ring of a space

`K X` is the Grothendieck ring of the semiring `TopComb.KTheory.Vect X` of Murray–von Neumann
classes of continuous families of projections (Atiyah, *K-Theory*, §2.1): for compact Hausdorff
`X`, complex topological K-theory `K⁰(X)`. Its elements are differences `[P] - [Q]`, and in fact
`[P] - n` with `n = [1_n]` the class of a trivial bundle, since `[Q] + [1 - Q] = n`. Two classes
are equal iff the families are equivalent after adding a trivial summand. On a compact space
homotopic families have equal classes. The ring structure and its universal property are
TauCeti's Grothendieck ring of a semiring (`TauCeti/RingTheory/GrothendieckRing.lean`).

* `TopComb.KTheory.K X`, its commutative ring structure, `TopComb.KTheory.Proj.toK`;
* `TopComb.KTheory.grothendieck_of_eq_of_iff`: `of a = of b ↔ ∃ c, c + a = c + b` in a
  Grothendieck group;
* `TopComb.KTheory.Proj.toK_blockSum`, `TopComb.KTheory.Proj.toK_kron`,
  `TopComb.KTheory.Proj.toK_one`, `TopComb.KTheory.Proj.toK_compl`;
* `TopComb.KTheory.Proj.toK_eq_toK_iff`: `[P] = [Q]` iff `P ⊕ 1_n ~ Q ⊕ 1_n` for some `n`;
* `TopComb.KTheory.Proj.Homotopic.toK_eq`: homotopy invariance;
* `TopComb.KTheory.K.exists_eq_toK_sub_natCast`: every class is `[P] - n`.
-/

noncomputable section

namespace TopComb.KTheory

/-- Equality in the Grothendieck group of an additive monoid: `of a = of b` iff `c + a = c + b`
for some `c`. -/
theorem grothendieck_of_eq_of_iff {S : Type*} [AddCommMonoid S] {a b : S} :
    (Algebra.GrothendieckAddGroup.of a : Algebra.GrothendieckAddGroup S) =
        Algebra.GrothendieckAddGroup.of b ↔ ∃ c : S, c + a = c + b := by
  rw [Algebra.GrothendieckAddGroup.of]
  simp [AddSubmonoid.LocalizationMap.eq_iff_exists]

open Matrix Algebra

variable {X : Type*} [TopologicalSpace X]

/-- Complex topological K-theory `K⁰(X)`: the Grothendieck ring of classes of families of
projections. -/
def K (X : Type*) [TopologicalSpace X] : Type _ := GrothendieckAddGroup (Vect X)

instance K.instCommRing : CommRing (K X) :=
  inferInstanceAs (CommRing (GrothendieckAddGroup (Vect X)))

/-- The ring homomorphism from classes of families of projections to `K X`. -/
def Vect.toK : Vect X →+* K X := GrothendieckAddGroup.ofRingHom

/-- The class `[P] ∈ K X` of a family of projections. -/
def Proj.toK {N : ℕ} (P : Proj X N) : K X := Vect.toK P.toVect

theorem Vect.toK_apply (a : Vect X) : Vect.toK a = GrothendieckAddGroup.of a :=
  GrothendieckAddGroup.ofRingHom_apply a

namespace K

theorem exists_eq_sub (x : K X) : ∃ a b : Vect X, x = Vect.toK a - Vect.toK b := by
  obtain ⟨a, b, h⟩ := GrothendieckAddGroup.exists_eq_sub_of (M := Vect X) x
  exact ⟨a, b, by rw [Vect.toK_apply, Vect.toK_apply]; exact h⟩

theorem ringHom_ext {R : Type*} [Ring R] {f g : K X →+* R}
    (h : ∀ {N : ℕ} (P : Proj X N), f P.toK = g P.toK) : f = g :=
  GrothendieckAddGroup.ringHom_ext (S := Vect X) fun a => by
    induction a using Vect.ind with
    | h N P => rw [← Vect.toK_apply]; exact h P

theorem addMonoidHom_ext {A : Type*} [AddCommGroup A] {f g : K X →+ A}
    (h : ∀ {N : ℕ} (P : Proj X N), f P.toK = g P.toK) : f = g :=
  GrothendieckAddGroup.addHom_ext (M := Vect X) fun a => by
    induction a using Vect.ind with
    | h N P => rw [← Vect.toK_apply]; exact h P

/-- A ring homomorphism from `Vect X` to a ring extends to `K X`. -/
def liftRingHom {R : Type*} [Ring R] (f : Vect X →+* R) : K X →+* R :=
  GrothendieckAddGroup.liftRingHom (S := Vect X) f

@[simp]
theorem liftRingHom_toK {R : Type*} [Ring R] (f : Vect X →+* R) (a : Vect X) :
    liftRingHom f (Vect.toK a) = f a := by
  rw [Vect.toK_apply]
  exact GrothendieckAddGroup.liftRingHom_apply_of (S := Vect X) f a

end K

namespace Proj

variable {N M : ℕ}

theorem toK_blockSum (P : Proj X N) (Q : Proj X M) :
    (P.blockSum Q).toK = P.toK + Q.toK := by
  rw [toK, toVect_blockSum, map_add]; rfl

theorem toK_kron (P : Proj X N) (Q : Proj X M) : (P.kron Q).toK = P.toK * Q.toK := by
  rw [toK, toVect_kron, map_mul]; rfl

theorem toK_zero (N : ℕ) : (Proj.zero X N).toK = 0 := by
  rw [toK, toVect_zero, map_zero]

theorem toK_one (N : ℕ) : (Proj.one X N).toK = (N : K X) := by
  rw [toK, toVect_one_eq_natCast, map_natCast]

theorem toK_eq_of_mvnEquiv {P : Proj X N} {Q : Proj X M} (h : MvNEquiv P Q) : P.toK = Q.toK := by
  rw [toK, toK, toVect_eq_toVect h]

theorem toK_compl (P : Proj X N) : P.compl.toK = (N : K X) - P.toK := by
  rw [eq_sub_iff_add_eq', ← toK_blockSum, ← toK_one]
  exact toK_eq_of_mvnEquiv (mvnEquiv_blockSum_compl P).symm

/-- Homotopy invariance: on a compact space, homotopic families have the same class. -/
theorem Homotopic.toK_eq [CompactSpace X] {P Q : Proj X N} (h : P.Homotopic Q) :
    P.toK = Q.toK :=
  toK_eq_of_mvnEquiv h.mvnEquiv

theorem StablyHomotopic.toK_eq [CompactSpace X] {P : Proj X N} {Q : Proj X M}
    (h : StablyHomotopic P Q) : P.toK = Q.toK :=
  toK_eq_of_mvnEquiv (stablyHomotopic_iff_mvnEquiv.mp h)

/-- Two families of projections have the same class in `K X` iff they become equivalent after
adding a trivial summand. -/
theorem toK_eq_toK_iff {P : Proj X N} {Q : Proj X M} :
    P.toK = Q.toK ↔ ∃ n, MvNEquiv (P.blockSum (Proj.one X n)) (Q.blockSum (Proj.one X n)) := by
  constructor
  · intro h
    rw [toK, toK, Vect.toK_apply, Vect.toK_apply] at h
    obtain ⟨c, hc⟩ := (grothendieck_of_eq_of_iff (S := Vect X)).mp h
    induction c using Vect.ind with
    | h L R =>
      refine ⟨L, toVect_eq_toVect_iff.mp ?_⟩
      rw [toVect_blockSum, toVect_blockSum, toVect_one_eq_natCast, ← toVect_add_compl R]
      calc P.toVect + (R.toVect + R.compl.toVect) = R.compl.toVect + (R.toVect + P.toVect) := by
            abel
        _ = R.compl.toVect + (R.toVect + Q.toVect) := by rw [hc]
        _ = Q.toVect + (R.toVect + R.compl.toVect) := by abel
  · rintro ⟨n, h⟩
    have := toK_eq_of_mvnEquiv h
    rw [toK_blockSum, toK_blockSum] at this
    exact add_right_cancel this

end Proj

namespace K

/-- Every element of `K X` is `[P] - n` for a family of projections `P` and `n ∈ ℕ`. -/
theorem exists_eq_toK_sub_natCast (x : K X) :
    ∃ (N : ℕ) (P : Proj X N) (n : ℕ), x = P.toK - (n : K X) := by
  obtain ⟨a, b, rfl⟩ := exists_eq_sub x
  induction a using Vect.ind with
  | h N P =>
  induction b using Vect.ind with
  | h M Q =>
  refine ⟨N + M, P.blockSum Q.compl, M, ?_⟩
  rw [Proj.toK_blockSum, Proj.toK_compl]
  show P.toK - Q.toK = _
  ring

end K

end TopComb.KTheory
