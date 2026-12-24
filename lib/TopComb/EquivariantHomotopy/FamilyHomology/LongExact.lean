module

public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Exact.Basic

/-!
# Long exact sequences indexed by the integers

Algebra for the long exact sequences `⋯ → A_q → X_q → P_q → A_{q-1} → ⋯` of equivariant homology
theories:

* `LongExactSeq`: such a sequence of abelian groups; `LongExactSeq.Hom`: a map of two such
  sequences;
* `LongExactSeq.Hom.bijective_P`, `bijective_X`, `bijective_A`: a map of long exact sequences which
  is bijective on two of the three kinds of terms is bijective on the third (five lemma);
* `bijective_of_retract`: a retract of a bijective map is bijective.
-/

@[expose] public section

namespace TopComb

universe u v

/-- A **long exact sequence** `⋯ → A_q → X_q → P_q → A_{q-1} → ⋯` of abelian groups, `q ∈ ℤ`. -/
structure LongExactSeq where
  /-- The groups `A_q`. -/
  A : ℤ → Type u
  /-- The groups `X_q`. -/
  X : ℤ → Type u
  /-- The groups `P_q`. -/
  P : ℤ → Type u
  [groupA : ∀ q, AddCommGroup (A q)]
  [groupX : ∀ q, AddCommGroup (X q)]
  [groupP : ∀ q, AddCommGroup (P q)]
  /-- The maps `A_q → X_q`. -/
  i : ∀ q, A q →+ X q
  /-- The maps `X_q → P_q`. -/
  j : ∀ q, X q →+ P q
  /-- The connecting homomorphisms `P_{q+1} → A_q`. -/
  d : ∀ q, P (q + 1) →+ A q
  exact_A : ∀ q, Function.Exact (d q) (i q)
  exact_X : ∀ q, Function.Exact (i q) (j q)
  exact_P : ∀ q, Function.Exact (j (q + 1)) (d q)

namespace LongExactSeq

attribute [instance] groupA groupX groupP

/-- A map of long exact sequences. -/
structure Hom (S : LongExactSeq.{u}) (T : LongExactSeq.{v}) where
  /-- The maps on the groups `A_q`. -/
  a : ∀ q, S.A q →+ T.A q
  /-- The maps on the groups `X_q`. -/
  x : ∀ q, S.X q →+ T.X q
  /-- The maps on the groups `P_q`. -/
  p : ∀ q, S.P q →+ T.P q
  comm_i : ∀ q z, x q (S.i q z) = T.i q (a q z)
  comm_j : ∀ q z, p q (S.j q z) = T.j q (x q z)
  comm_d : ∀ q z, a q (S.d q z) = T.d q (p (q + 1) z)

namespace Hom

variable {S : LongExactSeq.{u}} {T : LongExactSeq.{v}} (φ : Hom S T)

/-- If a map of long exact sequences is bijective on the groups `A_q` and `X_q`, then it is
bijective on the groups `P_q`. -/
theorem bijective_P (ha : ∀ q, Function.Bijective (φ.a q)) (hx : ∀ q, Function.Bijective (φ.x q))
    (q : ℤ) : Function.Bijective (φ.p q) := by
  obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (S.i (q + 1)) (S.j (q + 1)) (S.d q) (S.i q) (T.i (q + 1)) (T.j (q + 1)) (T.d q) (T.i q)
    (φ.a (q + 1)) (φ.x (q + 1)) (φ.p (q + 1)) (φ.a q) (φ.x q)
    (AddMonoidHom.ext fun z => (φ.comm_i _ z).symm) (AddMonoidHom.ext fun z => (φ.comm_j _ z).symm)
    (AddMonoidHom.ext fun z => (φ.comm_d _ z).symm) (AddMonoidHom.ext fun z => (φ.comm_i _ z).symm)
    (S.exact_X _) (S.exact_P _) (S.exact_A _) (T.exact_X _) (T.exact_P _) (T.exact_A _)
    (ha _).2 (hx _) (ha _) (hx _).1

/-- If a map of long exact sequences is bijective on the groups `A_q` and `P_q`, then it is
bijective on the groups `X_q`. -/
theorem bijective_X (ha : ∀ q, Function.Bijective (φ.a q)) (hp : ∀ q, Function.Bijective (φ.p q))
    (q : ℤ) : Function.Bijective (φ.x q) := by
  obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (S.d (q + 1)) (S.i (q + 1)) (S.j (q + 1)) (S.d q) (T.d (q + 1)) (T.i (q + 1)) (T.j (q + 1))
    (T.d q) (φ.p (q + 1 + 1)) (φ.a (q + 1)) (φ.x (q + 1)) (φ.p (q + 1)) (φ.a q)
    (AddMonoidHom.ext fun z => (φ.comm_d _ z).symm) (AddMonoidHom.ext fun z => (φ.comm_i _ z).symm)
    (AddMonoidHom.ext fun z => (φ.comm_j _ z).symm) (AddMonoidHom.ext fun z => (φ.comm_d _ z).symm)
    (S.exact_A _) (S.exact_X _) (S.exact_P _) (T.exact_A _) (T.exact_X _) (T.exact_P _)
    (hp _).2 (ha _) (hp _) (ha _).1

/-- If a map of long exact sequences is bijective on the groups `X_q` and `P_q`, then it is
bijective on the groups `A_q`. -/
theorem bijective_A (hx : ∀ q, Function.Bijective (φ.x q)) (hp : ∀ q, Function.Bijective (φ.p q))
    (q : ℤ) : Function.Bijective (φ.a q) :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (S.j (q + 1)) (S.d q) (S.i q) (S.j q) (T.j (q + 1)) (T.d q) (T.i q) (T.j q)
    (φ.x (q + 1)) (φ.p (q + 1)) (φ.a q) (φ.x q) (φ.p q)
    (AddMonoidHom.ext fun z => (φ.comm_j _ z).symm) (AddMonoidHom.ext fun z => (φ.comm_d _ z).symm)
    (AddMonoidHom.ext fun z => (φ.comm_i _ z).symm) (AddMonoidHom.ext fun z => (φ.comm_j _ z).symm)
    (S.exact_P _) (S.exact_A _) (S.exact_X _) (T.exact_P _) (T.exact_A _) (T.exact_X _)
    (hx _).2 (hp _) (hx _) (hp _).1

end Hom

end LongExactSeq

/-- A retract of a bijective map is bijective: let `f : A → B` and `f' : A' → B'` with maps
`A → A' → A` and `B → B' → B` which compose to the identities and commute with `f` and `f'`. If `f'`
is bijective, so is `f`. -/
theorem bijective_of_retract {A B A' B' : Type*} {f : A → B} {f' : A' → B'} {i : A → A'}
    {r : A' → A} {j : B → B'} {s : B' → B} (hr : ∀ a, r (i a) = a) (hs : ∀ b, s (j b) = b)
    (hij : ∀ a, f' (i a) = j (f a)) (hrs : ∀ a, f (r a) = s (f' a)) (h : Function.Bijective f') :
    Function.Bijective f := by
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · rw [← hr a, ← hr b, h.1 (a₁ := i a) (a₂ := i b) (by rw [hij, hij, hab])]
  · obtain ⟨a, ha⟩ := h.2 (j b)
    exact ⟨r a, by rw [hrs, ha, hs]⟩

end TopComb
