module

public import TopComb.TransformationGroups.SphereInvolutions.Group

/-!
# Chapter VI, Section 8: groups of involutions

Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.8.2 (p. 339), and the abelian
semigroup of involutions of p. 337.

Encodings (namespace `TopComb.SphereInvolution`). `Sⁿ` is the unit sphere of
`EuclideanSpace ℝ (Fin (n + 1))`.

* An object `(Sⁿ, T, Σᵏ)` is a term of `TopComb.SphereInvolution n k`: a smooth involution `T` of
  `Sⁿ` with nonempty fixed set, an orientation of `Sⁿ` and an orientation of the fixed set as a
  manifold of dimension `k`. Orientations are given by the positive frames of the tangent spaces
  (`TopComb.FixedOrientation`).
* `Equivalent` is the relation `≈`, `neg` reverses both orientations, `IsConnectedSum A B C` says
  that `C` is a connected sum of `A` and `B` along invariant charts, glued by the map `τ` of p. 338.
* `LEquivalent` is `L`-equivalence, by a smooth involution of `Sⁿ × [0, 1]` with oriented fixed set.
* `ExtendsOverDisc A` says that the involution is the restriction of a smooth involution of `Dⁿ⁺¹`.
* `EquivClass n k` is the set of classes for `≈` and `Phi n k` is the set `Φₖⁿ` of `L`-equivalence
  classes.

Results:

* the abelian semigroup of p. 337: `remark_VI_8_semigroup`;
* Theorem VI.8.2: `theorem_VI_8_2`.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.SphereInvolution

namespace CompactTransformationGroups

/-- **Section VI.8** (pp. 337–338). Let `0 < k < n`. Any two smooth involutions of the oriented
sphere `Sⁿ` with oriented fixed set of dimension `k` have a connected sum, which is well defined up
to equivalences that preserve both orientations, and the classes for `≈` form an abelian semigroup,
with a neutral element, under connected sum. -/
theorem remark_VI_8_semigroup {n k : ℕ} (hk0 : 0 < k) (hk : k < n) :
    (∀ A B : SphereInvolution n k, ∃ C, IsConnectedSum A B C) ∧
    (∀ A B C A' B' C' : SphereInvolution n k, IsConnectedSum A B C → IsConnectedSum A' B' C' →
      A.Equivalent A' → B.Equivalent B' → C.Equivalent C') ∧
    ∃ _ : AddCommMonoid (EquivClass n k), ∀ A B C : SphereInvolution n k, IsConnectedSum A B C →
      EquivClass.mk C = EquivClass.mk A + EquivClass.mk B :=
  ⟨exists_isConnectedSum hk0.ne' hk, fun _ _ _ _ _ _ => IsConnectedSum.equivalent hk0.ne' hk,
    EquivClass.addCommMonoid hk0.ne' hk, fun _ _ _ => EquivClass.mk_eq_add hk0.ne' hk⟩

/-- **Theorem VI.8.2** (p. 339). Let `0 < k < n`. `L`-equivalence is an equivalence relation, and
the set `Φₖⁿ` of its classes is an abelian group under connected sum: any two objects have a
connected sum, and the class of each connected sum of `A` and `B` is the sum of the classes of `A`
and `B`.

* An involution `(Sⁿ, T, Σᵏ)` represents the zero element of this group if and only if it is
  equivalent to the restriction of a smooth involution of `Dⁿ⁺¹ ⊃ Sⁿ`.
* The inverse is given by the reversal of both orientations.

Bredon states the theorem for `n ≥ 5`, where he uses the h-cobordism theorem; the proof here
constructs the involutions of `Sⁿ × [0, 1]` and of `Dⁿ⁺¹` directly and treats all `n`. -/
theorem theorem_VI_8_2 {n k : ℕ} (hk0 : 0 < k) (hk : k < n) :
    haveI : NeZero k := ⟨hk0.ne'⟩
    haveI : NeZero n := ⟨(hk0.trans hk).ne'⟩
    Equivalence (LEquivalent (n := n) (k := k)) ∧
    (∀ A B : SphereInvolution n k, Phi.mk A = Phi.mk B ↔ A.LEquivalent B) ∧
    (∀ A B : SphereInvolution n k, ∃ C, IsConnectedSum A B C) ∧
    ∃ _ : AddCommGroup (Phi n k),
      (∀ A B C : SphereInvolution n k, IsConnectedSum A B C → Phi.mk C = Phi.mk A + Phi.mk B) ∧
      (∀ A : SphereInvolution n k,
        Phi.mk A = 0 ↔ ∃ B : SphereInvolution n k, A.Equivalent B ∧ B.ExtendsOverDisc) ∧
      ∀ A : SphereInvolution n k, Phi.mk A.neg = -Phi.mk A :=
  haveI : NeZero k := ⟨hk0.ne'⟩
  haveI : NeZero n := ⟨(hk0.trans hk).ne'⟩
  ⟨⟨.refl, .symm, .trans⟩, fun _ _ => Phi.mk_eq_mk, exists_isConnectedSum hk0.ne' hk,
    Phi.addCommGroup hk0.ne' hk, fun _ _ _ => Phi.mk_eq_add hk0.ne' hk,
    fun _ => Phi.mk_eq_zero_iff hk0.ne' hk, Phi.mk_neg hk0.ne' hk⟩

end CompactTransformationGroups
