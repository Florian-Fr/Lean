module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.SphereClasses
public import TopComb.TransformationGroups.HomotopySphereInvolutions.SumFixedPoints

/-!
# Chapter VI, Section 8: groups of involutions of homotopy spheres

Bredon, *Introduction to Compact Transformation Groups*, the groups `Θₖⁿ` of p. 340, and the fixed
sets of connected sums (p. 338).

Encodings (namespace `TopComb.HomotopySphereInvolution`).

* An object `(Σ, T, F)` is a term of `TopComb.HomotopySphereInvolution n k`: a closed smooth
  manifold `Σ` homotopy equivalent to `Sⁿ`, a smooth involution `T` of `Σ` with nonempty fixed set
  `F`, an orientation of `Σ` and an orientation of `F` as a manifold of dimension `k`. Orientations
  are given by the positive frames of the tangent spaces (`TopComb.FixedOrientation`).
* `LEquivalent` is `L`-equivalence, by a smooth involution of `Σ × [0, 1]` with oriented fixed set.
  `IsConnectedSum A B C` says that `C` is a connected sum of `A` and `B` along invariant charts,
  glued by the map `τ` of p. 338, and `neg` reverses both orientations.
* `Theta n k` is the set `Θₖⁿ` of `L`-equivalence classes and `TopComb.SphereInvolution.Phi n k` the
  set `Φₖⁿ` of Theorem VI.8.2.
* `TopComb.SphereInvolution.toHomotopySphereInvolution` regards an involution of `Sⁿ` as an
  involution of a homotopy sphere, and `B.ExtendsOverDisc` says that the involution `B` of `Sⁿ` is
  the restriction of a smooth involution of `Dⁿ⁺¹`.

Results:

* the group `Θₖⁿ`: `remark_VI_8_homotopy_spheres`;
* the injective homomorphism `Φₖⁿ → Θₖⁿ`: `remark_VI_8_homotopy_spheres_hom`;
* the fixed set of a connected sum (p. 338), topologically: `remark_VI_8_fixed_sets`.
-/

@[expose] public section

noncomputable section

open Topology

open scoped Manifold ContDiff

open TopComb TopComb.HomotopySphereInvolution

namespace CompactTransformationGroups

/-- **Section VI.8, the group `Θₖⁿ`** (p. 340). Let `n ≥ 5` and `0 < k < n`. `L`-equivalence of
smooth involutions of oriented homotopy `n`-spheres with oriented fixed set of dimension `k` is an
equivalence relation, and the set `Θₖⁿ` of its classes is an abelian group under connected sum: any
two objects have a connected sum, and the class of each connected sum of `A` and `B` is the sum of
the classes of `A` and `B`.

* An object represents the zero element of this group if and only if it is equivalent to the
  restriction to `Sⁿ` of a smooth involution of `Dⁿ⁺¹`.
* The inverse is given by the reversal of both orientations. -/
theorem remark_VI_8_homotopy_spheres {n k : ℕ} (h5 : 5 ≤ n) (hk0 : 0 < k) (hk : k < n) :
    haveI : NeZero k := ⟨hk0.ne'⟩
    haveI : NeZero n := ⟨(hk0.trans hk).ne'⟩
    Equivalence (LEquivalent (n := n) (k := k)) ∧
    (∀ A B : HomotopySphereInvolution n k, Theta.mk A = Theta.mk B ↔ A.LEquivalent B) ∧
    (∀ A B : HomotopySphereInvolution n k, ∃ C, IsConnectedSum A B C) ∧
    ∃ _ : AddCommGroup (Theta n k),
      (∀ A B C : HomotopySphereInvolution n k, IsConnectedSum A B C →
        Theta.mk C = Theta.mk A + Theta.mk B) ∧
      (∀ A : HomotopySphereInvolution n k, Theta.mk A = 0 ↔ ∃ B : SphereInvolution n k,
        A.involution.Equivalent B.toSmoothInvolution ∧ B.ExtendsOverDisc) ∧
      ∀ A : HomotopySphereInvolution n k, Theta.mk A.neg = -Theta.mk A :=
  haveI : NeZero k := ⟨hk0.ne'⟩
  haveI : NeZero n := ⟨(hk0.trans hk).ne'⟩
  ⟨⟨.refl, .symm, .trans⟩, fun _ _ => Theta.mk_eq_mk, exists_isConnectedSum h5 hk0.ne' hk,
    Theta.addCommGroup h5 hk0.ne' hk, fun _ _ _ => Theta.mk_eq_add h5 hk0.ne' hk,
    fun _ => Theta.mk_eq_zero_iff_extendsOverDisc h5 hk0.ne' hk, Theta.mk_neg h5 hk0.ne' hk⟩

/-- **Section VI.8, the groups `Φₖⁿ` and `Θₖⁿ`** (p. 340). Let `n ≥ 5` and `0 < k < n`. For all
group structures on `Φₖⁿ` and `Θₖⁿ` in which the class of each connected sum is the sum of the
classes there is an injective homomorphism `Φₖⁿ → Θₖⁿ` that regards an involution of `Sⁿ` as an
involution of a homotopy sphere. Its image consists of the classes of the involutions of the
manifolds that are diffeomorphic to `Sⁿ`. -/
theorem remark_VI_8_homotopy_spheres_hom {n k : ℕ} (h5 : 5 ≤ n) (hk0 : 0 < k) (hk : k < n)
    [AddCommGroup (SphereInvolution.Phi n k)] [AddCommGroup (Theta n k)]
    (h₁ : ∀ A B C : SphereInvolution n k, SphereInvolution.IsConnectedSum A B C →
      SphereInvolution.Phi.mk C = SphereInvolution.Phi.mk A + SphereInvolution.Phi.mk B)
    (h₂ : ∀ A B C : HomotopySphereInvolution n k, IsConnectedSum A B C →
      Theta.mk C = Theta.mk A + Theta.mk B) :
    ∃ f : SphereInvolution.Phi n k →+ Theta n k,
      (∀ A, f (SphereInvolution.Phi.mk A) = Theta.mk A.toHomotopySphereInvolution) ∧
      Function.Injective f ∧
      ∀ A : HomotopySphereInvolution n k, Theta.mk A ∈ Set.range f ↔
        Nonempty (A.Carrier ≃ₘ^(⊤ : ℕ∞)⟮𝓡 n, 𝓡 n⟯
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨AddMonoidHom.mk' (Theta.ofPhi h5 hk0.ne' hk) fun a b => by
      obtain ⟨A, rfl⟩ := SphereInvolution.Phi.mk_surjective a
      obtain ⟨B, rfl⟩ := SphereInvolution.Phi.mk_surjective b
      obtain ⟨C, hC⟩ := SphereInvolution.exists_isConnectedSum hk0.ne' hk A B
      rw [← h₁ A B C hC]
      exact h₂ _ _ _ (SphereInvolution.isConnectedSum_toHomotopySphereInvolution hC),
    fun _ => rfl, Theta.ofPhi_injective h5 hk0.ne' hk,
    fun _ => Theta.mem_range_ofPhi h5 hk0.ne' hk⟩

/-- **Section VI.8, the fixed set of a connected sum** (p. 338), topologically. Let `0 < k < n`, and
let `C` be a connected sum of involutions `A` and `B` of homotopy spheres, with fixed sets `F_C`,
`F_A` and `F_B` of dimension `k`. Then `F_C` is a connected sum of `F_A` and `F_B`: there are open
embeddings `e₁ : ℝᵏ → F_A` and `e₂ : ℝᵏ → F_B` and open embeddings `l₁`, `l₂` of the complements of
`e₁(0)` and `e₂(0)` in `F_C` whose images cover `F_C` and in which exactly the points `e₁(w)` and
`e₂(τ(w))`, `w ≠ 0`, are identified, where `τ` is the map
`(w₁, …, w_k) ↦ (-w₁, w₂, …, w_k) / ∑ wᵢ²` of p. 338. -/
theorem remark_VI_8_fixed_sets {n k : ℕ} (hk0 : 0 < k) (hk : k < n)
    {A B C : HomotopySphereInvolution n k} (h : IsConnectedSum A B C) :
    ∃ (e₁ : EuclideanSpace ℝ (Fin k) → {x | A.involution x = x})
      (e₂ : EuclideanSpace ℝ (Fin k) → {y | B.involution y = y})
      (l₁ : {x | A.involution x = x} → {z | C.involution z = z})
      (l₂ : {y | B.involution y = y} → {z | C.involution z = z}),
      IsOpenEmbedding e₁ ∧ IsOpenEmbedding e₂ ∧
      IsOpenEmbedding (({e₁ 0}ᶜ : Set _).domRestrict l₁) ∧
      IsOpenEmbedding (({e₂ 0}ᶜ : Set _).domRestrict l₂) ∧
      (∀ w, w ≠ 0 → l₁ (e₁ w) = l₂ (e₂ (SphereInvolution.inversion k w))) ∧
      (∀ x y, x ≠ e₁ 0 → y ≠ e₂ 0 → l₁ x = l₂ y →
        ∃ w, w ≠ 0 ∧ e₁ w = x ∧ e₂ (SphereInvolution.inversion k w) = y) ∧
      l₁ '' {e₁ 0}ᶜ ∪ l₂ '' {e₂ 0}ᶜ = Set.univ := by
  obtain ⟨φ, ψ, j₁, j₂, hs⟩ := SmoothInvolution.isConnectedSum_iff.1 h
  obtain ⟨e₁, e₂, l₁, l₂, -, -, -, -, h'⟩ := hs.exists_fixed hk0.ne' hk.le
  exact ⟨e₁, e₂, l₁, l₂, h'⟩

end CompactTransformationGroups
