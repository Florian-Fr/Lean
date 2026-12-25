module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.Group
public import TopComb.TransformationGroups.SphereInvolutions.Group

/-!
# The groups of involutions of spheres in those of homotopy spheres

Bredon, *Introduction to Compact Transformation Groups*, Section VI.8 (pp. 339–340).

* `TopComb.HomotopySphereInvolution.Theta.ofPhi`: the injective homomorphism `Φ_kⁿ → Θ_kⁿ`;
* `TopComb.HomotopySphereInvolution.Theta.mem_range_ofPhi`: its image;
* `TopComb.HomotopySphereInvolution.Theta.mk_eq_zero_iff_extendsOverDisc`: the classes that are
  zero.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace TopComb

variable {n k : ℕ}

/-- A connected sum of involutions of `Sⁿ` is a connected sum of involutions of homotopy spheres. -/
theorem SphereInvolution.isConnectedSum_toHomotopySphereInvolution {A B C : SphereInvolution n k}
    (h : A.IsConnectedSum B C) : A.toHomotopySphereInvolution.IsConnectedSum
      B.toHomotopySphereInvolution C.toHomotopySphereInvolution := by
  obtain ⟨φ₁, φ₂, j₁, j₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  exact ⟨φ₁, φ₂, j₁, j₂, ⟨h₁.1, h₁.2, h₁.3, h₁.4, h₁.5⟩, ⟨h₂.1, h₂.2, h₂.3, h₂.4, h₂.5⟩,
    ⟨h₃.1, h₃.2, h₃.3, h₃.4, h₃.5⟩, ⟨h₄.1, h₄.2, h₄.3, h₄.4, h₄.5⟩, h₅, h₆, h₇⟩

namespace HomotopySphereInvolution

variable (h5 : 5 ≤ n) (hk0 : k ≠ 0) (hk : k < n)

/-- **The homomorphism `Φ_kⁿ → Θ_kⁿ`** from the group of involutions of `Sⁿ` to the group of
involutions of homotopy spheres (Bredon, *Introduction to Compact Transformation Groups*, pp.
339–340), for `n ≥ 5` and `0 < k < n`. -/
def Theta.ofPhi :
    letI := SphereInvolution.Phi.addCommGroup hk0 hk
    letI := Theta.addCommGroup h5 hk0 hk
    SphereInvolution.Phi n k →+ Theta n k :=
  letI := SphereInvolution.Phi.addCommGroup hk0 hk
  letI := Theta.addCommGroup h5 hk0 hk
  { toFun := Quotient.map (sa := SphereInvolution.lSetoid n k) (sb := lSetoid n k)
      SphereInvolution.toHomotopySphereInvolution fun _ _ h => h
    map_zero' := rfl
    map_add' := fun a b => by
      obtain ⟨A, rfl⟩ := SphereInvolution.Phi.mk_surjective a
      obtain ⟨B, rfl⟩ := SphereInvolution.Phi.mk_surjective b
      obtain ⟨C, hC⟩ := SphereInvolution.exists_isConnectedSum hk0 hk A B
      rw [← SphereInvolution.Phi.mk_eq_add hk0 hk hC]
      exact Theta.mk_eq_add h5 hk0 hk
        (SphereInvolution.isConnectedSum_toHomotopySphereInvolution hC) }

@[simp] theorem Theta.ofPhi_mk (A : SphereInvolution n k) :
    Theta.ofPhi h5 hk0 hk (SphereInvolution.Phi.mk A) = Theta.mk A.toHomotopySphereInvolution :=
  rfl

/-- **The homomorphism `Φ_kⁿ → Θ_kⁿ` is injective.** -/
theorem Theta.ofPhi_injective : Function.Injective (Theta.ofPhi h5 hk0 hk) := by
  intro a b h
  obtain ⟨A, rfl⟩ := SphereInvolution.Phi.mk_surjective a
  obtain ⟨B, rfl⟩ := SphereInvolution.Phi.mk_surjective b
  exact SphereInvolution.Phi.mk_eq_mk.2
    (SphereInvolution.lEquivalent_toHomotopySphereInvolution.1 (Theta.mk_eq_mk.1 h))

/-- **The image of `Φ_kⁿ` in `Θ_kⁿ`** consists of the classes of the involutions of the manifolds
that are diffeomorphic to `Sⁿ`. -/
theorem Theta.mem_range_ofPhi {A : HomotopySphereInvolution n k} :
    Theta.mk A ∈ Set.range (Theta.ofPhi h5 hk0 hk) ↔
      Nonempty (A.Carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨B, rfl⟩ := SphereInvolution.Phi.mk_surjective b
    obtain ⟨_, _, ⟨g, -⟩, ⟨g', -⟩, -⟩ := SmoothInvolution.LEquivalent.cylEquivalent
      (Theta.mk_eq_mk.1 hb)
    exact ⟨g'.trans g.symm⟩
  · rintro ⟨g⟩
    let B : SphereInvolution n k := { A.involution.conj g with }
    refine ⟨SphereInvolution.Phi.mk B, Theta.mk_eq_mk.2 (LEquivalent.symm ?_)⟩
    exact SmoothInvolution.Equivalent.lEquivalent ⟨g, A.involution.isEquivalence_conj g⟩

/-- **The objects that represent zero in `Θ_kⁿ`** are those that are equivalent to the restriction
to `Sⁿ` of a smooth involution of the disc `Dⁿ⁺¹`. -/
theorem Theta.mk_eq_zero_iff_extendsOverDisc {A : HomotopySphereInvolution n k} :
    letI := Theta.addCommGroup h5 hk0 hk
    Theta.mk A = 0 ↔ ∃ B : SphereInvolution n k,
      A.involution.Equivalent B.toSmoothInvolution ∧ B.ExtendsOverDisc := by
  let _ := SphereInvolution.Phi.addCommGroup hk0 hk
  let _ := Theta.addCommGroup h5 hk0 hk
  have key : ∀ B : SphereInvolution n k,
      Theta.mk B.toHomotopySphereInvolution = 0 ↔ SphereInvolution.Phi.mk B = 0 := fun B => by
    rw [← Theta.ofPhi_mk h5 hk0 hk]
    exact map_eq_zero_iff _ (Theta.ofPhi_injective h5 hk0 hk)
  constructor
  · intro h
    obtain ⟨g⟩ := (Theta.mem_range_ofPhi h5 hk0 hk).1 ⟨0, (map_zero _).trans h.symm⟩
    let B : SphereInvolution n k := { A.involution.conj g with }
    have hB : A.involution.Equivalent B.toSmoothInvolution :=
      ⟨g, A.involution.isEquivalence_conj g⟩
    have h1 : Theta.mk A = Theta.mk B.toHomotopySphereInvolution :=
      Theta.mk_eq_mk.2 hB.lEquivalent
    obtain ⟨B', ⟨g', hg'⟩, h2⟩ := (SphereInvolution.Phi.mk_eq_zero_iff hk0 hk).1
      ((key B).1 (h1.symm.trans h))
    exact ⟨B', hB.trans ⟨g', hg'.1, hg'.2, hg'.3⟩, h2⟩
  · rintro ⟨B, hB, h⟩
    have h1 : Theta.mk A = Theta.mk B.toHomotopySphereInvolution :=
      Theta.mk_eq_mk.2 hB.lEquivalent
    exact h1.trans ((key B).2 ((SphereInvolution.Phi.mk_eq_zero_iff hk0 hk).2
      ⟨B, SphereInvolution.Equivalent.refl B, h⟩))

end HomotopySphereInvolution

end TopComb
