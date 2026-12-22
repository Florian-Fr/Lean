module

public import TopComb.GroupTheory.AdamsGalois
public import TopComb.GroupTheory.AdamsOrbits

/-!
# Chapter III, Section 5. Adams operations and the fixed dimension kernel

T. tom Dieck, *Transformation Groups*, pp. 212–214. Power substitution defines
an integral ring endomorphism for every natural exponent. When the exponent is
prime to the group order, this is an automorphism which permutes the irreducibles.
The differences of these operations and the identity generate the kernel of Dim.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb TopComb.BorelSmith TauCeti CategoryTheory

variable {G : Type*} [Group G] [Fintype G]

/-- **Page 213**. The Adams operation on RO(G), characterized by its character values. -/
theorem adams_III_5 (n : ℕ) (x : repRing ℝ G) (g : G) :
    repRingCharacter ℝ G (adams n x) g = repRingCharacter ℝ G x (g ^ n) :=
  character_adams n x g

/-- **Page 213**. A coprime exponent gives a ring automorphism of RO(G). -/
theorem adams_III_5_automorphism (n : ℕ) (hn : (Nat.card G).Coprime n) :
    ∃ ψ : repRing ℝ G ≃+* repRing ℝ G, ∀ x, ψ x = adams n x :=
  ⟨adamsUnit (ZMod.unitOfCoprime n hn.symm), adamsUnit_of_coprime hn.symm⟩

/-- **Page 213**. These operations send irreducible real representations to irreducibles. -/
theorem adams_III_5_simple (n : ℕ) (hn : (Nat.card G).Coprime n) (V : FDRep ℝ G) [Simple V] :
    ∃ W : FDRep ℝ G, Simple W ∧ adams n (SplitK0.of V : repRing ℝ G) = SplitK0.of W :=
  adams_simple hn.symm V

/-- **Page 213**. Adams operations act by cyclotomic Galois substitutions. -/
theorem adams_III_5_galois (x : repRing ℝ G) (g : G) :
    ∃ z : Cyclotomic (Nat.card G),
      Cyclotomic.complexEmbedding z = algebraMap ℝ ℂ (repRingCharacter ℝ G x g) ∧
      ∀ (n : ℕ) (hn : (Nat.card G).Coprime n),
        Cyclotomic.complexEmbedding (Cyclotomic.powRingHom hn z) =
          algebraMap ℝ ℂ (repRingCharacter ℝ G (adams n x) g) :=
  adams_cyclotomic x g

/-- **Lemma (5.8)**, pointwise form. Each generator has zero dimension function. -/
theorem lemma_III_5_8_adams (n : ℕ) (hn : (Nat.card G).Coprime n) (x : repRing ℝ G) :
    dim ℝ G (adams n x) = dim ℝ G x :=
  dim_adams hn.symm x

/-- **Proposition (5.9)**. ROψ(G) equals RO₀(G). -/
theorem proposition_III_5_9 :
    adamsDifferences ℝ G = LinearMap.ker (dim ℝ G) :=
  adamsDifferences_eq_ker_dim

/-- **Proposition (5.9)** with the Adams generators displayed explicitly. -/
theorem proposition_III_5_9_generators :
    Submodule.span ℤ
      {z | ∃ (n : ℕ) (x : repRing ℝ G), (Nat.card G).Coprime n ∧ z = x - adams n x} =
        LinearMap.ker (dim ℝ G) := by
  rw [← adamsDifferences_eq_span, proposition_III_5_9]

/-- **Proposition (5.9)** for virtual complex representations. -/
theorem proposition_III_5_9_complex :
    adamsDifferences ℂ G = LinearMap.ker (dim ℂ G) :=
  adamsDifferences_eq_ker_dim

/-- **Proposition (5.9)**, irreducible case. Equal dimensions are equivalent to being
in a common orbit under the coprime Adams operations. -/
theorem proposition_III_5_9_simple (V W : FDRep ℝ G) [Simple V] [Simple W] :
    dim ℝ G (SplitK0.of V) = dim ℝ G (SplitK0.of W) ↔
      ∃ n : ℕ, (Nat.card G).Coprime n ∧ ∀ g, W.character g = V.character (g ^ n) :=
  dim_simple_eq_iff V W

/-- **Proposition (5.10)**, orbit count. Each irreducible Adams orbit supplies one
basis vector of the dimension image. -/
theorem proposition_III_5_10_adams :
    Nat.card (Adams.OrbitRep ℝ G) = Nat.card (cyclicClasses G) :=
  Adams.card_orbitRep ℝ

end TomDieck
