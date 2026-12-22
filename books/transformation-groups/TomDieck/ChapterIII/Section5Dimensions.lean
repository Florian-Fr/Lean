module

public import TopComb.GroupTheory.AbelianDimensions
public import TopComb.GroupTheory.DimensionRestriction

/-!
# Chapter III, Section 5. Borel–Smith and representation dimension functions

T. tom Dieck, *Transformation Groups*, pp. 210–214. We use integer tables indexed by
subgroups, constant on conjugate subgroups. The real representation ring is TauCeti's
split Grothendieck ring. Its dimension homomorphism records the dimensions of the
invariant subspaces at every subgroup.
-/

@[expose] public section

noncomputable section

namespace TomDieck

open TopComb TopComb.BorelSmith TauCeti ArithmeticFunction
open scoped Classical

variable {G : Type*} [Group G]

/-- **Definition (5.1)**. In the plane relation each line gives one intermediate
subgroup. The remaining clauses impose the odd-prime, order-four and quaternion
divisibilities. -/
theorem definition_III_5_1 (f : Subgroup G → ℤ) :
    f ∈ functions G ↔
      (∀ ⦃H K : Subgroup G⦄, H.IsConjugate K → f H = f K) ∧
      (∀ (K : Subgroup G) (p : ℕ) [Fact p.Prime] (π : K →* Plane p), Function.Surjective π →
        f (pre π ⊥) - f K = ∑ L : Line p, (f (pre π L.val) - f K)) ∧
      (∀ (K : Subgroup G) (N : Subgroup K) [N.Normal], N.index.Prime → N.index ≠ 2 →
        2 ∣ f (N.map K.subtype) - f K) ∧
      (∀ (K : Subgroup G) (N : Subgroup K) [N.Normal],
        Nat.card (K ⧸ N) = 4 → IsCyclic (K ⧸ N) → ∀ L : Subgroup (K ⧸ N), Nat.card L = 2 →
        2 ∣ f (N.map K.subtype) - f ((L.comap (QuotientGroup.mk' N)).map K.subtype)) ∧
      (∀ (K : Subgroup G) (N : Subgroup K) [N.Normal] (k : ℕ),
        Nonempty ((K ⧸ N) ≃* QuaternionGroup (2 ^ (k + 1))) →
        ∀ L : Subgroup (K ⧸ N), Nat.card L = 2 →
        4 ∣ f (N.map K.subtype) - f ((L.comap (QuotientGroup.mk' N)).map K.subtype)) := by
  rw [← planeRelation_iff]
  change IsBorelSmith f ↔ _
  exact ⟨fun h => ⟨h.invariant, h.plane, h.odd, h.four, h.quaternion⟩,
    fun ⟨h, a, b, c, d⟩ => ⟨h, a, b, c, d⟩⟩

/-- **Definition (5.1)(iv)**. Monotonicity for p-group sections. -/
theorem definition_III_5_1_monotone (f : Subgroup G → ℤ) :
    BorelSmith.IsMonotone f ↔ (∀ H, 0 ≤ f H) ∧
      ∀ (K : Subgroup G) (N : Subgroup K) [N.Normal] (p : ℕ) [Fact p.Prime],
        IsPGroup p (K ⧸ N) → f K ≤ f (N.map K.subtype) :=
  Iff.rfl

/-- **Proposition (5.2)(i)**. The rank of the Borel–Smith group equals the number
of conjugacy classes of subgroups with cyclic abelianization. -/
theorem proposition_III_5_2_i [Finite G] :
    Module.finrank ℤ (functions G) = Nat.card (basicClasses G) :=
  rank_functions

/-- **Proposition (5.2)(ii)**. The basic classes are precisely the cyclic classes
if and only if G is nilpotent. -/
theorem proposition_III_5_2_ii [Finite G] :
    basicClasses G = cyclicClasses G ↔ Group.IsNilpotent G :=
  basicClasses_eq_cyclicClasses_iff

variable [Fintype G]

/-- **Page 211**. The homomorphism Dim on the class of a real representation. -/
theorem dim_III_5 (V : FDRep ℝ G) (H : Subgroup G) :
    dim ℝ G (SplitK0.of V) H =
      Module.finrank ℝ (Representation.invariants (V.ρ.comp H.subtype)) :=
  dim_of V H

/-- **Page 211**. The dimension of any virtual real representation is Borel–Smith. -/
theorem dimensions_III_5_borelSmith : dimensions ℝ G ≤ functions G :=
  dimensions_le_functions

/-- **Theorem (5.4)** for finite abelian groups. -/
theorem theorem_III_5_4_abelian {A : Type*} [CommGroup A] [Fintype A] :
    functions A = dimensions ℝ A :=
  functions_eq_dimensions_of_comm

/-- **Theorem (5.4)**, the common denominator step for every finite nilpotent group. -/
theorem theorem_III_5_4_multiple [Group.IsNilpotent G] :
    ∃ n : ℕ, 0 < n ∧ ∀ f ∈ functions G, ∃ x : repRing ℝ G, dim ℝ G x = n • f :=
  common_multiple G

/-- **Lemma (5.5)**. Sum over cyclic subgroups C and their subgroups D, with Möbius
weight at the index of D in C. This version also applies to virtual representations. -/
theorem lemma_III_5_5 (x : repRing ℝ G) :
    (Nat.card G : ℤ) * dim ℝ G x ⊤ =
      ∑ C ∈ Finset.univ.filter (fun C : Subgroup G => IsCyclic C),
        ∑ D : Subgroup C, moebius D.index * (Nat.card D : ℤ) * dim ℝ G x (D.map C.subtype) :=
  dim_moebius_top x

/-- **Display (5.7)**. Restriction to the cyclic subgroups detects dimension functions. -/
theorem display_III_5_7 :
    Function.Injective (cyclicRestriction ℝ G) ∧
      Module.finrank ℤ (dimensions ℝ G) ≤ Nat.card (cyclicClasses G) :=
  ⟨cyclicRestriction_injective, (rank_dimensions ℝ).le⟩

/-- **Lemma (5.8)**. Adams differences lie in the kernel of Dim. The graph of a coprime
Adams operation is expressed by the equation on characters. -/
theorem lemma_III_5_8 : adamsDifferences ℝ G ≤ LinearMap.ker (dim ℝ G) :=
  adamsDifferences_le_ker

/-- **Proposition (5.10)**. The rank bound of (5.7) is attained. -/
theorem proposition_III_5_10 :
    Module.finrank ℤ (dimensions ℝ G) = Nat.card (cyclicClasses G) :=
  rank_dimensions ℝ

end TomDieck
