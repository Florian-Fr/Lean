module

public import KushkuleyBalanov.Chapter2.Orthogonal
import TopComb.TransformationGroups.SectionDimension
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Chapter 3. Comparison using only equal dimensions

For a finite group and an orthogonal target, suppose the dimension of each
source fixed set is bounded by that of the corresponding fixed sphere at
every stabilizer. Given a divisor of the indices for the equal dimensions,
the orbits where divisibility fails form a closed invariant set. The strict
inequality there allows a homotopy between the restrictions of any two
equivariant maps. Chapter 2 then compares the degrees modulo this divisor.

This proves a case of Corollary 3.2(a). It also gives the bottom-row
congruence of Corollary 3.12, rewritten by Bézout's identity as a weighted sum
with weights coprime to the stabilizer orders. These weights are parameters,
not the coefficients α of p. 46, so the result is a case of the bottom row of
Theorem 3.1 only.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction TauCeti unitInterval TopComb

namespace KushkuleyBalanov

variable {G : Type*} [Group G] [Finite G]

section Homotopy

attribute [local instance] homotopyAction

/-- On an invariant subspace, one extra degree of connectivity of the relevant
target fixed sets suffices to construct an equivariant homotopy. The subspace
need not be closed. -/
theorem exists_homotopy_on_of_fixed {X Y : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
    (n : Subgroup G → ℕ) (hd : ∀ L : Subgroup G, HasCoveringDimLE (fixedSubMulAction L X) (n L))
    (φ ψ : C(X, Y)) (hφ : ∀ (g : G) x, φ (g • x) = g • φ x)
    (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
    {N : Set X} (hi : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
    (hy : ∀ x ∈ N, let L := stabilizer G x
      IsENR (fixedSubMulAction L Y) ∧ IsConnBelow (n L + 1) (fixedSubMulAction L Y)) :
    ∃ H : C(N × I, Y),
      (∀ (g : G) (x : N) t, H (⟨g • x.val, hi g x x.2⟩, t) = g • H (x, t)) ∧
      (∀ x : N, H (x, 0) = φ x) ∧ ∀ x : N, H (x, 1) = ψ x := by
  let A : SubMulAction G X := ⟨N, hi⟩
  have : MetrizableSpace A := IsEmbedding.subtypeVal.metrizableSpace
  have : ContinuousConstSMul G (A × I) := ⟨fun g =>
    ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd⟩
  have hdim (L : Subgroup G) : HasCoveringDimLE (fixedSubMulAction L A) (n L) := by
    have he : IsEmbedding (fun a : fixedSubMulAction L A => (a.val : X)) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact (he.codRestrict (fixedSubMulAction L X)
      (fun a g hg => congrArg Subtype.val (a.2 g hg))).hasCoveringDimLE (hd L)
  let j : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi' : ∀ g : G, ∀ a ∈ (∅ : Set A), g • a ∈ (∅ : Set A) := by simp
  obtain ⟨f, hf, h0, h1, _⟩ := exists_cylinder_data isClosed_empty hi' (φ.comp j) (ψ.comp j)
    (fun g a => hφ g a) (fun g a => hψ g a) ⟨isEmptyElim, continuous_of_discreteTopology⟩
    (fun _ a => a.2.elim) (fun a => a.2.elim) (fun a => a.2.elim)
  have htarget (p : A × I) (_ : p ∉ cylinderDataSet (∅ : Set A)) :
      let L := stabilizer G p
      CompactSpace (fixedSubMulAction L Y) ∧ IsENR (fixedSubMulAction L Y) ∧
      IsConnBelow (n L + 1) (fixedSubMulAction L Y) := by
    have he : stabilizer G p.1 = stabilizer G (p.1.val : X) := by
      ext g
      simp only [mem_stabilizer_iff, Subtype.ext_iff, SubMulAction.val_smul]
    rw [stabilizer_homotopyAction, he]
    exact ⟨compactSpace_fixedSubMulAction _ _, hy _ p.1.2⟩
  obtain ⟨H, hH, he⟩ := exists_extension_fixed (fun L => n L + 1)
    (fun L => hasCoveringDimLE_fixed_cylinder (hdim L)) (isClosed_cylinderDataSet isClosed_empty)
    (cylinderDataSet_invariant hi') htarget f hf
  exact ⟨H, fun g a t => hH g (a,t),
    fun a => (he ⟨(a,0), Or.inr (Or.inl rfl)⟩).trans (h0 a),
    fun a => (he ⟨(a,1), Or.inr (Or.inr rfl)⟩).trans (h1 a)⟩

end Homotopy

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  [MulAction G (sphere (0 : V) 1)] [ContinuousConstSMul G (sphere (0 : V) 1)]
  (ρ : G →* (V ≃L[ℝ] V)) (hρ : ∀ (g : G) (x : sphere (0 : V) 1), (g • x).val = ρ g x)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [MulAction G M] [ContinuousConstSMul G M]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
  (n : Subgroup G → ℕ)
  (hd : ∀ L : Subgroup G, HasCoveringDimLE (fixedSubMulAction L M) (n L))
  (hr : ∀ x : M, n (stabilizer G x) < finrank ℝ (representationFixed ρ (stabilizer G x)))
  (φ ψ : C(M, sphere (0 : V) 1))
  (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)

include hρ hE hd hr hφ hψ

/-- **Corollary 3.12**, under the fixed-set dimension inequalities. Only
stabilizers where the source bound equals the dimension of the fixed target
sphere impose divisibility conditions on the modulus. -/
theorem degree_modEq_of_equal_dimensions (d : ℕ)
    (hdiv : ∀ x : M, let L := stabilizer G x
      n L + 1 = finrank ℝ (representationFixed ρ L) → d ∣ L.index) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (d : ℤ)] := by
  have : MetrizableSpace M :=
    (metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
      (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)).1
  let N := {x : M | ¬ d ∣ (stabilizer G x).index}
  have hi (g : G) (x : M) (hx : x ∈ N) : g • x ∈ N := by
    have he : (stabilizer G (g • x)).index = (stabilizer G x).index := by
      rw [← orbitSize_mk, ← orbitSize_mk (stabilizer G x)]
      exact congrArg orbitSize (orbitTypeOf_smul G g x)
    exact fun h => hx (he ▸ h)
  have hlt (x : M) (hx : x ∈ N) :
      n (stabilizer G x) + 1 < finrank ℝ (representationFixed ρ (stabilizer G x)) :=
    lt_of_le_of_ne (hr x) (fun he => hx (hdiv x he))
  obtain ⟨H, hH, h₀, h₁⟩ := exists_homotopy_on_of_fixed n hd φ ψ hφ hψ hi
    (fun x hx => fixed_sphere_of_lt_finrank ρ _ hρ (hlt x hx))
  exact theorem_2_1_mixed_dvd hE φ ψ hφ hψ hi H hH h₀ h₁ o oS (isClosed_not_dvd_index d)
    n hd (fun x _ => fixed_sphere_of_lt_finrank ρ _ hρ (hr x)) d (fun _ hx => not_not.mp hx)

/-- **Corollary 3.2(a)** (p. 48) for an empty global fixed set or a strict
dimension inequality at the global fixed set. -/
theorem corollary_3_2_a {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hfix : fixedPoints G M = ∅ ∨ n ⊤ + 1 < finrank ℝ (representationFixed ρ ⊤)) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (p : ℤ)] := by
  refine degree_modEq_of_equal_dimensions ρ hρ oS o hE n hd hr φ ψ hφ hψ p ?_
  intro x
  dsimp only
  intro hx
  obtain ⟨k, hk⟩ := hG.index (stabilizer G x)
  cases k with
  | zero =>
    rw [pow_zero, Subgroup.index_eq_one] at hk
    rcases hfix with hempty | hlt
    · have h : x ∈ fixedPoints G M := fun g =>
        mem_stabilizer_iff.mp (hk.symm ▸ Subgroup.mem_top g)
      exact (hempty ▸ h : x ∈ (∅ : Set M)).elim
    · rw [hk] at hx
      exact (hlt.ne hx).elim
  | succ k =>
    rw [hk, pow_succ]
    exact dvd_mul_left _ _

/-- A case of the bottom row of Theorem 3.1: the congruence of
Corollary 3.12 when only the trivial stabilizer attains equality. Other
stabilizers may occur, including global fixed points. -/
theorem theorem_3_1_bottom_single
    (heq : ∀ x : M, let L := stabilizer G x
      n L + 1 = finrank ℝ (representationFixed ρ L) → L = ⊥) :
    ∃ b : ℤ, o.degree oS hE φ - o.degree oS hE ψ = b * (Nat.card G : ℤ) := by
  have h := degree_modEq_of_equal_dimensions ρ hρ oS o hE n hd hr φ ψ hφ hψ (Nat.card G)
    (fun x hx => by rw [heq x hx, Subgroup.index_bot])
  obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp h.symm
  exact ⟨b, hb.trans (mul_comm _ _)⟩

variable (S : Finset (OrbitType G)) (α : OrbitType G → ℤ)

/-- The bottom-row congruence of Corollary 3.12 rewritten by Bézout's
identity, when the gcd of the proposed weighted orbit sizes divides every
equal-dimension orbit size. The weights are parameters, not the book's α of
p. 46, and are for this row alone. A case of Theorem 3.1. -/
theorem theorem_3_1_bottom_of_dvd
    (hdiv : ∀ x : M, let L := stabilizer G x
      n L + 1 = finrank ℝ (representationFixed ρ L) →
        (S.gcd fun K => α K * (orbitSize K : ℤ)) ∣ (L.index : ℤ)) :
    ∃ b : OrbitType G → ℤ, o.degree oS hE φ - o.degree oS hE ψ =
      ∑ L ∈ S, α L * b L * (orbitSize L : ℤ) := by
  let w (L : OrbitType G) := α L * (orbitSize L : ℤ)
  have h := degree_modEq_of_equal_dimensions ρ hρ oS o hE n hd hr φ ψ hφ hψ
    (S.gcd w).natAbs (fun x hx => Int.natCast_dvd_natCast.mp (Int.natAbs_dvd.mpr (hdiv x hx)))
  obtain ⟨k, hk⟩ := Int.natAbs_dvd.mp (Int.modEq_iff_dvd.mp h.symm)
  obtain ⟨a, ha⟩ := S.gcd_eq_sum_mul w
  refine ⟨fun L => a L * k, ?_⟩
  rw [hk, ha, Finset.sum_mul]
  refine Finset.sum_congr rfl fun L _ => ?_
  unfold w
  ring

/-- Unweighted comparison: it suffices to include the types attaining equality
in the dimension bounds. In particular, one can take exactly those types. -/
theorem exists_degree_difference_sum_of_equal_dimensions
    (hs : ∀ x : M, let L := stabilizer G x
      n L + 1 = finrank ℝ (representationFixed ρ L) → orbitTypeOf G x ∈ S) :
    ∃ b : OrbitType G → ℤ, o.degree oS hE φ - o.degree oS hE ψ =
      ∑ L ∈ S, b L * (orbitSize L : ℤ) := by
  suffices ∀ x : M, let L := stabilizer G x
      n L + 1 = finrank ℝ (representationFixed ρ L) →
        (S.gcd fun K => (1 : ℤ) * orbitSize K) ∣ (L.index : ℤ) by
    simpa only [one_mul] using theorem_3_1_bottom_of_dvd ρ hρ oS o hE n hd hr φ ψ hφ hψ
      S (fun _ => 1) this
  intro x
  dsimp only
  intro hx
  have h := Finset.gcd_dvd (f := fun K => (1 : ℤ) * orbitSize K) (hs x hx)
  rwa [one_mul, orbitTypeOf, orbitSize_mk] at h

/-- The bottom-row congruence of Corollary 3.12 rewritten by Bézout's
identity, for weights coprime to the corresponding stabilizer orders (not the
book's α of p. 46). The normalized trivial type contributes the group order,
so Bézout's identity recovers each required orbit index. A case of
Theorem 3.1. -/
theorem theorem_3_1_bottom_of_coprime (hbot : OrbitType.mk ⊥ ∈ S)
    (hα : α (OrbitType.mk ⊥) = 1)
    (hs : ∀ x : M, let L := stabilizer G x
      n L + 1 = finrank ℝ (representationFixed ρ L) → orbitTypeOf G x ∈ S)
    (hcop : ∀ x : M, let L := stabilizer G x
      n L + 1 = finrank ℝ (representationFixed ρ L) →
        IsCoprime (α (orbitTypeOf G x)) (Nat.card L : ℤ)) :
    ∃ b : OrbitType G → ℤ, o.degree oS hE φ - o.degree oS hE ψ =
      ∑ L ∈ S, α L * b L * (orbitSize L : ℤ) := by
  refine theorem_3_1_bottom_of_dvd ρ hρ oS o hE n hd hr φ ψ hφ hψ S α ?_
  intro x
  dsimp only
  intro hx
  let w (L : OrbitType G) := α L * (orbitSize L : ℤ)
  let L := stabilizer G x
  have h₁ : S.gcd w ∣ α (orbitTypeOf G x) * (L.index : ℤ) := by
    have h := Finset.gcd_dvd (f := w) (hs x hx)
    unfold w at h
    rwa [orbitTypeOf, orbitSize_mk] at h
  have h₂ : S.gcd w ∣ (Nat.card L : ℤ) * L.index := by
    rw [← Nat.cast_mul, L.card_mul_index]
    have h := Finset.gcd_dvd (f := w) hbot
    unfold w at h
    rwa [hα, one_mul, orbitSize_mk, Subgroup.index_bot] at h
  obtain ⟨a, b, hab⟩ := hcop x hx
  have h := dvd_add (dvd_mul_of_dvd_right h₁ a) (dvd_mul_of_dvd_right h₂ b)
  rwa [← mul_assoc, ← mul_assoc, ← add_mul, hab, one_mul] at h

omit hd hr

variable (hbound : ∀ x : M, let L := stabilizer G x
  coveringDim (fixedSubMulAction L M) ≤ coveringDim (fixedSubMulAction L (sphere (0 : V) 1)))

include hbound

omit hψ [Finite G] [ContinuousConstSMul G M] [ContinuousConstSMul G (sphere (0 : V) 1)]
  [Fact (finrank ℝ V = m + 1 + 1)] in
/-- Convert the geometric inequalities into natural-number bounds, exact at every
stabilizer. The image of a point supplies a point on the corresponding fixed sphere. -/
theorem exists_rank_bounds_of_fixed_dimensions :
    ∃ n : Subgroup G → ℕ,
      (∀ L : Subgroup G, HasCoveringDimLE (fixedSubMulAction L M) (n L)) ∧
      (∀ x : M, n (stabilizer G x) < finrank ℝ (representationFixed ρ (stabilizer G x))) ∧
      ∀ x : M, let L := stabilizer G x
        n L + 1 = finrank ℝ (representationFixed ρ L) →
          coveringDim (fixedSubMulAction L M) =
          coveringDim (fixedSubMulAction L (sphere (0 : V) 1)) := by
  obtain ⟨hm, _hs⟩ := metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
    (fun x : M => ⟨_, isLocallyEuclideanAt_of_chartedSpace (E := E) x⟩)
  have hM : HasCoveringDimLE M (m + 1) :=
    coveringDim_le_iff.mp ((coveringDim_eq_of_chartedSpace (X := M) (E := E)).trans
      (congrArg Nat.cast hE)).le
  have hw (L : Subgroup G) : ∃ k : ℕ, HasCoveringDimLE (fixedSubMulAction L M) k ∧
      (Nonempty (fixedSubMulAction L M) → coveringDim (fixedSubMulAction L M) = k) := by
    have h : HasCoveringDimLE (fixedSubMulAction L M) (m + 1) :=
      IsEmbedding.subtypeVal.hasCoveringDimLE hM
    rcases isEmpty_or_nonempty (fixedSubMulAction L M) with he | he
    · exact ⟨_, h, fun ⟨x⟩ => (he.false x).elim⟩
    obtain ⟨k, hk⟩ := exists_nat_coveringDim_eq h.hasFiniteCoveringDim
    exact ⟨k, coveringDim_le_iff.mp hk.le, fun _ => hk⟩
  choose k hk he using hw
  have hx (x : M) : coveringDim (fixedSubMulAction (stabilizer G x) M) =
      k (stabilizer G x) := he _ ⟨⟨x, fun _ hg => hg⟩⟩
  have hu (L : Subgroup G) := coveringDim_le_iff.mpr (hasCoveringDimLE_fixed_sphere ρ L hρ)
  refine ⟨k, hk, ?_, ?_⟩
  · intro x
    have hpos := finrank_representationFixed_pos ρ (stabilizer G x) hρ
      ⟨φ x, fun g hg => (hφ g x).symm.trans (congrArg φ (mem_stabilizer_iff.mp hg))⟩
    have h := (hx x).symm.le.trans ((hbound x).trans (hu _))
    exact lt_of_le_of_lt (Nat.cast_le.mp h) (Nat.sub_lt hpos one_pos)
  · intro x
    dsimp only
    intro heq
    refine le_antisymm (hbound x) ((hu _).trans ?_)
    rw [hx, ← heq, Nat.add_sub_cancel]

/-- Comparison with exact covering dimensions, without choosing upper bounds
for the fixed sets of the source. -/
theorem degree_modEq_of_coveringDim (d : ℕ)
    (hdiv : ∀ x : M, let L := stabilizer G x
      coveringDim (fixedSubMulAction L M) = coveringDim (fixedSubMulAction L (sphere (0 : V) 1)) →
      d ∣ L.index) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (d : ℤ)] := by
  obtain ⟨k, hk, hl, he⟩ := exists_rank_bounds_of_fixed_dimensions ρ hρ hE φ hφ hbound
  exact degree_modEq_of_equal_dimensions ρ hρ oS o hE k hk hl φ ψ hφ hψ d
    (fun x hx => hdiv x (he x hx))

/-- **Corollary 3.2(a)** using only the dimensions of the fixed spaces. -/
theorem corollary_3_2_a_of_coveringDim {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hfix : fixedPoints G M = ∅ ∨
      coveringDim (fixedSubMulAction (⊤ : Subgroup G) M) <
      coveringDim (fixedSubMulAction (⊤ : Subgroup G) (sphere (0 : V) 1))) :
    o.degree oS hE φ ≡ o.degree oS hE ψ [ZMOD (p : ℤ)] := by
  obtain ⟨k, hk, hl, he⟩ := exists_rank_bounds_of_fixed_dimensions ρ hρ hE φ hφ hbound
  refine corollary_3_2_a ρ hρ oS o hE k hk hl φ ψ hφ hψ hG ?_
  rcases (fixedPoints G M).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  have hlt := hfix.resolve_left (fun h => (h ▸ hx : x ∈ (∅ : Set M)).elim)
  have ht : stabilizer G x = ⊤ := top_unique fun g _ => hx g
  have hkx := hl x
  have hex := he x
  rw [ht] at hkx hex
  exact Or.inr (lt_of_le_of_ne hkx (fun h => hlt.ne (hex h)))

/-- The bottom-row congruence of Corollary 3.12 rewritten by Bézout's
identity, with weights coprime to the stabilizer orders (not the book's α of
p. 46), testing equality of the actual fixed-space dimensions at each orbit
type. A case of Theorem 3.1. -/
theorem theorem_3_1_bottom_of_coveringDim (hbot : OrbitType.mk ⊥ ∈ S)
    (hα : α (OrbitType.mk ⊥) = 1)
    (hs : ∀ x : M, let L := stabilizer G x
      coveringDim (fixedSubMulAction L M) = coveringDim (fixedSubMulAction L (sphere (0 : V) 1)) →
      orbitTypeOf G x ∈ S)
    (hcop : ∀ x : M, let L := stabilizer G x
      coveringDim (fixedSubMulAction L M) = coveringDim (fixedSubMulAction L (sphere (0 : V) 1)) →
      IsCoprime (α (orbitTypeOf G x)) (Nat.card L : ℤ)) :
    ∃ b : OrbitType G → ℤ, o.degree oS hE φ - o.degree oS hE ψ =
      ∑ L ∈ S, α L * b L * (orbitSize L : ℤ) := by
  obtain ⟨k, hk, hl, he⟩ := exists_rank_bounds_of_fixed_dimensions ρ hρ hE φ hφ hbound
  exact theorem_3_1_bottom_of_coprime ρ hρ oS o hE k hk hl φ ψ hφ hψ S α hbot hα
    (fun x hx => hs x (he x hx)) (fun x hx => hcop x (he x hx))

end KushkuleyBalanov
