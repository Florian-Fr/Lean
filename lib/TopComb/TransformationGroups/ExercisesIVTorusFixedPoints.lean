module

public import TopComb.Cech.FiniteDisjointUnion
public import TopComb.Cech.FixedSetCorollaries
public import TopComb.Cech.UnitSpheres
public import TopComb.TransformationGroups.FixedSetComponents
public import TopComb.TransformationGroups.FixedTorusLocal
public import TopComb.TransformationGroups.ToralFinitistic
public import TopComb.TransformationGroups.TorusPrimeSubgroups

/-!
# Fixed points of tori on orientable manifolds and on coset spaces

Facts about torus actions used in the solutions of Exercises IV.12 and IV.13 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 223.

* `fixedPoints_ne_singleton_of_isTorus`: a torus acting locally smoothly on a compact orientable
  manifold of positive dimension does not have exactly one fixed point (Corollary IV.2.3 for a
  subgroup of large prime order acting freely on the complement of the fixed set);
* `nonempty_fixedPoints_and_natCard_le_two`: on an even-dimensional integral cohomology sphere, a
  torus has a fixed point, and at most two if there are finitely many;
* `exists_mk_eq_of_forall_smul_eq`: if `T ⊆ H ⊆ K` with `T` a maximal torus of `K`, then every
  fixed point of `T` on `G/K` is the image of a fixed point of `T` on `G/H`;
* `finite_fixedPoints_quotient`: a maximal torus of `G` has finitely many fixed points on `G/H`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TopologicalSpace

namespace TopComb

section Prime

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **A subgroup of large prime order acting freely off the fixed set of a torus.** Let a compact
Lie group `G` act locally smoothly on a compact Hausdorff space `X`, and let `T` be a torus of `G`
that does not fix `X` pointwise. For every `b` there is a finite subgroup `P ⊆ T` of prime order
greater than `b` with `X^P = X^T`. -/
theorem exists_prime_subgroup_fixedPoints_eq [T2Space X] [CompactSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X)
    {T : Subgroup G} (hT : TauCeti.Lie.IsTorus T) (hTX : fixedPoints T X ≠ univ) (b : ℕ) :
    ∃ P : Subgroup G, P ≤ T ∧ (Nat.card P).Prime ∧ b < Nat.card P ∧
      fixedPoints P X = fixedPoints T X := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hTc : IsClosed (T : Set G) := hT.isCompact.isClosed
  have hTL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG T hTc
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  have : IsMulCommutative T := hT.isMulCommutative
  obtain ⟨k, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hTL
  let _ := mulActionOfMulEquiv (M := X) e.toMulEquiv
  have := continuousSMul_mulActionOfMulEquiv (M := X) e
  have he : ∀ (g : T) (x : X), e g • x = g • x := mulActionOfMulEquiv_smul_apply e.toMulEquiv
  have hfix := fixedPoints_eq_of_mulEquiv e.toMulEquiv he
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine absurd (eq_univ_of_forall fun x t => ?_) hTX
      rw [show t = 1 from e.injective (Subsingleton.elim _ _), one_smul]
    · exact hk
  have hfinT : (range fun x : X => stabilizer T x).Finite := by
    have h := (hX.subgroup hG T hTc).finite_image_orbitTypeOf hTL isCompact_univ
    let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := fun a b => mul_comm' a b }
    refine Set.Finite.of_finite_image ?_ orbitType_mk_injective_of_comm.injOn
    refine h.subset ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, mem_univ x, rfl⟩
  have hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite :=
    finite_range_stabilizer_of_mulEquiv e.toMulEquiv he hfinT
  obtain ⟨P, hP, hbP, hfree⟩ := exists_prime_subgroup_free_on hk
    (A := (fixedPoints (Fin k → Circle) X)ᶜ) (hfin.subset (image_subset_range _ _))
    (fun x hx => hx) b
  let P' : Subgroup T := P.comap e.toMulEquiv.toMonoidHom
  have hcard : Nat.card (P'.map T.subtype : Subgroup G) = Nat.card P := by
    rw [Nat.card_congr (P'.equivMapOfInjective _ T.subtype_injective).toEquiv.symm]
    exact Nat.card_congr (e.toEquiv.subtypeEquiv fun _ => Iff.rfl)
  refine ⟨P'.map T.subtype, Subgroup.map_subtype_le _, hcard ▸ hP, hcard ▸ hbP,
    Subset.antisymm (fun x hx => ?_) fun x hx => ?_⟩
  · by_contra hxT
    rw [← hfix] at hxT
    have : Fact (Nat.card P).Prime := ⟨hP⟩
    have := Nat.finite_of_card_ne_zero hP.ne_zero
    have hnt : Nontrivial P := Finite.one_lt_card_iff_nontrivial.1 hP.one_lt
    obtain ⟨g, hg⟩ := exists_ne (1 : P)
    refine hg (hfree x hxT g ?_)
    obtain ⟨t, ht⟩ := e.surjective (g : Fin k → Circle)
    have h1 := hx ⟨(t : G), t, show e t ∈ P by rw [ht]; exact g.2, rfl⟩
    change (g : Fin k → Circle) • x = x
    rw [← ht, he]
    exact h1
  · rintro ⟨_, t, -, rfl⟩
    exact hx t

/-- **A torus on a compact orientable manifold does not have exactly one fixed point**, as in
Corollary IV.2.3 for groups of prime order (Bredon, *Introduction to Compact Transformation
Groups*, p. 178). Let a compact Lie group `G` act locally smoothly on a compact, Hausdorff, second
countable, orientable space `X`, locally Euclidean of dimension `n > 0`. Then no torus of `G` has
exactly one fixed point on `X`. -/
theorem fixedPoints_ne_singleton_of_isTorus [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) {n : ℕ} (hn : 0 < n) (hM : Cech.IsLocallyEuclidean n X)
    (ho : Cech.IsOrientable ℤ n X) {T : Subgroup G} (hT : TauCeti.Lie.IsTorus T) (x₀ : X) :
    fixedPoints T X ≠ {x₀} := by
  intro h
  have hne : fixedPoints T X ≠ univ := fun hu =>
    hM.not_isOpen_singleton hn x₀ (h ▸ hu ▸ isOpen_univ)
  obtain ⟨P, hPT, hP, -, hfix⟩ := exists_prime_subgroup_fixedPoints_eq hG hX hT hne 0
  have : Fact (Nat.card P).Prime := ⟨hP⟩
  have := Nat.finite_of_card_ne_zero hP.ne_zero
  have := hG.t2Space
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (p := Nat.card P) rfl).exists_generator
  exact Cech.fixedPoints_ne_singleton (p := Nat.card P) rfl hg
    (hX.subgroup hG P (Set.toFinite (P : Set G)).isClosed).hasLinearFixedCells hn hM
    (ho.zmod _ hM) x₀ (hfix.trans h)

end Prime

section Sphere

universe u

/-- **A finite mod `p` cohomology sphere has at most two points**: the rank of `Ȟ⁰` is the number
of points. -/
theorem natCard_le_two_of_isModCohomologySphere {p : ℕ} [Fact p.Prime] {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] [Finite Y] {r : ℕ}
    (h : Cech.IsModCohomologySphere p Y r) : Nat.card Y ≤ 2 := by
  have := Fintype.ofFinite Y
  have h0 := h 0
  rw [Cech.rankENat_cohomology_eq_sum Finset.univ _ (fun y : Y => ({y} : Set Y)) isClosed_empty
    (fun _ _ => isClosed_singleton) (fun a _ b _ hab => by simpa using hab)
    (by ext y; simp)] at h0
  simp only [preimage_empty] at h0
  rw [Finset.sum_congr rfl fun y _ => show _ = (1 : ℕ∞) from
      Cech.rankENat_cohomology_singleton_zero p (x₀ := y)] at h0
  rw [Nat.card_eq_fintype_card]
  have h1 : ((Fintype.card Y : ℕ) : ℕ∞) ≤ (2 : ℕ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h0
    rw [h0]
    refine Nat.cast_le.2 ?_
    split_ifs <;> omega
  exact_mod_cast h1

variable {G : Type*} {X : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **Torus fixed points on an even-dimensional sphere.** Let a compact Lie group `G` act locally
smoothly on a compact Hausdorff space `X`, an integral Čech cohomology `n`-sphere with `n` even.
Then a torus `T` of `G` has a fixed point on `X`, and if `X^T` is finite, it has at most two
points. -/
theorem nonempty_fixedPoints_and_natCard_le_two [T2Space X] [CompactSpace X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsLocallySmooth G X) {n : ℕ}
    (hS : Cech.IsIntCohomologySphere X n) (hn : Even n) {T : Subgroup G}
    (hT : TauCeti.Lie.IsTorus T) :
    (fixedPoints T X).Nonempty ∧
      (Finite (fixedPoints T X) → Nat.card (fixedPoints T X) ≤ 2) := by
  rcases eq_or_ne (fixedPoints T X) univ with hu | hu
  · have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    have h := hS.isModCohomologySphere 3
    refine ⟨?_, fun hfin => ?_⟩
    · rw [hu, ← nonempty_iff_univ_nonempty, ← not_isEmpty_iff]
      intro he
      have h1 := h 0
      rw [Cech.rankENat_cohomology_of_isEmpty] at h1
      simp only [ite_true] at h1
      norm_cast at h1
      omega
    · rw [hu] at hfin ⊢
      exact natCard_le_two_of_isModCohomologySphere
        (h.of_homeomorph (Homeomorph.Set.univ X).symm)
  · obtain ⟨P, hPT, hP, h2, hfix⟩ := exists_prime_subgroup_fixedPoints_eq hG hX hT hu 2
    have : Fact (Nat.card P).Prime := ⟨hP⟩
    have := Nat.finite_of_card_ne_zero hP.ne_zero
    rw [← hfix]
    have h := hS.isModCohomologySphere (Nat.card P)
    rcases Cech.fixed_isModCohomologySphere (IsPGroup.of_card (n := 1) (pow_one _).symm)
      (Cech.finitistic_of_compactSpace) h with ⟨-, hodd⟩ | ⟨r, -, hr, -⟩
    · exact absurd (hodd (by omega)) (Nat.not_odd_iff_even.2 hn)
    · refine ⟨?_, fun _ => natCard_le_two_of_isModCohomologySphere hr⟩
      rw [← nonempty_coe_sort, ← not_isEmpty_iff]
      intro he
      have h1 := hr 0
      rw [Cech.rankENat_cohomology_of_isEmpty] at h1
      simp only [ite_true] at h1
      norm_cast at h1
      omega

end Sphere

section Quotient

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **Fixed points of a maximal torus on coset spaces.** Let `T ⊆ H ⊆ K` with `T` a maximal torus
of `K` and `K` closed in the compact Lie group `G`. Every fixed point of `T` on `G/K` is the image
of a fixed point of `T` on `G/H`. -/
theorem exists_mk_eq_of_forall_smul_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H K T : Subgroup G} (hK : IsClosed (K : Set G)) (hT : IsMaximalTorusOf K T) (hTH : T ≤ H)
    {y : G ⧸ K} (hy : ∀ t ∈ T, t • y = y) :
    ∃ g : G, (∀ t ∈ T, t • (g : G ⧸ H) = g) ∧ (g : G ⧸ K) = y := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨n, hn, hng⟩ := hT.exists_normalizer_smul hG hK hy
  refine ⟨n, fun t ht => ?_, hng⟩
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq, ← mul_assoc]
  exact hTH (by simpa using (Subgroup.mem_normalizer_iff.1 (inv_mem hn) t).1 ht)

/-- **Finiteness of the fixed set of a maximal torus on `G/H`**, for a closed subgroup `H` of a
compact Lie group `G` containing the maximal torus `T` of `G`: `(G/H)^T` is the orbit of `eH` under
the normalizer of `T`. -/
theorem finite_fixedPoints_quotient (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H T : Subgroup G} (hH : IsClosed (H : Set G)) (hT : TauCeti.Lie.IsMaximalTorus T)
    (hTH : T ≤ H) : (fixedPoints T (G ⧸ H)).Finite := by
  have h1 : ∀ t ∈ T, t • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := fun t ht => by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq, inv_one,
      one_mul]
    exact hTH ht
  refine (finite_range_normalizer_smul hG hT h1).subset fun y hy => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨n, hn, hng⟩ := (isMaximalTorusOf_of_isMaximalTorus hG hH hT hTH).1.exists_normalizer_smul
    hG hH (g := g) fun t ht => hy ⟨t, ht⟩
  exact ⟨⟨n, hn⟩, by simpa [MulAction.Quotient.smul_coe] using hng⟩

end Quotient

end TopComb
