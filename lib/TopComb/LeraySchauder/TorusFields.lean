module

public import TopComb.LeraySchauder.FixedSpaceExcess
public import TopComb.LeraySchauder.FixedSpaceLimit
public import TopComb.LeraySchauder.RelatedFields
import TopComb.Obstruction.DegreeCalculus
import TopComb.TransformationGroups.ClosedSubgroupInduction

/-!
# Winding numbers of related fields and the vectors fixed by a torus

Let a compact Lie group act by linear isometries on the Euclidean spaces `V` and `W` of the same
dimension and on an inner product space `E` of arbitrary dimension, and consider two related fields
from `V × E` to `W × E` (`TopComb.LeraySchauder.RelatedFields`). Let `T` be a torus in the group.

* `TopComb.LeraySchauder.RelatedFields.windingNumber_eq_of_isTorus`: the winding numbers of the two
  fields agree if `dim V^T ≠ dim W^T`, or if all points of `Ω` fixed by `T` belong to `N`;
* `TopComb.LeraySchauder.RelatedFields.windingNumber_sub_eq_of_isTorus`: if there is an isotropy
  model `D` for `T`, the difference of the winding numbers is the degree of `D`, up to sign, times
  the difference of the winding numbers on the vectors fixed by `T`;
* `TopComb.LeraySchauder.RelatedFields.windingNumber_eq_mul_of_isTorus` and
  `TopComb.LeraySchauder.RelatedFields.windingNumber_eq_zero_of_isTorus`: the statements for a
  single field. If `dim V^T ≠ dim W^T`, its winding number is zero.

The torus is approximated by groups `P n` of prime order `p n`, where `p n` tends to infinity. The
only subgroups of `P n` are the trivial group and `P n`. For this reason no condition on the
dimensions of `V^K` and `W^K` for other subgroups `K` of the torus is needed. The relative degree
formula for `P n` gives a congruence modulo `p n`.
-/

@[expose] public section

noncomputable section

open Set Metric Module Filter TauCeti TopComb.OrbitDegree
open scoped Topology

namespace TopComb.LeraySchauder

section Transport

variable {V W E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An isomorphism of subspaces for equal subspaces. -/
private theorem exists_transport [FiniteDimensional ℝ V] {F₁ F₁' : Submodule ℝ V}
    {F₂ F₂' : Submodule ℝ W} (h1 : F₁' = F₁) (h2 : F₂' = F₂) (L : F₁ ≃L[ℝ] F₂) :
    ∃ L' : F₁' ≃L[ℝ] F₂',
      (∀ (Q : Submodule ℝ E) (A : V × E → W × E) (Ω : Set (V × E)),
        subspaceWinding L' Q A Ω = subspaceWinding L Q A Ω) ∧
      (∀ x : F₁', (L' x : W) = L ⟨x, h1 ▸ x.2⟩) ∧
      ∀ θ : V → W, brouwerDegree (fun x : F₁' => L'.symm (F₂'.orthogonalProjectionOnto (θ x)))
        ((↑) ⁻¹' (univ : Set V)) 0 =
          brouwerDegree (fun x : F₁ => L.symm (F₂.orthogonalProjectionOnto (θ x)))
            ((↑) ⁻¹' (univ : Set V)) 0 := by
  subst h1 h2
  exact ⟨L, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem fixedVec_comp_subtype {G X : Type*} [Group G] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (θ : G →* (X ≃ₗᵢ[ℝ] X)) (P : Subgroup G) :
    fixedVec (θ.comp P.subtype) ⊤ = fixedVec θ P :=
  Submodule.ext fun _ => ⟨fun h g hg => h ⟨g, hg⟩ (Subgroup.mem_top _), fun h g _ => h g g.2⟩

end Transport

variable {G V W E : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)}
  {σ : G →* (E ≃ₗᵢ[ℝ] E)}

section Models

/-- The row of the trivial group. -/
theorem rowDegree_botEquiv (S : V ≃L[ℝ] W) (θ : V → W) :
    rowDegree (botEquiv τ ρ S) θ univ = brouwerDegree (fun v => S.symm (θ v)) univ 0 := by
  have h := brouwerDegree_conj_continuousLinearEquiv (fixedVecBot τ).toContinuousLinearEquiv
    (fun v => S.symm (θ v)) univ 0
  rw [map_zero, image_univ_of_surjective (ContinuousLinearEquiv.surjective _)] at h
  rw [← h, rowDegree, preimage_univ]
  refine brouwerDegree_congr_on fun x _ => ?_
  rw [rowMap_eq_of_mem _ (mem_fixedVec_bot _)]
  rfl

namespace IsotropyModel

/-- For the whole group the orbit consists of one point. -/
theorem orbitCoeff_top (D : IsotropyModel τ ρ (⊤ : Subgroup G)) {H : Subgroup G}
    (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) : D.orbitCoeff L = rowDegree L D.c univ := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have h1 (g : G) : D.translate g = D.c := by
    rw [← one_mul g, D.translate_mul 1 (Subgroup.mem_top g)]
    funext x
    rw [translate, inv_one, map_one, map_one]
    rfl
  rw [orbitCoeff, finsum_eq_single _ ((1 : G) : G ⧸ (⊤ : Subgroup G)) fun q hq =>
    (hq (Subsingleton.elim _ _)).elim, ite_eq_left fun a _ => Subgroup.mem_top _, h1]

/-- An orbit type different from that of the whole group does not contribute to the row of the whole
group. -/
theorem orbitCoeff_eq_zero_of_ne_top {K : Subgroup G} (D : IsotropyModel τ ρ K) (hK : K ≠ ⊤)
    (L : fixedVec τ (⊤ : Subgroup G) ≃L[ℝ] fixedVec ρ (⊤ : Subgroup G)) : D.orbitCoeff L = 0 := by
  rw [orbitCoeff]
  refine (finsum_congr fun q => ite_eq_right fun h =>
    hK (eq_top_iff.2 fun g _ => ?_)).trans finsum_zero
  have h1 := h (q.out * g * q.out⁻¹) (Subgroup.mem_top _)
  rwa [mul_assoc q.out, inv_mul_cancel_left, inv_mul_cancel_right] at h1

/-- The degree of an isotropy model for `K` on the vectors fixed by `K` is `1` or `-1`. -/
theorem isUnit_rowDegree {K : Subgroup G} (D : IsotropyModel τ ρ K)
    (L : fixedVec τ K ≃L[ℝ] fixedVec ρ K) : IsUnit (rowDegree L D.c univ) := by
  have h1 : rowDegree L D.c univ = brouwerDegree (D.A.trans L.symm) univ 0 := by
    rw [rowDegree, preimage_univ]
    refine brouwerDegree_congr_on fun x _ => ?_
    have h2 : D.c (x : V) = D.A x := by
      have := D.c_add x 0
      rwa [add_zero, D.c_zero, add_zero] at this
    rw [rowMap_eq_of_mem L (h2 ▸ (D.A x).2)]
    exact congrArg L.symm (Subtype.ext h2)
  rw [h1, brouwerDegree_continuousLinearEquiv]
  have h3 : ((D.A.trans L.symm : fixedVec τ K ≃L[ℝ] fixedVec τ K) :
      fixedVec τ K →L[ℝ] fixedVec τ K).det ≠ 0 :=
    ((D.A.trans L.symm).toLinearEquiv.isUnit_det').ne_zero
  rcases lt_or_gt_of_ne h3 with h4 | h4
  · rw [sign_neg h4]
    exact isUnit_one.neg
  · rw [sign_pos h4]
    exact isUnit_one

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- A linear isomorphism as a model for the trivial group. -/
theorem nonempty_of_eq_bot {K : Subgroup G} (hK : K = ⊥) (S : V ≃L[ℝ] W) :
    Nonempty (IsotropyModel τ ρ K) := by
  subst hK
  exact ⟨{
    A := botEquiv τ ρ S
    c := ⟨S, S.continuous⟩
    c_zero := map_zero S
    c_smul := fun k hk v => by
      rw [Subgroup.mem_bot.1 hk, map_one, map_one]
      rfl
    c_add := fun u v => map_add S _ _
    eq_zero_of_c_eq_zero := fun v hv => (map_eq_zero_iff S S.injective).1 hv }⟩

/-- A model for `T` is a model for the action of a subgroup `P ≤ T` with the same fixed vectors. -/
theorem exists_restrict {T P : Subgroup G} (D : IsotropyModel τ ρ T) (hP : P ≤ T)
    (hV : fixedVec τ P = fixedVec τ T) (hW : fixedVec ρ P = fixedVec ρ T) :
    ∃ D' : IsotropyModel (τ.comp P.subtype) (ρ.comp P.subtype) ⊤, D'.c = D.c := by
  have h1 : fixedVec (τ.comp P.subtype) ⊤ = fixedVec τ T :=
    (fixedVec_comp_subtype τ P).trans hV
  have h2 : fixedVec (ρ.comp P.subtype) ⊤ = fixedVec ρ T :=
    (fixedVec_comp_subtype ρ P).trans hW
  obtain ⟨L, -, h3, -⟩ := exists_transport (E := ℝ) h1 h2 D.A
  exact ⟨{
    A := L
    c := D.c
    c_zero := D.c_zero
    c_smul := fun k _ v => D.c_smul k (hP k.2) v
    c_add := fun u v => by rw [h3, ← D.c_add]
    eq_zero_of_c_eq_zero := D.eq_zero_of_c_eq_zero }, rfl⟩

end IsotropyModel

end Models

namespace RelatedFields

variable {Ω N : Set (V × E)} {A A' : V × E → W × E} (h : RelatedFields τ ρ σ Ω N A A')

include h

section Simple

variable [Finite G] (hG : ∀ K : Subgroup G, K = ⊥ ∨ K = ⊤) {p : ℕ}
  (hp : (⊥ : Subgroup G) ≠ ⊤ → p ∣ Nat.card G) (S : V ≃L[ℝ] W)

include hG hp

/-- The congruence for a group without proper subgroups. -/
private theorem dvd_of_model (D : IsotropyModel τ ρ (⊤ : Subgroup G))
    (L : fixedVec τ (⊤ : Subgroup G) ≃L[ℝ] fixedVec ρ (⊤ : Subgroup G)) :
    (p : ℤ) ∣ rowDegree L D.c univ *
      (rowWinding σ (botEquiv τ ρ S) A Ω - rowWinding σ (botEquiv τ ρ S) A' Ω) -
        rowDegree (botEquiv τ ρ S) D.c univ * (rowWinding σ L A Ω - rowWinding σ L A' Ω) := by
  classical
  let ι := {K : Subgroup G // K ≠ ⊤}
  have : Fintype ι := Fintype.ofFinite _
  have hι (K : ι) : K.1 = ⊥ := (hG K.1).resolve_right K.2
  have hfin (K : Subgroup G) : finrank ℝ (fixedVec τ K) = finrank ℝ (fixedVec ρ K) := by
    rcases hG K with rfl | rfl
    · exact (botEquiv τ ρ S).toLinearEquiv.finrank_eq
    · exact L.toLinearEquiv.finrank_eq
  let M (K : ι) : IsotropyModel τ ρ K.1 := (IsotropyModel.nonempty_of_eq_bot (hι K) S).some
  let M' : ∀ i : Option ι, IsotropyModel τ ρ (i.elim ⊤ Subtype.val) := Option.rec D M
  obtain ⟨b, hb⟩ := h.exists_sub_eq_sum M' (fun _ _ _ => (hfin _).le) fun q _ _ _ => by
      refine (em (isotropyGroup τ q.1 ⊓ isotropyGroup σ q.2 = ⊤)).elim
        (fun h1 => ⟨none, 1, ?_⟩) fun h1 => ⟨some ⟨_, h1⟩, 1, (map_conj_one _).symm⟩
      rw [map_conj_one]
      exact h1
  have hb' (H : Subgroup G) (L : fixedVec τ H ≃L[ℝ] fixedVec ρ H) :
      rowWinding σ L A Ω - rowWinding σ L A' Ω =
        b none * D.orbitCoeff L + ∑ K : ι, b (some K) * (M K).orbitCoeff L :=
    (hb H L).trans (Fintype.sum_option _)
  have h0 : ∑ K : ι, b (some K) * (M K).orbitCoeff L = 0 := Finset.sum_eq_zero fun K _ => by
    rw [(M K).orbitCoeff_eq_zero_of_ne_top K.2, mul_zero]
  rw [hb', hb', h0, add_zero, D.orbitCoeff_top, D.orbitCoeff_top]
  have h1 : (p : ℤ) ∣ ∑ K : ι, b (some K) * (M K).orbitCoeff (botEquiv τ ρ S) := by
    refine Finset.dvd_sum fun K _ => Dvd.dvd.mul_left (dvd_trans ?_
      (IsotropyModel.dvd_orbitCoeff_bot _ _)) _
    have h2 := hp fun h3 => K.2 ((hι K).trans h3)
    rw [hι K, Subgroup.index_bot]
    exact_mod_cast h2
  refine (h1.mul_left (rowDegree L D.c univ)).trans (dvd_of_eq ?_)
  ring

/-- The congruence for a group without proper subgroups, if the dimension of the fixed vectors of
`V` is smaller. -/
private theorem dvd_of_finrank_lt (hlt : finrank ℝ (fixedVec τ (⊤ : Subgroup G)) <
    finrank ℝ (fixedVec ρ (⊤ : Subgroup G))) :
    (p : ℤ) ∣ rowWinding σ (botEquiv τ ρ S) A Ω - rowWinding σ (botEquiv τ ρ S) A' Ω := by
  classical
  have h0 : finrank ℝ (fixedVec τ (⊥ : Subgroup G)) = finrank ℝ (fixedVec ρ (⊥ : Subgroup G)) :=
    (botEquiv τ ρ S).toLinearEquiv.finrank_eq
  have hne : (⊥ : Subgroup G) ≠ ⊤ := fun h1 => by
    rw [← h1] at hlt
    exact hlt.ne h0
  obtain ⟨b, hb⟩ := h.exists_sub_eq_sum (ι := Unit) (K := fun _ => ⊥)
    (fun _ => (IsotropyModel.nonempty_of_eq_bot rfl S).some)
    (fun q _ _ => by
      rcases hG (isotropyGroup τ q.1 ⊓ isotropyGroup σ q.2) with h1 | h1 <;> rw [h1]
      · exact h0.le
      · exact hlt.le) fun q _ _ h1 => by
      refine ⟨(), 1, ?_⟩
      rw [map_conj_one]
      refine (hG _).resolve_right fun h2 => ?_
      rw [h2] at h1
      exact hlt.ne h1
  rw [hb]
  refine Finset.dvd_sum fun K _ => Dvd.dvd.mul_left (dvd_trans ?_
    (IsotropyModel.dvd_orbitCoeff_bot _ _)) _
  rw [Subgroup.index_bot]
  exact_mod_cast hp hne

end Simple

section Torus

variable [TopologicalSpace G] [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hτ : ∀ x, Continuous fun g => τ g x) (hρ : ∀ x, Continuous fun g => ρ g x)
  (hσ : ∀ x, Continuous fun g => σ g x) {T : Subgroup G} (hT : TauCeti.Lie.IsTorus T)

omit h in
include hG hτ hρ hT in
/-- The approximation of a torus by groups of prime order with the same fixed vectors in `V` and
`W`. -/
private theorem exists_approximation : ∃ (p : ℕ → ℕ) (P : ℕ → Subgroup G),
    (∀ n, n < p n) ∧ (∀ n, P n ≤ T) ∧ (∀ n, Finite (P n)) ∧
      (∀ n, ∀ K : Subgroup (P n), K = ⊥ ∨ K = ⊤) ∧
      (∀ n, (⊥ : Subgroup (P n)) ≠ ⊤ → p n ∣ Nat.card (P n)) ∧ IsApproximatedBy T P ∧
      ∀ n, fixedVec τ (P n) = fixedVec τ T ∧ fixedVec ρ (P n) = fixedVec ρ T := by
  obtain ⟨p, P, hp, hP, hc, ha⟩ := exists_primeOrder_approximation hG hT
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((ha.isSubmoduleLimit_fixedVec hP hτ).eventually_eq.and
      (ha.isSubmoduleLimit_fixedVec hP hρ).eventually_eq)
  have hs (n : ℕ) (h1 : P n = ⊥) : Subsingleton (P n) := by
    rw [h1]
    infer_instance
  refine ⟨fun n => p (n + m), fun n => P (n + m), fun n => ?_, fun n => hP _, fun n => ?_,
    fun n K => ?_, fun n hn => ?_, fun g hg U hU => ?_, fun n => hm _ (Nat.le_add_left m n)⟩
  · exact (Nat.le_add_right n m).trans_lt (hp _).2
  · rcases hc (n + m) with h1 | h1
    · exact Nat.finite_of_card_ne_zero (h1 ▸ (hp _).1.ne_zero)
    · have := hs _ h1
      infer_instance
  · rcases hc (n + m) with h1 | h1
    · have := Fact.mk (hp (n + m)).1
      have := Nat.finite_of_card_ne_zero (h1 ▸ (hp (n + m)).1.ne_zero)
      have : Fact (Nat.card (P (n + m))).Prime := ⟨h1.symm ▸ (hp (n + m)).1⟩
      exact Subgroup.eq_bot_or_eq_top_of_prime_card K
    · have := hs _ h1
      exact Or.inl (Subsingleton.elim _ _)
  · rcases hc (n + m) with h1 | h1
    · exact h1.symm.dvd
    · have := hs _ h1
      exact (hn (Subsingleton.elim _ _)).elim
  · exact (tendsto_add_atTop_nat m).eventually (ha g hg U hU)

omit [CompactSpace G] h in
include hσ in
/-- For large `n` the winding number on the vectors fixed by `P n` is that on the vectors fixed by
`T`. -/
private theorem eventually_rowWinding_eq {A' : V × E → W × E}
    (h : RelatedFields τ ρ σ Ω N A A') {P : ℕ → Subgroup G}
    (hP : ∀ n, P n ≤ T) (ha : IsApproximatedBy T P)
    (hf : ∀ n, fixedVec τ (P n) = fixedVec τ T ∧ fixedVec ρ (P n) = fixedVec ρ T)
    (L : fixedVec τ T ≃L[ℝ] fixedVec ρ T) :
    ∀ᶠ n in atTop, subspaceWinding L (fixedVec σ (P n)) A Ω = rowWinding σ L A Ω := by
  refine (ha.isSubmoduleLimit_fixedVec hP hσ).eventually_subspaceWinding_eq (isClosed_fixedVec T)
    (fun n => isClosed_fixedVec (P n)) L h.isOpen h.isBounded h.compact h.ne_zero
    (fun p hp h1 h2 => h.map_mem hp h1 h2) fun n p hp h1 h2 => ?_
  rw [← (hf n).1] at h1
  rw [← (hf n).2]
  exact h.map_mem hp h1 h2

omit h [TopologicalSpace G] [CompactSpace G] in
/-- The winding numbers for the group `P n`, in terms of the torus. -/
private theorem exists_equiv {P : Subgroup G}
    (hf : fixedVec τ P = fixedVec τ T ∧ fixedVec ρ P = fixedVec ρ T)
    (L : fixedVec τ T ≃L[ℝ] fixedVec ρ T) :
    ∃ L' : fixedVec (τ.comp P.subtype) ⊤ ≃L[ℝ] fixedVec (ρ.comp P.subtype) ⊤,
      (rowWinding (σ.comp P.subtype) L' A Ω = subspaceWinding L (fixedVec σ P) A Ω ∧
        rowWinding (σ.comp P.subtype) L' A' Ω = subspaceWinding L (fixedVec σ P) A' Ω) ∧
      ∀ θ : V → W, rowDegree L' θ univ = rowDegree L θ univ := by
  obtain ⟨L', h1, -, h3⟩ := exists_transport (E := E) ((fixedVec_comp_subtype τ P).trans hf.1)
    ((fixedVec_comp_subtype ρ P).trans hf.2) L
  refine ⟨L', ?_, h3⟩
  rw [rowWinding_eq_subspaceWinding, rowWinding_eq_subspaceWinding, h1, h1, fixedVec_comp_subtype]
  exact ⟨rfl, rfl⟩

include hG hτ hρ hσ hT

/-- **Comparison with the vectors fixed by a torus.** Let `D` be an isotropy model for the torus
`T`, and identify `V` with `W` by a linear isomorphism `S`, not necessarily equivariant, and the
spaces of vectors fixed by `T` by `L`. The difference of the winding numbers of related fields is
the degree of `D` times the difference of the winding numbers on the vectors fixed by `T`, up to the
sign `rowDegree L D.c univ`, which is the sign of the determinant of `L⁻¹ ∘ D` on `V^T`. -/
theorem windingNumber_sub_eq_of_isTorus (D : IsotropyModel τ ρ T) (S : V ≃L[ℝ] W)
    (L : fixedVec τ T ≃L[ℝ] fixedVec ρ T) :
    windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω -
      windingNumber (fun p => (S.symm (A' p).1, p.2 - (A' p).2)) Ω =
        rowDegree L D.c univ * brouwerDegree (fun v => S.symm (D.c v)) univ 0 *
          (rowWinding σ L A Ω - rowWinding σ L A' Ω) := by
  obtain ⟨p, P, hp, hP, hfin, hsub, hcard, ha, hf⟩ := exists_approximation hG hτ hρ hT
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((eventually_rowWinding_eq hσ h hP ha hf L).and
    (eventually_rowWinding_eq hσ h.symm hP ha hf L))
  set x := windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω -
      windingNumber (fun p => (S.symm (A' p).1, p.2 - (A' p).2)) Ω with hx
  set y := rowWinding σ L A Ω - rowWinding σ L A' Ω with hy
  set a := brouwerDegree (fun v => S.symm (D.c v)) univ 0
  set ε := rowDegree L D.c univ with hε
  have key : ε * x - a * y = 0 := by
    let n := max m (ε * x - a * y).natAbs
    obtain ⟨h1, h2⟩ := hm n (le_max_left _ _)
    have := hfin n
    obtain ⟨D', hD'⟩ := D.exists_restrict (hP n) (hf n).1 (hf n).2
    obtain ⟨L', ⟨h3, h4⟩, h5⟩ := exists_equiv (σ := σ) (Ω := Ω) (A := A) (A' := A') (hf n) L
    have h6 := (h.comp (P n).subtype).dvd_of_model (hsub n) (hcard n) S D' L'
    rw [h3, h4, h1, h2, h5, hD', rowDegree_botEquiv, (h.comp (P n).subtype).rowWinding_botEquiv S,
      (h.comp (P n).subtype).symm.rowWinding_botEquiv S] at h6
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h6
      (by simpa using (le_max_right _ _).trans_lt (hp n))
  have h1 : ε * ε = 1 := by
    rcases Int.isUnit_iff.1 (D.isUnit_rowDegree L) with h1 | h1 <;> rw [hε, h1] <;> rfl
  linear_combination ε * key - x * h1

/-- **A single field and the vectors fixed by a torus.** Under the assumptions of
`TopComb.LeraySchauder.RelatedFields.windingNumber_sub_eq_of_isTorus`, let the torus `T` fix a
nonzero vector of `W`. The winding number of each field is the degree of the model `D` times the
winding number on the vectors fixed by `T`, up to the same sign. The field is compared with a
constant field. -/
theorem windingNumber_eq_mul_of_isTorus (D : IsotropyModel τ ρ T) (S : V ≃L[ℝ] W)
    (L : fixedVec τ T ≃L[ℝ] fixedVec ρ T) {w : W} (hw : w ∈ fixedVec ρ T) (hw0 : w ≠ 0) :
    windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω =
      rowDegree L D.c univ * brouwerDegree (fun v => S.symm (D.c v)) univ 0 *
        rowWinding σ L A Ω := by
  have := hG.t2Space
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
  have h1 := (h.comp T.subtype).const (w := w) (fun g => hw g g.2) hw0
  have h0 : ∀ p ∈ closure Ω, (w, p.2 - (0 : E)) ≠ 0 := fun _ _ h2 => hw0 (Prod.ext_iff.1 h2).1
  have hT' : TauCeti.Lie.IsTorus (⊤ : Subgroup T) := by
    have := hT.subgroupOf le_rfl
    rwa [Subgroup.subgroupOf_self] at this
  obtain ⟨D', hD'⟩ := D.exists_restrict le_rfl rfl rfl
  obtain ⟨L', ⟨h3, -⟩, h5⟩ := exists_equiv (σ := σ) (Ω := Ω) (A := A) (A' := A) ⟨rfl, rfl⟩ L
  have h6 := h1.windingNumber_sub_eq_of_isTorus
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hT.isClosed)
    (fun x => (hτ x).comp continuous_subtype_val) (fun x => (hρ x).comp continuous_subtype_val)
    (fun x => (hσ x).comp continuous_subtype_val) hT' D' S L'
  rwa [h1.symm.windingNumber_eq_zero S h0, h1.symm.rowWinding_eq_zero L' h0, h3, h5, hD', sub_zero,
    sub_zero] at h6

end Torus

end RelatedFields

/-- Equality of the winding numbers by a torus, without the case `dim W^T < dim V^T`. -/
private theorem RelatedFields.windingNumber_eq_of_finrank_le {G E : Type*} {V W : Type} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace G] [CompactSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {τ : G →* (V ≃ₗᵢ[ℝ] V)} {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {σ : G →* (E ≃ₗᵢ[ℝ] E)} {Ω N : Set (V × E)}
    {A A' : V × E → W × E} (h : RelatedFields τ ρ σ Ω N A A')
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hτ : ∀ x, Continuous fun g => τ g x)
    (hρ : ∀ x, Continuous fun g => ρ g x) (hσ : ∀ x, Continuous fun g => σ g x) {T : Subgroup G}
    (hT : TauCeti.Lie.IsTorus T)
    (hd : finrank ℝ (fixedVec τ T) < finrank ℝ (fixedVec ρ T) ∨
      (finrank ℝ (fixedVec τ T) = finrank ℝ (fixedVec ρ T) ∧
        ∀ p ∈ Ω, p.1 ∈ fixedVec τ T → p.2 ∈ fixedVec σ T → p ∈ N))
    (S : V ≃L[ℝ] W) :
    windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω =
      windingNumber (fun p => (S.symm (A' p).1, p.2 - (A' p).2)) Ω := by
  obtain ⟨p, P, hp, hP, hfin, hsub, hcard, ha, hf⟩ := RelatedFields.exists_approximation hG hτ hρ hT
  rw [← sub_eq_zero]
  set x := windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω -
      windingNumber (fun p => (S.symm (A' p).1, p.2 - (A' p).2)) Ω with hx
  obtain ⟨n, hn, h1⟩ : ∃ n, x.natAbs < p n ∧ (p n : ℤ) ∣ x := by
    rcases hd with hd | ⟨hd, hN⟩
    · refine ⟨x.natAbs, hp _, ?_⟩
      have := hfin x.natAbs
      have h1 := (h.comp (P x.natAbs).subtype).dvd_of_finrank_lt (hsub _) (hcard _) S (by
        rwa [fixedVec_comp_subtype, fixedVec_comp_subtype, (hf _).1, (hf _).2])
      rwa [(h.comp (P x.natAbs).subtype).rowWinding_botEquiv S,
        (h.comp (P x.natAbs).subtype).symm.rowWinding_botEquiv S] at h1
    · let L : fixedVec τ T ≃L[ℝ] fixedVec ρ T := ContinuousLinearEquiv.ofFinrankEq hd
      obtain ⟨m, hm⟩ := eventually_atTop.1
        ((RelatedFields.eventually_rowWinding_eq hσ h hP ha hf L).and
          (RelatedFields.eventually_rowWinding_eq hσ h.symm hP ha hf L))
      let n := max m x.natAbs
      obtain ⟨h1, h2⟩ := hm n (le_max_left _ _)
      refine ⟨n, (le_max_right _ _).trans_lt (hp n), ?_⟩
      have := hfin n
      obtain ⟨L', ⟨h3, h4⟩, -⟩ :=
        RelatedFields.exists_equiv (σ := σ) (Ω := Ω) (A := A) (A' := A') (hf n) L
      have hfr (K : Subgroup (P n)) : finrank ℝ (fixedVec (τ.comp (P n).subtype) K) =
          finrank ℝ (fixedVec (ρ.comp (P n).subtype) K) := by
        rcases hsub n K with rfl | rfl
        · exact (botEquiv _ _ S).toLinearEquiv.finrank_eq
        · exact L'.toLinearEquiv.finrank_eq
      have : Finite (⊤ : Subgroup (P n)) := inferInstance
      obtain ⟨D⟩ := exists_isotropyModel (τ.comp (P n).subtype) (ρ.comp (P n).subtype) ⊤ (hfr ⊤)
        fun t => (hfr _).le
      have h6 := (h.comp (P n).subtype).dvd_of_model (hsub n) (hcard n) S D L'
      rw [h3, h4, h1, h2, h.rowWinding_eq_of_subset hN L, sub_self, mul_zero, sub_zero,
        (h.comp (P n).subtype).rowWinding_botEquiv S,
        (h.comp (P n).subtype).symm.rowWinding_botEquiv S] at h6
      exact (D.isUnit_rowDegree L').dvd_mul_left.1 h6
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1 (by simpa using hn)

/-- **A single field and a torus.** Let `dim V^T ≠ dim W^T` for a torus `T`. The winding number of
each equivariant field is zero. There is no condition on the dimensions for other subgroups. -/
theorem RelatedFields.windingNumber_eq_zero_of_isTorus {G E : Type*} {V W : Type} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace G] [CompactSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {τ : G →* (V ≃ₗᵢ[ℝ] V)}
    {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {σ : G →* (E ≃ₗᵢ[ℝ] E)} {Ω N : Set (V × E)}
    {A A' : V × E → W × E} (h : RelatedFields τ ρ σ Ω N A A')
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hτ : ∀ x, Continuous fun g => τ g x)
    (hρ : ∀ x, Continuous fun g => ρ g x) (hσ : ∀ x, Continuous fun g => σ g x) {T : Subgroup G}
    (hT : TauCeti.Lie.IsTorus T) (hd : finrank ℝ (fixedVec τ T) ≠ finrank ℝ (fixedVec ρ T))
    (S : V ≃L[ℝ] W) : windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω = 0 := by
  rcases lt_or_gt_of_ne hd with hd | hd
  · -- comparison with a constant field for the group `T`
    have := hG.t2Space
    have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
    have : Nontrivial (fixedVec ρ T) := nontrivial_of_finrank_pos (R := ℝ) (pos_of_gt hd)
    obtain ⟨w, hw⟩ := exists_ne (0 : fixedVec ρ T)
    have hw0 : (w : W) ≠ 0 := fun h1 => hw (Subtype.ext h1)
    have h1 := (h.comp T.subtype).const (w := (w : W)) (fun g => w.2 g g.2) hw0
    have hT' : TauCeti.Lie.IsTorus (⊤ : Subgroup T) := by
      have := hT.subgroupOf le_rfl
      rwa [Subgroup.subgroupOf_self] at this
    rw [h1.windingNumber_eq_of_finrank_le
      (isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hT.isClosed)
      (fun x => (hτ x).comp continuous_subtype_val) (fun x => (hρ x).comp continuous_subtype_val)
      (fun x => (hσ x).comp continuous_subtype_val) hT' (Or.inl ?_) S]
    · exact h1.symm.windingNumber_eq_zero S fun _ _ h2 => hw0 (Prod.ext_iff.1 h2).1
    · rwa [fixedVec_comp_subtype, fixedVec_comp_subtype]
  · obtain ⟨p, P, hp, hP, hfin, hsub, hcard, -, hf⟩ :=
      RelatedFields.exists_approximation hG hτ hρ hT
    set x := windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω with hx
    have := hfin x.natAbs
    have hd' : finrank ℝ (fixedVec (ρ.comp (P x.natAbs).subtype) ⊤) <
        finrank ℝ (fixedVec (τ.comp (P x.natAbs).subtype) ⊤) := by
      rwa [fixedVec_comp_subtype, fixedVec_comp_subtype, (hf _).1, (hf _).2]
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((h.comp
      (P x.natAbs).subtype).dvd_windingNumber_of_finrank_gt (hsub _) (hcard _ fun h1 => ?_) hd' S)
      (by simpa using hp x.natAbs)
    rw [← h1] at hd'
    exact hd'.ne' (botEquiv _ _ S).toLinearEquiv.finrank_eq

/-- **Equality of winding numbers by a torus.** Let `dim V^T ≠ dim W^T` for a torus `T`, or let all
points of `Ω` fixed by `T` belong to the closed set `N` on which the two fields are homotopic. Then
the winding numbers of the two fields agree. There is no condition on the dimensions for other
subgroups. -/
theorem RelatedFields.windingNumber_eq_of_isTorus {G E : Type*} {V W : Type} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace G] [CompactSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {τ : G →* (V ≃ₗᵢ[ℝ] V)}
    {ρ : G →* (W ≃ₗᵢ[ℝ] W)} {σ : G →* (E ≃ₗᵢ[ℝ] E)} {Ω N : Set (V × E)}
    {A A' : V × E → W × E} (h : RelatedFields τ ρ σ Ω N A A')
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hτ : ∀ x, Continuous fun g => τ g x)
    (hρ : ∀ x, Continuous fun g => ρ g x) (hσ : ∀ x, Continuous fun g => σ g x) {T : Subgroup G}
    (hT : TauCeti.Lie.IsTorus T) (hd : finrank ℝ (fixedVec τ T) ≠ finrank ℝ (fixedVec ρ T) ∨
      ∀ p ∈ Ω, p.1 ∈ fixedVec τ T → p.2 ∈ fixedVec σ T → p ∈ N) (S : V ≃L[ℝ] W) :
    windingNumber (fun p => (S.symm (A p).1, p.2 - (A p).2)) Ω =
      windingNumber (fun p => (S.symm (A' p).1, p.2 - (A' p).2)) Ω := by
  by_cases h1 : finrank ℝ (fixedVec τ T) = finrank ℝ (fixedVec ρ T)
  · exact h.windingNumber_eq_of_finrank_le hG hτ hρ hσ hT
      (Or.inr ⟨h1, hd.resolve_left fun h2 => h2 h1⟩) S
  · rw [h.windingNumber_eq_zero_of_isTorus hG hτ hρ hσ hT h1 S,
      h.symm.windingNumber_eq_zero_of_isTorus hG hτ hρ hσ hT h1 S]

end TopComb.LeraySchauder
