module

public import TopComb.EquivariantHomotopy.DegreeCongruences.DegreeRealization
public import TopComb.EquivariantHomotopy.DegreeCongruences.WeylCoefficients

/-!
# The system of congruences for degree functions

Let `V` and `W` be unitary representations of a finite group `G`. For a function `z` on the
conjugacy classes of subgroups and a subgroup `H` the congruence
`∑_(K) n(H, K) z(K) ≡ 0 mod |WH|` is `TopComb.UnitaryRep.SatisfiesCongruence`. The coefficients are
rational numbers in general, and the congruence means that the sum is an integral multiple of
`|WH|`.

* `TopComb.UnitaryRep.SatisfiesCongruence.modEq`: the values `z(K)` for `K > H` determine `z(H)`
  modulo `|WH|`.
* `TopComb.UnitaryRep.satisfiesCongruence_iff_int`: the congruence with integral coefficients, if
  `dim V^H = dim W^H` for all `H`.
* `TopComb.UnitaryRep.exists_fixedDegree_eq_of_congruences`: the construction of a `G`-map from a
  solution of the congruences, if the degree functions of all `G`-maps are solutions.

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (5.14), (5.17), pp. 136–138.
-/

@[expose] public section

noncomputable section

open Metric Module

namespace TopComb.UnitaryRep

open BurnsideRing

variable {G : Type*} [Group G] {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (σ : G →* (W ≃ₗᵢ[ℂ] W))

/-- **The congruence II (5.14)** at `H`: the sum `∑_(K) n(H, K) z(K)` over the conjugacy classes of
subgroups is an integral multiple of `|WH|`. -/
def SatisfiesCongruence (z : Subgroup G → ℤ) (H : Subgroup G) [Finite H.WeylGroup] : Prop :=
  ∃ m : ℤ, ∑ᶠ o : OrbitType G, weylCoefficient ρ σ H o.out * z o.out = Nat.card H.WeylGroup * m

variable {ρ σ}

theorem satisfiesCongruence_iff {z : Subgroup G → ℤ}
    (hz : ∀ (g : G) H, z (H.map (MulAut.conj g).toMonoidHom) = z H) (H : Subgroup G)
    [Finite H.WeylGroup] :
    SatisfiesCongruence ρ σ z H ↔ ∃ m : ℤ, ∑ᶠ L : Subgroup H.WeylGroup,
      degreeNumber (weylRep ρ H) (weylRep σ H) L * z (weylPreimage H L) =
        Nat.card H.WeylGroup * m := by
  rw [SatisfiesCongruence, finsum_weylCoefficient ρ σ H hz]

/-- The congruence at `H` determines `z(H)` modulo `|WH|` by the values `z(K)` for `K > H`. -/
theorem SatisfiesCongruence.modEq {z z' : Subgroup G → ℤ} {H : Subgroup G} [Finite H.WeylGroup]
    (h : SatisfiesCongruence ρ σ z H) (h' : SatisfiesCongruence ρ σ z' H)
    (hz : ∀ (g : G) H, z (H.map (MulAut.conj g).toMonoidHom) = z H)
    (hz' : ∀ (g : G) H, z' (H.map (MulAut.conj g).toMonoidHom) = z' H)
    (hd : ∀ K, H < K → z K = z' K) : z H ≡ z' H [ZMOD Nat.card H.WeylGroup] := by
  classical
  have := finite_subgroup (G := H.WeylGroup)
  let _ := Fintype.ofFinite (Subgroup H.WeylGroup)
  obtain ⟨m, hm⟩ := (satisfiesCongruence_iff hz H).1 h
  obtain ⟨m', hm'⟩ := (satisfiesCongruence_iff hz' H).1 h'
  rw [finsum_eq_sum_of_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⊥), degreeNumber_bot,
    weylPreimage_bot, one_mul] at hm hm'
  have h1 : ∑ L ∈ Finset.univ.erase (⊥ : Subgroup H.WeylGroup),
      degreeNumber (weylRep ρ H) (weylRep σ H) L * z (weylPreimage H L) =
      ∑ L ∈ Finset.univ.erase (⊥ : Subgroup H.WeylGroup),
        degreeNumber (weylRep ρ H) (weylRep σ H) L * z' (weylPreimage H L) :=
    Finset.sum_congr rfl fun L hL ↦ by
      rw [hd _ (lt_of_le_of_ne (le_weylPreimage H L)
        (weylPreimage_ne H (Finset.ne_of_mem_erase hL)).symm)]
  rw [h1] at hm
  refine (Int.modEq_iff_dvd.2 ⟨m - m', ?_⟩).symm
  have h2 : ((z H - z' H : ℤ) : ℂ) = ((Nat.card H.WeylGroup * (m - m') : ℤ) : ℂ) := by
    push_cast
    linear_combination hm - hm'
  exact Int.cast_injective h2

variable [Finite G]

/-- If `dim V^H = dim W^H` for all `H`, there are integers `n(H, K)` with `n(H, H) = 1` such that
the congruences are `∑_(K) n(H, K) z(K) ≡ 0 mod |WH|`. -/
theorem satisfiesCongruence_iff_int (h : ∀ D, finrank ℂ (fixed ρ D) = finrank ℂ (fixed σ D)) :
    ∃ n : Subgroup G → Subgroup G → ℤ, (∀ H K, (n H K : ℂ) = weylCoefficient ρ σ H K) ∧
      (∀ H, n H H = 1) ∧ ∀ (z : Subgroup G → ℤ) (H : Subgroup G), SatisfiesCongruence ρ σ z H ↔
        ∑ᶠ o : OrbitType G, n H o.out * z o.out ≡ 0 [ZMOD Nat.card H.WeylGroup] := by
  choose n hn using fun H K ↦ exists_int_weylCoefficient h H K
  refine ⟨n, fun H K ↦ (hn H K).symm, fun H ↦ ?_, fun z H ↦ ?_⟩
  · have := (hn H H).symm.trans (weylCoefficient_self ρ σ H)
    exact_mod_cast this
  · have := finite_subgroup (G := G)
    have : Finite (OrbitType G) := Quotient.finite _
    let _ := Fintype.ofFinite (OrbitType G)
    have h1 : ∑ᶠ o : OrbitType G, weylCoefficient ρ σ H o.out * z o.out =
        ((∑ᶠ o : OrbitType G, n H o.out * z o.out : ℤ) : ℂ) := by
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Int.cast_sum]
      exact Finset.sum_congr rfl fun o _ ↦ by rw [hn, Int.cast_mul]
    rw [SatisfiesCongruence, h1, Int.modEq_zero_iff_dvd, dvd_def]
    exact exists_congr fun m ↦ by exact_mod_cast Iff.rfl

/-- **Realization of the solutions of the congruences** (tom Dieck, II(5.17)). Let
`dim V^H = dim W^H` for all `H`, and suppose that the degree function of every `G`-map
`S(V) → S(W)` satisfies the congruences. A function `z` on the conjugacy classes of subgroups which
satisfies the congruences, with `z(H) = 1` if `V^H = 0` and `z(H) = z(L)` if `V^H = V^L`, is the
degree function of a `G`-map. -/
theorem exists_fixedDegree_eq_of_congruences
    (h : ∀ H, finrank ℂ (fixed ρ H) = finrank ℂ (fixed σ H))
    (hmap : ∀ (g : EquivariantMap G (Sphere ρ) (Sphere σ)) (H : Subgroup G),
      SatisfiesCongruence ρ σ (fixedDegree g) H)
    {z : Subgroup G → ℤ} (hconj : ∀ (g : G) H, z (H.map (MulAut.conj g).toMonoidHom) = z H)
    (hcong : ∀ H, SatisfiesCongruence ρ σ z H)
    (hzero : ∀ H, finrank ℂ (fixed ρ H) = 0 → z H = 1)
    (hfix : ∀ H L, fixed ρ H = fixed ρ L → z H = z L) :
    ∃ g : EquivariantMap G (Sphere ρ) (Sphere σ), ∀ H, fixedDegree g H = z H :=
  exists_fixedDegree_eq h z hconj hzero hfix fun H g hg ↦
    (hmap g H).modEq (hcong H) (fixedDegree_conj g) hconj hg

end TopComb.UnitaryRep
