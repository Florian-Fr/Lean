module

public import KushkuleyBalanov.Chapter2.Topological
public import TopComb.TransformationGroups.TorusPrimeSubgroups

/-!
# Chapter 2, §2.2. Degree comparison for tori

Prime-order subgroups acting freely off the prescribed subset give congruences
of arbitrarily large modulus, hence equality.
-/

@[expose] public section

open TopComb Module Metric TauCeti Set MulAction

namespace KushkuleyBalanov

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1 + 1)]
  (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
  (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
  {k : ℕ}

variable [MulAction (Fin k → Circle) M] [ContinuousSMul (Fin k → Circle) M]
  [MulAction (Fin k → Circle) (sphere (0 : V) 1)]
  [ContinuousConstSMul (Fin k → Circle) (sphere (0 : V) 1)]
  (φ ψ : C(M, sphere (0 : V) 1))
  (hφ : ∀ (g : Fin k → Circle) x, φ (g • x) = g • φ x)
  (hψ : ∀ (g : Fin k → Circle) x, ψ (g • x) = g • ψ x)
  {N : Set M} (hN : ∀ (g : Fin k → Circle) x, x ∈ N → g • x ∈ N)
  (L : C(N × unitInterval, sphere (0 : V) 1))
  (hL : ∀ (g : Fin k → Circle) (a : N) t, L (⟨g • a.val, hN g a a.2⟩, t) = g • L (a, t))
  (hl₀ : ∀ a : N, L (a, 0) = φ a) (hl₁ : ∀ a : N, L (a, 1) = ψ a)

include hφ hψ hL hl₀ hl₁ in
/-- **Corollary 2.3** (pp. 36–37) for a topological action with finitely many
distinct stabilizers off the homotopy set. The sphere action is arbitrary. -/
theorem corollary_2_3
    (hfixed : fixedPoints (Fin k → Circle) M ⊆ N)
    (hfin : (stabilizer (Fin k → Circle) '' Nᶜ).Finite) :
    o.degree oS hE φ = o.degree oS hE ψ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hall (x : M) : x ∈ N :=
      hfixed (fun g => by rw [Subsingleton.elim g 1, one_smul])
    let F : φ.Homotopy ψ :=
      ⟨⟨fun p => L (⟨p.2, hall p.2⟩, p.1),
        L.continuous.comp ((continuous_snd.subtype_mk _).prodMk continuous_fst)⟩,
        fun x => hl₀ ⟨x, hall x⟩, fun x => hl₁ ⟨x, hall x⟩⟩
    exact o.degree_eq_of_homotopy oS hE finrank_euclideanSpace_fin F F.continuous.isProperMap
  obtain ⟨H, hp, hl, hf⟩ := exists_prime_subgroup_free_on hk hfin
    (fun _ hx hfix => hx (hfixed hfix)) (o.degree oS hE ψ - o.degree oS hE φ).natAbs
  have : Finite H := Nat.finite_of_card_ne_zero hp.ne_zero
  have hd := Int.modEq_iff_dvd.mp (theorem_2_1_topological (G := H) hE φ ψ
    (fun g => hφ g) (fun g => hψ g) (fun g => hN g) hf L (fun g => hL g) hl₀ hl₁ o oS)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hl))).symm

end KushkuleyBalanov
