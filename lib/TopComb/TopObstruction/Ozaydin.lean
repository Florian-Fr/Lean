module

public import TopComb.TopObstruction.Cancel

@[expose] public section

/-!
# Özaydin's existence theorem in the top dimension

**Özaydin's existence theorem, in the form of Theorem 3.3 of arXiv:1605.05141** (A. Skopenkov;
the proof in §3.2 with R. Karasev), for finite free simplicial complexes in which no face
contains two vertices of one orbit (`exists_equivariant_ne_zero_of_sylow_fixed`): let a finite
group `G` act on the vertex set of such a complex `K`, and linearly on a real vector space `V`
of dimension at least two, and let the faces of `K` have at most `dim V + 1` vertices. If for
every prime `p` some subgroup of index prime to `p` (a Sylow `p`-subgroup, say) fixes a nonzero
vector of `V`, there is an equivariant map `|K| → V ∖ 0`.

The proof assembles the steps of §3.2 of arXiv:1605.05141: generic equivariant vertex values
(`exists_generic`), the ray cochains of the fixed vectors (`cobdry_rayCochain`), the transfer
(`exists_isEqv_isAlt_cobdry_eq_on`), bubbles (`exists_map_obs_eq_zero`) and the extension over
the top faces (`exists_equivariant_extension`). For primes not dividing `|G|` the trivial
subgroup and any nonzero vector serve.
-/

noncomputable section

open Finset

namespace TopComb.TopObstruction

/-- **Özaydin's existence theorem** (top dimension; arXiv:1605.05141, Theorem 3.3): a finite group
`G` acts freely on a finite simplicial complex `K` whose faces meet each orbit at most once and
have at most `dim V + 1` vertices; if for every prime `p` a subgroup of index prime to `p` fixes a
nonzero vector of `V`, there is a `G`-map `|K| → V ∖ 0`. -/
theorem exists_equivariant_ne_zero_of_sylow_fixed {G U : Type*} [Group G] [Fintype G]
    [MulAction G U] [Fintype U] [DecidableEq U] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hV : 2 ≤ Module.finrank ℝ V)
    (ρ : G →* (V ≃L[ℝ] V)) {K : Set (Finset U)} (hK : AKS.FreeCx G K)
    (htr : ∀ c ∈ K, ∀ u ∈ c, ∀ g : G, g • u ∈ c → g • u = u)
    (hdim : ∀ c ∈ K, c.card ≤ Module.finrank ℝ V + 1)
    (hsyl : ∀ p : ℕ, p.Prime → ∃ P : Subgroup G, ¬ p ∣ P.index ∧
      ∃ w : V, w ≠ 0 ∧ ∀ g ∈ P, ρ g w = w) :
    ∃ f : (U → ℝ) → V, ContinuousOn f (Realization K) ∧ (∀ p ∈ Realization K, f p ≠ 0) ∧
      ∀ (g : G), ∀ p ∈ Realization K, f (AKS.pAct g p) = ρ g (f p) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℝ V = m + 1 := ⟨Module.finrank ℝ V - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  let b : Module.Basis (Fin (m + 1)) ℝ V := Module.finBasisOfFinrankEq ℝ V hm
  have hb0 : b 0 ≠ 0 := b.ne_zero 0
  choose P hPp w hw0 hwP using hsyl
  -- the finitely many directions
  set W : Finset V := insert (b 0) ((Fintype.card G).primeFactors.attach.image fun p =>
    w p.1 (Nat.prime_of_mem_primeFactors p.2)) with hWdef
  have hW : ∀ v ∈ W, v ≠ 0 := by
    intro v hv
    rw [hWdef, mem_insert, mem_image] at hv
    rcases hv with rfl | ⟨p, _, rfl⟩
    · exact hb0
    · exact hw0 _ _
  obtain ⟨y, hy, hlin, haff, hray⟩ := exists_generic b ρ hK htr W hW
  -- the obstruction cochain of `linMap y` is a coboundary
  set T : Set (Fin (m + 2) → U) := {x | FaceTuple K x}
  have hT : ∀ (g : G), ∀ x ∈ T, (fun i => g • x i) ∈ T := fun g x hx => FaceTuple.smul hK hx g
  have hlin' : ∀ c ∈ K, ∀ (x : Fin (m + 1) → U), Function.Injective x → (∀ i, x i ∈ c) →
      LinearIndependent ℝ fun i => y (x i) := fun c hc x hx hxc =>
    hlin c hc (m + 1) x le_rfl hx hxc
  have hray_cob : ∀ v ∈ W, ∀ x ∈ T, cobdry (rayCochain b K y v) x = obsTerm b K y x :=
    fun v hv x hx => cobdry_rayCochain b hlin' haff (hW v hv) (hray v hv) hx
  obtain ⟨e, he, hea, hce⟩ := exists_isEqv_isAlt_cobdry_eq_on hT (isEqv_obsTerm b ρ hK hy)
    (fun p hp => by
      by_cases hpG : p ∣ Fintype.card G
      · have hpW : w p hp ∈ W := by
          rw [hWdef]
          refine mem_insert_of_mem (mem_image.2 ⟨⟨p, Nat.mem_primeFactors.2
            ⟨hp, hpG, Fintype.card_ne_zero⟩⟩, mem_attach _ _, rfl⟩)
        exact ⟨P p hp, hPp p hp, rayCochain b K y (w p hp),
          isEqv_rayCochain b ρ hK hy (hwP p hp), isAlt_rayCochain b K y _, hray_cob _ hpW⟩
      · refine ⟨⊥, ?_, rayCochain b K y (b 0), isEqv_rayCochain b ρ hK hy ?_,
          isAlt_rayCochain b K y _, hray_cob _ (mem_insert_self _ _)⟩
        · rwa [Subgroup.index_bot, Nat.card_eq_fintype_card]
        · intro g hg
          rw [Subgroup.mem_bot.1 hg, map_one]
          rfl)
  -- bubbles cancel it
  obtain ⟨Φ, hΦc, hΦ0, hΦe, hobs⟩ :=
    exists_map_obs_eq_zero b hm1 ρ hK hy hlin haff he hea fun x hx => hce x hx
  -- extension over the top faces
  exact exists_equivariant_extension (b' := b) hm1 hK (fun c hc => by have := hdim c hc; omega)
    ρ hΦc.continuousOn hΦ0 (fun g p _ => hΦe g p)
    fun c hc x hx hxc => hobs x ⟨hx, c, hc, fun i => (hxc (x i)).2 ⟨i, rfl⟩⟩

end TopComb.TopObstruction
