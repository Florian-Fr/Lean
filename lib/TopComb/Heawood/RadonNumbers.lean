module

public import TopComb.Heawood.RadonChains
public import TopComb.Heawood.RadonClosure
public import TopComb.Heawood.SkeletonBounds

/-!
# Radon and Helly type theorems for closure operators on manifolds

Let `β` be the dimension of `H_k(M; ℤ/2)`, which is assumed to be finite.  There is a constant `C'`
that depends only on `k` such that the following holds for all `r ≥ C' (β + 1)^{1/(k+1)}`.

1. Let `cl` be a closure operator on `M`, and let `P` be a set of `r` points such that `cl S` is
   `k`-connected for all nonempty `S ⊆ P` with at most `k + 1` points.  Then `P` has disjoint
   nonempty subsets whose closures intersect.
2. Let `A` be a finite family of subsets of `M` such that the intersection of every nonempty proper
   subfamily is empty or `k`-connected.  If every subfamily with fewer than `r` members has a common
   point, then `A` has a common point.

The theorem `TopComb.Heawood.radon_bounds` proves both statements from the bounds
`TopComb.Heawood.JoinBounds k M` for joins in `M`, which are proved elsewhere for manifolds of
dimension `2k`; so it is an intermediate result. The theorem `TopComb.Heawood.radon_bounds_homology`
needs less than connectivity: the reduced homology modulo two of the sets has to vanish in the
degrees below `k`.
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.InvolutionDegree TopComb.EquivariantDiagonal

namespace TopComb.Heawood

variable {k : ℕ} {M : Type} [TopologicalSpace M]

/-- The constant in the bounds for Radon numbers. -/
def radonConst (k : ℕ) : ℝ := 2 * vertexConst k + 2

theorem radonConst_pos (k : ℕ) : 0 < radonConst k := by
  have := vertexConst_pos k
  unfold radonConst
  linarith

/-- If all closures of disjoint nonempty subsets of `P` are disjoint, then the complete complex with
the vertex set `P` has a homological `ℤ/2`-embedding. -/
theorem embeds_complete_of_closure (cl : ClosureOperator (Set M)) (P : Finset M) {n : ℕ}
    (hP : P.card = n + 1)
    (hcl : ∀ S ⊆ P, S.Nonempty → S.card ≤ k + 1 →
      HomologyConnGE (ZMod 2) (cl (S : Set M)) ((k : ℤ) - 1))
    (hd : ∀ P₁ ⊆ P, ∀ P₂ ⊆ P, P₁.Nonempty → P₂.Nonempty → Disjoint P₁ P₂ →
      ¬ (cl (P₁ : Set M) ∩ cl (P₂ : Set M)).Nonempty) :
    Embeds (completeComplex k n) k M := by
  classical
  let e : Fin (n + 1) ↪ M :=
    (P.equivFinOfCardEq hP).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he : ∀ s : Finset (Fin (n + 1)), s.map e ⊆ P := fun s x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
    exact ((P.equivFinOfCardEq hP).symm i).2
  exact exists_isHomologicalEmbedding (fun s => cl ((s.map e : Finset M) : Set M))
    (fun s t hst => cl.monotone (Finset.coe_subset.2 (Finset.map_subset_map.2 hst)))
    (fun s hs hsc => hcl _ (he s) (hs.map) (by rwa [Finset.card_map]))
    (fun s t hs ht hst => disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1
      (hd _ (he s) _ (he t) hs.map ht.map ((Finset.disjoint_map e).2 hst))))

theorem radon_of_joinBounds (hM : JoinBounds k M) {r : ℕ}
    (hr : radonConst k * ((betti k M : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) ≤ r)
    (cl : ClosureOperator (Set M)) (P : Finset M) (hP : P.card = r)
    (hcl : ∀ S ⊆ P, S.Nonempty → S.card ≤ k + 1 →
      HomologyConnGE (ZMod 2) (cl (S : Set M)) ((k : ℤ) - 1)) :
    ∃ P₁ ⊆ P, ∃ P₂ ⊆ P, P₁.Nonempty ∧ P₂.Nonempty ∧ Disjoint P₁ P₂ ∧
      (cl (P₁ : Set M) ∩ cl (P₂ : Set M)).Nonempty := by
  by_contra hno
  have hpos : (0 : ℝ) < r := lt_of_lt_of_le
    (mul_pos (radonConst_pos k)
      (Real.rpow_pos_of_pos (by positivity) _)) hr
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by
    have : 0 < r := by exact_mod_cast hpos
    omega⟩
  have hK := embeds_complete_of_closure cl P hP hcl fun P₁ h1 P₂ h2 hn1 hn2 hd hne =>
    hno ⟨P₁, h1, P₂, h2, hn1, hn2, hd, hne⟩
  have hJ : Embeds (joinComplex k ((n + 1) / (k + 1))) k M :=
    embeds_join_of_embeds_complete (Nat.mul_div_le _ _) hK
  have h1 : (n : ℝ) ≤ vertexConst k * (1 + (betti k M : ℝ) ^ ((1 : ℝ) / (k + 1))) :=
    skeleton_upper_bound (skeletonConst_pos k) (Nat.cast_nonneg _) fun hn =>
      skeleton_lower_bound (joinConst_pos k).le hn (hM.of_three_le (three_le_div hn) hJ)
  have h2 := radon_number_lt (k := k) (r := n + 1) (vertexConst_pos k).le
    (Nat.cast_nonneg (betti k M)) (by rwa [Nat.cast_succ, add_sub_cancel_right])
  exact absurd hr (not_le.2 h2)

theorem succ_lt_of_radonConst_le {β r : ℕ}
    (hr : radonConst k * ((β : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) ≤ r) : k + 1 < r := by
  have h1 : (1 : ℝ) ≤ ((β : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) β]) (by positivity)
  have h2 := vertexConst_ge k
  have h3 : (k + 1 : ℝ) < r := by
    refine lt_of_lt_of_le ?_ hr
    have h4 : (6 * k + 6 : ℝ) ≤ radonConst k := by unfold radonConst; linarith
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_le_mul h4 h1 zero_le_one (by linarith)]
  exact_mod_cast h3

/-- **Radon and Helly type theorems, homological form.** The version of `radon_bounds` in which the
reduced homology modulo two of the sets is only required to vanish in the degrees below `k`. -/
theorem radon_bounds_homology (k : ℕ) : ∃ C' : ℝ, 0 < C' ∧ ∀ (M : Type) [TopologicalSpace M],
    JoinBounds k M → ∀ r : ℕ, C' * ((betti k M : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) ≤ r →
    (∀ (cl : ClosureOperator (Set M)) (P : Finset M), P.card = r →
      (∀ S ⊆ P, S.Nonempty → S.card ≤ k + 1 →
        HomologyConnGE (ZMod 2) (cl (S : Set M)) ((k : ℤ) - 1)) →
      ∃ P₁ ⊆ P, ∃ P₂ ⊆ P, P₁.Nonempty ∧ P₂.Nonempty ∧ Disjoint P₁ P₂ ∧
        (cl (P₁ : Set M) ∩ cl (P₂ : Set M)).Nonempty) ∧
    ∀ (ι : Type) [Finite ι] (A : ι → Set M),
      (∀ I : Set ι, I.Nonempty → I ≠ univ → (⋂ i ∈ I, A i).Nonempty →
        HomologyConnGE (ZMod 2) (⋂ i ∈ I, A i : Set M) ((k : ℤ) - 1)) →
      (∀ I : Finset ι, I.card < r → (⋂ i ∈ I, A i).Nonempty) → (⋂ i, A i).Nonempty :=
  ⟨radonConst k, radonConst_pos k, fun _ _ hM _ hr => ⟨
    fun cl P hP hcl => radon_of_joinBounds hM hr cl P hP hcl,
    fun _ _ A hA hr' => iInter_nonempty_of_radon
      (fun S => HomologyConnGE (ZMod 2) S ((k : ℤ) - 1)) (succ_lt_of_radonConst_le hr)
      (fun cl P hP hcl => radon_of_joinBounds hM hr cl P hP hcl) A hA hr'⟩⟩

/-- **Radon and Helly type theorems for highly connected sets.** There is a constant `C'` that
depends only on `k` such that both statements in the introduction of this file hold for every `M`
with the bounds for joins and every `r ≥ C' (β_k(M) + 1)^{1/(k+1)}`. -/
theorem radon_bounds (k : ℕ) : ∃ C' : ℝ, 0 < C' ∧ ∀ (M : Type) [TopologicalSpace M],
    JoinBounds k M → ∀ r : ℕ, C' * ((betti k M : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) ≤ r →
    (∀ (cl : ClosureOperator (Set M)) (P : Finset M), P.card = r →
      (∀ S ⊆ P, S.Nonempty → S.card ≤ k + 1 → ConnGE (cl (S : Set M)) k) →
      ∃ P₁ ⊆ P, ∃ P₂ ⊆ P, P₁.Nonempty ∧ P₂.Nonempty ∧ Disjoint P₁ P₂ ∧
        (cl (P₁ : Set M) ∩ cl (P₂ : Set M)).Nonempty) ∧
    ∀ (ι : Type) [Finite ι] (A : ι → Set M),
      (∀ I : Set ι, I.Nonempty → I ≠ univ → (⋂ i ∈ I, A i).Nonempty →
        ConnGE (⋂ i ∈ I, A i : Set M) k) →
      (∀ I : Finset ι, I.card < r → (⋂ i ∈ I, A i).Nonempty) → (⋂ i, A i).Nonempty := by
  obtain ⟨C', hC, h⟩ := radon_bounds_homology k
  have hconn : ∀ {M : Type} [TopologicalSpace M] (S : Set M), ConnGE S k →
      HomologyConnGE (ZMod 2) S ((k : ℤ) - 1) := fun S hS =>
    (homologyConnGE_of_connGE hS).mono (by omega)
  refine ⟨C', hC, fun M _ hM r hr => ⟨fun cl P hP hcl => (h M hM r hr).1 cl P hP
    fun S hS hn hc => hconn _ (hcl S hS hn hc), fun ι _ A hA hr' => (h M hM r hr).2 ι A
    (fun I hI hI' hn => hconn _ (hA I hI hI' hn)) hr'⟩⟩

end TopComb.Heawood
